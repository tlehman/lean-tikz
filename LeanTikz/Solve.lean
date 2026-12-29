/-
Copyright (c) 2026 Tobi Lehman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobi Lehman
-/
module

public import LeanTikz.Elab
public meta import LeanTikz.Elab
public meta import Lean.Meta.Tactic.TryThis

/-!
# Solving a diagram

`diagram? "title" ...` takes a diagram with holes and looks for what they have to be, the way
`exact?` looks for a proof:

* an **object** with no term is what the bound arrows at it start or end at;
* an **arrow** with no term is a composite of drawn arrows, or the map a universal property gives
  (`prod.lift`, `pullback.lift`, `coprod.desc`, `terminal.from`, a pairing of functions, ...). When
  several maps fit, the commuting cells decide: the one that makes the most of them provable wins.
  When nothing decides, no map is chosen, and the candidates are listed;
* a **commuting cell** with no proof is an equation between the two paths around it, which
  Lean tries to prove by `rfl`, `simp`, `aesop_cat`, `grind` and by pasting the cells already proved.

The search is not trusted. It writes candidates as text, and each one is elaborated by the same
command that checks a diagram written by hand. The answer is a `diagram` block to keep.
-/

public meta section

namespace Diagram

open Lean Elab Command Term Meta

@[inherit_doc diagramCmd]
syntax (name := diagramSolve) "diagram? " str withPosition((colGe diagItem)*) : command

namespace Solve

/-- One line of the diagram being solved. -/
structure Line where
  /-- the item without its `:= term` -/
  head : String
  term? : Option String
  item : Item
  deriving Inhabited

def Line.text (l : Line) : String :=
  match l.term? with
  | some t => s!"{l.head} := {t}"
  | none => l.head

def render (title : String) (ls : Array Line) : String :=
  ls.foldl (fun s l => s ++ "\n  " ++ l.text) s!"diagram {title.quote}"

/-- Runs `x`, and forgets its messages and what it assigned. Running out of heartbeats is an
answer (`none`), not a failure of the whole search. -/
def quietly {α} (x : TermElabM α) (heartbeats : Nat := 20000) : TermElabM (Option α) := do
  let saved ← Term.saveState
  let r ← tryCatchRuntimeEx
    (some <$> withCurrHeartbeats
      (withTheReader Core.Context (fun c => { c with maxHeartbeats := heartbeats * 1000 }) x))
    (fun _ => pure none)
  saved.restore
  return r

/-- Elaborates a diagram given as text. `none` when it does not parse. -/
def check (text : String) : TermElabM (Option Spec) := do
  match Parser.runParserCategory (← getEnv) `command text with
  | .error _ => return none
  | .ok stx =>
    let r ← quietly <| withTheReader Core.Context (fun c => { c with fileMap := text.toFileMap }) (elabSpec stx)
    return r.bind fun r => r.spec.toOption

/-- The state of the last line of the small diagram made of `ls`. -/
def lastState (ls : Array Line) : TermElabM State := do
  let some s ← check (render "" ls) | return .error
  return (s.items.back?.map (·.state)).getD .error

/-- An arrow with a term, and how to write it in a composite. -/
structure Step where
  k : Nat
  src : String
  tgt : String
  text : String
  how : String
  deriving Inhabited

abbrev Path := Array Step

private def starts (s p : String) : Bool := s.startsWith p

/-- Do these arrows compose with `∘`, as functions, or in a category? -/
def isFunction (how : String) : Bool := starts how "function" || starts how "bundled map"

private def paren (s : String) : String :=
  if s.any fun c => c.isWhitespace then
    if s.startsWith "(" && s.endsWith ")" && ((s.drop 1).dropEnd 1).all (fun c => c != '(' && c != ')') then s else s!"({s})"
  else s

/-- The composite of a path, as Lean source. -/
def Path.text (p : Path) : String :=
  if h : p.size = 1 then p[0].text
  else if p.all (isFunction ·.how) then " ∘ ".intercalate (p.toList.reverse.map (paren ·.text))
  else if p.all fun s => starts s.how "functor" || starts s.how "equivalence" then " ⋙ ".intercalate (p.toList.map (paren ·.text))
  else " ≫ ".intercalate (p.toList.map (paren ·.text))

/-- The steps the lines offer. An isomorphism can be travelled both ways. -/
def stepsOf (ls : Array Line) : Array Step := Id.run do
  let mut out := #[]
  for h : k in [0:ls.size] do
    let l := ls[k]
    let some t := l.term? | continue
    unless l.item.kind == "hom" && (l.item.state == .ok || l.item.state == .loose) do continue
    let (some a, some b) := (l.item.src, l.item.tgt) | continue
    let how := l.item.how.getD ""
    if starts how "isomorphism" || starts how "natural isomorphism" then
      out := out.push { k, src := a, tgt := b, text := s!"{paren t}.hom", how }
      out := out.push { k, src := b, tgt := a, text := s!"{paren t}.inv", how }
    else if starts how "equivalence" then
      out := out.push { k, src := a, tgt := b, text := s!"{paren t}.functor", how }
      out := out.push { k, src := b, tgt := a, text := s!"{paren t}.inverse", how }
    else out := out.push { k, src := a, tgt := b, text := t, how }
  return out

/-- Every path from `a` to `b` of at most `fuel` steps that meets no object twice. -/
partial def paths (steps : Array Step) (a b : String) (fuel : Nat := 5) : Array Path :=
  go a fuel #[a] #[]
where
  go (at_ : String) (fuel : Nat) (seen : Array String) (p : Path) : Array Path :=
    if fuel == 0 then #[] else
    steps.flatMap fun s =>
      if s.src != at_ then #[]
      else if s.tgt == b then #[p.push s]
      else if seen.contains s.tgt then #[]
      else go s.tgt (fuel - 1) (seen.push s.tgt) (p.push s)

private def ns := "CategoryTheory.Limits."

/-- Maps that a universal property could give between `a` and `b`, as text. -/
def universal (steps : Array Step) (a b : String) (objs : Array String) (hyps : Array String) : Array String := Id.run do
  let out := objs.flatMap fun x => if x == b then #[] else paths steps a x 2
  let into := objs.flatMap fun x => if x == a then #[] else paths steps x b 2
  let fnMode := !steps.isEmpty && steps.all (isFunction ·.how)
  let side := "(by first | assumption | (simp; done) | aesop_cat | grind)"
  let mut cs : Array String := hyps
  if fnMode || steps.isEmpty then
    for f in out do for g in out do
      if f.text != g.text || out.size == 1 then
        cs := cs.push s!"fun x => ({paren f.text} x, {paren g.text} x)"
    for f in into do for g in into do
      if f.text != g.text || into.size == 1 then
        cs := cs.push s!"Sum.elim {paren f.text} {paren g.text}"
    cs := cs ++ #["Prod.fst", "Prod.snd", "Sum.inl", "Sum.inr", "Subtype.val", "fun _ => ()", "Empty.elim"]
    for f in out do cs := cs.push s!"Set.rangeFactorization {paren f.text}"
  if !fnMode then
    for f in out do for g in out do
      if f.text != g.text || out.size == 1 then
        cs := cs ++ #[s!"{ns}prod.lift {paren f.text} {paren g.text}", s!"{ns}pullback.lift {paren f.text} {paren g.text} {side}"]
    for f in out do
      cs := cs ++ #[s!"{ns}equalizer.lift {paren f.text} {side}", s!"{ns}kernel.lift _ {paren f.text} {side}"]
    for f in into do for g in into do
      if f.text != g.text || into.size == 1 then
        cs := cs ++ #[s!"{ns}coprod.desc {paren f.text} {paren g.text}", s!"{ns}pushout.desc {paren f.text} {paren g.text} {side}"]
    for f in into do
      cs := cs ++ #[s!"{ns}coequalizer.desc {paren f.text} {side}", s!"{ns}cokernel.desc _ {paren f.text} {side}"]
    cs := cs ++ (#["prod.fst", "prod.snd", "coprod.inl", "coprod.inr", "pullback.fst _ _", "pullback.snd _ _",
      "pushout.inl _ _", "pushout.inr _ _", "equalizer.ι _ _", "coequalizer.π _ _", "kernel.ι _", "cokernel.π _",
      "terminal.from _", "initial.to _"].map (ns ++ ·))
  return cs

/-- Maps out of the hypotheses in scope that say an object is terminal or initial. -/
def fromHyps : TermElabM (Array String) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.userName.hasMacroScopes then continue
    -- by name: this file does not import `Mathlib.CategoryTheory.Limits`
    match (← instantiateMVars d.type).getAppFn.constName? with
    | some `CategoryTheory.Limits.IsTerminal => out := out.push s!"{d.userName}.from _"
    | some `CategoryTheory.Limits.IsInitial => out := out.push s!"{d.userName}.to _"
    | _ => pure ()
  return out

/-! ## Commuting cells -/

abbrev Pt := Float × Float

private def area (ps : Array Pt) : Float := Id.run do
  let mut s := 0
  for h : i in [0:ps.size] do
    let p := ps[i]
    let q := ps[(i + 1) % ps.size]!
    s := s + (p.1 * q.2 - q.1 * p.2)
  return s.abs / 2

private def inside (ps : Array Pt) (p : Pt) : Bool := Id.run do
  let mut c := false
  for h : i in [0:ps.size] do
    let a := ps[i]
    let b := ps[(i + 1) % ps.size]!
    if (a.2 > p.2) != (b.2 > p.2) && p.1 < (b.1 - a.1) * (p.2 - a.2) / (b.2 - a.2) + a.1 then c := !c
  return c

/-- The two paths a ⟳ at `at_` sits between: the smallest cell of the picture around that point. -/
def cellAt (ls : Array Line) (steps : Array Step) (at_ : Pt) : Option (Path × Path) := Id.run do
  let objs := ls.filterMap fun l => if l.item.kind == "obj" then some l.item else none
  let pos (n : String) : Pt := match objs.find? (·.id == some n) with
    | some o => (o.row.getD 0, o.col.getD 0)
    | none => (0, 0)
  let names := objs.filterMap (·.id)
  let mut best : Option (Float × Path × Path) := none
  for a in names do
    for b in names do
      if a == b then continue
      let ps := paths steps a b 4
      for h : i in [0:ps.size] do
        for j in [i+1:ps.size] do
          let p := ps[i]
          let q := ps[j]!
          -- a cell: the two paths meet only at their ends
          let inner (r : Path) := (r.extract 0 (r.size - 1)).map (·.tgt)
          if (inner p).any (inner q).contains || p.any (fun s => q.any (·.k == s.k)) then continue
          let poly := (#[a] ++ inner p ++ #[b] ++ (inner q).reverse).map pos
          let c : Pt := (poly.foldl (· + ·.1) 0 / poly.size.toFloat, poly.foldl (· + ·.2) 0 / poly.size.toFloat)
          let d := Float.sqrt ((c.1 - at_.1) ^ 2 + (c.2 - at_.2) ^ 2)
          let A := area poly
          let within := if A < 0.001 then d < 0.4 else inside poly at_
          let score := (if within then 0 else 1000) + A + d / 100
          if best.all (score < ·.1) then best := some (score, p, q)
  return best.map (·.2)

/-- Proofs to try of `l = r`, the plainest first. `known` are the proofs of the other cells. -/
def proofs (fnMode : Bool) (known : Array String) : Array String := Id.run do
  let haves := String.join (known.toList.mapIdx fun i t => s!"have h{i} := {t}; ")
  let mut ts := #["rfl", "by simp", "by assumption", "by simp [*]"]
  if fnMode then ts := ts ++ #["by funext x; simp", "by funext x; simp [*]", "by ext x <;> simp", "by aesop", "by decide"]
  else
    -- the squares that come with a limit or a colimit
    for c in #["pullback.condition", "pushout.condition", "equalizer.condition _ _", "coequalizer.condition _ _",
        "kernel.condition _", "cokernel.condition _"] do
      ts := ts ++ #[ns ++ c, s!"({ns}{c}).symm"]
    ts := ts ++ #["by aesop_cat", "by grind [CategoryTheory.Category.assoc]", "by ext <;> simp"]
  unless known.isEmpty do
    ts := ts ++ (if fnMode
      then #[s!"by {haves}simp_all", s!"by {haves}grind [Function.comp_assoc]"]
      else #[s!"by {haves}simp_all", s!"by {haves}grind [CategoryTheory.Category.assoc]"])
  return ts

/-- Tries to prove the cell on line `k`. The term, or the equation that was not proved. -/
def solveComm (ls : Array Line) (k : Nat) : TermElabM (Except String String) := do
  let l := ls[k]!
  let steps := stepsOf ls
  let some (p, q) := cellAt ls steps (l.item.row.getD 0, l.item.col.getD 0)
    | return .error "there are no two paths of bound arrows around it"
  -- the longer path on the left, which is the way a simp lemma reads
  let (p, q) := if p.size < q.size then (q, p) else (p, q)
  let eq := s!"{p.text} = {q.text}"
  let known := ls.filterMap fun l => if l.item.kind == "comm" && l.item.state == .ok then l.term? else none
  let base := ls.filter fun l => l.item.kind == "obj" || l.item.kind == "hom"
  for t in proofs (p.all (isFunction ·.how)) known do
    let term := s!"({t} : {eq})"
    if (← lastState (base.push { l with term? := some term })) == .ok then return .ok term
  return .error s!"could not prove {eq}"

/-! ## The search -/

/-- Fills what it can. The lines, and a note for everything it could not settle. -/
def solve (title : String) (start : Array Line) : TermElabM (Array Line × Array String) := do
  let mut ls := start
  let mut notes : Array String := #[]
  let refresh (ls : Array Line) : TermElabM (Array Line) := do
    let some s ← check (render title ls) | return ls
    return ls.mapIdx fun i l => { l with item := (s.items[i]?).getD l.item }
  -- objects: what the arrows at them say
  for k in [0:ls.size] do
    let l := ls[k]!
    unless l.item.kind == "obj" && l.item.state == .hole do continue
    let ends := ls.flatMap fun h =>
      if h.item.kind != "hom" then #[] else
      (if h.item.src == l.item.id then h.item.dom.toArray else #[]) ++ (if h.item.tgt == l.item.id then h.item.cod.toArray else #[])
    let ends := ends.foldl (fun a x => if a.contains x then a else a.push x) #[]
    let mut found := false
    for e in ends do
      if found then break
      let ls' ← refresh (ls.set! k { l with term? := some e })
      if ls'[k]!.item.state == .ok && ls'.all fun x => x.item.state != .mismatch then
        ls := ls'
        found := true
    unless found do
      notes := notes.push <| if ends.isEmpty then s!"object {l.item.id.getD ""}: no bound arrow says what it is"
        else s!"object {l.item.id.getD ""}: its arrows disagree: {", ".intercalate ends.toList}"
  -- arrows: composites and universal maps, decided by the cells
  let hyps ← fromHyps
  for k in [0:ls.size] do
    let l := ls[k]!
    unless l.item.kind == "hom" && l.item.state == .hole do continue
    let (some a, some b) := (l.item.src, l.item.tgt) | continue
    let label := s!"arrow {a} → {b}"
    let isObj (n : String) (x : Line) := x.item.kind == "obj" && x.item.id == some n
    let (some la, some lb) := (ls.find? (isObj a), ls.find? (isObj b)) | continue
    if la.term?.isNone || lb.term?.isNone then
      notes := notes.push s!"{label}: an end of it is not known"
      continue
    let steps := stepsOf ls
    let objs := ls.filterMap fun l => if l.item.kind == "obj" then l.item.id else none
    let cands := universal steps a b objs hyps ++ (paths steps a b).map (·.text)
    let mut fits : Array String := #[]
    for c in cands do
      if fits.contains c then continue
      let small := if a == b then #[la] else #[la, lb]
      if (← lastState (small.push { l with term? := some c })) == .ok then fits := fits.push c
    -- the cells that some choice of this arrow would prove
    let cells := (Array.range ls.size).filter fun j => ls[j]!.item.kind == "comm" && ls[j]!.item.state == .hole
    let mut best : Option (Nat × String) := none
    if fits.size > 1 && !cells.isEmpty then
      for c in fits do
        let ls' := ls.set! k { l with term? := some c, item := { l.item with state := .ok, how := some (((steps[0]?).map (·.how)).getD "function") } }
        let mut n := 0
        for j in cells do
          let around := cellAt ls' (stepsOf ls') (ls[j]!.item.row.getD 0, ls[j]!.item.col.getD 0)
          if around.any fun (p, q) => (p ++ q).any (·.k == k) then
            if (← solveComm ls' j).toOption.isSome then n := n + 1
        if n > 0 && best.all (n > ·.1) then best := some (n, c)
    let pick := match best, fits with
      | some (_, c), _ => some c
      | none, #[c] => some c
      | none, _ => none
    match pick with
    | some c => ls ← refresh (ls.set! k { l with term? := some c })
    | none => notes := notes.push <| if fits.isEmpty then s!"{label}: no composite of drawn arrows and no universal map fits"
        else s!"{label}: {fits.size} maps fit, and no cell says which: {"; ".intercalate fits.toList}"
  -- cells: twice, so that one proved late helps one tried early
  let mut open_ : Array (Nat × String) := #[]
  for _ in [0:2] do
    open_ := #[]
    for k in [0:ls.size] do
      let l := ls[k]!
      unless l.item.kind == "comm" && l.item.state == .hole do continue
      match ← solveComm ls k with
      | .ok t => ls := ls.set! k { l with term? := some t, item := { l.item with state := .ok } }
      | .error why => open_ := open_.push (k, why)
    if open_.isEmpty then break
  notes := notes ++ open_.map fun (k, why) => s!"cell at ({(ls[k]!).item.row.getD 0}, {(ls[k]!).item.col.getD 0}): {why}"
  return (ls, notes)

/-- The lines of a diagram, from its syntax and the report on it. -/
def linesOf (stx : Syntax) (s : Spec) : Array Line :=
  stx[2].getArgs.mapIdx fun i item => Id.run do
    let last := item[item.getNumArgs - 1]
    let bound := last.getNumArgs == 2 && last[0].isToken ":=" 
    let src (x : Syntax) : String := ((x.unsetTrailing.reprint).getD "").trimAscii.toString
    let head := if bound then src (item.setArg (item.getNumArgs - 1) mkNullNode) else src item
    return { head, term? := if bound then some (src last[1]) else none, item := (s.items[i]?).getD default }

end Solve

@[command_elab diagramSolve] def elabDiagramSolve : CommandElab := fun stx => runTermElabM fun _ => do
  -- the same diagram, as the plain command reads it
  let plain := (mkNode ``diagramCmd #[mkAtomFrom stx[0] "diagram ", stx[1], stx[2]])
  let some (.ok s) ← Solve.quietly (do return (← elabSpec plain).spec) (heartbeats := 200000)
    | throwErrorAt stx[0] "this diagram does not elaborate"
  let (ls, notes) ← Solve.solve s.title (Solve.linesOf plain s)
  let text := Solve.render s.title ls
  let some s' ← Solve.check text | throwErrorAt stx[0] "the solved diagram does not read back:\n{text}"
  report stx { json := (toJson s').setObjVal! "source" text |>.setObjVal! "notes" (toJson notes), objs := #[], arrows := #[] }
  unless notes.isEmpty do
    logWarningAt stx[0] m!"left open:\n{"\n".intercalate notes.toList}"
  Lean.Meta.Tactic.TryThis.addSuggestion stx[0] { suggestion := .string text } (origSpan? := stx)

end Diagram
