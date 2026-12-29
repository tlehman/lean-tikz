/-
Copyright (c) 2026 Tobi Lehman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobi Lehman
-/
module

public import Lean.Data.Json
public import Lean.Data.Json.FromToJson

/-!
# The spec of a diagram, and its two printers

The `diagram` command elaborates to a `Spec`: a title and a list of items, each with the state
Lean put it in. A `Spec` is plain data. This file prints it as a standalone LaTeX document
(`Spec.toTikz`) and as SVG (`Spec.toSvg`), and imports nothing of Mathlib, so a program that only
draws can use it alone.
-/

public section

namespace Diagram

open Lean

/-- What Lean found out about one item of a diagram. -/
inductive State where
  /-- bound to a term, and the term fits where it is drawn -/
  | ok
  /-- bound, and it fits, but what the picture says with it is not proved -/
  | loose
  /-- bound, and nothing contradicts it, but one of its ends is not bound yet -/
  | open
  /-- drawn, with no term yet -/
  | hole
  /-- bound to a term that elaborates and does not fit -/
  | mismatch
  /-- the term does not elaborate, or the item names something that is not there -/
  | error
  deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- An item of a diagram, as Lean reported it. Which fields are set depends on `kind`:
`obj`, `hom`, `cell` or `comm`. -/
structure Item where
  kind : String
  state : State
  why : Option String := none
  id : Option String := none
  name : Option String := none
  src : Option String := none
  tgt : Option String := none
  row : Option Float := none
  col : Option Float := none
  term : Option String := none
  type : Option String := none
  tex : Option String := none
  bend : Option Float := none
  swap : Option Bool := none
  dashed : Option Bool := none
  how : Option String := none
  dom : Option String := none
  cod : Option String := none
  /-- for a commuting cell, the items of the two paths it is an equation between -/
  lhs : Option (Array Nat) := none
  rhs : Option (Array Nat) := none
  deriving Inhabited, ToJson, FromJson

/-- A diagram: its title and its items, in the order they were written. -/
structure Spec where
  title : String
  items : Array Item
  deriving Inhabited, ToJson, FromJson

/-- The state of a whole diagram: `empty`, `checked` (every item is `ok`), `sketch` (nothing is
contradicted, something is not settled) or `clash`. -/
def Spec.status (s : Spec) : String :=
  if s.items.isEmpty then "empty"
  else if s.items.any fun i => i.state == .mismatch || i.state == .error then "clash"
  else if s.items.all (·.state == .ok) then "checked"
  else "sketch"

/-- `"3 checked, 1 unbound"` -/
def Spec.tally (s : Spec) : String :=
  let words : List (State × String) :=
    [(.ok, "checked"), (.loose, "unproved"), (.open, "open"), (.hole, "unbound"),
     (.mismatch, "does not fit"), (.error, "error")]
  let parts := words.filterMap fun (st, w) =>
    let n := (s.items.filter (·.state == st)).size
    if n == 0 then none else some s!"{n} {w}"
  if parts.isEmpty then "nothing drawn" else ", ".intercalate parts

/-! ## Labels -/

private def texTable : List (String × String) := [
  ("ℤ", "\\mathbb{Z}"), ("ℕ", "\\mathbb{N}"), ("ℚ", "\\mathbb{Q}"), ("ℝ", "\\mathbb{R}"), ("ℂ", "\\mathbb{C}"),
  ("×", "\\times "), ("→", "\\to "), ("←", "\\leftarrow "), ("↔", "\\leftrightarrow "),
  ("⟶", "\\longrightarrow "), ("⥤", "\\Rightarrow "), ("∘", "\\circ "), ("≫", "\\gg "),
  ("⊗", "\\otimes "), ("⊕", "\\oplus "), ("≃", "\\simeq "), ("≅", "\\cong "), ("≌", "\\simeq "),
  ("⨯", "\\times "), ("⨿", "\\amalg "), ("⋙", "\\ggg "),
  ("⁻¹", "^{-1}"), ("⁻", "^{-}"), ("·", "\\cdot "), ("•", "\\bullet "), ("∣", "\\mid "), ("≤", "\\le "),
  ("≥", "\\ge "), ("≠", "\\ne "), ("∀", "\\forall "), ("∃", "\\exists "), ("∧", "\\wedge "),
  ("∨", "\\vee "), ("¬", "\\neg "), ("λ", "\\lambda "), ("↦", "\\mapsto "), ("⟨", "\\langle "),
  ("⟩", "\\rangle "), ("∈", "\\in "), ("⊆", "\\subseteq "), ("∪", "\\cup "), ("∩", "\\cap "),
  ("⊤", "\\top "), ("⊥", "\\bot "), ("𝟙", "\\mathbb{1}"), ("𝟭", "\\mathbb{1}"), ("Λ", "\\Lambda "),
  ("∑", "\\sum "), ("∏", "\\prod "), ("↑", ""), ("⇑", ""), ("α", "\\alpha "), ("β", "\\beta "),
  ("γ", "\\gamma "), ("δ", "\\delta "), ("ε", "\\varepsilon "), ("ζ", "\\zeta "), ("η", "\\eta "),
  ("θ", "\\theta "), ("ι", "\\iota "), ("κ", "\\kappa "), ("μ", "\\mu "), ("ν", "\\nu "),
  ("ξ", "\\xi "), ("π", "\\pi "), ("ρ", "\\rho "), ("σ", "\\sigma "), ("τ", "\\tau "),
  ("φ", "\\varphi "), ("χ", "\\chi "), ("ψ", "\\psi "), ("ω", "\\omega "), ("Γ", "\\Gamma "),
  ("Δ", "\\Delta "), ("Θ", "\\Theta "), ("Σ", "\\Sigma "), ("Φ", "\\Phi "), ("Ψ", "\\Psi "),
  ("Ω", "\\Omega "), ("{", "\\{"), ("}", "\\}"), ("#", "\\#"), ("%", "\\%"), ("&", "\\&"),
  ("$", "\\$"), ("~", "\\sim "), ("\\", "\\backslash "), ("_", "\\_"), ("^", "\\hat{\\ }")]

private def subDigit? (c : Char) : Option Nat :=
  let n := c.toNat
  if 0x2080 ≤ n && n ≤ 0x2089 then some (n - 0x2080) else none

private def wordChar (c : Char) : Bool := c.isAlphanum && c.toNat < 128 || c == '_' || c == '.' || c == '\'' || c == '!' || c == '?'

/-- A pretty-printed Lean term as TeX math: the default label of an item. Good enough for short
terms; `tex r"..."` on the item overrides it. In script size (`script := true`, arrow labels) TeX
drops the space around operators, so it is written out. -/
partial def texify (term : String) (script := false) : String :=
  go term.toList none ""
where
  operandEnd (c : Char) : Bool := wordChar c || c == ')' || c == ']' || (subDigit? c).isSome
  operandStart (c : Char) : Bool := c.isAlphanum && c.toNat < 128 || c == '(' || c == '['
  go (cs : List Char) (prev : Option Char) (out : String) : String :=
    match cs with
    | [] => out
    | '⁻' :: '¹' :: rest => go rest (some ')') (out ++ "^{-1}")
    | c :: rest =>
      if c.isWhitespace then
        let rest := rest.dropWhile (·.isWhitespace)
        let gap :=
          if prev.any operandEnd && rest.head?.any operandStart then "\\ "
          else if script then "\\," else ""
        go rest (some ' ') (out ++ gap)
      else if c.isAlpha && c.toNat < 128 then
        let word := c :: rest.takeWhile wordChar
        let rest := rest.dropWhile wordChar
        let subs := rest.takeWhile (subDigit? · |>.isSome)
        let rest := rest.dropWhile (subDigit? · |>.isSome)
        let sub := String.join (subs.filterMap fun d => (subDigit? d).map toString)
        let w := (String.ofList word).replace "_" "\\_"
        let w := if word.length == 1 then w else "\\mathrm{" ++ w ++ "}"
        go rest word.getLast? (out ++ w ++ if sub.isEmpty then "" else "_{" ++ sub ++ "}")
      else if let some d := subDigit? c then go rest (some c) (out ++ s!"_\{{d}}")
      else if let some (_, t) := texTable.find? (·.1 == c.toString) then go rest (some c) (out ++ t)
      else go rest (some c) (out ++ if c.toNat < 128 then c.toString else "\\text{" ++ c.toString ++ "}")

private def num (x : Float) : String :=
  -- four decimals, with no trailing zeros
  let neg := x < 0
  let n := (x.abs * 10000).round.toUInt64.toNat
  let frac := toString (n % 10000)
  let frac := ("".pushn '0' (4 - frac.length) ++ frac)
  let frac := String.ofList (frac.toList.reverse.dropWhile (· == '0')).reverse
  let s := toString (n / 10000) ++ if frac.isEmpty then "" else "." ++ frac
  if neg && n != 0 then "-" ++ s else s

/-- The label of an item, as TeX math. -/
def Item.label (i : Item) : String :=
  match i.tex with
  | some t => t
  | none =>
    let bound := i.state != .hole && i.state != .error
    match i.kind, i.term with
    | "obj", some t => if bound then texify t else texify (i.id.getD "?")
    | "obj", none => texify (i.id.getD "?")
    | "comm", _ => if i.state == .hole then "\\circlearrowright^{?}" else "\\circlearrowright"
    | _, some t => texify t true
    | _, none => "?"

/-! ## TikZ -/

/-- The `tikzpicture` of a diagram, for a document that loads `amssymb` and TikZ's `cd` library. -/
def Spec.toTikzPicture (s : Spec) : String := Id.run do
  let mut out := "\\begin{tikzpicture}[x=4.2cm,y=2.6cm]\n"
  let mut nodes : List (String × String) := []
  let mut mids : List (String × String) := []
  let mut k := 0
  for i in s.items do
    if i.kind == "obj" then
      let id := i.id.getD ""
      if (nodes.lookup id).isNone then nodes := (id, s!"n{k}") :: nodes
      let box := if i.state == .ok then "" else "[draw, densely dashed, rounded corners=2pt, inner sep=4pt] "
      out := out ++ s!"\\node {box}(n{k}) at ({num (i.col.getD 0)},{num (-(i.row.getD 0))}) \{${i.label}$};\n"
    k := k + 1
  if nodes.isEmpty then out := out ++ "\\path (0,0) rectangle (1,-1);\n"
  let cd := "\\path[commutative diagrams/.cd, every arrow, every label]"
  k := 0
  for i in s.items do
    let bend := i.bend.getD 0
    let swap := if i.swap.getD false then "swap" else ""
    let style := (if i.dashed.getD false then ["dashed"] else []) ++
      (if i.state == .hole then ["/tikz/densely dotted"] else [])
    if i.kind == "hom" then
      if let (some a, some b) := (nodes.lookup (i.src.getD ""), nodes.lookup (i.tgt.getD "")) then
        let shape :=
          if a == b then [s!"/tikz/every loop/.style=\{/tikz/min distance=11mm}, /tikz/loop {if bend < 0 then "below" else "above"}"]
          else if bend != 0 then [s!"/tikz/bend left={num bend}"] else []
        out := out ++ s!"{cd} ({a}) edge[{", ".intercalate (shape ++ style)}] node[{swap}] \{${i.label}$} node[/tikz/auto=false, /tikz/anchor=center, /tikz/pos=0.5, /tikz/inner sep=2pt] (m{k}) \{} ({b});\n"
        if let some n := i.name then
          if (mids.lookup n).isNone then mids := (n, s!"m{k}") :: mids
    else if i.kind == "cell" then
      if let (some a, some b) := (mids.lookup (i.src.getD ""), mids.lookup (i.tgt.getD "")) then
        if a != b then
          let shape := ["/tikz/commutative diagrams/Rightarrow", "/tikz/shorten <=2pt", "/tikz/shorten >=2pt"] ++
            if bend != 0 then [s!"/tikz/bend left={num bend}"] else []
          out := out ++ s!"{cd} ({a}) edge[{", ".intercalate (shape ++ style)}] node[{swap}] \{${i.label}$} ({b});\n"
    else if i.kind == "comm" then
      out := out ++ s!"\\node at ({num (i.col.getD 0)},{num (-(i.row.getD 0))}) \{${i.label}$};\n"
    k := k + 1
  return out ++ "\\end{tikzpicture}\n"

/-- A diagram as a LaTeX document of its own, ready for `pdflatex` or `tectonic`. -/
def Spec.toTikz (s : Spec) : String :=
  "\\documentclass[tikz,border=8pt]{standalone}\n\\usepackage{amsmath,amssymb}\n\\usetikzlibrary{cd}\n\\begin{document}\n" ++
  s.toTikzPicture ++ "\\end{document}\n"

/-! ## SVG

A quick picture with no TeX: Unicode labels, straight and bent arrows. `Spec.toTikz` is the one to
publish. -/

private def esc (s : String) : String :=
  s.replace "&" "&amp;" |>.replace "<" "&lt;" |>.replace ">" "&gt;" |>.replace "\"" "&quot;"

private def Item.plain (i : Item) : String :=
  let t := match i.kind with
    | "comm" => if i.state == .hole then "⟳?" else "⟳"
    | "obj" => if i.state == .ok then i.term.getD (i.id.getD "?") else i.id.getD "?"
    | _ => i.term.getD "?"
  if t.length > 28 then (t.take 27).toString ++ "…" else t

private def State.colour : State → String
  | .ok => "currentColor" | .loose => "#a07000" | .open => "#a07000" | .hole => "#a07000"
  | .mismatch => "#c0392b" | .error => "#c0392b"

/-- An arrow head at `(x, y)`, for a line that arrives there along `(dx, dy)`. Drawn, not a
`marker`, so that it takes the colour of its line in every renderer. -/
private def headAt (x y dx dy : Float) (c : String) : String :=
  let d := max (Float.sqrt (dx * dx + dy * dy)) 0.001
  let (ex, ey) := (dx / d * 7, dy / d * 7)
  s!"<path d=\"M{num (x - ex - ey * 0.55)} {num (y - ey + ex * 0.55)} L {num x} {num y} L {num (x - ex + ey * 0.55)} {num (y - ey - ex * 0.55)}\" fill=\"none\" stroke=\"{c}\"/>\n"

/-- A diagram as SVG. -/
def Spec.toSvg (s : Spec) : String := Id.run do
  let ux := 170.0
  let uy := 105.0
  let pos (i : Item) : Float × Float := (i.col.getD 0 * ux, i.row.getD 0 * uy)
  let placed := s.items.filter fun i => i.kind == "obj" || i.kind == "comm"
  let xs := placed.map (pos · |>.1)
  let ys := placed.map (pos · |>.2)
  let x0 := xs.foldl min (xs[0]?.getD 0) - 90
  let x1 := xs.foldl max (xs[0]?.getD 0) + 90
  let y0 := ys.foldl min (ys[0]?.getD 0) - 50
  let y1 := ys.foldl max (ys[0]?.getD 0) + 50
  let find (n : Option String) := s.items.find? fun i => i.kind == "obj" && i.id == n
  let half (i : Item) : Float := i.plain.length.toFloat * 4.4 + 8
  let text (x y : Float) (c t : String) (size : Nat) : String :=
    s!"<text x=\"{num x}\" y=\"{num y}\" fill=\"{c}\" font-size=\"{size}\" text-anchor=\"middle\" dominant-baseline=\"central\">{esc t}</text>\n"
  let mut out := s!"<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"{num x0} {num y0} {num (x1 - x0)} {num (y1 - y0)}\" width=\"{num (x1 - x0)}\" height=\"{num (y1 - y0)}\" font-family=\"serif\">\n"
  let mut mids : List (String × (Float × Float)) := []
  for i in s.items do
    let c := i.state.colour
    let dash := if i.state == .hole then " stroke-dasharray=\"2 3\"" else if i.dashed.getD false then " stroke-dasharray=\"6 4\"" else ""
    if i.kind == "obj" then
      let (x, y) := pos i
      if i.state != .ok then
        out := out ++ s!"<rect x=\"{num (x - half i)}\" y=\"{num (y - 14)}\" width=\"{num (2 * half i)}\" height=\"28\" rx=\"4\" fill=\"none\" stroke=\"{c}\" stroke-dasharray=\"4 3\"/>\n"
      out := out ++ text x y c i.plain 16
    else if i.kind == "comm" then
      let (x, y) := pos i
      out := out ++ text x y c i.plain 18
    else if i.kind == "hom" then
      if let (some a, some b) := (find i.src, find i.tgt) then
        let (ax, ay) := pos a
        let (bx, bY) := pos b
        let side := if i.swap.getD false then -1.0 else 1.0
        if a.id == b.id then
          out := out ++ s!"<path d=\"M{num (ax - 10)} {num (ay - 14)} C {num (ax - 34)} {num (ay - 58)} {num (ax + 34)} {num (ay - 58)} {num (ax + 10)} {num (ay - 14)}\" fill=\"none\" stroke=\"{c}\"{dash}/>\n" ++ headAt (ax + 10) (ay - 14) (-24) 44 c
          out := out ++ text ax (ay - 56) c i.plain 13
          if let some n := i.name then mids := (n, (ax, ay - 46)) :: mids
        else
          let dx := bx - ax
          let dy := bY - ay
          let d := max (Float.sqrt (dx * dx + dy * dy)) 1
          let (ex, ey) := (dx / d, dy / d)
          -- to the left of the way it goes, in a picture whose y grows downwards
          let (nx, ny) := (ey, -ex)
          let h := Float.tan ((i.bend.getD 0) * 3.14159265 / 180) * d / 2
          -- where the arrow leaves a label: the edge of a box around it
          let trim (i : Item) : Float := min (half i / max ex.abs 0.01) (16 / max ey.abs 0.01)
          let (sx, sy) := (ax + ex * trim a + nx * h * 0.2, ay + ey * trim a + ny * h * 0.2)
          let (tx, ty) := (bx - ex * trim b + nx * h * 0.2, bY - ey * trim b + ny * h * 0.2)
          let (cx, cy) := ((ax + bx) / 2 + nx * h, (ay + bY) / 2 + ny * h)
          let (mx, my) := ((sx + tx) / 4 + cx / 2, (sy + ty) / 4 + cy / 2)
          out := out ++ s!"<path d=\"M{num sx} {num sy} Q {num cx} {num cy} {num tx} {num ty}\" fill=\"none\" stroke=\"{c}\"{dash}/>\n" ++ headAt tx ty (tx - cx) (ty - cy) c
          let off := 11 + nx.abs * i.plain.length.toFloat * 2.6
          out := out ++ text (mx + side * nx * off) (my + side * ny * off) c i.plain 13
          if let some n := i.name then mids := (n, (mx, my)) :: mids
    else if i.kind == "cell" then
      if let (some (ax, ay), some (bx, bY)) := (mids.lookup (i.src.getD ""), mids.lookup (i.tgt.getD "")) then
        let (px, py) := (ax + (bx - ax) * 0.15, ay + (bY - ay) * 0.15)
        let (qx, qy) := (ax + (bx - ax) * 0.85, ay + (bY - ay) * 0.85)
        out := out ++ s!"<path d=\"M{num px} {num py} L {num qx} {num qy}\" fill=\"none\" stroke=\"{c}\" stroke-width=\"2.4\"{dash}/>\n" ++ headAt qx qy (qx - px) (qy - py) c
        out := out ++ text ((ax + bx) / 2 + 16) ((ay + bY) / 2) c i.plain 13
  return out ++ "</svg>\n"

end Diagram
