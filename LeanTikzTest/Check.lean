import LeanTikzTest.Harness
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison

/-! What the `diagram` command says of right, unfinished and wrong pictures. -/

open CategoryTheory Limits

section
variable {α β : Type} (f : α → β)

theorem reverse_natural : List.map f ∘ List.reverse = List.reverse ∘ List.map f := by
  funext l; simp [List.map_reverse]

#expect "checked" in
diagram "reverse is natural"
  obj A at (0, 0) := List α
  obj B at (0, 1) := List α
  obj C at (1, 0) := List β
  obj D at (1, 1) := List β
  hom A B := (List.reverse : List α → List α)
  hom A C swap := List.map f
  hom B D := List.map f
  hom C D swap := (List.reverse : List β → List β)
  comm at (0.5, 0.5) := reverse_natural f

-- an arrow drawn the wrong way round
#expect "clash" only "ok ok mismatch" in
diagram "backwards"
  obj A at (0, 0) := α
  obj B at (0, 1) := β
  hom B A := f

-- drawn, not bound
#expect "sketch" only "ok hole hole open" in
diagram "sketch"
  obj A at (0, 0) := α
  obj B at (0, 1)
  hom A A
  hom A B := f

-- a true equation that is not about the picture
#expect "sketch" only "ok ok ok loose" in
diagram "off topic"
  obj A at (0, 0) := α
  obj B at (0, 1) := β
  hom A B := f
  comm at (0, 0.5) := (rfl : 1 + 1 = 2)

-- a ⟳ on a cell that does not commute
theorem not_ne_id : not ≠ id := fun h => by simpa using congrFun h true
#expect "clash" only "ok ok ok mismatch" in
diagram "differs"
  obj A at (0, 0) := Bool
  obj B at (0, 1) := Bool
  hom A B := not
  comm at (0, 0.5) := not_ne_id
end

section
variable {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (η : F ⟶ G) {X Y : C} (f : X ⟶ Y)

#expect "checked" in
diagram "η is natural"
  obj FX at (0, 0) := F.obj X
  obj FY at (0, 1) := F.obj Y
  obj GX at (1, 0) := G.obj X
  obj GY at (1, 1) := G.obj Y
  hom FX FY := F.map f
  hom FX GX swap := η.app X
  hom FY GY := η.app Y
  hom GX GY swap := G.map f
  comm at (0.5, 0.5) := η.naturality f

#expect "checked" in
diagram "a 2-cell"
  obj C at (0, 0) := C
  obj D at (0, 1) := D
  hom F : C D bend 40 := F
  hom G : C D bend -40 swap := G
  cell F G := η
end

/-! The printers. -/

def square : Diagram.Spec := {
  title := "t"
  items := #[
    { kind := "obj", state := .ok, id := "A", row := some 0, col := some 0, term := "ℤ × ℤ" },
    { kind := "obj", state := .ok, id := "B", row := some 0, col := some 1.5, term := "X₁" },
    { kind := "hom", state := .ok, src := "A", tgt := "B", term := "f x", bend := some 30, swap := some true }] }

/-- info: true -/
#guard_msgs in #eval (square.toTikz.splitOn "(1.5,0) {$X_{1}$}").length == 2
/-- info: true -/
#guard_msgs in #eval (square.toTikz.splitOn "\\mathbb{Z}\\times \\mathbb{Z}").length == 2
/-- info: true -/
#guard_msgs in #eval (square.toTikz.splitOn "bend left=30] node[swap] {$f\\ x$}").length == 2
/-- info: true -/
#guard_msgs in #eval (square.toSvg.splitOn "<path").length == 3
