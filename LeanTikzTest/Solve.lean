import LeanTikzTest.Harness
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-! `diagram?` fills holes, and leaves alone what it cannot decide. -/

open CategoryTheory Limits

section
variable {C : Type*} [Category C] {X Y Z : C} (u : X ⟶ Y) (v : Y ⟶ Z)

-- objects from the arrows at them, an arrow as a composite, and its triangle
#expect "checked" in
diagram? "composite"
  obj A at (0, 0) := X
  obj B at (0, 1)
  obj Z at (1, 1) := Z
  hom A B := u
  hom B Z := v
  hom A Z swap dashed

-- the universal map of a product, with both triangles
variable [HasBinaryProduct X Y] (f : Z ⟶ X) (g : Z ⟶ Y)

#expect "checked" in
diagram? "product"
  obj Z at (0, 1) := Z
  obj P at (1, 1) := X ⨯ Y
  obj X at (1, 0) := X
  obj Y at (1, 2) := Y
  hom Z X swap := f
  hom Z Y := g
  hom Z P dashed
  hom P X := (prod.fst : X ⨯ Y ⟶ X)
  hom P Y swap := (prod.snd : X ⨯ Y ⟶ Y)
  comm at (0.7, 0.6)
  comm at (0.7, 1.4)
end

section
variable {C : Type*} [Category C] {A B C' D E F : C}
  (f : A ⟶ B) (g : B ⟶ C') (f' : D ⟶ E) (g' : E ⟶ F) (a : A ⟶ D) (b : B ⟶ E) (c : C' ⟶ F)
  (h₁ : f ≫ b = a ≫ f') (h₂ : g ≫ c = b ≫ g')

-- pasting: two squares, and the outer rectangle drawn as two arrows
#expect "checked" in
diagram? "two squares"
  obj A at (0, 0) := A
  obj B at (0, 1) := B
  obj C at (0, 2) := C'
  obj D at (1, 0) := D
  obj E at (1, 1) := E
  obj F at (1, 2) := F
  hom A B := f
  hom B C := g
  hom D E swap := f'
  hom E F swap := g'
  hom A D swap := a
  hom B E := b
  hom C F := c
  comm at (0.5, 0.5) := h₁
  comm at (0.5, 1.5)

#expect "checked" in
diagram? "the rectangle"
  obj A at (0, 0) := A
  obj C at (0, 1) := C'
  obj D at (1, 0) := D
  obj F at (1, 1) := F
  hom A C := f ≫ g
  hom D F swap := f' ≫ g'
  hom A D swap := a
  hom C F := c
  comm at (0.5, 0.5)

-- a square nobody promised commutes stays open
variable (b' : B ⟶ E)
#expect "sketch" only "ok ok ok ok ok ok ok ok hole" in
diagram? "no reason to commute"
  obj A at (0, 0) := A
  obj B at (0, 1) := B
  obj D at (1, 0) := D
  obj E at (1, 1) := E
  hom A B := f
  hom D E swap := f'
  hom A D swap := a
  hom B E := b'
  comm at (0.5, 0.5)
end

section
variable {X Y Z : Type} (f : Z → X) (g : Z → Y)

-- the same product among types
#expect "checked" in
diagram? "pairing"
  obj Z at (0, 1) := Z
  obj P at (1, 1) := X × Y
  obj X at (1, 0) := X
  obj Y at (1, 2) := Y
  hom Z X swap := f
  hom Z Y := g
  hom Z P dashed
  hom P X := (Prod.fst : X × Y → X)
  hom P Y swap := (Prod.snd : X × Y → Y)
  comm at (0.7, 0.6)
  comm at (0.7, 1.4)
end

section
variable {C : Type*} [Category C] {X Y Z W : C} (f : X ⟶ Z) (g : Y ⟶ Z) [HasPullback f g]
  (p : W ⟶ X) (q : W ⟶ Y) (w : p ≫ f = q ≫ g)

#expect "checked" in
diagram? "pullback"
  obj W at (-1, -1) := W
  obj P at (0, 0) := pullback f g
  obj X at (0, 1) := X
  obj Y at (1, 0) := Y
  obj Z at (1, 1) := Z
  hom P X := pullback.fst f g
  hom P Y swap := pullback.snd f g
  hom X Z := f
  hom Y Z swap := g
  hom W X bend 20 := p
  hom W Y bend -20 swap := q
  hom W P dashed
  comm at (0.5, 0.5)
end
