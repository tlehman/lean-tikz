# lean-tikz

Commutative diagrams in Lean 4 that Lean checks. Every object, arrow and ⟳ in the picture is bound to a term, and the picture is wrong exactly where Lean says it is. It prints as TikZ, for a paper, and as SVG, in the infoview.

```lean
import Mathlib
import LeanTikz
open CategoryTheory Limits

variable {C : Type*} [Category C] {X Y Z : C} [HasBinaryProduct X Y] (f : Z ⟶ X) (g : Z ⟶ Y)

diagram? "X × Y is a product"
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
```

<img src="docs/product.png" width="410" alt="A triangle of arrows from Z to X, to Y and, dashed, to X × Y, labelled prod.lift f g, with a commuting sign in each half.">

Three lines above have no term. `diagram?` found them: the dashed arrow is `prod.lift f g`, and both triangles commute `by simp`. Its "Try this" is the finished block.

## Install

In your `lakefile.toml`:

```toml
[[require]]
name = "LeanTikz"
git = "https://github.com/tlehman/lean-tikz"
rev = "v0.1.0"
```

It is built on Lean and Mathlib v4.37.0.

## The language

| line | what it draws | what Lean checks |
| --- | --- | --- |
| `obj A at (row, col) := t` | an object | `t` elaborates |
| `hom A B := f` | an arrow | `f` goes from the term at `A` to the term at `B` |
| `hom F : A B := f` | an arrow with a name | the same |
| `cell F G := η` | a 2-cell between two named arrows | `η` goes from one arrow's term to the other's |
| `comm at (row, col) := h` | a ⟳ | `h` proves that two paths of arrows drawn here are equal |

`f` can be a function, a bundled map, a morphism, an isomorphism, a functor or an equivalence. Options go before the `:=`: `tex r"..."` (the label), `bend 30`, `swap` (label on the other side), `dashed`. Rows grow downwards.

Every item ends in one state:

- `ok`: it is bound and it fits.
- `loose`: it fits, but what the picture says is not proved. A bare `CategoryStruct` whose laws Lean could not prove is one case, a proof that is not about the arrows drawn is another.
- `hole`: there is no term yet. `open`: an end of it is a hole.
- `mismatch`, `error`: it is wrong, and the message says how.

A diagram whose items are all `ok` is `checked`. Positions, bends and labels are drawing, not mathematics.

## Solving

`diagram?` looks for the holes.

- **Objects** come from the arrows at them.
- **Arrows** come from composites of drawn arrows, and from universal properties: products, pullbacks, equalizers, kernels and their duals, terminal and initial objects, and pairings and case splits of functions. When several maps fit, the one that makes the ⟳s around it provable is taken. If nothing decides, it lists them and leaves the hole.
- **Cells** are proved with `rfl`, `simp`, the condition of a limit, `aesop_cat`, `grind`, and by pasting the cells already proved.

The search is not trusted: what it proposes goes through the same check as a diagram written by hand. It gives up on what it cannot prove, and that is not a proof that a square does not commute.

## From a program

`set_option diagram.json true` logs each report as `⟦diagram⟧{...}`. `Diagram.Spec` reads it back (`FromJson`), and `Spec.toTikz`, `Spec.toTikzPicture` and `Spec.toSvg` print it. `LeanTikz.Spec` imports no Mathlib. A report on `diagram?` also has the solved `source` and the `notes` on what is left.

## Where it comes from

The language was written for [catpad](https://github.com/tlehman/catpad), a category theory notepad, and is extracted from it. [Hypermathica](https://github.com/tlehman/hypermathica) uses it for its diagrams.

Apache License 2.0.
