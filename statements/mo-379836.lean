import Mathlib

/-!
Source: https://mathoverflow.net/questions/379836

The proposed enriched functor sends a lax transformation `η : F ⇒ G` of
pseudofunctors to `st(η)`, with components the singleton paths `(η_a)`.
The post uses pseudonatural transformations in the target `2-CAT_lax`.
For an arrow `f` of the source, the naturality cell of `st(η)` at the
singleton path `(f)` is the original naturality cell `η_f`, up to composition
with invertible coherence cells. A 2-cell of the path strictification is a
2-cell between the evaluations of its source and target paths. Thus this
singleton-path cell can be invertible only if `η_f` is invertible.

We state that necessary claim for every lax transformation and every arrow,
in the universes needed for a small source and the bicategory of small
categories as a target. The universal claim in the post includes these
bicategories. The statement concerns the advertised target with
pseudonatural transformations and the specific formula for `st(η)`.
-/

namespace OMA.S_mo_379836

open CategoryTheory

theorem main :
    ∀ (A : Type) (C : Type 1) [Bicategory.{0, 0} A] [Bicategory.{0, 0} C]
      (F G : Pseudofunctor A C) (η : Lax.LaxTrans F.toLax G.toLax)
      (a b : A) (f : a ⟶ b), IsIso (η.naturality f) := by
  sorry

end OMA.S_mo_379836
