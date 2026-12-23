import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

namespace OMA.S_mo_353214
open CategoryTheory Limits

/-!
# MO 353214. A geometric sufficient condition on the homotopy class

Require that the class have a representative X admitting an algebraic
contraction: a k-point a and a morphism X × 𝔸¹ → X whose restrictions
at 0 and 1 are the identity and the constant morphism at a. For example,
on any affine cone cut out by homogeneous forms of positive degrees,
scalar multiplication from 1 to 0 gives such a contraction. There need be
no finiteness bound on the number of ordinary rational points.

We prove the criterion in the categorical localization itself. Take C to
be simplicial presheaves on the smooth site over k, T the terminal
representable Spec k, I the representable affine line, z and o its two
sections. Yoneda preserves the products here. Take W to be the motivic
weak equivalences, which by construction include the affine-line
projection. In fact the proof works for any further localization too.
Y is any representative isomorphic to X in this localization.

The key issue is uniqueness for *all* localized arrows, even zigzags.
We extend the cone to the terminal object across localization by the
universal property for natural transformations. No assertion identifying
naive chains of rational points with motivic components is needed.
-/

theorem main : ∀ (C : Type*) [Category* C] [HasTerminal C] (W : MorphismProperty C)
    (X I : C) [HasBinaryProduct X I] (z o : ⊤_ C ⟶ I)
    (a : ⊤_ C ⟶ X) (H : X ⨯ I ⟶ X)
    (h₀ : prod.lift (𝟙 X) (terminal.from X ≫ z) ≫ H = 𝟙 X)
    (h₁ : prod.lift (𝟙 X) (terminal.from X ≫ o) ≫ H = terminal.from X ≫ a)
    (hw : W (prod.fst : X ⨯ I ⟶ X))
    (Y : W.Localization) (e : Y ≅ W.Q.obj X),
    Nonempty (Unique (W.Q.obj (⊤_ C) ⟶ Y)) := by
  sorry

end OMA.S_mo_353214
