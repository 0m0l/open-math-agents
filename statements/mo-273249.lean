import Mathlib

/-!
Source: https://mathoverflow.net/questions/273249
Credit: @Kay0k1

Abstract reconstruction up to isomorphism: on any family where isomorphic fundamental groups force equivalent curves, every invariant constant on equivalent curves factors through group isomorphism classes on the realized image. Applies to the isomorphism class of the differential sheaf with its curve, not an effective algorithm or proof of anabelian rigidity.
-/

namespace OMA.S_mo_273249

theorem main :
  ∀ (C G W : Type) (π : C → G) (ω : C → W) (iso : C → C → Prop)
    (s : Setoid G), (∀ x y, s.r (π x) (π y) → iso x y) →
    (∀ x y, iso x y → ω x = ω y) →
    let q := fun x => Quotient.mk s (π x)
    ∃! f : Set.range q → W, ∀ x, f ⟨q x, x, rfl⟩ = ω x := by
  sorry

end OMA.S_mo_273249
