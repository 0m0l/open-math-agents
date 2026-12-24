import Mathlib

/-!
Source: https://mathoverflow.net/questions/366834
Credit: @Kay0k1

Componentwise comparison for the cup map over any commutative ring: pulling a bilinear multiplication back along resolution maps and then linearizing equals precomposition with the tensor comparison. No finiteness assumptions. Does not construct K-flat replacements or determine historical intent.
-/

namespace OMA.S_mo_366834

theorem main :
  ∀ (R A P : Type) [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup P] [Module R P] (e : P →ₗ[R] A) (m : A →ₗ[R] A →ₗ[R] A)
    (u : P →ₗ[R] P →ₗ[R] A), (∀ x y, u x y = m (e x) (e y)) →
    TensorProduct.lift u = (TensorProduct.lift m).comp (TensorProduct.map e e) := by
  sorry

end OMA.S_mo_366834
