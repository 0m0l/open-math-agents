import OMAStatements.S_mo_91925
import Mathlib
open Matrix Kronecker
open scoped BigOperators
set_option maxHeartbeats 800000 in
 theorem OMA.solution : type_of% @OMA.S_mo_91925.main := by
  intro K P I _ _ _ _ _ h R τ hh H A B hB
  constructor
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hB, Matrix.mul_assoc]
  · have hk : (H ⊗ₖ h) * (A ⊗ₖ (1 : Matrix I I K)) = (H * A) ⊗ₖ h := by
      ext ⟨p,i⟩ ⟨q,j⟩
      simp [Matrix.mul_apply, Matrix.kronecker_apply, Fintype.sum_prod_type,
        Finset.sum_mul, Finset.mul_sum, Matrix.one_apply, mul_assoc, mul_comm, mul_left_comm]
    rw [← Matrix.mul_assoc, hk]
    change (∑ x : (P × I) × I, ∑ y : (P × I) × I,
      ((H * A) ⊗ₖ h) x y * OMA.S_mo_91925.last R y x) =
      τ * (∑ x : P × I, (H * A) x x)
    simp only [Matrix.kronecker_apply, OMA.S_mo_91925.last, Fintype.sum_prod_type]
    simp only [mul_ite, mul_zero]
    simp
    change (∑ p : P, ∑ i : I, ∑ a : I, ∑ j : I, ∑ b : I,
      (H * A) (p,i) (p,j) * h a b * R (j,b) (i,a)) =
      τ * (∑ p : P, ∑ i : I, (H * A) (p,i) (p,i))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, hh]
    simp [mul_comm]
