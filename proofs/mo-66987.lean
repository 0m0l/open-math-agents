import OMAStatements.S_mo_66987
import Mathlib

open OMA.S_mo_66987 in
theorem OMA.solution : type_of% @OMA.S_mo_66987.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ k m α β
    have h : (α - β) * ∑ j ∈ Finset.range (k + 1), α ^ (k - j) * β ^ j = α ^ (k + 1) - β ^ (k + 1) := by
      have h0 := geom_sum₂_mul β α (k+1)
      have e : ∑ j ∈ Finset.range (k + 1), α ^ (k - j) * β ^ j = ∑ i ∈ Finset.range (k + 1), β ^ i * α ^ (k + 1 - 1 - i) :=
        Finset.sum_congr rfl (fun i _ => by rw [mul_comm, Nat.add_sub_cancel])
      rw [e]
      linear_combination -h0
    refine ⟨h, ?_⟩
    rw [← Finset.mul_sum, ← h]; ring
  · intro K _ k m α β
    have hs : ∑ j ∈ Finset.range (k+1), j = k * (k+1) / 2 := by
      rw [Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
    have hr : ∑ j ∈ Finset.range (k+1), (k - j) = k * (k+1) / 2 := by
      rw [← hs]
      exact Finset.sum_range_reflect (fun j => j) (k+1)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hs, hr, ← mul_pow α β, ← pow_mul, ← pow_add, add_comm]
  · intro R _ A B
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [sym2]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [sym2, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
    · simp [sym2, Matrix.det_fin_three, Matrix.det_fin_two]; ring
    · simp [sym2, Matrix.trace_fin_three, Matrix.trace_fin_two, Matrix.det_fin_two]; ring
  · intro K _ k m z j hj
    rw [← pow_add z, Nat.sub_add_cancel hj, ← sq, ← pow_mul, ← pow_add, add_comm]
