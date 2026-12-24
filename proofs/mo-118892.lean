import OMAStatements.S_mo_118892
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_118892.main := by
  intro Z I _ _ _ S Δ O
  have h : (∑ i, Δ i * ∑ _z : Z, O i) = (Fintype.card Z : ℂ) * ∑ i, Δ i * O i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card Z : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ⟨fun e => mul_left_cancel₀ hc e, fun e => by rw [← e]⟩
