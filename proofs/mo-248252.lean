import OMAStatements.S_mo_248252
import Mathlib

open Set Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_248252.main := by
  intro S hS
  set P : ℝ[X] := ∏ s ∈ S, (X - C s) with hP
  set Q : ℝ[X] := X + P with hQ
  set N := Q.natDegree + 1 with hN
  let a : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  let b : ℕ → ℝ := fun n => Q.coeff n
  refine ⟨fun x => ∑ n ∈ Finset.range 1, a n * x ^ (n : ℝ),
    fun x => ∑ n ∈ Finset.range N, b n * x ^ ((n : ℝ) - 1), a, b, ?_, ?_, ?_, ?_⟩
  · simp [a]
  · simp only [b, hQ, coeff_add, coeff_X_zero, zero_add]
    rw [coeff_zero_eq_eval_zero, hP, eval_prod]
    rw [Finset.prod_ne_zero_iff]
    intro s hs
    have := (hS hs).1
    simp only [eval_sub, eval_X, eval_C]
    linarith
  · intro x hx
    refine ⟨?_, ?_⟩
    · apply hasSum_sum_of_ne_finset_zero
      intro n hn
      simp only [Finset.mem_range] at hn
      simp [a, show n ≠ 0 by omega]
    · apply hasSum_sum_of_ne_finset_zero
      intro n hn
      simp only [Finset.mem_range] at hn
      have : Q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [b, this]
  · intro x hx
    have hx0 : 0 < x := (hS hx).1
    simp only [Finset.sum_range_one, a, if_pos, Nat.cast_zero, Real.rpow_zero, mul_one]
    have hterm : ∀ n : ℕ, b n * x ^ ((n : ℝ) - 1) = Q.coeff n * x ^ n / x := by
      intro n
      rw [Real.rpow_sub hx0, Real.rpow_natCast, Real.rpow_one]
      simp only [b]
      ring
    simp only [hterm]
    rw [← Finset.sum_div, ← eval_eq_sum_range]
    have hPx : P.eval x = 0 := by
      rw [hP, eval_prod]
      exact Finset.prod_eq_zero hx (by simp)
    rw [hQ, eval_add, eval_X, hPx, add_zero, div_self hx0.ne']
