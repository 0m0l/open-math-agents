import OMAStatements.S_arxiv_1811_05107
import Mathlib

open PowerSeries OMA.S_arxiv_1811_05107

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05107.main := by
  intro K _ _ P Y h0 hEq
  have key : ∀ n, coeff n (Y - C P) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | k
      · rw [map_sub, h0, coeff_zero_C, sub_self]
      · have hk := congrArg (coeff k) hEq
        have hY : ∀ i, 1 ≤ i → i ≤ k → coeff i Y = 0 := by
          intro i hi1 hik
          have := ih i (by omega)
          rw [map_sub, coeff_C, if_neg (by omega), sub_zero] at this
          exact this
        have hR : coeff k (C X * ((Y - C P) * spectralDerivative Y)) = 0 := by
          rw [coeff_C_mul, coeff_mul, Finset.sum_eq_zero, mul_zero]
          rintro ⟨i, j⟩ hij
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
          show coeff i (Y - C P) * _ = 0
          rw [ih i (by omega), zero_mul]
        have hXY : coeff k (X * derivative (PowerSeries K) Y) = 0 := by
          rcases k with _ | k
          · exact coeff_zero_X_mul _
          · rw [coeff_succ_X_mul, coeff_derivative, hY (k + 1) (by omega) le_rfl, zero_mul]
        rw [hR, map_sub, coeff_C_mul, hXY, mul_zero, sub_zero, coeff_derivative] at hk
        have hne : ((k : PowerSeries K) + 1) ≠ 0 := by
          intro h
          have h2 := congrArg (coeff 0) h
          simp at h2
          exact_mod_cast (Nat.cast_add_one_ne_zero k) h2
        have := (mul_eq_zero.mp hk).resolve_right hne
        rw [map_sub, coeff_C, if_neg (Nat.succ_ne_zero k), sub_zero]
        exact this
  have : Y - C P = 0 := by ext n : 1; rw [key n, map_zero]
  exact sub_eq_zero.mp this
