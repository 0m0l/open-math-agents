import OMAStatements.S_mo_409886
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409886.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. |zeta'(s)/zeta(s)| <= sum Lambda(n) / n^(Re s) for Re s > 1
    intro s hs
    have hL : LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s =
        -deriv riemannZeta s / riemannZeta s :=
      ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    have hsum : LSeriesSummable (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    rw [show ‖deriv riemannZeta s / riemannZeta s‖ = ‖-deriv riemannZeta s / riemannZeta s‖ by
      rw [neg_div, norm_neg], ← hL]
    unfold LSeries
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖) :=
      hsum.norm
    have hterm_eq : ∀ n : ℕ, ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ =
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    calc ‖∑' n : ℕ, LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖
        ≤ ∑' n : ℕ, ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ = ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
          congr 1; funext n; exact hterm_eq n
  · -- 2. 0 <= Lambda(n) <= log n
    intro n
    exact ⟨ArithmeticFunction.vonMangoldt_nonneg, ArithmeticFunction.vonMangoldt_le_log⟩
  · -- 3. Elementary log log t bounds for t > e
    intro t ht
    have hlog_gt1 : 1 < Real.log t := by
      have := Real.log_lt_log (Real.exp_pos 1) ht
      rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log t := by linarith
    refine ⟨by have : 0 < 1 / Real.log t := one_div_pos.mpr hlog_pos; linarith,
      Real.log_pos hlog_gt1,
      by linarith [Real.log_le_sub_one_of_pos hlog_pos]⟩
