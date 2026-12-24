import OMAStatements.S_mo_409886
import Mathlib

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_409886.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have h := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    have e : ‖deriv riemannZeta s / riemannZeta s‖ = ‖LSeries (fun n => (vonMangoldt n : ℂ)) s‖ := by
      rw [h, neg_div, norm_neg]
    rw [e]
    have hsum : LSeriesSummable (fun n => (vonMangoldt n : ℂ)) s := LSeriesSummable_vonMangoldt hs
    have t : ∀ n : ℕ, ‖LSeries.term (fun n => (vonMangoldt n : ℂ)) s n‖ = vonMangoldt n / (n : ℝ) ^ s.re := by
      intro n
      rw [LSeries.norm_term_eq]
      split_ifs with h0
      · subst h0; simp
      · rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    unfold LSeries
    refine (norm_tsum_le_tsum_norm hsum.norm).trans_eq ?_
    exact tsum_congr t
  · intro n
    exact ⟨vonMangoldt_nonneg, vonMangoldt_le_log⟩
  · intro t ht
    have h0 : 0 < t := (Real.exp_pos 1).trans ht
    have h1 : 1 < Real.log t := (Real.lt_log_iff_exp_lt h0).2 ht
    refine ⟨?_, Real.log_pos h1, ?_⟩
    · have : 0 < 1 / Real.log t := by
        have : 0 < Real.log t := by linarith
        positivity
      linarith
    · have := Real.log_le_sub_one_of_pos (show 0 < Real.log t by linarith)
      linarith
