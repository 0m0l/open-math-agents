import OMAStatements.S_mo_308587

/-!
Source: https://mathoverflow.net/questions/308587
Credit: @Kay0k1

Necessary quantitative record inequality at the first Robin failure: for each earlier eligible m, the abundancy gain exceeds the threshold times the difference of iterated logs. Uses the actual sum of divisors and an arbitrary threshold (including exp gamma). Does not relate the index to a zeta zero.
-/

open OMA.S_mo_308587

theorem OMA.solution : type_of% @OMA.S_mo_308587.main := by
  intro n A S L h hn m hm hmn
  have h1 := h m hm hmn
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hlog : 1 < Real.log m := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have hm5 : (5040 : ℝ) < m := by exact_mod_cast hm
    linarith [Real.exp_one_lt_d9]
  have hl : 0 < L m := Real.log_pos hlog
  have hs : 0 ≤ S m := by unfold S; positivity
  have ha : 0 < A := pos_of_mul_pos_left (hs.trans_lt h1) hl.le
  have hlt : L m < L n := Real.log_lt_log (show 0 < Real.log m by linarith) (Real.log_lt_log (by positivity) (by exact_mod_cast hmn))
  constructor
  · rw [mul_sub]; linarith
  · exact h1.trans_le ((mul_le_mul_of_nonneg_left hlt.le ha.le).trans hn)
