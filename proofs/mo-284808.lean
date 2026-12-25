import OMAStatements.S_mo_284808

/-!
Source: https://mathoverflow.net/questions/284808
Credit: @Kay0k1

Split multiplicative Tate model: for monomial maps of exponents a and b with ab = p^n, bound the centered logarithmic differential contribution. No comparison with global heights.
-/

theorem OMA.solution : type_of% @OMA.S_mo_284808.main := by
  intro a b n p ha hb he
  have h := Real.log_mul (show a ≠ 0 by linarith) (show b ≠ 0 by linarith)
  rw [he, Real.log_pow] at h
  have A := Real.log_nonneg ha
  have B := Real.log_nonneg hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩
