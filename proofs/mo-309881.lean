import OMAStatements.S_mo_309881

/-!
Source: https://mathoverflow.net/questions/309881
Credit: @Kay0k1

Conditional critical-line bound: a Lipschitz constant D on a zero gap gives gap times peak at most D times half the squared gap. Pointwise throughout the interval; no asymptotic estimate for D.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309881.main := by
  intro a b D hab f ha hb h t ht
  have u := h t ht a ⟨le_rfl, hab.le⟩
  have v := h t ht b ⟨hab.le, le_rfl⟩
  rw [ha, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht.1)] at u
  rw [hb, sub_zero, abs_of_nonpos (sub_nonpos.mpr ht.2)] at v
  have w : 2 * ‖f t‖ ≤ D * (b-a) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left w (sub_nonneg.mpr hab.le)]
