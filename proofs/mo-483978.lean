import OMAStatements.S_mo_483978

/-!
Source: https://mathoverflow.net/questions/483978
Credit: @Kay0k1

Compact covering K only: an integral monomial character descends to a base monomial exactly when its exponent is divisible by the degree. The circle is expressed in additive angular coordinates modulo one. No Langlands classification.
-/

theorem OMA.solution : type_of% @OMA.S_mo_483978.main := by
  intro d n _
  constructor
  · rintro ⟨m, h⟩
    refine ⟨m, ?_⟩
    by_contra hn
    have hn' : (n : ℝ) - d*m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
    obtain ⟨k, hk⟩ := h (1 / (2 * ((n : ℝ) - d*m)))
    have he : (2 : ℝ) * k = 1 := by
      rw [← hk]
      field_simp
      <;> ring
    have hi : (2 : ℤ) * k = 1 := by exact_mod_cast he
    omega
  · rintro ⟨m, rfl⟩
    exact ⟨m, fun t => ⟨0, by push_cast; ring⟩⟩
