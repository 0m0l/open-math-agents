import OMAStatements.S_mo_242958

open OMA.S_mo_242958 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_242958.main := by
  have key : ∀ a : Source, d a = 0 → a.2 = 0 := by
    rintro ⟨p, q⟩ h
    have := congrArg Prod.fst h
    simp [d, X_ne_zero] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · intro a h
    have h2 := key a h
    simp [f, h2]
  · rintro ⟨x, y, hx, hy, hdx, hdy, -, -, h0, h1⟩
    obtain ⟨hy0, hy1, -, hy4⟩ := hy
    have hd : y.z.derivative = 0 := by
      have := congrArg Path.dtz hdy
      simp [diff, prod] at this
      obtain ⟨hx0, hx1, hx3, hx4⟩ := hx
      rw [hx0 (by norm_num), hx1 (by norm_num), hx3 (by norm_num), hx4 (by norm_num)] at this
      simpa using this
    have hn := natDegree_eq_zero_of_derivative_eq_zero hd
    have hc := eq_C_of_natDegree_eq_zero hn
    simp only [endpoint, Prod.mk.injEq] at h0 h1
    rw [hc] at h0 h1
    simp at h0 h1
    rw [h0.2] at h1
    exact absurd h1.2 (by norm_num)
  · intro a h
    have h2 := key a h
    have hdvd : (X : ℚ[X]) ^ 2 ∣ a.1 - (C (a.1.coeff 0) + C (a.1.coeff 1) * X) := by
      rw [X_pow_dvd_iff]
      intro n hn
      interval_cases n <;> simp [coeff_X, coeff_C]
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨a.1.coeff 0, a.1.coeff 1, (0, q), ?_⟩
    obtain ⟨p, r⟩ := a
    simp only at h2 hq ⊢
    subst h2
    simp [d]
    linear_combination hq
