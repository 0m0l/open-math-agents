import OMAStatements.S_mo_7106

open OMA.S_mo_7106

theorem OMA.solution : type_of% @OMA.S_mo_7106.main := by
  have localExp : IsLocalHomeomorph Complex.exp := by
    intro w
    have hd := (Complex.hasStrictDerivAt_exp w).hasStrictFDerivAt_equiv
      (Complex.exp_ne_zero w)
    exact ⟨hd.toOpenPartialHomeomorph Complex.exp,
      hd.mem_toOpenPartialHomeomorph_source, hd.toOpenPartialHomeomorph_coe.symm⟩
  refine ⟨localExp, ?_, ?_⟩
  · intro w
    obtain ⟨e, hw, he⟩ := localExp w
    rw [he]
    refine ⟨e.target, e.symm, e.open_target, e.map_source hw, e.left_inv hw,
      fun z hz => e.right_inv hz, ?_⟩
    intro z hz
    have hExp : Complex.exp (e.symm z) = z := by
      rw [he]
      exact e.right_inv hz
    have hz₀ : z ≠ 0 := hExp ▸ Complex.exp_ne_zero _
    have hd : HasStrictDerivAt e z (e.symm z) := by
      rw [← he]
      simpa only [hExp] using Complex.hasStrictDerivAt_exp (e.symm z)
    have hs := (e.hasStrictDerivAt_symm hz hz₀ hd).hasDerivAt
    exact ⟨hs, by rw [hs.deriv, mul_inv_cancel₀ hz₀]⟩
  · intro w
    refine ⟨w + 2 * (Real.pi : ℂ) * Complex.I, ?_, Complex.exp_periodic w⟩
    intro h
    have hPeriod : (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 0 :=
      add_left_cancel (h.trans (add_zero w).symm)
    exact (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hPeriod
