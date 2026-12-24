import OMAStatements.S_mo_111199

open OMA.S_mo_111199

theorem OMA.solution : type_of% @OMA.S_mo_111199.main := by
  intro ζ χ h_conj h_fe s hs h1s
  set z : ℂ := ζ (starRingEnd ℂ s) / ζ (1 - s) with hz_def
  have h_conj_sub : starRingEnd ℂ (1 - s) = 1 - starRingEnd ℂ s := by
    simp
  have hz_conj : ζ s / ζ (1 - starRingEnd ℂ s) = starRingEnd ℂ z := by
    rw [hz_def, map_div₀, ← h_conj_sub, h_conj (1 - s), h_conj s]
    simp
  have hgp : gPlus ζ s = z + starRingEnd ℂ z := by
    simp [gPlus, hz_def, hz_conj]
  have hgm : gMinus ζ s = z - starRingEnd ℂ z := by
    simp [gMinus, hz_def, hz_conj]
  have hz_norm : ‖z‖ = ‖χ s‖ := by
    rw [hz_def, norm_div, h_conj s, Complex.norm_conj, h_fe s, norm_mul]
    have h1s_norm : ‖ζ (1 - s)‖ ≠ 0 := norm_ne_zero_iff.mpr h1s
    field_simp [h1s_norm]
  have h_pyth : ‖gPlus ζ s‖ ^ 2 + ‖gMinus ζ s‖ ^ 2 = 4 * ‖χ s‖ ^ 2 := by
    rw [hgp, hgm, ← hz_norm]
    have h1 : ‖z + starRingEnd ℂ z‖ ^ 2 = (2 * z.re) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      ring
    have h2 : ‖z - starRingEnd ℂ z‖ ^ 2 = (2 * z.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      ring
    have h3 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [h1, h2, h3]
    ring
  have h_iff : gMinus ζ s = 0 ↔ ‖gPlus ζ s‖ = 2 * ‖χ s‖ := by
    constructor
    · intro h0
      rw [h0, norm_zero] at h_pyth
      have hsq : ‖gPlus ζ s‖ ^ 2 = (2 * ‖χ s‖) ^ 2 := by linarith
      have hnn1 : 0 ≤ ‖gPlus ζ s‖ := norm_nonneg _
      have hnn2 : 0 ≤ 2 * ‖χ s‖ := by positivity
      nlinarith
    · intro hnorm
      have h0 : ‖gMinus ζ s‖ ^ 2 = 0 := by
        rw [hnorm] at h_pyth
        nlinarith
      have h0' : ‖gMinus ζ s‖ = 0 := by nlinarith [norm_nonneg (gMinus ζ s)]
      exact norm_eq_zero.mp h0'
  have h_crit : s.re = 1 / 2 → gMinus ζ s = 0 ∧ gPlus ζ s = 2 := by
    intro hre
    have heq : starRingEnd ℂ s = 1 - s := by
      apply Complex.ext
      · simp [hre]; norm_num
      · simp
    have hz1 : z = 1 := by
      rw [hz_def, heq, div_self h1s]
    rw [hgm, hgp, hz1]
    simp
    norm_num
  have h_sym_conj : ∀ w : ℂ, gMinus ζ (starRingEnd ℂ w) = 0 ↔ gMinus ζ w = 0 := by
    intro w
    have hneg : gMinus ζ (starRingEnd ℂ w) = -gMinus ζ w := by
      simp [gMinus]
    rw [hneg, neg_eq_zero]
  have h_sym_one_sub : gMinus ζ (1 - s) = 0 ↔ gMinus ζ s = 0 := by
    have hz_ne : z ≠ 0 := by
      rw [hz_def]
      apply div_ne_zero
      · rw [h_conj s]
        exact (map_ne_zero (starRingEnd ℂ)).mpr hs
      · exact h1s
    have hzc_ne : starRingEnd ℂ z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz_ne
    have h1 : ζ (starRingEnd ℂ (1 - s)) / ζ (1 - (1 - s)) = (starRingEnd ℂ z)⁻¹ := by
      rw [h_conj_sub, sub_sub_cancel, ← hz_conj, inv_div]
    have h2 : ζ (1 - s) / ζ (1 - starRingEnd ℂ (1 - s)) = z⁻¹ := by
      rw [h_conj_sub, sub_sub_cancel, hz_def, inv_div]
    have hgm1 : gMinus ζ (1 - s) = (starRingEnd ℂ z)⁻¹ - z⁻¹ := by
      rw [gMinus, h1, h2]
    rw [hgm1, hgm, sub_eq_zero, sub_eq_zero, inv_inj, eq_comm]
  have h_sym_both : gMinus ζ (1 - starRingEnd ℂ s) = 0 ↔ gMinus ζ s = 0 := by
    rw [← h_conj_sub, h_sym_conj (1 - s), h_sym_one_sub]
  exact ⟨h_pyth, h_iff, h_crit, h_sym_conj s, h_sym_one_sub, h_sym_both⟩
