import OMAStatements.S_mo_410147
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410147.main := by
  intro K σ vol inj μ L E c₁ c₂ hA hμ hσ hE
  have hμ0 : ∀ k, μ k ≠ 0 := fun k h => by
    have := hμ k; rw [h, norm_zero] at this; linarith
  have key : ∀ k (p q : ℝ), ‖(p : ℂ) * μ k + (q : ℂ) * L k‖ ^ 2 =
      ‖μ k‖ ^ 2 * ((p + q * (L k / μ k).re) ^ 2 + (q * (L k / μ k).im) ^ 2) := by
    intro k p q
    have e : (p : ℂ) * μ k + (q : ℂ) * L k = μ k * ((p : ℂ) + (q : ℂ) * (L k / μ k)) := by
      field_simp [hμ0 k]
    rw [e, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq ((p : ℂ) + (q : ℂ) * (L k / μ k)),
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im]
    ring
  have hpl : ∀ k (p q : ℝ), |p + q * (L k / μ k).re| ≤
      OMA.S_mo_410147.peripheralLength (μ k) (L k) p q := by
    intro k p q
    unfold OMA.S_mo_410147.peripheralLength
    have h1 := key k p q
    have h2 : (p + q * (L k / μ k).re) ^ 2 ≤ ‖(p : ℂ) * μ k + (q : ℂ) * L k‖ ^ 2 := by
      rw [h1]
      have h3 : 1 ≤ ‖μ k‖ ^ 2 := by nlinarith [hμ k]
      nlinarith [sq_nonneg (q * (L k / μ k).im), sq_nonneg (p + q * (L k / μ k).re)]
    exact abs_le_of_sq_le_sq' h2 (norm_nonneg _) |> fun h => abs_le.mpr ⟨h.1, h.2⟩
  refine ⟨fun k p q hg hEk => ?_, fun k => ⟨fun p q => ?_, ?_⟩⟩
  · have h6 := (hpl k p q).trans (hE k p q hg hEk)
    refine ⟨h6, fun hq => ?_⟩
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    have e : (p : ℝ) / q + 2 * σ k = (p + q * (L k / μ k).re) / q +
        (2 * σ k - (L k / μ k).re) := by field_simp; ring
    rw [e]
    calc |(p + q * (L k / μ k).re) / q + (2 * σ k - (L k / μ k).re)|
        ≤ |(p + q * (L k / μ k).re) / q| + |2 * σ k - (L k / μ k).re| := abs_add_le _ _
      _ ≤ 6 / |(q : ℝ)| + (c₁ * vol k * inj k ^ (-3 : ℤ) + c₂) := by
          gcongr
          · rw [abs_div]; gcongr
          · exact hσ k
  · unfold OMA.S_mo_410147.surgeryForm OMA.S_mo_410147.peripheralLength
    rw [key, key]
    have hA0 := (hA k).ne'
    field_simp
    ring
  · unfold OMA.S_mo_410147.surgeryForm OMA.S_mo_410147.peripheralLength
    rw [key, key, key]
    have hA0 := (hA k).ne'
    have hm : ‖μ k‖ ≠ 0 := norm_ne_zero_iff.mpr (hμ0 k)
    field_simp
    ring
