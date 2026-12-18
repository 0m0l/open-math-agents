import OMAReductions.R_wp_bochner_riesz_conjecture_R1_H2_R1

open MeasureTheory
open scoped FourierTransform ENNReal NNReal

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def br {n : ℕ} (δ : ℝ) (f : E n → ℂ) : E n → ℂ :=
  𝓕⁻ (fun ξ : E n => (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 f ξ)

private lemma br_smul {n : ℕ} (δ : ℝ) (c : ℂ) (f : E n → ℂ) :
    br δ (c • f) = c • br δ f := by
  have hF (ξ : E n) : 𝓕 (c • f) ξ = c • 𝓕 f ξ := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only [Pi.smul_apply]
      exact smul_comm _ _ _
  funext x
  unfold br
  rw [Pi.smul_apply, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    dsimp only
    rw [hF]
    simp only [Circle.smul_def, smul_eq_mul]
    ring

private lemma br_zero {n : ℕ} (δ : ℝ) : br δ (0 : E n → ℂ) = 0 := by
  have h := br_smul δ 0 (0 : E n → ℂ)
  simpa only [zero_smul] using h

private lemma cast_enorm (r : ℝ≥0) : ‖((r : ℝ) : ℂ)‖ₑ = (r : ℝ≥0∞) := by
  simp [enorm]

theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1.H1 := by
  intro h n hn p δ hp hδ0 hδ
  obtain ⟨C, hC⟩ := h n hn p δ hp hδ0
    (lt_of_le_of_lt (le_max_left _ _) hδ)
  refine ⟨(C : ℝ≥0), ?_⟩
  intro f
  let P := ENNReal.ofReal p
  let a := eLpNorm (f : E n → ℂ) P volume
  change eLpNorm (br δ f) P volume ≤ ((C : ℝ≥0) : ℝ≥0∞) * a
  by_cases ha : a = 0
  · have hp0 : P ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
    have he := (eLpNorm_eq_zero_iff f.continuous.aestronglyMeasurable hp0).mp ha
    have hf : (f : E n → ℂ) = 0 := Measure.eq_of_ae_eq he f.continuous continuous_const
    rw [hf, br_zero]
    simp [ha]
  · have hat : a ≠ ⊤ := (f.eLpNorm_lt_top P volume).ne
    let r : ℝ≥0 := a.toNNReal
    have hr : (r : ℝ≥0∞) = a := ENNReal.coe_toNNReal hat
    have hr0 : r ≠ 0 := by
      intro he
      apply ha
      simpa [he] using hr.symm
    let c : ℂ := ((r : ℝ) : ℂ)
    let b : ℂ := (((r⁻¹ : ℝ≥0) : ℝ) : ℂ)
    let g : SchwartzMap (E n) ℂ := b • f
    have hgc : (g : E n → ℂ) = b • (f : E n → ℂ) := rfl
    have hg : eLpNorm (g : E n → ℂ) P volume = 1 := by
      rw [hgc, eLpNorm_const_smul]
      change ‖b‖ₑ * a = 1
      rw [cast_enorm, ← hr, ← ENNReal.coe_mul, inv_mul_cancel₀ hr0]
      rfl
    have hcg : c • (g : E n → ℂ) = (f : E n → ℂ) := by
      rw [hgc, smul_smul]
      have hc : c * b = 1 := by
        dsimp [c, b]
        exact_mod_cast mul_inv_cancel₀ hr0
      rw [hc, one_smul]
    have hB := hC g hg
    change eLpNorm (br δ (g : E n → ℂ)) P volume ≤ (C : ℝ≥0∞) at hB
    calc
      eLpNorm (br δ (f : E n → ℂ)) P volume =
          eLpNorm (br δ (c • (g : E n → ℂ))) P volume := by rw [hcg]
      _ = a * eLpNorm (br δ (g : E n → ℂ)) P volume := by
          rw [br_smul, eLpNorm_const_smul, cast_enorm, hr]
      _ ≤ a * (C : ℝ≥0∞) := by gcongr
      _ = ((C : ℝ≥0) : ℝ≥0∞) * a := by rw [mul_comm, ENNReal.coe_natCast]
