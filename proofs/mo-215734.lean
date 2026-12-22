import OMAStatements.S_mo_215734

-- Adapted from the merged proof at upstream commit 4271396052279e720cd947a4f80c161c6a255cda (proofs/mo-215734.lean).
open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215734.main) := by
  intro h
  let P : Measure ℝ := (7 / 16 : ENNReal) • .dirac 0 + (9 / 16 : ENNReal) • .dirac (4 / 3)
  have m : MeasurableSet ({0, 4 / 3} : Set ℝ)ᶜ := (Set.toFinite _).measurableSet.compl
  have hc : P {0, 4 / 3}ᶜ = 0 := by simp [P, Measure.dirac_apply' _ m]
  have : IsProbabilityMeasure P := ⟨by simp [P]; rw [ENNReal.div_add_div_same, show (7 : ENNReal) + 9 = 16 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  obtain ⟨Ω, _, μ, _, X, hm, hP, hs⟩ := h 2 one_le_two P this (by
      rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      · norm_num
      all_goals exact (integrable_dirac (by simp)).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num)))
    (measure_mono_null (fun x hx => by rintro (rfl | rfl) <;> norm_num at hx) hc)
  have hX i : ∀ᵐ ω ∂μ, X i ω ∈ ({0, 4 / 3} : Set ℝ) := by
    rw [ae_iff]
    change μ (X i ⁻¹' ({0, 4 / 3} : Set ℝ)ᶜ) = 0
    rw [← Measure.map_apply (hm i) m, hP i, hc]
  obtain ⟨ω, h0, h1, hs⟩ := ((hX 0).and ((hX 1).and hs)).exists
  simp at h0 h1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> norm_num [h0, h1] at hs
