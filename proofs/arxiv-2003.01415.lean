import OMAStatements.S_arxiv_2003_01415
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_01415.main := by
  intro X _ _ _ _ c hc μ ν _ _ f x
  have key : ∀ (ρ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure ρ]
      (h : X → ℝ) (B : ℝ), 0 ≤ B → (∀ y, |h y| ≤ B) →
      |-Real.log (∫ y, Real.exp (h y) ∂ρ)| ≤ B := by
    intro ρ _ h B hB hh
    by_cases hi : MeasureTheory.Integrable (fun y => Real.exp (h y)) ρ
    · have hlo : Real.exp (-B) ≤ ∫ y, Real.exp (h y) ∂ρ := by
        have := MeasureTheory.integral_mono (MeasureTheory.integrable_const (Real.exp (-B))) hi
          (fun y => Real.exp_le_exp.2 (by linarith [(abs_le.1 (hh y)).1]))
        simpa using this
      have hhi : ∫ y, Real.exp (h y) ∂ρ ≤ Real.exp B := by
        have := MeasureTheory.integral_mono hi (MeasureTheory.integrable_const (Real.exp B))
          (fun y => Real.exp_le_exp.2 (abs_le.1 (hh y)).2)
        simpa using this
      have hpos : 0 < ∫ y, Real.exp (h y) ∂ρ := lt_of_lt_of_le (Real.exp_pos _) hlo
      have h1 : -B ≤ Real.log (∫ y, Real.exp (h y) ∂ρ) := by
        rw [← Real.log_exp (-B)]; exact Real.log_le_log (Real.exp_pos _) hlo
      have h2 : Real.log (∫ y, Real.exp (h y) ∂ρ) ≤ B := by
        rw [← Real.log_exp B]; exact Real.log_le_log hpos hhi
      rw [abs_le]; constructor <;> linarith
    · rw [MeasureTheory.integral_undef hi]; simp [hB]
  set C := sSup (Set.range c) with hC
  have hcle : ∀ z, c z ≤ C := fun z =>
    le_csSup (isCompact_range c.continuous).bddAbove ⟨z, rfl⟩
  have hC0 : 0 ≤ C := le_trans (hc (x, x)) (hcle (x, x))
  have hf : ∀ y, |f y| ≤ ‖f‖ := fun y => by
    have := f.norm_coe_le_norm y; rwa [Real.norm_eq_abs] at this
  have hf0 : 0 ≤ ‖f‖ := norm_nonneg _
  have hg : ∀ x', |OMA.S_arxiv_2003_01415.softTransform c μ f x'| ≤ ‖f‖ + C := by
    intro x'
    apply key μ _ _ (by linarith)
    intro y
    have h1 := hf y
    have h2 := hc (x', y)
    have h3 := hcle (x', y)
    rw [abs_le] at h1 ⊢; constructor <;> linarith [h1.1, h1.2]
  apply key ν _ _ (by linarith)
  intro y
  have h1 := hg y
  have h2 := hc (x, y)
  have h3 := hcle (x, y)
  rw [abs_le] at h1 ⊢; constructor <;> linarith [h1.1, h1.2]
