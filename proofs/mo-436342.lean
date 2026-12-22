import OMAStatements.S_mo_436342
open OMA.S_mo_436342
open MeasureTheory
open scoped ENNReal FourierTransform NNReal

lemma oma436342_zero (f : ℝ → ℂ) (hf : ContDiff ℝ ⊤ f)
    (hc : HasCompactSupport f) : f = 0 := by
  obtain ⟨r, hr⟩ := hc.bddAbove
  have he : f =ᶠ[nhds (r + 1)] 0 := by
    filter_upwards [Ioi_mem_nhds (show r < r + 1 by linarith)] with x hx
    by_contra hn
    exact (not_le_of_gt hx) (hr (subset_closure hn))
  exact hf.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const he

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436342.main) := by
  intro h
  have h0 : (0 : ℝ) ∈ Admissible 1 := by
    refine ⟨le_rfl, 1, by norm_num, ?_⟩
    intro f hf hc
    rw [oma436342_zero f hf hc]
    simp [halfDerivative, l2Norm, Real.fourier_eq, Real.fourierInv_eq]
  have hb : BddBelow (Admissible 1) := ⟨0, fun _ hx ↦ hx.1⟩
  have hh := csInf_le hb h0
  rw [(h 1 zero_lt_one le_rfl).2] at hh
  norm_num at hh
