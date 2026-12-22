import OMAStatements.S_mo_458861

open OMA.S_mo_458861
open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_458861.main := by
  refine ⟨memLp_id_gaussianReal' 2 (by norm_num), ?_⟩
  let f : ℝ → ℝ := fun x => Real.exp (x ^ 2 / 2)
  refine ⟨f, by dsimp [f]; fun_prop, ?_⟩
  have hn : ¬ Integrable (f ∘ id) (gaussianReal 0 1) := by
    intro h
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)] at h
    have h' := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp h
    have he : (fun x => (f ∘ id) x * (gaussianPDF 0 1 x).toReal) =
        (fun _ : ℝ => (Real.sqrt (2 * Real.pi))⁻¹) := by
      funext x
      simp only [Function.comp_apply, id_eq, f, toReal_gaussianPDF,
        gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      rw [mul_left_comm, ← Real.exp_add]
      rw [show x ^ 2 / 2 + -(x ^ 2) / 2 = 0 by ring, Real.exp_zero, mul_one]
    rw [he] at h'
    have hc : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by
      positivity
    have hf := (integrable_const_iff_isFiniteMeasure hc).mp h'
    have hh := hf.measure_univ_lt_top
    rw [Real.volume_univ] at hh
    exact (lt_irrefl _) hh
  exact ⟨hn, fun h => hn (h.integrable (by norm_num))⟩
