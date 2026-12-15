import OMAStatements.S_mo_458861

open MeasureTheory ProbabilityTheory Filter

namespace OMA.GaussianComposition

private theorem nonintegrable :
    ¬ Integrable (fun x : ℝ => Real.exp (x ^ 2 / 2)) (gaussianReal 0 1) := by
  intro h
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1 : NNReal) ≠ 0)] at h
  have hpdf : ∀ᵐ x ∂(volume : Measure ℝ), gaussianPDF 0 1 x < ⊤ :=
    ae_of_all _ fun x => ENNReal.ofReal_lt_top
  have hd := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) hpdf).mp h
  have heq :
      (fun x : ℝ => (gaussianPDF 0 1 x).toReal • Real.exp (x ^ 2 / 2)) =
        fun _ : ℝ => 1 / Real.sqrt (2 * Real.pi) := by
    funext x
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      smul_eq_mul, gaussianPDFReal_def]
    norm_num
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  rw [heq] at hd
  have hconst : (1 : ℝ) / Real.sqrt (2 * Real.pi) ≠ 0 := by
    exact ne_of_gt (by positivity)
  have hfinite : IsFiniteMeasure (volume : Measure ℝ) :=
    (integrable_const_iff_isFiniteMeasure hconst).mp hd
  have hvol : (volume : Measure ℝ) Set.univ < ⊤ := hfinite.measure_univ_lt_top
  rw [Real.volume_univ] at hvol
  exact (lt_irrefl _ hvol)

end OMA.GaussianComposition

theorem OMA.solution : type_of% @OMA.S_mo_458861.main := by
  refine ⟨memLp_id_gaussianReal 2, fun x => Real.exp (x ^ 2 / 2), ?_, ?_, ?_⟩
  · fun_prop
  · exact OMA.GaussianComposition.nonintegrable
  · intro h
    exact OMA.GaussianComposition.nonintegrable (h.integrable (by norm_num))
