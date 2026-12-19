import OMAStatements.S_arxiv_2006_11170

open ProbabilityTheory MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11170.main := by
  intro δ hδ μ η hη
  have hmgf : ∫ x, Real.exp (η * x) ∂gaussianReal μ 1 = Real.exp (μ * η + η ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := μ) (v := 1)) η
    simpa [mgf] using h
  have hrew : (fun x : ℝ => Real.exp (η * (x - μ))) =
      fun x : ℝ => Real.exp (-(η * μ)) * Real.exp (η * x) := by
    ext x
    rw [← Real.exp_add]
    ring_nf
  rw [hrew, integral_const_mul, hmgf, ← Real.exp_add]
  exact le_of_eq (by congr 1; ring)
