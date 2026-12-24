import OMAStatements.S_arxiv_2006_11170

open ProbabilityTheory MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11170.main := by
  intro δ hδ μ η hη
  have hsub : (gaussianReal μ 1).map (fun x => x - μ) = gaussianReal 0 1 := by
    rw [gaussianReal_map_sub_const, sub_self]
  have hmgf : mgf (fun x => x - μ) (gaussianReal μ 1) η = Real.exp (η ^ 2 / 2) := by
    rw [mgf_gaussianReal hsub η]
    simp
  change mgf (fun x => x - μ) (gaussianReal μ 1) η ≤ Real.exp (η ^ 2 / 2)
  exact hmgf.le
