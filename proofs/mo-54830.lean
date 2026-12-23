import OMAStatements.S_mo_54830

open MeasureTheory ProbabilityTheory

-- Conditioning as in #89796. At fixed x the competitors must lie in a product of open rays.
theorem OMA.solution : type_of% @OMA.S_mo_54830.main := by
  intro n a b α β _ _ hα hβ
  have (j : Fin n) : IsProbabilityMeasure (betaMeasure (α j) (β j)) :=
    isProbabilityMeasureBeta (hα j) (hβ j)
  rw [Measure.prod_apply]
  · refine lintegral_congr fun x => ?_
    rw [← Measure.pi_pi]
    congr 1
    ext y
    simp [Set.mem_pi]
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) measurable_fst
