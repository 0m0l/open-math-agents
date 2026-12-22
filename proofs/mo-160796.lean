import OMAStatements.S_mo_160796

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_160796.main := by
  intro α _ base hbase μ ν _ _ hagree U hU
  suffices MeasurableSet U ∧ μ U = ν U from this.2
  induction hU with
  | basic h => exact ⟨hbase _ h, hagree _ h⟩
  | whole => exact ⟨MeasurableSet.univ, by simp⟩
  | complement _ ih =>
    exact ⟨ih.1.compl, by simp only [prob_compl_eq_one_sub ih.1, ih.2]⟩
  | union hd _ ih =>
    refine ⟨MeasurableSet.iUnion fun i => (ih i).1, ?_⟩
    simpa only [measure_iUnion hd (fun i => (ih i).1)] using tsum_congr fun i => (ih i).2
