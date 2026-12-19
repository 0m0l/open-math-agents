import OMAStatements.S_mo_485300

open MeasureTheory MeasureTheory.Measure

/-- The Kleisli laws hold for arbitrary measures with the evaluation sigma-algebra. -/
theorem OMA.solution : type_of% @OMA.S_mo_485300.main := by
  intro X Y Z _ _ _
  exact ⟨measurable_dirac, measurable_join, fun _ _ hs => join_apply hs,
    fun _ hf => measurable_bind' hf, fun _ hf => dirac_bind hf,
    fun _ => bind_dirac, fun _ _ _ hf hg => bind_bind hf.aemeasurable hg.aemeasurable⟩
