import OMAStatements.S_mo_92455

theorem OMA.solution : type_of% @OMA.S_mo_92455.main := by
  intro X Y _ _
  refine ⟨⟨fun p => (ContinuousMap.fst.comp p, ContinuousMap.snd.comp p),
    fun q => q.1.prodMk q.2, fun p => ContinuousMap.ext fun _ => rfl,
    fun q => Prod.ext (ContinuousMap.ext fun _ => rfl) (ContinuousMap.ext fun _ => rfl)⟩,
    fun p t => rfl⟩
