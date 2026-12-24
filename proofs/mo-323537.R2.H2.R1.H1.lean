import OMAReductions.R_mo_323537_R2_H2_R1

theorem OMA.solution : OMA.R_mo_323537_R2_H2_R1.H1 := by
  intro X _ _ hcomp _ _ _
  refine ⟨Fin 0 → ℝ, inferInstance, inferInstance,
    Prod.snd, fun _ => 0, Set.univ,
    uniformContinuous_snd, uniformContinuous_const, hcomp.isCompact_univ,
    fun _ => rfl, fun _ _ _ => rfl, fun _ _ => funext fun i => i.elim0,
    fun x => ⟨0, x, Set.mem_univ x, rfl⟩⟩
