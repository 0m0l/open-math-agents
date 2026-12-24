import OMAStatements.S_mo_377328

open OMA.S_mo_377328

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377328.main) := by
  intro h
  letI : AddAction CircleGroup PEmpty := { 
    vadd := fun _ x => x
    zero_vadd := fun _ => rfl
    add_vadd := fun _ _ _ => rfl }
  let π : C(PEmpty, PEmpty) := ContinuousMap.id _
  have hp : IsPrincipalCircleBundle π := { 
    continuous_action := continuous_snd
    proj_action := fun _ _ => rfl
    local_trivial := fun x => x.elim }
  obtain ⟨e, c, _, hc⟩ := h PEmpty PEmpty π hp
  have hc0 : c = 0 := by
    ext σ
    exact (σ (stdSimplex.vertex 0)).elim
  rw [hc0, map_zero] at hc
  exact zero_ne_one hc
