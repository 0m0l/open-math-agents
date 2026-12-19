import OMAStatements.S_mo_299499
open OMA.S_mo_299499 Real

-- The constant 1 extends, so its limit at (π,π,π) within cube would be 4+1-2; cube is not thin there.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299499.main) := fun h => by
  have t := ((h 2 1 4 one_pos one_lt_two (by norm_num) (fun _ => 1) contDiffOn_const (fun _ _ => one_pos) fun _ _ _ => ⟨rfl, rfl⟩).1 ⟨_, contDiff_const, fun _ => one_pos, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩).2 π (.inr rfl)
  have := mem_closure_iff_nhdsWithin_neBot.1 (by simp [cube, closure_prod_eq, closure_Ioo, neg_ne_self, pi_pos.le] : (π, π, π) ∈ closure cube)
  linarith [tendsto_nhds_unique tendsto_const_nhds t]
