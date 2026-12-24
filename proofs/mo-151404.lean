import OMAStatements.S_mo_151404

open OMA.S_mo_151404

namespace ReeProof

private theorem perfect (G : Type) [Group G] [IsSimpleGroup G]
    (h : ¬ IsMulCommutative G) : commutator G = ⊤ := by
  exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G) inferInstance).resolve_left
    (fun e => h ((commutator_eq_bot_iff G).mp e))

private theorem lower (n : ℕ) : reeOrder 0 ≤ reeOrder n := by
  unfold reeOrder
  dsimp only
  gcongr <;> omega

end ReeProof

open ReeProof

theorem OMA.solution : type_of% @OMA.S_mo_151404.main := by
  intro Ree inst T orders idx simple noncomm rest
  refine ⟨le_antisymm ?_ ?_, ?_, ?_⟩
  · apply Subgroup.commutator_le.mpr
    intro x _ y _
    simp only [commutatorElement_def, Subgroup.mul_mem_iff_of_index_two idx,
      Subgroup.inv_mem_iff]
    tauto
  · have h := congrArg (Subgroup.map T.subtype) (perfect T noncomm)
    unfold commutator at h
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, T.range_subtype] at h
    exact h ▸ Subgroup.commutator_mono (le_top : T ≤ ⊤) (le_top : T ≤ ⊤)
  · intro n
    haveI := (rest n).1
    exact perfect _ (rest n).2
  · intro n
    refine ⟨fun e => ?_⟩
    have h := T.card_mul_index
    rw [idx, orders, Nat.card_congr e.toEquiv, orders] at h
    have hl := lower n
    have hp : 0 < reeOrder 0 := by norm_num [reeOrder]
    omega
