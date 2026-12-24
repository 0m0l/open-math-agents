import OMAStatements.S_mo_515635

open OMA.S_mo_515635 Function in
theorem OMA.solution : type_of% @OMA.S_mo_515635.main := by
  refine ⟨fun L P M _ φ => ?_, fun M E => ⟨funext₂ fun x z => propext (Relation.transGen_iff E x z).symm,
    fun s hs x z h => ?_⟩, fun A step => ?_⟩
  · intro F
    refine ⟨fun h => let f : State P M →o _ := ⟨F, h⟩; ⟨_, f.map_lfp, fun _ => f.lfp_le⟩,
      fun n hn => ?_, fun h => dif_neg h⟩
    rw [partialFP, dif_pos ⟨n, hn⟩]
    generalize_proofs h
    rw [← iterate_fixed h.choose_spec n, ← iterate_add_apply, add_comm, iterate_add_apply, iterate_fixed hn]
  · induction h with
    | single e => exact hs _ _ (.inl e)
    | tail _ e ih => exact hs _ _ (.inr ⟨_, ih, e⟩)
  · let s (n : ℕ) : A := Nat.strongRecOn n fun k r => step k fun i => r i i.2
    have e n : s n = step n fun i => s i := Nat.strongRecOn_eq _ n
    exact ⟨s, e, fun t ht => funext fun n => n.strong_induction_on fun n ih => by
      rw [ht, e]; congr 1; exact funext fun i => ih i i.2⟩
