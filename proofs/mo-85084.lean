import OMAStatements.S_mo_85084
open Filter Set

-- update a k true tends to a as k grows: this gives density, and for a := ⊥ it contradicts local
-- constancy of a continuous F with F = search (which would force F ⊥ = k for large k).
theorem OMA.solution : type_of% @OMA.S_mo_85084.main :=
  have L (a : ℕ → Bool) : Tendsto (fun k => Function.update a k true) atTop (nhds a) :=
    tendsto_pi_nhds.2 fun n => tendsto_const_nhds.congr' <| (eventually_gt_atTop n).mono fun k hk => by simp [hk.ne]
  ⟨by simp, fun a h => ⟨Nat.find_spec h, fun _ => Nat.find_min' h⟩,
    ⟨fun n => (isOpen_discrete {true}).preimage (continuous_apply (A := fun _ => Bool) n),
      fun a => mem_closure_of_tendsto (L a) (.of_forall fun k => mem_iUnion.2 ⟨k, by simp⟩),
      fun h => by simpa using h.ge (mem_univ ⊥)⟩,
    fun ⟨F, hF, hs⟩ => by
      obtain ⟨k, h1, h2⟩ := ((L ⊥).eventually ((hF.isOpen_preimage _ (isOpen_discrete {F ⊥})).mem_nhds rfl) |>.and (eventually_gt_atTop (F ⊥))).exists
      simpa [OMA.S_mo_85084.search, Nat.find_eq_iff, h2.ne] using (hs _ ⟨k, by simp⟩).symm.trans h1⟩
