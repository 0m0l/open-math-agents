import OMAStatements.S_mo_315932

open OMA.S_mo_315932

-- simp computes the fderivs directly (with fderiv.snd); the second part substitutes G and uses
-- LinearMap.submoduleMap, surjective by construction and hence injective by equal finrank.
theorem OMA.solution : type_of% @OMA.S_mo_315932.main :=
  ⟨⟨collapse.contDiff, fun _ => rfl, fun x => ⟨(0, 1, 0), (1, 0, 0), (0, 0, 1), by simp [contactVolume, exterior, contact, du, dx, fderiv.snd]⟩,
    fun p => by simp [show deriv lagrangian = id by ext; unfold lagrangian; simp],
    fun x => by ext <;> simp [contact, collapse, du, dx]⟩,
   fun T F G _ _ h d => by
    subst h
    have s := T.dualMap.submoduleMap_surjective F
    exact ⟨.ofBijective _ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (V := F) (V₂ := F.map T.dualMap) d).2 s, s⟩, fun _ => rfl⟩⟩
