import OMAStatements.S_mo_368825

open OMA.S_mo_368825

theorem OMA.solution : type_of% @OMA.S_mo_368825.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Obj Hom comp id A B u v ha hb
    exact ⟨ha _, hb _⟩
  · intro k G V _ _ _ _
    let e : invSections k G V ≃ₗ[k] V :=
      { toFun := fun s => s.val 1
        invFun := fun v => ⟨fun _ => v, fun _ _ => rfl⟩
        left_inv := by
          intro s
          apply Subtype.ext
          funext g
          have hs : ∀ a b : G, s.val (a * b) = s.val b := s.property
          simpa using (hs g 1).symm
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨⟨e⟩, e.finrank_eq⟩
  · intro k V W _ _ _ _ _ _ _ f a b c d hi hab hbc hcd hde he
    have hr : Module.finrank k V = Module.finrank k W :=
      hab.trans (hbc.trans (hcd.trans (hde.trans he)))
    have hj : Function.Bijective f :=
      ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi⟩
    exact ⟨hj, ⟨LinearEquiv.ofBijective f hj⟩⟩
  · intro k V W _ _ _ _ _ _ _ f h hs
    exact (not_le_of_gt h) (LinearMap.finrank_le_finrank_of_surjective (f := f) hs)
  · intro g1 g2
    simp
  · refine ⟨by decide, ?_⟩
    intro k V W _ _ _ _ _ _ _ f hv hw hs
    have h := LinearMap.finrank_le_finrank_of_surjective (f := f) hs
    rw [hv, hw] at h
    exact Nat.not_succ_le_zero 0 h
