import OMAStatements.S_mo_259096
open OMA.S_mo_259096

-- d is the lift of q on the second coordinate; quotient equalities are checked with
-- Submodule.Quotient.eq and simp, and the kernel is compared elementwise on representatives.
theorem OMA.solution : type_of% @OMA.S_mo_259096.main := by
  intro R M P _ _ _ _ _ q hq f hf S i
  refine ⟨S.liftQ (q ∘ₗ .snd R M P) fun _ ⟨k, h⟩ => h ▸ k.2, fun _ _ => rfl, (injective_iff_map_eq_zero _).2 fun m hm => ?_, ?_, .of_comp (g := fun p => S.mkQ (0, p)) hq, fun ⟨r, hr⟩ => hf ⟨r ∘ₗ S.mkQ ∘ₗ .inr R M P, LinearMap.ext fun k => (congrArg r ((Submodule.Quotient.eq S).2 ⟨k, by simp⟩)).trans (LinearMap.congr_fun hr (f k))⟩⟩
  · obtain ⟨k, hk⟩ := (Submodule.Quotient.mk_eq_zero S).1 hm
    simp [Prod.ext_iff] at hk
    simp [← hk.1, hk.2]
  ext ⟨⟨m, p⟩⟩
  exact ⟨fun ⟨_, h⟩ => h ▸ map_zero q, fun hw => ⟨m + f ⟨p, hw⟩, ((Submodule.Quotient.eq S).2 ⟨⟨p, hw⟩, by simp⟩).symm⟩⟩
