import OMAStatements.S_mo_87082

open Filter OMA.S_mo_87082

theorem OMA.solution : type_of% @OMA.S_mo_87082.main := by
  intro U X _ _ _ _ π _ hπ F hF
  constructor
  · rintro _ ⟨g, hg, rfl⟩
    exact hπ.comp (hF.1 g hg)
  · intro u hu
    choose v hv heq using hu
    obtain ⟨s, f, hs, hf, hconv⟩ := hF.2 v hv
    refine ⟨s, π ∘ f, hs, hπ.comp hf, ?_⟩
    intro K hK r hr
    have h := (hK.image hf.continuous).uniformContinuousAt_of_continuousAt
      π (fun _ _ => hπ.continuous.continuousAt) hr
    filter_upwards [hconv K hK _ h] with n hn
    intro x hx
    change (π (f x), u (s n) x) ∈ r
    rw [← heq (s n)]
    exact (hn x hx) (Set.mem_image_of_mem f hx)
