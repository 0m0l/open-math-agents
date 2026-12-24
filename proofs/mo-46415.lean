import OMAStatements.S_mo_46415

open CategoryTheory CategoryTheory.Limits OMA.S_mo_46415

theorem OMA.solution : type_of% @OMA.S_mo_46415.main := by
  intro C _ _ A M B D a π j _ _ _ z
  have criterion : Realises a π j ↔ ∃ s : D ⟶ cokernel a, s ≫ cokernel.desc a π z = j := by
    constructor
    · rintro ⟨N, n, q, _, hq, hn, _, v, hv⟩
      have h : kernel.ι q ≫ n ≫ cokernel.π a = 0 := by
        rw [← Category.assoc, ← hv, Category.assoc, cokernel.condition, comp_zero]
      refine ⟨Abelian.epiDesc q (n ≫ cokernel.π a) h, (cancel_epi q).mp ?_⟩
      rw [← Category.assoc, Abelian.comp_epiDesc, Category.assoc, cokernel.π_desc, hn]
    · rintro ⟨s, hs⟩
      have : Mono s := mono_of_mono_fac hs
      let n := pullback.fst (cokernel.π a) s
      let q := pullback.snd (cokernel.π a) s
      have hc : n ≫ cokernel.π a = q ≫ s := pullback.condition
      refine ⟨_, n, q, inferInstance, inferInstance, ?_, ?_, ?_⟩
      · rw [← hs, ← Category.assoc, ← hc, Category.assoc, cokernel.π_desc]
      · refine ⟨pullback.lift a (0 : A ⟶ D) ?_, pullback.lift_fst _ _ _⟩
        rw [cokernel.condition, zero_comp]
      · have h : (kernel.ι q ≫ n) ≫ cokernel.π a = 0 := by
          rw [Category.assoc, hc, ← Category.assoc, kernel.condition, zero_comp]
        exact ⟨Abelian.monoLift a _ h, Abelian.monoLift_comp a _ h⟩
  refine ⟨criterion, ?_⟩
  intro H _ F _ _
  rw [criterion]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨F.map s, by rw [← F.map_comp, hs]⟩
  · rintro ⟨s, hs⟩
    refine ⟨F.preimage s, F.map_injective ?_⟩
    rw [F.map_comp, F.map_preimage, hs]
