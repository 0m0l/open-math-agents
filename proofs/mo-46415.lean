import OMAStatements.S_mo_46415

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_46415

theorem OMA.solution : type_of% @OMA.S_mo_46415.main := by
  intro C _ _ A M B D a π j _ _ _ z
  let d := cokernel.desc a π z
  have hd : cokernel.π a ≫ d = π := cokernel.π_desc _ _ _
  have criterion : Realises a π j ↔ ∃ s : D ⟶ cokernel a, s ≫ d = j := by
    constructor
    · rintro ⟨N, n, q, _, hq, hn, _, v, hv⟩
      letI : Epi q := hq
      have hk : kernel.ι q ≫ (n ≫ cokernel.π a) = 0 := by
        rw [← Category.assoc, ← hv, Category.assoc, cokernel.condition, comp_zero]
      let s := Abelian.epiDesc q (n ≫ cokernel.π a) hk
      have hs : q ≫ s = n ≫ cokernel.π a := Abelian.comp_epiDesc q _ _
      refine ⟨s, (cancel_epi q).mp ?_⟩
      rw [← Category.assoc, hs, Category.assoc, hd, hn]
    · rintro ⟨s, hs⟩
      letI : Mono s := ⟨fun f g h => (cancel_mono j).mp (by
        rw [← hs, ← Category.assoc, ← Category.assoc, h])⟩
      let n := pullback.fst (cokernel.π a) s
      let q := pullback.snd (cokernel.π a) s
      have hp : n ≫ cokernel.π a = q ≫ s := pullback.condition
      refine ⟨pullback (cokernel.π a) s, n, q, inferInstance, inferInstance, ?_, ?_, ?_⟩
      · rw [← hd, ← Category.assoc, hp, Category.assoc, hs]
      · have ha : a ≫ cokernel.π a = (0 : A ⟶ D) ≫ s := by simp
        exact ⟨pullback.lift a 0 ha, pullback.lift_fst _ _ _⟩
      · have hk : (kernel.ι q ≫ n) ≫ cokernel.π a = 0 := by
          rw [Category.assoc, hp, ← Category.assoc, kernel.condition, zero_comp]
        exact ⟨Abelian.monoLift a _ hk, Abelian.monoLift_comp a _ hk⟩
  refine ⟨criterion, ?_⟩
  intro H _ F _ _
  rw [criterion]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨F.map s, by rw [← F.map_comp, hs]⟩
  · rintro ⟨s, hs⟩
    refine ⟨F.preimage s, F.map_injective ?_⟩
    rwa [F.map_comp, F.map_preimage]
