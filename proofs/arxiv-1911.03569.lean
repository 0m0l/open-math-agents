import OMAStatements.S_arxiv_1911_03569
import Mathlib

namespace OMA1911

open OMA.S_arxiv_1911_03569

variable {k E : Type*} [Field k] [Fintype E]

theorem mem_supp (v : E → k) (e : E) : e ∈ coordinateSupport v ↔ v e ≠ 0 := by
  unfold coordinateSupport
  simp

theorem part1 (V : Submodule k (E → k)) (S : Finset E) (h : circuit V S) :
    ∃ v ∈ V, S = coordinateSupport v := by
  obtain ⟨⟨v, hv, hv0, hsub⟩, hmin⟩ := h
  refine ⟨v, hv, ?_⟩
  by_contra hne
  exact hmin _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩) ⟨v, hv, hv0, subset_rfl⟩

theorem part2 (V : Submodule k (E → k)) : ∀ n : ℕ, ∀ v ∈ V, (coordinateSupport v).card = n →
    ∀ e ∈ coordinateSupport v, ∃ S : Finset E, circuit V S ∧ e ∈ S ∧ S ⊆ coordinateSupport v := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv hcard e he
    have hv0 : v ≠ 0 := by
      intro h; rw [mem_supp, h] at he; exact he rfl
    by_cases hc : ∀ T ⊂ coordinateSupport v, ¬ dependent V T
    · exact ⟨_, ⟨⟨v, hv, hv0, subset_rfl⟩, hc⟩, he, subset_rfl⟩
    push Not at hc
    obtain ⟨T, hT, u, hu, hu0, hsubu⟩ := hc
    have hus : coordinateSupport u ⊂ coordinateSupport v := lt_of_le_of_lt hsubu hT
    by_cases heu : e ∈ coordinateSupport u
    · obtain ⟨S, hS, heS, hSu⟩ := ih _ (hcard ▸ Finset.card_lt_card hus) u hu rfl e heu
      exact ⟨S, hS, heS, hSu.trans hus.le⟩
    · obtain ⟨f, hf⟩ : ∃ f, u f ≠ 0 := by
        by_contra h; push Not at h; exact hu0 (funext h)
      have hfv : f ∈ coordinateSupport v := hus.le ((mem_supp u f).mpr hf)
      set w := v - (v f / u f) • u with hw
      have hwV : w ∈ V := V.sub_mem hv (V.smul_mem _ hu)
      have hue : u e = 0 := by
        by_contra h; exact heu ((mem_supp u e).mpr h)
      have hwe : e ∈ coordinateSupport w := by
        rw [mem_supp] at he ⊢
        simp [hw, hue, he]
      have hsw : coordinateSupport w ⊆ (coordinateSupport v).erase f := by
        intro g hg
        rw [mem_supp] at hg
        rw [Finset.mem_erase]
        constructor
        · rintro rfl
          apply hg
          simp [hw]
          field_simp
          ring
        · rw [mem_supp]
          intro hvg
          have hug : u g = 0 := by
            by_contra h
            have := hus.le ((mem_supp u g).mpr h)
            rw [mem_supp] at this
            exact this hvg
          apply hg
          simp [hw, hvg, hug]
      have hlt : (coordinateSupport w).card < n := by
        rw [← hcard]
        calc (coordinateSupport w).card ≤ ((coordinateSupport v).erase f).card :=
              Finset.card_le_card hsw
          _ < (coordinateSupport v).card := Finset.card_erase_lt_of_mem hfv
      obtain ⟨S, hS, heS, hSw⟩ := ih _ hlt w hwV rfl e hwe
      exact ⟨S, hS, heS, hSw.trans (hsw.trans (Finset.erase_subset _ _))⟩

theorem part3 [Infinite k] (V : Submodule k (E → k)) (S : Finset E)
    (hS : ∀ e ∈ S, ∃ u ∈ V, u e ≠ 0 ∧ coordinateSupport u ⊆ S) :
    ∀ T : Finset E, T ⊆ S → ∃ w ∈ V, coordinateSupport w ⊆ S ∧ T ⊆ coordinateSupport w := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨0, V.zero_mem, ?_, Finset.empty_subset _⟩
    intro g hg
    rw [mem_supp] at hg
    exact absurd rfl hg
  | insert e T heT ih =>
    intro hsub
    obtain ⟨w, hw, hwS, hTw⟩ := ih ((Finset.subset_insert e T).trans hsub)
    obtain ⟨u, hu, hue, huS⟩ := hS e (hsub (Finset.mem_insert_self e T))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
      ((insert e T).image (fun g => -(w g) / (u g)))
    refine ⟨w + c • u, V.add_mem hw (V.smul_mem c hu), ?_, ?_⟩
    · intro g hg
      rw [mem_supp] at hg
      by_cases hwg : w g = 0
      · have hug : u g ≠ 0 := by
          intro h; apply hg; simp [hwg, h]
        exact huS ((mem_supp u g).mpr hug)
      · exact hwS ((mem_supp w g).mpr hwg)
    · intro g hg
      rw [mem_supp]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hug : u g = 0
      · have hgT : g ∈ T := by
          rcases Finset.mem_insert.mp hg with h | h
          · subst h; exact absurd hug hue
          · exact h
        have := (mem_supp w g).mp (hTw hgT)
        simpa [hug] using this
      · intro h0
        apply hc
        rw [Finset.mem_image]
        refine ⟨g, hg, ?_⟩
        field_simp
        linear_combination (-1 : k) * h0

end OMA1911

open OMA.S_arxiv_1911_03569 OMA1911 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03569.main := by
  intro k E _ _ V
  refine ⟨fun S hS => part1 V S hS, fun v hv e he => part2 V _ v hv rfl e he, ?_⟩
  intro hinf S hS
  have hS' : ∀ e ∈ S, ∃ u ∈ V, u e ≠ 0 ∧ coordinateSupport u ⊆ S := by
    intro e he
    obtain ⟨C, hC, heC, hCS⟩ := hS e he
    obtain ⟨u, hu, rfl⟩ := part1 V C hC
    exact ⟨u, hu, (mem_supp u e).mp heC, hCS⟩
  obtain ⟨w, hw, h1, h2⟩ := part3 V S hS' S subset_rfl
  exact ⟨w, hw, Finset.Subset.antisymm h1 h2⟩
