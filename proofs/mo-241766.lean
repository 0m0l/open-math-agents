import OMAStatements.S_mo_241766
import Mathlib

open OMA.S_mo_241766

theorem OMA.solution : type_of% @OMA.S_mo_241766.main := by
  intro α M k hk I _hI
  classical
  have key : (∀ B, M.IsBase B → ∃ b, Represents I B b) ↔ RankTest M I := by
    constructor
    · intro h J A hA hsub
      obtain ⟨B, hB, hAB⟩ := hA.exists_isBase_superset
      obtain ⟨b, hinj, hrange, hmem⟩ := h B hB
      obtain ⟨hfin, hcard⟩ := hk B hB
      have himg : b '' (J : Set (Fin k)) ⊆ B := by
        rintro x ⟨i, _, rfl⟩
        rw [← hrange]
        exact Set.mem_range_self i
      have hA' : A ⊆ B \ (b '' (J : Set (Fin k))) := by
        intro x hx
        refine ⟨hAB hx, ?_⟩
        rintro ⟨i, hi, rfl⟩
        apply (hsub hx).2
        exact Set.mem_iUnion₂.2 ⟨i, Finset.mem_coe.1 hi, hmem i⟩
      have h1 : A.ncard ≤ (B \ (b '' (J : Set (Fin k)))).ncard :=
        Set.ncard_le_ncard hA' (hfin.subset Set.diff_subset)
      have h2 := Set.ncard_diff_add_ncard_of_subset himg hfin
      have h3 : (b '' (J : Set (Fin k))).ncard = J.card := by
        rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
      omega
    · intro h B hB
      obtain ⟨hfin, hcard⟩ := hk B hB
      let t : Fin k → Finset α := fun i => hfin.toFinset.filter (fun x => x ∈ I i)
      have hall : ∀ s : Finset (Fin k), s.card ≤ (s.biUnion t).card := by
        intro s
        have h1 : (B \ ⋃ i ∈ s, I i).ncard ≤ k - s.card :=
          h s _ (hB.indep.subset Set.diff_subset)
            (Set.diff_subset_diff_left hB.subset_ground)
        have h2 := Set.ncard_inter_add_ncard_diff_eq_ncard B (⋃ i ∈ s, I i) hfin
        have h3 : ((s.biUnion t : Finset α) : Set α) = B ∩ ⋃ i ∈ s, I i := by
          ext x
          simp [t] <;> aesop
        have h4 : (s.biUnion t).card = (B ∩ ⋃ i ∈ s, I i).ncard := by
          rw [← h3, Set.ncard_coe_finset]
        have h5 : s.card ≤ k := by
          simpa using s.card_le_univ
        omega
      obtain ⟨f, hf, hft⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
      have hft' : ∀ i, f i ∈ B ∧ f i ∈ I i := by
        intro i
        have := hft i
        simpa [t] using this
      have hsub : Set.range f ⊆ B := by
        rintro x ⟨i, rfl⟩
        exact (hft' i).1
      have hr : (Set.range f).ncard = k := by
        rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin]
      refine ⟨f, hf, ?_, fun i => (hft' i).2⟩
      exact Set.eq_of_subset_of_ncard_le hsub (by omega) hfin
  refine ⟨key, ?_⟩
  constructor
  · intro h
    refine ⟨key.1 (fun B hB => (h B hB).exists), ?_⟩
    intro B hB b hb p hp
    have hb' : Represents I B (b ∘ p) := by
      refine ⟨hb.1.comp p.injective, ?_, hp⟩
      rw [p.surjective.range_comp]
      exact hb.2.1
    have heq : b ∘ p = b := (h B hB).unique hb' hb
    apply Equiv.ext
    intro i
    exact hb.1 (congrFun heq i)
  · rintro ⟨hrank, hrig⟩ B hB
    obtain ⟨b, hb⟩ := key.2 hrank B hB
    refine ⟨b, hb, ?_⟩
    intro b' hb'
    have hex : ∀ i, ∃ j, b j = b' i := by
      intro i
      have : b' i ∈ Set.range b := by
        rw [hb.2.1, ← hb'.2.1]
        exact Set.mem_range_self i
      exact this
    choose f hf using hex
    have finj : Function.Injective f := by
      intro x y hxy
      apply hb'.1
      rw [← hf x, ← hf y, hxy]
    let p : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 finj)
    have hp : p = 1 := by
      apply hrig B hB b hb p
      intro i
      change b (f i) ∈ I i
      rw [hf i]
      exact hb'.2.2 i
    funext i
    have hi : f i = i := by
      have := congrArg (fun q : Equiv.Perm (Fin k) => q i) hp
      simpa [p] using this
    rw [← hf i, hi]
