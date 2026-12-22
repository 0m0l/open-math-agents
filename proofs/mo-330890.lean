import OMAStatements.S_mo_330890
import Mathlib

open Finset OMA.S_mo_330890

lemma OMA.supcount330890 {α : Type*} [Fintype α] [DecidableEq α] (M : Finset α) (r : ℕ) :
    ((univ.powersetCard r).filter (fun T => M ⊆ T)).card ≤
      (Fintype.card α - M.card).choose (r - M.card) := by
  have h1 : ((univ \ M).powersetCard (r - M.card)).card = (Fintype.card α - M.card).choose (r - M.card) := by
    rw [card_powersetCard, card_sdiff_of_subset (subset_univ M), card_univ]
  rw [← h1]
  apply card_le_card_of_injOn (fun T => T \ M)
  · intro T hT
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hT
    simp only [mem_coe, mem_powersetCard]
    refine ⟨sdiff_subset_sdiff (subset_univ T) le_rfl, ?_⟩
    rw [card_sdiff_of_subset hT.2, hT.1.2]
  · intro T1 hT1 T2 hT2 heq
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hT1 hT2
    simp only at heq
    rw [← sdiff_union_of_subset hT1.2, ← sdiff_union_of_subset hT2.2, heq]

lemma OMA.monoimg330890 {α β : Type*} [DecidableEq α] [DecidableEq β] (k : ℕ)
    (c : Finset β → Bool) (g : α → β) (s : Finset α) (hinj : Set.InjOn g s)
    (hmono : Mono k (fun e => c (e.image g)) s) : Mono k c (s.image g) := by
  obtain ⟨b, hb⟩ := hmono
  refine ⟨b, fun e he hek => ?_⟩
  let e' := s.filter (fun a => g a ∈ e)
  have himg : e'.image g = e := by
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp ha).2
    · intro hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp (he hy)
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hy⟩, rfl⟩
  have hcard : e'.card = k := by
    rw [← hek, ← himg, card_image_of_injOn (hinj.mono (fun a ha => (mem_filter.mp ha).1))]
  have := hb e' (filter_subset _ _) hcard
  simp only [himg] at this
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_330890.main := by
  intro k n hk hkn
  classical
  have hmem : ∀ {V : Type} [Fintype V] (c : Finset V → Bool) (M : Finset V),
      M ∈ monoSets k n c ↔ M.card = n ∧ Mono k c M := by
    intro V _ c M
    unfold monoSets
    simp [mem_filter, mem_powersetCard]
  constructor
  · intro R N hnR hRN hR c
    have hcover : ∀ T ∈ (univ : Finset (Fin N)).powersetCard R, ∃ M ∈ monoSets k n c, M ⊆ T := by
      intro T hT
      have hTc : T.card = R := (mem_powersetCard.mp hT).2
      let emb := T.orderEmbOfFin hTc
      obtain ⟨s, hs, hmono⟩ := hR (fun e => c (e.image emb))
      refine ⟨s.image emb, (hmem c _).mpr ⟨?_, ?_⟩, ?_⟩
      · rw [card_image_of_injective _ emb.injective, hs]
      · exact OMA.monoimg330890 k c emb s (emb.injective.injOn) hmono
      · intro y hy
        obtain ⟨i, _, rfl⟩ := mem_image.mp hy
        exact T.orderEmbOfFin_mem hTc i
    calc N.choose R = ((univ : Finset (Fin N)).powersetCard R).card := by
          rw [card_powersetCard, card_univ, Fintype.card_fin]
      _ ≤ ((monoSets k n c).biUnion
            (fun M => ((univ : Finset (Fin N)).powersetCard R).filter (fun T => M ⊆ T))).card := by
          apply card_le_card
          intro T hT
          obtain ⟨M, hM, hMT⟩ := hcover T hT
          exact mem_biUnion.mpr ⟨M, hM, mem_filter.mpr ⟨hT, hMT⟩⟩
      _ ≤ ∑ M ∈ monoSets k n c,
            (((univ : Finset (Fin N)).powersetCard R).filter (fun T => M ⊆ T)).card := card_biUnion_le
      _ ≤ ∑ M ∈ monoSets k n c, (N - n).choose (R - n) := by
          apply sum_le_sum
          intro M hM
          have hMc := ((hmem c M).mp hM).1
          have := OMA.supcount330890 M R
          rwa [Fintype.card_fin, hMc] at this
      _ = _ := by rw [sum_const, smul_eq_mul]
  · intro h hnot m
    obtain ⟨c0, hc0⟩ : ∃ c0 : Finset (Fin h) → Bool, ∀ s : Finset (Fin h), s.card = n → ¬ Mono k c0 s := by
      unfold RamseyAt at hnot
      push_neg at hnot
      exact hnot
    refine ⟨fun e => c0 (e.image Prod.fst), ?_⟩
    let P : Finset (Finset (Fin h × Fin m)) := (univ : Finset (Fin h)).biUnion
      (fun i => (({i} : Finset (Fin h)) ×ˢ (univ : Finset (Fin m))).powersetCard 2)
    have hPcard : P.card ≤ h * m.choose 2 := by
      calc P.card ≤ ∑ i : Fin h, ((({i} : Finset (Fin h)) ×ˢ (univ : Finset (Fin m))).powersetCard 2).card :=
            card_biUnion_le
        _ = h * m.choose 2 := by simp [card_powersetCard, card_product]
    have hP2 : ∀ e ∈ P, e.card = 2 := by
      intro e he
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
      exact (mem_powersetCard.mp hi).2
    have hcover : ∀ s ∈ monoSets k n (fun e => c0 (e.image Prod.fst)), ∃ e ∈ P, e ⊆ s := by
      intro s hs
      obtain ⟨hs1, hsm⟩ := (hmem _ s).mp hs
      by_contra hno
      push_neg at hno
      have hinj : Set.InjOn Prod.fst (s : Set (Fin h × Fin m)) := by
        intro a ha b hb hab
        by_contra hne
        apply hno {a, b} (mem_biUnion.mpr ⟨a.1, mem_univ _, mem_powersetCard.mpr ⟨?_, card_pair hne⟩⟩)
        · exact insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩
        · intro y hy
          rcases mem_insert.mp hy with rfl | hy
          · exact mem_product.mpr ⟨mem_singleton_self _, mem_univ _⟩
          · rw [mem_singleton.mp hy]
            exact mem_product.mpr ⟨mem_singleton.mpr hab.symm, mem_univ _⟩
      apply hc0 (s.image Prod.fst) (by rw [card_image_of_injOn hinj, hs1])
      exact OMA.monoimg330890 k c0 Prod.fst s hinj hsm
    calc (monoSets k n (fun e => c0 (e.image Prod.fst))).card
        ≤ (P.biUnion (fun e => ((univ : Finset (Fin h × Fin m)).powersetCard n).filter
            (fun T => e ⊆ T))).card := by
          apply card_le_card
          intro s hs
          obtain ⟨e, he, hes⟩ := hcover s hs
          refine mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨?_, hes⟩⟩
          exact mem_powersetCard.mpr ⟨subset_univ _, ((hmem _ s).mp hs).1⟩
      _ ≤ ∑ e ∈ P, (((univ : Finset (Fin h × Fin m)).powersetCard n).filter (fun T => e ⊆ T)).card :=
          card_biUnion_le
      _ ≤ ∑ e ∈ P, (h * m - 2).choose (n - 2) := by
          apply sum_le_sum
          intro e he
          have := OMA.supcount330890 e n
          rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hP2 e he] at this
      _ = P.card * (h * m - 2).choose (n - 2) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hPcard
