import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1

namespace E19H3Leaf
open Finset (mem_filter mem_sdiff mem_erase mem_inter mem_insert mem_singleton mem_univ card_le_card disjoint_left mem_image mem_biUnion card_pair card_sdiff_add_card_inter card_erase_of_mem sum_le_sum mem_of_mem_erase card_pos mem_union sum_const erase_subset sum_congr mem_union_right eq_of_subset_of_card_le mem_union_left inter_subset_right mem_attach card_union_of_disjoint inter_subset_left sum_filter card_insert_of_notMem card_fin card_eq_zero card_sdiff_of_subset sum_add_distrib card_eq_one card_eq_sum_ones card_union_le univ_inter mul_sum not_disjoint_iff add_sum_erase card_singleton exists_mem_ne mem_singleton_self sdiff_subset card_eq_two erase_eq_of_notMem notMem_empty exists_subset_card_eq card_biUnion card_union_add_card_inter mem_insert_self mem_toList sum_comm union_subset sum_le_sum_of_subset_of_nonneg one_lt_card insert_subset_iff card_le_card_of_injOn inter_eq_left inter_eq_right sum_pair sum_singleton sum_union card_univ eq_singleton_iff_unique_mem exists_ne_zero_of_sum_ne_zero sum_eq_zero_iff subset_iff inter_empty empty_inter sdiff_eq_empty_iff_subset card_empty disjoint_iff_inter_eq_empty inter_comm union_empty card_image_of_injOn)

private abbrev Block := Finset (Fin 12)
private abbrev Blocks := Finset Block

private def L3 (L : Blocks) : Blocks :=
  L.filter fun b => 3 ≤ b.card

private def L2 (L : Blocks) : Blocks :=
  L.filter fun e => e.card = 2

private def deg2 (L : Blocks) (v : Fin 12) : ℕ :=
  ((L2 L).filter fun e => v ∈ e).card

private def sdeg (L : Blocks) (v : Fin 12) : ℕ :=
  ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1)

private def excess (b : Block) : ℕ :=
  b.card.choose 2 - 1

private def d3 (L : Blocks) (v : Fin 12) : ℕ :=
  ((L3 L).filter fun b => v ∈ b).card

private def supp3 (L : Blocks) (c3 : ↑(L3 L) → Fin 6) (c : Fin 6) :
    Block :=
  ((L3 L).attach.filter fun b => c3 b = c).biUnion fun b => b.1

private def remEdges (L : Blocks) (N : Fin 6 → Blocks) :
    Blocks :=
  L2 L \ Finset.univ.biUnion N

private def remDeg (L : Blocks) (N : Fin 6 → Blocks)
    (v : Fin 12) : ℕ :=
  ((remEdges L N).filter fun e => v ∈ e).card

private def matchedColors (N : Fin 6 → Blocks) (v : Fin 12) : Finset (Fin 6) :=
  Finset.univ.filter fun c => ∃ e ∈ N c, v ∈ e

private def blockColors (L : Blocks) (c3 : ↑(L3 L) → Fin 6)
    (v : Fin 12) : Finset (Fin 6) :=
  ((L3 L).attach.filter fun b => v ∈ b.1).image c3

private def badColors (L : Blocks) (c3 : ↑(L3 L) → Fin 6)
    (N : Fin 6 → Blocks) (v : Fin 12) : Finset (Fin 6) :=
  blockColors L c3 v ∪ matchedColors N v

private def ValidMatch (L : Blocks) (c3 : ↑(L3 L) → Fin 6)
    (N : Fin 6 → Blocks) : Prop :=
  (∀ c e₁ e₂, e₁ ∈ N c → e₂ ∈ N c → e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
  (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
  (∀ c, ∀ e ∈ N c, e ∈ L2 L ∧
    ∀ (b : Block) (hb : b ∈ L3 L), c3 ⟨b, hb⟩ = c → Disjoint e b)

private def Valid6Match (L : Blocks) (c3 : ↑(L3 L) → Fin 6)
    (N : Fin 6 → Blocks) : Prop :=
  ValidMatch L c3 N ∧ ∀ v : Fin 12, remDeg L N v ≤ 6

private def Valid89Match (L : Blocks) (c3 : ↑(L3 L) → Fin 6)
    (N : Fin 6 → Blocks) : Prop :=
  ValidMatch L c3 N ∧ ∀ v : Fin 12, 8 ≤ deg2 L v → remDeg L N v ≤ 6

private def excess6 (L : Blocks) (N : Fin 6 → Blocks) : ℕ :=
  ∑ v : Fin 12, (remDeg L N v - 6)

private def T6 (L : Blocks) (N : Fin 6 → Blocks) :
    Block :=
  Finset.univ.filter fun v => remDeg L N v = 6

private def yWeight (T : Block) (b : Block) : ℕ :=
  (b ∩ T).card * (if b.card = 3 then 2 else 4)

/-! ## Basic combinatorics and degree identities -/

private lemma deg2_add_sdeg_eq_11 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 12) :
    deg2 L v + sdeg L v = 11 := by
  simpa [deg2, sdeg, L2, L3, Finset.filter_filter] using E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v

private lemma L2_pair_iff (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Fin 12} (huv : u ≠ v) :
    ({u, v} ∈ L2 L) ↔ (∀ b ∈ L3 L, ¬(u ∈ b ∧ v ∈ b)) := by
  constructor
  · intro he b hb hmem
    simp only [L2, L3, mem_filter] at he hb
    have hne : ({u, v} : Block) ≠ b := by
      intro heq
      rw [← heq] at hb
      have hc : ({u, v} : Block).card ≤ 2 := Finset.card_le_two
      omega
    have hinter := hlin {u, v} he.1 b hb.1 hne
    have hsub : ({u, v} : Block) ⊆ {u, v} ∩ b := by
      intro x hx
      simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> exact ⟨by simp, by tauto⟩
    have hc2 : ({u, v} : Block).card = 2 := card_pair huv
    have := card_le_card hsub
    omega
  · intro hno
    rcases hcov u v huv with ⟨e, heL, hu, hv⟩
    have he2 : e.card = 2 := by
      have hs := hsize e heL
      by_contra hne
      have h3 : 3 ≤ e.card := by omega
      exact hno e (mem_filter.mpr ⟨heL, h3⟩) ⟨hu, hv⟩
    have hsub : ({u, v} : Block) ⊆ e := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc2 : ({u, v} : Block).card = 2 := card_pair huv
    have heq : ({u, v} : Block) = e :=
      eq_of_subset_of_card_le hsub (by omega)
    rw [heq]
    exact mem_filter.mpr ⟨heL, he2⟩

private lemma pair_L2_or_L3 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Fin 12} (huv : u ≠ v) :
    ({u, v} ∈ L2 L) ∨ (∃ b ∈ L3 L, u ∈ b ∧ v ∈ b) := by
  by_cases h : ∃ b ∈ L3 L, u ∈ b ∧ v ∈ b
  · exact Or.inr h
  · left
    rw [L2_pair_iff L hsize hlin hcov huv]
    exact fun b hb ⟨hu, hv⟩ => h ⟨b, hb, hu, hv⟩

private lemma deg2_le_9 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    (v : Fin 12) :
    deg2 L v ≤ 9 := by
  have hv : v ∈ (L3 L).biUnion id := hsupp.symm ▸ mem_univ v
  rcases mem_biUnion.mp hv with ⟨b, hb, hvb⟩
  have h1 : b ∈ (L3 L).filter (fun x => v ∈ x) := mem_filter.mpr ⟨hb, hvb⟩
  have hb3 : 3 ≤ b.card := (mem_filter.mp hb).2
  have hs : 2 ≤ sdeg L v := by
    have hle := Finset.single_le_sum (f := fun x : Block => x.card - 1)
      (fun _ _ => Nat.zero_le _) h1
    change b.card - 1 ≤ sdeg L v at hle
    omega
  have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov v
  omega

private lemma full_supp_eq_univ (L : Blocks)
    (hsupp12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12) :
    (L3 L).biUnion id = Finset.univ := by
  have hsub : (L3 L).biUnion id ⊆ Finset.univ := Finset.subset_univ _
  refine eq_of_subset_of_card_le hsub ?_
  simpa [L3] using hsupp12.ge

private lemma d3_ge_one (L : Blocks)
    (hsupp : (L3 L).biUnion id = Finset.univ) (v : Fin 12) :
    1 ≤ d3 L v := by
  have hv : v ∈ (L3 L).biUnion id := hsupp.symm ▸ mem_univ v
  rcases mem_biUnion.mp hv with ⟨b, hb, hvb⟩
  exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hvb⟩⟩

private lemma sdeg_ge_two_mul_d3 (L : Blocks) (v : Fin 12) :
    2 * d3 L v ≤ sdeg L v := by
  unfold d3 sdeg
  calc
    2 * ((L3 L).filter fun b => v ∈ b).card
        = ∑ _b ∈ (L3 L).filter (fun b => v ∈ b), 2 := by simp [sum_const, mul_comm]
    _ ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) := by
      refine sum_le_sum ?_
      intro b hb
      have hb3 : 3 ≤ b.card := (mem_filter.mp (mem_filter.mp hb).1).2
      omega

private lemma d3_eq_one_of_deg2_ge_8 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    {v : Fin 12} (hv : 8 ≤ deg2 L v) :
    d3 L v = 1 := by
  have hd1 := d3_ge_one L hsupp v
  have hs := sdeg_ge_two_mul_d3 L v
  have hsum := deg2_add_sdeg_eq_11 L hsize hlin hcov v
  omega

private lemma unique_block_of_deg2_ge_8 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    {v : Fin 12} (hv : 8 ≤ deg2 L v) :
    ∃ b ∈ L3 L, v ∈ b ∧ (∀ b' ∈ L3 L, v ∈ b' → b' = b) ∧
      (deg2 L v = 9 → b.card = 3) ∧ (deg2 L v = 8 → b.card = 4) := by
  have hd1 := d3_eq_one_of_deg2_ge_8 L hsize hlin hcov hsupp hv
  obtain ⟨b, hb⟩ := card_eq_one.mp hd1
  have hbf : b ∈ (L3 L).filter (fun x => v ∈ x) := by rw [hb]; simp
  obtain ⟨hbL3, hvb⟩ := mem_filter.mp hbf
  have huniq : ∀ b' ∈ L3 L, v ∈ b' → b' = b := by
    intro b' hb' hv'
    have hf : b' ∈ (L3 L).filter (fun x => v ∈ x) := mem_filter.mpr ⟨hb', hv'⟩
    rw [hb, mem_singleton] at hf
    exact hf
  have hsum := deg2_add_sdeg_eq_11 L hsize hlin hcov v
  have hs : sdeg L v = b.card - 1 := by
    unfold sdeg
    rw [hb, sum_singleton]
  refine ⟨b, hbL3, hvb, huniq, ?_, ?_⟩
  · intro h9; omega
  · intro h8; omega

private lemma sum_excess_add_card (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ b ∈ L3 L, excess b + L.card = 66 := by
  have hmain := E19H4Analytic.sum_excess_add_card L hsize hlin hcov
  have h66 : Nat.choose 12 2 = 66 := by decide
  have hsplit := Finset.sum_filter_add_sum_filter_not L (fun b => 3 ≤ b.card) (fun b => b.card.choose 2 - 1)
  have hzero : ∑ b ∈ L.filter (fun b => ¬ 3 ≤ b.card), (b.card.choose 2 - 1) = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    have hs := hsize b (mem_filter.mp hb).1
    have hlt := (mem_filter.mp hb).2
    have h2 : b.card = 2 := by omega
    simp [h2]
  rw [hzero, add_zero] at hsplit
  have hL3 : ∑ b ∈ L3 L, excess b = ∑ b ∈ L, (b.card.choose 2 - 1) := by
    simpa [L3, excess] using hsplit
  rw [hL3]
  simpa only [h66] using hmain

private lemma sum_excess_ge_31 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL35 : L.card ≤ 35) :
    31 ≤ ∑ b ∈ L3 L, excess b := by
  have h := sum_excess_add_card L hsize hlin hcov
  omega

private lemma excess_erase_pentad (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL35 : L.card ≤ 35)
    {B5 : Block} (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5) :
    22 ≤ ∑ b ∈ (L3 L).erase B5, excess b := by
  have h := sum_excess_ge_31 L hsize hlin hcov hL35
  rw [← add_sum_erase _ _ hB5] at h
  have h52 : Nat.choose 5 2 = 10 := by decide
  have hex5 : excess B5 = 9 := by simp [excess, hB5c, h52]
  omega

private lemma sum_choose_two_inter_le_subset (F : Blocks)
    (hlin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (S : Block) :
    ∑ b ∈ F, (b ∩ S).card.choose 2 ≤ S.card.choose 2 := by
  have hcard : ∑ b ∈ F, (b ∩ S).card.choose 2 =
      ∑ b ∈ F, ((b ∩ S).powersetCard 2).card := by
    refine sum_congr rfl ?_
    intro b _
    rw [Finset.card_powersetCard]
  rw [hcard, ← card_biUnion]
  · refine (card_le_card ?_).trans (by rw [Finset.card_powersetCard])
    intro p hp
    rcases mem_biUnion.mp hp with ⟨b, _hb, hp⟩
    rw [Finset.mem_powersetCard] at hp ⊢
    exact ⟨hp.1.trans inter_subset_right, hp.2⟩
  · intro a ha b hb hab
    dsimp [Function.onFun]
    rw [disjoint_left]
    intro p hpa hpb
    rw [Finset.mem_powersetCard] at hpa hpb
    have hsub : p ⊆ a ∩ b := Finset.subset_inter
      (hpa.1.trans inter_subset_left) (hpb.1.trans inter_subset_left)
    have hle := card_le_card hsub
    have hlinab := hlin a ha b hb hab
    omega

private lemma sum_inter_mul_le_prod (F : Blocks)
    (hlin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (A B : Block) (hAB : Disjoint A B) :
    ∑ b ∈ F, (b ∩ A).card * (b ∩ B).card ≤ A.card * B.card := by
  have h1 : ∀ b ∈ F, (b ∩ A).card * (b ∩ B).card = ((b ∩ A) ×ˢ (b ∩ B)).card := by
    intro b _
    rw [Finset.card_product]
  rw [sum_congr rfl h1, ← card_biUnion]
  · refine (card_le_card ?_).trans (by rw [Finset.card_product])
    intro x hx
    rcases mem_biUnion.mp hx with ⟨b, _hb, hx⟩
    simp only [Finset.mem_product, mem_inter] at hx ⊢
    exact ⟨hx.1.2, hx.2.2⟩
  · intro a ha b hb hab
    dsimp [Function.onFun]
    rw [disjoint_left]
    intro x hxa hxb
    simp only [Finset.mem_product, mem_inter] at hxa hxb
    have hne : x.1 ≠ x.2 := by
      intro heq
      rw [heq] at hxa
      exact disjoint_left.mp hAB hxa.1.2 hxa.2.2
    have hsub : ({x.1, x.2} : Block) ⊆ a ∩ b := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hxa.1.1, hxb.1.1⟩
      · exact mem_inter.mpr ⟨hxa.2.1, hxb.2.1⟩
    have hc := card_le_card hsub
    rw [card_pair hne] at hc
    have := hlin a ha b hb hab
    omega

private lemma sum_inter_sdeg (L : Blocks) (T : Block) :
    ∑ b ∈ L3 L, (b ∩ T).card * (b.card - 1) = ∑ v ∈ T, sdeg L v := by
  have h1 : ∀ b ∈ L3 L, (b ∩ T).card * (b.card - 1) = ∑ v ∈ T, (if v ∈ b then b.card - 1 else 0) := by
    intro b _
    have hbt : T.filter (fun v => v ∈ b) = b ∩ T := by
      ext v; simp only [mem_filter, mem_inter]; tauto
    rw [← sum_filter, hbt, sum_const, smul_eq_mul]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl ?_
  intro v _
  rw [sdeg, sum_filter]

private lemma sum_inter_erase_sdeg (L : Blocks) (T : Block)
    {B5 : Block} (hB5 : B5 ∈ L3 L) (hTB5 : Disjoint T B5) :
    ∑ b ∈ (L3 L).erase B5, (b ∩ T).card * (b.card - 1) = ∑ v ∈ T, sdeg L v := by
  rw [← sum_inter_sdeg L T, ← add_sum_erase (L3 L) _ hB5]
  have h0 : B5 ∩ T = ∅ := disjoint_iff_inter_eq_empty.mp hTB5.symm
  simp [h0]

private def yAt (L : Blocks) (B5 : Block) (v : Fin 12) : ℕ :=
  ∑ b ∈ ((L3 L).erase B5).filter (fun b => v ∈ b), (if b.card = 3 then 2 else 4)

private lemma sum_yWeight_eq_sum_yAt (L : Blocks) (T B5 : Block) :
    ∑ b ∈ (L3 L).erase B5, yWeight T b = ∑ v ∈ T, yAt L B5 v := by
  have h1 : ∀ b ∈ (L3 L).erase B5, yWeight T b =
      ∑ v ∈ T, (if v ∈ b then (if b.card = 3 then 2 else 4) else 0) := by
    intro b _
    have hbt : T.filter (fun v => v ∈ b) = b ∩ T := by
      ext v; simp only [mem_filter, mem_inter]; tauto
    rw [yWeight, ← sum_filter, hbt, sum_const, smul_eq_mul]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl ?_
  intro v _
  rw [yAt, sum_filter]

private lemma yAt_le_two_of_sdeg_le_two (L : Blocks) (B5 : Block)
    {v : Fin 12} (hvB5 : v ∉ B5) (hs : sdeg L v ≤ 2) :
    yAt L B5 v ≤ 2 := by
  have hsub : ((L3 L).erase B5).filter (fun b => v ∈ b) = (L3 L).filter (fun b => v ∈ b) := by
    ext b
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hb⟩, hvb⟩; exact ⟨hb, hvb⟩
    · rintro ⟨hb, hvb⟩; exact ⟨⟨by rintro rfl; exact hvB5 hvb, hb⟩, hvb⟩
  rw [yAt, hsub]
  have hle3 : ∀ b ∈ (L3 L).filter (fun b => v ∈ b), b.card = 3 := by
    intro b hb
    have hle := Finset.single_le_sum (f := fun x : Block => x.card - 1)
      (fun _ _ => Nat.zero_le _) hb
    have hb3 : 3 ≤ b.card := (mem_filter.mp (mem_filter.mp hb).1).2
    change b.card - 1 ≤ sdeg L v at hle
    omega
  calc
    ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (if b.card = 3 then 2 else 4)
        = ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) := by
          refine sum_congr rfl ?_
          intro b hb
          rw [hle3 b hb]
          simp
    _ = sdeg L v := rfl
    _ ≤ 2 := hs

private lemma yAt_le_four_of_sdeg_le_four (L : Blocks) (B5 : Block)
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (hne5 : ∀ b ∈ L3 L, b ≠ B5 → b.card ≤ 4)
    {v : Fin 12} (hvB5 : v ∉ B5) (hs : sdeg L v ≤ 4) :
    yAt L B5 v ≤ 4 := by
  have hsub : ((L3 L).erase B5).filter (fun b => v ∈ b) = (L3 L).filter (fun b => v ∈ b) := by
    ext b
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hb⟩, hvb⟩; exact ⟨hb, hvb⟩
    · rintro ⟨hb, hvb⟩; exact ⟨⟨by rintro rfl; exact hvB5 hvb, hb⟩, hvb⟩
  by_cases h4 : ∃ b₀ ∈ ((L3 L).erase B5).filter (fun b => v ∈ b), b₀.card = 4
  · rcases h4 with ⟨b₀, hb₀, hb₀c⟩
    have hunq : ((L3 L).erase B5).filter (fun b => v ∈ b) = {b₀} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hb₀, ?_⟩
      intro b hb
      by_contra hne
      have hsub2 : ({b₀, b} : Blocks) ⊆ (L3 L).filter (fun x => v ∈ x) := by
        rw [← hsub]
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum2 := Finset.sum_le_sum_of_subset (f := fun x : Block => x.card - 1) hsub2
      rw [sum_pair (Ne.symm hne)] at hsum2
      have hb3 : 3 ≤ b.card :=
        (mem_filter.mp (mem_of_mem_erase (mem_filter.mp hb).1)).2
      change (b₀.card - 1) + (b.card - 1) ≤ sdeg L v at hsum2
      omega
    rw [yAt, hunq, sum_singleton, hb₀c]
    norm_num
  · push Not at h4
    have hle3 : ∀ b ∈ ((L3 L).erase B5).filter (fun b => v ∈ b), b.card = 3 := by
      intro b hb
      have hbL3 := mem_erase.mp (mem_filter.mp hb).1
      have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3.2).2
      have hb4 : b.card ≤ 4 := hne5 b hbL3.2 hbL3.1
      have hne4 := h4 b hb
      omega
    rw [yAt]
    calc
      ∑ b ∈ ((L3 L).erase B5).filter (fun b => v ∈ b), (if b.card = 3 then 2 else 4)
          = ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) := by
            rw [← hsub]
            refine sum_congr rfl ?_
            intro b hb
            rw [hle3 b hb]
            simp
      _ = sdeg L v := rfl
      _ ≤ 4 := hs

private lemma remDeg_eq_filter_sdiff (L : Blocks)
    (N : Fin 6 → Blocks) (v : Fin 12) :
    remDeg L N v = ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card := by
  unfold remDeg remEdges L2
  congr 1
  ext e
  simp only [mem_filter, mem_sdiff]
  tauto

private lemma remDeg_add_matched (L : Blocks)
    {c3 : ↑(L3 L) → Fin 6} {N : Fin 6 → Blocks}
    (hV : ValidMatch L c3 N) (v : Fin 12) :
    remDeg L N v + (matchedColors N v).card = deg2 L v := by
  let Mv := (Finset.univ.biUnion N).filter fun e => v ∈ e
  have hsub : Mv ⊆ (L2 L).filter fun e => v ∈ e := by
    intro e he
    rcases mem_filter.mp he with ⟨heU, hve⟩
    rcases mem_biUnion.mp heU with ⟨c, _, heNc⟩
    exact mem_filter.mpr ⟨(hV.2.2 c e heNc).1, hve⟩
  have heq : (remEdges L N).filter (fun e => v ∈ e) = ((L2 L).filter fun e => v ∈ e) \ Mv := by
    ext e
    simp only [remEdges, Mv, mem_filter, mem_sdiff]
    tauto
  have hcard1 : remDeg L N v + Mv.card = deg2 L v := by
    rw [remDeg, heq, card_sdiff_of_subset hsub]
    unfold deg2
    have := card_le_card hsub
    omega
  have hcard2 : (matchedColors N v).card = Mv.card := by
    refine Finset.card_bij (fun c hc => Classical.choose (mem_filter.mp hc).2) ?_ ?_ ?_
    · intro c hc
      have hspec := Classical.choose_spec (mem_filter.mp hc).2
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨c, mem_univ _, hspec.1⟩, hspec.2⟩
    · intro c₁ hc₁ c₂ hc₂ heq_e
      have hs1 := Classical.choose_spec (mem_filter.mp hc₁).2
      have hs2 := Classical.choose_spec (mem_filter.mp hc₂).2
      by_contra hne
      have hdisj := hV.2.1 c₁ c₂ hne
      rw [heq_e] at hs1
      exact disjoint_left.mp hdisj hs1.1 hs2.1
    · intro e he
      rcases mem_filter.mp he with ⟨heU, hve⟩
      rcases mem_biUnion.mp heU with ⟨c, _, heNc⟩
      refine ⟨c, mem_filter.mpr ⟨mem_univ _, ⟨e, heNc, hve⟩⟩, ?_⟩
      have hspec := Classical.choose_spec (⟨e, heNc, hve⟩ : ∃ e' ∈ N c, v ∈ e')
      by_contra hne
      exact disjoint_left.mp (hV.1 c _ _ hspec.1 heNc hne) hspec.2 hve
  omega

private lemma blockColors_card (L : Blocks)
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (v : Fin 12) :
    (blockColors L c3 v).card = d3 L v := by
  unfold blockColors d3
  rw [card_image_of_injOn]
  · refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha
      exact mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩
    · intro a₁ _ a₂ _ h; exact Subtype.ext h
    · intro b hb
      rcases mem_filter.mp hb with ⟨hbL3, hvb⟩
      exact ⟨⟨b, hbL3⟩, mem_filter.mpr ⟨mem_attach _ _, hvb⟩, rfl⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    by_contra hne
    have h1 := (mem_filter.mp ha₁).2
    have h2 := (mem_filter.mp ha₂).2
    exact hc3 a₁ a₂ hne ⟨v, mem_inter.mpr ⟨h1, h2⟩⟩ heq

private lemma blockColors_disj_matchedColors (L : Blocks)
    {c3 : ↑(L3 L) → Fin 6} {N : Fin 6 → Blocks}
    (hV : ValidMatch L c3 N) (v : Fin 12) :
    Disjoint (blockColors L c3 v) (matchedColors N v) := by
  rw [disjoint_left]
  intro c hbc hmc
  rcases mem_image.mp hbc with ⟨⟨b, hbL3⟩, hvb, rfl⟩
  have hvb' : v ∈ b := (mem_filter.mp hvb).2
  rcases (mem_filter.mp hmc).2 with ⟨e, heNc, hve⟩
  have hdisj := (hV.2.2 (c3 ⟨b, hbL3⟩) e heNc).2 b hbL3 rfl
  exact disjoint_left.mp hdisj hve hvb'

private lemma badColors_card (L : Blocks)
    {c3 : ↑(L3 L) → Fin 6} {N : Fin 6 → Blocks}
    (hV : ValidMatch L c3 N)
    (hc3 : ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (v : Fin 12) :
    (badColors L c3 N v).card = d3 L v + (matchedColors N v).card := by
  unfold badColors
  rw [card_union_of_disjoint (blockColors_disj_matchedColors L hV v),
    blockColors_card L c3 hc3 v]

private lemma solve_from_Valid6_forest (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N : Fin 6 → Blocks)
    (hV6 : Valid6Match L c3 N)
    (hforest : ∀ B : Block, B ⊆ T6 L N → B.Nonempty →
      ∃ x ∈ B, ((remEdges L N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine E19H1H2Analytic.color_of_match_absorb_fournier_12 L hsize 6 (by decide) c3 N hc3
    (fun c e₁ he₁ e₂ he₂ h12 => hV6.1.1 c e₁ e₂ he₁ he₂ h12)
    (fun A e he => ((hV6.1.2.2 (c3 A) e he).2 A.1 A.2 rfl).symm) ?_ ?_
  · intro v
    rw [← remDeg_eq_filter_sdiff]
    have := hV6.2 v
    omega
  · intro B hBT6 hBne
    have hBsub : B ⊆ T6 L N := by
      intro v hv
      have hmem := (mem_filter.mp (hBT6 hv)).2
      rw [← remDeg_eq_filter_sdiff] at hmem
      have hr : remDeg L N v = 6 := by omega
      exact mem_filter.mpr ⟨mem_univ _, hr⟩
    simpa [remEdges, L2] using hforest B hBsub hBne

private lemma insert_edge_ValidMatch (L : Blocks)
    {c3 : ↑(L3 L) → Fin 6} {N : Fin 6 → Blocks}
    (hV : ValidMatch L c3 N) (u v : Fin 12) (huv : u ≠ v)
    (he_rem : ({u, v} : Block) ∈ remEdges L N)
    (c : Fin 6) (hc_u : c ∉ badColors L c3 N u) (hc_v : c ∉ badColors L c3 N v) :
    let N' : Fin 6 → Blocks := fun i => if i = c then insert {u, v} (N c) else N i
    ValidMatch L c3 N' ∧
    (∀ w : Fin 12, remDeg L N' w = if w = u ∨ w = v then remDeg L N w - 1 else remDeg L N w) := by
  intro N'
  have heL2 : ({u, v} : Block) ∈ L2 L := (mem_sdiff.mp he_rem).1
  have he_not_in : ({u, v} : Block) ∉ Finset.univ.biUnion N := (mem_sdiff.mp he_rem).2
  have hfree : ∀ e ∈ N c, Disjoint ({u, v} : Block) e := by
    intro e heNc
    rw [disjoint_left]
    intro z hz hze
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hc_u (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ⟨e, heNc, hze⟩⟩))
    · exact hc_v (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ⟨e, heNc, hze⟩⟩))
  have hdisj_b : ∀ (b : Block) (hb : b ∈ L3 L), c3 ⟨b, hb⟩ = c →
      Disjoint ({u, v} : Block) b := by
    intro b hb hcb
    rw [disjoint_left]
    intro z hz hzb
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hc_u (mem_union_left _ (mem_image.mpr
        ⟨⟨b, hb⟩, mem_filter.mpr ⟨mem_attach _ _, hzb⟩, hcb⟩))
    · exact hc_v (mem_union_left _ (mem_image.mpr
        ⟨⟨b, hb⟩, mem_filter.mpr ⟨mem_attach _ _, hzb⟩, hcb⟩))
  have hV' : ValidMatch L c3 N' := by
    refine ⟨?_, ?_, ?_⟩
    · intro i e₁ e₂ he₁ he₂ h12
      by_cases hic : i = c
      · rw [hic] at he₁ he₂
        simp only [N', ↓reduceIte, mem_insert] at he₁ he₂
        rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
        · exact absurd rfl h12
        · exact hfree e₂ he₂
        · exact (hfree e₁ he₁).symm
        · exact hV.1 c e₁ e₂ he₁ he₂ h12
      · simp only [N', if_neg hic] at he₁ he₂
        exact hV.1 i e₁ e₂ he₁ he₂ h12
    · intro c₁ c₂ hne
      by_cases h1 : c₁ = c
      · subst h1
        have h2 : c₂ ≠ c₁ := hne.symm
        simp only [N', ↓reduceIte, if_neg h2, Finset.disjoint_insert_left]
        exact ⟨fun h => he_not_in (mem_biUnion.mpr ⟨c₂, mem_univ _, h⟩), hV.2.1 c₁ c₂ hne⟩
      · by_cases h2 : c₂ = c
        · subst h2
          simp only [N', if_neg h1, ↓reduceIte, Finset.disjoint_insert_right]
          exact ⟨fun h => he_not_in (mem_biUnion.mpr ⟨c₁, mem_univ _, h⟩), hV.2.1 c₁ c₂ hne⟩
        · simp only [N', if_neg h1, if_neg h2]
          exact hV.2.1 c₁ c₂ hne
    · intro i e he
      by_cases hic : i = c
      · subst hic
        simp only [N', ↓reduceIte, mem_insert] at he
        rcases he with rfl | he
        · exact ⟨heL2, hdisj_b⟩
        · exact hV.2.2 i e he
      · simp only [N', if_neg hic] at he
        exact hV.2.2 i e he
  refine ⟨hV', ?_⟩
  have hunion : Finset.univ.biUnion N' = insert ({u, v} : Block) (Finset.univ.biUnion N) := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
    constructor
    · rintro ⟨i, hi⟩
      by_cases hic : i = c
      · rw [hic] at hi; simp at hi; exact hi.elim Or.inl (fun h => Or.inr ⟨c, h⟩)
      · simp only [if_neg hic] at hi; exact Or.inr ⟨i, hi⟩
    · rintro (rfl | ⟨i, hi⟩)
      · exact ⟨c, by simp⟩
      · by_cases hic : i = c
        · subst hic; exact ⟨i, by simp [hi]⟩
        · exact ⟨i, by simp [hic, hi]⟩
  have hrem_eq : remEdges L N' = (remEdges L N).erase {u, v} := by
    ext e
    simp only [remEdges, hunion, mem_sdiff, mem_erase, mem_insert]
    tauto
  intro w
  rw [remDeg, hrem_eq, remDeg]
  by_cases hw : w = u ∨ w = v
  · rw [if_pos hw]
    have hmem : ({u, v} : Block) ∈ (remEdges L N).filter (fun e => w ∈ e) := by
      refine mem_filter.mpr ⟨he_rem, ?_⟩
      rcases hw with rfl | rfl <;> simp
    have hfilt : ((remEdges L N).erase {u, v}).filter (fun e => w ∈ e) =
        ((remEdges L N).filter (fun e => w ∈ e)).erase {u, v} := by
      ext e; simp only [mem_filter, mem_erase]; tauto
    rw [hfilt, card_erase_of_mem hmem]
  · rw [if_neg hw]
    have hfilt : ((remEdges L N).erase {u, v}).filter (fun e => w ∈ e) =
        (remEdges L N).filter (fun e => w ∈ e) := by
      ext e
      simp only [mem_filter, mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨_, he⟩, hwe⟩; exact ⟨he, hwe⟩
      · rintro ⟨he, hwe⟩
        refine ⟨⟨?_, he⟩, hwe⟩
        rintro rfl
        simp only [mem_insert, mem_singleton] at hwe
        exact hw hwe
    rw [hfilt]

private lemma replace_edge_ValidMatch (L : Blocks)
    {c3 : ↑(L3 L) → Fin 6} {N : Fin 6 → Blocks}
    (hV : ValidMatch L c3 N) (u v m : Fin 12) (huv : u ≠ v) (hvm : v ≠ m) (hum : u ≠ m)
    (he_rem : ({u, v} : Block) ∈ remEdges L N)
    (c : Fin 6) (hvm_in : ({v, m} : Block) ∈ N c)
    (hc_u : c ∉ badColors L c3 N u) :
    let N' : Fin 6 → Blocks :=
      fun i => if i = c then insert {u, v} ((N c).erase {v, m}) else N i
    ValidMatch L c3 N' ∧
    remDeg L N' u = remDeg L N u - 1 ∧
    remDeg L N' v = remDeg L N v ∧
    remDeg L N' m = remDeg L N m + 1 ∧
    (∀ w : Fin 12, w ≠ u → w ≠ v → w ≠ m → remDeg L N' w = remDeg L N w) := by
  intro N'
  have heL2 : ({u, v} : Block) ∈ L2 L := (mem_sdiff.mp he_rem).1
  have he_not_in : ({u, v} : Block) ∉ Finset.univ.biUnion N := (mem_sdiff.mp he_rem).2
  have hvmL2 : ({v, m} : Block) ∈ L2 L := (hV.2.2 c {v, m} hvm_in).1
  have hfree : ∀ e ∈ (N c).erase {v, m}, Disjoint ({u, v} : Block) e := by
    intro e heNc
    rcases mem_erase.mp heNc with ⟨hne, heNc'⟩
    rw [disjoint_left]
    intro z hz hze
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with hzu | hzv
    · subst hzu; exact hc_u (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ⟨e, heNc', hze⟩⟩))
    · exact disjoint_left.mp (hV.1 c {v, m} e hvm_in heNc' hne.symm) (hzv ▸ mem_insert_self v {m}) hze
  have hdisj_b : ∀ (b : Block) (hb : b ∈ L3 L), c3 ⟨b, hb⟩ = c →
      Disjoint ({u, v} : Block) b := by
    intro b hb hcb
    rw [disjoint_left]
    intro z hz hzb
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with hzu | hzv
    · subst hzu; exact hc_u (mem_union_left _ (mem_image.mpr
        ⟨⟨b, hb⟩, mem_filter.mpr ⟨mem_attach _ _, hzb⟩, hcb⟩))
    · exact disjoint_left.mp ((hV.2.2 c {v, m} hvm_in).2 b hb hcb) (hzv ▸ mem_insert_self v {m}) hzb
  have hV' : ValidMatch L c3 N' := by
    refine ⟨?_, ?_, ?_⟩
    · intro i e₁ e₂ he₁ he₂ h12
      by_cases hic : i = c
      · rw [hic] at he₁ he₂
        simp only [N', ↓reduceIte, mem_insert] at he₁ he₂
        rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
        · exact absurd rfl h12
        · exact hfree e₂ he₂
        · exact (hfree e₁ he₁).symm
        · exact hV.1 c e₁ e₂ (mem_of_mem_erase he₁) (mem_of_mem_erase he₂) h12
      · simp only [N', if_neg hic] at he₁ he₂
        exact hV.1 i e₁ e₂ he₁ he₂ h12
    · intro c₁ c₂ hne
      by_cases h1 : c₁ = c
      · subst h1
        have h2 : c₂ ≠ c₁ := hne.symm
        simp only [N', ↓reduceIte, if_neg h2, Finset.disjoint_insert_left]
        refine ⟨fun h => he_not_in (mem_biUnion.mpr ⟨c₂, mem_univ _, h⟩), ?_⟩
        exact (hV.2.1 c₁ c₂ hne).mono_left (erase_subset _ _)
      · by_cases h2 : c₂ = c
        · subst h2
          simp only [N', if_neg h1, ↓reduceIte, Finset.disjoint_insert_right]
          refine ⟨fun h => he_not_in (mem_biUnion.mpr ⟨c₁, mem_univ _, h⟩), ?_⟩
          exact (hV.2.1 c₁ c₂ hne).mono_right (erase_subset _ _)
        · simp only [N', if_neg h1, if_neg h2]
          exact hV.2.1 c₁ c₂ hne
    · intro i e he
      by_cases hic : i = c
      · subst hic
        simp only [N', ↓reduceIte, mem_insert] at he
        rcases he with rfl | he
        · exact ⟨heL2, hdisj_b⟩
        · exact hV.2.2 i e (mem_of_mem_erase he)
      · simp only [N', if_neg hic] at he
        exact hV.2.2 i e he
  have hvm_not_other : ∀ c' ≠ c, ({v, m} : Block) ∉ N c' := by
    intro c' hc' hmem
    exact disjoint_left.mp (hV.2.1 c c' hc'.symm) hvm_in hmem
  have hunion : Finset.univ.biUnion N' =
      insert ({u, v} : Block) ((Finset.univ.biUnion N).erase {v, m}) := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and, mem_insert,
      mem_erase, N']
    constructor
    · rintro ⟨i, hi⟩
      by_cases hic : i = c
      · subst hic
        simp only [↓reduceIte, mem_insert, mem_erase] at hi
        rcases hi with rfl | ⟨hne, heNc⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, i, heNc⟩
      · simp only [if_neg hic] at hi
        refine Or.inr ⟨?_, i, hi⟩
        intro heq
        rw [heq] at hi
        exact hvm_not_other i hic hi
    · rintro (rfl | ⟨hne, i, hi⟩)
      · exact ⟨c, by simp⟩
      · by_cases hic : i = c
        · subst hic; exact ⟨i, by simp [hne, hi]⟩
        · exact ⟨i, by simp [hic, hi]⟩
  have hrem_eq : remEdges L N' = insert ({v, m} : Block) ((remEdges L N).erase {u, v}) := by
    ext e
    simp only [remEdges, hunion, mem_sdiff, mem_insert, mem_erase]
    constructor
    · rintro ⟨heL, hnot⟩
      by_cases hevm : e = {v, m}
      · exact Or.inl hevm
      · refine Or.inr ⟨?_, heL, ?_⟩
        · intro heuv; subst heuv; exact hnot (Or.inl rfl)
        · intro hU; exact hnot (Or.inr ⟨hevm, hU⟩)
    · rintro (rfl | ⟨hne, heL, hnot⟩)
      · refine ⟨hvmL2, ?_⟩
        rintro (heq | ⟨hne, _⟩)
        · have : u ∈ ({v, m} : Block) := heq ▸ by simp
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl <;> contradiction
        · exact hne rfl
      · refine ⟨heL, ?_⟩
        rintro (rfl | ⟨_, hU⟩)
        · exact hne rfl
        · exact hnot hU
  have hvm_not_rem : ({v, m} : Block) ∉ (remEdges L N).erase {u, v} := by
    intro hm
    exact (mem_sdiff.mp (mem_of_mem_erase hm)).2 (mem_biUnion.mpr ⟨c, mem_univ _, hvm_in⟩)
  have huv_in_rem : ({u, v} : Block) ∈ remEdges L N := he_rem
  have huv_ne_vm : ({u, v} : Block) ≠ {v, m} := by
    intro heq
    have : u ∈ ({v, m} : Block) := heq ▸ by simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl <;> contradiction
  refine ⟨hV', ?_, ?_, ?_, ?_⟩
  · rw [remDeg, hrem_eq, remDeg]
    have hfilt : (insert ({v, m} : Block) ((remEdges L N).erase {u, v})).filter (fun e => u ∈ e) =
        ((remEdges L N).filter fun e => u ∈ e).erase {u, v} := by
      ext e
      simp only [mem_filter, mem_insert, mem_erase, mem_singleton]
      constructor
      · rintro ⟨(rfl | ⟨hne, he⟩), hu⟩
        · simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl <;> contradiction
        · exact ⟨hne, he, hu⟩
      · rintro ⟨hne, he, hu⟩
        exact ⟨Or.inr ⟨hne, he⟩, hu⟩
    rw [hfilt, card_erase_of_mem (mem_filter.mpr ⟨huv_in_rem, by simp⟩)]
  · rw [remDeg, hrem_eq, remDeg]
    have hfilt : (insert ({v, m} : Block) ((remEdges L N).erase {u, v})).filter (fun e => v ∈ e) =
        insert {v, m} (((remEdges L N).filter fun e => v ∈ e).erase {u, v}) := by
      ext e
      simp only [mem_filter, mem_insert, mem_erase]
      constructor
      · rintro ⟨(rfl | ⟨hne, he⟩), hv⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, he, hv⟩
      · rintro (rfl | ⟨hne, he, hv⟩)
        · exact ⟨Or.inl rfl, by simp⟩
        · exact ⟨Or.inr ⟨hne, he⟩, hv⟩
    rw [hfilt, card_insert_of_notMem,
      Finset.card_erase_add_one (mem_filter.mpr ⟨huv_in_rem, by simp⟩)]
    intro hm
    exact hvm_not_rem (mem_erase.mpr ⟨(mem_erase.mp hm).1, (mem_filter.mp (mem_of_mem_erase hm)).1⟩)
  · rw [remDeg, hrem_eq, remDeg]
    have hfilt : (insert ({v, m} : Block) ((remEdges L N).erase {u, v})).filter (fun e => m ∈ e) =
        insert {v, m} ((remEdges L N).filter fun e => m ∈ e) := by
      ext e
      simp only [mem_filter, mem_insert, mem_erase, mem_singleton]
      constructor
      · rintro ⟨(rfl | ⟨_, he⟩), hm⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨he, hm⟩
      · rintro (rfl | ⟨he, hm⟩)
        · exact ⟨Or.inl rfl, by simp⟩
        · refine ⟨Or.inr ⟨?_, he⟩, hm⟩
          rintro rfl
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl <;> contradiction
    rw [hfilt, card_insert_of_notMem]
    intro hm
    exact hvm_not_rem (mem_erase.mpr ⟨huv_ne_vm.symm, (mem_filter.mp hm).1⟩)
  · intro w hwu hwv hwm
    rw [remDeg, hrem_eq, remDeg]
    congr 1
    ext e
    simp only [mem_filter, mem_insert, mem_erase, mem_singleton]
    constructor
    · rintro ⟨(rfl | ⟨_, he⟩), hw⟩
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> contradiction
      · exact ⟨he, hw⟩
    · rintro ⟨he, hw⟩
      refine ⟨Or.inr ⟨?_, he⟩, hw⟩
      rintro rfl
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> contradiction

private lemma sdeg_ge_of_mem_pentad (L : Blocks)
    {B5 : Block} (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5)
    {v : Fin 12} (hv : v ∈ B5) :
    2 * d3 L v + 2 ≤ sdeg L v := by
  have hm : B5 ∈ (L3 L).filter (fun b => v ∈ b) := mem_filter.mpr ⟨hB5, hv⟩
  rw [sdeg, ← add_sum_erase _ _ hm]
  have hrest : 2 * (((L3 L).filter (fun b => v ∈ b)).erase B5).card ≤
      ∑ b ∈ ((L3 L).filter (fun b => v ∈ b)).erase B5, (b.card - 1) := by
    calc
      2 * (((L3 L).filter (fun b => v ∈ b)).erase B5).card
          = ∑ _b ∈ ((L3 L).filter (fun b => v ∈ b)).erase B5, 2 := by
            simp [sum_const, mul_comm]
      _ ≤ ∑ b ∈ ((L3 L).filter (fun b => v ∈ b)).erase B5, (b.card - 1) := by
        refine sum_le_sum ?_
        intro b hb
        have hb3 : 3 ≤ b.card :=
          (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hb)).1).2
        omega
  have hc : (((L3 L).filter (fun b => v ∈ b)).erase B5).card + 1 = d3 L v := by
    rw [d3, Finset.card_erase_add_one hm]
  omega

private lemma mem_pentad_deg2_le7_ne6 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    {B5 : Block} (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5)
    {v : Fin 12} (hvB5 : v ∈ B5) :
    deg2 L v ≤ 7 ∧ deg2 L v ≠ 6 ∧ (6 ≤ deg2 L v → deg2 L v = 7 ∧ ∀ b ∈ L3 L, v ∈ b → b = B5) := by
  have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov v
  have hs := sdeg_ge_of_mem_pentad L hB5 hB5c hvB5
  have hd1 := d3_ge_one L hsupp v
  have hne6 : deg2 L v ≠ 6 := by
    by_contra h6
    have hs5 : sdeg L v = 5 := by omega
    have hd1' : d3 L v = 1 := by omega
    obtain ⟨b₀, hb₀⟩ := card_eq_one.mp hd1'
    have hB5m : B5 ∈ (L3 L).filter (fun x => v ∈ x) := mem_filter.mpr ⟨hB5, hvB5⟩
    rw [hb₀, mem_singleton] at hB5m
    subst hB5m
    have hs4 : sdeg L v = 4 := by
      unfold sdeg
      rw [hb₀, sum_singleton, hB5c]
    omega
  refine ⟨by omega, hne6, ?_⟩
  · intro hge6
    have hd1' : d3 L v = 1 := by omega
    refine ⟨by omega, ?_⟩
    intro b hb hvb
    obtain ⟨b₀, hb₀⟩ := card_eq_one.mp hd1'
    have h1 : b ∈ (L3 L).filter (fun x => v ∈ x) := mem_filter.mpr ⟨hb, hvb⟩
    have h2 : B5 ∈ (L3 L).filter (fun x => v ∈ x) := mem_filter.mpr ⟨hB5, hvB5⟩
    rw [hb₀, mem_singleton] at h1 h2
    exact h1.trans h2.symm

private lemma L3_erase_pentad_card_le4 (L : Blocks)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn51 : (L.filter fun b => b.card = 5).card = 1)
    {B5 : Block} (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5) :
    ∀ b ∈ L3 L, b ≠ B5 → b.card ≤ 4 := by
  intro b hb hne
  have hb5 : b.card ≤ 5 := hle5 b (mem_filter.mp hb).1
  by_contra hgt
  have hbc : b.card = 5 := by omega
  have hsub : ({B5, b} : Blocks) ⊆ L.filter (fun x => x.card = 5) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_filter.mpr ⟨(mem_filter.mp hB5).1, hB5c⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hb).1, hbc⟩
  have hc2 := card_le_card hsub
  rw [card_pair hne.symm] at hc2
  omega

private lemma bound_2R_sT (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn51 : (L.filter fun b => b.card = 5).card = 1)
    (hL35 : L.card ≤ 35)
    {B5 : Block} (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5)
    {T : Block} (hTU : Disjoint T B5) :
    let R := (Finset.univ \ B5) \ T
    22 ≤ 2 * R.card.choose 2 + ∑ v ∈ T, sdeg L v := by
  intro R
  have hle4 := L3_erase_pentad_card_le4 L hle5 hn51 hB5 hB5c
  have h22 := excess_erase_pentad L hsize hlin hcov hL35 hB5 hB5c
  have hpoint : ∀ b ∈ (L3 L).erase B5,
      excess b ≤ 2 * (b ∩ R).card.choose 2 + (b ∩ T).card * (b.card - 1) := by
    intro b hb
    rcases mem_erase.mp hb with ⟨hbne, hbL3⟩
    have hb4 := hle4 b hbL3 hbne
    have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
    have hbL : b ∈ L := (mem_filter.mp hbL3).1
    have hB5L : B5 ∈ L := (mem_filter.mp hB5).1
    have h1 : (b ∩ B5).card ≤ 1 := hlin b hbL B5 hB5L hbne
    have hdisj : Disjoint (b ∩ T) (b ∩ R) := by
      rw [disjoint_left]
      intro x h1 h2
      exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hsub : b ⊆ (b ∩ B5) ∪ (b ∩ T ∪ b ∩ R) := by
      intro x hx
      by_cases hxB : x ∈ B5
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxB⟩)
      · by_cases hxT : x ∈ T
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hx, hxT⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hx,
            mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxB⟩, hxT⟩⟩))
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_union_of_disjoint hdisj] at hc
    have hq := (b ∩ T).card
    have hr : b.card ≤ 1 + (b ∩ T).card + (b ∩ R).card := by omega
    have hc4 : b.card = 3 ∨ b.card = 4 := by omega
    have h32 : Nat.choose 3 2 = 3 := by decide
    have h42 : Nat.choose 4 2 = 6 := by decide
    rcases hc4 with h3 | h4
    · simp only [excess, h3, h32]
      by_cases hq0 : (b ∩ T).card = 0
      · have hr2 : 2 ≤ (b ∩ R).card := by omega
        have hch : 1 ≤ (b ∩ R).card.choose 2 :=
          (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
        omega
      · omega
    · simp only [excess, h4, h42]
      by_cases hq0 : (b ∩ T).card = 0
      · have hr3 : 3 ≤ (b ∩ R).card := by omega
        have hch : 3 ≤ (b ∩ R).card.choose 2 :=
          (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hr3)
        omega
      · by_cases hq1 : (b ∩ T).card = 1
        · have hr2 : 2 ≤ (b ∩ R).card := by omega
          have hch : 1 ≤ (b ∩ R).card.choose 2 :=
            (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
          rw [hq1]; omega
        · have hq2 : 2 ≤ (b ∩ T).card := by omega
          omega
  have hsum_le := sum_le_sum hpoint
  rw [sum_add_distrib, ← mul_sum] at hsum_le
  have hlin3 : ∀ a ∈ L3 L, ∀ b ∈ L3 L, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hab => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
  have hpair : ∑ b ∈ (L3 L).erase B5, (b ∩ R).card.choose 2 ≤ R.card.choose 2 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (sum_choose_two_inter_le_subset (L3 L) hlin3 R)
  rw [sum_inter_erase_sdeg L T hB5 hTU] at hsum_le
  omega

private lemma bound_825_eq_pt (bc b5 t r : ℕ)
    (hbc34 : bc = 3 ∨ bc = 4) (hb5 : b5 ≤ 1) (hsum : bc ≤ b5 + t + r)
    (heq : 6 * (if bc = 3 then 2 else 5) = 8 * r.choose 2 + 2 * (b5 * r) + 5 * (t * if bc = 3 then 2 else 4)) :
    4 * r.choose 2 + t * (if bc = 3 then 2 else 4) ≤ 2 * (b5 * r) + (if bc = 4 ∧ r = 3 ∧ t = 0 then 6 else 0) := by
  rcases hbc34 with rfl | rfl <;> norm_num at heq ⊢
  · have hr4 : r ≤ 4 := by
      by_contra hgt; have hr5 : 5 ≤ r := by omega
      have hch10 : 10 ≤ r.choose 2 := (by decide : 10 ≤ Nat.choose 5 2).trans (Nat.choose_le_choose 2 hr5)
      omega
    have ht2 : t ≤ 1 := by omega
    interval_cases b5 <;> interval_cases t <;> interval_cases r <;> simp_all [Nat.choose] <;> omega
  · have hr4 : r ≤ 4 := by
      by_contra hgt; have hr5 : 5 ≤ r := by omega
      have hch10 : 10 ≤ r.choose 2 := (by decide : 10 ≤ Nat.choose 5 2).trans (Nat.choose_le_choose 2 hr5)
      omega
    have ht2 : t ≤ 1 := by omega
    interval_cases b5 <;> interval_cases t <;> interval_cases r <;> simp_all [Nat.choose] <;> omega

private lemma bound_825 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn51 : (L.filter fun b => b.card = 5).card = 1)
    (hL35 : L.card ≤ 35)
    {B5 B5' : Block} (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5)
    (hB5'sub : B5' ⊆ B5)
    (hdead : ∀ b ∈ (L3 L).erase B5, b ∩ B5 ⊆ B5')
    {T : Block} (hTU : Disjoint T B5) :
    let R := (Finset.univ \ B5) \ T
    132 ≤ 8 * R.card.choose 2 + 2 * (B5'.card * R.card) + 5 * ∑ v ∈ T, yAt L B5 v ∧
    (8 * R.card.choose 2 + 2 * (B5'.card * R.card) + 5 * ∑ v ∈ T, yAt L B5 v = 132 →
      2 * (B5'.card * R.card) + 6 * ((L3 L).erase B5 |>.filter fun b => b.card = 4 ∧ (b ∩ R).card = 3 ∧ (b ∩ T).card = 0).card ≥
        4 * R.card.choose 2 + ∑ v ∈ T, yAt L B5 v) := by
  intro R
  have hle4 := L3_erase_pentad_card_le4 L hle5 hn51 hB5 hB5c
  have h22 := excess_erase_pentad L hsize hlin hcov hL35 hB5 hB5c
  have hpoint : ∀ b ∈ (L3 L).erase B5,
      6 * excess b ≤ 8 * (b ∩ R).card.choose 2 + 2 * ((b ∩ B5').card * (b ∩ R).card) + 5 * yWeight T b := by
    intro b hb
    rcases mem_erase.mp hb with ⟨hbne, hbL3⟩
    have hb4 := hle4 b hbL3 hbne
    have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
    have hbL : b ∈ L := (mem_filter.mp hbL3).1
    have hB5L : B5 ∈ L := (mem_filter.mp hB5).1
    have h1 : (b ∩ B5).card ≤ 1 := hlin b hbL B5 hB5L hbne
    have hb5eq : b ∩ B5' = b ∩ B5 := Finset.Subset.antisymm
      (Finset.inter_subset_inter_left hB5'sub) (Finset.subset_inter inter_subset_left (hdead b hb))
    have hdisj : Disjoint (b ∩ T) (b ∩ R) := by
      rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hsub : b ⊆ (b ∩ B5') ∪ (b ∩ T ∪ b ∩ R) := by
      intro x hx
      by_cases hxB : x ∈ B5
      · exact mem_union_left _ (hb5eq ▸ mem_inter.mpr ⟨hx, hxB⟩)
      · by_cases hxT : x ∈ T
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hx, hxT⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hx,
            mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxB⟩, hxT⟩⟩))
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_union_of_disjoint hdisj] at hc
    have hb5p_le : (b ∩ B5').card ≤ 1 := by rw [hb5eq]; exact h1
    have hc4 : b.card = 3 ∨ b.card = 4 := by omega
    have h32 : Nat.choose 3 2 = 3 := by decide
    have h42 : Nat.choose 4 2 = 6 := by decide
    rcases hc4 with h3 | h4
    · simp only [excess, yWeight, h3, h32]
      norm_num
      by_cases hb5_0 : (b ∩ B5').card = 0
      · by_cases hq0 : (b ∩ T).card = 0
        · have hr3 : 3 ≤ (b ∩ R).card := by omega
          have hch : 3 ≤ (b ∩ R).card.choose 2 := (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hr3)
          omega
        · by_cases hq1 : (b ∩ T).card = 1
          · have hr2 : 2 ≤ (b ∩ R).card := by omega
            have hch : 1 ≤ (b ∩ R).card.choose 2 := (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
            simp [hb5_0, hq1]; omega
          · have hq2 : 2 ≤ (b ∩ T).card := by omega
            simp [hb5_0]; omega
      · have hb5_1 : (b ∩ B5').card = 1 := by omega
        rw [hb5_1]
        by_cases hq0 : (b ∩ T).card = 0
        · have hr2 : 2 ≤ (b ∩ R).card := by omega
          have hch : 1 ≤ (b ∩ R).card.choose 2 := (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
          omega
        · by_cases hq1 : (b ∩ T).card = 1
          · have hr1 : 1 ≤ (b ∩ R).card := by omega
            simp [hq1]; omega
          · have hq2 : 2 ≤ (b ∩ T).card := by omega
            omega
    · simp only [excess, yWeight, h4, h42]
      norm_num
      by_cases hb5_0 : (b ∩ B5').card = 0
      · by_cases hq0 : (b ∩ T).card = 0
        · have hr4 : 4 ≤ (b ∩ R).card := by omega
          have hch : 6 ≤ (b ∩ R).card.choose 2 := (by decide : 6 ≤ Nat.choose 4 2).trans (Nat.choose_le_choose 2 hr4)
          omega
        · by_cases hq1 : (b ∩ T).card = 1
          · have hr3 : 3 ≤ (b ∩ R).card := by omega
            have hch : 3 ≤ (b ∩ R).card.choose 2 := (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hr3)
            rw [hq1]; omega
          · by_cases hq2 : (b ∩ T).card = 2
            · have hr2 : 2 ≤ (b ∩ R).card := by omega
              have hch : 1 ≤ (b ∩ R).card.choose 2 := (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
              rw [hq2]; omega
            · have hq3 : 3 ≤ (b ∩ T).card := by omega
              omega
      · have hb5_1 : (b ∩ B5').card = 1 := by omega
        rw [hb5_1]
        by_cases hq0 : (b ∩ T).card = 0
        · have hr3 : 3 ≤ (b ∩ R).card := by omega
          have hch : 3 ≤ (b ∩ R).card.choose 2 := (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hr3)
          omega
        · by_cases hq1 : (b ∩ T).card = 1
          · have hr2 : 2 ≤ (b ∩ R).card := by omega
            have hch : 1 ≤ (b ∩ R).card.choose 2 := (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
            rw [hq1]; omega
          · by_cases hq2 : (b ∩ T).card = 2
            · have hr1 : 1 ≤ (b ∩ R).card := by omega
              rw [hq2]; omega
            · have hq3 : 3 ≤ (b ∩ T).card := by omega
              omega
  have hsum_le := sum_le_sum hpoint
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, ← mul_sum] at hsum_le
  have hlin3 : ∀ a ∈ L3 L, ∀ b ∈ L3 L, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hab => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
  have hpair : ∑ b ∈ (L3 L).erase B5, (b ∩ R).card.choose 2 ≤ R.card.choose 2 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (sum_choose_two_inter_le_subset (L3 L) hlin3 R)
  have hBR_disj : Disjoint B5' R := by
    rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp (mem_sdiff.mp hx2).1).2 (hB5'sub hx1)
  have hBR : ∑ b ∈ (L3 L).erase B5, (b ∩ B5').card * (b ∩ R).card ≤ B5'.card * R.card :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (sum_inter_mul_le_prod (L3 L) hlin3 B5' R hBR_disj)
  rw [sum_yWeight_eq_sum_yAt L T B5] at hsum_le
  refine ⟨by omega, ?_⟩
  intro heq132
  have heq_point : ∀ b ∈ (L3 L).erase B5,
      6 * excess b = 8 * (b ∩ R).card.choose 2 + 2 * ((b ∩ B5').card * (b ∩ R).card) + 5 * yWeight T b := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨b₀, hb₀, hlt0⟩
    have hlt_b : 6 * excess b₀ < 8 * (b₀ ∩ R).card.choose 2 + 2 * ((b₀ ∩ B5').card * (b₀ ∩ R).card) + 5 * yWeight T b₀ :=
      Nat.lt_of_le_of_ne (hpoint b₀ hb₀) hlt0
    have hstrict := Finset.sum_lt_sum hpoint ⟨b₀, hb₀, hlt_b⟩
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, ← mul_sum, sum_yWeight_eq_sum_yAt L T B5] at hstrict
    omega
  have heq_R : ∑ b ∈ (L3 L).erase B5, (b ∩ R).card.choose 2 = R.card.choose 2 := by omega
  have heq_BR : ∑ b ∈ (L3 L).erase B5, (b ∩ B5').card * (b ∩ R).card = B5'.card * R.card := by omega
  have heq_y : ∑ b ∈ (L3 L).erase B5, yWeight T b = ∑ v ∈ T, yAt L B5 v := sum_yWeight_eq_sum_yAt L T B5
  have hpoint2 : ∀ b ∈ (L3 L).erase B5,
      4 * (b ∩ R).card.choose 2 + yWeight T b ≤
        2 * ((b ∩ B5').card * (b ∩ R).card) + (if b.card = 4 ∧ (b ∩ R).card = 3 ∧ (b ∩ T).card = 0 then 6 else 0) := by
    intro b hb
    have hb_eq := heq_point b hb
    rcases mem_erase.mp hb with ⟨hbne, hbL3⟩
    have hb4 := hle4 b hbL3 hbne
    have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
    have hbL : b ∈ L := (mem_filter.mp hbL3).1
    have hB5L : B5 ∈ L := (mem_filter.mp hB5).1
    have h1 : (b ∩ B5).card ≤ 1 := hlin b hbL B5 hB5L hbne
    have hb5eq : b ∩ B5' = b ∩ B5 := Finset.Subset.antisymm
      (Finset.inter_subset_inter_left hB5'sub) (Finset.subset_inter inter_subset_left (hdead b hb))
    have hb5p_le : (b ∩ B5').card ≤ 1 := by rw [hb5eq]; exact h1
    have hdisj : Disjoint (b ∩ T) (b ∩ R) := by
      rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hsub : b ⊆ (b ∩ B5') ∪ (b ∩ T ∪ b ∩ R) := by
      intro x hx
      by_cases hxB : x ∈ B5
      · exact mem_union_left _ (hb5eq ▸ mem_inter.mpr ⟨hx, hxB⟩)
      · by_cases hxT : x ∈ T
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hx, hxT⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hx,
            mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxB⟩, hxT⟩⟩))
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_union_of_disjoint hdisj] at hc
    have hsub2 : (b ∩ B5') ∪ (b ∩ T ∪ b ∩ R) ⊆ b := union_subset inter_subset_left
      (union_subset inter_subset_left inter_subset_left)
    have hc_eq : (b ∩ B5').card + (b ∩ T).card + (b ∩ R).card = b.card := by
      have hc' := card_le_card hsub2
      rw [card_union_of_disjoint] at hc'
      · rw [card_union_of_disjoint hdisj] at hc'; omega
      · rw [disjoint_left]; intro x hx1 hx2
        rcases mem_union.mp hx2 with hxT | hxR
        · exact disjoint_left.mp hTU (mem_inter.mp hxT).2 (hB5'sub (mem_inter.mp hx1).2)
        · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hxR).2).1).2
            (hB5'sub (mem_inter.mp hx1).2)
    have hc4 : b.card = 3 ∨ b.card = 4 := by omega
    have hpt := bound_825_eq_pt b.card (b ∩ B5').card (b ∩ T).card (b ∩ R).card hc4 hb5p_le (by omega)
      (by rcases hc4 with h3 | h4
          · have h32 : Nat.choose 3 2 = 3 := by decide
            simpa [excess, yWeight, h3, h32] using hb_eq
          · have h42 : Nat.choose 4 2 = 6 := by decide
            simpa [excess, yWeight, h4, h42] using hb_eq)
    rcases hc4 with h3 | h4
    · simpa [yWeight, h3] using hpt
    · by_cases h3r : (b ∩ R).card = 3 ∧ (b ∩ T).card = 0
      · simpa [yWeight, h4, h3r.1, h3r.2] using hpt
      · simp only [yWeight, h4] at hpt ⊢
        rw [if_neg (by decide), if_neg (by intro h; exact h3r ⟨h.2.1, h.2.2⟩)] at hpt ⊢
        omega
  have hsum2 := sum_le_sum hpoint2
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    Finset.sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hsum2
  rw [heq_R, heq_BR, heq_y] at hsum2
  simpa only [mul_comm _ 6] using hsum2

private lemma bound_20_15 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn51 : (L.filter fun b => b.card = 5).card = 1)
    (hL35 : L.card ≤ 35)
    {B5 B5' : Block} (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5)
    (hB5'sub : B5' ⊆ B5)
    (hdead : ∀ b ∈ (L3 L).erase B5, b ∩ B5 ⊆ B5')
    {T : Block} (hTU : Disjoint T B5) :
    let R := (Finset.univ \ B5) \ T
    528 ≤ 20 * R.card.choose 2 + 20 * (B5'.card * R.card) + 15 * ∑ v ∈ T, yAt L B5 v := by
  intro R
  have hle4 := L3_erase_pentad_card_le4 L hle5 hn51 hB5 hB5c
  have h22 := excess_erase_pentad L hsize hlin hcov hL35 hB5 hB5c
  have hpoint : ∀ b ∈ (L3 L).erase B5,
      24 * excess b ≤ 20 * (b ∩ R).card.choose 2 + 20 * ((b ∩ B5').card * (b ∩ R).card) + 15 * yWeight T b := by
    intro b hb
    rcases mem_erase.mp hb with ⟨hbne, hbL3⟩
    have hb4 := hle4 b hbL3 hbne
    have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
    have hbL : b ∈ L := (mem_filter.mp hbL3).1
    have hB5L : B5 ∈ L := (mem_filter.mp hB5).1
    have h1 : (b ∩ B5).card ≤ 1 := hlin b hbL B5 hB5L hbne
    have hb5eq : b ∩ B5' = b ∩ B5 := Finset.Subset.antisymm
      (Finset.inter_subset_inter_left hB5'sub) (Finset.subset_inter inter_subset_left (hdead b hb))
    have hdisj : Disjoint (b ∩ T) (b ∩ R) := by
      rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hsub : b ⊆ (b ∩ B5') ∪ (b ∩ T ∪ b ∩ R) := by
      intro x hx
      by_cases hxB : x ∈ B5
      · exact mem_union_left _ (hb5eq ▸ mem_inter.mpr ⟨hx, hxB⟩)
      · by_cases hxT : x ∈ T
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hx, hxT⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hx,
            mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxB⟩, hxT⟩⟩))
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_union_of_disjoint hdisj] at hc
    have hb5p_le : (b ∩ B5').card ≤ 1 := by rw [hb5eq]; exact h1
    have hc4 : b.card = 3 ∨ b.card = 4 := by omega
    have h32 : Nat.choose 3 2 = 3 := by decide
    have h42 : Nat.choose 4 2 = 6 := by decide
    rcases hc4 with h3 | h4
    · simp only [excess, yWeight, h3, h32]
      norm_num
      by_cases hb5_0 : (b ∩ B5').card = 0
      · by_cases hq0 : (b ∩ T).card = 0
        · have hr3 : 3 ≤ (b ∩ R).card := by omega
          have hch : 3 ≤ (b ∩ R).card.choose 2 := (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hr3)
          omega
        · by_cases hq1 : (b ∩ T).card = 1
          · have hr2 : 2 ≤ (b ∩ R).card := by omega
            have hch : 1 ≤ (b ∩ R).card.choose 2 := (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
            simp [hb5_0, hq1]; omega
          · have hq2 : 2 ≤ (b ∩ T).card := by omega
            simp [hb5_0]; omega
      · have hb5_1 : (b ∩ B5').card = 1 := by omega
        rw [hb5_1]
        by_cases hq0 : (b ∩ T).card = 0
        · have hr2 : 2 ≤ (b ∩ R).card := by omega
          have hch : 1 ≤ (b ∩ R).card.choose 2 := (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
          omega
        · by_cases hq1 : (b ∩ T).card = 1
          · have hr1 : 1 ≤ (b ∩ R).card := by omega
            simp [hq1]; omega
          · have hq2 : 2 ≤ (b ∩ T).card := by omega
            omega
    · simp only [excess, yWeight, h4, h42]
      norm_num
      by_cases hb5_0 : (b ∩ B5').card = 0
      · by_cases hq0 : (b ∩ T).card = 0
        · have hr4 : 4 ≤ (b ∩ R).card := by omega
          have hch : 6 ≤ (b ∩ R).card.choose 2 := (by decide : 6 ≤ Nat.choose 4 2).trans (Nat.choose_le_choose 2 hr4)
          omega
        · by_cases hq1 : (b ∩ T).card = 1
          · have hr3 : 3 ≤ (b ∩ R).card := by omega
            have hch : 3 ≤ (b ∩ R).card.choose 2 := (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hr3)
            rw [hq1]; omega
          · by_cases hq2 : (b ∩ T).card = 2
            · have hr2 : 2 ≤ (b ∩ R).card := by omega
              have hch : 1 ≤ (b ∩ R).card.choose 2 := (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
              rw [hq2]; omega
            · have hq3 : 3 ≤ (b ∩ T).card := by omega
              omega
      · have hb5_1 : (b ∩ B5').card = 1 := by omega
        rw [hb5_1]
        by_cases hq0 : (b ∩ T).card = 0
        · have hr3 : 3 ≤ (b ∩ R).card := by omega
          have hch : 3 ≤ (b ∩ R).card.choose 2 := (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hr3)
          omega
        · by_cases hq1 : (b ∩ T).card = 1
          · have hr2 : 2 ≤ (b ∩ R).card := by omega
            have hch : 1 ≤ (b ∩ R).card.choose 2 := (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
            rw [hq1]; omega
          · by_cases hq2 : (b ∩ T).card = 2
            · have hr1 : 1 ≤ (b ∩ R).card := by omega
              rw [hq2]; omega
            · have hq3 : 3 ≤ (b ∩ T).card := by omega
              omega
  have hsum_le := sum_le_sum hpoint
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, ← mul_sum] at hsum_le
  have hlin3 : ∀ a ∈ L3 L, ∀ b ∈ L3 L, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hab => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
  have hpair : ∑ b ∈ (L3 L).erase B5, (b ∩ R).card.choose 2 ≤ R.card.choose 2 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (sum_choose_two_inter_le_subset (L3 L) hlin3 R)
  have hBR_disj : Disjoint B5' R := by
    rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp (mem_sdiff.mp hx2).1).2 (hB5'sub hx1)
  have hBR : ∑ b ∈ (L3 L).erase B5, (b ∩ B5').card * (b ∩ R).card ≤ B5'.card * R.card :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (sum_inter_mul_le_prod (L3 L) hlin3 B5' R hBR_disj)
  rw [sum_yWeight_eq_sum_yAt L T B5] at hsum_le
  omega

private lemma bound_5U (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn51 : (L.filter fun b => b.card = 5).card = 1)
    (hL35 : L.card ≤ 35)
    {B5 : Block} (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5)
    {T4 : Block} (hT4U : Disjoint T4 B5)
    {m : Fin 12} (hmU : m ∉ B5) (hmT4 : m ∉ T4) :
    let R := ((Finset.univ \ B5) \ T4).erase m
    198 ≤ 11 * R.card.choose 2 + 4 * (B5.card * R.card) + 7 * ∑ v ∈ T4, yAt L B5 v +
      2 * sdeg L m + 10 * R.card := by
  intro R
  have hle4 := L3_erase_pentad_card_le4 L hle5 hn51 hB5 hB5c
  have h22 := excess_erase_pentad L hsize hlin hcov hL35 hB5 hB5c
  have hpoint : ∀ b ∈ (L3 L).erase B5,
      9 * excess b ≤ 11 * (b ∩ R).card.choose 2 + 4 * ((b ∩ B5).card * (b ∩ R).card) +
        7 * yWeight T4 b + 2 * ((b ∩ {m}).card * (b.card - 1)) + 10 * ((b ∩ {m}).card * (b ∩ R).card) := by
    intro b hb
    rcases mem_erase.mp hb with ⟨hbne, hbL3⟩
    have hb4 := hle4 b hbL3 hbne
    have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
    have hbL : b ∈ L := (mem_filter.mp hbL3).1
    have hB5L : B5 ∈ L := (mem_filter.mp hB5).1
    have hb5_le : (b ∩ B5).card ≤ 1 := hlin b hbL B5 hB5L hbne
    have hsub : b ⊆ (b ∩ B5) ∪ ((b ∩ T4) ∪ ((b ∩ {m}) ∪ (b ∩ R))) := by
      intro x hx
      by_cases hxB : x ∈ B5
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxB⟩)
      · by_cases hxT : x ∈ T4
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hx, hxT⟩))
        · by_cases hxm : x = m
          · exact mem_union_right _ (mem_union_right _ (mem_union_left _
              (mem_inter.mpr ⟨hx, by simp [hxm]⟩)))
          · exact mem_union_right _ (mem_union_right _ (mem_union_right _
              (mem_inter.mpr ⟨hx, mem_erase.mpr ⟨hxm,
                mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxB⟩, hxT⟩⟩⟩)))
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hc1 := card_union_le (b ∩ T4) ((b ∩ {m}) ∪ (b ∩ R))
    have hc2 := card_union_le (b ∩ {m}) (b ∩ R)
    have hm_le : (b ∩ {m}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
    have htot : b.card ≤ (b ∩ B5).card + (b ∩ T4).card + (b ∩ {m}).card + (b ∩ R).card := by omega
    have hc4 : b.card = 3 ∨ b.card = 4 := by omega
    have h32 : Nat.choose 3 2 = 3 := by decide
    have h42 : Nat.choose 4 2 = 6 := by decide
    rcases hc4 with h3 | h4
    · simp only [excess, yWeight, h3, h32]
      have hb5_01 : (b ∩ B5).card = 0 ∨ (b ∩ B5).card = 1 := by omega
      have hm_01 : (b ∩ {m}).card = 0 ∨ (b ∩ {m}).card = 1 := by omega
      rcases hb5_01 with hb5v | hb5v <;> rcases hm_01 with hmv | hmv
      · by_cases hq0 : (b ∩ T4).card = 0
        · have hr3 : 3 ≤ (b ∩ R).card := by omega
          have hch : 3 ≤ (b ∩ R).card.choose 2 := (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hr3)
          simp [hb5v, hmv, hq0]; omega
        · by_cases hq1 : (b ∩ T4).card = 1
          · have hr2 : 2 ≤ (b ∩ R).card := by omega
            have hch : 1 ≤ (b ∩ R).card.choose 2 := (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
            simp [hb5v, hmv, hq1]; omega
          · have hq2 : 2 ≤ (b ∩ T4).card := by omega
            simp [hb5v, hmv]; omega
      · by_cases hq0 : (b ∩ T4).card = 0
        · have hr2 : 2 ≤ (b ∩ R).card := by omega
          have hch : 1 ≤ (b ∩ R).card.choose 2 := (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
          simp [hb5v, hmv, hq0]; omega
        · by_cases hq1 : (b ∩ T4).card = 1
          · have hr1 : 1 ≤ (b ∩ R).card := by omega
            simp [hb5v, hmv, hq1]; omega
          · have hq2 : 2 ≤ (b ∩ T4).card := by omega
            simp [hb5v, hmv]; omega
      · by_cases hq0 : (b ∩ T4).card = 0
        · have hr2 : 2 ≤ (b ∩ R).card := by omega
          have hch : 1 ≤ (b ∩ R).card.choose 2 := (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
          simp [hb5v, hmv, hq0]; omega
        · by_cases hq1 : (b ∩ T4).card = 1
          · have hr1 : 1 ≤ (b ∩ R).card := by omega
            simp [hb5v, hmv, hq1]; omega
          · have hq2 : 2 ≤ (b ∩ T4).card := by omega
            simp [hb5v, hmv]; omega
      · by_cases hq0 : (b ∩ T4).card = 0
        · have hr1 : 1 ≤ (b ∩ R).card := by omega
          simp [hb5v, hmv, hq0]; omega
        · have hq1 : 1 ≤ (b ∩ T4).card := by omega
          simp [hb5v, hmv]; omega
    · simp only [excess, yWeight, h4, h42]
      norm_num
      have hb5_01 : (b ∩ B5).card = 0 ∨ (b ∩ B5).card = 1 := by omega
      have hm_01 : (b ∩ {m}).card = 0 ∨ (b ∩ {m}).card = 1 := by omega
      rcases hb5_01 with hb5v | hb5v <;> rcases hm_01 with hmv | hmv
      · by_cases hq0 : (b ∩ T4).card = 0
        · have hr4 : 4 ≤ (b ∩ R).card := by omega
          have hch : 6 ≤ (b ∩ R).card.choose 2 := (by decide : 6 ≤ Nat.choose 4 2).trans (Nat.choose_le_choose 2 hr4)
          simp [hb5v, hmv, hq0]; omega
        · by_cases hq1 : (b ∩ T4).card = 1
          · have hr3 : 3 ≤ (b ∩ R).card := by omega
            have hch : 3 ≤ (b ∩ R).card.choose 2 := (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hr3)
            simp [hb5v, hmv, hq1]; omega
          · by_cases hq2 : (b ∩ T4).card = 2
            · have hr2 : 2 ≤ (b ∩ R).card := by omega
              have hch : 1 ≤ (b ∩ R).card.choose 2 := (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
              simp [hb5v, hmv, hq2] <;> omega
            · have hq3 : 3 ≤ (b ∩ T4).card := by omega
              simp [hb5v, hmv]; omega
      · by_cases hq0 : (b ∩ T4).card = 0
        · have hr3 : 3 ≤ (b ∩ R).card := by omega
          have hch : 3 ≤ (b ∩ R).card.choose 2 := (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hr3)
          simp [hb5v, hmv, hq0]; omega
        · by_cases hq1 : (b ∩ T4).card = 1
          · have hr2 : 2 ≤ (b ∩ R).card := by omega
            have hch : 1 ≤ (b ∩ R).card.choose 2 := (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
            simp [hb5v, hmv, hq1]; omega
          · by_cases hq2 : (b ∩ T4).card = 2
            · have hr1 : 1 ≤ (b ∩ R).card := by omega
              simp [hb5v, hmv, hq2] <;> omega
            · have hq3 : 3 ≤ (b ∩ T4).card := by omega
              simp [hb5v, hmv]; omega
      · by_cases hq0 : (b ∩ T4).card = 0
        · have hr3 : 3 ≤ (b ∩ R).card := by omega
          have hch : 3 ≤ (b ∩ R).card.choose 2 := (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hr3)
          simp [hb5v, hmv, hq0]; omega
        · by_cases hq1 : (b ∩ T4).card = 1
          · have hr2 : 2 ≤ (b ∩ R).card := by omega
            have hch : 1 ≤ (b ∩ R).card.choose 2 := (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
            simp [hb5v, hmv, hq1]; omega
          · by_cases hq2 : (b ∩ T4).card = 2
            · have hr1 : 1 ≤ (b ∩ R).card := by omega
              simp [hb5v, hmv, hq2] <;> omega
            · have hq3 : 3 ≤ (b ∩ T4).card := by omega
              simp [hb5v, hmv]; omega
      · by_cases hq0 : (b ∩ T4).card = 0
        · have hr2 : 2 ≤ (b ∩ R).card := by omega
          have hch : 1 ≤ (b ∩ R).card.choose 2 := (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hr2)
          simp [hb5v, hmv, hq0]; omega
        · by_cases hq1 : (b ∩ T4).card = 1
          · have hr1 : 1 ≤ (b ∩ R).card := by omega
            simp [hb5v, hmv, hq1]; omega
          · have hq2 : 2 ≤ (b ∩ T4).card := by omega
            simp [hb5v, hmv]; omega
  have hsum_le := sum_le_sum hpoint
  simp only [sum_add_distrib, ← mul_sum] at hsum_le
  have hlin3 : ∀ a ∈ L3 L, ∀ b ∈ L3 L, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hab => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
  have hpair : ∑ b ∈ (L3 L).erase B5, (b ∩ R).card.choose 2 ≤ R.card.choose 2 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (sum_choose_two_inter_le_subset (L3 L) hlin3 R)
  have hBR_disj : Disjoint B5 R := by
    rw [disjoint_left]; intro x hxB hxR
    exact (mem_sdiff.mp (mem_sdiff.mp (mem_erase.mp hxR).2).1).2 hxB
  have hBR : ∑ b ∈ (L3 L).erase B5, (b ∩ B5).card * (b ∩ R).card ≤ B5.card * R.card :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (sum_inter_mul_le_prod (L3 L) hlin3 B5 R hBR_disj)
  have hmR_disj : Disjoint ({m} : Block) R := by
    rw [disjoint_left]; intro x hxm hxR
    simp only [mem_singleton] at hxm; subst hxm
    exact (mem_erase.mp hxR).1 rfl
  have hmR : ∑ b ∈ (L3 L).erase B5, (b ∩ {m}).card * (b ∩ R).card ≤ 1 * R.card := by
    refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans ?_
    simpa only [card_singleton] using sum_inter_mul_le_prod (L3 L) hlin3 {m} R hmR_disj
  have hmB5 : Disjoint ({m} : Block) B5 := by simp [Finset.disjoint_singleton_left, hmU]
  have hm_sdeg := sum_inter_erase_sdeg L {m} hB5 hmB5
  simp only [sum_singleton] at hm_sdeg
  rw [sum_yWeight_eq_sum_yAt L T4 B5] at hsum_le
  omega

private lemma V89_card_le_two (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn51 : (L.filter fun b => b.card = 5).card = 1)
    (hL35 : L.card ≤ 35)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    {B5 : Block} (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5) :
    (Finset.univ.filter fun v => 8 ≤ deg2 L v).card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ (Finset.univ.filter fun v => 8 ≤ deg2 L v).card := by omega
  obtain ⟨T, hTsub, hT3⟩ := exists_subset_card_eq h3
  have hTU : Disjoint T B5 := by
    rw [disjoint_left]
    intro v hvT hvB5
    have hv8 : 8 ≤ deg2 L v := (mem_filter.mp (hTsub hvT)).2
    have h7 := (mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c hvB5).1
    omega
  have hR4 : ((Finset.univ \ B5) \ T).card = 4 := by
    have hTU_sub : T ⊆ Finset.univ \ B5 := by
      intro v hv; exact mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hTU hv⟩
    have hU7 : (Finset.univ \ B5).card = 7 := by
      have hc := card_sdiff_add_card_inter (Finset.univ : Block) B5
      simp only [univ_inter, card_fin] at hc; omega
    rw [card_sdiff_of_subset hTU_sub, hU7, hT3]
  have hb := bound_2R_sT L hsize hlin hcov hle5 hn51 hL35 hB5 hB5c hTU
  have hs_le : ∑ v ∈ T, sdeg L v ≤ 9 := by
    calc ∑ v ∈ T, sdeg L v ≤ ∑ _v ∈ T, 3 := by
          refine sum_le_sum ?_
          intro v hvT
          have hv8 : 8 ≤ deg2 L v := (mem_filter.mp (hTsub hvT)).2
          have := deg2_add_sdeg_eq_11 L hsize hlin hcov v
          omega
      _ = 3 * T.card := by simp [sum_const, mul_comm]
      _ = 9 := by rw [hT3]
  dsimp only at hb
  rw [hR4] at hb
  have hch : Nat.choose 4 2 = 6 := by decide
  omega

private lemma V7p_bounds (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn51 : (L.filter fun b => b.card = 5).card = 1)
    (hL35 : L.card ≤ 35)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    {B5 : Block} (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5) :
    (Finset.univ.filter fun v => 7 ≤ deg2 L v).card ≤ 4 ∧
    2 * (Finset.univ.filter fun v => deg2 L v = 9).card +
      (Finset.univ.filter fun v => deg2 L v = 8).card +
      (Finset.univ.filter fun v => deg2 L v = 7).card ≤ 5 := by
  have hle4 := L3_erase_pentad_card_le4 L hle5 hn51 hB5 hB5c
  have h_no5U : ¬ (5 ≤ ((Finset.univ \ B5).filter fun v => 7 ≤ deg2 L v).card) := by
    intro h5
    obtain ⟨T5, hT5sub, hT5c⟩ := exists_subset_card_eq h5
    obtain ⟨m, hmT5⟩ := card_pos.mp (by omega : 0 < T5.card)
    let T4 := T5.erase m
    have hT4c : T4.card = 4 := by rw [card_erase_of_mem hmT5, hT5c]
    have hT4U : Disjoint T4 B5 := by
      rw [disjoint_left]; intro v hv hvB5
      exact (mem_sdiff.mp (mem_filter.mp (hT5sub (mem_of_mem_erase hv))).1).2 hvB5
    have hmU : m ∉ B5 := (mem_sdiff.mp (mem_filter.mp (hT5sub hmT5)).1).2
    have hmT4 : m ∉ T4 := Finset.notMem_erase m T5
    have hm7 : 7 ≤ deg2 L m := (mem_filter.mp (hT5sub hmT5)).2
    have hsm4 : sdeg L m ≤ 4 := by have := deg2_add_sdeg_eq_11 L hsize hlin hcov m; omega
    have hR2 : (((Finset.univ \ B5) \ T4).erase m).card = 2 := by
      have hU7 : (Finset.univ \ B5).card = 7 := by
        have hc := card_sdiff_add_card_inter (Finset.univ : Block) B5
        simp only [univ_inter, card_fin] at hc; omega
      have hT4sub : T4 ⊆ Finset.univ \ B5 := fun v hv =>
        mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hT4U hv⟩
      have hm_in : m ∈ (Finset.univ \ B5) \ T4 :=
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hmU⟩, hmT4⟩
      rw [card_erase_of_mem hm_in, card_sdiff_of_subset hT4sub, hU7, hT4c]
    have hyT4 : ∑ v ∈ T4, yAt L B5 v ≤ 16 := by
      calc ∑ v ∈ T4, yAt L B5 v ≤ ∑ _v ∈ T4, 4 := by
            refine sum_le_sum ?_
            intro v hv
            have hvB5 : v ∉ B5 := disjoint_left.mp hT4U hv
            have hv7 : 7 ≤ deg2 L v := (mem_filter.mp (hT5sub (mem_of_mem_erase hv))).2
            have hsv4 : sdeg L v ≤ 4 := by have := deg2_add_sdeg_eq_11 L hsize hlin hcov v; omega
            exact yAt_le_four_of_sdeg_le_four L B5 hle5 hle4 hvB5 hsv4
        _ = 4 * T4.card := by simp [sum_const, mul_comm]
        _ = 16 := by rw [hT4c]
    have hb5 := bound_5U L hsize hlin hcov hle5 hn51 hL35 hB5 hB5c hT4U hmU hmT4
    dsimp only at hb5
    rw [hR2, hB5c] at hb5
    have hch : Nat.choose 2 2 = 1 := by decide
    omega
  have h_no_kB5 : ∀ (TB TU : Block), TB ⊆ B5 → TU ⊆ Finset.univ \ B5 →
      (∀ v ∈ TB, deg2 L v = 7) → (∀ v ∈ TU, 7 ≤ deg2 L v) →
      TB.card + TU.card = 5 → False := by
    intro TB TU hTBB5 hTUU hTB7 hTU7 hsum5
    have hdead : ∀ b ∈ (L3 L).erase B5, b ∩ B5 ⊆ B5 \ TB := by
      intro b hb
      rcases mem_erase.mp hb with ⟨hbne, hbL3⟩
      intro x hx
      rcases mem_inter.mp hx with ⟨hxb, hxB5⟩
      refine mem_sdiff.mpr ⟨hxB5, fun hxTB => hbne ?_⟩
      exact ((mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c hxB5).2.2
        (by have := hTB7 x hxTB; omega)).2 b hbL3 hxb
    have hTU_disj : Disjoint TU B5 := by
      rw [disjoint_left]; intro v hv1 hv2; exact (mem_sdiff.mp (hTUU hv1)).2 hv2
    have hU7 : (Finset.univ \ B5).card = 7 := by
      have hc := card_sdiff_add_card_inter (Finset.univ : Block) B5
      simp only [univ_inter, card_fin] at hc; omega
    have hRc : ((Finset.univ \ B5) \ TU).card = 7 - TU.card := by
      rw [card_sdiff_of_subset hTUU, hU7]
    have hB5'c : (B5 \ TB).card = 5 - TB.card := by rw [card_sdiff_of_subset hTBB5, hB5c]
    have hyTU : ∑ v ∈ TU, yAt L B5 v ≤ 4 * TU.card := by
      calc ∑ v ∈ TU, yAt L B5 v ≤ ∑ _v ∈ TU, 4 := by
            refine sum_le_sum ?_
            intro v hv
            have hvB5 := disjoint_left.mp hTU_disj hv
            have hsv4 : sdeg L v ≤ 4 := by
              have := deg2_add_sdeg_eq_11 L hsize hlin hcov v; have := hTU7 v hv; omega
            exact yAt_le_four_of_sdeg_le_four L B5 hle5 hle4 hvB5 hsv4
        _ = 4 * TU.card := by simp [sum_const, mul_comm]
    have hTB_cases : TB.card = 0 ∨ TB.card = 1 ∨ TB.card = 2 ∨ TB.card = 3 ∨ TB.card = 4 ∨ TB.card = 5 := by omega
    rcases hTB_cases with h0 | h1 | h2 | h3 | h4 | h5
    · apply h_no5U
      have hTU5 : TU.card = 5 := by omega
      exact (le_of_eq hTU5.symm).trans (card_le_card (fun v hv => mem_filter.mpr ⟨hTUU hv, hTU7 v hv⟩))
    · have hTU4 : TU.card = 4 := by omega
      have hb := bound_825 L hsize hlin hcov hle5 hn51 hL35 hB5 hB5c sdiff_subset hdead hTU_disj
      dsimp only at hb
      rw [hB5'c, hRc, h1, hTU4] at hb
      have hch : Nat.choose (7 - 4) 2 = 3 := by decide
      omega
    · have hTU3 : TU.card = 3 := by omega
      obtain ⟨hb132, hb_eq⟩ := bound_825 L hsize hlin hcov hle5 hn51 hL35 hB5 hB5c sdiff_subset hdead hTU_disj
      rw [hB5'c, hRc, h2, hTU3] at hb132 hb_eq
      have hch : Nat.choose (7 - 3) 2 = 6 := by decide
      have heq132 : 8 * 6 + 2 * ((5 - 2) * (7 - 3)) + 5 * ∑ v ∈ TU, yAt L B5 v = 132 := by omega
      have hy12 : ∑ v ∈ TU, yAt L B5 v = 12 := by omega
      have hblk2 := hb_eq heq132
      rw [hch, hy12] at hblk2
      have h2blks : 2 ≤ ((L3 L).erase B5 |>.filter fun b => b.card = 4 ∧ (b ∩ ((Finset.univ \ B5) \ TU)).card = 3 ∧ (b ∩ TU).card = 0).card := by omega
      obtain ⟨b₁, hb1f, b₂, hb2f, hb12⟩ := one_lt_card.mp h2blks
      have hb1R := (mem_filter.mp hb1f).2.2.1
      have hb2R := (mem_filter.mp hb2f).2.2.1
      have hR4 : ((Finset.univ \ B5) \ TU).card = 4 := by rw [hRc, hTU3]
      have hcap2 : 2 ≤ (b₁ ∩ b₂).card := by
        have hsub1 : (b₁ ∩ ((Finset.univ \ B5) \ TU)) ∩ (b₂ ∩ ((Finset.univ \ B5) \ TU)) ⊆ b₁ ∩ b₂ :=
          Finset.inter_subset_inter inter_subset_left inter_subset_left
        have hu := card_union_add_card_inter (b₁ ∩ ((Finset.univ \ B5) \ TU)) (b₂ ∩ ((Finset.univ \ B5) \ TU))
        have hun_le : ((b₁ ∩ ((Finset.univ \ B5) \ TU)) ∪ (b₂ ∩ ((Finset.univ \ B5) \ TU))).card ≤ 4 := by
          rw [← hR4]
          exact card_le_card (union_subset inter_subset_right inter_subset_right)
        have hc := card_le_card hsub1
        omega
      have hb1L := (mem_filter.mp (mem_of_mem_erase (mem_filter.mp hb1f).1)).1
      have hb2L := (mem_filter.mp (mem_of_mem_erase (mem_filter.mp hb2f).1)).1
      have := hlin b₁ hb1L b₂ hb2L hb12
      omega
    · have hTU2 : TU.card = 2 := by omega
      have hb := bound_20_15 L hsize hlin hcov hle5 hn51 hL35 hB5 hB5c sdiff_subset hdead hTU_disj
      dsimp only at hb
      rw [hB5'c, hRc, h3, hTU2] at hb
      have hch : Nat.choose (7 - 2) 2 = 10 := by decide
      omega
    · have hTU1 : TU.card = 1 := by omega
      have hb := bound_20_15 L hsize hlin hcov hle5 hn51 hL35 hB5 hB5c sdiff_subset hdead hTU_disj
      dsimp only at hb
      rw [hB5'c, hRc, h4, hTU1] at hb
      have hch : Nat.choose (7 - 1) 2 = 15 := by decide
      omega
    · have hTU0 : TU.card = 0 := by omega
      have hB5empty : B5 \ TB = ∅ := by rw [← card_eq_zero, hB5'c, h5]
      have hhex : 22 ≤ ∑ b ∈ (L3 L).erase B5, excess b :=
        excess_erase_pentad L hsize hlin hcov hL35 hB5 hB5c
      have hpt : ∀ b ∈ (L3 L).erase B5, excess b ≤ (b ∩ (Finset.univ \ B5)).card.choose 2 := by
        intro b hb
        have hb_dead := hdead b hb
        rw [hB5empty, Finset.subset_empty] at hb_dead
        have hbU : b ⊆ Finset.univ \ B5 := by
          intro x hx
          refine mem_sdiff.mpr ⟨mem_univ _, fun hxB => ?_⟩
          have : x ∈ b ∩ B5 := mem_inter.mpr ⟨hx, hxB⟩
          rw [hb_dead] at this; simp at this
        have hbi : b ∩ (Finset.univ \ B5) = b := inter_eq_left.mpr hbU
        rw [hbi, excess]
        omega
      have hsum := sum_le_sum hpt
      have hlin3 : ∀ a ∈ L3 L, ∀ b ∈ L3 L, a ≠ b → (a ∩ b).card ≤ 1 :=
        fun a ha b hb hab => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
      have hsub := (Finset.sum_le_sum_of_subset
          (f := fun i : Block => (i ∩ (Finset.univ \ B5)).card.choose 2)
          (erase_subset B5 (L3 L))).trans
        (sum_choose_two_inter_le_subset (L3 L) hlin3 (Finset.univ \ B5))
      rw [hU7] at hsub
      have hch : Nat.choose 7 2 = 21 := by decide
      omega
  have hge7_le4 : (Finset.univ.filter fun v => 7 ≤ deg2 L v).card ≤ 4 := by
    by_contra hgt
    have h5 : 5 ≤ (Finset.univ.filter fun v => 7 ≤ deg2 L v).card := by omega
    obtain ⟨V5, hV5sub, hV5c⟩ := exists_subset_card_eq h5
    let TB := V5 ∩ B5
    let TU := V5 \ B5
    have hcard : TB.card + TU.card = 5 := by
      have hc := card_sdiff_add_card_inter V5 B5
      change TU.card + TB.card = V5.card at hc
      omega
    refine h_no_kB5 TB TU inter_subset_right (fun v hv => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩) ?_ ?_ hcard
    · intro v hv
      have hv7 : 7 ≤ deg2 L v := (mem_filter.mp (hV5sub (mem_inter.mp hv).1)).2
      exact ((mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c (mem_inter.mp hv).2).2.2 (by omega)).1
    · intro v hv
      exact (mem_filter.mp (hV5sub (mem_sdiff.mp hv).1)).2
  have hV9_le2 := V89_card_le_two L hsize hlin hcov hle5 hn51 hL35 hsupp hB5 hB5c
  have hV9sub : (Finset.univ.filter fun v => deg2 L v = 9) ⊆ Finset.univ.filter fun v => 8 ≤ deg2 L v :=
    fun v hv => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv).2; omega⟩
  have hV9c_le2 : (Finset.univ.filter fun v => deg2 L v = 9).card ≤ 2 :=
    (card_le_card hV9sub).trans hV9_le2
  have hpart_ge7 : (Finset.univ.filter fun v => deg2 L v = 9).card +
      (Finset.univ.filter fun v => deg2 L v = 8).card +
      (Finset.univ.filter fun v => deg2 L v = 7).card =
      (Finset.univ.filter fun v => 7 ≤ deg2 L v).card := by
    have heq : Finset.univ.filter (fun v => 7 ≤ deg2 L v) =
        (Finset.univ.filter fun v => deg2 L v = 9) ∪
        ((Finset.univ.filter fun v => deg2 L v = 8) ∪ (Finset.univ.filter fun v => deg2 L v = 7)) := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_union]
      have := deg2_le_9 L hsize hlin hcov hsupp v
      omega
    rw [heq, card_union_of_disjoint, card_union_of_disjoint]
    · ring
    · rw [disjoint_left]; intro v h1 h2; simp only [mem_filter] at h1 h2; omega
    · rw [disjoint_left]; intro v h1 h2; simp only [mem_filter, mem_union] at h1 h2; omega
  refine ⟨hge7_le4, ?_⟩
  by_contra hgt5
  have hV9_ge2 : (Finset.univ.filter fun v => deg2 L v = 9).card = 2 := by omega
  have hsum4 : (Finset.univ.filter fun v => 7 ≤ deg2 L v).card = 4 := by omega
  obtain ⟨v₁, v₂, hv12, hv9set⟩ := card_eq_two.mp hV9_ge2
  have hv19 : deg2 L v₁ = 9 := (mem_filter.mp (by rw [hv9set]; simp : v₁ ∈ _)).2
  have hv29 : deg2 L v₂ = 9 := (mem_filter.mp (by rw [hv9set]; simp : v₂ ∈ _)).2
  have hv1U : v₁ ∉ B5 := fun hvB => by
    have := (mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c hvB).1; omega
  have hv2U : v₂ ∉ B5 := fun hvB => by
    have := (mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c hvB).1; omega
  let W2 := (Finset.univ.filter fun v => 7 ≤ deg2 L v) \ {v₁, v₂}
  have hW2c : W2.card = 2 := by
    have hsub : ({v₁, v₂} : Block) ⊆ Finset.univ.filter fun v => 7 ≤ deg2 L v := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    rw [card_sdiff_of_subset hsub, hsum4, card_pair hv12]
  have hW2_TB : (W2 ∩ B5).card = 0 ∨ (W2 ∩ B5).card = 1 ∨ (W2 ∩ B5).card = 2 := by
    have := (card_le_card (inter_subset_left : W2 ∩ B5 ⊆ W2))
    omega
  rcases hW2_TB with h0 | h1 | h2
  ·
    obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < W2.card)
    have hu₁U : u₁ ∉ B5 := fun huB => by
      have : u₁ ∈ W2 ∩ B5 := mem_inter.mpr ⟨hu₁, huB⟩
      rw [card_eq_zero.mp h0] at this; simp at this
    have hu₁7 : 7 ≤ deg2 L u₁ := (mem_filter.mp (mem_sdiff.mp hu₁).1).2
    have hu₁_ne1 : u₁ ≠ v₁ := fun h => (mem_sdiff.mp hu₁).2 (by simp [h])
    have hu₁_ne2 : u₁ ≠ v₂ := fun h => (mem_sdiff.mp hu₁).2 (by simp [h])
    let T : Block := {v₁, v₂, u₁}
    have hT3 : T.card = 3 := by
      rw [card_insert_of_notMem (by simp [hv12, hu₁_ne1.symm]), card_pair hu₁_ne2.symm]
    have hTU : Disjoint T B5 := by
      rw [disjoint_left]; intro x hx hxB
      simp only [T, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> contradiction
    have hR4 : ((Finset.univ \ B5) \ T).card = 4 := by
      have hU7 : (Finset.univ \ B5).card = 7 := by
        have hc := card_sdiff_add_card_inter (Finset.univ : Block) B5
        simp only [univ_inter, card_fin] at hc; omega
      have hTsub : T ⊆ Finset.univ \ B5 := fun x hx => mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hTU hx⟩
      rw [card_sdiff_of_subset hTsub, hU7, hT3]
    have hb := bound_2R_sT L hsize hlin hcov hle5 hn51 hL35 hB5 hB5c hTU
    have hs1 : sdeg L v₁ = 2 := by have := deg2_add_sdeg_eq_11 L hsize hlin hcov v₁; omega
    have hs2 : sdeg L v₂ = 2 := by have := deg2_add_sdeg_eq_11 L hsize hlin hcov v₂; omega
    have hsu : sdeg L u₁ ≤ 4 := by have := deg2_add_sdeg_eq_11 L hsize hlin hcov u₁; omega
    have hsumT : ∑ v ∈ T, sdeg L v ≤ 8 := by
      rw [Finset.sum_insert (by simp [hv12, hu₁_ne1.symm]), sum_pair hu₁_ne2.symm]
      omega
    dsimp only at hb
    rw [hR4] at hb
    have hch : Nat.choose 4 2 = 6 := by decide
    omega
  ·
    have hW2_sdiff : (W2 \ B5).card = 1 := by
      have hc := card_sdiff_add_card_inter W2 B5; omega
    obtain ⟨u₁, hu₁⟩ := card_eq_one.mp hW2_sdiff
    have hu₁W2 : u₁ ∈ W2 := (mem_sdiff.mp (hu₁ ▸ mem_singleton_self _)).1
    have hu₁U : u₁ ∉ B5 := (mem_sdiff.mp (hu₁ ▸ mem_singleton_self _)).2
    have hu₁7 : 7 ≤ deg2 L u₁ := (mem_filter.mp (mem_sdiff.mp hu₁W2).1).2
    have hu₁_ne1 : u₁ ≠ v₁ := fun h => (mem_sdiff.mp hu₁W2).2 (by simp [h])
    have hu₁_ne2 : u₁ ≠ v₂ := fun h => (mem_sdiff.mp hu₁W2).2 (by simp [h])
    let T : Block := {v₁, v₂, u₁}
    have hT3 : T.card = 3 := by
      rw [card_insert_of_notMem (by simp [hv12, hu₁_ne1.symm]), card_pair hu₁_ne2.symm]
    have hTU : Disjoint T B5 := by
      rw [disjoint_left]; intro x hx hxB
      simp only [T, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> contradiction
    have hR4 : ((Finset.univ \ B5) \ T).card = 4 := by
      have hU7 : (Finset.univ \ B5).card = 7 := by
        have hc := card_sdiff_add_card_inter (Finset.univ : Block) B5
        simp only [univ_inter, card_fin] at hc; omega
      have hTsub : T ⊆ Finset.univ \ B5 := fun x hx => mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hTU hx⟩
      rw [card_sdiff_of_subset hTsub, hU7, hT3]
    have hb := bound_2R_sT L hsize hlin hcov hle5 hn51 hL35 hB5 hB5c hTU
    have hs1 : sdeg L v₁ = 2 := by have := deg2_add_sdeg_eq_11 L hsize hlin hcov v₁; omega
    have hs2 : sdeg L v₂ = 2 := by have := deg2_add_sdeg_eq_11 L hsize hlin hcov v₂; omega
    have hsu : sdeg L u₁ ≤ 4 := by have := deg2_add_sdeg_eq_11 L hsize hlin hcov u₁; omega
    have hsumT : ∑ v ∈ T, sdeg L v ≤ 8 := by
      rw [Finset.sum_insert (by simp [hv12, hu₁_ne1.symm]), sum_pair hu₁_ne2.symm]
      omega
    dsimp only at hb
    rw [hR4] at hb
    have hch : Nat.choose 4 2 = 6 := by decide
    omega
  ·
    have hW2sub : W2 ⊆ B5 := by
      have hc := card_sdiff_add_card_inter W2 B5
      have h0 : (W2 \ B5).card = 0 := by omega
      rw [card_eq_zero] at h0
      exact sdiff_eq_empty_iff_subset.mp h0
    have hdead : ∀ b ∈ (L3 L).erase B5, b ∩ B5 ⊆ B5 \ W2 := by
      intro b hb
      rcases mem_erase.mp hb with ⟨hbne, hbL3⟩
      intro x hx
      rcases mem_inter.mp hx with ⟨hxb, hxB5⟩
      refine mem_sdiff.mpr ⟨hxB5, fun hxW2 => hbne ?_⟩
      have hx7 : 7 ≤ deg2 L x := (mem_filter.mp (mem_sdiff.mp hxW2).1).2
      exact ((mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c hxB5).2.2 (by omega)).2 b hbL3 hxb
    let T : Block := {v₁, v₂}
    have hTU : Disjoint T B5 := by
      rw [disjoint_left]; intro x hx hxB
      simp only [T, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> contradiction
    have hB5'c : (B5 \ W2).card = 3 := by rw [card_sdiff_of_subset hW2sub, hB5c, hW2c]
    have hR5 : ((Finset.univ \ B5) \ T).card = 5 := by
      have hU7 : (Finset.univ \ B5).card = 7 := by
        have hc := card_sdiff_add_card_inter (Finset.univ : Block) B5
        simp only [univ_inter, card_fin] at hc; omega
      have hTsub : T ⊆ Finset.univ \ B5 := fun x hx => mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hTU hx⟩
      rw [card_sdiff_of_subset hTsub, hU7, card_pair hv12]
    have hyT4 : ∑ v ∈ T, yAt L B5 v ≤ 4 := by
      rw [sum_pair hv12]
      have hs1 : sdeg L v₁ ≤ 2 := by have := deg2_add_sdeg_eq_11 L hsize hlin hcov v₁; omega
      have hs2 : sdeg L v₂ ≤ 2 := by have := deg2_add_sdeg_eq_11 L hsize hlin hcov v₂; omega
      exact Nat.add_le_add (yAt_le_two_of_sdeg_le_two L B5 hv1U hs1) (yAt_le_two_of_sdeg_le_two L B5 hv2U hs2)
    have hb := (bound_825 L hsize hlin hcov hle5 hn51 hL35 hB5 hB5c sdiff_subset hdead hTU).1
    rw [hB5'c, hR5] at hb
    have hch : Nat.choose 5 2 = 10 := by decide
    omega

/-! ## Case n_5 = 1: Structural helpers and Stage 1 (`Valid89Match`) -/

private lemma exists_block_of_color (L : Blocks)
    (hnocol5 : ¬ ∃ c5 : ↑(L3 L) → Fin 5,
      ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c5 A ≠ c5 B)
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c : Fin 6) :
    ∃ (b : Block) (hb : b ∈ L3 L), c3 ⟨b, hb⟩ = c := by
  by_contra hno
  push Not at hno
  apply hnocol5
  refine ⟨fun a => if h : (c3 a).val < c.val then ⟨(c3 a).val, by omega⟩
      else ⟨(c3 a).val - 1, by
        have hne : c3 a ≠ c := hno a.1 a.2
        have : (c3 a).val ≠ c.val := fun he => hne (Fin.ext he)
        omega⟩, ?_⟩
  intro A B hAB hI heq
  have hneq := hc3 A B hAB hI
  have hA : c3 A ≠ c := hno A.1 A.2
  have hB : c3 B ≠ c := hno B.1 B.2
  have hAv : (c3 A).val ≠ c.val := fun he => hA (Fin.ext he)
  have hBv : (c3 B).val ≠ c.val := fun he => hB (Fin.ext he)
  have hABv : (c3 A).val ≠ (c3 B).val := fun he => hneq (Fin.ext he)
  simp only [Fin.ext_iff] at heq
  split_ifs at heq <;> simp only [Fin.val_mk] at heq <;> omega

private lemma no_L3_pair_of_L2 (L : Blocks)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {u v : Fin 12} (huvL2 : ({u, v} : Block) ∈ L2 L) :
    ∀ b ∈ L3 L, u ∈ b → v ∉ b := by
  intro b hbL3 hub hvb
  have hne : ({u, v} : Block) ≠ b := by
    intro h
    have h2 : ({u, v} : Block).card = 2 := (mem_filter.mp huvL2).2
    have h3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
    rw [h] at h2; omega
  have huv_ne : u ≠ v := by
    intro h
    have h2 : ({u, v} : Block).card = 2 := (mem_filter.mp huvL2).2
    rw [h, Finset.pair_eq_singleton, card_singleton] at h2; omega
  have hsub : ({u, v} : Block) ⊆ ({u, v} ∩ b) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by simp, by assumption⟩
  have hle := hlin {u, v} (mem_filter.mp huvL2).1 b (mem_filter.mp hbL3).1 hne
  have hc2 : ({u, v} : Block).card ≤ ({u, v} ∩ b).card := card_le_card hsub
  rw [card_pair huv_ne] at hc2
  omega

private lemma d3_eq_1_of_deg2_eq_7_mem_B5 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    {B5 : Block} (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5)
    {u : Fin 12} (huB5 : u ∈ B5) (hu7 : deg2 L u = 7) :
    d3 L u = 1 ∧ ∀ b ∈ L3 L, u ∈ b → b = B5 := by
  refine ⟨?_, ?_⟩
  · have huniq := ((mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c huB5).2.2 (by omega)).2
    have hfilt1 : (L3 L).filter (fun b => u ∈ b) = {B5} := eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨hB5, huB5⟩, fun b hb => huniq b (mem_filter.mp hb).1 (mem_filter.mp hb).2⟩
    unfold d3; rw [hfilt1, card_singleton]
  · exact ((mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c huB5).2.2 (by omega)).2

private lemma blocks_of_deg2_eq_7_not_mem_B5 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn51 : (L.filter fun b => b.card = 5).card = 1)
    {B5 : Block} (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5)
    {u : Fin 12} (huU : u ∉ B5) (hu7 : deg2 L u = 7) :
    d3 L u = 2 ∧ ∃ b₁ b₂ : Block, b₁ ∈ L3 L ∧ b₂ ∈ L3 L ∧ b₁ ≠ b₂ ∧
      b₁.card = 3 ∧ b₂.card = 3 ∧ u ∈ b₁ ∧ u ∈ b₂ ∧
      ∀ b ∈ L3 L, u ∈ b → b = b₁ ∨ b = b₂ := by
  have hle4 := L3_erase_pentad_card_le4 L hle5 hn51 hB5 hB5c
  have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov u
  have hs4 : sdeg L u = 4 := by omega
  let Bu := (L3 L).filter fun b => u ∈ b
  have h_b34 : ∀ b ∈ Bu, 2 ≤ b.card - 1 ∧ b.card - 1 ≤ 3 := by
    intro b hb
    rcases mem_filter.mp hb with ⟨hbL3, hub⟩
    have hbne : b ≠ B5 := fun he => huU (he ▸ hub)
    have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
    have hb4 : b.card ≤ 4 := hle4 b hbL3 hbne
    omega
  have h_lb : 2 * Bu.card ≤ 4 := by
    have hs : 2 * Bu.card ≤ ∑ b ∈ Bu, (b.card - 1) := by
      calc 2 * Bu.card = ∑ _b ∈ Bu, 2 := by simp [sum_const, mul_comm]
        _ ≤ ∑ b ∈ Bu, (b.card - 1) := sum_le_sum fun b hb => (h_b34 b hb).1
    have : ∑ b ∈ Bu, (b.card - 1) = sdeg L u := rfl
    omega
  have h_ub : 4 ≤ 3 * Bu.card := by
    have hs : ∑ b ∈ Bu, (b.card - 1) ≤ 3 * Bu.card := by
      calc ∑ b ∈ Bu, (b.card - 1) ≤ ∑ _b ∈ Bu, 3 := sum_le_sum fun b hb => (h_b34 b hb).2
        _ = 3 * Bu.card := by simp [sum_const, mul_comm]
    have : ∑ b ∈ Bu, (b.card - 1) = sdeg L u := rfl
    omega
  have hBu2 : Bu.card = 2 := by omega
  obtain ⟨b₁, b₂, hb12, hBu_eq⟩ := card_eq_two.mp hBu2
  have hb₁Bu : b₁ ∈ Bu := hBu_eq ▸ mem_insert_self _ _
  have hb₂Bu : b₂ ∈ Bu := hBu_eq ▸ by simp
  have hs_eq : (b₁.card - 1) + (b₂.card - 1) = 4 := by
    have hs : ∑ b ∈ Bu, (b.card - 1) = 4 := hs4
    rw [hBu_eq, sum_pair hb12] at hs
    exact hs
  have hb₁_bounds := h_b34 b₁ hb₁Bu
  have hb₂_bounds := h_b34 b₂ hb₂Bu
  have hb₁c : b₁.card = 3 := by omega
  have hb₂c : b₂.card = 3 := by omega
  refine ⟨hBu2, b₁, b₂, (mem_filter.mp hb₁Bu).1, (mem_filter.mp hb₂Bu).1,
    hb12, hb₁c, hb₂c, (mem_filter.mp hb₁Bu).2, (mem_filter.mp hb₂Bu).2, ?_⟩
  intro b hb hub
  have hmem : b ∈ Bu := mem_filter.mpr ⟨hb, hub⟩
  rw [hBu_eq] at hmem
  exact mem_insert.mp hmem |>.imp id (fun h => mem_singleton.mp h)

private lemma blocks_of_deg2_eq_6 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn51 : (L.filter fun b => b.card = 5).card = 1)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    {B5 : Block} (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5)
    {u : Fin 12} (hu6 : deg2 L u = 6) :
    u ∉ B5 ∧ d3 L u = 2 ∧ ∃ b₃ b₄ : Block, b₃ ∈ L3 L ∧ b₄ ∈ L3 L ∧ b₃ ≠ b₄ ∧
      b₃.card = 3 ∧ b₄.card = 4 ∧ u ∈ b₃ ∧ u ∈ b₄ ∧
      ∀ b ∈ L3 L, u ∈ b → b = b₃ ∨ b = b₄ := by
  have huU : u ∉ B5 := fun huB =>
    (mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c huB).2.1 hu6
  have hle4 := L3_erase_pentad_card_le4 L hle5 hn51 hB5 hB5c
  have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov u
  have hs5 : sdeg L u = 5 := by omega
  let Bu := (L3 L).filter fun b => u ∈ b
  have h_b34 : ∀ b ∈ Bu, 2 ≤ b.card - 1 ∧ b.card - 1 ≤ 3 := by
    intro b hb
    rcases mem_filter.mp hb with ⟨hbL3, hub⟩
    have hbne : b ≠ B5 := fun he => huU (he ▸ hub)
    have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
    have hb4 : b.card ≤ 4 := hle4 b hbL3 hbne
    omega
  have h_lb : 2 * Bu.card ≤ 5 := by
    have hs : 2 * Bu.card ≤ ∑ b ∈ Bu, (b.card - 1) := by
      calc 2 * Bu.card = ∑ _b ∈ Bu, 2 := by simp [sum_const, mul_comm]
        _ ≤ ∑ b ∈ Bu, (b.card - 1) := sum_le_sum fun b hb => (h_b34 b hb).1
    have : ∑ b ∈ Bu, (b.card - 1) = sdeg L u := rfl
    omega
  have h_ub : 5 ≤ 3 * Bu.card := by
    have hs : ∑ b ∈ Bu, (b.card - 1) ≤ 3 * Bu.card := by
      calc ∑ b ∈ Bu, (b.card - 1) ≤ ∑ _b ∈ Bu, 3 := sum_le_sum fun b hb => (h_b34 b hb).2
        _ = 3 * Bu.card := by simp [sum_const, mul_comm]
    have : ∑ b ∈ Bu, (b.card - 1) = sdeg L u := rfl
    omega
  have hBu2 : Bu.card = 2 := by omega
  obtain ⟨b₁, b₂, hb12, hBu_eq⟩ := card_eq_two.mp hBu2
  have hb₁Bu : b₁ ∈ Bu := hBu_eq ▸ mem_insert_self _ _
  have hb₂Bu : b₂ ∈ Bu := hBu_eq ▸ by simp
  have hs_eq : (b₁.card - 1) + (b₂.card - 1) = 5 := by
    have hs : ∑ b ∈ Bu, (b.card - 1) = 5 := hs5
    rw [hBu_eq, sum_pair hb12] at hs
    exact hs
  have hb₁_b := h_b34 b₁ hb₁Bu
  have hb₂_b := h_b34 b₂ hb₂Bu
  have hAll : ∀ b ∈ L3 L, u ∈ b → b = b₁ ∨ b = b₂ := by
    intro b hb hub
    have hmem : b ∈ Bu := mem_filter.mpr ⟨hb, hub⟩
    rw [hBu_eq] at hmem
    exact mem_insert.mp hmem |>.imp id (fun h => mem_singleton.mp h)
  rcases Nat.lt_or_ge b₁.card 4 with hb1_lt | hb1_ge
  · have hb1c : b₁.card = 3 := by omega
    have hb2c : b₂.card = 4 := by omega
    exact ⟨huU, hBu2, b₁, b₂, (mem_filter.mp hb₁Bu).1, (mem_filter.mp hb₂Bu).1,
      hb12, hb1c, hb2c, (mem_filter.mp hb₁Bu).2, (mem_filter.mp hb₂Bu).2, hAll⟩
  · have hb1c : b₁.card = 4 := by omega
    have hb2c : b₂.card = 3 := by omega
    refine ⟨huU, hBu2, b₂, b₁, (mem_filter.mp hb₂Bu).1, (mem_filter.mp hb₁Bu).1,
      hb12.symm, hb2c, hb1c, (mem_filter.mp hb₂Bu).2, (mem_filter.mp hb₁Bu).2, ?_⟩
    intro b hb hub
    exact (hAll b hb hub).symm

private lemma d3_le_4_of_mem_B5_L2 (L : Blocks)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {B5 : Block} (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5)
    {u v : Fin 12} (hvB5 : v ∈ B5) (huvL2 : ({u, v} : Block) ∈ L2 L) :
    u ∉ B5 ∧ d3 L v ≤ 4 := by
  have huU : u ∉ B5 := by
    intro huB5
    have hne : ({u, v} : Block) ≠ B5 := by
      intro h; have h2 : ({u, v} : Block).card = 2 := (mem_filter.mp huvL2).2
      rw [h] at h2; omega
    have huv : u ≠ v := by
      intro h; have h2 : ({u, v} : Block).card = 2 := (mem_filter.mp huvL2).2
      rw [h, Finset.pair_eq_singleton, card_singleton] at h2; omega
    have hsub : ({u, v} : Block) ⊆ ({u, v} ∩ B5) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by simp, by assumption⟩
    have hc := card_le_card hsub
    rw [card_pair huv] at hc
    have h1 := hlin _ (mem_filter.mp huvL2).1 _ (mem_filter.mp hB5).1 hne
    omega
  refine ⟨huU, ?_⟩
  let Bv := ((L3 L).filter fun b => v ∈ b).erase B5
  have hBv_disj : ∀ b₁ ∈ Bv, ∀ b₂ ∈ Bv, b₁ ≠ b₂ → Disjoint (b₁.erase v) (b₂.erase v) := by
    intro b₁ hb₁ b₂ hb₂ h12
    rw [disjoint_left]
    intro x hx1 hx2
    have hxne : x ≠ v := (mem_erase.mp hx1).1
    have hxb1 : x ∈ b₁ := (mem_erase.mp hx1).2
    have hxb2 : x ∈ b₂ := (mem_erase.mp hx2).2
    have hvb1 : v ∈ b₁ := (mem_filter.mp (mem_of_mem_erase hb₁)).2
    have hvb2 : v ∈ b₂ := (mem_filter.mp (mem_of_mem_erase hb₂)).2
    have hb1L : b₁ ∈ L := (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hb₁)).1).1
    have hb2L : b₂ ∈ L := (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hb₂)).1).1
    have hsub : ({x, v} : Block) ⊆ b₁ ∩ b₂ := by
      intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
    have h1 := hlin b₁ hb1L b₂ hb2L h12
    have hc := card_le_card hsub
    rw [card_pair hxne] at hc
    omega
  have hBv_sub : Bv.biUnion (fun b => b.erase v) ⊆ (Finset.univ \ B5).erase u := by
    intro x hx
    rcases mem_biUnion.mp hx with ⟨b, hb, hxb⟩
    rcases mem_erase.mp hb with ⟨hbne, hbf⟩
    rcases mem_filter.mp hbf with ⟨hbL3, hvb⟩
    rcases mem_erase.mp hxb with ⟨hxne, hxb'⟩
    have hxu : x ≠ u := by
      rintro rfl
      exact no_L3_pair_of_L2 L hlin huvL2 b hbL3 hxb' hvb
    have hxB5 : x ∉ B5 := by
      intro hxB
      have hsub : ({x, v} : Block) ⊆ b ∩ B5 := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
      have h1 := hlin b (mem_filter.mp hbL3).1 B5 (mem_filter.mp hB5).1 hbne
      have hc := card_le_card hsub
      rw [card_pair hxne] at hc
      omega
    exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨mem_univ _, hxB5⟩⟩
  have hcard_u : (Bv.biUnion fun b => b.erase v).card = ∑ b ∈ Bv, (b.erase v).card :=
    card_biUnion fun b₁ hb₁ b₂ hb₂ h12 => hBv_disj b₁ hb₁ b₂ hb₂ h12
  have hsum2 : 2 * Bv.card ≤ ∑ b ∈ Bv, (b.erase v).card := by
    calc 2 * Bv.card = ∑ _b ∈ Bv, 2 := by simp [sum_const, mul_comm]
      _ ≤ ∑ b ∈ Bv, (b.erase v).card := by
        refine sum_le_sum fun b hb => ?_
        have hbL3 := (mem_filter.mp (mem_of_mem_erase hb)).1
        have hvb := (mem_filter.mp (mem_of_mem_erase hb)).2
        have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
        rw [card_erase_of_mem hvb]; omega
  have hU6 : ((Finset.univ \ B5).erase u).card = 6 := by
    have hU7 : (Finset.univ \ B5).card = 7 := by
      have hc := card_sdiff_add_card_inter (Finset.univ : Block) B5
      simp only [univ_inter, card_fin] at hc; omega
    have hu_in : u ∈ Finset.univ \ B5 := mem_sdiff.mpr ⟨mem_univ _, huU⟩
    rw [card_erase_of_mem hu_in, hU7]
  have hle6 := (card_le_card hBv_sub).trans_eq hU6
  have hd_eq : Bv.card + 1 = d3 L v := by
    unfold d3
    exact Finset.card_erase_add_one (mem_filter.mpr ⟨hB5, hvB5⟩)
  omega

private lemma match_from_D5
    (D : Finset (Fin 6)) (hD5 : D.card = 5)
    (F : Fin 6 → Block) (need : ℕ) (hneed2 : 2 ≤ need) (hneed3 : need ≤ 3)
    (h3 : ∀ S ⊆ D, S.card = 3 → 1 ≤ (S.biUnion F).card)
    (h4 : ∀ S ⊆ D, S.card = 4 → 2 ≤ (S.biUnion F).card)
    (h5 : need ≤ (D.biUnion F).card) :
    ∃ M : Finset (Fin 6 × Fin 12), M.card = need ∧
      (∀ p ∈ M, p.1 ∈ D ∧ p.2 ∈ F p.1) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
  classical
  let Ms := (D ×ˢ D.biUnion F).powerset.filter fun M : Finset (Fin 6 × Fin 12) =>
    (∀ p ∈ M, p.1 ∈ D ∧ p.2 ∈ F p.1) ∧
    (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2)
  have hne : Ms.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_, ?_⟩⟩
    · intro p hp; simp at hp
    · intro p hp; simp at hp
  obtain ⟨M, hMMs, hmax⟩ := Finset.exists_max_image Ms Finset.card hne
  rcases mem_filter.mp hMMs with ⟨_, hMF, hMinj⟩
  have mem_Ms : ∀ M' : Finset (Fin 6 × Fin 12),
      (∀ p ∈ M', p.1 ∈ D ∧ p.2 ∈ F p.1) →
      (∀ p ∈ M', ∀ q ∈ M', p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) → M' ∈ Ms := by
    intro M' h1 h2
    refine mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, h1, h2⟩
    intro p hp
    exact Finset.mem_product.mpr ⟨(h1 p hp).1, mem_biUnion.mpr ⟨p.1, (h1 p hp).1, (h1 p hp).2⟩⟩
  by_cases hge : need ≤ M.card
  · obtain ⟨M', hM'sub, hM'c⟩ := exists_subset_card_eq hge
    exact ⟨M', hM'c, fun p hp => hMF p (hM'sub hp), fun p hp q hq => hMinj p (hM'sub hp) q (hM'sub hq)⟩
  exfalso
  have hlt : M.card < need := by omega
  rcases (by omega : M.card ≤ 1 ∨ M.card = 2) with h01 | h2
  · interval_cases hc0 : M.card
    · have hpos : 0 < (D.biUnion F).card := by omega
      obtain ⟨v, hv⟩ := card_pos.mp hpos
      obtain ⟨c, hcD, hvc⟩ := mem_biUnion.mp hv
      have hM' := mem_Ms {(c, v)}
        (fun p hp => by rw [mem_singleton.mp hp]; exact ⟨hcD, hvc⟩)
        (fun p hp q hq hpq => by rw [mem_singleton.mp hp, mem_singleton.mp hq] at hpq; exact absurd rfl hpq)
      have hle := hmax {(c, v)} hM'
      rw [card_singleton] at hle; omega
    · obtain ⟨⟨c₁, v₁⟩, hM1⟩ := card_eq_one.mp hc0
      have hc₁v₁ := hMF (c₁, v₁) (hM1 ▸ mem_singleton_self _)
      let S := D.erase c₁
      have hS4 : S.card = 4 := by rw [card_erase_of_mem hc₁v₁.1, hD5]
      have hS2 := h4 S (erase_subset _ _) hS4
      have hdiff : ((S.biUnion F).erase v₁).Nonempty := by
        by_cases hv : v₁ ∈ S.biUnion F
        · rw [← card_pos, card_erase_of_mem hv]; omega
        · rw [erase_eq_of_notMem hv, ← card_pos]; omega
      obtain ⟨v₂, hv₂⟩ := hdiff
      have hv₂₁ : v₂ ≠ v₁ := (mem_erase.mp hv₂).1
      obtain ⟨c₂, hc₂S, hv₂c⟩ := mem_biUnion.mp (mem_erase.mp hv₂).2
      have hc₂₁ : c₂ ≠ c₁ := (mem_erase.mp hc₂S).1
      have hc₂D : c₂ ∈ D := (mem_erase.mp hc₂S).2
      have hM' := mem_Ms {(c₁, v₁), (c₂, v₂)}
        (fun p hp => by
          rcases mem_insert.mp hp with rfl | hp'
          · exact hc₁v₁
          · rw [mem_singleton.mp hp']; exact ⟨hc₂D, hv₂c⟩)
        (fun p hp q hq hpq => by
          rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
          · exact absurd rfl hpq
          · rw [mem_singleton.mp hq']; exact ⟨hc₂₁.symm, hv₂₁.symm⟩
          · rw [mem_singleton.mp hp']; exact ⟨hc₂₁, hv₂₁⟩
          · rw [mem_singleton.mp hp', mem_singleton.mp hq'] at hpq; exact absurd rfl hpq)
      have hpair : ({(c₁, v₁), (c₂, v₂)} : Finset (Fin 6 × Fin 12)).card = 2 :=
        card_pair (fun h => hc₂₁.symm (congrArg Prod.fst h))
      have hle := hmax _ hM'
      omega
  ·
    have hM2 : M.card = 2 := by omega
    obtain ⟨p₁, p₂, hp12, hM_eq⟩ := card_eq_two.mp hM2
    rcases p₁ with ⟨c₁, v₁⟩; rcases p₂ with ⟨c₂, v₂⟩
    have hp1M : (c₁, v₁) ∈ M := hM_eq ▸ mem_insert_self _ _
    have hp2M : (c₂, v₂) ∈ M := hM_eq ▸ by simp
    have hc₁v₁ := hMF (c₁, v₁) hp1M
    have hc₂v₂ := hMF (c₂, v₂) hp2M
    have hc12 : c₁ ≠ c₂ := (hMinj _ hp1M _ hp2M hp12).1
    have hv12 : v₁ ≠ v₂ := (hMinj _ hp1M _ hp2M hp12).2
    let A := (D.erase c₁).erase c₂
    have hc2_in : c₂ ∈ D.erase c₁ := mem_erase.mpr ⟨hc12.symm, hc₂v₂.1⟩
    have hA3 : A.card = 3 := by
      rw [card_erase_of_mem hc2_in, card_erase_of_mem hc₁v₁.1, hD5]
    have hAsub : A ⊆ D := (erase_subset _ _).trans (erase_subset _ _)
    have hA_le2 : A.biUnion F ⊆ {v₁, v₂} := by
      intro w hw
      by_contra hnot
      simp only [mem_insert, mem_singleton, not_or] at hnot
      obtain ⟨c₃, hc₃A, hwc₃⟩ := mem_biUnion.mp hw
      have hc₃₁ : c₃ ≠ c₁ := (mem_erase.mp (mem_of_mem_erase hc₃A)).1
      have hc₃₂ : c₃ ≠ c₂ := (mem_erase.mp hc₃A).1
      have hc₃D : c₃ ∈ D := hAsub hc₃A
      let M' := insert (c₃, w) M
      have hM' := mem_Ms M'
        (fun p hp => by
          rcases mem_insert.mp hp with rfl | hpM
          · exact ⟨hc₃D, hwc₃⟩
          · exact hMF p hpM)
        (fun p hp q hq hpq => by
          rcases mem_insert.mp hp with rfl | hpM <;> rcases mem_insert.mp hq with rfl | hqM
          · exact absurd rfl hpq
          · rw [hM_eq] at hqM
            rcases mem_insert.mp hqM with rfl | hq2
            · exact ⟨hc₃₁, hnot.1⟩
            · rw [mem_singleton.mp hq2]; exact ⟨hc₃₂, hnot.2⟩
          · rw [hM_eq] at hpM
            rcases mem_insert.mp hpM with rfl | hp2
            · exact ⟨hc₃₁.symm, Ne.symm hnot.1⟩
            · rw [mem_singleton.mp hp2]; exact ⟨hc₃₂.symm, Ne.symm hnot.2⟩
          · exact hMinj p hpM q hqM hpq)
      have hnotM : (c₃, w) ∉ M := by
        rw [hM_eq]; simp [hc₃₁, hc₃₂]
      have hle := hmax M' hM'
      rw [card_insert_of_notMem hnotM, hM2] at hle; omega
    have hD3 : ((D.biUnion F) \ {v₁, v₂}).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
      have hle2 : (D.biUnion F).card ≤ 2 := (card_le_card hem).trans (by rw [card_pair hv12])
      omega
    obtain ⟨w, hw_sdiff⟩ := hD3
    obtain ⟨hwD, hw12⟩ := mem_sdiff.mp hw_sdiff
    simp only [mem_insert, mem_singleton, not_or] at hw12
    obtain ⟨c₀, hc₀D, hwc₀⟩ := mem_biUnion.mp hwD
    have hc₀_pair : c₀ = c₁ ∨ c₀ = c₂ := by
      by_contra hnot
      push Not at hnot
      have hc₀A : c₀ ∈ A := mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, hc₀D⟩⟩
      have hwA := hA_le2 (mem_biUnion.mpr ⟨c₀, hc₀A, hwc₀⟩)
      simp only [mem_insert, mem_singleton] at hwA
      exact hwA.elim hw12.1 hw12.2
    have h_build3 : ∀ (a b c : Fin 6) (x y z : Fin 12),
        a ∈ D → b ∈ D → c ∈ D → a ≠ b → a ≠ c → b ≠ c →
        x ≠ y → x ≠ z → y ≠ z → x ∈ F a → y ∈ F b → z ∈ F c → False := by
      intro a b c x y z ha hb hc hab hac hbc hxy hxz hyz hx hy hz
      let M' : Finset (Fin 6 × Fin 12) := {(a, x), (b, y), (c, z)}
      have hM' := mem_Ms M'
        (fun p hp => by
          simp only [M', mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩)
        (fun p hp q hq hpq => by
          simp only [M', mem_insert, mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
            first | exact absurd rfl hpq | exact ⟨by assumption, by assumption⟩ |
              exact ⟨Ne.symm (by assumption), Ne.symm (by assumption)⟩)
      have hc3 : M'.card = 3 := by
        rw [card_insert_of_notMem (by simp [hab, hac]), card_pair (fun h => hbc (congrArg Prod.fst h))]
      have hle := hmax M' hM'
      omega
    have hA_disj1 : c₁ ∉ A := fun h => Finset.notMem_erase c₁ D (mem_of_mem_erase h)
    have hA_disj2 : c₂ ∉ A := fun h => Finset.notMem_erase c₂ (D.erase c₁) h
    have hD_part : ∀ c ∈ D, c = c₁ ∨ c = c₂ ∨ c ∈ A := by
      intro c hcD
      by_cases h1 : c = c₁
      · exact Or.inl h1
      · by_cases h2 : c = c₂
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hcD⟩⟩))
    have h_aug : ∀ (ca cb : Fin 6) (va vb : Fin 12),
        ca ∈ D → cb ∈ D → ca ≠ cb → ca ∉ A → cb ∉ A →
        va ≠ vb → w ≠ va → w ≠ vb →
        va ∈ F ca → vb ∈ F cb → w ∈ F ca →
        (∀ x ∈ A.biUnion F, x = va ∨ x = vb) →
        (∀ c ∈ D, c = ca ∨ c = cb ∨ c ∈ A) → False := by
      intro ca cb va vb hcaD hcbD hcab hcaA hcbA hvab hwva hwvb hva hvb hwa hA_sub hpart
      by_cases hvaA : va ∈ A.biUnion F
      · obtain ⟨c₃, hc₃A, hvac₃⟩ := mem_biUnion.mp hvaA
        exact h_build3 ca cb c₃ w vb va hcaD hcbD (hAsub hc₃A) hcab
          (fun h => hcaA (h ▸ hc₃A)) (fun h => hcbA (h ▸ hc₃A))
          hwvb hwva hvab.symm hwa hvb hvac₃
      · have hAvb : ∀ x ∈ A.biUnion F, x = vb := by
          intro x hx
          rcases hA_sub x hx with rfl | rfl
          · exact absurd hx hvaA
          · rfl
        have hA1 := h3 A hAsub hA3
        obtain ⟨x₃, hx₃⟩ := card_pos.mp (by omega : 0 < (A.biUnion F).card)
        obtain ⟨c₃, hc₃A, hvc₃⟩ := mem_biUnion.mp hx₃
        have hvb_c₃ : vb ∈ F c₃ := hAvb x₃ hx₃ ▸ hvc₃
        let S' := D.erase ca
        have hS'4 : S'.card = 4 := by rw [card_erase_of_mem hcaD, hD5]
        have hS'2 := h4 S' (erase_subset _ _) hS'4
        have hz_ex : ((S'.biUnion F).erase vb).Nonempty := by
          by_cases hvb_S : vb ∈ S'.biUnion F
          · rw [← card_pos, card_erase_of_mem hvb_S]; omega
          · rw [erase_eq_of_notMem hvb_S, ← card_pos]; omega
        obtain ⟨z, hz_mem⟩ := hz_ex
        rcases mem_erase.mp hz_mem with ⟨hzvb, hzS'⟩
        obtain ⟨cz, hczS', hzc⟩ := mem_biUnion.mp hzS'
        have hcz_ne_ca : cz ≠ ca := (mem_erase.mp hczS').1
        have hcz_cb : cz = cb := by
          rcases hpart cz (mem_erase.mp hczS').2 with rfl | rfl | hczA
          · exact absurd rfl hcz_ne_ca
          · rfl
          · exact False.elim (hzvb (hAvb z (mem_biUnion.mpr ⟨cz, hczA, hzc⟩)))
        subst hcz_cb
        have hc3ca : c₃ ≠ ca := fun h => hcaA (h ▸ hc₃A)
        have hc3cb : c₃ ≠ cz := fun h => hcbA (h ▸ hc₃A)
        by_cases hzw : z = w
        · subst hzw
          exact h_build3 ca cz c₃ va z vb hcaD hcbD (hAsub hc₃A) hcab hc3ca.symm hc3cb.symm
            hwva.symm hvab hwvb hva hzc hvb_c₃
        · exact h_build3 ca cz c₃ w z vb hcaD hcbD (hAsub hc₃A) hcab hc3ca.symm hc3cb.symm
            (Ne.symm hzw) hwvb hzvb hwa hzc hvb_c₃
    rcases hc₀_pair with rfl | rfl
    · exact h_aug c₀ c₂ v₁ v₂ hc₁v₁.1 hc₂v₂.1 hc12 hA_disj1 hA_disj2 hv12
        hw12.1 hw12.2 hc₁v₁.2 hc₂v₂.2 hwc₀
        (fun x hx => by simpa [mem_insert, mem_singleton] using hA_le2 hx) hD_part
    · exact h_aug c₀ c₁ v₂ v₁ hc₂v₂.1 hc₁v₁.1 hc12.symm hA_disj2 hA_disj1 hv12.symm
        hw12.2 hw12.1 hc₂v₂.2 hc₁v₁.2 hwc₀
        (fun x hx => by simpa [mem_insert, mem_singleton, or_comm] using hA_le2 hx)
        (fun c hc => by rcases hD_part c hc with rfl | rfl | h <;> tauto)

private lemma two_disj_3matchings_4x4
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (C : Finset α) (B4 : Finset β) (hC : C.card = 4) (hB : B4.card = 4)
    (E : α → β → Prop) [DecidableRel E]
    (hdegC : ∀ c ∈ C, 2 ≤ (B4.filter (E c)).card)
    (hdegB : ∀ w ∈ B4, 2 ≤ (C.filter fun c => E c w).card) :
    ∃ M₁ M₂ : Finset (α × β), M₁.card = 3 ∧ M₂.card = 3 ∧ Disjoint M₁ M₂ ∧
      (∀ p ∈ M₁, p.1 ∈ C ∧ p.2 ∈ B4 ∧ E p.1 p.2) ∧
      (∀ p ∈ M₁, ∀ q ∈ M₁, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      (∀ p ∈ M₂, p.1 ∈ C ∧ p.2 ∈ B4 ∧ E p.1 p.2) ∧
      (∀ p ∈ M₂, ∀ q ∈ M₂, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
  let Ps := (C ×ˢ B4).powerset.filter fun P : Finset (α × β) =>
    (∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ B4 ∧ E p.1 p.2) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2)
  have hPne : Ps.Nonempty := ⟨∅, mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp, by simp⟩⟩
  obtain ⟨P, hPPs, hPmax⟩ := Finset.exists_max_image Ps Finset.card hPne
  rcases mem_filter.mp hPPs with ⟨_, hPE, hPinj⟩
  have mem_Ps : ∀ P' : Finset (α × β),
      (∀ p ∈ P', p.1 ∈ C ∧ p.2 ∈ B4 ∧ E p.1 p.2) →
      (∀ p ∈ P', ∀ q ∈ P', p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) → P' ∈ Ps := by
    intro P' h1 h2
    refine mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, h1, h2⟩
    intro p hp; exact Finset.mem_product.mpr ⟨(h1 p hp).1, (h1 p hp).2.1⟩
  have hP_le4 : P.card ≤ 4 := by
    have hsub : P.image Prod.fst ⊆ C := fun c hc => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hc; exact (hPE p hp).1
    have hinj_fst : (P : Set (α × β)).InjOn Prod.fst := fun p hp q hq h => by
      by_contra hne; exact (hPinj p hp q hq hne).1 h
    calc P.card = (P.image Prod.fst).card := (card_image_of_injOn hinj_fst).symm
      _ ≤ C.card := card_le_card hsub
      _ = 4 := hC
  have hP4 : P.card = 4 := by
    by_contra hlt4
    have hlt : P.card < 4 := by omega
    rcases Nat.lt_succ_iff.mp hlt with hle3
    have hcases : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 ∨ P.card = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · obtain ⟨c, hcC⟩ := card_pos.mp (by omega : 0 < C.card)
      have hc2 : 0 < (B4.filter (E c)).card := by have := hdegC c hcC; omega
      obtain ⟨w, hwB⟩ := card_pos.mp hc2
      have hwE := (mem_filter.mp hwB).2
      have hwB4 := (mem_filter.mp hwB).1
      have hP' := mem_Ps {(c, w)} (fun p hp => by rw [mem_singleton.mp hp]; exact ⟨hcC, hwB4, hwE⟩)
        (fun p hp q hq hpq => by rw [mem_singleton.mp hp, mem_singleton.mp hq] at hpq; exact absurd rfl hpq)
      have := hPmax {(c, w)} hP'
      rw [card_singleton, h0] at this; omega
    · obtain ⟨⟨c₁, w₁⟩, hP1⟩ := card_eq_one.mp h1
      have hc1 := hPE (c₁, w₁) (hP1 ▸ mem_singleton_self _)
      obtain ⟨c₂, hc₂⟩ := card_pos.mp (by rw [card_erase_of_mem hc1.1, hC]; omega : 0 < (C.erase c₁).card)
      have hc₂₁ := (mem_erase.mp hc₂).1
      have hc₂C := (mem_erase.mp hc₂).2
      have hdeg2 := hdegC c₂ hc₂C
      have hne_w : ((B4.filter (E c₂)).erase w₁).Nonempty := by
        by_cases hw : w₁ ∈ B4.filter (E c₂)
        · rw [← card_pos, card_erase_of_mem hw]; omega
        · rw [erase_eq_of_notMem hw, ← card_pos]; omega
      obtain ⟨w₂, hw₂⟩ := hne_w
      have hw₂₁ := (mem_erase.mp hw₂).1
      have hw₂B4 := (mem_filter.mp (mem_erase.mp hw₂).2).1
      have hw₂E := (mem_filter.mp (mem_erase.mp hw₂).2).2
      have hP' := mem_Ps {(c₁, w₁), (c₂, w₂)}
        (fun p hp => by
          rcases mem_insert.mp hp with rfl | hp'; exact hc1
          rw [mem_singleton.mp hp']; exact ⟨hc₂C, hw₂B4, hw₂E⟩)
        (fun p hp q hq hpq => by
          rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
          · exact absurd rfl hpq
          · rw [mem_singleton.mp hq']; exact ⟨hc₂₁.symm, hw₂₁.symm⟩
          · rw [mem_singleton.mp hp']; exact ⟨hc₂₁, hw₂₁⟩
          · rw [mem_singleton.mp hp', mem_singleton.mp hq'] at hpq; exact absurd rfl hpq)
      have hpair : ({(c₁, w₁), (c₂, w₂)} : Finset (α × β)).card = 2 :=
        card_pair (fun h => hc₂₁.symm (congrArg Prod.fst h))
      have := hPmax _ hP'; omega
    · obtain ⟨⟨c₁, w₁⟩, ⟨c₂, w₂⟩, hp12, hP_eq⟩ := card_eq_two.mp h2
      have hp1P : (c₁, w₁) ∈ P := hP_eq ▸ mem_insert_self _ _
      have hp2P : (c₂, w₂) ∈ P := hP_eq ▸ by simp
      have hc1 := hPE _ hp1P
      have hc2 := hPE _ hp2P
      have hc12 := (hPinj _ hp1P _ hp2P hp12).1
      have hw12 := (hPinj _ hp1P _ hp2P hp12).2
      let C' := (C.erase c₁).erase c₂
      let B' := (B4.erase w₁).erase w₂
      have hC'2 : C'.card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hc12.symm, hc2.1⟩), card_erase_of_mem hc1.1, hC]
      have hB'2 : B'.card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hw12.symm, hc2.2.1⟩), card_erase_of_mem hc1.2.1, hB]
      by_cases hcross : ∃ c ∈ C', ∃ w ∈ B', E c w
      · obtain ⟨c₃, hc₃C', w₃, hw₃B', hE3⟩ := hcross
        have hc₃₁ : c₃ ≠ c₁ := (mem_erase.mp (mem_of_mem_erase hc₃C')).1
        have hc₃₂ : c₃ ≠ c₂ := (mem_erase.mp hc₃C').1
        have hw₃₁ : w₃ ≠ w₁ := (mem_erase.mp (mem_of_mem_erase hw₃B')).1
        have hw₃₂ : w₃ ≠ w₂ := (mem_erase.mp hw₃B').1
        have hc₃C : c₃ ∈ C := erase_subset _ _ (erase_subset _ _ hc₃C')
        have hw₃B4 : w₃ ∈ B4 := erase_subset _ _ (erase_subset _ _ hw₃B')
        let P' := insert (c₃, w₃) P
        have hP' := mem_Ps P'
          (fun p hp => by rcases mem_insert.mp hp with rfl | hpP; exact ⟨hc₃C, hw₃B4, hE3⟩; exact hPE p hpP)
          (fun p hp q hq hpq => by
            rcases mem_insert.mp hp with rfl | hpP <;> rcases mem_insert.mp hq with rfl | hqP
            · exact absurd rfl hpq
            · rw [hP_eq] at hqP; rcases mem_insert.mp hqP with rfl | hq2
              · exact ⟨hc₃₁, hw₃₁⟩
              · rw [mem_singleton.mp hq2]; exact ⟨hc₃₂, hw₃₂⟩
            · rw [hP_eq] at hpP; rcases mem_insert.mp hpP with rfl | hp2
              · exact ⟨hc₃₁.symm, hw₃₁.symm⟩
              · rw [mem_singleton.mp hp2]; exact ⟨hc₃₂.symm, hw₃₂.symm⟩
            · exact hPinj p hpP q hqP hpq)
        have hnot : (c₃, w₃) ∉ P := by rw [hP_eq]; simp [hc₃₁, hc₃₂]
        have := hPmax P' hP'; rw [card_insert_of_notMem hnot, h2] at this; omega
      · push Not at hcross
        obtain ⟨c₃, hc₃C'⟩ := card_pos.mp (by omega : 0 < C'.card)
        obtain ⟨w₃, hw₃B'⟩ := card_pos.mp (by omega : 0 < B'.card)
        have hc₃₁ : c₃ ≠ c₁ := (mem_erase.mp (mem_of_mem_erase hc₃C')).1
        have hc₃₂ : c₃ ≠ c₂ := (mem_erase.mp hc₃C').1
        have hw₃₁ : w₃ ≠ w₁ := (mem_erase.mp (mem_of_mem_erase hw₃B')).1
        have hw₃₂ : w₃ ≠ w₂ := (mem_erase.mp hw₃B').1
        have hc₃C : c₃ ∈ C := erase_subset _ _ (erase_subset _ _ hc₃C')
        have hw₃B4 : w₃ ∈ B4 := erase_subset _ _ (erase_subset _ _ hw₃B')
        have hc₃w₁ : E c₃ w₁ := by
          have hsub : B4.filter (E c₃) ⊆ {w₁, w₂} := by
            intro w hw
            rcases mem_filter.mp hw with ⟨hwB4, hwE⟩
            by_contra hnot
            simp only [mem_insert, mem_singleton, not_or] at hnot
            exact hcross c₃ hc₃C' w (mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, hwB4⟩⟩) hwE
          have hge2 := hdegC c₃ hc₃C
          have heq : B4.filter (E c₃) = {w₁, w₂} := eq_of_subset_of_card_le hsub (by rw [card_pair hw12]; exact hge2)
          exact (mem_filter.mp (by rw [heq]; simp : w₁ ∈ B4.filter (E c₃))).2
        have hw₃c₁ : E c₁ w₃ := by
          have hsub : C.filter (fun c => E c w₃) ⊆ {c₁, c₂} := by
            intro c hc
            rcases mem_filter.mp hc with ⟨hcC, hcE⟩
            by_contra hnot
            simp only [mem_insert, mem_singleton, not_or] at hnot
            exact hcross c (mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, hcC⟩⟩) w₃ hw₃B' hcE
          have hge2 := hdegB w₃ hw₃B4
          have heq : C.filter (fun c => E c w₃) = {c₁, c₂} := eq_of_subset_of_card_le hsub (by rw [card_pair hc12]; exact hge2)
          exact (mem_filter.mp (by rw [heq]; simp : c₁ ∈ C.filter (fun c => E c w₃))).2
        let P' : Finset (α × β) := {(c₁, w₃), (c₃, w₁), (c₂, w₂)}
        have hP' := mem_Ps P'
          (fun p hp => by
            simp only [P', mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl
            · exact ⟨hc1.1, hw₃B4, hw₃c₁⟩
            · exact ⟨hc₃C, hc1.2.1, hc₃w₁⟩
            · exact hc2)
          (fun p hp q hq hpq => by
            simp only [P', mem_insert, mem_singleton] at hp hq
            rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
            · exact absurd rfl hpq
            · exact ⟨hc₃₁.symm, hw₃₁⟩
            · exact ⟨hc12, hw₃₂⟩
            · exact ⟨hc₃₁, hw₃₁.symm⟩
            · exact absurd rfl hpq
            · exact ⟨hc₃₂, hw12⟩
            · exact ⟨hc12.symm, hw₃₂.symm⟩
            · exact ⟨hc₃₂.symm, hw12.symm⟩
            · exact absurd rfl hpq)
        have hcard3 : P'.card = 3 := by
          rw [card_insert_of_notMem (by simp [hc₃₁.symm, hc12]), card_pair (fun h => hc₃₂ (congrArg Prod.fst h))]
        have := hPmax P' hP'; omega
    ·
      let Cfst := P.image Prod.fst
      let Bsnd := P.image Prod.snd
      have hCfst_sub : Cfst ⊆ C := fun c hc => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hc; exact (hPE p hp).1
      have hBsnd_sub : Bsnd ⊆ B4 := fun w hw => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hw; exact (hPE p hp).2.1
      have hCfst3 : Cfst.card = 3 := by
        rw [← h3]; exact card_image_of_injOn (fun p hp q hq h => by by_contra hne; exact (hPinj p hp q hq hne).1 h)
      have hBsnd3 : Bsnd.card = 3 := by
        rw [← h3]; exact card_image_of_injOn (fun p hp q hq h => by by_contra hne; exact (hPinj p hp q hq hne).2 h)
      obtain ⟨c₄, hc₄⟩ := card_pos.mp (by rw [card_sdiff_of_subset hCfst_sub, hC, hCfst3]; omega : 0 < (C \ Cfst).card)
      obtain ⟨w₄, hw₄⟩ := card_pos.mp (by rw [card_sdiff_of_subset hBsnd_sub, hB, hBsnd3]; omega : 0 < (B4 \ Bsnd).card)
      have hc₄C : c₄ ∈ C := (mem_sdiff.mp hc₄).1
      have hc₄not : c₄ ∉ Cfst := (mem_sdiff.mp hc₄).2
      have hw₄B4 : w₄ ∈ B4 := (mem_sdiff.mp hw₄).1
      have hw₄not : w₄ ∉ Bsnd := (mem_sdiff.mp hw₄).2
      by_cases hdir : E c₄ w₄
      · let P' := insert (c₄, w₄) P
        have hP' := mem_Ps P'
          (fun p hp => by rcases mem_insert.mp hp with rfl | hpP; exact ⟨hc₄C, hw₄B4, hdir⟩; exact hPE p hpP)
          (fun p hp q hq hpq => by
            rcases mem_insert.mp hp with rfl | hpP <;> rcases mem_insert.mp hq with rfl | hqP
            · exact absurd rfl hpq
            · exact ⟨fun h => hc₄not (mem_image.mpr ⟨q, hqP, h.symm⟩),
                fun h => hw₄not (mem_image.mpr ⟨q, hqP, h.symm⟩)⟩
            · exact ⟨fun h => hc₄not (mem_image.mpr ⟨p, hpP, h⟩),
                fun h => hw₄not (mem_image.mpr ⟨p, hpP, h⟩)⟩
            · exact hPinj p hpP q hqP hpq)
        have hnot : (c₄, w₄) ∉ P := fun h => hc₄not (mem_image.mpr ⟨(c₄, w₄), h, rfl⟩)
        have := hPmax P' hP'; rw [card_insert_of_notMem hnot, h3] at this; omega
      · let P₁ := P.filter fun p => E c₄ p.2
        let P₂ := P.filter fun p => E p.1 w₄
        have hP1c : 2 ≤ P₁.card := by
          have hinj2 : (P : Set (α × β)).InjOn Prod.snd := fun p hp q hq h => by by_contra hne; exact (hPinj p hp q hq hne).2 h
          have hsub : (B4.filter (E c₄)) ⊆ Bsnd := fun w hw => by
            rcases mem_filter.mp hw with ⟨hwB4, hwE⟩
            by_contra hnot
            have : w = w₄ := by
              have hc1 : (B4 \ Bsnd).card = 1 := by rw [card_sdiff_of_subset hBsnd_sub, hB, hBsnd3]
              obtain ⟨x, hx⟩ := card_eq_one.mp hc1
              have hx1 : w ∈ B4 \ Bsnd := mem_sdiff.mpr ⟨hwB4, hnot⟩
              have hx2 : w₄ ∈ B4 \ Bsnd := hw₄
              rw [hx, mem_singleton] at hx1 hx2
              exact hx1.trans hx2.symm
            subst this; exact hdir hwE
          have hcard_eq : P₁.card = (B4.filter (E c₄)).card := by
            refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
            · intro p hp; exact mem_filter.mpr ⟨(hPE p (mem_filter.mp hp).1).2.1, (mem_filter.mp hp).2⟩
            · intro p hp q hq h; exact hinj2 (mem_filter.mp hp).1 (mem_filter.mp hq).1 h
            · intro w hw
              rcases mem_filter.mp hw with ⟨hwB4, hwE⟩
              obtain ⟨p, hpP, rfl⟩ := mem_image.mp (hsub hw)
              exact ⟨p, mem_filter.mpr ⟨hpP, hwE⟩, rfl⟩
          rw [hcard_eq]; exact hdegC c₄ hc₄C
        have hP2c : 2 ≤ P₂.card := by
          have hinj1 : (P : Set (α × β)).InjOn Prod.fst := fun p hp q hq h => by by_contra hne; exact (hPinj p hp q hq hne).1 h
          have hsub : (C.filter fun c => E c w₄) ⊆ Cfst := fun c hc => by
            rcases mem_filter.mp hc with ⟨hcC, hcE⟩
            by_contra hnot
            have : c = c₄ := by
              have hc1 : (C \ Cfst).card = 1 := by rw [card_sdiff_of_subset hCfst_sub, hC, hCfst3]
              obtain ⟨x, hx⟩ := card_eq_one.mp hc1
              have hx1 : c ∈ C \ Cfst := mem_sdiff.mpr ⟨hcC, hnot⟩
              have hx2 : c₄ ∈ C \ Cfst := hc₄
              rw [hx, mem_singleton] at hx1 hx2
              exact hx1.trans hx2.symm
            subst this; exact hdir hcE
          have hcard_eq : P₂.card = (C.filter fun c => E c w₄).card := by
            refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
            · intro p hp; exact mem_filter.mpr ⟨(hPE p (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
            · intro p hp q hq h; exact hinj1 (mem_filter.mp hp).1 (mem_filter.mp hq).1 h
            · intro c hc
              rcases mem_filter.mp hc with ⟨hcC, hcE⟩
              obtain ⟨p, hpP, rfl⟩ := mem_image.mp (hsub hc)
              exact ⟨p, mem_filter.mpr ⟨hpP, hcE⟩, rfl⟩
          rw [hcard_eq]; exact hdegB w₄ hw₄B4
        have hinter : (P₁ ∩ P₂).Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          have hd : Disjoint P₁ P₂ := disjoint_iff_inter_eq_empty.mpr hem
          have hsub : P₁ ∪ P₂ ⊆ P := union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have hle := card_le_card hsub
          rw [card_union_of_disjoint hd] at hle
          omega
        obtain ⟨⟨c₀, w₀⟩, hcw⟩ := hinter
        have hp₀P : (c₀, w₀) ∈ P := (mem_filter.mp (mem_inter.mp hcw).1).1
        have hEc4w0 : E c₄ w₀ := (mem_filter.mp (mem_inter.mp hcw).1).2
        have hEc0w4 : E c₀ w₄ := (mem_filter.mp (mem_inter.mp hcw).2).2
        let P' := insert (c₄, w₀) (insert (c₀, w₄) (P.erase (c₀, w₀)))
        have hc₄₀ : c₄ ≠ c₀ := fun h => hc₄not (mem_image.mpr ⟨(c₀, w₀), hp₀P, h.symm⟩)
        have hw₄₀ : w₄ ≠ w₀ := fun h => hw₄not (mem_image.mpr ⟨(c₀, w₀), hp₀P, h.symm⟩)
        have hP' := mem_Ps P'
          (fun p hp => by
            rcases mem_insert.mp hp with rfl | hp1
            · exact ⟨hc₄C, (hPE _ hp₀P).2.1, hEc4w0⟩
            · rcases mem_insert.mp hp1 with rfl | hp2
              · exact ⟨(hPE _ hp₀P).1, hw₄B4, hEc0w4⟩
              · exact hPE p (mem_of_mem_erase hp2))
          (fun p hp q hq hpq => by
            have hmem_P : ∀ r ∈ P.erase (c₀, w₀), r.1 ≠ c₀ ∧ r.2 ≠ w₀ ∧ r.1 ≠ c₄ ∧ r.2 ≠ w₄ := by
              intro r hr
              rcases mem_erase.mp hr with ⟨hrne, hrP⟩
              exact ⟨(hPinj r hrP _ hp₀P hrne).1, (hPinj r hrP _ hp₀P hrne).2,
                fun h => hc₄not (mem_image.mpr ⟨r, hrP, h⟩),
                fun h => hw₄not (mem_image.mpr ⟨r, hrP, h⟩)⟩
            rcases mem_insert.mp hp with rfl | hp1 <;> rcases mem_insert.mp hq with rfl | hq1
            · exact absurd rfl hpq
            · rcases mem_insert.mp hq1 with rfl | hq2
              · exact ⟨hc₄₀, hw₄₀.symm⟩
              · have hr := hmem_P q hq2; exact ⟨hr.2.2.1.symm, hr.2.1.symm⟩
            · rcases mem_insert.mp hp1 with rfl | hp2
              · exact ⟨hc₄₀.symm, hw₄₀⟩
              · have hr := hmem_P p hp2; exact ⟨hr.2.2.1, hr.2.1⟩
            · rcases mem_insert.mp hp1 with rfl | hp2 <;> rcases mem_insert.mp hq1 with rfl | hq2
              · exact absurd rfl hpq
              · have hr := hmem_P q hq2; exact ⟨hr.1.symm, hr.2.2.2.symm⟩
              · have hr := hmem_P p hp2; exact ⟨hr.1, hr.2.2.2⟩
              · exact hPinj p (mem_of_mem_erase hp2) q (mem_of_mem_erase hq2) hpq)
        have hnot1 : (c₀, w₄) ∉ P.erase (c₀, w₀) := fun h =>
          hw₄not (mem_image.mpr ⟨(c₀, w₄), mem_of_mem_erase h, rfl⟩)
        have hnot2 : (c₄, w₀) ∉ insert (c₀, w₄) (P.erase (c₀, w₀)) := by
          intro h; rcases mem_insert.mp h with h' | h'
          · exact hc₄₀ (congrArg Prod.fst h')
          · exact hc₄not (mem_image.mpr ⟨(c₄, w₀), mem_of_mem_erase h', rfl⟩)
        have hle := hPmax P' hP'
        rw [card_insert_of_notMem hnot2, card_insert_of_notMem hnot1,
          card_erase_of_mem hp₀P, h3] at hle
        omega
  let E' : α → β → Prop := fun c w => E c w ∧ (c, w) ∉ P
  have hdegC' : ∀ c ∈ C, 1 ≤ (B4.filter (E' c)).card := by
    intro c hcC
    have hsub : (B4.filter (E c)).filter (fun w => (c, w) ∉ P) ⊆ B4.filter (E' c) := by
      intro w hw; rcases mem_filter.mp hw with ⟨hw1, hw2⟩
      rcases mem_filter.mp hw1 with ⟨hwB4, hwE⟩
      exact mem_filter.mpr ⟨hwB4, hwE, hw2⟩
    have hcard_p : ((B4.filter (E c)).filter fun w => (c, w) ∈ P).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      exact (fun h : (c, w₁) = (c, w₂) => congrArg Prod.snd h) (by
        by_contra hne
        exact (hPinj _ (mem_filter.mp hw₁).2 _ (mem_filter.mp hw₂).2 hne).1 rfl)
    have hsplit := Finset.card_filter_add_card_filter_not (s := B4.filter (E c)) (p := fun w => (c, w) ∈ P)
    have hge2 := hdegC c hcC
    have hle := card_le_card hsub
    omega
  have hdegB' : ∀ w ∈ B4, 1 ≤ (C.filter fun c => E' c w).card := by
    intro w hwB4
    have hsub : (C.filter fun c => E c w).filter (fun c => (c, w) ∉ P) ⊆ C.filter fun c => E' c w := by
      intro c hc; rcases mem_filter.mp hc with ⟨hc1, hc2⟩
      rcases mem_filter.mp hc1 with ⟨hcC, hcE⟩
      exact mem_filter.mpr ⟨hcC, hcE, hc2⟩
    have hcard_p : ((C.filter fun c => E c w).filter fun c => (c, w) ∈ P).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro c₁ hc₁ c₂ hc₂
      exact (fun h : (c₁, w) = (c₂, w) => congrArg Prod.fst h) (by
        by_contra hne
        exact (hPinj _ (mem_filter.mp hc₁).2 _ (mem_filter.mp hc₂).2 hne).2 rfl)
    have hsplit := Finset.card_filter_add_card_filter_not (s := C.filter fun c => E c w) (p := fun c => (c, w) ∈ P)
    have hge2 := hdegB w hwB4
    have hle := card_le_card hsub
    omega
  let Qs := (C ×ˢ B4).powerset.filter fun Q : Finset (α × β) =>
    (∀ p ∈ Q, p.1 ∈ C ∧ p.2 ∈ B4 ∧ E' p.1 p.2) ∧
    (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2)
  have hQne : Qs.Nonempty := ⟨∅, mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp, by simp⟩⟩
  obtain ⟨Q, hQQs, hQmax⟩ := Finset.exists_max_image Qs Finset.card hQne
  rcases mem_filter.mp hQQs with ⟨_, hQE', hQinj⟩
  have mem_Qs : ∀ Q' : Finset (α × β),
      (∀ p ∈ Q', p.1 ∈ C ∧ p.2 ∈ B4 ∧ E' p.1 p.2) →
      (∀ p ∈ Q', ∀ q ∈ Q', p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) → Q' ∈ Qs := by
    intro Q' h1 h2
    refine mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, h1, h2⟩
    intro p hp; exact Finset.mem_product.mpr ⟨(h1 p hp).1, (h1 p hp).2.1⟩
  by_cases hQ3 : 3 ≤ Q.card
  · obtain ⟨M₁, hM₁sub, hM₁c⟩ := exists_subset_card_eq (by omega : 3 ≤ P.card)
    obtain ⟨M₂, hM₂sub, hM₂c⟩ := exists_subset_card_eq hQ3
    have hdisj : Disjoint M₁ M₂ := by
      rw [disjoint_left]
      intro p hp1 hp2
      exact (hQE' p (hM₂sub hp2)).2.2.2 (hM₁sub hp1)
    exact ⟨M₁, M₂, hM₁c, hM₂c, hdisj,
      fun p hp => hPE p (hM₁sub hp), fun p hp q hq => hPinj p (hM₁sub hp) q (hM₁sub hq),
      fun p hp => let h := hQE' p (hM₂sub hp); ⟨h.1, h.2.1, h.2.2.1⟩,
      fun p hp q hq => hQinj p (hM₂sub hp) q (hM₂sub hq)⟩
  ·
    have h_star : ∃ (c_s : α) (w_s : β), c_s ∈ C ∧ w_s ∈ B4 ∧
        ∀ c ∈ C.erase c_s, ∀ w ∈ B4, E' c w → w = w_s := by
      have hcases : Q.card = 0 ∨ Q.card = 1 ∨ Q.card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · obtain ⟨c, hcC⟩ := card_pos.mp (by omega : 0 < C.card)
        have hpos : 0 < (B4.filter (E' c)).card := by have := hdegC' c hcC; omega
        obtain ⟨w, hwB⟩ := card_pos.mp hpos
        have hQ' := mem_Qs ({(c, w)} : Finset (α × β))
          (fun p hp => by rcases mem_singleton.mp hp with rfl; exact ⟨hcC, (mem_filter.mp hwB).1, (mem_filter.mp hwB).2⟩)
          (fun p hp q hq hpq => by rcases mem_singleton.mp hp with rfl; rcases mem_singleton.mp hq with rfl; exact absurd rfl hpq)
        have := hQmax {(c, w)} hQ'; rw [card_singleton, h0] at this; omega
      · obtain ⟨⟨c₁, w₁⟩, hQ1⟩ := card_eq_one.mp h1
        have hc1 := hQE' (c₁, w₁) (hQ1 ▸ mem_singleton_self _)
        refine ⟨c₁, w₁, hc1.1, hc1.2.1, ?_⟩
        intro c hc w hwB4 hE'cw
        rcases mem_erase.mp hc with ⟨hcc1, hcC⟩
        by_contra hww1
        have hQ' := mem_Qs {(c₁, w₁), (c, w)}
          (fun p hp => by
            rcases mem_insert.mp hp with rfl | hp'; exact hc1
            rw [mem_singleton.mp hp']; exact ⟨hcC, hwB4, hE'cw⟩)
          (fun p hp q hq hpq => by
            rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
            · exact absurd rfl hpq
            · rw [mem_singleton.mp hq']; exact ⟨hcc1.symm, Ne.symm hww1⟩
            · rw [mem_singleton.mp hp']; exact ⟨hcc1, hww1⟩
            · rw [mem_singleton.mp hp', mem_singleton.mp hq'] at hpq; exact absurd rfl hpq)
        have hpair : ({(c₁, w₁), (c, w)} : Finset (α × β)).card = 2 :=
          card_pair (fun h => hcc1.symm (congrArg Prod.fst h))
        have := hQmax _ hQ'; omega
      · obtain ⟨⟨c₁, w₁⟩, ⟨c₂, w₂⟩, hq12, hQ_eq⟩ := card_eq_two.mp h2
        have hq1Q : (c₁, w₁) ∈ Q := hQ_eq ▸ mem_insert_self _ _
        have hq2Q : (c₂, w₂) ∈ Q := hQ_eq ▸ by simp
        have hc1 := hQE' _ hq1Q
        have hc2 := hQE' _ hq2Q
        have hc12 := (hQinj _ hq1Q _ hq2Q hq12).1
        have hw12 := (hQinj _ hq1Q _ hq2Q hq12).2
        let C' := (C.erase c₁).erase c₂
        let B' := (B4.erase w₁).erase w₂
        have hC'2 : C'.card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hc12.symm, hc2.1⟩), card_erase_of_mem hc1.1, hC]
        have hB'2 : B'.card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hw12.symm, hc2.2.1⟩), card_erase_of_mem hc1.2.1, hB]
        have hno_cross : ∀ c ∈ C', ∀ w ∈ B', ¬ E' c w := by
          intro c hc w hw hE'cw
          have hc₁' : c ≠ c₁ := (mem_erase.mp (mem_of_mem_erase hc)).1
          have hc₂' : c ≠ c₂ := (mem_erase.mp hc).1
          have hw₁' : w ≠ w₁ := (mem_erase.mp (mem_of_mem_erase hw)).1
          have hw₂' : w ≠ w₂ := (mem_erase.mp hw).1
          have hcC : c ∈ C := erase_subset _ _ (erase_subset _ _ hc)
          have hwB4 : w ∈ B4 := erase_subset _ _ (erase_subset _ _ hw)
          let Q' := insert (c, w) Q
          have hQ' := mem_Qs Q'
            (fun p hp => by rcases mem_insert.mp hp with rfl | hpQ; exact ⟨hcC, hwB4, hE'cw⟩; exact hQE' p hpQ)
            (fun p hp q hq hpq => by
              rcases mem_insert.mp hp with rfl | hpQ <;> rcases mem_insert.mp hq with rfl | hqQ
              · exact absurd rfl hpq
              · rw [hQ_eq] at hqQ; rcases mem_insert.mp hqQ with rfl | hq2
                · exact ⟨hc₁', hw₁'⟩
                · rw [mem_singleton.mp hq2]; exact ⟨hc₂', hw₂'⟩
              · rw [hQ_eq] at hpQ; rcases mem_insert.mp hpQ with rfl | hp2
                · exact ⟨hc₁'.symm, hw₁'.symm⟩
                · rw [mem_singleton.mp hp2]; exact ⟨hc₂'.symm, hw₂'.symm⟩
              · exact hQinj p hpQ q hqQ hpq)
          have hnot : (c, w) ∉ Q := by rw [hQ_eq]; simp [hc₁', hc₂']
          have := hQmax Q' hQ'; rw [card_insert_of_notMem hnot, h2] at this; omega
        have hC_sub : ∀ w ∈ B', ∃ c, (c = c₁ ∨ c = c₂) ∧ E' c w := by
          intro w hwB'
          have hwB4 : w ∈ B4 := erase_subset _ _ (erase_subset _ _ hwB')
          have hpos : 0 < (C.filter fun c => E' c w).card := by have := hdegB' w hwB4; omega
          obtain ⟨c, hc⟩ := card_pos.mp hpos
          rcases mem_filter.mp hc with ⟨hcC, hcE'⟩
          by_cases h1' : c = c₁
          · exact ⟨c, Or.inl h1', hcE'⟩
          · by_cases h2' : c = c₂
            · exact ⟨c, Or.inr h2', hcE'⟩
            · exact absurd hcE' (hno_cross c (mem_erase.mpr ⟨h2', mem_erase.mpr ⟨h1', hcC⟩⟩) w hwB')
        have hB_sub : ∀ c ∈ C', ∃ w, (w = w₁ ∨ w = w₂) ∧ E' c w := by
          intro c hcC'
          have hcC : c ∈ C := erase_subset _ _ (erase_subset _ _ hcC')
          have hpos : 0 < (B4.filter (E' c)).card := by have := hdegC' c hcC; omega
          obtain ⟨w, hw⟩ := card_pos.mp hpos
          rcases mem_filter.mp hw with ⟨hwB4, hwE'⟩
          by_cases h1' : w = w₁
          · exact ⟨w, Or.inl h1', hwE'⟩
          · by_cases h2' : w = w₂
            · exact ⟨w, Or.inr h2', hwE'⟩
            · exact absurd hwE' (hno_cross c hcC' w (mem_erase.mpr ⟨h2', mem_erase.mpr ⟨h1', hwB4⟩⟩))
        have hbuildQ3 : ∀ (a b c : α) (x y z : β),
            a ∈ C → b ∈ C → c ∈ C → a ≠ b → a ≠ c → b ≠ c →
            x ∈ B4 → y ∈ B4 → z ∈ B4 → x ≠ y → x ≠ z → y ≠ z →
            E' a x → E' b y → E' c z → False := by
          intro a b c x y z ha hb hc hab hac hbc hx hy hz hxy hxz hyz hax hby hcz
          let Q' : Finset (α × β) := {(a, x), (b, y), (c, z)}
          have hQ' := mem_Qs Q'
            (fun p hp => by
              simp only [Q', mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption, by assumption⟩)
            (fun p hp q hq hpq => by
              simp only [Q', mem_insert, mem_singleton] at hp hq
              rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
                first | exact absurd rfl hpq | exact ⟨by assumption, by assumption⟩ |
                  exact ⟨Ne.symm (by assumption), Ne.symm (by assumption)⟩)
          have hQ3' : Q'.card = 3 := by
            rw [card_insert_of_notMem (by simp [hab, hac]), card_pair (fun h => hbc (congrArg Prod.fst h))]
          have := hQmax Q' hQ'; omega
        have hC_part : ∀ c ∈ C, c = c₁ ∨ c = c₂ ∨ c ∈ C' := fun c hc => by
          by_cases h1' : c = c₁; exact Or.inl h1'
          by_cases h2' : c = c₂; exact Or.inr (Or.inl h2')
          exact Or.inr (Or.inr (mem_erase.mpr ⟨h2', mem_erase.mpr ⟨h1', hc⟩⟩))
        have hB_part : ∀ w ∈ B4, w = w₁ ∨ w = w₂ ∨ w ∈ B' := fun w hw => by
          by_cases h1' : w = w₁; exact Or.inl h1'
          by_cases h2' : w = w₂; exact Or.inr (Or.inl h2')
          exact Or.inr (Or.inr (mem_erase.mpr ⟨h2', mem_erase.mpr ⟨h1', hw⟩⟩))
        have h_aug_E : ∀ (ca cb : α) (wa wb : β),
            ca ∈ C → cb ∈ C → ca ≠ cb → ca ∉ C' → cb ∉ C' →
            wa ∈ B4 → wb ∈ B4 → wa ≠ wb → wa ∉ B' → wb ∉ B' →
            E' ca wa → E' cb wb → (∃ w ∈ B', E' ca w) →
            (∀ c ∈ C', ∃ w, (w = wa ∨ w = wb) ∧ E' c w) →
            (∀ c ∈ C, c = ca ∨ c = cb ∨ c ∈ C') →
            (∀ w ∈ B4, w = wa ∨ w = wb ∨ w ∈ B') →
            ∃ (c_s : α) (w_s : β), c_s ∈ C ∧ w_s ∈ B4 ∧ ∀ c ∈ C.erase c_s, ∀ w ∈ B4, E' c w → w = w_s := by
          intro ca cb wa wb hcaC hcbC hcab hcaC' hcbC' hwaB4 hwbB4 hwab hwaB' hwbB'
            hca_wa hcb_wb ⟨w₃, hw₃B', hca_w3⟩ hB_ab hCp hBp
          have hw₃B4 : w₃ ∈ B4 := erase_subset _ _ (erase_subset _ _ hw₃B')
          have hw₃a : w₃ ≠ wa := fun h => hwaB' (h ▸ hw₃B')
          have hw₃b : w₃ ≠ wb := fun h => hwbB' (h ▸ hw₃B')
          have hno_C'wa : ∀ c ∈ C', ¬ E' c wa := by
            intro c hcC' hcwa
            have hcC : c ∈ C := erase_subset _ _ (erase_subset _ _ hcC')
            have hcca : c ≠ ca := fun h => hcaC' (h ▸ hcC')
            have hccb : c ≠ cb := fun h => hcbC' (h ▸ hcC')
            exact hbuildQ3 c ca cb wa w₃ wb hcC hcaC hcbC hcca hccb hcab
              hwaB4 hw₃B4 hwbB4 hw₃a.symm hwab hw₃b hcwa hca_w3 hcb_wb
          have hC'wb : ∀ c ∈ C', E' c wb := by
            intro c hcC'
            obtain ⟨w, hwab', hwE'⟩ := hB_ab c hcC'
            rcases hwab' with rfl | rfl
            · exact absurd hwE' (hno_C'wa c hcC')
            · exact hwE'
          have hno_cbB' : ∀ w ∈ B', ¬ E' cb w := by
            intro w hwB' hcbw
            have hwB4 : w ∈ B4 := erase_subset _ _ (erase_subset _ _ hwB')
            obtain ⟨c₃, hc₃C'⟩ := card_pos.mp (by omega : 0 < C'.card)
            have hc₃C : c₃ ∈ C := erase_subset _ _ (erase_subset _ _ hc₃C')
            have hc₃ca : c₃ ≠ ca := fun h => hcaC' (h ▸ hc₃C')
            have hc₃cb : c₃ ≠ cb := fun h => hcbC' (h ▸ hc₃C')
            have hwa' : w ≠ wa := fun h => hwaB' (h ▸ hwB')
            have hwb' : w ≠ wb := fun h => hwbB' (h ▸ hwB')
            exact hbuildQ3 ca cb c₃ wa w wb hcaC hcbC hc₃C hcab hc₃ca.symm hc₃cb.symm
              hwaB4 hwB4 hwbB4 hwa'.symm hwab hwb' hca_wa hcbw (hC'wb c₃ hc₃C')
          have hno_cb_wa : ¬ E' cb wa := by
            intro hcb_wa
            obtain ⟨c₃, hc₃C'⟩ := card_pos.mp (by omega : 0 < C'.card)
            have hc₃C : c₃ ∈ C := erase_subset _ _ (erase_subset _ _ hc₃C')
            have hc₃ca : c₃ ≠ ca := fun h => hcaC' (h ▸ hc₃C')
            have hc₃cb : c₃ ≠ cb := fun h => hcbC' (h ▸ hc₃C')
            exact hbuildQ3 cb c₃ ca wa wb w₃ hcbC hc₃C hcaC hc₃cb.symm hcab.symm hc₃ca
              hwaB4 hwbB4 hw₃B4 hwab hw₃a.symm hw₃b.symm hcb_wa (hC'wb c₃ hc₃C') hca_w3
          refine ⟨ca, wb, hcaC, hwbB4, ?_⟩
          intro c hc w hwB4 hE'cw
          rcases mem_erase.mp hc with ⟨hcca, hcC⟩
          rcases hCp c hcC with rfl | rfl | hcC'
          · exact absurd rfl hcca
          · rcases hBp w hwB4 with rfl | rfl | hwB'
            · exact absurd hE'cw hno_cb_wa
            · rfl
            · exact absurd hE'cw (hno_cbB' w hwB')
          · rcases hBp w hwB4 with rfl | rfl | hwB'
            · exact absurd hE'cw (hno_C'wa c hcC')
            · rfl
            · exact absurd hE'cw (hno_cross c hcC' w hwB')
        have hc₁C' : c₁ ∉ C' := fun h => Finset.notMem_erase c₁ C (mem_of_mem_erase h)
        have hc₂C' : c₂ ∉ C' := fun h => Finset.notMem_erase c₂ (C.erase c₁) h
        have hw₁B' : w₁ ∉ B' := fun h => Finset.notMem_erase w₁ B4 (mem_of_mem_erase h)
        have hw₂B' : w₂ ∉ B' := fun h => Finset.notMem_erase w₂ (B4.erase w₁) h
        by_cases hc1B' : ∃ w ∈ B', E' c₁ w
        · exact h_aug_E c₁ c₂ w₁ w₂ hc1.1 hc2.1 hc12 hc₁C' hc₂C' hc1.2.1 hc2.2.1 hw12 hw₁B' hw₂B'
            hc1.2.2 hc2.2.2 hc1B' hB_sub hC_part hB_part
        · obtain ⟨w₃, hw₃B'⟩ := card_pos.mp (by omega : 0 < B'.card)
          obtain ⟨c, hcor, hcw3⟩ := hC_sub w₃ hw₃B'
          have hc2w3 : E' c₂ w₃ := by
            rcases hcor with rfl | rfl
            · exact absurd ⟨w₃, hw₃B', hcw3⟩ hc1B'
            · exact hcw3
          exact h_aug_E c₂ c₁ w₂ w₁ hc2.1 hc1.1 hc12.symm hc₂C' hc₁C' hc2.2.1 hc1.2.1 hw12.symm hw₂B' hw₁B'
            hc2.2.2 hc1.2.2 ⟨w₃, hw₃B', hc2w3⟩
            (fun c hc => by obtain ⟨w, hw, he⟩ := hB_sub c hc; exact ⟨w, hw.symm, he⟩)
            (fun c hc => by
              rcases hC_part c hc with rfl | rfl | h
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h))
            (fun w hw => by
              rcases hB_part w hw with rfl | rfl | h
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h))
    obtain ⟨c_s, w_s, hc_sC, hw_sB4, hstar⟩ := h_star
    have h_cs_ws : (c_s, w_s) ∈ P := by
      have hm_ex : ∃ p ∈ P, p.2 = w_s := by
        have hBsnd_eq : P.image Prod.snd = B4 := by
          apply eq_of_subset_of_card_le
          · intro w hw; obtain ⟨p, hp, rfl⟩ := mem_image.mp hw; exact (hPE p hp).2.1
          · rw [card_image_of_injOn (fun p hp q hq h => by by_contra hne; exact (hPinj p hp q hq hne).2 h), hP4, hB]
        exact mem_image.mp (hBsnd_eq ▸ hw_sB4)
      obtain ⟨⟨c₀, w₀⟩, hp₀, rfl⟩ := hm_ex
      by_contra hne
      have hc₀s : c₀ ≠ c_s := fun h => hne (by subst h; exact hp₀)
      have hc₀C := (hPE _ hp₀).1
      have hpos : 0 < (B4.filter (E' c₀)).card := by have := hdegC' c₀ hc₀C; omega
      obtain ⟨w', hw'⟩ := card_pos.mp hpos
      have heq := hstar c₀ (mem_erase.mpr ⟨hc₀s, hc₀C⟩) w' (mem_filter.mp hw').1 (mem_filter.mp hw').2
      subst heq
      exact (mem_filter.mp hw').2.2 hp₀
    let S3 := C.erase c_s
    have hS3c : S3.card = 3 := by rw [card_erase_of_mem hc_sC, hC]
    obtain ⟨c₁, c₂, c₃, hc12, hc13, hc23, hS3_eq⟩ := Finset.card_eq_three.mp hS3c
    have hCfst_eq : P.image Prod.fst = C := eq_of_subset_of_card_le
      (fun c hc => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hc; exact (hPE p hp).1)
      (by rw [card_image_of_injOn (fun p hp q hq h => by by_contra hne; exact (hPinj p hp q hq hne).1 h), hP4, hC])
    have get_mate : ∀ c ∈ S3, ∃ w ∈ B4, (c, w) ∈ P ∧ w ≠ w_s ∧ E' c w_s := by
      intro c hcS3
      have hcC : c ∈ C := (mem_erase.mp hcS3).2
      have hc_ne : c ≠ c_s := (mem_erase.mp hcS3).1
      obtain ⟨⟨c', w⟩, hp, hc'_eq⟩ := mem_image.mp (by rw [hCfst_eq]; exact hcC)
      have hc'c : c' = c := hc'_eq
      have hp' : (c, w) ∈ P := hc'c ▸ hp
      have hws_ne : w ≠ w_s := by
        intro heq; subst heq
        exact (hPinj _ hp' _ h_cs_ws (fun h => hc_ne (congrArg Prod.fst h))).2 rfl
      have hpos : 0 < (B4.filter (E' c)).card := by have := hdegC' c hcC; omega
      obtain ⟨w', hw'⟩ := card_pos.mp hpos
      have hw'ws : w' = w_s := hstar c hcS3 w' (mem_filter.mp hw').1 (mem_filter.mp hw').2
      exact ⟨w, (hPE _ hp').2.1, hp', hws_ne, by rw [← hw'ws]; exact (mem_filter.mp hw').2⟩
    obtain ⟨w₁, hw1B4, hp1P, hw1s, hE'c1ws⟩ := get_mate c₁ (hS3_eq ▸ by simp)
    obtain ⟨w₂, hw2B4, hp2P, hw2s, _⟩ := get_mate c₂ (hS3_eq ▸ by simp)
    obtain ⟨w₃, hw3B4, hp3P, hw3s, _⟩ := get_mate c₃ (hS3_eq ▸ by simp)
    have hc1s : c₁ ≠ c_s := (mem_erase.mp (hS3_eq ▸ by simp : c₁ ∈ S3)).1
    have hc2s : c₂ ≠ c_s := (mem_erase.mp (hS3_eq ▸ by simp : c₂ ∈ S3)).1
    have hc3s : c₃ ≠ c_s := (mem_erase.mp (hS3_eq ▸ by simp : c₃ ∈ S3)).1
    have hc1C : c₁ ∈ C := (mem_erase.mp (hS3_eq ▸ by simp : c₁ ∈ S3)).2
    have hc2C : c₂ ∈ C := (mem_erase.mp (hS3_eq ▸ by simp : c₂ ∈ S3)).2
    have hc3C : c₃ ∈ C := (mem_erase.mp (hS3_eq ▸ by simp : c₃ ∈ S3)).2
    have hw12 : w₁ ≠ w₂ := (hPinj _ hp1P _ hp2P (fun h => hc12 (congrArg Prod.fst h))).2
    have hw13 : w₁ ≠ w₃ := (hPinj _ hp1P _ hp3P (fun h => hc13 (congrArg Prod.fst h))).2
    have hw23 : w₂ ≠ w₃ := (hPinj _ hp2P _ hp3P (fun h => hc23 (congrArg Prod.fst h))).2
    have hE'csw1 : E' c_s w₁ := by
      have hpos : 0 < (C.filter fun c => E' c w₁).card := by have := hdegB' w₁ hw1B4; omega
      obtain ⟨c, hc⟩ := card_pos.mp hpos
      rcases mem_filter.mp hc with ⟨hcC, hcE'⟩
      by_cases hcs : c = c_s
      · exact hcs ▸ hcE'
      · exfalso; exact hw1s (hstar c (mem_erase.mpr ⟨hcs, hcC⟩) w₁ hw1B4 hcE')
    let M₁ : Finset (α × β) := {(c_s, w_s), (c₁, w₁), (c₃, w₃)}
    let M₂ : Finset (α × β) := {(c₂, w₂), (c₁, w_s), (c_s, w₁)}
    refine ⟨M₁, M₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem (by simp [hc1s.symm, hc3s.symm]), card_pair (fun h => hc13 (congrArg Prod.fst h))]
    · rw [card_insert_of_notMem (by simp [hc12.symm, hc2s]), card_pair (fun h => hc1s (congrArg Prod.fst h))]
    · rw [disjoint_left]
      intro p hp1 hp2
      simp only [M₁, M₂, mem_insert, mem_singleton] at hp1 hp2
      rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with h | h | h <;>
        simp only [Prod.mk.injEq] at h <;> first
          | exact hc2s h.1.symm | exact hw1s h.2.symm | exact hc1s h.1.symm | exact hc1s h.1 | exact hc12 h.1 | exact hw1s h.2 | exact hc23.symm h.1 | exact hc13 h.1.symm | exact hc3s h.1
    · intro p hp; simp only [M₁, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hPE _ h_cs_ws
      · exact hPE _ hp1P
      · exact hPE _ hp3P
    · intro p hp q hq hpq
      simp only [M₁, mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first | exact absurd rfl hpq | simp [hc1s, hc1s.symm, hc3s, hc3s.symm, hc13, hc13.symm, hw1s, hw1s.symm, hw3s, hw3s.symm, hw13, hw13.symm]
    · intro p hp; simp only [M₂, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hPE _ hp2P
      · exact ⟨hc1C, hw_sB4, hE'c1ws.1⟩
      · exact ⟨hc_sC, hw1B4, hE'csw1.1⟩
    · intro p hp q hq hpq
      simp only [M₂, mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first | exact absurd rfl hpq | simp [hc12, hc12.symm, hc1s, hc1s.symm, hc2s, hc2s.symm, hw1s, hw1s.symm, hw2s, hw2s.symm, hw12, hw12.symm]

private lemma ValidMatch_of_edges (L : Blocks)
    (c3 : ↑(L3 L) → Fin 6)
    (E : Finset (Fin 6 × Block))
    (hEL2 : ∀ p ∈ E, p.2 ∈ L2 L ∧
      ∀ (b : Block) (hb : b ∈ L3 L), c3 ⟨b, hb⟩ = p.1 → Disjoint p.2 b)
    (hEuniq : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → p.2 ≠ q.2)
    (hEdisj : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → p.1 = q.1 → Disjoint p.2 q.2) :
    let N : Fin 6 → Blocks := fun c => (E.filter fun p => p.1 = c).image Prod.snd
    ValidMatch L c3 N ∧
    ∀ v : Fin 12, (E.filter fun p => v ∈ p.2).card ≤ (matchedColors N v).card := by
  intro N
  have hV : ValidMatch L c3 N := by
    refine ⟨?_, ?_, ?_⟩
    · intro c e₁ e₂ he₁ he₂ h12
      obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp he₁
      obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp he₂
      rcases mem_filter.mp hp₁ with ⟨hp₁E, hc₁⟩
      rcases mem_filter.mp hp₂ with ⟨hp₂E, hc₂⟩
      have hp12 : p₁ ≠ p₂ := fun h => h12 (congrArg Prod.snd h)
      exact hEdisj p₁ hp₁E p₂ hp₂E hp12 (hc₁.trans hc₂.symm)
    · intro c₁ c₂ hc12
      rw [disjoint_left]
      intro e he₁ he₂
      obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp he₁
      obtain ⟨p₂, hp₂, hp₂e⟩ := mem_image.mp he₂
      rcases mem_filter.mp hp₁ with ⟨hp₁E, h1⟩
      rcases mem_filter.mp hp₂ with ⟨hp₂E, h2⟩
      have hp12 : p₁ ≠ p₂ := fun h => hc12 (h1.symm.trans (congrArg Prod.fst h |>.trans h2))
      exact hEuniq p₁ hp₁E p₂ hp₂E hp12 hp₂e.symm
    · intro c e he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      rcases mem_filter.mp hp with ⟨hpE, hpc⟩
      exact ⟨(hEL2 p hpE).1, fun b hb hcb => (hEL2 p hpE).2 b hb (hcb.trans hpc.symm)⟩
  refine ⟨hV, fun v => ?_⟩
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    rcases mem_filter.mp hp with ⟨_, hvp⟩
    exact mem_filter.mpr ⟨mem_univ _, p.2,
      mem_image.mpr ⟨p, mem_filter.mpr ⟨(mem_filter.mp hp).1, rfl⟩, rfl⟩, hvp⟩
  · intro p hp q hq hpq
    by_contra hne
    have hpE := (mem_filter.mp hp).1
    have hqE := (mem_filter.mp hq).1
    have hdisj := hEdisj p hpE q hqE hne hpq
    exact disjoint_left.mp hdisj (mem_filter.mp hp).2 (mem_filter.mp hq).2

private lemma v89_pair_from_uniq (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u w : Fin 12} {bu : Block}
    (hbuL3 : bu ∈ L3 L) (hubu : u ∈ bu) (huniq : ∀ b ∈ L3 L, u ∈ b → b = bu) (hwbu : w ∉ bu) :
    ({u, w} : Block) ∈ L2 L := by
  have huw : u ≠ w := fun h => hwbu (h ▸ hubu)
  rcases pair_L2_or_L3 L hsize hlin hcov huw with hL2 | ⟨b, hbL3, hub, hwb⟩
  · exact hL2
  · exfalso; exact hwbu (huniq b hbL3 hub ▸ hwb)

private lemma v89_disj_of_unique (L : Blocks) (c3 : ↑(L3 L) → Fin 6)
    {u w : Fin 12} {bu : Block}
    (hbuL3 : bu ∈ L3 L) (hubu : u ∈ bu) (huniq : ∀ b ∈ L3 L, u ∈ b → b = bu)
    (c : Fin 6) (hcne : c ≠ c3 ⟨bu, hbuL3⟩) (hwnot : w ∉ supp3 L c3 c)
    (b : Block) (hb : b ∈ L3 L) (hcb : c3 ⟨b, hb⟩ = c) : Disjoint ({u, w} : Block) b := by
  rw [disjoint_left]; intro z hz hzb; simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · have : b = bu := huniq b hb hzb; subst this; exact hcne hcb.symm
  · exact hwnot (mem_biUnion.mpr ⟨⟨b, hb⟩, mem_filter.mpr ⟨mem_attach _ _, hcb⟩, hzb⟩)

private lemma v89_of_edges (L : Blocks) (c3 : ↑(L3 L) → Fin 6)
    (E : Finset (Fin 6 × Block))
    (hEL2 : ∀ p ∈ E, p.2 ∈ L2 L ∧ ∀ (b : Block) (hb : b ∈ L3 L), c3 ⟨b, hb⟩ = p.1 → Disjoint p.2 b)
    (hEuniq : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → p.2 ≠ q.2)
    (hEdisj : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → p.1 = q.1 → Disjoint p.2 q.2)
    (hdeg_need : ∀ v ∈ Finset.univ.filter (fun v : Fin 12 => 8 ≤ deg2 L v), deg2 L v - 6 ≤ (E.filter fun p => v ∈ p.2).card) :
    ∃ N : Fin 6 → Blocks, Valid89Match L c3 N := by
  obtain ⟨hV, hmc⟩ := ValidMatch_of_edges L c3 E hEL2 hEuniq hEdisj
  refine ⟨_, hV, fun v hv8 => ?_⟩
  have hvV : v ∈ Finset.univ.filter (fun v : Fin 12 => 8 ≤ deg2 L v) := mem_filter.mpr ⟨mem_univ _, hv8⟩
  have hrm := remDeg_add_matched L hV v
  have hneed := hdeg_need v hvV
  have hm := hmc v; omega

private lemma valid89_card1 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    (hnocol5 : ¬ ∃ c5 : ↑(L3 L) → Fin 5, ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c5 A ≠ c5 B)
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {B5 : Block} (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5)
    (h1 : (Finset.univ.filter fun v : Fin 12 => 8 ≤ deg2 L v).card = 1) :
    ∃ N : Fin 6 → Blocks, Valid89Match L c3 N := by
  let cB : Fin 6 := c3 ⟨B5, hB5⟩
  let V89 := Finset.univ.filter fun v : Fin 12 => 8 ≤ deg2 L v
  change V89.card = 1 at h1
  obtain ⟨u, hu_eq⟩ := card_eq_one.mp h1
  have hu89 : u ∈ V89 := hu_eq ▸ mem_singleton_self _
  have hu8 : 8 ≤ deg2 L u := (mem_filter.mp hu89).2
  have hu9 : deg2 L u ≤ 9 := deg2_le_9 L hsize hlin hcov hsupp u
  have huU : u ∉ B5 := fun huB => by
    have := (mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c huB).1; omega
  obtain ⟨bu, hbuL3, hubu, hbu_uniq, _, _⟩ := unique_block_of_deg2_ge_8 L hsize hlin hcov hsupp hu8
  let cu : Fin 6 := c3 ⟨bu, hbuL3⟩
  let D : Finset (Fin 6) := Finset.univ.erase cu
  have hD5 : D.card = 5 := by rw [card_erase_of_mem (mem_univ _), card_fin]
  let F : Fin 6 → Block := fun c =>
    Finset.univ.filter fun w => ({u, w} : Block) ∈ L2 L ∧ w ∉ supp3 L c3 c
  let L2u := Finset.univ.filter fun w => ({u, w} : Block) ∈ L2 L
  have hL2u_eq : L2u = Finset.univ \ bu := by
    ext w
    simp only [L2u, mem_filter, mem_univ, true_and, mem_sdiff]
    constructor
    · intro hwL2 hwbu
      by_cases hwu : w = u
      · subst hwu; have h2 : ({w, w} : Block).card = 2 := (mem_filter.mp hwL2).2
        rw [Finset.pair_eq_singleton, card_singleton] at h2; omega
      · exact no_L3_pair_of_L2 L hlin hwL2 bu hbuL3 hubu hwbu
    · intro hwbu
      exact v89_pair_from_uniq L hsize hlin hcov hbuL3 hubu hbu_uniq hwbu
  have hbu_ne_B5 : bu ≠ B5 := fun h => huU (h ▸ hubu)
  have hB5_L2_ge4 : 4 ≤ (L2u ∩ B5).card := by
    have heq : L2u ∩ B5 = B5 \ bu := by
      rw [hL2u_eq]; ext x; simp [mem_inter, mem_sdiff, and_comm]
    have h1_int : (B5 ∩ bu).card ≤ 1 := hlin B5 (mem_filter.mp hB5).1 bu (mem_filter.mp hbuL3).1 hbu_ne_B5.symm
    have hc := card_sdiff_add_card_inter B5 bu
    rw [← heq, hB5c] at hc; omega
  have hB5_L2_sub_DF : L2u ∩ B5 ⊆ D.biUnion F := by
    intro w hw
    have hwL2 := (mem_filter.mp (mem_inter.mp hw).1).2
    have hwB5 := (mem_inter.mp hw).2
    have hd4 := (d3_le_4_of_mem_B5_L2 L hlin hB5 hB5c hwB5 hwL2).2
    have hbc4 : (blockColors L c3 w).card ≤ 4 := by
      rw [blockColors_card L c3 hc3 w]; exact hd4
    have hnot : (D \ blockColors L c3 w).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
      have := card_le_card hem; omega
    obtain ⟨c, hc⟩ := hnot
    rcases mem_sdiff.mp hc with ⟨hcD, hcn⟩
    have hwnot : w ∉ supp3 L c3 c := by
      intro hw_sup
      rcases mem_biUnion.mp hw_sup with ⟨b, hb, hwb⟩
      exact hcn (mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_attach _ _, hwb⟩,
        (mem_filter.mp hb).2⟩)
    exact mem_biUnion.mpr ⟨c, hcD, mem_filter.mpr ⟨mem_univ _, hwL2, hwnot⟩⟩
  let U_ex := (Finset.univ \ B5).erase u
  have hU6 : U_ex.card = 6 := by
    have hU7 : (Finset.univ \ B5).card = 7 := by
      have hc := card_sdiff_add_card_inter (Finset.univ : Block) B5
      simp only [univ_inter, card_fin] at hc; omega
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, huU⟩), hU7]
  have h4B_U_contra : ∀ (c : Fin 6) (T4 : Block), c ≠ cB → T4 ⊆ L2u ∩ B5 →
      4 ≤ T4.card → (∀ w ∈ T4, c ∈ blockColors L c3 w) → False := by
    intro c T4 hcB_ne hTsub hT4 hTc
    let Bs := ((L3 L).erase B5).attach.filter fun b =>
      c3 ⟨b.1, (mem_erase.mp b.2).2⟩ = c ∧ (b.1 ∩ T4).Nonempty
    have hT_to_Bs : T4.card ≤ Bs.card := by
      refine (card_le_card_of_injOn (fun w => by
        classical
        exact if h : ∃ b ∈ Bs, w ∈ b.1 then (Classical.choose h).1 else ∅) ?_ ?_).trans
        (Finset.card_image_le (f := Subtype.val) (s := Bs))
      · intro w hw
        obtain ⟨⟨b, hb⟩, hwb, hcb⟩ := mem_image.mp (hTc w hw)
        have hbne : b ≠ B5 := fun h => hcB_ne (by subst h; exact hcb.symm)
        have hb_er : b ∈ (L3 L).erase B5 := mem_erase.mpr ⟨hbne, hb⟩
        have hbBs : (⟨b, hb_er⟩ : ↑((L3 L).erase B5)) ∈ Bs := mem_filter.mpr
          ⟨mem_attach _ _, hcb, ⟨w, mem_inter.mpr ⟨(mem_filter.mp hwb).2, hw⟩⟩⟩
        have hex : ∃ x ∈ Bs, w ∈ x.1 := ⟨⟨b, hb_er⟩, hbBs, (mem_filter.mp hwb).2⟩
        dsimp only; rw [dif_pos hex]; exact mem_image.mpr ⟨Classical.choose hex, (Classical.choose_spec hex).1, rfl⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        by_contra h12
        have ex1 : ∃ x ∈ Bs, w₁ ∈ x.1 := by
          obtain ⟨⟨b, hb⟩, hwb, hcb⟩ := mem_image.mp (hTc w₁ hw₁)
          exact ⟨⟨b, mem_erase.mpr ⟨fun h => hcB_ne (by subst h; exact hcb.symm), hb⟩⟩,
            mem_filter.mpr ⟨mem_attach _ _, hcb, ⟨w₁, mem_inter.mpr ⟨(mem_filter.mp hwb).2, hw₁⟩⟩⟩,
            (mem_filter.mp hwb).2⟩
        have ex2 : ∃ x ∈ Bs, w₂ ∈ x.1 := by
          obtain ⟨⟨b, hb⟩, hwb, hcb⟩ := mem_image.mp (hTc w₂ hw₂)
          exact ⟨⟨b, mem_erase.mpr ⟨fun h => hcB_ne (by subst h; exact hcb.symm), hb⟩⟩,
            mem_filter.mpr ⟨mem_attach _ _, hcb, ⟨w₂, mem_inter.mpr ⟨(mem_filter.mp hwb).2, hw₂⟩⟩⟩,
            (mem_filter.mp hwb).2⟩
        dsimp only at heq; rw [dif_pos ex1, dif_pos ex2] at heq
        let b₀ := Classical.choose ex1
        have hb₀1 : w₁ ∈ b₀.1 := (Classical.choose_spec ex1).2
        have hb₀2 : w₂ ∈ b₀.1 := by
          change w₂ ∈ (Classical.choose ex1).1
          rw [heq]
          exact (Classical.choose_spec ex2).2
        have hb₀_er := b₀.2
        rcases mem_erase.mp hb₀_er with ⟨hb₀B5, hb₀L3⟩
        have hsub : ({w₁, w₂} : Block) ⊆ b₀.1 ∩ B5 := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_inter.mpr ⟨hb₀1, (mem_inter.mp (hTsub hw₁)).2⟩
          · exact mem_inter.mpr ⟨hb₀2, (mem_inter.mp (hTsub hw₂)).2⟩
        have hle := hlin b₀.1 (mem_filter.mp hb₀L3).1 B5 (mem_filter.mp hB5).1 hb₀B5
        have h2 := card_le_card hsub
        rw [card_pair h12] at h2; omega
    have hBs_disj : ∀ b₁ ∈ Bs, ∀ b₂ ∈ Bs, b₁ ≠ b₂ → Disjoint (b₁.1 ∩ U_ex) (b₂.1 ∩ U_ex) := by
      intro b₁ hb₁ b₂ hb₂ h12
      refine Disjoint.mono inter_subset_left inter_subset_left ?_
      by_contra hnd
      rw [not_disjoint_iff] at hnd
      obtain ⟨a, ha1, ha2⟩ := hnd
      have hne_sub : (⟨b₁.1, (mem_erase.mp b₁.2).2⟩ : ↑(L3 L)) ≠
          ⟨b₂.1, (mem_erase.mp b₂.2).2⟩ := fun h => h12 (Subtype.ext (congrArg (Subtype.val : ↑(L3 L) → Block) h))
      exact hc3 _ _ hne_sub ⟨a, mem_inter.mpr ⟨ha1, ha2⟩⟩ ((mem_filter.mp hb₁).2.1.trans (mem_filter.mp hb₂).2.1.symm)
    have hBs_ge2 : ∀ b ∈ Bs, 2 ≤ (b.1 ∩ U_ex).card := by
      intro b hb
      rcases mem_filter.mp hb with ⟨_, hcb, ⟨w, hw_int⟩⟩
      rcases mem_inter.mp hw_int with ⟨hwb, hwT⟩
      have hb_er := b.2
      rcases mem_erase.mp hb_er with ⟨hbB5, hbL3⟩
      have hwB5 := (mem_inter.mp (hTsub hwT)).2
      have hwL2 := (mem_filter.mp (mem_inter.mp (hTsub hwT)).1).2
      have hb3 : 3 ≤ b.1.card := (mem_filter.mp hbL3).2
      have h1 : (b.1 ∩ B5).card ≤ 1 := hlin b.1 (mem_filter.mp hbL3).1 B5 (mem_filter.mp hB5).1 hbB5
      have hub : u ∉ b.1 := fun hu => no_L3_pair_of_L2 L hlin hwL2 b.1 hbL3 hu hwb
      have hsub : b.1 \ B5 ⊆ b.1 ∩ U_ex := fun z hz => by
        rcases mem_sdiff.mp hz with ⟨hzb, hzB5⟩
        exact mem_inter.mpr ⟨hzb, mem_erase.mpr ⟨fun h => hub (h ▸ hzb),
          mem_sdiff.mpr ⟨mem_univ _, hzB5⟩⟩⟩
      have hc := card_sdiff_add_card_inter b.1 B5
      have hle := card_le_card hsub
      omega
    have hsum : 2 * Bs.card ≤ (Bs.biUnion fun b => b.1 ∩ U_ex).card := by
      rw [card_biUnion (fun b₁ hb₁ b₂ hb₂ h12 => hBs_disj b₁ hb₁ b₂ hb₂ h12)]
      calc 2 * Bs.card = ∑ _b ∈ Bs, 2 := by simp [sum_const, mul_comm]
        _ ≤ ∑ b ∈ Bs, (b.1 ∩ U_ex).card := sum_le_sum fun b hb => hBs_ge2 b hb
    have hsubU : (Bs.biUnion fun b => b.1 ∩ U_ex) ⊆ U_ex := by
      intro z hz; rcases mem_biUnion.mp hz with ⟨b, _, hzb⟩; exact (mem_inter.mp hzb).2
    have hleU := (card_le_card hsubU).trans_eq hU6
    omega
  have hH3 : ∀ S ⊆ D, S.card = 3 → 1 ≤ (S.biUnion F).card := by
    intro S hSD hS3
    by_contra h0
    have hS0 : (S.biUnion F).card = 0 := by omega
    rw [card_eq_zero] at hS0
    have h_all : ∀ w ∈ L2u ∩ B5, ∀ c ∈ S, c ∈ blockColors L c3 w := by
      intro w hw c hcS
      by_contra hcnot
      have hwnot : w ∉ supp3 L c3 c := fun hwsup => by
        rcases mem_biUnion.mp hwsup with ⟨b, hb, hwb⟩
        exact hcnot (mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_attach _ _, hwb⟩,
          (mem_filter.mp hb).2⟩)
      have hmem : w ∈ S.biUnion F := mem_biUnion.mpr ⟨c, hcS, mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp (mem_inter.mp hw).1).2, hwnot⟩⟩
      rw [hS0] at hmem; exact notMem_empty _ hmem
    have hpos : 0 < (S.erase cB).card := by
      by_cases hcB : cB ∈ S
      · rw [card_erase_of_mem hcB, hS3]; omega
      · rw [erase_eq_of_notMem hcB, hS3]; omega
    obtain ⟨c, hc⟩ := card_pos.mp hpos
    exact h4B_U_contra c (L2u ∩ B5) (mem_erase.mp hc).1 Finset.Subset.rfl hB5_L2_ge4
      (fun w hw => h_all w hw c (mem_erase.mp hc).2)
  have hH4 : ∀ S ⊆ D, S.card = 4 → 2 ≤ (S.biUnion F).card := by
    intro S hSD hS4
    by_contra hlt2
    have hSle1 : (S.biUnion F).card ≤ 1 := by omega
    let Bgood := (L2u ∩ B5) \ S.biUnion F
    have hBgood3 : 3 ≤ Bgood.card := by
      have hc := card_sdiff_add_card_inter (L2u ∩ B5) (S.biUnion F)
      have hi : ((L2u ∩ B5) ∩ S.biUnion F).card ≤ (S.biUnion F).card := card_le_card inter_subset_right
      change Bgood.card + ((L2u ∩ B5) ∩ S.biUnion F).card = (L2u ∩ B5).card at hc
      omega
    have h_all_bgood : ∀ w ∈ Bgood, ∀ c ∈ S, c ∈ blockColors L c3 w := by
      intro w hw c hcS
      rcases mem_sdiff.mp hw with ⟨hwL2B5, hwSF⟩
      by_contra hcnot
      have hwnot : w ∉ supp3 L c3 c := fun hwsup => by
        rcases mem_biUnion.mp hwsup with ⟨b, hb, hwb⟩
        exact hcnot (mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_attach _ _, hwb⟩,
          (mem_filter.mp hb).2⟩)
      exact hwSF (mem_biUnion.mpr ⟨c, hcS, mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp (mem_inter.mp hwL2B5).1).2, hwnot⟩⟩)
    have hcB_in_S : cB ∈ S := by
      by_contra hcB_not
      obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < Bgood.card)
      have hwL2B5 := (mem_sdiff.mp hw).1
      have hwL2 := (mem_filter.mp (mem_inter.mp hwL2B5).1).2
      have hwB5 := (mem_inter.mp hwL2B5).2
      have hd4 := (d3_le_4_of_mem_B5_L2 L hlin hB5 hB5c hwB5 hwL2).2
      have hcB_mem : cB ∈ blockColors L c3 w := mem_image.mpr
        ⟨⟨B5, hB5⟩, mem_filter.mpr ⟨mem_attach _ _, hwB5⟩, rfl⟩
      have hsub : insert cB S ⊆ blockColors L c3 w := insert_subset_iff.mpr ⟨hcB_mem, fun c hc => h_all_bgood w hw c hc⟩
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hcB_not, hS4, blockColors_card L c3 hc3 w] at hle
      omega
    let S' := S.erase cB
    have hS'3 : S'.card = 3 := by rw [card_erase_of_mem hcB_in_S, hS4]
    have hBgood_le3 : Bgood.card ≤ 3 := by
      by_contra h4
      obtain ⟨c, hcS'⟩ := card_pos.mp (by omega : 0 < S'.card)
      exact h4B_U_contra c Bgood (mem_erase.mp hcS').1 sdiff_subset (by omega)
        (fun w hw => h_all_bgood w hw c (mem_erase.mp hcS').2)
    have hBgood_eq3 : Bgood.card = 3 := by omega
    have hL2B5_eq4 : (L2u ∩ B5).card = 4 := by
      have hc := card_sdiff_add_card_inter (L2u ∩ B5) (S.biUnion F)
      have hi : ((L2u ∩ B5) ∩ S.biUnion F).card ≤ 1 := (card_le_card inter_subset_right).trans hSle1
      change Bgood.card + ((L2u ∩ B5) ∩ S.biUnion F).card = (L2u ∩ B5).card at hc
      omega
    have hSF_sub_B5 : S.biUnion F ⊆ L2u ∩ B5 := by
      have hc := card_sdiff_add_card_inter (L2u ∩ B5) (S.biUnion F)
      change Bgood.card + ((L2u ∩ B5) ∩ S.biUnion F).card = (L2u ∩ B5).card at hc
      have hi : ((L2u ∩ B5) ∩ S.biUnion F).card = 1 := by omega
      have hSF1 : (S.biUnion F).card = 1 := by
        have := card_le_card (inter_subset_right : (L2u ∩ B5) ∩ S.biUnion F ⊆ S.biUnion F)
        omega
      have heq := eq_of_subset_of_card_le (inter_subset_right : (L2u ∩ B5) ∩ S.biUnion F ⊆ S.biUnion F) (by omega)
      exact heq ▸ inter_subset_left
    have hU_L2_ge4 : 4 ≤ (L2u ∩ U_ex).card := by
      have hB5_bu1 : (B5 ∩ bu).card = 1 := by
        have heq : L2u ∩ B5 = B5 \ bu := by rw [hL2u_eq]; ext x; simp [mem_inter, mem_sdiff, and_comm]
        have hc := card_sdiff_add_card_inter B5 bu
        rw [← heq, hL2B5_eq4, hB5c] at hc; omega
      have hbu4 : bu.card ≤ 4 := by
        obtain ⟨bu', hbu'L3, hubu', _, h9, h8⟩ := unique_block_of_deg2_ge_8 L hsize hlin hcov hsupp hu8
        have hbu_eq' := hbu_uniq bu' hbu'L3 hubu'
        by_cases heq9 : deg2 L u = 9
        · rw [← hbu_eq', h9 heq9]; omega
        · rw [← hbu_eq', h8 (by omega)]
      have hsub_bu : ({u} ∪ (B5 ∩ bu) : Block) ⊆ bu := by
        intro x hx; rcases mem_union.mp hx with hx1 | hx2
        · rw [mem_singleton.mp hx1]; exact hubu
        · exact (mem_inter.mp hx2).2
      have hdisj_ub : Disjoint ({u} : Block) (B5 ∩ bu) :=
        Finset.disjoint_singleton_left.mpr fun h => huU (mem_inter.mp h).1
      have hbu_Uex : (bu ∩ U_ex).card ≤ 2 := by
        have hsub_part : bu ⊆ ({u} ∪ (B5 ∩ bu)) ∪ (bu ∩ U_ex) := fun x hx => by
          by_cases hxu : x = u; subst hxu; simp
          by_cases hxB : x ∈ B5; exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hxB, hx⟩))
          exact mem_union_right _ (mem_inter.mpr ⟨hx, mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨mem_univ _, hxB⟩⟩⟩)
        have hdisj2 : Disjoint ({u} ∪ (B5 ∩ bu)) (bu ∩ U_ex) := by
          rw [disjoint_left]; intro x hx1 hx2
          have hxu : x ≠ u := (mem_erase.mp (mem_inter.mp hx2).2).1
          have hxB : x ∉ B5 := (mem_sdiff.mp (mem_erase.mp (mem_inter.mp hx2).2).2).2
          rcases mem_union.mp hx1 with h | h
          · exact hxu (mem_singleton.mp h)
          · exact hxB (mem_inter.mp h).1
        have hsum_le : ({u} ∪ (B5 ∩ bu) : Block).card + (bu ∩ U_ex).card ≤ bu.card := by
          rw [← card_union_of_disjoint hdisj2]; exact card_le_card (union_subset hsub_bu inter_subset_left)
        rw [card_union_of_disjoint hdisj_ub, card_singleton, hB5_bu1] at hsum_le
        omega
      have heq_U : L2u ∩ U_ex = U_ex \ (bu ∩ U_ex) := by
        rw [hL2u_eq]; ext x; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, fun h => h1 h.1⟩,
          fun ⟨h1, h2⟩ => ⟨fun h => h2 ⟨h, h1⟩, h1⟩⟩
      have hc := card_sdiff_add_card_inter U_ex (bu ∩ U_ex)
      have hi : U_ex ∩ (bu ∩ U_ex) = bu ∩ U_ex := inter_eq_right.mpr inter_subset_right
      rw [hi, hU6] at hc
      rw [heq_U]; omega
    let C_B := ((L3 L).erase B5).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = cB
    have hCB_subU : ∀ b ∈ C_B, b ⊆ U_ex := by
      intro b hb x hxb
      rcases mem_filter.mp hb with ⟨hb_er, ⟨hbL3, hcb⟩⟩
      have hbne : b ≠ B5 := (mem_erase.mp hb_er).1
      have hcB_ne_cu : cB ≠ cu := fun h => by
        have : cB ∈ D := hSD hcB_in_S
        exact (mem_erase.mp this).1 h
      have hxu : x ≠ u := by
        rintro rfl
        exact hcB_ne_cu (hcb.symm.trans (congrArg c3 (Subtype.ext (hbu_uniq b hbL3 hxb))))
      have hxB : x ∉ B5 := fun hxB => by
        have hne_sub : (⟨b, hbL3⟩ : ↑(L3 L)) ≠ ⟨B5, hB5⟩ := fun h => hbne (congrArg Subtype.val h)
        exact hc3 _ _ hne_sub ⟨x, mem_inter.mpr ⟨hxb, hxB⟩⟩ hcb
      exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨mem_univ _, hxB⟩⟩
    have hCB_cover : L2u ∩ U_ex ⊆ C_B.biUnion id := by
      intro w hw
      have hwL2 := (mem_filter.mp (mem_inter.mp hw).1).2
      have hwUex := (mem_inter.mp hw).2
      have hw_not_SF : w ∉ S.biUnion F := fun h =>
        (mem_sdiff.mp (mem_erase.mp hwUex).2).2 (mem_inter.mp (hSF_sub_B5 h)).2
      have hw_supp : w ∈ supp3 L c3 cB := by
        by_contra hwnot
        exact hw_not_SF (mem_biUnion.mpr ⟨cB, hcB_in_S, mem_filter.mpr ⟨mem_univ _, hwL2, hwnot⟩⟩)
      rcases mem_biUnion.mp hw_supp with ⟨⟨b, hb⟩, hbf, hwb⟩
      have hcb : c3 ⟨b, hb⟩ = cB := (mem_filter.mp hbf).2
      have hbne : b ≠ B5 := fun h => (mem_sdiff.mp (mem_erase.mp hwUex).2).2 (h ▸ hwb)
      exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hbne, hb⟩, hb, hcb⟩, hwb⟩
    have hCB_pairs : 6 ≤ ∑ b ∈ C_B, (b ∩ U_ex).card.choose 2 := by
      have hsum4 : 4 ≤ ∑ b ∈ C_B, b.card := by
        calc 4 ≤ (L2u ∩ U_ex).card := hU_L2_ge4
          _ ≤ (C_B.biUnion id).card := card_le_card hCB_cover
          _ ≤ ∑ b ∈ C_B, b.card := Finset.card_biUnion_le
      have heq_sum : ∑ b ∈ C_B, (b ∩ U_ex).card.choose 2 = ∑ b ∈ C_B, b.card.choose 2 :=
        sum_congr rfl fun b hb => by rw [inter_eq_left.mpr (hCB_subU b hb)]
      rw [heq_sum]
      by_cases hC1 : C_B.card ≤ 1
      · have hc1 : C_B.card = 1 := by
          by_contra hne
          have hc0 : C_B.card = 0 := by omega
          rw [card_eq_zero.mp hc0] at hsum4; simp at hsum4
        obtain ⟨b₀, hb₀⟩ := card_eq_one.mp hc1
        rw [hb₀, sum_singleton] at hsum4 ⊢
        have : 6 ≤ Nat.choose b₀.card 2 := by
          have := Nat.choose_le_choose 2 hsum4
          have h42 : Nat.choose 4 2 = 6 := by decide
          omega
        exact this
      · have hC2 : 2 ≤ C_B.card := by omega
        calc 6 = 3 * 2 := by decide
          _ ≤ 3 * C_B.card := by omega
          _ = ∑ _b ∈ C_B, 3 := by simp [sum_const, mul_comm]
          _ ≤ ∑ b ∈ C_B, b.card.choose 2 := sum_le_sum fun b hb => by
            have hb3 : 3 ≤ b.card := (mem_filter.mp (mem_erase.mp (mem_filter.mp hb).1).2).2
            have := Nat.choose_le_choose 2 hb3
            have h32 : Nat.choose 3 2 = 3 := by decide
            omega
    let S'_blks := ((L3 L).erase B5).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ∈ S'
    have hS'_pairs : 9 ≤ ∑ b ∈ S'_blks, (b ∩ U_ex).card.choose 2 := by
      have hpart : ∑ b ∈ S'_blks, (b ∩ U_ex).card.choose 2 =
          ∑ c ∈ S', ∑ b ∈ S'_blks.filter (fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c), (b ∩ U_ex).card.choose 2 := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext b; simp only [mem_biUnion, mem_filter, S'_blks]
          constructor
          · rintro ⟨hb1, hb2, hcs⟩; exact ⟨c3 ⟨b, hb2⟩, hcs, ⟨hb1, hb2, hcs⟩, hb2, rfl⟩
          · rintro ⟨c, hcS', ⟨hb1, hb2, _⟩, _, rfl⟩; exact ⟨hb1, hb2, hcS'⟩
        · intro c₁ _ c₂ _ h12; change Disjoint _ _; rw [disjoint_left]; intro b hb1 hb2
          rcases mem_filter.mp hb1 with ⟨_, h1, heq1⟩
          rcases mem_filter.mp hb2 with ⟨_, h2, heq2⟩
          exact h12 (heq1.symm.trans heq2)
      rw [hpart]
      calc 9 = ∑ _c ∈ S', 3 := by rw [sum_const, hS'3]; decide
        _ ≤ ∑ c ∈ S', ∑ b ∈ S'_blks.filter (fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c), (b ∩ U_ex).card.choose 2 := by
          refine sum_le_sum fun c hcS' => ?_
          have hcS : c ∈ S := (mem_erase.mp hcS').2
          have hc_ne_B : c ≠ cB := (mem_erase.mp hcS').1
          let Bcs := S'_blks.filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c
          have hinj : Bgood.card ≤ Bcs.card := by
            refine card_le_card_of_injOn (fun w => by
              classical
              exact if h : ∃ b ∈ Bcs, w ∈ b then Classical.choose h else B5) ?_ ?_
            · intro w hw
              obtain ⟨⟨b, hb⟩, hwb, hcb⟩ := mem_image.mp (h_all_bgood w hw c hcS)
              have hbne : b ≠ B5 := fun h => hc_ne_B (by subst h; exact hcb.symm)
              have hbBcs : b ∈ Bcs := mem_filter.mpr
                ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hbne, hb⟩, hb, hcb ▸ hcS'⟩, hb, hcb⟩
              have ex : ∃ b' ∈ Bcs, w ∈ b' := ⟨b, hbBcs, (mem_filter.mp hwb).2⟩
              dsimp only; rw [dif_pos ex]; exact (Classical.choose_spec ex).1
            · intro w₁ hw₁ w₂ hw₂ heq
              by_contra h12
              have ex1 : ∃ b ∈ Bcs, w₁ ∈ b := by
                obtain ⟨⟨b, hb⟩, hwb, hcb⟩ := mem_image.mp (h_all_bgood w₁ hw₁ c hcS)
                exact ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr
                  ⟨fun h => hc_ne_B (by subst h; exact hcb.symm), hb⟩, hb, hcb ▸ hcS'⟩, hb, hcb⟩,
                  (mem_filter.mp hwb).2⟩
              have ex2 : ∃ b ∈ Bcs, w₂ ∈ b := by
                obtain ⟨⟨b, hb⟩, hwb, hcb⟩ := mem_image.mp (h_all_bgood w₂ hw₂ c hcS)
                exact ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr
                  ⟨fun h => hc_ne_B (by subst h; exact hcb.symm), hb⟩, hb, hcb ▸ hcS'⟩, hb, hcb⟩,
                  (mem_filter.mp hwb).2⟩
              dsimp only at heq; rw [dif_pos ex1, dif_pos ex2] at heq
              let b₀ := Classical.choose ex1
              have hb₀Bcs := (Classical.choose_spec ex1).1
              have hb₀_er := (mem_filter.mp (mem_filter.mp hb₀Bcs).1).1
              have hb₀L3 := (mem_erase.mp hb₀_er).2
              have hb₀B5 := (mem_erase.mp hb₀_er).1
              have hw1b : w₁ ∈ b₀ := (Classical.choose_spec ex1).2
              have hw2b : w₂ ∈ b₀ := by
                change w₂ ∈ Classical.choose ex1
                rw [heq]
                exact (Classical.choose_spec ex2).2
              have hsub : ({w₁, w₂} : Block) ⊆ b₀ ∩ B5 := fun z hz => by
                simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact mem_inter.mpr ⟨hw1b, (mem_inter.mp (mem_sdiff.mp hw₁).1).2⟩
                · exact mem_inter.mpr ⟨hw2b, (mem_inter.mp (mem_sdiff.mp hw₂).1).2⟩
              have h1 := hlin b₀ (mem_filter.mp hb₀L3).1 B5 (mem_filter.mp hB5).1 hb₀B5
              have hc := card_le_card hsub
              rw [card_pair h12] at hc; omega
          have h3_blks : 3 ≤ Bcs.card := hBgood_eq3 ▸ hinj
          calc 3 ≤ ∑ _b ∈ Bcs, 1 := by simp [sum_const]; exact h3_blks
            _ ≤ ∑ b ∈ Bcs, (b ∩ U_ex).card.choose 2 := by
              refine sum_le_sum fun b hb => ?_
              have hb_er := (mem_filter.mp (mem_filter.mp hb).1).1
              have hbB5 := (mem_erase.mp hb_er).1
              have hbL3 := (mem_erase.mp hb_er).2
              have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
              have hcb := (mem_filter.mp hb).2.2
              have h1 : (b ∩ B5).card ≤ 1 := hlin b (mem_filter.mp hbL3).1 B5 (mem_filter.mp hB5).1 hbB5
              have hub : u ∉ b := fun hu => by
                have := hSD hcS
                exact (mem_erase.mp this).1 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbu_uniq b hbL3 hu))))
              have hsub : b \ B5 ⊆ b ∩ U_ex := fun z hz => by
                rcases mem_sdiff.mp hz with ⟨hzb, hzB5⟩
                exact mem_inter.mpr ⟨hzb, mem_erase.mpr ⟨fun h => hub (h ▸ hzb),
                  mem_sdiff.mpr ⟨mem_univ _, hzB5⟩⟩⟩
              have hc := card_sdiff_add_card_inter b B5
              have h2 : 2 ≤ (b ∩ U_ex).card := (by omega : 2 ≤ (b \ B5).card).trans (card_le_card hsub)
              have := Nat.choose_le_choose 2 h2
              have h22 : Nat.choose 2 2 = 1 := by decide
              omega
    have h6_ex : (Finset.univ \ insert cu S).Nonempty := by
      have hnot : cu ∉ S := fun h => (mem_erase.mp (hSD h)).1 rfl
      have hc := card_sdiff_add_card_inter (Finset.univ : Finset (Fin 6)) (insert cu S)
      simp only [univ_inter, card_fin] at hc
      rw [card_insert_of_notMem hnot, hS4] at hc
      rw [← card_pos]; omega
    obtain ⟨c_star, hc_star⟩ := h6_ex
    have hc_star_ne_cu : c_star ≠ cu := fun h => (mem_sdiff.mp hc_star).2 (by simp [h])
    have hc_star_notS : c_star ∉ S := fun h => (mem_sdiff.mp hc_star).2 (by simp [h])
    have hc_star_ne_B : c_star ≠ cB := fun h => hc_star_notS (h ▸ hcB_in_S)
    obtain ⟨b_star, hb_star_L3, hcb_star⟩ := exists_block_of_color L hnocol5 c3 hc3 c_star
    have hb_star_ne_B5 : b_star ≠ B5 := fun h => hc_star_ne_B (by subst h; exact hcb_star.symm)
    have hb_star_u : u ∉ b_star := fun hu => hc_star_ne_cu (hcb_star.symm.trans (congrArg c3 (Subtype.ext (hbu_uniq b_star hb_star_L3 hu))))
    have hb_star_U2 : 2 ≤ (b_star ∩ U_ex).card := by
      have h1 : (b_star ∩ B5).card ≤ 1 := hlin b_star (mem_filter.mp hb_star_L3).1 B5 (mem_filter.mp hB5).1 hb_star_ne_B5
      have h3 : 3 ≤ b_star.card := (mem_filter.mp hb_star_L3).2
      have hsub : b_star \ B5 ⊆ b_star ∩ U_ex := fun z hz => by
        rcases mem_sdiff.mp hz with ⟨hzb, hzB5⟩
        exact mem_inter.mpr ⟨hzb, mem_erase.mpr ⟨fun h => hb_star_u (h ▸ hzb),
          mem_sdiff.mpr ⟨mem_univ _, hzB5⟩⟩⟩
      have hc := card_sdiff_add_card_inter b_star B5
      exact (by omega : 2 ≤ (b_star \ B5).card).trans (card_le_card hsub)
    have hb_star_p : 1 ≤ (b_star ∩ U_ex).card.choose 2 := by
      have := Nat.choose_le_choose 2 hb_star_U2
      have h22 : Nat.choose 2 2 = 1 := by decide
      omega
    have hdisj_CB_S' : Disjoint C_B S'_blks := by
      rw [disjoint_left]; intro b hb1 hb2
      have h1 := (mem_filter.mp hb1).2.2
      have h2 := (mem_filter.mp hb2).2.2
      have hcS' : cB ∈ S' := h1 ▸ h2
      exact (mem_erase.mp hcS').1 rfl
    have hnot_star_CB : b_star ∉ C_B := fun h => hc_star_ne_B (hcb_star.symm.trans (mem_filter.mp h).2.2)
    have hnot_star_S' : b_star ∉ S'_blks := fun h => hc_star_notS (mem_erase.mp (hcb_star.symm ▸ (mem_filter.mp h).2.2)).2
    have hdisj_tot : Disjoint (insert b_star C_B) S'_blks :=
      Finset.disjoint_insert_left.mpr ⟨hnot_star_S', hdisj_CB_S'⟩
    have hsub_L3 : insert b_star (C_B ∪ S'_blks) ⊆ L3 L := fun b hb => by
      rcases mem_insert.mp hb with rfl | hb'
      · exact hb_star_L3
      · rcases mem_union.mp hb' with h | h
        · exact mem_of_mem_erase (mem_filter.mp h).1
        · exact mem_of_mem_erase (mem_filter.mp h).1
    have hlin3 : ∀ A ∈ L3 L, ∀ B ∈ L3 L, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB hAB =>
      hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hAB
    have htot_le15 := sum_choose_two_inter_le_subset (L3 L) hlin3 U_ex
    have hsub_sum : ∑ b ∈ insert b_star (C_B ∪ S'_blks), (b ∩ U_ex).card.choose 2 ≤
        ∑ b ∈ L3 L, (b ∩ U_ex).card.choose 2 :=
      Finset.sum_le_sum_of_subset hsub_L3
    have hsplit : ∑ b ∈ insert b_star (C_B ∪ S'_blks), (b ∩ U_ex).card.choose 2 =
        (b_star ∩ U_ex).card.choose 2 +
          (∑ b ∈ C_B, (b ∩ U_ex).card.choose 2 + ∑ b ∈ S'_blks, (b ∩ U_ex).card.choose 2) := by
      rw [Finset.sum_insert (Finset.notMem_union.mpr ⟨hnot_star_CB, hnot_star_S'⟩),
        sum_union hdisj_CB_S']
    have hU15 : U_ex.card.choose 2 = 15 := by rw [hU6]; decide
    omega
  have hH5 : deg2 L u - 6 ≤ (D.biUnion F).card := by
    have := card_le_card hB5_L2_sub_DF; omega
  obtain ⟨M, hMc, hMD, hMinj⟩ := match_from_D5 D hD5 F (deg2 L u - 6) (by omega) (by omega) hH3 hH4 hH5
  let E : Finset (Fin 6 × Block) := M.image fun p => (p.1, {u, p.2})
  refine v89_of_edges L c3 E ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨p, hpM, rfl⟩ := mem_image.mp hq
    have hpF := mem_filter.mp (hMD p hpM).2
    have hpcne : p.1 ≠ cu := (mem_erase.mp (hMD p hpM).1).1
    exact ⟨hpF.2.1, fun b hb hcb => v89_disj_of_unique L c3 hbuL3 hubu hbu_uniq p.1 hpcne hpF.2.2 b hb hcb⟩
  · intro q₁ hq₁ q₂ hq₂ hq12
    obtain ⟨p₁, hp₁M, rfl⟩ := mem_image.mp hq₁
    obtain ⟨p₂, hp₂M, rfl⟩ := mem_image.mp hq₂
    have hp12 : p₁ ≠ p₂ := fun h => hq12 (by rw [h])
    have hv12 := (hMinj p₁ hp₁M p₂ hp₂M hp12).2
    have hu1 : u ≠ p₁.2 := fun h => by
      have h2 : ({u, p₁.2} : Block) ∈ L2 L := (mem_filter.mp (hMD p₁ hp₁M).2).2.1
      have hc2 : ({u, p₁.2} : Block).card = 2 := (mem_filter.mp h2).2
      rw [h, Finset.pair_eq_singleton, card_singleton] at hc2; omega
    intro heq
    dsimp only at heq
    have hmem : p₁.2 ∈ ({u, p₂.2} : Block) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h
    · exact hu1 h.symm
    · exact hv12 h
  · intro q₁ hq₁ q₂ hq₂ hq12 hc12
    obtain ⟨p₁, hp₁M, rfl⟩ := mem_image.mp hq₁
    obtain ⟨p₂, hp₂M, rfl⟩ := mem_image.mp hq₂
    have hp12 : p₁ ≠ p₂ := fun h => hq12 (by rw [h])
    exact absurd hc12 (hMinj p₁ hp₁M p₂ hp₂M hp12).1
  · intro x hxV
    have hxu : x = u := by change x ∈ V89 at hxV; rw [hu_eq, mem_singleton] at hxV; exact hxV
    subst hxu
    have hinj_E : Set.InjOn (fun p : Fin 6 × Fin 12 => (p.1, ({x, p.2} : Block))) M := by
      intro p₁ hp₁ p₂ hp₂ heq
      by_contra h12
      dsimp only at heq
      exact (hMinj p₁ hp₁ p₂ hp₂ h12).1 (Prod.mk.inj heq).1
    have heq_filt : E.filter (fun p => x ∈ p.2) = E :=
      Finset.filter_eq_self.mpr fun q hq => by
        obtain ⟨p, _, rfl⟩ := mem_image.mp hq; simp
    rw [heq_filt, card_image_of_injOn hinj_E, hMc]

private lemma valid89_card2 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {B5 : Block} (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5)
    (h2 : (Finset.univ.filter fun v : Fin 12 => 8 ≤ deg2 L v).card = 2) :
    ∃ N : Fin 6 → Blocks, Valid89Match L c3 N := by
  let cB : Fin 6 := c3 ⟨B5, hB5⟩
  let V89 := Finset.univ.filter fun v : Fin 12 => 8 ≤ deg2 L v
  change V89.card = 2 at h2
  obtain ⟨u, v, huv, hUV_eq⟩ := card_eq_two.mp h2
  have hu89 : u ∈ V89 := hUV_eq ▸ mem_insert_self _ _
  have hv89 : v ∈ V89 := hUV_eq ▸ by simp
  have hu8 : 8 ≤ deg2 L u := (mem_filter.mp hu89).2
  have hv8 : 8 ≤ deg2 L v := (mem_filter.mp hv89).2
  have hu9 : deg2 L u ≤ 9 := deg2_le_9 L hsize hlin hcov hsupp u
  have hv9 : deg2 L v ≤ 9 := deg2_le_9 L hsize hlin hcov hsupp v
  have huU : u ∉ B5 := fun huB => by
    have := (mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c huB).1; omega
  have hvU : v ∉ B5 := fun hvB => by
    have := (mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c hvB).1; omega
  obtain ⟨bu, hbuL3, hubu, hbu_uniq, _, _⟩ := unique_block_of_deg2_ge_8 L hsize hlin hcov hsupp hu8
  obtain ⟨bv, hbvL3, hvbv, hbv_uniq, _, _⟩ := unique_block_of_deg2_ge_8 L hsize hlin hcov hsupp hv8
  let cu : Fin 6 := c3 ⟨bu, hbuL3⟩
  let cv : Fin 6 := c3 ⟨bv, hbvL3⟩
  have hbu_ne_B5 : bu ≠ B5 := fun h => huU (h ▸ hubu)
  have hbv_ne_B5 : bv ≠ B5 := fun h => hvU (h ▸ hvbv)
  let U' := ((Finset.univ \ B5).erase u).erase v
  have hU'5 : U'.card = 5 := by
    have hU7 : (Finset.univ \ B5).card = 7 := by
      have hc := card_sdiff_add_card_inter (Finset.univ : Block) B5
      simp only [univ_inter, card_fin] at hc; omega
    have hu_in : u ∈ Finset.univ \ B5 := mem_sdiff.mpr ⟨mem_univ _, huU⟩
    have hv_in : v ∈ (Finset.univ \ B5).erase u := mem_erase.mpr ⟨huv.symm, mem_sdiff.mpr ⟨mem_univ _, hvU⟩⟩
    rw [card_erase_of_mem hv_in, card_erase_of_mem hu_in, hU7]
  have hsupp_not_uv_le2 : ∀ c : Fin 6, c ≠ cB → c ≠ cu → c ≠ cv →
      (supp3 L c3 c ∩ B5).card ≤ 2 := by
    intro c hcB_ne hcu_ne hcv_ne
    let Cc := (L3 L).attach.filter fun b => c3 b = c
    have hCc_disj : ∀ b₁ ∈ Cc, ∀ b₂ ∈ Cc, b₁ ≠ b₂ → Disjoint (b₁.1 \ B5) (b₂.1 \ B5) := by
      intro b₁ hb₁ b₂ hb₂ h12
      refine Disjoint.mono sdiff_subset sdiff_subset ?_
      by_contra hnd
      rw [not_disjoint_iff] at hnd
      obtain ⟨x, hx1, hx2⟩ := hnd
      exact hc3 b₁ b₂ h12 ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩ ((mem_filter.mp hb₁).2.trans (mem_filter.mp hb₂).2.symm)
    have hCc_ge2 : ∀ b ∈ Cc, 2 ≤ (b.1 \ B5).card ∧ (b.1 \ B5) ⊆ U' := by
      intro b hb
      have hcb : c3 b = c := (mem_filter.mp hb).2
      have hbne : b.1 ≠ B5 := fun h => hcB_ne (by subst h; exact hcb.symm)
      have h1 : (b.1 ∩ B5).card ≤ 1 := hlin b.1 (mem_filter.mp b.2).1 B5 (mem_filter.mp hB5).1 hbne
      have hb3 : 3 ≤ b.1.card := (mem_filter.mp b.2).2
      have hub : u ∉ b.1 := fun h => hcu_ne (hcb.symm.trans (congrArg c3 (Subtype.ext (hbu_uniq b.1 b.2 h))))
      have hvb : v ∉ b.1 := fun h => hcv_ne (hcb.symm.trans (congrArg c3 (Subtype.ext (hbv_uniq b.1 b.2 h))))
      have hc := card_sdiff_add_card_inter b.1 B5
      refine ⟨by omega, fun x hx => ?_⟩
      rcases mem_sdiff.mp hx with ⟨hxb, hxB5⟩
      exact mem_erase.mpr ⟨fun h => hvb (h ▸ hxb), mem_erase.mpr ⟨fun h => hub (h ▸ hxb), mem_sdiff.mpr ⟨mem_univ _, hxB5⟩⟩⟩
    have hsum2 : 2 * Cc.card ≤ 5 := by
      have hu_sub : Cc.biUnion (fun b => b.1 \ B5) ⊆ U' := fun x hx => by
        rcases mem_biUnion.mp hx with ⟨b, hb, hxb⟩; exact (hCc_ge2 b hb).2 hxb
      calc 2 * Cc.card = ∑ _b ∈ Cc, 2 := by simp [sum_const, mul_comm]
        _ ≤ ∑ b ∈ Cc, (b.1 \ B5).card := sum_le_sum fun b hb => (hCc_ge2 b hb).1
        _ = (Cc.biUnion fun b => b.1 \ B5).card := (card_biUnion (fun b₁ hb₁ b₂ hb₂ h12 => hCc_disj b₁ hb₁ b₂ hb₂ h12)).symm
        _ ≤ U'.card := card_le_card hu_sub
        _ = 5 := hU'5
    have hCc2 : Cc.card ≤ 2 := by omega
    have hsub_supp : supp3 L c3 c ∩ B5 ⊆ Cc.biUnion (fun b => b.1 ∩ B5) := fun x hx => by
      rcases mem_inter.mp hx with ⟨hxsup, hxB5⟩
      rcases mem_biUnion.mp hxsup with ⟨b, hb, hxb⟩
      exact mem_biUnion.mpr ⟨b, hb, mem_inter.mpr ⟨hxb, hxB5⟩⟩
    calc (supp3 L c3 c ∩ B5).card ≤ (Cc.biUnion fun b => b.1 ∩ B5).card := card_le_card hsub_supp
      _ ≤ ∑ b ∈ Cc, (b.1 ∩ B5).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ Cc, 1 := sum_le_sum fun b hb => by
        have hbne : b.1 ≠ B5 := fun h => hcB_ne (by subst h; exact (mem_filter.mp hb).2.symm)
        exact hlin b.1 (mem_filter.mp b.2).1 B5 (mem_filter.mp hB5).1 hbne
      _ = Cc.card := by simp
      _ ≤ 2 := hCc2
  have hsupp_cv_le3 : ∀ c : Fin 6, c ≠ cB → cu ≠ cv → c = cv → (supp3 L c3 c ∩ B5).card ≤ 3 := by
    intro c hcB_ne hcuv rfl
    let Cc := ((L3 L).attach.filter fun b => c3 b = cv).erase ⟨bv, hbvL3⟩
    have hCc_disj : ∀ b₁ ∈ Cc, ∀ b₂ ∈ Cc, b₁ ≠ b₂ → Disjoint (b₁.1 \ B5) (b₂.1 \ B5) := by
      intro b₁ hb₁ b₂ hb₂ h12
      refine Disjoint.mono sdiff_subset sdiff_subset ?_
      by_contra hnd; rw [not_disjoint_iff] at hnd
      obtain ⟨x, hx1, hx2⟩ := hnd
      exact hc3 b₁ b₂ h12 ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩ ((mem_filter.mp (mem_of_mem_erase hb₁)).2.trans
        (mem_filter.mp (mem_of_mem_erase hb₂)).2.symm)
    have hCc_ge2 : ∀ b ∈ Cc, 2 ≤ (b.1 \ B5).card ∧ (b.1 \ B5) ⊆ U' := by
      intro b hb
      have hbne_bv : b ≠ ⟨bv, hbvL3⟩ := (mem_erase.mp hb).1
      have hcb : c3 b = cv := (mem_filter.mp (mem_of_mem_erase hb)).2
      have hbne : b.1 ≠ B5 := fun h => hcB_ne (by subst h; exact hcb.symm)
      have h1 : (b.1 ∩ B5).card ≤ 1 := hlin b.1 (mem_filter.mp b.2).1 B5 (mem_filter.mp hB5).1 hbne
      have hb3 : 3 ≤ b.1.card := (mem_filter.mp b.2).2
      have hub : u ∉ b.1 := fun h => hcuv (hcb.symm.trans (congrArg c3 (Subtype.ext (hbu_uniq b.1 b.2 h)))).symm
      have hvb : v ∉ b.1 := fun h => hbne_bv (Subtype.ext (hbv_uniq b.1 b.2 h))
      have hc := card_sdiff_add_card_inter b.1 B5
      refine ⟨by omega, fun x hx => ?_⟩
      rcases mem_sdiff.mp hx with ⟨hxb, hxB5⟩
      exact mem_erase.mpr ⟨fun h => hvb (h ▸ hxb), mem_erase.mpr ⟨fun h => hub (h ▸ hxb), mem_sdiff.mpr ⟨mem_univ _, hxB5⟩⟩⟩
    have hsum2 : 2 * Cc.card ≤ 5 := by
      have hu_sub : Cc.biUnion (fun b => b.1 \ B5) ⊆ U' := fun x hx => by
        rcases mem_biUnion.mp hx with ⟨b, hb, hxb⟩; exact (hCc_ge2 b hb).2 hxb
      calc 2 * Cc.card = ∑ _b ∈ Cc, 2 := by simp [sum_const, mul_comm]
        _ ≤ ∑ b ∈ Cc, (b.1 \ B5).card := sum_le_sum fun b hb => (hCc_ge2 b hb).1
        _ = (Cc.biUnion fun b => b.1 \ B5).card := (card_biUnion (fun b₁ hb₁ b₂ hb₂ h12 => hCc_disj b₁ hb₁ b₂ hb₂ h12)).symm
        _ ≤ U'.card := card_le_card hu_sub
        _ = 5 := hU'5
    have hCc2 : Cc.card ≤ 2 := by omega
    have hsub_supp : supp3 L c3 cv ∩ B5 ⊆ (bv ∩ B5) ∪ Cc.biUnion (fun b => b.1 ∩ B5) := fun x hx => by
      rcases mem_inter.mp hx with ⟨hxsup, hxB5⟩
      rcases mem_biUnion.mp hxsup with ⟨b, hb, hxb⟩
      by_cases hbbv : b = ⟨bv, hbvL3⟩
      · rw [hbbv] at hxb; exact mem_union_left _ (mem_inter.mpr ⟨hxb, hxB5⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨b, mem_erase.mpr ⟨hbbv, hb⟩, mem_inter.mpr ⟨hxb, hxB5⟩⟩)
    have h1_bv : (bv ∩ B5).card ≤ 1 := hlin bv (mem_filter.mp hbvL3).1 B5 (mem_filter.mp hB5).1 hbv_ne_B5
    calc (supp3 L c3 cv ∩ B5).card ≤ ((bv ∩ B5) ∪ Cc.biUnion (fun b => b.1 ∩ B5)).card := card_le_card hsub_supp
      _ ≤ (bv ∩ B5).card + (Cc.biUnion fun b => b.1 ∩ B5).card := card_union_le _ _
      _ ≤ 1 + ∑ b ∈ Cc, (b.1 ∩ B5).card := Nat.add_le_add h1_bv Finset.card_biUnion_le
      _ ≤ 1 + ∑ _b ∈ Cc, 1 := Nat.add_le_add_left (sum_le_sum fun b hb => by
        have hcb := (mem_filter.mp (mem_of_mem_erase hb)).2
        have hbne : b.1 ≠ B5 := fun h => hcB_ne (by subst h; exact hcb.symm)
        exact hlin b.1 (mem_filter.mp b.2).1 B5 (mem_filter.mp hB5).1 hbne) 1
      _ ≤ 3 := by simp; omega
  by_cases hbuv : bu = bv
  · subst hbuv
    have hcu_eq_cv : cu = cv := rfl
    have hB5_sdiff : 4 ≤ (B5 \ bu).card := by
      have h1 := hlin B5 (mem_filter.mp hB5).1 bu (mem_filter.mp hbuL3).1 hbu_ne_B5.symm
      have hc := card_sdiff_add_card_inter B5 bu
      omega
    obtain ⟨B4, hB4sub, hB4c⟩ := exists_subset_card_eq hB5_sdiff
    have hC_ge4 : 4 ≤ ((Finset.univ.erase cB).erase cu).card := by
      by_cases h : cu ∈ Finset.univ.erase cB
      · rw [card_erase_of_mem h, card_erase_of_mem (mem_univ _), card_fin]
      · rw [erase_eq_of_notMem h, card_erase_of_mem (mem_univ _), card_fin]; omega
    obtain ⟨C, hCsub, hCc⟩ := exists_subset_card_eq hC_ge4
    let Erel : Fin 6 → Fin 12 → Prop := fun c w => w ∉ supp3 L c3 c
    have hdegC : ∀ c ∈ C, 2 ≤ (B4.filter (Erel c)).card := by
      intro c hcC
      have hc1 := hCsub hcC
      have hc_ne_cu : c ≠ cu := (mem_erase.mp hc1).1
      have hc_ne_cB : c ≠ cB := (mem_erase.mp (mem_of_mem_erase hc1)).1
      have h2 := hsupp_not_uv_le2 c hc_ne_cB hc_ne_cu (hcu_eq_cv ▸ hc_ne_cu)
      have hsub : B4 \ (supp3 L c3 c ∩ B5) ⊆ B4.filter (Erel c) := fun w hw => by
        rcases mem_sdiff.mp hw with ⟨hwB4, hwnot⟩
        exact mem_filter.mpr ⟨hwB4, fun hws => hwnot (mem_inter.mpr ⟨hws, (mem_sdiff.mp (hB4sub hwB4)).1⟩)⟩
      have hc := card_sdiff_add_card_inter B4 (supp3 L c3 c ∩ B5)
      have hi : (B4 ∩ (supp3 L c3 c ∩ B5)).card ≤ 2 :=
        (card_le_card inter_subset_right).trans h2
      exact (by omega : 2 ≤ (B4 \ (supp3 L c3 c ∩ B5)).card).trans (card_le_card hsub)
    have hdegB : ∀ w ∈ B4, 2 ≤ (C.filter fun c => Erel c w).card := by
      intro w hwB4
      have hwB5 := (mem_sdiff.mp (hB4sub hwB4)).1
      have hwbu := (mem_sdiff.mp (hB4sub hwB4)).2
      let Bw := ((L3 L).filter fun b => w ∈ b).erase B5
      have hBw_disj : ∀ b₁ ∈ Bw, ∀ b₂ ∈ Bw, b₁ ≠ b₂ → Disjoint (b₁.erase w) (b₂.erase w) := by
        intro b₁ hb₁ b₂ hb₂ h12
        rw [disjoint_left]; intro x hx1 hx2
        have hxne := (mem_erase.mp hx1).1
        have hsub : ({x, w} : Block) ⊆ b₁ ∩ b₂ := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩
          · exact mem_inter.mpr ⟨(mem_filter.mp (mem_of_mem_erase hb₁)).2,
              (mem_filter.mp (mem_of_mem_erase hb₂)).2⟩
        have h1 := hlin b₁ (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hb₁)).1).1
          b₂ (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hb₂)).1).1 h12
        have hc := card_le_card hsub
        rw [card_pair hxne] at hc; omega
      have hBw_sub : Bw.biUnion (fun b => b.erase w) ⊆ U' := fun x hx => by
        rcases mem_biUnion.mp hx with ⟨b, hb, hxb⟩
        rcases mem_erase.mp hb with ⟨hbB5, hbf⟩
        rcases mem_filter.mp hbf with ⟨hbL3, hwb⟩
        rcases mem_erase.mp hxb with ⟨hxw, hxb'⟩
        have hxu : x ≠ u := by rintro rfl; exact hwbu (hbu_uniq b hbL3 hxb' ▸ hwb)
        have hxv : x ≠ v := by rintro rfl; exact hwbu (hbv_uniq b hbL3 hxb' ▸ hwb)
        have hxB5 : x ∉ B5 := fun hxB => by
          have hsub : ({x, w} : Block) ⊆ b ∩ B5 := fun z hz => by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
          have h1 := hlin b (mem_filter.mp hbL3).1 B5 (mem_filter.mp hB5).1 hbB5
          have hc := card_le_card hsub
          rw [card_pair hxw] at hc; omega
        exact mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨mem_univ _, hxB5⟩⟩⟩
      have hBw2 : Bw.card ≤ 2 := by
        have hsum2 : 2 * Bw.card ≤ 5 := by
          calc 2 * Bw.card = ∑ _b ∈ Bw, 2 := by simp [sum_const, mul_comm]
            _ ≤ ∑ b ∈ Bw, (b.erase w).card := sum_le_sum fun b hb => by
              have hbL3 := (mem_filter.mp (mem_of_mem_erase hb)).1
              have hwb := (mem_filter.mp (mem_of_mem_erase hb)).2
              have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
              rw [card_erase_of_mem hwb]; omega
            _ = (Bw.biUnion fun b => b.erase w).card := (card_biUnion (fun b₁ hb₁ b₂ hb₂ h12 => hBw_disj b₁ hb₁ b₂ hb₂ h12)).symm
            _ ≤ U'.card := card_le_card hBw_sub
            _ = 5 := hU'5
        omega
      have hC_bad_le2 : (C ∩ blockColors L c3 w).card ≤ 2 := by
        have hsub : C ∩ blockColors L c3 w ⊆ Bw.attach.image fun b =>
            c3 ⟨b.1, (mem_filter.mp (mem_of_mem_erase b.2)).1⟩ := by
          intro c hc
          have hcC := (mem_inter.mp hc).1
          have hcc := (mem_inter.mp hc).2
          obtain ⟨⟨b, hb⟩, hwb, hcb⟩ := mem_image.mp hcc
          have hc_ne_cB : c ≠ cB := (mem_erase.mp (mem_of_mem_erase (hCsub hcC))).1
          have hbB5 : b ≠ B5 := fun h => hc_ne_cB (by subst h; exact hcb.symm)
          exact mem_image.mpr ⟨⟨b, mem_erase.mpr ⟨hbB5, mem_filter.mpr ⟨hb, (mem_filter.mp hwb).2⟩⟩⟩,
            mem_attach _ _, hcb⟩
        exact (card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_attach]; exact hBw2))
      have hsub : C \ (C ∩ blockColors L c3 w) ⊆ C.filter (Erel · w) := fun c hc => by
        rcases mem_sdiff.mp hc with ⟨hcC, hcnot⟩
        refine mem_filter.mpr ⟨hcC, fun hwsup => hcnot (mem_inter.mpr ⟨hcC, ?_⟩)⟩
        rcases mem_biUnion.mp hwsup with ⟨b, hb, hwb⟩
        exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_attach _ _, hwb⟩, (mem_filter.mp hb).2⟩
      have hc := card_sdiff_add_card_inter C (C ∩ blockColors L c3 w)
      have hi : C ∩ (C ∩ blockColors L c3 w) = C ∩ blockColors L c3 w := inter_eq_right.mpr inter_subset_left
      rw [hi, hCc] at hc
      exact (by omega : 2 ≤ (C \ (C ∩ blockColors L c3 w)).card).trans (card_le_card hsub)
    obtain ⟨M₁, M₂, hM₁3, hM₂3, hdisjM, hM₁E, hM₁inj, hM₂E, hM₂inj⟩ :=
      two_disj_3matchings_4x4 C B4 hCc hB4c Erel hdegC hdegB
    obtain ⟨M₁', hM₁'sub, hM₁'c⟩ := exists_subset_card_eq (by omega : deg2 L u - 6 ≤ M₁.card)
    obtain ⟨M₂', hM₂'sub, hM₂'c⟩ := exists_subset_card_eq (by omega : deg2 L v - 6 ≤ M₂.card)
    let E₁ : Finset (Fin 6 × Block) := M₁'.image fun p => (p.1, {u, p.2})
    let E₂ : Finset (Fin 6 × Block) := M₂'.image fun p => (p.1, {v, p.2})
    refine v89_of_edges L c3 (E₁ ∪ E₂) ?_ ?_ ?_ ?_
    · intro q hq
      rcases mem_union.mp hq with hq1 | hq2
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp hq1
        have hpM := hM₁E p (hM₁'sub hp)
        have hpc_ne : p.1 ≠ cu := (mem_erase.mp (hCsub hpM.1)).1
        have hpwbu : p.2 ∉ bu := (mem_sdiff.mp (hB4sub hpM.2.1)).2
        exact ⟨v89_pair_from_uniq L hsize hlin hcov hbuL3 hubu hbu_uniq hpwbu,
          v89_disj_of_unique L c3 hbuL3 hubu hbu_uniq p.1 hpc_ne hpM.2.2⟩
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp hq2
        have hpM := hM₂E p (hM₂'sub hp)
        have hpc_ne : p.1 ≠ cv := (mem_erase.mp (hCsub hpM.1)).1
        have hpwbu : p.2 ∉ bu := (mem_sdiff.mp (hB4sub hpM.2.1)).2
        exact ⟨v89_pair_from_uniq L hsize hlin hcov hbvL3 hvbv hbv_uniq hpwbu,
          v89_disj_of_unique L c3 hbvL3 hvbv hbv_uniq p.1 hpc_ne hpM.2.2⟩
    · intro q₁ hq₁ q₂ hq₂ hq12
      have hdiff_side : ∀ {p₁ p₂ : Fin 6 × Fin 12}, p₁ ∈ M₁ → p₂ ∈ M₂ →
          ({u, p₁.2} : Block) ≠ {v, p₂.2} := fun {p₁ p₂} hp₁ hp₂ heq => by
        have huB4 : u ∉ B4 := fun h => huU (mem_sdiff.mp (hB4sub h)).1
        have hm : u ∈ ({v, p₂.2} : Block) := by rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact huv rfl
        · exact huB4 (hM₂E p₂ hp₂).2.1
      rcases mem_union.mp hq₁ with hq₁' | hq₁' <;> rcases mem_union.mp hq₂ with hq₂' | hq₂'
      · obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hq₁'
        obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hq₂'
        have hp12 : p₁ ≠ p₂ := fun h => hq12 (by rw [h])
        have hw12 := (hM₁inj p₁ (hM₁'sub hp₁) p₂ (hM₁'sub hp₂) hp12).2
        have huB4 : u ∉ B4 := fun h => huU (mem_sdiff.mp (hB4sub h)).1
        have hup : u ≠ p₁.2 := fun h => huB4 (h ▸ (hM₁E p₁ (hM₁'sub hp₁)).2.1)
        intro heq; dsimp only at heq; have hm : p₁.2 ∈ ({u, p₂.2} : Block) := by rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at hm
        exact hm.elim (fun h => hup h.symm) hw12
      · obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hq₁'
        obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hq₂'
        exact hdiff_side (hM₁'sub hp₁) (hM₂'sub hp₂)
      · obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hq₁'
        obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hq₂'
        exact (hdiff_side (hM₁'sub hp₂) (hM₂'sub hp₁)).symm
      · obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hq₁'
        obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hq₂'
        have hp12 : p₁ ≠ p₂ := fun h => hq12 (by rw [h])
        have hw12 := (hM₂inj p₁ (hM₂'sub hp₁) p₂ (hM₂'sub hp₂) hp12).2
        have hvB4 : v ∉ B4 := fun h => hvU (mem_sdiff.mp (hB4sub h)).1
        have hvp : v ≠ p₁.2 := fun h => hvB4 (h ▸ (hM₂E p₁ (hM₂'sub hp₁)).2.1)
        intro heq; dsimp only at heq; have hm : p₁.2 ∈ ({v, p₂.2} : Block) := by rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at hm
        exact hm.elim (fun h => hvp h.symm) hw12
    · intro q₁ hq₁ q₂ hq₂ hq12 hc12
      rcases mem_union.mp hq₁ with hq₁' | hq₁' <;> rcases mem_union.mp hq₂ with hq₂' | hq₂'
      · obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hq₁'
        obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hq₂'
        exact absurd hc12 (hM₁inj p₁ (hM₁'sub hp₁) p₂ (hM₁'sub hp₂) (fun h => hq12 (by rw [h]))).1
      · obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hq₁'
        obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hq₂'
        have hne_p : p₁ ≠ p₂ := fun h => (disjoint_left.mp hdisjM (hM₁'sub hp₁) (h ▸ hM₂'sub hp₂))
        have hw12 : p₁.2 ≠ p₂.2 := fun h => hne_p (Prod.ext hc12 h)
        have huB4 : u ∉ B4 := fun h => huU (mem_sdiff.mp (hB4sub h)).1
        have hvB4 : v ∉ B4 := fun h => hvU (mem_sdiff.mp (hB4sub h)).1
        have hw1B4 := (hM₁E p₁ (hM₁'sub hp₁)).2.1
        have hw2B4 := (hM₂E p₂ (hM₂'sub hp₂)).2.1
        rw [disjoint_left]; intro z hz1 hz2
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
        · exact huv h
        · exact huB4 (h ▸ hw2B4)
        · exact hvB4 (h ▸ hw1B4)
        · exact hw12 h
      · obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hq₁'
        obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hq₂'
        have hne_p : p₂ ≠ p₁ := fun h => (disjoint_left.mp hdisjM (hM₁'sub hp₂) (h ▸ hM₂'sub hp₁))
        have hw12 : p₁.2 ≠ p₂.2 := fun h => hne_p (Prod.ext hc12.symm h.symm)
        have huB4 : u ∉ B4 := fun h => huU (mem_sdiff.mp (hB4sub h)).1
        have hvB4 : v ∉ B4 := fun h => hvU (mem_sdiff.mp (hB4sub h)).1
        have hw1B4 := (hM₂E p₁ (hM₂'sub hp₁)).2.1
        have hw2B4 := (hM₁E p₂ (hM₁'sub hp₂)).2.1
        rw [disjoint_left]; intro z hz1 hz2
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
        · exact huv.symm h
        · exact hvB4 (h ▸ hw2B4)
        · exact huB4 (h ▸ hw1B4)
        · exact hw12 h
      · obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hq₁'
        obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hq₂'
        exact absurd hc12 (hM₂inj p₁ (hM₂'sub hp₁) p₂ (hM₂'sub hp₂) (fun h => hq12 (by rw [h]))).1
    · intro x hxV
      change x ∈ V89 at hxV; rw [hUV_eq] at hxV; rcases mem_insert.mp hxV with rfl | hx_v
      · have hsub : E₁ ⊆ (E₁ ∪ E₂).filter fun p => x ∈ p.2 := fun q hq => by
          obtain ⟨p, _, rfl⟩ := mem_image.mp hq
          exact mem_filter.mpr ⟨mem_union_left _ hq, by simp⟩
        have hinj : Set.InjOn (fun p : Fin 6 × Fin 12 => (p.1, ({x, p.2} : Block))) M₁' := by
          intro p₁ hp₁ p₂ hp₂ heq; by_contra h12; dsimp only at heq
          exact (hM₁inj p₁ (hM₁'sub hp₁) p₂ (hM₁'sub hp₂) h12).1 (Prod.mk.inj heq).1
        have hcard := card_image_of_injOn hinj
        rw [← hM₁'c]
        exact hcard ▸ card_le_card hsub
      · rw [mem_singleton.mp hx_v]
        have hsub : E₂ ⊆ (E₁ ∪ E₂).filter fun p => v ∈ p.2 := fun q hq => by
          obtain ⟨p, _, rfl⟩ := mem_image.mp hq
          exact mem_filter.mpr ⟨mem_union_right _ hq, by simp⟩
        have hinj : Set.InjOn (fun p : Fin 6 × Fin 12 => (p.1, ({v, p.2} : Block))) M₂' := by
          intro p₁ hp₁ p₂ hp₂ heq; by_contra h12; dsimp only at heq
          exact (hM₂inj p₁ (hM₂'sub hp₁) p₂ (hM₂'sub hp₂) h12).1 (Prod.mk.inj heq).1
        have hcard := card_image_of_injOn hinj
        rw [← hM₂'c]
        exact hcard ▸ card_le_card hsub
  ·
    have hv_not_bu : v ∉ bu := fun hvb => hbuv (hbv_uniq bu hbuL3 hvb)
    have hu_not_bv : u ∉ bv := fun hub => hbuv (hbu_uniq bv hbvL3 hub).symm
    have huv_L2 : ({u, v} : Block) ∈ L2 L := v89_pair_from_uniq L hsize hlin hcov hbuL3 hubu hbu_uniq hv_not_bu
    have hC1_ne : (Finset.univ \ ({cB, cu, cv} : Finset (Fin 6))).Nonempty := by
      have hc := card_sdiff_add_card_inter (Finset.univ : Finset (Fin 6)) {cB, cu, cv}
      simp only [univ_inter, card_fin] at hc
      have hle3 : ({cB, cu, cv} : Finset (Fin 6)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      rw [← card_pos]; omega
    obtain ⟨c₁, hc₁⟩ := hC1_ne
    have hc₁_B : c₁ ≠ cB := fun h => (mem_sdiff.mp hc₁).2 (by simp [h])
    have hc₁_u : c₁ ≠ cu := fun h => (mem_sdiff.mp hc₁).2 (by simp [h])
    have hc₁_v : c₁ ≠ cv := fun h => (mem_sdiff.mp hc₁).2 (by simp [h])
    let C4 := (Finset.univ.erase cB).erase c₁
    have hC4c : C4.card = 4 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hc₁_B, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_fin]
    have build5 : ∀ (ca cb cc cd : Fin 6) (wa wb wc wd : Fin 12),
        ca ≠ c₁ → cb ≠ c₁ → cc ≠ c₁ → cd ≠ c₁ → ca ≠ cb → cc ≠ cd →
        ca ≠ cc → ca ≠ cd → cb ≠ cd →
        (cb = cc → wb ≠ wc) →
        ca ≠ cu → cb ≠ cu → cc ≠ cv → cd ≠ cv →
        wa ∈ B5 \ bu → wb ∈ B5 \ bu → wc ∈ B5 \ bv → wd ∈ B5 \ bv →
        wa ≠ wb → wc ≠ wd →
        wa ∉ supp3 L c3 ca → wb ∉ supp3 L c3 cb → wc ∉ supp3 L c3 cc → wd ∉ supp3 L c3 cd →
        ∃ N : Fin 6 → Blocks, Valid89Match L c3 N := by
      intro ca cb cc cd wa wb wc wd ha1 hb1 hc1 hd1 hab hcd hac had hbd hbc_w hau hbu hcv hdv
        hwaB hwbB hwcB hwdB hwab hwcd hwaS hwbS hwcS hwdS
      let e0 : Fin 6 × Block := (c₁, {u, v})
      let e1 : Fin 6 × Block := (ca, {u, wa})
      let e2 : Fin 6 × Block := (cb, {u, wb})
      let e3 : Fin 6 × Block := (cc, {v, wc})
      let e4 : Fin 6 × Block := (cd, {v, wd})
      let E : Finset (Fin 6 × Block) := {e0, e1, e2, e3, e4}
      refine v89_of_edges L c3 E ?_ ?_ ?_ ?_
      · intro q hq
        simp only [E, mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · refine ⟨huv_L2, fun b hb hcb => ?_⟩
          rw [disjoint_left]; intro z hz hzb
          simp only [e0, mem_insert, mem_singleton] at hz
          have hcb' : c3 ⟨b, hb⟩ = c₁ := hcb
          rcases hz with rfl | rfl
          · exact hc₁_u (hcb'.symm.trans (congrArg c3 (Subtype.ext (hbu_uniq b hb hzb) : (⟨b, hb⟩ : ↑(L3 L)) = ⟨bu, hbuL3⟩)))
          · exact hc₁_v (hcb'.symm.trans (congrArg c3 (Subtype.ext (hbv_uniq b hb hzb) : (⟨b, hb⟩ : ↑(L3 L)) = ⟨bv, hbvL3⟩)))
        · exact ⟨v89_pair_from_uniq L hsize hlin hcov hbuL3 hubu hbu_uniq (mem_sdiff.mp hwaB).2,
            v89_disj_of_unique L c3 hbuL3 hubu hbu_uniq ca hau hwaS⟩
        · exact ⟨v89_pair_from_uniq L hsize hlin hcov hbuL3 hubu hbu_uniq (mem_sdiff.mp hwbB).2,
            v89_disj_of_unique L c3 hbuL3 hubu hbu_uniq cb hbu hwbS⟩
        · exact ⟨v89_pair_from_uniq L hsize hlin hcov hbvL3 hvbv hbv_uniq (mem_sdiff.mp hwcB).2,
            v89_disj_of_unique L c3 hbvL3 hvbv hbv_uniq cc hcv hwcS⟩
        · exact ⟨v89_pair_from_uniq L hsize hlin hcov hbvL3 hvbv hbv_uniq (mem_sdiff.mp hwdB).2,
            v89_disj_of_unique L c3 hbvL3 hvbv hbv_uniq cd hdv hwdS⟩
      · have check_uv_B5 : ∀ {x y : Fin 12}, x ∈ B5 → y ∈ B5 →
            ({u, v} : Block) ≠ {u, x} ∧ ({u, v} : Block) ≠ {v, y} ∧
            ({u, x} : Block) ≠ {v, y} := by
          intro x y hxB5 hyB5
          refine ⟨?_, ?_, ?_⟩
          · intro h; have hv : v ∈ ({u, x} : Block) := h ▸ by simp
            simp only [mem_insert, mem_singleton] at hv
            rcases hv with h' | h' <;> first | exact huv h'.symm | exact hvU (h' ▸ hxB5)
          · intro h; have hu : u ∈ ({v, y} : Block) := h ▸ by simp
            simp only [mem_insert, mem_singleton] at hu
            rcases hu with h' | h' <;> first | exact huv h' | exact huU (h' ▸ hyB5)
          · intro h; have hu : u ∈ ({v, y} : Block) := h ▸ by simp
            simp only [mem_insert, mem_singleton] at hu
            rcases hu with h' | h' <;> first | exact huv h' | exact huU (h' ▸ hyB5)
        have h0a := (check_uv_B5 (mem_sdiff.mp hwaB).1 (mem_sdiff.mp hwcB).1)
        have h0b := (check_uv_B5 (mem_sdiff.mp hwbB).1 (mem_sdiff.mp hwdB).1)
        have hab_e : ({u, wa} : Block) ≠ {u, wb} := fun h => by
          have hm : wa ∈ ({u, wb} : Block) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at hm
          exact hm.elim (fun he => huU (he ▸ (mem_sdiff.mp hwaB).1)) hwab
        have hcd_e : ({v, wc} : Block) ≠ {v, wd} := fun h => by
          have hm : wc ∈ ({v, wd} : Block) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at hm
          exact hm.elim (fun he => hvU (he ▸ (mem_sdiff.mp hwcB).1)) hwcd
        have hac_e := (check_uv_B5 (mem_sdiff.mp hwaB).1 (mem_sdiff.mp hwcB).1).2.2
        have had_e := (check_uv_B5 (mem_sdiff.mp hwaB).1 (mem_sdiff.mp hwdB).1).2.2
        have hbc_e := (check_uv_B5 (mem_sdiff.mp hwbB).1 (mem_sdiff.mp hwcB).1).2.2
        have hbd_e := (check_uv_B5 (mem_sdiff.mp hwbB).1 (mem_sdiff.mp hwdB).1).2.2
        intro q₁ hq₁ q₂ hq₂ hq12
        simp only [E, mem_insert, mem_singleton] at hq₁ hq₂
        rcases hq₁ with rfl | rfl | rfl | rfl | rfl <;> rcases hq₂ with rfl | rfl | rfl | rfl | rfl <;>
          simp only [e0, e1, e2, e3, e4] at * <;> first
            | exact absurd rfl hq12
            | exact h0a.1 | exact h0a.1.symm | exact h0b.1 | exact h0b.1.symm
            | exact h0a.2.1 | exact h0a.2.1.symm | exact h0b.2.1 | exact h0b.2.1.symm
            | exact hab_e | exact hab_e.symm | exact hcd_e | exact hcd_e.symm
            | exact hac_e | exact hac_e.symm | exact had_e | exact had_e.symm
            | exact hbc_e | exact hbc_e.symm | exact hbd_e | exact hbd_e.symm
      · intro q₁ hq₁ q₂ hq₂ hq12 hcol
        simp only [E, mem_insert, mem_singleton] at hq₁ hq₂
        rcases hq₁ with rfl | rfl | rfl | rfl | rfl <;> rcases hq₂ with rfl | rfl | rfl | rfl | rfl <;>
          simp only [e0, e1, e2, e3, e4] at *
        all_goals
          first
          | exact absurd rfl hq12
          | exact absurd hcol ha1.symm | exact absurd hcol hb1.symm | exact absurd hcol hc1.symm | exact absurd hcol hd1.symm
          | exact absurd hcol ha1 | exact absurd hcol hb1 | exact absurd hcol hc1 | exact absurd hcol hd1
          | exact absurd hcol hab | exact absurd hcol hab.symm | exact absurd hcol hcd | exact absurd hcol hcd.symm
          | exact absurd hcol hac | exact absurd hcol hac.symm | exact absurd hcol had | exact absurd hcol had.symm
          | exact absurd hcol hbd | exact absurd hcol hbd.symm
          | (rw [disjoint_left]; intro z hz1 hz2
             simp only [mem_insert, mem_singleton] at hz1 hz2
             rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> first
               | exact huv rfl
               | exact huU (mem_sdiff.mp hwcB).1
               | exact hvU (mem_sdiff.mp hwbB).1
               | exact hbc_w hcol rfl
               | exact huv.symm rfl
               | exact hvU (mem_sdiff.mp hwbB).1
               | exact huU (mem_sdiff.mp hwcB).1
               | exact (hbc_w hcol.symm).symm rfl)
      · intro x hxV
        have hsub3 : ∀ {a b c : Fin 6 × Block}, a ∈ E → b ∈ E → c ∈ E →
            a ≠ b → a ≠ c → b ≠ c → x ∈ a.2 → x ∈ b.2 → x ∈ c.2 → 3 ≤ (E.filter fun p => x ∈ p.2).card := by
          intro a b c ha hb hc hab hac hbc hxa hxb hxc
          refine (le_trans ?_ (card_le_card (insert_subset_iff.mpr
            ⟨mem_filter.mpr ⟨ha, hxa⟩, insert_subset_iff.mpr
              ⟨mem_filter.mpr ⟨hb, hxb⟩, Finset.singleton_subset_iff.mpr (mem_filter.mpr ⟨hc, hxc⟩)⟩⟩)))
          rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
        have he01 : e0 ≠ e1 := fun h => huU (by have h' := congrArg Prod.fst h; exact absurd h' ha1.symm)
        have he02 : e0 ≠ e2 := fun h => huU (by have h' := congrArg Prod.fst h; exact absurd h' hb1.symm)
        have he12 : e1 ≠ e2 := fun h => hab (congrArg Prod.fst h)
        have he03 : e0 ≠ e3 := fun h => hvU (by have h' := congrArg Prod.fst h; exact absurd h' hc1.symm)
        have he04 : e0 ≠ e4 := fun h => hvU (by have h' := congrArg Prod.fst h; exact absurd h' hd1.symm)
        have he34 : e3 ≠ e4 := fun h => hcd (congrArg Prod.fst h)
        rcases (by change x ∈ V89 at hxV; rw [hUV_eq] at hxV; simpa using hxV : x = u ∨ x = v) with rfl | rfl
        · have h3 : 3 ≤ (E.filter fun p => x ∈ p.2).card :=
            hsub3 (by simp [E]) (by simp [E]) (by simp [E]) he01 he02 he12 (by simp [e0]) (by simp [e1]) (by simp [e2])
          omega
        · have h3 : 3 ≤ (E.filter fun p => x ∈ p.2).card :=
            hsub3 (by simp [E]) (by simp [E]) (by simp [E]) he03 he04 he34 (by simp [e0]) (by simp [e3]) (by simp [e4])
          omega
    have pick_free_2 : ∀ c : Fin 6, c ≠ cB → c ≠ cu → c ≠ cv →
        2 ≤ ((B5 \ bu) \ supp3 L c3 c).card ∧ 2 ≤ ((B5 \ bv) \ supp3 L c3 c).card := by
      intro c hB' hu' hv'
      have h2 := hsupp_not_uv_le2 c hB' hu' hv'
      have hu1 := hlin B5 (mem_filter.mp hB5).1 bu (mem_filter.mp hbuL3).1 hbu_ne_B5.symm
      have hv1 := hlin B5 (mem_filter.mp hB5).1 bv (mem_filter.mp hbvL3).1 hbv_ne_B5.symm
      constructor
      · have hc1 := card_sdiff_add_card_inter B5 bu
        have hc2 := card_sdiff_add_card_inter (B5 \ bu) (supp3 L c3 c)
        have hi : ((B5 \ bu) ∩ supp3 L c3 c).card ≤ (supp3 L c3 c ∩ B5).card :=
          card_le_card fun x hx => mem_inter.mpr
            ⟨(mem_inter.mp hx).2, (mem_sdiff.mp (mem_inter.mp hx).1).1⟩
        omega
      · have hc1 := card_sdiff_add_card_inter B5 bv
        have hc2 := card_sdiff_add_card_inter (B5 \ bv) (supp3 L c3 c)
        have hi : ((B5 \ bv) ∩ supp3 L c3 c).card ≤ (supp3 L c3 c ∩ B5).card :=
          card_le_card fun x hx => mem_inter.mpr
            ⟨(mem_inter.mp hx).2, (mem_sdiff.mp (mem_inter.mp hx).1).1⟩
        omega
    have pick_free_1 : ∀ (bx : Block) (hbx : bx ∈ L3 L) (hb_ne : bx ≠ B5) (c : Fin 6),
        c ≠ cB → cu ≠ cv → c = cv ∨ c = cu → 1 ≤ ((B5 \ bx) \ supp3 L c3 c).card := by
      intro bx hbx hb_ne c hB' hcuv hcor
      have h3 : (supp3 L c3 c ∩ B5).card ≤ 3 := by
        rcases hcor with rfl | rfl
        · exact hsupp_cv_le3 cv hB' hcuv rfl
        ·
          let Cc := ((L3 L).attach.filter fun b => c3 b = cu).erase ⟨bu, hbuL3⟩
          have hCc_disj : ∀ b₁ ∈ Cc, ∀ b₂ ∈ Cc, b₁ ≠ b₂ → Disjoint (b₁.1 \ B5) (b₂.1 \ B5) := by
            intro b₁ hb₁ b₂ hb₂ h12
            refine Disjoint.mono sdiff_subset sdiff_subset ?_
            by_contra hnd; rw [not_disjoint_iff] at hnd
            obtain ⟨x, hx1, hx2⟩ := hnd
            exact hc3 b₁ b₂ h12 ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩ ((mem_filter.mp (mem_of_mem_erase hb₁)).2.trans
              (mem_filter.mp (mem_of_mem_erase hb₂)).2.symm)
          have hCc_ge2 : ∀ b ∈ Cc, 2 ≤ (b.1 \ B5).card ∧ (b.1 \ B5) ⊆ U' := by
            intro b hb
            have hbne_bu : b ≠ ⟨bu, hbuL3⟩ := (mem_erase.mp hb).1
            have hcb : c3 b = cu := (mem_filter.mp (mem_of_mem_erase hb)).2
            have hbne : b.1 ≠ B5 := fun h => hB' (by subst h; exact hcb.symm)
            have h1 : (b.1 ∩ B5).card ≤ 1 := hlin b.1 (mem_filter.mp b.2).1 B5 (mem_filter.mp hB5).1 hbne
            have hb3 : 3 ≤ b.1.card := (mem_filter.mp b.2).2
            have hub : u ∉ b.1 := fun h => hbne_bu (Subtype.ext (hbu_uniq b.1 b.2 h))
            have hvb : v ∉ b.1 := fun h => hcuv ((hcb.symm.trans (congrArg c3 (Subtype.ext (hbv_uniq b.1 b.2 h)))))
            have hc := card_sdiff_add_card_inter b.1 B5
            refine ⟨by omega, fun x hx => ?_⟩
            rcases mem_sdiff.mp hx with ⟨hxb, hxB5⟩
            exact mem_erase.mpr ⟨fun h => hvb (h ▸ hxb), mem_erase.mpr ⟨fun h => hub (h ▸ hxb), mem_sdiff.mpr ⟨mem_univ _, hxB5⟩⟩⟩
          have hsum2 : 2 * Cc.card ≤ 5 := by
            have hu_sub : Cc.biUnion (fun b => b.1 \ B5) ⊆ U' := fun x hx => by
              rcases mem_biUnion.mp hx with ⟨b, hb, hxb⟩; exact (hCc_ge2 b hb).2 hxb
            calc 2 * Cc.card = ∑ _b ∈ Cc, 2 := by simp [sum_const, mul_comm]
              _ ≤ ∑ b ∈ Cc, (b.1 \ B5).card := sum_le_sum fun b hb => (hCc_ge2 b hb).1
              _ = (Cc.biUnion fun b => b.1 \ B5).card := (card_biUnion (fun b₁ hb₁ b₂ hb₂ h12 => hCc_disj b₁ hb₁ b₂ hb₂ h12)).symm
              _ ≤ U'.card := card_le_card hu_sub
              _ = 5 := hU'5
          have hCc2 : Cc.card ≤ 2 := by omega
          have hsub_supp : supp3 L c3 cu ∩ B5 ⊆ (bu ∩ B5) ∪ Cc.biUnion (fun b => b.1 ∩ B5) := fun x hx => by
            rcases mem_inter.mp hx with ⟨hxsup, hxB5⟩
            rcases mem_biUnion.mp hxsup with ⟨b, hb, hxb⟩
            by_cases hbbu : b = ⟨bu, hbuL3⟩
            · rw [hbbu] at hxb; exact mem_union_left _ (mem_inter.mpr ⟨hxb, hxB5⟩)
            · exact mem_union_right _ (mem_biUnion.mpr ⟨b, mem_erase.mpr ⟨hbbu, hb⟩, mem_inter.mpr ⟨hxb, hxB5⟩⟩)
          have h1_bu : (bu ∩ B5).card ≤ 1 := hlin bu (mem_filter.mp hbuL3).1 B5 (mem_filter.mp hB5).1 hbu_ne_B5
          calc (supp3 L c3 cu ∩ B5).card ≤ ((bu ∩ B5) ∪ Cc.biUnion (fun b => b.1 ∩ B5)).card := card_le_card hsub_supp
            _ ≤ (bu ∩ B5).card + (Cc.biUnion fun b => b.1 ∩ B5).card := card_union_le _ _
            _ ≤ 1 + ∑ b ∈ Cc, (b.1 ∩ B5).card := Nat.add_le_add h1_bu Finset.card_biUnion_le
            _ ≤ 1 + ∑ _b ∈ Cc, 1 := Nat.add_le_add_left (sum_le_sum fun b hb => by
              have hcb := (mem_filter.mp (mem_of_mem_erase hb)).2
              have hbne : b.1 ≠ B5 := fun h => hB' (by subst h; exact hcb.symm)
              exact hlin b.1 (mem_filter.mp b.2).1 B5 (mem_filter.mp hB5).1 hbne) 1
            _ ≤ 3 := by simp; omega
      have h1 := hlin B5 (mem_filter.mp hB5).1 bx (mem_filter.mp hbx).1 hb_ne.symm
      have hc1 := card_sdiff_add_card_inter B5 bx
      have hc2 := card_sdiff_add_card_inter (B5 \ bx) (supp3 L c3 c)
      have hi : ((B5 \ bx) ∩ supp3 L c3 c).card ≤ (supp3 L c3 c ∩ B5).card :=
        card_le_card fun x hx => mem_inter.mpr
          ⟨(mem_inter.mp hx).2, (mem_sdiff.mp (mem_inter.mp hx).1).1⟩
      omega
    by_cases hcuv : cu = cv
    · have h3_ge : 3 ≤ (C4.erase cu).card := by
        by_cases h : cu ∈ C4
        · rw [card_erase_of_mem h, hC4c]
        · rw [erase_eq_of_notMem h, hC4c]; omega
      obtain ⟨S3, hS3sub, hS3c⟩ := exists_subset_card_eq h3_ge
      obtain ⟨ca, cb, cc, hab, hac, hbc, hS3eq⟩ := Finset.card_eq_three.mp hS3c
      have mem_S3 : ∀ c ∈ ({ca, cb, cc} : Finset (Fin 6)), c ≠ c₁ ∧ c ≠ cB ∧ c ≠ cu ∧ c ≠ cv := fun c hc => by
        have hc' := hS3sub (hS3eq ▸ hc)
        have h1 := (mem_erase.mp hc').2
        refine ⟨(mem_erase.mp h1).1, (mem_erase.mp (mem_of_mem_erase h1)).1,
          (mem_erase.mp hc').1, hcuv ▸ (mem_erase.mp hc').1⟩
      have ha_p := mem_S3 ca (by simp)
      have hb_p := mem_S3 cb (by simp)
      have hc_p := mem_S3 cc (by simp)
      have hfb := pick_free_2 cb hb_p.2.1 hb_p.2.2.1 hb_p.2.2.2
      have hfa := pick_free_2 ca ha_p.2.1 ha_p.2.2.1 ha_p.2.2.2
      have hfc := pick_free_2 cc hc_p.2.1 hc_p.2.2.1 hc_p.2.2.2
      obtain ⟨wb, hwb⟩ := card_pos.mp (by omega : 0 < ((B5 \ bu) \ supp3 L c3 cb).card)
      obtain ⟨wc, hwc⟩ := card_pos.mp (by
        by_cases h : wb ∈ (B5 \ bv) \ supp3 L c3 cb
        · rw [card_erase_of_mem h]; omega
        · rw [erase_eq_of_notMem h]; omega : 0 < (((B5 \ bv) \ supp3 L c3 cb).erase wb).card)
      have hwc_ne_wb : wc ≠ wb := (mem_erase.mp hwc).1
      have hwc_in := (mem_erase.mp hwc).2
      obtain ⟨wa, hwa⟩ := card_pos.mp (by
        by_cases h : wb ∈ (B5 \ bu) \ supp3 L c3 ca
        · rw [card_erase_of_mem h]; omega
        · rw [erase_eq_of_notMem h]; omega : 0 < (((B5 \ bu) \ supp3 L c3 ca).erase wb).card)
      have hwa_ne_wb : wa ≠ wb := (mem_erase.mp hwa).1
      have hwa_in := (mem_erase.mp hwa).2
      obtain ⟨wd, hwd⟩ := card_pos.mp (by
        by_cases h : wc ∈ (B5 \ bv) \ supp3 L c3 cc
        · rw [card_erase_of_mem h]; omega
        · rw [erase_eq_of_notMem h]; omega : 0 < (((B5 \ bv) \ supp3 L c3 cc).erase wc).card)
      have hwd_ne_wc : wd ≠ wc := (mem_erase.mp hwd).1
      have hwd_in := (mem_erase.mp hwd).2
      exact build5 ca cb cb cc wa wb wc wd ha_p.1 hb_p.1 hb_p.1 hc_p.1 hab hbc
        hab hac hbc (fun _ => hwc_ne_wb.symm)
        ha_p.2.2.1 hb_p.2.2.1 hb_p.2.2.2 hc_p.2.2.2
        (mem_sdiff.mp hwa_in).1 (mem_sdiff.mp hwb).1 (mem_sdiff.mp hwc_in).1 (mem_sdiff.mp hwd_in).1
        hwa_ne_wb hwd_ne_wc.symm
        (mem_sdiff.mp hwa_in).2 (mem_sdiff.mp hwb).2 (mem_sdiff.mp hwc_in).2 (mem_sdiff.mp hwd_in).2
    ·
      by_cases hcuB : cu = cB
      · have hcvB : cv ≠ cB := fun h => hcuv (hcuB.trans h.symm)
        have hcvC4 : cv ∈ C4 := mem_erase.mpr ⟨hc₁_v.symm, mem_erase.mpr ⟨hcvB, mem_univ _⟩⟩
        have h3c : (C4.erase cv).card = 3 := by rw [card_erase_of_mem hcvC4, hC4c]
        obtain ⟨c2, c3', c4', hc23, hc24, hc34, hS3eq⟩ := Finset.card_eq_three.mp h3c
        have mem_S3 : ∀ c ∈ ({c2, c3', c4'} : Finset (Fin 6)), c ≠ c₁ ∧ c ≠ cB ∧ c ≠ cu ∧ c ≠ cv := fun c hc => by
          have hc' : c ∈ C4.erase cv := hS3eq ▸ hc
          have h1 := (mem_erase.mp hc').2
          have hB' := (mem_erase.mp (mem_of_mem_erase h1)).1
          exact ⟨(mem_erase.mp h1).1, hB', hcuB.symm ▸ hB', (mem_erase.mp hc').1⟩
        have h2p := mem_S3 c2 (by simp)
        have h3p := mem_S3 c3' (by simp)
        have h4p := mem_S3 c4' (by simp)
        have hf_cv := pick_free_1 bu hbuL3 hbu_ne_B5 cv hcvB hcuv (Or.inl rfl)
        have hf_c2 := pick_free_2 c2 h2p.2.1 h2p.2.2.1 h2p.2.2.2
        have hf_c3 := pick_free_2 c3' h3p.2.1 h3p.2.2.1 h3p.2.2.2
        have hf_c4 := pick_free_2 c4' h4p.2.1 h4p.2.2.1 h4p.2.2.2
        obtain ⟨wa, hwa⟩ := card_pos.mp (by omega : 0 < ((B5 \ bu) \ supp3 L c3 cv).card)
        obtain ⟨wb, hwb⟩ := card_pos.mp (by
          by_cases h : wa ∈ (B5 \ bu) \ supp3 L c3 c2
          · rw [card_erase_of_mem h]; omega
          · rw [erase_eq_of_notMem h]; omega : 0 < (((B5 \ bu) \ supp3 L c3 c2).erase wa).card)
        obtain ⟨wc, hwc⟩ := card_pos.mp (by omega : 0 < ((B5 \ bv) \ supp3 L c3 c3').card)
        obtain ⟨wd, hwd⟩ := card_pos.mp (by
          by_cases h : wc ∈ (B5 \ bv) \ supp3 L c3 c4'
          · rw [card_erase_of_mem h]; omega
          · rw [erase_eq_of_notMem h]; omega : 0 < (((B5 \ bv) \ supp3 L c3 c4').erase wc).card)
        exact build5 cv c2 c3' c4' wa wb wc wd hc₁_v.symm h2p.1 h3p.1 h4p.1 h2p.2.2.2.symm hc34
          h3p.2.2.2.symm h4p.2.2.2.symm hc24 (fun h => absurd h hc23)
          (Ne.symm hcuv) h2p.2.2.1 h3p.2.2.2 h4p.2.2.2
          (mem_sdiff.mp hwa).1 (mem_sdiff.mp (mem_erase.mp hwb).2).1
          (mem_sdiff.mp hwc).1 (mem_sdiff.mp (mem_erase.mp hwd).2).1
          (mem_erase.mp hwb).1.symm (mem_erase.mp hwd).1.symm
          (mem_sdiff.mp hwa).2 (mem_sdiff.mp (mem_erase.mp hwb).2).2
          (mem_sdiff.mp hwc).2 (mem_sdiff.mp (mem_erase.mp hwd).2).2
      · by_cases hcvB : cv = cB
        · have hcuC4 : cu ∈ C4 := mem_erase.mpr ⟨hc₁_u.symm, mem_erase.mpr ⟨hcuB, mem_univ _⟩⟩
          have h3c : (C4.erase cu).card = 3 := by rw [card_erase_of_mem hcuC4, hC4c]
          obtain ⟨c2, c3', c4', hc23, hc24, hc34, hS3eq⟩ := Finset.card_eq_three.mp h3c
          have mem_S3 : ∀ c ∈ ({c2, c3', c4'} : Finset (Fin 6)), c ≠ c₁ ∧ c ≠ cB ∧ c ≠ cu ∧ c ≠ cv := fun c hc => by
            have hc' : c ∈ C4.erase cu := hS3eq ▸ hc
            have h1 := (mem_erase.mp hc').2
            have hB' := (mem_erase.mp (mem_of_mem_erase h1)).1
            exact ⟨(mem_erase.mp h1).1, hB', (mem_erase.mp hc').1, hcvB.symm ▸ hB'⟩
          have h2p := mem_S3 c2 (by simp)
          have h3p := mem_S3 c3' (by simp)
          have h4p := mem_S3 c4' (by simp)
          have hf_cu := pick_free_1 bv hbvL3 hbv_ne_B5 cu hcuB hcuv (Or.inr rfl)
          have hf_c2 := pick_free_2 c2 h2p.2.1 h2p.2.2.1 h2p.2.2.2
          have hf_c3 := pick_free_2 c3' h3p.2.1 h3p.2.2.1 h3p.2.2.2
          have hf_c4 := pick_free_2 c4' h4p.2.1 h4p.2.2.1 h4p.2.2.2
          obtain ⟨wa, hwa⟩ := card_pos.mp (by omega : 0 < ((B5 \ bu) \ supp3 L c3 c3').card)
          obtain ⟨wb, hwb⟩ := card_pos.mp (by
            by_cases h : wa ∈ (B5 \ bu) \ supp3 L c3 c4'
            · rw [card_erase_of_mem h]; omega
            · rw [erase_eq_of_notMem h]; omega : 0 < (((B5 \ bu) \ supp3 L c3 c4').erase wa).card)
          obtain ⟨wc, hwc⟩ := card_pos.mp (by omega : 0 < ((B5 \ bv) \ supp3 L c3 cu).card)
          obtain ⟨wd, hwd⟩ := card_pos.mp (by
            by_cases h : wc ∈ (B5 \ bv) \ supp3 L c3 c2
            · rw [card_erase_of_mem h]; omega
            · rw [erase_eq_of_notMem h]; omega : 0 < (((B5 \ bv) \ supp3 L c3 c2).erase wc).card)
          exact build5 c3' c4' cu c2 wa wb wc wd h3p.1 h4p.1 hc₁_u.symm h2p.1 hc34 h2p.2.2.1.symm
            h3p.2.2.1 hc23.symm hc24.symm (fun h => absurd h h4p.2.2.1)
            h3p.2.2.1 h4p.2.2.1 hcuv h2p.2.2.2
            (mem_sdiff.mp hwa).1 (mem_sdiff.mp (mem_erase.mp hwb).2).1
            (mem_sdiff.mp hwc).1 (mem_sdiff.mp (mem_erase.mp hwd).2).1
            (mem_erase.mp hwb).1.symm (mem_erase.mp hwd).1.symm
            (mem_sdiff.mp hwa).2 (mem_sdiff.mp (mem_erase.mp hwb).2).2
            (mem_sdiff.mp hwc).2 (mem_sdiff.mp (mem_erase.mp hwd).2).2
        ·
          have hcuC4 : cu ∈ C4 := mem_erase.mpr ⟨hc₁_u.symm, mem_erase.mpr ⟨hcuB, mem_univ _⟩⟩
          have hcvC4 : cv ∈ C4.erase cu := mem_erase.mpr ⟨Ne.symm hcuv, mem_erase.mpr ⟨hc₁_v.symm, mem_erase.mpr ⟨hcvB, mem_univ _⟩⟩⟩
          have h2c : ((C4.erase cu).erase cv).card = 2 := by
            rw [card_erase_of_mem hcvC4, card_erase_of_mem hcuC4, hC4c]
          obtain ⟨c2, c3', hc23, hS2eq⟩ := card_eq_two.mp h2c
          have mem_S2 : ∀ c ∈ ({c2, c3'} : Finset (Fin 6)), c ≠ c₁ ∧ c ≠ cB ∧ c ≠ cu ∧ c ≠ cv := fun c hc => by
            have hc' : c ∈ (C4.erase cu).erase cv := hS2eq ▸ hc
            have h1 := (mem_erase.mp hc').2
            have h2 := (mem_erase.mp h1).2
            exact ⟨(mem_erase.mp h2).1, (mem_erase.mp (mem_of_mem_erase h2)).1,
              (mem_erase.mp h1).1, (mem_erase.mp hc').1⟩
          have h2p := mem_S2 c2 (by simp)
          have h3p := mem_S2 c3' (by simp)
          have hf_cv := pick_free_1 bu hbuL3 hbu_ne_B5 cv hcvB hcuv (Or.inl rfl)
          have hf_cu := pick_free_1 bv hbvL3 hbv_ne_B5 cu hcuB hcuv (Or.inr rfl)
          have hf_c2 := pick_free_2 c2 h2p.2.1 h2p.2.2.1 h2p.2.2.2
          have hf_c3 := pick_free_2 c3' h3p.2.1 h3p.2.2.1 h3p.2.2.2
          obtain ⟨wa, hwa⟩ := card_pos.mp (by omega : 0 < ((B5 \ bu) \ supp3 L c3 cv).card)
          obtain ⟨wb, hwb⟩ := card_pos.mp (by
            by_cases h : wa ∈ (B5 \ bu) \ supp3 L c3 c2
            · rw [card_erase_of_mem h]; omega
            · rw [erase_eq_of_notMem h]; omega : 0 < (((B5 \ bu) \ supp3 L c3 c2).erase wa).card)
          obtain ⟨wc, hwc⟩ := card_pos.mp (by omega : 0 < ((B5 \ bv) \ supp3 L c3 cu).card)
          obtain ⟨wd, hwd⟩ := card_pos.mp (by
            by_cases h : wc ∈ (B5 \ bv) \ supp3 L c3 c3'
            · rw [card_erase_of_mem h]; omega
            · rw [erase_eq_of_notMem h]; omega : 0 < (((B5 \ bv) \ supp3 L c3 c3').erase wc).card)
          exact build5 cv c2 cu c3' wa wb wc wd hc₁_v.symm h2p.1 hc₁_u.symm h3p.1
            h2p.2.2.2.symm h3p.2.2.1.symm (Ne.symm hcuv) h3p.2.2.2.symm hc23
            (fun h => absurd h h2p.2.2.1) (Ne.symm hcuv) h2p.2.2.1 hcuv h3p.2.2.2
            (mem_sdiff.mp hwa).1 (mem_sdiff.mp (mem_erase.mp hwb).2).1
            (mem_sdiff.mp hwc).1 (mem_sdiff.mp (mem_erase.mp hwd).2).1
            (mem_erase.mp hwb).1.symm (mem_erase.mp hwd).1.symm
            (mem_sdiff.mp hwa).2 (mem_sdiff.mp (mem_erase.mp hwb).2).2
            (mem_sdiff.mp hwc).2 (mem_sdiff.mp (mem_erase.mp hwd).2).2

private lemma n5_eq_1_exists_valid89 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn51 : (L.filter fun b => b.card = 5).card = 1)
    (hL35 : L.card ≤ 35)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    (hnocol5 : ¬ ∃ c5 : ↑(L3 L) → Fin 5,
      ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c5 A ≠ c5 B)
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ N : Fin 6 → Blocks, Valid89Match L c3 N := by
  obtain ⟨B5, hB5_in⟩ := card_eq_one.mp hn51
  have hB5f : B5 ∈ L.filter fun b => b.card = 5 := hB5_in ▸ mem_singleton_self _
  have hB5c : B5.card = 5 := (mem_filter.mp hB5f).2
  have hB5 : B5 ∈ L3 L := mem_filter.mpr ⟨(mem_filter.mp hB5f).1, by omega⟩
  let V89 := Finset.univ.filter fun v : Fin 12 => 8 ≤ deg2 L v
  have hV89_le : V89.card ≤ 2 := V89_card_le_two L hsize hlin hcov hle5 hn51 hL35 hsupp hB5 hB5c
  have hV89_cases : V89.card = 0 ∨ V89.card = 1 ∨ V89.card = 2 := by omega
  rcases hV89_cases with h0 | h1 | h2
  · refine ⟨fun _ => ∅, ⟨⟨by simp, by simp, by simp⟩, fun v hv8 => ?_⟩⟩
    exfalso; have : v ∈ V89 := mem_filter.mpr ⟨mem_univ _, hv8⟩; rw [card_eq_zero.mp h0] at this; exact notMem_empty _ this
  · exact valid89_card1 L hsize hlin hcov hsupp hnocol5 c3 hc3 hB5 hB5c h1
  · exact valid89_card2 L hsize hlin hcov hsupp c3 hc3 hB5 hB5c h2

/-! ## Case n_5 = 1: Stage 2 (`Valid6Match`) -/

private lemma valid6_hcB_arith (p₁ p₂ m₁ n9o n7o LHS : ℕ)
    (hp1 : p₁ ≤ 1) (hp2 : p₂ ≤ 1) (hm1 : m₁ ≤ 1)
    (h1 : LHS ≤ (5 - p₁ - p₂) + 3 * min (5 - p₁ - p₂) ((6 - n9o) / 2) + 4 * (2 + p₁ + p₂ - m₁))
    (h2 : LHS ≤ (5 - p₁ - p₂) + 3 * (2 + p₁ + p₂ - m₁) + (2 + p₁ + p₂ - m₁).choose 2 + m₁ +
      (n7o + 4 * (4 - p₁ - p₂ - n9o - n7o)))
    (h3 : 4 * (7 - m₁) ≤ LHS + (3 * n9o + n7o))
    (h4 : 2 * (m₁ + n9o) + n7o ≤ 4)
    (h5 : m₁ + n9o + n7o ≤ 3)
    (h6 : m₁ = 1 → 1 ≤ n9o + n7o)
    (h7 : p₁ + p₂ + n9o + n7o ≤ 4)
    (h8 : 1 ≤ m₁ + n9o + n7o) :
    p₁ = 1 ∧ p₂ = 1 ∧ m₁ = 0 ∧ n9o = 1 ∧ n7o = 0 := by
  rcases (by omega : 2 + p₁ + p₂ - m₁ = 1 ∨ 2 + p₁ + p₂ - m₁ = 2 ∨
      2 + p₁ + p₂ - m₁ = 3 ∨ 2 + p₁ + p₂ - m₁ = 4) with hk | hk | hk | hk
  · have hck : (2 + p₁ + p₂ - m₁).choose 2 = 0 := by rw [hk]; decide
    rw [hck] at h2; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · have hck : (2 + p₁ + p₂ - m₁).choose 2 = 1 := by rw [hk]; decide
    rw [hck] at h2; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · have hck : (2 + p₁ + p₂ - m₁).choose 2 = 3 := by rw [hk]; decide
    rw [hck] at h2; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · have hck : (2 + p₁ + p₂ - m₁).choose 2 = 6 := by rw [hk]; decide
    rw [hck] at h2; refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma valid6_not_hcB_arith (p₁ p₂ m₁ n9o n7o LHS : ℕ)
    (hp1 : p₁ ≤ 1) (hp2 : p₂ ≤ 1) (hm1 : m₁ ≤ 1)
    (h1 : LHS ≤ 4 * min (5 - p₁ - p₂) ((6 - n9o) / 2) + 4 * (2 + p₁ + p₂ - m₁))
    (h2 : LHS ≤ 4 * (2 + p₁ + p₂ - m₁) + (2 + p₁ + p₂ - m₁).choose 2 + m₁ +
      (n7o + 4 * (4 - p₁ - p₂ - n9o - n7o)))
    (h3 : 2 * LHS ≤ 12 * (2 + p₁ + p₂ - m₁) + m₁ +
      min (n7o + 4 * (4 - p₁ - p₂ - n9o - n7o)) (4 * (4 - p₁ - p₂ - n9o)))
    (h4 : m₁ = 0 → p₁ + p₂ + n9o = 4 → LHS ≤ 3 * (2 + p₁ + p₂ - m₁).choose 2)
    (h5 : 4 * (7 - m₁) ≤ LHS + (3 * n9o + n7o))
    (h6 : 2 * (m₁ + n9o) + n7o ≤ 4)
    (h7 : m₁ + n9o + n7o ≤ 3)
    (h8 : m₁ = 1 → 1 ≤ n9o + n7o)
    (h9 : p₁ + p₂ + n9o + n7o ≤ 4)
    (h10 : 1 ≤ m₁ + n9o + n7o) : False := by
  rcases (by omega : 2 + p₁ + p₂ - m₁ = 1 ∨ 2 + p₁ + p₂ - m₁ = 2 ∨
      2 + p₁ + p₂ - m₁ = 3 ∨ 2 + p₁ + p₂ - m₁ = 4) with hk | hk | hk | hk
  · have hck : (2 + p₁ + p₂ - m₁).choose 2 = 0 := by rw [hk]; decide
    rw [hck] at h2 h4; omega
  · have hck : (2 + p₁ + p₂ - m₁).choose 2 = 1 := by rw [hk]; decide
    rw [hck] at h2 h4; omega
  · have hck : (2 + p₁ + p₂ - m₁).choose 2 = 3 := by rw [hk]; decide
    rw [hck] at h2 h4; omega
  · have hck : (2 + p₁ + p₂ - m₁).choose 2 = 6 := by rw [hk]; decide
    rw [hck] at h2 h4; omega

private lemma valid6_mem_B5 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL3le : (L3 L).card ≤ 15)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N : Fin 6 → Blocks) (hV89 : Valid89Match L c3 N)
    (u : Fin 12) (hu7 : deg2 L u = 7)
    (B5 : Block) (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5)
    (hle4 : ∀ b ∈ L3 L, b ≠ B5 → b.card ≤ 4)
    (hV7p : (Finset.univ.filter fun v => 7 ≤ deg2 L v).card ≤ 4 ∧
      2 * (Finset.univ.filter fun v => deg2 L v = 9).card +
        (Finset.univ.filter fun v => deg2 L v = 8).card +
        (Finset.univ.filter fun v => deg2 L v = 7).card ≤ 5)
    (hGu_bad : ∀ v : Fin 12, ({u, v} : Block) ∈ L2 L →
      ((Finset.univ : Finset (Fin 6)) \ blockColors L c3 u) ⊆ badColors L c3 N v)
    (h_repl : ∀ (v m : Fin 12) (c : Fin 6), ({u, v} : Block) ∈ L2 L →
      c ∈ ((Finset.univ : Finset (Fin 6)) \ blockColors L c3 u) → ({v, m} : Block) ∈ N c →
      6 ≤ remDeg L N m ∧ m ∈ (Finset.univ.filter fun w : Fin 12 => 7 ≤ deg2 L w).erase u ∧
      (matchedColors N m).card ≤ deg2 L m - 6)
    (hm_L2_V9 : ∀ m : Fin 12, ({u, m} : Block) ∈ L2 L →
      (∃ v c, ({u, v} : Block) ∈ L2 L ∧
        c ∈ ((Finset.univ : Finset (Fin 6)) \ blockColors L c3 u) ∧ ({v, m} : Block) ∈ N c) →
      deg2 L m = 9)
    (huB5 : u ∈ B5) : False := by
  let Gu := (Finset.univ : Finset (Fin 6)) \ blockColors L c3 u
  let cB : Fin 6 := c3 ⟨B5, hB5⟩
  let W7p := Finset.univ.filter fun w : Fin 12 => 7 ≤ deg2 L w
  have huW7p : u ∈ W7p := mem_filter.mpr ⟨mem_univ _, by omega⟩
  obtain ⟨hd1, huniqB5⟩ := d3_eq_1_of_deg2_eq_7_mem_B5 L hsize hlin hcov hsupp hB5 hB5c huB5 hu7
  have hGu5 : Gu.card = 5 := by
    have hsub : blockColors L c3 u ⊆ Finset.univ := Finset.subset_univ _
    rw [card_sdiff_of_subset hsub, card_fin, blockColors_card L c3 hc3 u, hd1]
  let U := Finset.univ \ B5
  have hU7 : U.card = 7 := by
    have hc := card_sdiff_add_card_inter (Finset.univ : Block) B5
    simp only [univ_inter, card_fin] at hc
    change U.card + B5.card = 12 at hc
    omega
  have hL2_U : ∀ v ∈ U, ({u, v} : Block) ∈ L2 L := fun v hv => by
    have huv : u ≠ v := fun h => (mem_sdiff.mp hv).2 (h ▸ huB5)
    rcases pair_L2_or_L3 L hsize hlin hcov huv with hL2 | ⟨b, hbL3, hub, hvb⟩
    · exact hL2
    · exfalso; exact (mem_sdiff.mp hv).2 ((huniqB5 b hbL3 hub) ▸ hvb)
  have hm_not_U : ∀ v m : Fin 12, ∀ c : Fin 6, v ∈ U → c ∈ Gu → ({v, m} : Block) ∈ N c →
      m ∈ (W7p ∩ B5).erase u := by
    intro v m c hvU hcGu hvm_in
    have hm_spec := h_repl v m c (hL2_U v hvU) hcGu hvm_in
    have hm_notU : m ∉ U := by
      intro hmU
      have hm9 := hm_L2_V9 m (hL2_U m hmU) ⟨v, c, hL2_U v hvU, hcGu, hvm_in⟩
      have hbad5 : 5 ≤ (badColors L c3 N m).card := hGu5 ▸ card_le_card (hGu_bad m (hL2_U m hmU))
      have hbc := badColors_card L hV89.1 hc3 m
      have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov m
      have hs2 := sdeg_ge_two_mul_d3 L m
      have := hm_spec.2.2
      omega
    have hmB5 : m ∈ B5 := by by_contra h; exact hm_notU (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    exact mem_erase.mpr ⟨(mem_erase.mp hm_spec.2.1).1,
      mem_inter.mpr ⟨(mem_erase.mp hm_spec.2.1).2, hmB5⟩⟩
  let E_U := (Finset.univ.biUnion N).filter fun e => ∃ c ∈ Gu, e ∈ N c ∧ (e ∩ U).Nonempty
  have hEU_le3 : E_U.card ≤ 3 := by
    have hinj : E_U.card ≤ ((W7p ∩ B5).erase u).card := by
      refine card_le_card_of_injOn (fun e =>
        if h : ∃ m ∈ (W7p ∩ B5).erase u, m ∈ e then Classical.choose h else u) ?_ ?_
      · intro e he
        rcases mem_filter.mp he with ⟨_, c, hcGu, heNc, ⟨v, hv⟩⟩
        rcases mem_inter.mp hv with ⟨hve, hvU⟩
        have he2 : e.card = 2 := (mem_filter.mp (hV89.1.2.2 c e heNc).1).2
        obtain ⟨m, hme, hmv⟩ := exists_mem_ne (by omega : 1 < e.card) v
        have he_eq : ({v, m} : Block) = e := eq_of_subset_of_card_le
          (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [card_pair hmv.symm, he2])
        have hm_mem := hm_not_U v m c hvU hcGu (he_eq ▸ heNc)
        have ex : ∃ x ∈ (W7p ∩ B5).erase u, x ∈ e := ⟨m, hm_mem, hme⟩
        dsimp only; rw [dif_pos ex]; exact (Classical.choose_spec ex).1
      · intro e₁ he₁ e₂ he₂ heq
        by_contra h12
        have get_ex : ∀ e ∈ E_U, ∃ m ∈ (W7p ∩ B5).erase u, m ∈ e := fun e he => by
          rcases mem_filter.mp he with ⟨_, c, hcGu, heNc, ⟨v, hv⟩⟩
          rcases mem_inter.mp hv with ⟨hve, hvU⟩
          have he2 : e.card = 2 := (mem_filter.mp (hV89.1.2.2 c e heNc).1).2
          obtain ⟨m, hme, hmv⟩ := exists_mem_ne (by omega : 1 < e.card) v
          have he_eq : ({v, m} : Block) = e := eq_of_subset_of_card_le
            (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
            (by rw [card_pair hmv.symm, he2])
          exact ⟨m, hm_not_U v m c hvU hcGu (he_eq ▸ heNc), hme⟩
        have ex1 := get_ex e₁ he₁
        have ex2 := get_ex e₂ he₂
        dsimp only at heq
        rw [dif_pos ex1, dif_pos ex2] at heq
        let m := Classical.choose ex1
        have hm1 : m ∈ e₁ := (Classical.choose_spec ex1).2
        have hm2 : m ∈ e₂ := by change Classical.choose ex1 ∈ e₂; rw [heq]; exact (Classical.choose_spec ex2).2
        have hm_in : m ∈ (W7p ∩ B5).erase u := (Classical.choose_spec ex1).1
        have hmB5 : m ∈ B5 := (mem_inter.mp (mem_of_mem_erase hm_in)).2
        have hm7 : deg2 L m ≤ 7 := (mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c hmB5).1
        rcases mem_filter.mp he₁ with ⟨_, c₁, hc1Gu, he1Nc1, ⟨v₁, hv1⟩⟩
        rcases mem_inter.mp hv1 with ⟨hv1e1, hv1U⟩
        rcases mem_filter.mp he₂ with ⟨_, c₂, hc2Gu, he2Nc2, _⟩
        have hc12 : c₁ ≠ c₂ := by
          rintro rfl
          exact disjoint_left.mp (hV89.1.1 c₁ e₁ e₂ he1Nc1 he2Nc2 h12) hm1 hm2
        have hm_c1 : c₁ ∈ matchedColors N m := mem_filter.mpr ⟨mem_univ _, e₁, he1Nc1, hm1⟩
        have hm_c2 : c₂ ∈ matchedColors N m := mem_filter.mpr ⟨mem_univ _, e₂, he2Nc2, hm2⟩
        have hmc2 : 2 ≤ (matchedColors N m).card := by
          refine (le_trans ?_ (card_le_card (insert_subset_iff.mpr ⟨hm_c1, Finset.singleton_subset_iff.mpr hm_c2⟩)))
          rw [card_pair hc12]
        have he12_c := (mem_filter.mp (hV89.1.2.2 c₁ e₁ he1Nc1).1).2
        obtain ⟨v', hv'e1, hv'm⟩ := exists_mem_ne (by omega : 1 < e₁.card) m
        have he1_eq : ({v', m} : Block) = e₁ := eq_of_subset_of_card_le
          (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [card_pair hv'm, he12_c])
        have hv'U : v' ∈ U := by
          have hv1m : v₁ ≠ m := fun h => (mem_sdiff.mp hv1U).2 (h ▸ hmB5)
          have : v₁ ∈ ({v', m} : Block) := he1_eq.symm ▸ hv1e1
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl <;> first | exact hv1U | exact absurd rfl hv1m
        have hm6 := (h_repl v' m c₁ (hL2_U v' hv'U) hc1Gu (he1_eq ▸ he1Nc1)).1
        have hrm := remDeg_add_matched L hV89.1 m
        omega
    have hW_sub : (W7p ∩ B5).erase u ⊆ W7p.erase u := fun x hx =>
      mem_erase.mpr ⟨(mem_erase.mp hx).1, (mem_inter.mp (mem_of_mem_erase hx)).1⟩
    have hcard_er : (W7p.erase u).card ≤ 3 := by
      rw [card_erase_of_mem huW7p]; exact Nat.sub_le_sub_right hV7p.1 1
    exact hinj.trans ((card_le_card hW_sub).trans hcard_er)
  have hsum_v : ∀ v ∈ U, 5 ≤ d3 L v + (E_U.filter fun e => v ∈ e).card := by
    intro v hvU
    have hGu_sub := hGu_bad v (hL2_U v hvU)
    have h5 := hGu5 ▸ card_le_card hGu_sub
    have hsub_u : badColors L c3 N v ∩ Gu ⊆ (blockColors L c3 v) ∪
        ((E_U.filter fun e => v ∈ e).attach.image fun e =>
          if h : ∃ c ∈ Gu, e.1 ∈ N c then Classical.choose h else cB) := by
      intro c hc
      have hcGu := (mem_inter.mp hc).2
      have hcb := (mem_inter.mp hc).1
      rcases mem_union.mp hcb with hbc | hmc
      · exact mem_union_left _ hbc
      · refine mem_union_right _ ?_
        obtain ⟨e, heNc, hve⟩ := (mem_filter.mp hmc).2
        have heEU : e ∈ E_U := mem_filter.mpr
          ⟨mem_biUnion.mpr ⟨c, mem_univ _, heNc⟩, c, hcGu, heNc, ⟨v, mem_inter.mpr ⟨hve, hvU⟩⟩⟩
        have ex : ∃ c' ∈ Gu, e ∈ N c' := ⟨c, hcGu, heNc⟩
        refine mem_image.mpr ⟨⟨e, mem_filter.mpr ⟨heEU, hve⟩⟩, mem_attach _ _, ?_⟩
        rw [dif_pos ex]
        have h1 := (Classical.choose_spec ex).2
        by_contra hne
        exact disjoint_left.mp (hV89.1.2.1 _ _ hne) h1 heNc
    have hle_tot := (card_le_card hsub_u).trans (card_union_le _ _)
    have hle_im : ((E_U.filter fun e => v ∈ e).attach.image fun e =>
        if h : ∃ c ∈ Gu, e.1 ∈ N c then Classical.choose h else cB).card ≤ (E_U.filter fun e => v ∈ e).card :=
      Finset.card_image_le.trans (by rw [Finset.card_attach])
    rw [blockColors_card L c3 hc3 v] at hle_tot
    have hleft : badColors L c3 N v ∩ Gu = Gu := inter_eq_right.mpr hGu_sub
    rw [hleft, hGu5] at hle_tot
    omega
  have hsum_d3 : ∑ v ∈ U, d3 L v ≤ 31 := by
    let L3' := (L3 L).erase B5
    have hL3'14 : L3'.card ≤ 14 := by rw [card_erase_of_mem hB5]; omega
    have hsum_eq : ∑ v ∈ U, d3 L v = ∑ b ∈ L3', (b ∩ U).card := by
      have step : ∀ v ∈ U, d3 L v = ∑ b ∈ L3', (if v ∈ b then 1 else 0) := fun v hvU => by
        unfold d3
        have hB5not : B5 ∉ (L3 L).filter fun b => v ∈ b := fun h =>
          (mem_sdiff.mp hvU).2 (mem_filter.mp h).2
        have hfeq : (L3 L).filter (fun b => v ∈ b) = L3'.filter (fun b => v ∈ b) := by
          ext b; simp only [L3', mem_filter, mem_erase]
          exact ⟨fun ⟨hb, hvb⟩ => ⟨⟨fun h => hB5not (mem_filter.mpr ⟨h ▸ hb, h ▸ hvb⟩), hb⟩, hvb⟩,
            fun ⟨⟨_, hb⟩, hvb⟩ => ⟨hb, hvb⟩⟩
        rw [hfeq, card_eq_sum_ones, ← sum_filter]
      rw [sum_congr rfl step, sum_comm]
      refine sum_congr rfl fun b _ => by
        rw [← sum_filter, card_eq_sum_ones]
        congr 1; ext v; simp only [mem_filter, mem_inter, U]; tauto
    have hpt : ∀ b ∈ L3', 2 * (b ∩ U).card ≤ 3 + (b ∩ U).card.choose 2 := fun b hb => by
      rcases mem_erase.mp hb with ⟨hbne, hbL3⟩
      have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
      have hb4 : b.card ≤ 4 := hle4 b hbL3 hbne
      have h1 : (b ∩ B5).card ≤ 1 := hlin b (mem_filter.mp hbL3).1 B5 (mem_filter.mp hB5).1 hbne
      have hUeq : b ∩ U = b \ B5 := by ext x; simp only [U, mem_inter, mem_sdiff, mem_univ, true_and]
      have hc := card_sdiff_add_card_inter b B5
      rw [← hUeq] at hc
      have hge2 : 2 ≤ (b ∩ U).card := by omega
      have hle4' : (b ∩ U).card ≤ 4 := by omega
      interval_cases hcu : (b ∩ U).card <;> decide
    have hlin3 : ∀ A ∈ L3 L, ∀ B ∈ L3 L, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB hAB =>
      hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hAB
    have hU21 := sum_choose_two_inter_le_subset (L3 L) hlin3 U
    have hU21' : ∑ b ∈ L3', (b ∩ U).card.choose 2 ≤ 21 := by
      have hsub : ∑ b ∈ L3', (b ∩ U).card.choose 2 ≤ ∑ b ∈ L3 L, (b ∩ U).card.choose 2 :=
        Finset.sum_le_sum_of_subset (erase_subset _ _)
      have hch : U.card.choose 2 = 21 := by rw [hU7]; decide
      omega
    have h2sum : 2 * ∑ b ∈ L3', (b ∩ U).card ≤ 3 * L3'.card + ∑ b ∈ L3', (b ∩ U).card.choose 2 := by
      calc 2 * ∑ b ∈ L3', (b ∩ U).card = ∑ b ∈ L3', (2 * (b ∩ U).card) := mul_sum _ _ _
        _ ≤ ∑ b ∈ L3', (3 + (b ∩ U).card.choose 2) := sum_le_sum hpt
        _ = 3 * L3'.card + ∑ b ∈ L3', (b ∩ U).card.choose 2 := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm L3'.card 3]
    omega
  have hsum_EU : ∑ v ∈ U, (E_U.filter fun e => v ∈ e).card ≤ E_U.card := by
    have step : ∀ v ∈ U, (E_U.filter fun e => v ∈ e).card = ∑ e ∈ E_U, (if v ∈ e then 1 else 0) := fun v _ => by
      rw [card_eq_sum_ones, ← sum_filter, sum_filter]
    rw [sum_congr rfl step, sum_comm]
    calc ∑ e ∈ E_U, ∑ v ∈ U, (if v ∈ e then 1 else 0)
        = ∑ e ∈ E_U, (e ∩ U).card := sum_congr rfl fun e _ => by
          rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [mem_inter, and_comm]
      _ ≤ ∑ _e ∈ E_U, 1 := sum_le_sum fun e he => by
          by_contra hgt
          have h2 : 2 ≤ (e ∩ U).card := by omega
          rcases mem_filter.mp he with ⟨_, c, hcGu, heNc, _⟩
          have he2 : e.card = 2 := (mem_filter.mp (hV89.1.2.2 c e heNc).1).2
          have he_inter : e ∩ U = e := eq_of_subset_of_card_le inter_subset_left (by omega)
          have he_subU : e ⊆ U := he_inter ▸ inter_subset_right
          obtain ⟨v, hve⟩ := card_pos.mp (by omega : 0 < e.card)
          obtain ⟨m, hme, hvm⟩ := exists_mem_ne (by omega : 1 < e.card) v
          have he_eq : ({v, m} : Block) = e := eq_of_subset_of_card_le
            (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
            (by rw [card_pair hvm.symm, he2])
          have hmB5 : m ∈ (W7p ∩ B5).erase u := hm_not_U v m c (he_subU hve) hcGu (he_eq ▸ heNc)
          have hmB5' := (mem_inter.mp (mem_of_mem_erase hmB5)).2
          exact (mem_sdiff.mp (he_subU hme)).2 hmB5'
      _ = E_U.card := by simp
  have h35 : 35 ≤ ∑ v ∈ U, (d3 L v + (E_U.filter fun e => v ∈ e).card) := by
    calc 35 = 5 * U.card := by rw [hU7]
      _ = ∑ _v ∈ U, 5 := by simp [sum_const, mul_comm]
      _ ≤ ∑ v ∈ U, (d3 L v + (E_U.filter fun e => v ∈ e).card) := sum_le_sum hsum_v
  rw [sum_add_distrib] at h35
  omega

set_option maxHeartbeats 4000000 in
private lemma valid6_notB5_W2 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn51 : (L.filter fun b => b.card = 5).card = 1)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N : Fin 6 → Blocks) (hV89 : Valid89Match L c3 N)
    (u : Fin 12) (hu7 : deg2 L u = 7) (hu_m_empty : matchedColors N u = ∅)
    (B5 : Block) (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5)
    (hle4 : ∀ b ∈ L3 L, b ≠ B5 → b.card ≤ 4)
    (hV7p : (Finset.univ.filter fun v => 7 ≤ deg2 L v).card ≤ 4 ∧
      2 * (Finset.univ.filter fun v => deg2 L v = 9).card +
        (Finset.univ.filter fun v => deg2 L v = 8).card +
        (Finset.univ.filter fun v => deg2 L v = 7).card ≤ 5)
    (hGu_bad : ∀ v : Fin 12, ({u, v} : Block) ∈ L2 L →
      ((Finset.univ : Finset (Fin 6)) \ blockColors L c3 u) ⊆ badColors L c3 N v)
    (h_repl : ∀ (v m : Fin 12) (c : Fin 6), ({u, v} : Block) ∈ L2 L →
      c ∈ ((Finset.univ : Finset (Fin 6)) \ blockColors L c3 u) → ({v, m} : Block) ∈ N c →
      6 ≤ remDeg L N m ∧ m ∈ (Finset.univ.filter fun w : Fin 12 => 7 ≤ deg2 L w).erase u ∧
      (matchedColors N m).card ≤ deg2 L m - 6)
    (hm_L2_V9 : ∀ m : Fin 12, ({u, m} : Block) ∈ L2 L →
      (∃ v c, ({u, v} : Block) ∈ L2 L ∧
        c ∈ ((Finset.univ : Finset (Fin 6)) \ blockColors L c3 u) ∧ ({v, m} : Block) ∈ N c) →
      deg2 L m = 9)
    (huB5 : u ∉ B5)
    (b₁ b₂ : Block) (hb1L3 : b₁ ∈ L3 L) (hb2L3 : b₂ ∈ L3 L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 3) (hb2c : b₂.card = 3) (hub1 : u ∈ b₁) (hub2 : u ∈ b₂)
    (hbu_all : ∀ b ∈ L3 L, u ∈ b → b = b₁ ∨ b = b₂)
    (hW1 : (Finset.univ.filter fun w : Fin 12 => 7 ≤ deg2 L w).card ≠ 1) : False := by
  let Gu := (Finset.univ : Finset (Fin 6)) \ blockColors L c3 u
  let cB : Fin 6 := c3 ⟨B5, hB5⟩
  let W7p := Finset.univ.filter fun w : Fin 12 => 7 ≤ deg2 L w
  have huW7p : u ∈ W7p := mem_filter.mpr ⟨mem_univ _, by omega⟩
  let c₁ : Fin 6 := c3 ⟨b₁, hb1L3⟩
  let c₂ : Fin 6 := c3 ⟨b₂, hb2L3⟩
  have hc12 : c₁ ≠ c₂ := hc3 ⟨b₁, hb1L3⟩ ⟨b₂, hb2L3⟩ (fun h => hb12 (congrArg Subtype.val h)) ⟨u, mem_inter.mpr ⟨hub1, hub2⟩⟩
  have hbc_u : blockColors L c3 u = {c₁, c₂} := by
    ext c; simp only [blockColors, mem_image, mem_filter, mem_attach, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨b, hbL3⟩, hub, rfl⟩; rcases hbu_all b hbL3 hub with rfl | rfl <;> simp [c₁, c₂]
    · rintro (rfl | rfl)
      · exact ⟨⟨b₁, hb1L3⟩, hub1, rfl⟩
      · exact ⟨⟨b₂, hb2L3⟩, hub2, rfl⟩
  have hGu4 : Gu.card = 4 := by
    have hc := card_sdiff_add_card_inter (Finset.univ : Finset (Fin 6)) (blockColors L c3 u)
    simp only [univ_inter, card_fin] at hc
    change Gu.card + (blockColors L c3 u).card = 6 at hc
    rw [hbc_u, card_pair hc12] at hc; omega
  let L2u := Finset.univ.filter fun v => ({u, v} : Block) ∈ L2 L
  have hL2u_eq : L2u = Finset.univ \ (b₁ ∪ b₂) := by
    ext v; simp only [L2u, mem_filter, mem_univ, true_and, mem_sdiff, mem_union]
    constructor
    · intro hvL2 hmem; rcases hmem with hv1 | hv2
      · by_cases hvu : v = u
        · subst hvu; have h2 : ({v, v} : Block).card = 2 := (mem_filter.mp hvL2).2; rw [Finset.pair_eq_singleton, card_singleton] at h2; omega
        · exact no_L3_pair_of_L2 L hlin hvL2 b₁ hb1L3 hub1 hv1
      · by_cases hvu : v = u
        · subst hvu; have h2 : ({v, v} : Block).card = 2 := (mem_filter.mp hvL2).2; rw [Finset.pair_eq_singleton, card_singleton] at h2; omega
        · exact no_L3_pair_of_L2 L hlin hvL2 b₂ hb2L3 hub2 hv2
    · intro hnot; have huv : u ≠ v := fun h => hnot (Or.inl (h ▸ hub1))
      rcases pair_L2_or_L3 L hsize hlin hcov huv with hL2 | ⟨b, hbL3, hub, hvb⟩
      · exact hL2
      · exfalso; rcases hbu_all b hbL3 hub with rfl | rfl
        · exact hnot (Or.inl hvb)
        · exact hnot (Or.inr hvb)
  have hb12_inter : b₁ ∩ b₂ = {u} := (eq_of_subset_of_card_le
    (fun z hz => by rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hub1, hub2⟩)
    (by rw [card_singleton]; exact hlin b₁ (mem_filter.mp hb1L3).1 b₂ (mem_filter.mp hb2L3).1 hb12)).symm
  have hb1u2_5 : (b₁ ∪ b₂).card = 5 := by have hu := card_union_add_card_inter b₁ b₂; rw [hb12_inter, card_singleton, hb1c, hb2c] at hu; omega
  have hL2u7 : L2u.card = 7 := by
    have hc := card_sdiff_add_card_inter (Finset.univ : Block) (b₁ ∪ b₂)
    simp only [univ_inter, card_fin] at hc; rw [← hL2u_eq, hb1u2_5] at hc; omega
  have hb1_ne_B5 : b₁ ≠ B5 := fun h => huB5 (h ▸ hub1)
  have hb2_ne_B5 : b₂ ≠ B5 := fun h => huB5 (h ▸ hub2)
  let p₁ := (b₁ ∩ B5).card
  let p₂ := (b₂ ∩ B5).card
  have hp1_le : p₁ ≤ 1 := hlin b₁ (mem_filter.mp hb1L3).1 B5 (mem_filter.mp hB5).1 hb1_ne_B5
  have hp2_le : p₂ ≤ 1 := hlin b₂ (mem_filter.mp hb2L3).1 B5 (mem_filter.mp hB5).1 hb2_ne_B5
  have hb12_B5_disj : Disjoint (b₁ ∩ B5) (b₂ ∩ B5) := by
    rw [disjoint_left]; intro z hz1 hz2
    have hzu : z ∈ b₁ ∩ b₂ := mem_inter.mpr ⟨(mem_inter.mp hz1).1, (mem_inter.mp hz2).1⟩
    rw [hb12_inter, mem_singleton] at hzu; exact huB5 (hzu ▸ (mem_inter.mp hz1).2)
  have hL2_B5_card : (L2u ∩ B5).card = 5 - p₁ - p₂ := by
    have heq1 : (b₁ ∪ b₂) ∩ B5 = (b₁ ∩ B5) ∪ (b₂ ∩ B5) := Finset.union_inter_distrib_right b₁ b₂ B5
    have hcard_int : ((b₁ ∪ b₂) ∩ B5).card = p₁ + p₂ := by rw [heq1, card_union_of_disjoint hb12_B5_disj]
    have heq2 : L2u ∩ B5 = B5 \ ((b₁ ∪ b₂) ∩ B5) := by
      rw [hL2u_eq]; ext x; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, fun h => h1 h.1⟩, fun ⟨h1, h2⟩ => ⟨fun h => h2 ⟨h, h1⟩, h1⟩⟩
    have hc := card_sdiff_add_card_inter B5 ((b₁ ∪ b₂) ∩ B5)
    have hi : B5 ∩ ((b₁ ∪ b₂) ∩ B5) = (b₁ ∪ b₂) ∩ B5 := inter_eq_right.mpr inter_subset_right
    rw [hi, hcard_int, hB5c] at hc; rw [heq2]; omega
  have hL2_U_card : (L2u \ B5).card = 2 + p₁ + p₂ := by have hc := card_sdiff_add_card_inter L2u B5; rw [hL2u7, hL2_B5_card] at hc; omega
  let U_ex := (Finset.univ \ B5).erase u
  have hUex6 : U_ex.card = 6 := by
    have hU7 : (Finset.univ \ B5).card = 7 := by have hc := card_sdiff_add_card_inter (Finset.univ : Block) B5; simp only [univ_inter, card_fin] at hc; omega
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, huB5⟩), hU7]
  have hW7_ne1 : W7p.card ≠ 1 := hW1
  have hW7_le4 : W7p.card ≤ 4 := hV7p.1
  have hW7_pos : 1 ≤ W7p.card := card_pos.mpr ⟨u, huW7p⟩
  have hW_er_pos : 1 ≤ (W7p.erase u).card := by rw [card_erase_of_mem huW7p]; omega
  have hW_er_le3 : (W7p.erase u).card ≤ 3 := by rw [card_erase_of_mem huW7p]; omega
  let V9_in := (W7p.erase u).filter fun w => w ∈ L2u ∧ deg2 L w = 9
  let W_out := (W7p.erase u) \ L2u
  let V9_out := W_out.filter fun w => deg2 L w = 9
  let V7_out := W_out.filter fun w => deg2 L w = 7
  have hW_out_sub : W_out ⊆ (b₁ ∪ b₂).erase u := fun w hw => by
    rcases mem_sdiff.mp hw with ⟨hwW, hwL2⟩
    rw [hL2u_eq] at hwL2
    have hm : w ∈ b₁ ∪ b₂ := by by_contra h; exact hwL2 (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    exact mem_erase.mpr ⟨(mem_erase.mp hwW).1, hm⟩
  have hW_out_no_B5 : ∀ w ∈ W_out, w ∉ B5 := fun w hw hwB5 => by
    have hwW := (mem_sdiff.mp hw).1
    have hw7 : 7 ≤ deg2 L w := (mem_filter.mp (mem_of_mem_erase hwW)).2
    have huniq := ((mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c hwB5).2.2 (by omega)).2
    have hbu := mem_erase.mp (hW_out_sub hw)
    rcases mem_union.mp hbu.2 with h1 | h2
    · exact hb1_ne_B5 (huniq b₁ hb1L3 h1)
    · exact hb2_ne_B5 (huniq b₂ hb2L3 h2)
  have hW_out_no_V8 : ∀ w ∈ W_out, deg2 L w ≠ 8 := fun w hw hw8 => by
    obtain ⟨b, hbL3, hwb, hbu, _, h8⟩ := unique_block_of_deg2_ge_8 L hsize hlin hcov hsupp (by omega : 8 ≤ deg2 L w)
    have hbc4 : b.card = 4 := h8 hw8
    have hw12 := mem_union.mp (mem_erase.mp (hW_out_sub hw)).2
    rcases hw12 with h1 | h2
    · have : b₁ = b := hbu b₁ hb1L3 h1; rw [this, hbc4] at hb1c; omega
    · have : b₂ = b := hbu b₂ hb2L3 h2; rw [this, hbc4] at hb2c; omega
  have hW_out_part : W_out = V9_out ∪ V7_out := by
    ext w; simp only [V9_out, V7_out, mem_union, mem_filter]
    constructor
    · intro hw
      have hwW := (mem_sdiff.mp hw).1
      have h7 := (mem_filter.mp (mem_of_mem_erase hwW)).2
      have h9 := deg2_le_9 L hsize hlin hcov hsupp w
      have h8 := hW_out_no_V8 w hw
      have hcases : deg2 L w = 9 ∨ deg2 L w = 7 := by omega
      rcases hcases with h9' | h7'
      · exact Or.inl ⟨hw, h9'⟩
      · exact Or.inr ⟨hw, h7'⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hW_out_disj : Disjoint V9_out V7_out := by
    rw [disjoint_left]; intro w h1 h2
    have h9 := (mem_filter.mp h1).2
    have h7 := (mem_filter.mp h2).2
    omega
  let m₁ := V9_in.card
  let n9o := V9_out.card
  let n7o := V7_out.card
  have hm1_n9_disj : Disjoint V9_in V9_out := by
    rw [disjoint_left]; intro w h1 h2
    exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).2.1
  have hm1_n7_disj : Disjoint V9_in V7_out := by
    rw [disjoint_left]; intro w h1 h2
    exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).2.1
  have hV7p_sum_le4 : 2 * (m₁ + n9o) + n7o ≤ 4 := by
    have hV9_sub : V9_in ∪ V9_out ⊆ Finset.univ.filter fun v => deg2 L v = 9 := fun w hw => by
      rcases mem_union.mp hw with h | h
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
    have hV7_sub : insert u V7_out ⊆ Finset.univ.filter fun v => deg2 L v = 7 := fun w hw => by
      rcases mem_insert.mp hw with rfl | h
      · exact mem_filter.mpr ⟨mem_univ _, hu7⟩
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
    have hu_not_V7o : u ∉ V7_out := fun h => Finset.notMem_erase u W7p (mem_sdiff.mp (mem_filter.mp h).1).1
    have hc9 := card_le_card hV9_sub
    rw [card_union_of_disjoint hm1_n9_disj] at hc9
    have hc7 := card_le_card hV7_sub
    rw [card_insert_of_notMem hu_not_V7o] at hc7
    omega
  have hm1_n9_n7_le3 : m₁ + n9o + n7o ≤ 3 := by
    have hsub : V9_in ∪ (V9_out ∪ V7_out) ⊆ W7p.erase u := fun w hw => by
      rcases mem_union.mp hw with h | h
      · exact (mem_filter.mp h).1
      · rw [← hW_out_part] at h; exact (mem_sdiff.mp h).1
    have hd : Disjoint V9_in (V9_out ∪ V7_out) := Finset.disjoint_union_right.mpr ⟨hm1_n9_disj, hm1_n7_disj⟩
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hd, card_union_of_disjoint hW_out_disj] at hc
    omega
  have h_no_L2_other : ∀ v w : Fin 12, ∀ c : Fin 6, v ∈ L2u \ V9_in → c ∈ Gu →
      ({v, w} : Block) ∈ N c → w ∈ W_out := by
    intro v w c hv hcGu hvw_in
    have hvL2u := (mem_sdiff.mp hv).1
    have hv_notV9 : v ∉ V9_in := (mem_sdiff.mp hv).2
    have hw_er := (h_repl v w c (mem_filter.mp hvL2u).2 hcGu hvw_in).2.1
    by_contra hw_not_out
    have hwL2 : w ∈ L2u := by
      by_contra h; exact hw_not_out (mem_sdiff.mpr ⟨hw_er, h⟩)
    have hw9 : deg2 L w = 9 := hm_L2_V9 w (mem_filter.mp hwL2).2
      ⟨v, c, (mem_filter.mp hvL2u).2, hcGu, hvw_in⟩
    have hvw_in' : ({w, v} : Block) ∈ N c := by rw [Finset.pair_comm]; exact hvw_in
    have hv9 : deg2 L v = 9 := hm_L2_V9 v (mem_filter.mp hvL2u).2
      ⟨w, c, (mem_filter.mp hwL2).2, hcGu, hvw_in'⟩
    have hvW7p : v ∈ W7p.erase u := by
      have hv7 : 7 ≤ deg2 L v := by omega
      have hvu : v ≠ u := fun h => by
        subst h; have hm : c ∈ matchedColors N v := mem_filter.mpr ⟨mem_univ _, {v, w}, hvw_in, by simp⟩
        rw [hu_m_empty] at hm; exact notMem_empty _ hm
      exact mem_erase.mpr ⟨hvu, mem_filter.mpr ⟨mem_univ _, hv7⟩⟩
    exact hv_notV9 (mem_filter.mpr ⟨hvW7p, hvL2u, hv9⟩)
  have hm1_le1 : m₁ ≤ 1 := by
    by_contra hgt
    have hm1_2 : m₁ = 2 := by omega
    have hn9o0 : n9o = 0 := by omega
    have hn7o0 : n7o = 0 := by omega
    have hW_out_0 : W_out.card = 0 := by rw [hW_out_part, card_union_of_disjoint hW_out_disj]; omega
    rw [card_eq_zero] at hW_out_0
    obtain ⟨v₁, hv₁⟩ := card_pos.mp (by omega : 0 < V9_in.card)
    have hv1L2u := (mem_filter.mp hv₁).2.1
    have hv1_9 := (mem_filter.mp hv₁).2.2
    have hV9in_sub : V9_in ⊆ L2u := fun x hx => (mem_filter.mp hx).2.1
    have hm_le1 : (matchedColors N v₁ ∩ Gu).card ≤ 1 := by
      have hinj : (matchedColors N v₁ ∩ Gu).card ≤ (V9_in.erase v₁).card := by
        refine card_le_card_of_injOn (fun c => by
          classical
          exact if h : ∃ w ∈ V9_in.erase v₁, ∃ e ∈ N c, v₁ ∈ e ∧ w ∈ e then Classical.choose h else u) ?_ ?_
        · intro c hc
          rcases mem_inter.mp hc with ⟨hmc, hcGu⟩
          obtain ⟨e, heNc, hv1e⟩ := (mem_filter.mp hmc).2
          have he2 : e.card = 2 := (mem_filter.mp (hV89.1.2.2 c e heNc).1).2
          obtain ⟨w, hwe, hwv1⟩ := exists_mem_ne (by omega : 1 < e.card) v₁
          have he_eq : ({v₁, w} : Block) = e := eq_of_subset_of_card_le
            (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
            (by rw [card_pair hwv1.symm, he2])
          have hw_er := (h_repl v₁ w c (mem_filter.mp hv1L2u).2 hcGu (he_eq ▸ heNc)).2.1
          have hwL2 : w ∈ L2u := by
            by_contra hnot
            have : w ∈ W_out := mem_sdiff.mpr ⟨hw_er, hnot⟩
            rw [hW_out_0] at this; exact notMem_empty _ this
          have hw9 := hm_L2_V9 w (mem_filter.mp hwL2).2
            ⟨v₁, c, (mem_filter.mp hv1L2u).2, hcGu, he_eq ▸ heNc⟩
          have hw_in : w ∈ V9_in.erase v₁ := mem_erase.mpr ⟨hwv1, mem_filter.mpr ⟨hw_er, hwL2, hw9⟩⟩
          have ex : ∃ w' ∈ V9_in.erase v₁, ∃ e' ∈ N c, v₁ ∈ e' ∧ w' ∈ e' := ⟨w, hw_in, e, heNc, hv1e, hwe⟩
          dsimp only; rw [dif_pos ex]; exact (Classical.choose_spec ex).1
        · intro c_a hca c_b hcb heq
          by_contra hcab
          have ex_fn : ∀ c ∈ matchedColors N v₁ ∩ Gu, ∃ w ∈ V9_in.erase v₁, ∃ e ∈ N c, v₁ ∈ e ∧ w ∈ e := fun c hc => by
            rcases mem_inter.mp hc with ⟨hmc, hcGu⟩
            obtain ⟨e, heNc, hv1e⟩ := (mem_filter.mp hmc).2
            have he2 : e.card = 2 := (mem_filter.mp (hV89.1.2.2 c e heNc).1).2
            obtain ⟨w, hwe, hwv1⟩ := exists_mem_ne (by omega : 1 < e.card) v₁
            have he_eq : ({v₁, w} : Block) = e := eq_of_subset_of_card_le
              (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
              (by rw [card_pair hwv1.symm, he2])
            have hw_er := (h_repl v₁ w c (mem_filter.mp hv1L2u).2 hcGu (he_eq ▸ heNc)).2.1
            have hwL2 : w ∈ L2u := by
              by_contra hnot; have : w ∈ W_out := mem_sdiff.mpr ⟨hw_er, hnot⟩
              rw [hW_out_0] at this; exact notMem_empty _ this
            have hw9 := hm_L2_V9 w (mem_filter.mp hwL2).2
              ⟨v₁, c, (mem_filter.mp hv1L2u).2, hcGu, he_eq ▸ heNc⟩
            exact ⟨w, mem_erase.mpr ⟨hwv1, mem_filter.mpr ⟨hw_er, hwL2, hw9⟩⟩, e, heNc, hv1e, hwe⟩
          have ex1 := ex_fn c_a hca; have ex2 := ex_fn c_b hcb
          dsimp only at heq; rw [dif_pos ex1, dif_pos ex2] at heq
          let w := Classical.choose ex1
          have hwv1 : w ≠ v₁ := (mem_erase.mp (Classical.choose_spec ex1).1).1
          obtain ⟨ea, heaNc, hv1ea, hwea⟩ := (Classical.choose_spec ex1).2
          obtain ⟨eb, hebNc, hv1eb, hweb⟩ := heq ▸ (Classical.choose_spec ex2).2
          have hea2 : ea.card = 2 := (mem_filter.mp (hV89.1.2.2 c_a ea heaNc).1).2
          have heb2 : eb.card = 2 := (mem_filter.mp (hV89.1.2.2 c_b eb hebNc).1).2
          have hea_eq : ({v₁, w} : Block) = ea := eq_of_subset_of_card_le
            (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
            (by rw [card_pair hwv1.symm, hea2])
          have heb_eq : ({v₁, w} : Block) = eb := eq_of_subset_of_card_le
            (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
            (by rw [card_pair hwv1.symm, heb2])
          have he_eq : ea = eb := hea_eq.symm.trans heb_eq
          exact disjoint_left.mp (hV89.1.2.1 c_a c_b hcab) heaNc (he_eq ▸ hebNc)
      rw [card_erase_of_mem hv₁, show V9_in.card = m₁ from rfl, hm1_2] at hinj; exact hinj
    have hd3_1 : d3 L v₁ = 1 := d3_eq_one_of_deg2_ge_8 L hsize hlin hcov hsupp (by omega : 8 ≤ deg2 L v₁)
    have hbad_sub := hGu_bad v₁ (mem_filter.mp hv1L2u).2
    have hsub_u : Gu ⊆ blockColors L c3 v₁ ∪ (matchedColors N v₁ ∩ Gu) := fun c hc => by
      rcases mem_union.mp (hbad_sub hc) with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inter.mpr ⟨h, hc⟩)
    have hle := (card_le_card hsub_u).trans (card_union_le _ _)
    rw [blockColors_card L c3 hc3 v₁, hd3_1, hGu4] at hle
    omega
  have hm1_n0 : m₁ = 1 → 1 ≤ n9o + n7o := fun hm1_1 => by
    by_contra h0
    have hn90 : n9o = 0 := by omega
    have hn70 : n7o = 0 := by omega
    have hW_out_0 : W_out.card = 0 := by rw [hW_out_part, card_union_of_disjoint hW_out_disj]; omega
    rw [card_eq_zero] at hW_out_0
    obtain ⟨v₁, hv₁⟩ := card_eq_one.mp hm1_1
    have hv₁_in : v₁ ∈ V9_in := hv₁ ▸ mem_singleton_self _
    have hv1L2u := (mem_filter.mp hv₁_in).2.1
    have hv1_9 := (mem_filter.mp hv₁_in).2.2
    have hm0 : (matchedColors N v₁ ∩ Gu).card = 0 := by
      rw [card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro c hc
      rcases mem_inter.mp hc with ⟨hmc, hcGu⟩
      obtain ⟨e, heNc, hv1e⟩ := (mem_filter.mp hmc).2
      have he2 : e.card = 2 := (mem_filter.mp (hV89.1.2.2 c e heNc).1).2
      obtain ⟨w, hwe, hwv1⟩ := exists_mem_ne (by omega : 1 < e.card) v₁
      have he_eq : ({v₁, w} : Block) = e := eq_of_subset_of_card_le
        (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
        (by rw [card_pair hwv1.symm, he2])
      have hw_er := (h_repl v₁ w c (mem_filter.mp hv1L2u).2 hcGu (he_eq ▸ heNc)).2.1
      by_cases hwL2 : w ∈ L2u
      · have hw9 := hm_L2_V9 w (mem_filter.mp hwL2).2 ⟨v₁, c, (mem_filter.mp hv1L2u).2, hcGu, he_eq ▸ heNc⟩
        have hwV9 : w ∈ V9_in := mem_filter.mpr ⟨hw_er, hwL2, hw9⟩
        rw [hv₁, mem_singleton] at hwV9; exact hwv1 hwV9
      · have hw_out : w ∈ W_out := mem_sdiff.mpr ⟨hw_er, hwL2⟩
        rw [hW_out_0] at hw_out; exact notMem_empty _ hw_out
    have hd3_1 : d3 L v₁ = 1 := d3_eq_one_of_deg2_ge_8 L hsize hlin hcov hsupp (by omega : 8 ≤ deg2 L v₁)
    have hbad_sub := hGu_bad v₁ (mem_filter.mp hv1L2u).2
    have hsub_u : Gu ⊆ blockColors L c3 v₁ ∪ (matchedColors N v₁ ∩ Gu) := fun c hc => by
      rcases mem_union.mp (hbad_sub hc) with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inter.mpr ⟨h, hc⟩)
    have hle := (card_le_card hsub_u).trans (card_union_le _ _)
    rw [blockColors_card L c3 hc3 v₁, hd3_1, hm0, hGu4] at hle; omega
  let E_in := (Finset.univ.biUnion N).filter fun e => ∃ c ∈ Gu, e ∈ N c ∧ ∃ v ∈ L2u \ V9_in, v ∈ e
  have h_N_le : ∑ v ∈ L2u \ V9_in, (matchedColors N v ∩ Gu).card ≤ 3 * n9o + n7o := by
    have hv_le : ∀ v ∈ L2u \ V9_in, (matchedColors N v ∩ Gu).card ≤ (E_in.filter fun e => v ∈ e).card := by
      intro v hv
      refine card_le_card_of_injOn (fun c => by
        classical
        exact if h : ∃ e ∈ N c, v ∈ e then Classical.choose h else ∅) ?_ ?_
      · intro c hc
        rcases mem_inter.mp hc with ⟨hmc, hcGu⟩
        have hex : ∃ e ∈ N c, v ∈ e := (mem_filter.mp hmc).2
        dsimp only; rw [dif_pos hex]
        exact mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_biUnion.mpr ⟨c, mem_univ _, (Classical.choose_spec hex).1⟩,
            c, hcGu, (Classical.choose_spec hex).1, v, hv, (Classical.choose_spec hex).2⟩,
          (Classical.choose_spec hex).2⟩
      · intro c_a hca c_b hcb heq
        by_contra hcab
        have exa : ∃ e ∈ N c_a, v ∈ e := (mem_filter.mp (mem_inter.mp hca).1).2
        have exb : ∃ e ∈ N c_b, v ∈ e := (mem_filter.mp (mem_inter.mp hcb).1).2
        dsimp only at heq; rw [dif_pos exa, dif_pos exb] at heq
        exact disjoint_left.mp (hV89.1.2.1 c_a c_b hcab)
          (Classical.choose_spec exa).1 (heq ▸ (Classical.choose_spec exb).1)
    have hsum_in : ∑ v ∈ L2u \ V9_in, (E_in.filter fun e => v ∈ e).card ≤ E_in.card := by
      have step : ∀ v ∈ L2u \ V9_in, (E_in.filter fun e => v ∈ e).card = ∑ e ∈ E_in, (if v ∈ e then 1 else 0) :=
        fun v _ => by rw [card_eq_sum_ones, ← sum_filter, sum_filter]
      rw [sum_congr rfl step, sum_comm]
      calc ∑ e ∈ E_in, ∑ v ∈ L2u \ V9_in, (if v ∈ e then 1 else 0)
          = ∑ e ∈ E_in, (e ∩ (L2u \ V9_in)).card := sum_congr rfl fun e _ => by
            rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [mem_inter, and_comm]
        _ ≤ ∑ _e ∈ E_in, 1 := sum_le_sum fun e he => by
            by_contra hgt
            rcases mem_filter.mp he with ⟨_, c, hcGu, heNc, v, hv, hve⟩
            have he2 : e.card = 2 := (mem_filter.mp (hV89.1.2.2 c e heNc).1).2
            have he_inter : e ∩ (L2u \ V9_in) = e := eq_of_subset_of_card_le inter_subset_left (by omega)
            have he_sub : e ⊆ L2u \ V9_in := he_inter ▸ inter_subset_right
            obtain ⟨w, hwe, hwv⟩ := exists_mem_ne (by omega : 1 < e.card) v
            have he_eq : ({v, w} : Block) = e := eq_of_subset_of_card_le
              (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
              (by rw [card_pair hwv.symm, he2])
            have hw_out := h_no_L2_other v w c hv hcGu (he_eq ▸ heNc)
            exact (mem_sdiff.mp hw_out).2 (mem_sdiff.mp (he_sub hwe)).1
        _ = E_in.card := by simp
    have hEin_sub : E_in.card ≤ ∑ w ∈ W_out, (if ∃ e ∈ E_in, w ∈ e then deg2 L w - 6 else 0) := by
      have h_edge_w : ∀ e ∈ E_in, ∃ w ∈ W_out, w ∈ e ∧ 6 ≤ remDeg L N w ∧ (matchedColors N w).card ≤ deg2 L w - 6 := by
        intro e he
        rcases mem_filter.mp he with ⟨_, c, hcGu, heNc, v, hv, hve⟩
        have he2 : e.card = 2 := (mem_filter.mp (hV89.1.2.2 c e heNc).1).2
        obtain ⟨w, hwe, hwv⟩ := exists_mem_ne (by omega : 1 < e.card) v
        have he_eq : ({v, w} : Block) = e := eq_of_subset_of_card_le
          (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [card_pair hwv.symm, he2])
        have hw_out := h_no_L2_other v w c hv hcGu (he_eq ▸ heNc)
        have hrepl := h_repl v w c (mem_filter.mp (mem_sdiff.mp hv).1).2 hcGu (he_eq ▸ heNc)
        exact ⟨w, hw_out, hwe, hrepl.1, hrepl.2.2⟩
      have step : ∀ e ∈ E_in, 1 ≤ ∑ w ∈ W_out, (if w ∈ e then 1 else 0) := fun e he => by
        obtain ⟨w, hw, hwe, _⟩ := h_edge_w e he
        calc 1 = (if w ∈ e then 1 else 0) := by simp [hwe]
          _ ≤ ∑ w' ∈ W_out, (if w' ∈ e then 1 else 0) := Finset.single_le_sum (f := fun w' => if w' ∈ e then 1 else 0) (fun _ _ => Nat.zero_le _) hw
      calc E_in.card = ∑ _e ∈ E_in, 1 := by simp
        _ ≤ ∑ e ∈ E_in, ∑ w ∈ W_out, (if w ∈ e then 1 else 0) := sum_le_sum step
        _ = ∑ w ∈ W_out, (E_in.filter fun e => w ∈ e).card := by
          rw [sum_comm]; refine sum_congr rfl fun w _ => by
            rw [← sum_filter, ← card_eq_sum_ones]
        _ ≤ ∑ w ∈ W_out, (if ∃ e ∈ E_in, w ∈ e then deg2 L w - 6 else 0) := by
          refine sum_le_sum fun w hw => ?_
          by_cases hexw : ∃ e ∈ E_in, w ∈ e
          · rw [if_pos hexw]
            obtain ⟨e₀, he₀, hwe₀⟩ := hexw
            have hm_le : (E_in.filter fun e => w ∈ e).card ≤ (matchedColors N w).card := by
              refine card_le_card_of_injOn (fun e => by
                classical
                exact if h : ∃ c, e ∈ N c then Classical.choose h else cB) ?_ ?_
              · intro e he
                have heU := (mem_filter.mp (mem_filter.mp he).1).1
                obtain ⟨c, _, heNc⟩ := mem_biUnion.mp heU
                have ex : ∃ c', e ∈ N c' := ⟨c, heNc⟩
                dsimp only; rw [dif_pos ex]
                exact mem_filter.mpr ⟨mem_univ _, e, Classical.choose_spec ex, (mem_filter.mp he).2⟩
              · intro e₁ he1 e₂ he2 heq
                by_contra h12
                have ex1 : ∃ c, e₁ ∈ N c := by obtain ⟨c, _, h⟩ := mem_biUnion.mp (mem_filter.mp (mem_filter.mp he1).1).1; exact ⟨c, h⟩
                have ex2 : ∃ c, e₂ ∈ N c := by obtain ⟨c, _, h⟩ := mem_biUnion.mp (mem_filter.mp (mem_filter.mp he2).1).1; exact ⟨c, h⟩
                dsimp only at heq; rw [dif_pos ex1, dif_pos ex2] at heq
                exact disjoint_left.mp (hV89.1.1 _ e₁ e₂ (Classical.choose_spec ex1)
                  (heq ▸ Classical.choose_spec ex2) h12)
                  (mem_filter.mp he1).2 (mem_filter.mp he2).2
            rcases mem_filter.mp he₀ with ⟨_, c₀, hc₀Gu, he₀Nc, v₀, hv₀, hv₀e⟩
            have he₀2 : e₀.card = 2 := (mem_filter.mp (hV89.1.2.2 c₀ e₀ he₀Nc).1).2
            obtain ⟨z, hze, hzw⟩ := exists_mem_ne (by omega : 1 < e₀.card) w
            have hzv : z = v₀ := by
              by_contra hzv0
              have hsub : ({v₀, w, z} : Block) ⊆ e₀ := fun t ht => by
                simp only [mem_insert, mem_singleton] at ht
                rcases ht with rfl | rfl | rfl <;> assumption
              have hvw : v₀ ≠ w := fun h => (mem_sdiff.mp hw).2 (h ▸ (mem_sdiff.mp hv₀).1)
              have hvz : v₀ ≠ z := fun h => hzv0 h.symm
              have h3 := card_le_card hsub
              rw [card_insert_of_notMem (by simp [hvw, hvz]), card_pair hzw.symm, he₀2] at h3
              omega
            subst v₀
            have he₀_eq : ({z, w} : Block) = e₀ := eq_of_subset_of_card_le
              (fun t ht => by simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption)
              (by have hvw : z ≠ w := fun h => (mem_sdiff.mp hw).2 (h ▸ (mem_sdiff.mp hv₀).1)
                  rw [card_pair hvw, he₀2])
            have hmc_le := (h_repl z w c₀ (mem_filter.mp (mem_sdiff.mp hv₀).1).2 hc₀Gu (he₀_eq ▸ he₀Nc)).2.2
            exact hm_le.trans hmc_le
          · rw [if_neg hexw]
            have he0 : E_in.filter (fun e => w ∈ e) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro e he
              exact hexw ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩
            rw [he0, card_empty]
    have hW_deg : ∑ w ∈ W_out, (if ∃ e ∈ E_in, w ∈ e then deg2 L w - 6 else 0) ≤ 3 * n9o + n7o := by
      rw [hW_out_part, sum_union hW_out_disj]
      have h9 : ∑ w ∈ V9_out, (if ∃ e ∈ E_in, w ∈ e then deg2 L w - 6 else 0) ≤ 3 * n9o := by
        calc _ ≤ ∑ w ∈ V9_out, 3 := sum_le_sum fun w hw => by
              have := (mem_filter.mp hw).2; split_ifs <;> omega
          _ = 3 * n9o := by simp [sum_const, mul_comm, n9o]
      have h7 : ∑ w ∈ V7_out, (if ∃ e ∈ E_in, w ∈ e then deg2 L w - 6 else 0) ≤ n7o := by
        calc _ ≤ ∑ w ∈ V7_out, 1 := sum_le_sum fun w hw => by
              have := (mem_filter.mp hw).2; split_ifs <;> omega
          _ = n7o := by simp [sum_const, n7o]
      omega
    exact (sum_le_sum hv_le).trans (hsum_in.trans (hEin_sub.trans hW_deg))
  have hm1_n_pos : 1 ≤ m₁ + n9o + n7o := by
    by_contra h0
    have hm1_0 : m₁ = 0 := by omega
    have hn9_0 : n9o = 0 := by omega
    have hn7_0 : n7o = 0 := by omega
    have hV9_empty : V9_in = ∅ := card_eq_zero.mp hm1_0
    have hWout_empty : W_out = ∅ := by
      rw [← card_eq_zero, hW_out_part, card_union_of_disjoint hW_out_disj]; omega
    obtain ⟨w₀, hw₀⟩ := card_pos.mp hW_er_pos
    have hw₀L2 : w₀ ∈ L2u := by
      by_contra hnot
      have hw : w₀ ∈ W_out := mem_sdiff.mpr ⟨hw₀, hnot⟩
      rw [hWout_empty] at hw; exact notMem_empty _ hw
    have hw₀_notV9 : w₀ ∉ V9_in := fun h => by rw [hV9_empty] at h; exact notMem_empty _ h
    have hw₀_7 : 7 ≤ deg2 L w₀ := (mem_filter.mp (mem_of_mem_erase hw₀)).2
    have hw₀_ne9 : deg2 L w₀ ≠ 9 := fun h9 => hw₀_notV9 (mem_filter.mpr ⟨hw₀, hw₀L2, h9⟩)
    have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov w₀
    have hs2 := sdeg_ge_two_mul_d3 L w₀
    have hd3_le2 : d3 L w₀ ≤ 2 := by omega
    have hmc_0 : (matchedColors N w₀ ∩ Gu).card = 0 := by
      have hw₀_in : w₀ ∈ L2u \ V9_in := mem_sdiff.mpr ⟨hw₀L2, hw₀_notV9⟩
      have hle := Finset.single_le_sum (fun v _ => Nat.zero_le (matchedColors N v ∩ Gu).card) hw₀_in
      omega
    have hsub : Gu ⊆ (blockColors L c3 w₀ ∩ Gu) ∪ (matchedColors N w₀ ∩ Gu) := fun c hc => by
      rcases mem_union.mp (hGu_bad w₀ (mem_filter.mp hw₀L2).2 hc) with h | h
      · exact mem_union_left _ (mem_inter.mpr ⟨h, hc⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨h, hc⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    have hbl_le := (card_le_card (inter_subset_left : blockColors L c3 w₀ ∩ Gu ⊆ blockColors L c3 w₀)).trans_eq
      (blockColors_card L c3 hc3 w₀)
    omega
  let LHS := ∑ v ∈ L2u \ V9_in, (blockColors L c3 v ∩ Gu).card
  have hLHS_ge : 4 * (7 - m₁) ≤ LHS + (3 * n9o + n7o) := by
    have hm1_sub : V9_in ⊆ L2u := fun x hx => (mem_filter.mp hx).2.1
    have hc7 : (L2u \ V9_in).card = 7 - m₁ := by rw [card_sdiff_of_subset hm1_sub, hL2u7]
    have hpt : ∀ v ∈ L2u \ V9_in, 4 ≤ (blockColors L c3 v ∩ Gu).card + (matchedColors N v ∩ Gu).card := fun v hv => by
      have hvL2u := (mem_sdiff.mp hv).1
      have hsub : Gu ⊆ (blockColors L c3 v ∩ Gu) ∪ (matchedColors N v ∩ Gu) := fun c hc => by
        rcases mem_union.mp (hGu_bad v (mem_filter.mp hvL2u).2 hc) with h | h
        · exact mem_union_left _ (mem_inter.mpr ⟨h, hc⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨h, hc⟩)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      omega
    have hsum4 : 4 * (7 - m₁) ≤ LHS + ∑ v ∈ L2u \ V9_in, (matchedColors N v ∩ Gu).card := by
      calc 4 * (7 - m₁) = ∑ _v ∈ L2u \ V9_in, 4 := by rw [sum_const, hc7, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ L2u \ V9_in, ((blockColors L c3 v ∩ Gu).card + (matchedColors N v ∩ Gu).card) := sum_le_sum hpt
        _ = LHS + ∑ v ∈ L2u \ V9_in, (matchedColors N v ∩ Gu).card := sum_add_distrib
    omega
  let L2_B5 := L2u ∩ B5
  let S₀ := (L2u \ B5) \ V9_in
  let U_out := (Finset.univ \ B5).erase u \ L2u
  let U_out_act := U_out \ V9_out
  have hS0_card : S₀.card = 2 + p₁ + p₂ - m₁ := by
    have hV9_sub_U : V9_in ⊆ L2u \ B5 := fun w hw => by
      have hwL2 := (mem_filter.mp hw).2.1
      have hw9 := (mem_filter.mp hw).2.2
      have hwB5 : w ∉ B5 := fun h => by
        have := (mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c h).1; omega
      exact mem_sdiff.mpr ⟨hwL2, hwB5⟩
    rw [card_sdiff_of_subset hV9_sub_U, hL2_U_card]
  have hU_out_card : U_out.card = 4 - p₁ - p₂ := by
    have hsub : L2u \ B5 ⊆ U_ex := fun w hw => by
      have hwL2 := (mem_sdiff.mp hw).1
      have hwB5 := (mem_sdiff.mp hw).2
      have hwu : w ≠ u := fun h => by rw [hL2u_eq] at hwL2; exact (mem_sdiff.mp hwL2).2 (h ▸ mem_union_left _ hub1)
      exact mem_erase.mpr ⟨hwu, mem_sdiff.mpr ⟨mem_univ _, hwB5⟩⟩
    have heq : U_out = U_ex \ (L2u \ B5) := by
      ext w; simp only [U_out, U_ex, mem_sdiff, mem_erase, mem_univ, true_and]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, fun h => h3 h.1⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, fun h => h3 ⟨h, h2⟩⟩⟩
    rw [heq, card_sdiff_of_subset hsub, hUex6, hL2_U_card]; omega
  have hW_out_sum_le4 : p₁ + p₂ + n9o + n7o ≤ 4 := by
    have hsub : W_out ⊆ U_out := fun w hw => by
      have hwW := (mem_sdiff.mp hw).1
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hwW).1,
        mem_sdiff.mpr ⟨mem_univ _, hW_out_no_B5 w hw⟩⟩, (mem_sdiff.mp hw).2⟩
    have hc := (card_le_card hsub).trans_eq hU_out_card
    have hw_card : W_out.card = n9o + n7o := by
      rw [hW_out_part, card_union_of_disjoint hW_out_disj]
    omega
  have hV9o_sub_Uout : V9_out ⊆ U_out := fun w hw => by
    rcases mem_sdiff.mp (mem_filter.mp hw).1 with ⟨hwW, hwL2⟩
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hwW).1,
      mem_sdiff.mpr ⟨mem_univ _, hW_out_no_B5 w (mem_filter.mp hw).1⟩⟩, hwL2⟩
  have hU_out_act_card : U_out_act.card = 4 - p₁ - p₂ - n9o := by
    rw [card_sdiff_of_subset hV9o_sub_Uout, hU_out_card]
  have hU_act_card : (U_ex \ V9_out).card = 6 - n9o := by
    have hsub : V9_out ⊆ U_ex := hV9o_sub_Uout.trans sdiff_subset
    rw [card_sdiff_of_subset hsub, hUex6]
  have hLHS_split : LHS = ∑ v ∈ L2_B5, (blockColors L c3 v ∩ Gu).card + ∑ v ∈ S₀, (blockColors L c3 v ∩ Gu).card := by
    have hV9_noB5 : ∀ w ∈ V9_in, w ∉ B5 := fun w hw hwB5 => by
      have := (mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c hwB5).1
      have := (mem_filter.mp hw).2.2; omega
    have heq_set : L2u \ V9_in = L2_B5 ∪ S₀ := by
      ext w; simp only [L2_B5, S₀, mem_sdiff, mem_union, mem_inter]
      constructor
      · rintro ⟨hwL2, hwV9⟩
        by_cases hwB5 : w ∈ B5; exact Or.inl ⟨hwL2, hwB5⟩; exact Or.inr ⟨⟨hwL2, hwB5⟩, hwV9⟩
      · rintro (⟨hwL2, hwB5⟩ | ⟨⟨hwL2, _⟩, hwV9⟩)
        · exact ⟨hwL2, fun h => hV9_noB5 w h hwB5⟩
        · exact ⟨hwL2, hwV9⟩
    have hdisj : Disjoint L2_B5 S₀ := by
      rw [disjoint_left]; intro w h1 h2
      exact (mem_sdiff.mp (mem_sdiff.mp h2).1).2 (mem_inter.mp h1).2
    unfold LHS; rw [heq_set, sum_union hdisj]
  let G_blks := ((L3 L).erase B5).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ∈ Gu
  have hG_blks_U : ∀ b ∈ G_blks, u ∉ b ∧ (b ∩ U_ex).card ≥ 2 ∧ Disjoint b V9_out ∧
      (∀ h : ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB, 2 ≤ (b ∩ (U_ex \ V9_out)).card) := by
    intro b hb
    rcases mem_filter.mp hb with ⟨hb_er, hbL3, hcGu⟩
    have hbne : b ≠ B5 := (mem_erase.mp hb_er).1
    have hnot_u : c3 ⟨b, hbL3⟩ ∉ blockColors L c3 u := (mem_sdiff.mp hcGu).2
    have hub : u ∉ b := fun hu => hnot_u (mem_image.mpr
      ⟨⟨b, hbL3⟩, mem_filter.mpr ⟨mem_attach _ _, hu⟩, rfl⟩)
    have hdisjV9 : Disjoint b V9_out := by
      rw [disjoint_left]; intro w hwb hwV9
      have hwW := (mem_sdiff.mp (mem_filter.mp hwV9).1).1
      have hw9 := (mem_filter.mp hwV9).2
      obtain ⟨bw, hbwL3, hwbw, huniq_w, _, _⟩ := unique_block_of_deg2_ge_8 L hsize hlin hcov hsupp (by omega : 8 ≤ deg2 L w)
      have hb_eq : b = bw := huniq_w b hbL3 hwb
      have hw_bu := mem_union.mp (mem_erase.mp (hW_out_sub (mem_filter.mp hwV9).1)).2
      rcases hw_bu with h1 | h2
      · have hbw1 : b₁ = bw := huniq_w b₁ hb1L3 h1
        exact hub (hb_eq.trans hbw1.symm ▸ hub1)
      · have hbw2 : b₂ = bw := huniq_w b₂ hb2L3 h2
        exact hub (hb_eq.trans hbw2.symm ▸ hub2)
    have h1 : (b ∩ B5).card ≤ 1 := hlin b (mem_filter.mp hbL3).1 B5 (mem_filter.mp hB5).1 hbne
    have h3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
    have hsub : b \ B5 ⊆ b ∩ U_ex := fun z hz => by
      rcases mem_sdiff.mp hz with ⟨hzb, hzB5⟩
      exact mem_inter.mpr ⟨hzb, mem_erase.mpr ⟨fun h => hub (h ▸ hzb), mem_sdiff.mpr ⟨mem_univ _, hzB5⟩⟩⟩
    have hc := card_sdiff_add_card_inter b B5
    have h2 : 2 ≤ (b ∩ U_ex).card := (by omega : 2 ≤ (b \ B5).card).trans (card_le_card hsub)
    refine ⟨hub, h2, hdisjV9, ?_⟩
    intro _; have heq : b ∩ (U_ex \ V9_out) = b ∩ U_ex := by
      ext x; simp only [mem_inter, mem_sdiff]; constructor
      · rintro ⟨h1', h2', _⟩; exact ⟨h1', h2'⟩
      · rintro ⟨h1', h2'⟩; exact ⟨h1', h2', disjoint_left.mp hdisjV9 h1'⟩
    rw [heq]; exact h2
  have hb_cnotB : ∀ c ∈ Gu, c ≠ cB → (supp3 L c3 c ∩ L2_B5).card ≤ min (5 - p₁ - p₂) ((6 - n9o) / 2) := by
    intro c hcGu hcB_ne
    have h1 : (supp3 L c3 c ∩ L2_B5).card ≤ 5 - p₁ - p₂ :=
      (card_le_card inter_subset_right).trans_eq hL2_B5_card
    let Cc := ((L3 L).erase B5).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c
    have hCc_disj : ∀ a ∈ Cc, ∀ b ∈ Cc, a ≠ b → Disjoint (a ∩ (U_ex \ V9_out)) (b ∩ (U_ex \ V9_out)) := fun a ha b hb hab => by
      refine Disjoint.mono inter_subset_left inter_subset_left ?_
      by_contra hnd; obtain ⟨t, ht1, ht2⟩ := not_disjoint_iff.mp hnd
      exact hc3 ⟨a, (mem_filter.mp ha).2.choose⟩ ⟨b, (mem_filter.mp hb).2.choose⟩
        (fun h => hab (congrArg Subtype.val h)) ⟨t, mem_inter.mpr ⟨ht1, ht2⟩⟩ ((mem_filter.mp ha).2.choose_spec.trans (mem_filter.mp hb).2.choose_spec.symm)
    have hsum2 : 2 * Cc.card ≤ 6 - n9o := by
      have hsub_tot : Cc.biUnion (fun b => b ∩ (U_ex \ V9_out)) ⊆ U_ex \ V9_out :=
        Finset.biUnion_subset.mpr fun _ _ => inter_subset_right
      calc 2 * Cc.card = ∑ _b ∈ Cc, 2 := by simp [sum_const, mul_comm]
        _ ≤ ∑ b ∈ Cc, (b ∩ (U_ex \ V9_out)).card := sum_le_sum fun b hb => by
          have hbG : b ∈ G_blks := mem_filter.mpr
            ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.choose, by rw [(mem_filter.mp hb).2.choose_spec]; exact hcGu⟩
          exact (hG_blks_U b hbG).2.2.2 ⟨(mem_filter.mp hb).2.choose, by rw [(mem_filter.mp hb).2.choose_spec]; exact hcB_ne⟩
        _ = (Cc.biUnion fun b => b ∩ (U_ex \ V9_out)).card := (card_biUnion hCc_disj).symm
        _ ≤ (U_ex \ V9_out).card := card_le_card hsub_tot
        _ = 6 - n9o := hU_act_card
    have hsup_sub : supp3 L c3 c ∩ L2_B5 ⊆ Cc.biUnion fun b => b ∩ B5 := fun x hx => by
      rcases mem_inter.mp hx with ⟨hxsup, hxL2B5⟩
      have hxB5 := (mem_inter.mp hxL2B5).2
      rcases mem_biUnion.mp hxsup with ⟨⟨b, hbL3⟩, hbf, hxb⟩
      have hcb := (mem_filter.mp hbf).2
      have hbne : b ≠ B5 := fun h => hcB_ne (by subst h; exact hcb.symm)
      exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hbne, hbL3⟩, hbL3, hcb⟩, mem_inter.mpr ⟨hxb, hxB5⟩⟩
    have h2 : (supp3 L c3 c ∩ L2_B5).card ≤ (6 - n9o) / 2 := by
      calc (supp3 L c3 c ∩ L2_B5).card ≤ (Cc.biUnion fun b => b ∩ B5).card := card_le_card hsup_sub
        _ ≤ ∑ b ∈ Cc, (b ∩ B5).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ Cc, 1 := sum_le_sum fun b hb =>
          hlin b (mem_filter.mp (mem_erase.mp (mem_filter.mp hb).1).2).1 B5 (mem_filter.mp hB5).1
            (mem_erase.mp (mem_filter.mp hb).1).1
        _ = Cc.card := by simp
        _ ≤ (6 - n9o) / 2 := by omega
    exact le_min h1 h2
  have hB5_sum_bound : ∑ v ∈ L2_B5, (blockColors L c3 v ∩ Gu).card ≤
      (if cB ∈ Gu then (5 - p₁ - p₂) + 3 * min (5 - p₁ - p₂) ((6 - n9o) / 2)
       else 4 * min (5 - p₁ - p₂) ((6 - n9o) / 2)) := by
    have hswap : ∑ v ∈ L2_B5, (blockColors L c3 v ∩ Gu).card =
        ∑ c ∈ Gu, (supp3 L c3 c ∩ L2_B5).card := by
      have step1 : ∀ v ∈ L2_B5, (blockColors L c3 v ∩ Gu).card = ∑ c ∈ Gu, (if c ∈ blockColors L c3 v then 1 else 0) :=
        fun v _ => by rw [← sum_filter, card_eq_sum_ones]; congr 1; ext c; simp [mem_inter, and_comm]
      rw [sum_congr rfl step1, sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v
      simp only [mem_filter, mem_inter, blockColors, supp3, mem_image, mem_biUnion,
        mem_attach, true_and, and_comm]
    rw [hswap]
    by_cases hcB : cB ∈ Gu
    · rw [if_pos hcB, ← add_sum_erase Gu _ hcB]
      have h1 : (supp3 L c3 cB ∩ L2_B5).card ≤ 5 - p₁ - p₂ :=
        (card_le_card inter_subset_right).trans_eq hL2_B5_card
      have h2 : ∑ c ∈ Gu.erase cB, (supp3 L c3 c ∩ L2_B5).card ≤
          3 * min (5 - p₁ - p₂) ((6 - n9o) / 2) := by
        calc _ ≤ ∑ _c ∈ Gu.erase cB, min (5 - p₁ - p₂) ((6 - n9o) / 2) :=
              sum_le_sum fun c hc => hb_cnotB c (mem_erase.mp hc).2 (mem_erase.mp hc).1
          _ = 3 * min (5 - p₁ - p₂) ((6 - n9o) / 2) := by
              rw [sum_const, card_erase_of_mem hcB, hGu4, smul_eq_mul]
      omega
    · rw [if_neg hcB]
      calc _ ≤ ∑ _c ∈ Gu, min (5 - p₁ - p₂) ((6 - n9o) / 2) :=
            sum_le_sum fun c hc => hb_cnotB c hc (fun h => hcB (h ▸ hc))
        _ = 4 * min (5 - p₁ - p₂) ((6 - n9o) / 2) := by rw [sum_const, hGu4, smul_eq_mul]
  have hBound1 : LHS ≤
      (if cB ∈ Gu then (5 - p₁ - p₂) + 3 * min (5 - p₁ - p₂) ((6 - n9o) / 2)
       else 4 * min (5 - p₁ - p₂) ((6 - n9o) / 2)) + 4 * (2 + p₁ + p₂ - m₁) := by
    have hS0_le : ∑ v ∈ S₀, (blockColors L c3 v ∩ Gu).card ≤ 4 * (2 + p₁ + p₂ - m₁) := by
      calc ∑ v ∈ S₀, (blockColors L c3 v ∩ Gu).card ≤ ∑ _v ∈ S₀, 4 := sum_le_sum fun v _ =>
            (card_le_card inter_subset_right).trans_eq hGu4
        _ = 4 * (2 + p₁ + p₂ - m₁) := by rw [sum_const, hS0_card, smul_eq_mul, mul_comm]
    omega
  have hLHS_blks : LHS = (if cB ∈ Gu then 5 - p₁ - p₂ else 0) +
      ∑ b ∈ G_blks, ((if ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB then (b ∩ L2_B5).card else 0) + (b ∩ S₀).card) := by
    let E := (L3 L).attach.filter fun b => c3 b ∈ Gu
    let pentad : ↑(L3 L) := ⟨B5, hB5⟩
    have hcount (T : Block) :
        ∑ v ∈ T, (blockColors L c3 v ∩ Gu).card = ∑ b ∈ E, (b.1 ∩ T).card := by
      have hv (v : Fin 12) :
          (blockColors L c3 v ∩ Gu).card = (E.filter fun b => v ∈ b.1).card := by
        have heq : (E.filter fun b => v ∈ b.1).image c3 = blockColors L c3 v ∩ Gu := by
          ext c
          simp only [E, blockColors, mem_image, mem_filter, mem_inter]
          constructor
          · rintro ⟨b, ⟨⟨hb, hc⟩, hvb⟩, rfl⟩
            exact ⟨⟨b, ⟨hb, hvb⟩, rfl⟩, hc⟩
          · rintro ⟨⟨b, ⟨hb, hvb⟩, rfl⟩, hc⟩
            exact ⟨b, ⟨⟨hb, hc⟩, hvb⟩, rfl⟩
        rw [← heq]
        exact card_image_of_injOn fun a ha b hb hab => by
          by_contra hne
          exact hc3 a b hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ hab
      calc
        ∑ v ∈ T, (blockColors L c3 v ∩ Gu).card =
            ∑ v ∈ T, ∑ b ∈ E, (if v ∈ b.1 then 1 else 0) := by
          refine sum_congr rfl fun v _ => ?_
          rw [hv, card_eq_sum_ones, sum_filter]
        _ = ∑ b ∈ E, ∑ v ∈ T, (if v ∈ b.1 then 1 else 0) := sum_comm
        _ = ∑ b ∈ E, (b.1 ∩ T).card := by
          refine sum_congr rfl fun b _ => ?_
          rw [← sum_filter, card_eq_sum_ones]
          congr 1
          ext v
          simp [mem_inter, and_comm]
    have hother : (E.erase pentad).image Subtype.val = G_blks := by
      ext b
      constructor
      · rintro hb
        obtain ⟨⟨a, ha⟩, hm, rfl⟩ := mem_image.mp hb
        obtain ⟨hne, hmE⟩ := mem_erase.mp hm
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hne (Subtype.ext h), ha⟩, ha, (mem_filter.mp hmE).2⟩
      · intro hb
        obtain ⟨hb_er, hbL3, hc⟩ := mem_filter.mp hb
        exact mem_image.mpr ⟨⟨b, hbL3⟩, mem_erase.mpr
          ⟨fun h => (mem_erase.mp hb_er).1 (congrArg Subtype.val h), mem_filter.mpr ⟨mem_attach _ _, hc⟩⟩, rfl⟩
    have hcount' (T : Block) :
        ∑ v ∈ T, (blockColors L c3 v ∩ Gu).card =
          (if cB ∈ Gu then (B5 ∩ T).card else 0) + ∑ b ∈ G_blks, (b ∩ T).card := by
      have hsum : ∑ b ∈ E.erase pentad, (b.1 ∩ T).card = ∑ b ∈ G_blks, (b ∩ T).card := by
        rw [← hother, Finset.sum_image]
        exact fun a _ b _ h => Subtype.ext h
      rw [hcount]
      by_cases hc : cB ∈ Gu
      · have hp : pentad ∈ E := mem_filter.mpr ⟨mem_attach _ _, hc⟩
        rw [if_pos hc, ← hsum]
        exact (add_sum_erase E (fun b => (b.1 ∩ T).card) hp).symm
      · have hp : pentad ∉ E := fun h => hc (mem_filter.mp h).2
        rw [if_neg hc, zero_add, ← hsum, erase_eq_of_notMem hp]
    have hB5_T : B5 ∩ L2_B5 = L2_B5 := inter_eq_right.mpr inter_subset_right
    have hB5_S0 : B5 ∩ S₀ = ∅ := by
      apply Finset.disjoint_iff_inter_eq_empty.mp
      rw [disjoint_left]
      exact fun v hv hw => (mem_sdiff.mp (mem_sdiff.mp hw).1).2 hv
    have hind :
        ∑ b ∈ G_blks, (b ∩ L2_B5).card =
          ∑ b ∈ G_blks, (if ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB then (b ∩ L2_B5).card else 0) := by
      refine sum_congr rfl fun b hb => ?_
      by_cases h : ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB
      · rw [if_pos h]
      · rw [if_neg h]
        obtain ⟨hb_er, hbL3, _⟩ := mem_filter.mp hb
        have hcb : c3 ⟨b, hbL3⟩ = cB := by
          by_contra hne
          exact h ⟨hbL3, hne⟩
        apply card_eq_zero.mpr
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hxb := (mem_inter.mp hx).1
        have hxB5 := (mem_inter.mp (mem_inter.mp hx).2).2
        exact hc3 ⟨b, hbL3⟩ ⟨B5, hB5⟩
          (fun h => (mem_erase.mp hb_er).1 (congrArg Subtype.val h)) ⟨x, mem_inter.mpr ⟨hxb, hxB5⟩⟩ hcb
    rw [hLHS_split, hcount' L2_B5, hcount' S₀, hB5_T, hL2_B5_card, hB5_S0, card_empty, hind]
    simp only [ite_self, zero_add, sum_add_distrib, add_assoc]
  have hsum_V9in : ∑ b ∈ G_blks, (b ∩ V9_in).card ≤ m₁ := by
    have hstep : ∑ b ∈ G_blks, (b ∩ V9_in).card = ∑ v ∈ V9_in, (G_blks.filter fun b => v ∈ b).card := by
      have s1 : ∀ b ∈ G_blks, (b ∩ V9_in).card = ∑ v ∈ V9_in, (if v ∈ b then 1 else 0) := fun b _ => by
        rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [mem_inter, and_comm]
      rw [sum_congr rfl s1, sum_comm]
      refine sum_congr rfl fun v _ => by
        rw [← sum_filter, card_eq_sum_ones]
    rw [hstep]
    calc ∑ v ∈ V9_in, (G_blks.filter fun b => v ∈ b).card ≤ ∑ _v ∈ V9_in, 1 := sum_le_sum fun v hv => by
          have hv9 := (mem_filter.mp hv).2.2
          have hd1 := d3_eq_one_of_deg2_ge_8 L hsize hlin hcov hsupp (by omega : 8 ≤ deg2 L v)
          have hsub : G_blks.filter (fun b => v ∈ b) ⊆ (L3 L).filter (fun b => v ∈ b) := fun b hb =>
            mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp (mem_filter.mp hb).1).1, (mem_filter.mp hb).2⟩
          exact (card_le_card hsub).trans_eq hd1
      _ = m₁ := by simp [m₁]
  let max_ao := n7o + 4 * (4 - p₁ - p₂ - n9o - n7o)
  have hU_out_act_sub1 : ∀ w ∈ U_out_act, (G_blks.filter fun b => w ∈ b).card ≤
      if deg2 L w = 7 then 1 else 4 := fun w hw => by
    have hwUout := (mem_sdiff.mp hw).1
    have hw_notV9o := (mem_sdiff.mp hw).2
    have hwB5 := (mem_sdiff.mp (mem_erase.mp (mem_sdiff.mp hwUout).1).2).2
    have hwu := (mem_erase.mp (mem_sdiff.mp hwUout).1).1
    have hwL2 := (mem_sdiff.mp hwUout).2
    have hwb12 : w ∈ b₁ ∨ w ∈ b₂ := by
      rw [hL2u_eq] at hwL2
      by_contra h; exact hwL2 (mem_sdiff.mpr ⟨mem_univ _, Finset.notMem_union.mpr (not_or.mp h)⟩)
    have hbi_notG : ∀ {bi} (hbi : bi ∈ L3 L), c3 ⟨bi, hbi⟩ ∉ Gu → bi ∉ G_blks := fun _ hnot hbG => by
      have hcb := (mem_filter.mp hbG).2.choose_spec
      exact hnot hcb
    have hd_cap : ∃ bi, bi ∈ L3 L ∧ w ∈ bi ∧ bi ∉ G_blks := by
      rcases hwb12 with h1 | h2
      · exact ⟨b₁, hb1L3, h1, hbi_notG hb1L3 (fun h => (mem_sdiff.mp h).2 (by
          rw [hbc_u]
          exact mem_insert_self _ _))⟩
      · exact ⟨b₂, hb2L3, h2, hbi_notG hb2L3 (fun h => (mem_sdiff.mp h).2 (by
          rw [hbc_u]
          exact Finset.mem_insert_of_mem (mem_singleton_self _)))⟩
    obtain ⟨bi, hbiL3, hwbi, hbi_notG⟩ := hd_cap
    have hsub : insert bi (G_blks.filter fun b => w ∈ b) ⊆ (L3 L).filter fun b => w ∈ b := fun b hb => by
      rcases mem_insert.mp hb with rfl | hb'
      · exact mem_filter.mpr ⟨hbiL3, hwbi⟩
      · exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp (mem_filter.mp hb').1).1, (mem_filter.mp hb').2⟩
    have hnot_in : bi ∉ G_blks.filter fun b => w ∈ b := fun h => hbi_notG (mem_filter.mp h).1
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hnot_in] at hle
    change (G_blks.filter fun b => w ∈ b).card + 1 ≤ d3 L w at hle
    by_cases hw7 : deg2 L w = 7
    · rw [if_pos hw7]
      have hd2w := (blocks_of_deg2_eq_7_not_mem_B5 L hsize hlin hcov hle5 hn51 hB5 hB5c hwB5 hw7).1
      omega
    · rw [if_neg hw7]
      have hd5 : d3 L w ≤ 5 := by
        have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov w
        have hs2 := sdeg_ge_two_mul_d3 L w
        omega
      omega
  have hsum_Uout : ∑ b ∈ G_blks, (b ∩ U_out_act).card ≤ max_ao := by
    have hstep : ∑ b ∈ G_blks, (b ∩ U_out_act).card = ∑ w ∈ U_out_act, (G_blks.filter fun b => w ∈ b).card := by
      have s1 : ∀ b ∈ G_blks, (b ∩ U_out_act).card = ∑ w ∈ U_out_act, (if w ∈ b then 1 else 0) := fun b _ => by
        rw [← sum_filter, card_eq_sum_ones]; congr 1; ext w; simp [mem_inter, and_comm]
      rw [sum_congr rfl s1, sum_comm]
      refine sum_congr rfl fun w _ => by
        rw [← sum_filter, card_eq_sum_ones]
    rw [hstep]
    have hV7_sub_act : V7_out ⊆ U_out_act := fun w hw => by
      have hwOut : w ∈ W_out := (mem_filter.mp hw).1
      have hwW : w ∈ W7p.erase u := (mem_sdiff.mp hwOut).1
      have hwu : w ≠ u := (mem_erase.mp hwW).1
      have hwUex : w ∈ U_ex :=
        mem_erase.mpr ⟨hwu, mem_sdiff.mpr ⟨mem_univ _, hW_out_no_B5 w hwOut⟩⟩
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hwUex, (mem_sdiff.mp hwOut).2⟩,
        fun h => disjoint_left.mp hW_out_disj.symm hw h⟩
    rw [← Finset.sum_sdiff hV7_sub_act]
    have h1 : ∑ w ∈ V7_out, (G_blks.filter fun b => w ∈ b).card ≤ n7o := by
      calc _ ≤ ∑ _w ∈ V7_out, 1 := sum_le_sum fun w hw => by
            have := hU_out_act_sub1 w (hV7_sub_act hw); rwa [if_pos (mem_filter.mp hw).2] at this
        _ = n7o := by simp [n7o]
    have h2 : ∑ w ∈ U_out_act \ V7_out, (G_blks.filter fun b => w ∈ b).card ≤ 4 * (4 - p₁ - p₂ - n9o - n7o) := by
      calc _ ≤ ∑ _w ∈ U_out_act \ V7_out, 4 := sum_le_sum fun w hw => by
            have h := hU_out_act_sub1 w (mem_sdiff.mp hw).1; split_ifs at h <;> omega
        _ = 4 * (U_out_act \ V7_out).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 4 * (4 - p₁ - p₂ - n9o - n7o) := by rw [card_sdiff_of_subset hV7_sub_act, hU_out_act_card]
    omega
  have hsum_S0_p : ∑ b ∈ G_blks, (b ∩ S₀).card.choose 2 ≤ (2 + p₁ + p₂ - m₁).choose 2 := by
    have hlin3 : ∀ A ∈ L3 L, ∀ B ∈ L3 L, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB hAB =>
      hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hAB
    have htot := sum_choose_two_inter_le_subset (L3 L) hlin3 S₀
    have hsub : G_blks ⊆ L3 L := fun _ hb => mem_of_mem_erase (mem_filter.mp hb).1
    rw [hS0_card] at htot
    exact (Finset.sum_le_sum_of_subset (f := fun b => (b ∩ S₀).card.choose 2) hsub).trans htot
  have hUact_part : ∀ b ∈ G_blks,
      (b ∩ (U_ex \ V9_out)).card = (b ∩ S₀).card + (b ∩ V9_in).card + (b ∩ U_out_act).card := fun b _ => by
    have h_eq : b ∩ (U_ex \ V9_out) = (b ∩ S₀) ∪ (b ∩ V9_in) ∪ (b ∩ U_out_act) := by
      ext x; simp only [mem_inter, mem_sdiff, mem_union, S₀, U_out_act, U_out]
      constructor
      · rintro ⟨hxb, hxUex, hxV9o⟩
        by_cases hxL2 : x ∈ L2u
        · have hxB5 : x ∉ B5 := (mem_sdiff.mp (mem_erase.mp hxUex).2).2
          by_cases hxV9i : x ∈ V9_in; exact Or.inl (Or.inr ⟨hxb, hxV9i⟩)
          exact Or.inl (Or.inl ⟨hxb, ⟨hxL2, hxB5⟩, hxV9i⟩)
        · exact Or.inr ⟨hxb, ⟨hxUex, hxL2⟩, hxV9o⟩
      · rintro ((⟨hxb, ⟨hxL2, hxB5⟩, _⟩ | ⟨hxb, hxV9i⟩) | ⟨hxb, ⟨hxUex, _⟩, hxV9o⟩)
        · have hxu : x ≠ u := fun h => by
            rw [hL2u_eq] at hxL2; exact (mem_sdiff.mp hxL2).2 (h ▸ mem_union_left _ hub1)
          have hxUex : x ∈ U_ex := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨mem_univ _, hxB5⟩⟩
          exact ⟨hxb, hxUex, fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hxL2⟩
        · have hxL2 := (mem_filter.mp hxV9i).2.1
          have hxu := (mem_erase.mp (mem_filter.mp hxV9i).1).1
          have hx9 := (mem_filter.mp hxV9i).2.2
          have hxB5 : x ∉ B5 := fun h => by
            have := (mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c h).1; omega
          exact ⟨hxb, mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨mem_univ _, hxB5⟩⟩,
            fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hxL2⟩
        · exact ⟨hxb, hxUex, hxV9o⟩
    have hd12 : Disjoint (b ∩ S₀) (b ∩ V9_in) := by
      rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hd12_3 : Disjoint ((b ∩ S₀) ∪ (b ∩ V9_in)) (b ∩ U_out_act) := by
      rw [disjoint_left]; intro x h1 h2
      have hx_notL2 := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h2).2).1).2
      rcases mem_union.mp h1 with h | h
      · exact hx_notL2 (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h).2).1).1
      · exact hx_notL2 (mem_filter.mp (mem_inter.mp h).2).2.1
    rw [h_eq, card_union_of_disjoint hd12_3, card_union_of_disjoint hd12]
  have hsum_notB_S0 : ∑ b ∈ G_blks.filter (fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB), (b ∩ S₀).card ≤
      (if cB ∈ Gu then 3 else 4) * (2 + p₁ + p₂ - m₁) := by
    let G_notB := G_blks.filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB
    have hswap : ∑ b ∈ G_notB, (b ∩ S₀).card = ∑ v ∈ S₀, (G_notB.filter fun b => v ∈ b).card := by
      have s1 : ∀ b ∈ G_notB, (b ∩ S₀).card = ∑ v ∈ S₀, (if v ∈ b then 1 else 0) := fun b _ => by
        rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [mem_inter, and_comm]
      rw [sum_congr rfl s1, sum_comm]
      refine sum_congr rfl fun v _ => by
        rw [← sum_filter, card_eq_sum_ones]
    rw [hswap]
    have hpt : ∀ v ∈ S₀, (G_notB.filter fun b => v ∈ b).card ≤ (if cB ∈ Gu then 3 else 4) := fun v hv => by
      have hinj : (G_notB.filter fun b => v ∈ b).card ≤ (Gu.erase cB).card := by
        refine card_le_card_of_injOn (fun b => by
          classical
          exact if h : ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB then c3 ⟨b, h.choose⟩ else cB) ?_ ?_
        · intro b hb
          rcases mem_filter.mp hb with ⟨hb1, hvb⟩
          rcases mem_filter.mp hb1 with ⟨hbG, hex⟩
          have hcbGu : c3 ⟨b, (mem_filter.mp hbG).2.choose⟩ ∈ Gu := (mem_filter.mp hbG).2.choose_spec
          try dsimp only
          rw [dif_pos hex]
          exact mem_erase.mpr ⟨hex.choose_spec, hcbGu⟩
        · intro a ha b hb heq
          rcases mem_filter.mp ha with ⟨ha1, hva⟩
          rcases mem_filter.mp hb with ⟨hb1, hvb⟩
          have exa := (mem_filter.mp ha1).2
          have exb := (mem_filter.mp hb1).2
          try dsimp only at heq
          rw [dif_pos exa, dif_pos exb] at heq
          by_contra hne
          exact hc3 ⟨a, exa.choose⟩ ⟨b, exb.choose⟩ (fun h => hne (congrArg Subtype.val h))
            ⟨v, mem_inter.mpr ⟨hva, hvb⟩⟩ heq
      have hcard_er : (Gu.erase cB).card = if cB ∈ Gu then 3 else 4 := by
        by_cases hcB : cB ∈ Gu
        · rw [if_pos hcB, card_erase_of_mem hcB, hGu4]
        · rw [if_neg hcB, erase_eq_of_notMem hcB, hGu4]
      omega
    calc ∑ v ∈ S₀, (G_notB.filter fun b => v ∈ b).card ≤ ∑ _v ∈ S₀, (if cB ∈ Gu then 3 else 4) :=
          sum_le_sum hpt
      _ = (if cB ∈ Gu then 3 else 4) * (2 + p₁ + p₂ - m₁) := by rw [sum_const, hS0_card, smul_eq_mul, mul_comm]
  have h_pt_C2 : ∀ b ∈ G_blks,
      (if ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB then (b ∩ L2_B5).card else 0) + (b ∩ S₀).card ≤
        (if ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB then (b ∩ S₀).card else 0) +
          (b ∩ S₀).card.choose 2 + (b ∩ V9_in).card + (b ∩ U_out_act).card := by
    intro b hb
    have hpart := hUact_part b hb
    by_cases hnotB : ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB
    · simp only [if_pos hnotB]
      have h2U := (hG_blks_U b hb).2.2.2 hnotB
      have hb_er := (mem_filter.mp hb).1
      have hbL3 := (mem_erase.mp hb_er).2
      have hbB5 := (mem_erase.mp hb_er).1
      have hB5_le1 : (b ∩ L2_B5).card ≤ 1 :=
        (card_le_card (Finset.inter_subset_inter_left (inter_subset_right : L2_B5 ⊆ B5))).trans
            (hlin b (mem_filter.mp hbL3).1 B5 (mem_filter.mp hB5).1 hbB5)
      have hgd : (b ∩ S₀).card + (b ∩ V9_in).card + (b ∩ U_out_act).card ≥ 2 := by omega
      by_cases hS0_ge2 : 2 ≤ (b ∩ S₀).card
      · have hch : 1 ≤ (b ∩ S₀).card.choose 2 := by
          have := Nat.choose_le_choose 2 hS0_ge2
          have h22 : Nat.choose 2 2 = 1 := by decide
          omega
        omega
      · omega
    · simp only [if_neg hnotB]
      have h2U := (hG_blks_U b hb).2.1
      have hb_er := (mem_filter.mp hb).1
      have hbL3 := (mem_erase.mp hb_er).2
      have hcB_eq : c3 ⟨b, hbL3⟩ = cB := by
        by_contra hne; exact hnotB ⟨hbL3, hne⟩
      have hb_Uex_sub : b ⊆ U_ex := by
        intro x hxb
        have hxu : x ≠ u := fun h => (hG_blks_U b hb).1 (h ▸ hxb)
        have hxB5 : x ∉ B5 := fun hxB => hc3 ⟨b, hbL3⟩ ⟨B5, hB5⟩
          (fun h => (mem_erase.mp hb_er).1 (congrArg Subtype.val h))
          ⟨x, mem_inter.mpr ⟨hxb, hxB⟩⟩ hcB_eq
        exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨mem_univ _, hxB5⟩⟩
      have hb3 : 3 ≤ (b ∩ (U_ex \ V9_out)).card := by
        have heq : b ∩ (U_ex \ V9_out) = b := by
          ext x; simp only [mem_inter, mem_sdiff]
          refine ⟨fun h => h.1, fun h => ⟨h, hb_Uex_sub h, disjoint_left.mp (hG_blks_U b hb).2.2.1 h⟩⟩
        rw [heq]; exact (mem_filter.mp hbL3).2
      have h_sum_ge3 : 3 ≤ (b ∩ S₀).card + (b ∩ V9_in).card + (b ∩ U_out_act).card := by omega
      have hch3 : ∀ a : ℕ, a ≤ 4 → a ≤ a.choose 2 + (3 - a) := fun a ha4 => by
        interval_cases a <;> decide
      have := hch3 (b ∩ S₀).card ((card_le_card inter_subset_left).trans (hle4 b hbL3 (mem_erase.mp hb_er).1))
      omega
  have hBound2 : LHS ≤ (if cB ∈ Gu then 5 - p₁ - p₂ else 0) +
      (if cB ∈ Gu then 3 else 4) * (2 + p₁ + p₂ - m₁) + (2 + p₁ + p₂ - m₁).choose 2 + m₁ + max_ao := by
    have hsum_pts : ∑ b ∈ G_blks, ((if ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB then (b ∩ L2_B5).card else 0) + (b ∩ S₀).card) ≤
        ∑ b ∈ G_blks, ((if ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB then (b ∩ S₀).card else 0) +
          (b ∩ S₀).card.choose 2 + (b ∩ V9_in).card + (b ∩ U_out_act).card) := sum_le_sum h_pt_C2
    have hsum_notB_split : ∑ b ∈ G_blks, (if ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB then (b ∩ S₀).card else 0) =
        ∑ b ∈ G_blks.filter (fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB), (b ∩ S₀).card := by
      rw [← sum_filter]
    have hLHS' := hLHS_blks
    simp only [sum_add_distrib] at hLHS'
    simp only [sum_add_distrib, hsum_notB_split] at hsum_pts
    omega
  by_cases hcB : cB ∈ Gu
  · simp only [if_pos hcB] at hBound1 hBound2
    have hspec := valid6_hcB_arith p₁ p₂ m₁ n9o n7o LHS hp1_le hp2_le hm1_le1
      hBound1 hBound2 hLHS_ge hV7p_sum_le4 hm1_n9_n7_le3 hm1_n0 hW_out_sum_le4 hm1_n_pos
    rcases hspec with ⟨hp1_eq, hp2_eq, hm1_0, hn9o_1, hn7o_0⟩
    have hthree : 5 - p₁ - p₂ = 3 := by omega
    have hV9_in_0 : V9_in = ∅ := card_eq_zero.mp hm1_0
    have hU_out_act1 : U_out_act.card = 1 := by omega
    have hS0_4 : S₀.card = 4 := by omega
    have hS0_ch : (2 + p₁ + p₂ - m₁).choose 2 = 6 := by
      rw [hp1_eq, hp2_eq, hm1_0]
      decide
    have hLHS_25 : 25 ≤ LHS := by omega
    let G_B := G_blks.filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = cB
    let G_notB := G_blks.filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB
    have hNotB_S0_le12 : ∑ b ∈ G_notB, (b ∩ S₀).card ≤ 12 := by
      simpa only [G_notB, if_pos hcB, hp1_eq, hp2_eq, hm1_0] using hsum_notB_S0
    have hG_part : G_blks = G_B ∪ G_notB := by
      ext b; simp only [G_B, G_notB, mem_union, mem_filter]
      constructor
      · intro hb
        obtain ⟨hbL3, _⟩ := (mem_filter.mp hb).2
        by_cases h : c3 ⟨b, hbL3⟩ = cB
        · exact Or.inl ⟨hb, hbL3, h⟩
        · exact Or.inr ⟨hb, hbL3, h⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hG_disj : Disjoint G_B G_notB := by
      rw [disjoint_left]; intro b h1 h2
      exact (mem_filter.mp h2).2.choose_spec ((mem_filter.mp h1).2.choose_spec)
    have hnotB_Uout : ∑ b ∈ G_notB, (b ∩ U_out_act).card ≤ 3 := by
      obtain ⟨z, hz⟩ := card_eq_one.mp hU_out_act1
      have hstep' : ∑ b ∈ G_notB, (b ∩ U_out_act).card = (G_notB.filter fun b => z ∈ b).card := by
        calc
          ∑ b ∈ G_notB, (b ∩ U_out_act).card =
              ∑ b ∈ G_notB, (if z ∈ b then 1 else 0) := by
            refine sum_congr rfl fun b _ => ?_
            rw [hz]
            by_cases hzb : z ∈ b <;> simp [hzb]
          _ = ∑ _b ∈ G_notB.filter (fun b => z ∈ b), 1 :=
            (sum_filter (s := G_notB) (fun b => z ∈ b) (fun _ => (1 : ℕ))).symm
          _ = (G_notB.filter fun b => z ∈ b).card := (card_eq_sum_ones _).symm
      rw [hstep']
      refine card_le_card_of_injOn (t := Gu.erase cB) (fun b => by
        classical
        exact if h : ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB then c3 ⟨b, h.choose⟩ else cB) ?_ ?_ |>.trans ?_
      · intro b hb
        rcases mem_filter.mp hb with ⟨hbG, hzb⟩
        obtain ⟨hbL3, hbGu⟩ := (mem_filter.mp (mem_filter.mp hbG).1).2
        have hex := (mem_filter.mp hbG).2
        try dsimp only
        rw [dif_pos hex]
        exact mem_erase.mpr ⟨hex.choose_spec, hbGu⟩
      · intro a ha b hb heq
        have exa := (mem_filter.mp (mem_filter.mp ha).1).2
        have exb := (mem_filter.mp (mem_filter.mp hb).1).2
        try dsimp only at heq
        rw [dif_pos exa, dif_pos exb] at heq
        by_contra hne
        exact hc3 ⟨a, exa.choose⟩ ⟨b, exb.choose⟩ (fun h => hne (congrArg Subtype.val h))
          ⟨z, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ heq
      · rw [card_erase_of_mem hcB, hGu4]
    have hGB_le1 : G_B.card ≤ 1 := by
      by_contra h2
      have hex2 : ∃ a ∈ G_B, ∃ b ∈ G_B, a ≠ b := one_lt_card.mp (by omega)
      rcases hex2 with ⟨ba, hba, bb, hbb, hbab⟩
      have hba_U : (ba ∩ (U_ex \ V9_out)).card ≥ 3 := by
        have hbG := (mem_filter.mp hba).1
        have hbL3 := (mem_filter.mp hbG).2.choose
        have hbB5 := (mem_erase.mp (mem_filter.mp hbG).1).1
        have hcb := (mem_filter.mp hba).2.choose_spec
        have hsubU : ba ⊆ U_ex \ V9_out := fun x hx => mem_sdiff.mpr
          ⟨mem_erase.mpr ⟨fun h => (hG_blks_U ba hbG).1 (h ▸ hx), mem_sdiff.mpr
            ⟨mem_univ _, fun hxB => hc3 ⟨ba, hbL3⟩ ⟨B5, hB5⟩ (fun h => hbB5 (congrArg Subtype.val h))
              ⟨x, mem_inter.mpr ⟨hx, hxB⟩⟩ hcb⟩⟩, disjoint_left.mp (hG_blks_U ba hbG).2.2.1 hx⟩
        rw [inter_eq_left.mpr hsubU]; exact (mem_filter.mp hbL3).2
      have hbb_U : (bb ∩ (U_ex \ V9_out)).card ≥ 3 := by
        have hbG := (mem_filter.mp hbb).1
        have hbL3 := (mem_filter.mp hbG).2.choose
        have hbB5 := (mem_erase.mp (mem_filter.mp hbG).1).1
        have hcb := (mem_filter.mp hbb).2.choose_spec
        have hsubU : bb ⊆ U_ex \ V9_out := fun x hx => mem_sdiff.mpr
          ⟨mem_erase.mpr ⟨fun h => (hG_blks_U bb hbG).1 (h ▸ hx), mem_sdiff.mpr
            ⟨mem_univ _, fun hxB => hc3 ⟨bb, hbL3⟩ ⟨B5, hB5⟩ (fun h => hbB5 (congrArg Subtype.val h))
              ⟨x, mem_inter.mpr ⟨hx, hxB⟩⟩ hcb⟩⟩, disjoint_left.mp (hG_blks_U bb hbG).2.2.1 hx⟩
        rw [inter_eq_left.mpr hsubU]; exact (mem_filter.mp hbL3).2
      have hdisj_ab : Disjoint (ba ∩ (U_ex \ V9_out)) (bb ∩ (U_ex \ V9_out)) := by
        refine Disjoint.mono inter_subset_left inter_subset_left ?_
        by_contra hnd; rw [Finset.not_disjoint_iff_nonempty_inter] at hnd
        exact hc3 ⟨ba, (mem_filter.mp hba).2.choose⟩ ⟨bb, (mem_filter.mp hbb).2.choose⟩
          (fun h => hbab (congrArg Subtype.val h)) hnd
          ((mem_filter.mp hba).2.choose_spec.trans (mem_filter.mp hbb).2.choose_spec.symm)
      have h6 := card_le_card (union_subset inter_subset_right inter_subset_right :
        (ba ∩ (U_ex \ V9_out)) ∪ (bb ∩ (U_ex \ V9_out)) ⊆ U_ex \ V9_out)
      rw [card_union_of_disjoint hdisj_ab, hU_act_card] at h6
      omega
    by_cases hGB0 : ∑ b ∈ G_B, (b ∩ U_out_act).card = 0
    ·
      have hsum_Uout3 : ∑ b ∈ G_blks, (b ∩ U_out_act).card ≤ 3 := by
        rw [hG_part, sum_union hG_disj]; omega
      have hsum_pts : LHS ≤ 3 + ∑ b ∈ G_blks, ((if ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB then (b ∩ S₀).card else 0) +
          (b ∩ S₀).card.choose 2 + (b ∩ V9_in).card + (b ∩ U_out_act).card) := by
        rw [hLHS_blks, if_pos hcB, hthree]
        exact Nat.add_le_add_left (sum_le_sum h_pt_C2) _
      have hsum_notB_split : ∑ b ∈ G_blks, (if ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB then (b ∩ S₀).card else 0) =
          ∑ b ∈ G_notB, (b ∩ S₀).card := by
        rw [← sum_filter]
      simp only [sum_add_distrib, hsum_notB_split] at hsum_pts
      rw [hS0_ch] at hsum_S0_p
      rw [hm1_0] at hsum_V9in
      omega
    · obtain ⟨bB, hbB, hbB_pos⟩ := exists_ne_zero_of_sum_ne_zero hGB0
      have hbB_eq : G_B = {bB} := eq_singleton_iff_unique_mem.mpr ⟨hbB, fun b hb => by
        by_contra hne
        have hex : ∃ a ∈ G_B, ∃ b' ∈ G_B, a ≠ b' := ⟨b, hb, bB, hbB, hne⟩
        have := (one_lt_card.mpr hex); omega⟩
      have hbBG := (mem_filter.mp hbB).1
      have hbBL3 := (mem_filter.mp hbBG).2.choose
      have hbB_B5 := (mem_erase.mp (mem_filter.mp hbBG).1).1
      have hbB_cb := (mem_filter.mp hbB).2.choose_spec
      have hbB_sub : bB ⊆ U_ex \ V9_out := fun x hx => mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨fun h => (hG_blks_U bB hbBG).1 (h ▸ hx), mem_sdiff.mpr
          ⟨mem_univ _, fun hxB => hc3 ⟨bB, hbBL3⟩ ⟨B5, hB5⟩ (fun h => hbB_B5 (congrArg Subtype.val h))
            ⟨x, mem_inter.mpr ⟨hx, hxB⟩⟩ hbB_cb⟩⟩, disjoint_left.mp (hG_blks_U bB hbBG).2.2.1 hx⟩
      have hbB_part : bB.card = (bB ∩ S₀).card + (bB ∩ U_out_act).card := by
        have h := hUact_part bB hbBG
        have hi : bB ∩ (U_ex \ V9_out) = bB := inter_eq_left.mpr hbB_sub
        have h9 : bB ∩ V9_in = ∅ := by rw [hV9_in_0, inter_empty]
        rw [hi, h9, card_empty, add_zero] at h; exact h
      have hbB_d1 : (bB ∩ U_out_act).card = 1 := by
        have h1 := card_le_card (inter_subset_right : bB ∩ U_out_act ⊆ U_out_act)
        omega
      have hbB_a23 : (bB ∩ S₀).card = 2 ∨ (bB ∩ S₀).card = 3 := by
        have h3 := (mem_filter.mp hbBL3).2
        have h4 := hle4 bB hbBL3 hbB_B5
        omega
      have hLHS_split_B : LHS = 3 + (bB ∩ S₀).card +
          ∑ b ∈ G_notB, ((b ∩ L2_B5).card + (b ∩ S₀).card) := by
        rw [hLHS_blks, if_pos hcB, hthree, hG_part, sum_union hG_disj, hbB_eq, sum_singleton]
        have hB_not : ¬ (∃ hb : bB ∈ L3 L, c3 ⟨bB, hb⟩ ≠ cB) := fun ⟨_, h⟩ => h hbB_cb
        rw [if_neg hB_not, zero_add]
        have hsum_notB : ∑ b ∈ G_notB, ((if ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB then (b ∩ L2_B5).card else 0) + (b ∩ S₀).card) =
            ∑ b ∈ G_notB, ((b ∩ L2_B5).card + (b ∩ S₀).card) :=
          sum_congr rfl fun b hb => by rw [if_pos (mem_filter.mp hb).2]
        rw [hsum_notB]; omega
      rcases hbB_a23 with haB2 | haB3
      ·
        have hpt_lin : ∀ b ∈ G_notB, 2 * ((b ∩ L2_B5).card + (b ∩ S₀).card) ≤
            3 * (b ∩ S₀).card + (b ∩ U_out_act).card := fun b hb => by
          have hbG := (mem_filter.mp hb).1
          have h2 := (hG_blks_U b hbG).2.2.2 (mem_filter.mp hb).2
          have hpart := hUact_part b hbG
          have h9 : b ∩ V9_in = ∅ := by rw [hV9_in_0, inter_empty]
          rw [h9, card_empty, add_zero] at hpart
          have hB5_le1 : (b ∩ L2_B5).card ≤ 1 :=
            (card_le_card (Finset.inter_subset_inter_left (inter_subset_right : L2_B5 ⊆ B5))).trans
                (hlin b (mem_filter.mp (mem_filter.mp hbG).2.choose).1 B5 (mem_filter.mp hB5).1
                  (mem_erase.mp (mem_filter.mp hbG).1).1)
          omega
        have h2sum : 2 * ∑ b ∈ G_notB, ((b ∩ L2_B5).card + (b ∩ S₀).card) ≤
            3 * ∑ b ∈ G_notB, (b ∩ S₀).card + ∑ b ∈ G_notB, (b ∩ U_out_act).card := by
          calc 2 * ∑ b ∈ G_notB, _ = ∑ b ∈ G_notB, 2 * ((b ∩ L2_B5).card + (b ∩ S₀).card) := mul_sum _ _ _
            _ ≤ ∑ b ∈ G_notB, (3 * (b ∩ S₀).card + (b ∩ U_out_act).card) := sum_le_sum hpt_lin
            _ = 3 * ∑ b ∈ G_notB, (b ∩ S₀).card + ∑ b ∈ G_notB, (b ∩ U_out_act).card := by
              rw [sum_add_distrib, ← mul_sum]
        omega
      ·
        have hchB : (bB ∩ S₀).card.choose 2 = 3 := by rw [haB3]; decide
        have hnotB_p : ∑ b ∈ G_notB, (b ∩ S₀).card.choose 2 ≤ 3 := by
          have hsub : G_notB ⊆ G_blks := Finset.filter_subset _ _
          have hsplit : ∑ b ∈ G_blks, (b ∩ S₀).card.choose 2 =
              (bB ∩ S₀).card.choose 2 + ∑ b ∈ G_notB, (b ∩ S₀).card.choose 2 := by
            rw [hG_part, sum_union hG_disj, hbB_eq, sum_singleton]
          rw [hsplit, hchB, hS0_ch] at hsum_S0_p
          omega
        have hpt_notB : ∀ b ∈ G_notB, (b ∩ L2_B5).card + (b ∩ S₀).card ≤
            (b ∩ S₀).card + (b ∩ S₀).card.choose 2 + (b ∩ U_out_act).card := fun b hb => by
          have hbG := (mem_filter.mp hb).1
          have h := h_pt_C2 b hbG
          simpa only [if_pos (mem_filter.mp hb).2, hV9_in_0, inter_empty, card_empty, add_zero] using h
        have hsum_notB := sum_le_sum hpt_notB
        simp only [sum_add_distrib] at hsum_notB hLHS_split_B
        omega
  ·
    simp only [if_neg hcB, zero_add] at hBound1 hBound2
    have hLHS_blks_notB : LHS = ∑ b ∈ G_blks, ((b ∩ L2_B5).card + (b ∩ S₀).card) := by
      rw [hLHS_blks, if_neg hcB, zero_add]
      refine sum_congr rfl fun b hb => ?_
      have hnotB : ∃ hbL3 : b ∈ L3 L, c3 ⟨b, hbL3⟩ ≠ cB :=
        ⟨(mem_filter.mp hb).2.choose, fun h => hcB (h ▸ (mem_filter.mp hb).2.choose_spec)⟩
      rw [if_pos hnotB]
    have hBound3 : 2 * LHS ≤ 12 * (2 + p₁ + p₂ - m₁) + m₁ + min max_ao (4 * (4 - p₁ - p₂ - n9o)) := by
      have hpt_lin : ∀ b ∈ G_blks, 2 * ((b ∩ L2_B5).card + (b ∩ S₀).card) ≤
          3 * (b ∩ S₀).card + (b ∩ V9_in).card + (b ∩ U_out_act).card := fun b hb => by
        have hnotB : ∃ hbL3 : b ∈ L3 L, c3 ⟨b, hbL3⟩ ≠ cB :=
          ⟨(mem_filter.mp hb).2.choose, fun h => hcB (h ▸ (mem_filter.mp hb).2.choose_spec)⟩
        have h2 := (hG_blks_U b hb).2.2.2 hnotB
        have hpart := hUact_part b hb
        have hB5_le1 : (b ∩ L2_B5).card ≤ 1 :=
          (card_le_card (Finset.inter_subset_inter_left (inter_subset_right : L2_B5 ⊆ B5))).trans
              (hlin b (mem_filter.mp (mem_filter.mp hb).2.choose).1 B5 (mem_filter.mp hB5).1
                (mem_erase.mp (mem_filter.mp hb).1).1)
        omega
      have h2sum : 2 * LHS ≤ 3 * ∑ b ∈ G_blks, (b ∩ S₀).card + ∑ b ∈ G_blks, (b ∩ V9_in).card +
          ∑ b ∈ G_blks, (b ∩ U_out_act).card := by
        rw [hLHS_blks_notB, mul_sum]
        calc ∑ b ∈ G_blks, 2 * ((b ∩ L2_B5).card + (b ∩ S₀).card)
            ≤ ∑ b ∈ G_blks, (3 * (b ∩ S₀).card + (b ∩ V9_in).card + (b ∩ U_out_act).card) := sum_le_sum hpt_lin
          _ = 3 * ∑ b ∈ G_blks, (b ∩ S₀).card + ∑ b ∈ G_blks, (b ∩ V9_in).card + ∑ b ∈ G_blks, (b ∩ U_out_act).card := by
            rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
      have hS0_all : ∑ b ∈ G_blks, (b ∩ S₀).card ≤ 4 * (2 + p₁ + p₂ - m₁) := by
        have heq : G_blks.filter (fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ cB) = G_blks :=
          Finset.filter_eq_self.mpr fun b hb =>
            ⟨(mem_filter.mp hb).2.choose, fun h => hcB (h ▸ (mem_filter.mp hb).2.choose_spec)⟩
        rw [← heq]; rw [if_neg hcB] at hsum_notB_S0; exact hsum_notB_S0
      have hU_out_alt : ∑ b ∈ G_blks, (b ∩ U_out_act).card ≤ 4 * (4 - p₁ - p₂ - n9o) := by
        have hstep : ∑ b ∈ G_blks, (b ∩ U_out_act).card = ∑ w ∈ U_out_act, (G_blks.filter fun b => w ∈ b).card := by
          have s1 : ∀ b ∈ G_blks, (b ∩ U_out_act).card = ∑ w ∈ U_out_act, (if w ∈ b then 1 else 0) := fun b _ => by
            rw [← sum_filter, card_eq_sum_ones]; congr 1; ext w; simp [mem_inter, and_comm]
          rw [sum_congr rfl s1, sum_comm]
          refine sum_congr rfl fun w _ => by
            rw [← sum_filter, card_eq_sum_ones]
        rw [hstep]
        calc ∑ w ∈ U_out_act, (G_blks.filter fun b => w ∈ b).card ≤ ∑ _w ∈ U_out_act, 4 :=
              sum_le_sum fun w hw => by have h := hU_out_act_sub1 w hw; split_ifs at h <;> omega
          _ = 4 * (4 - p₁ - p₂ - n9o) := by rw [sum_const, hU_out_act_card, smul_eq_mul, mul_comm]
      omega
    have hBound4 : m₁ = 0 → p₁ + p₂ + n9o = 4 → LHS ≤ 3 * (2 + p₁ + p₂ - m₁).choose 2 := fun hm0 hsum4 => by
      have hV9_0 : V9_in = ∅ := card_eq_zero.mp hm0
      have hUa_0 : U_out_act = ∅ := card_eq_zero.mp (by omega)
      have hpt3 : ∀ b ∈ G_blks, (b ∩ L2_B5).card + (b ∩ S₀).card ≤ 3 * (b ∩ S₀).card.choose 2 := fun b hb => by
        have hnotB : ∃ hbL3 : b ∈ L3 L, c3 ⟨b, hbL3⟩ ≠ cB :=
          ⟨(mem_filter.mp hb).2.choose, fun h => hcB (h ▸ (mem_filter.mp hb).2.choose_spec)⟩
        have h2 := (hG_blks_U b hb).2.2.2 hnotB
        have hpart := hUact_part b hb
        simp only [hV9_0, hUa_0, inter_empty, card_empty, add_zero] at hpart
        have ha2 : 2 ≤ (b ∩ S₀).card := by omega
        have ha4 : (b ∩ S₀).card ≤ 4 :=
          (card_le_card inter_subset_left).trans
            (hle4 b (mem_filter.mp hb).2.choose (mem_erase.mp (mem_filter.mp hb).1).1)
        have hB5_le1 : (b ∩ L2_B5).card ≤ 1 :=
          (card_le_card (Finset.inter_subset_inter_left (inter_subset_right : L2_B5 ⊆ B5))).trans
              (hlin b (mem_filter.mp (mem_filter.mp hb).2.choose).1 B5 (mem_filter.mp hB5).1
                (mem_erase.mp (mem_filter.mp hb).1).1)
        rcases Nat.lt_or_ge (b ∩ S₀).card 3 with ha_lt | ha_ge
        · have ha2' : (b ∩ S₀).card = 2 := by omega
          have hch : Nat.choose 2 2 = 1 := by decide
          rw [ha2', hch]; omega
        · rcases Nat.lt_or_ge (b ∩ S₀).card 4 with ha3_lt | ha4_ge
          · have ha3' : (b ∩ S₀).card = 3 := by omega
            have hch : Nat.choose 3 2 = 3 := by decide
            rw [ha3', hch]; omega
          · have ha4' : (b ∩ S₀).card = 4 := by omega
            have hch : Nat.choose 4 2 = 6 := by decide
            rw [ha4', hch]; omega
      have hsum3 := sum_le_sum hpt3
      rw [← hLHS_blks_notB, ← mul_sum] at hsum3
      omega
    exact valid6_not_hcB_arith p₁ p₂ m₁ n9o n7o LHS hp1_le hp2_le hm1_le1
      hBound1 hBound2 hBound3 hBound4 hLHS_ge hV7p_sum_le4 hm1_n9_n7_le3 hm1_n0 hW_out_sum_le4 hm1_n_pos

set_option maxHeartbeats 4000000 in
private lemma valid6_notB5_W1 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hnocol5 : ¬ ∃ c5 : ↑(L3 L) → Fin 5,
      ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c5 A ≠ c5 B)
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N : Fin 6 → Blocks) (hV89 : Valid89Match L c3 N)
    (u : Fin 12) (hu7 : deg2 L u = 7)
    (B5 : Block) (hB5 : B5 ∈ L3 L) (hB5c : B5.card = 5)
    (hGu_bad : ∀ v : Fin 12, ({u, v} : Block) ∈ L2 L →
      ((Finset.univ : Finset (Fin 6)) \ blockColors L c3 u) ⊆ badColors L c3 N v)
    (h_repl : ∀ (v m : Fin 12) (c : Fin 6), ({u, v} : Block) ∈ L2 L →
      c ∈ ((Finset.univ : Finset (Fin 6)) \ blockColors L c3 u) → ({v, m} : Block) ∈ N c →
      6 ≤ remDeg L N m ∧ m ∈ (Finset.univ.filter fun w : Fin 12 => 7 ≤ deg2 L w).erase u ∧
      (matchedColors N m).card ≤ deg2 L m - 6)
    (huB5 : u ∉ B5)
    (b₁ b₂ : Block) (hb1L3 : b₁ ∈ L3 L) (hb2L3 : b₂ ∈ L3 L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 3) (hb2c : b₂.card = 3) (hub1 : u ∈ b₁) (hub2 : u ∈ b₂)
    (hbu_all : ∀ b ∈ L3 L, u ∈ b → b = b₁ ∨ b = b₂)
    (hW1 : (Finset.univ.filter fun w : Fin 12 => 7 ≤ deg2 L w).card = 1) : False := by
  classical
  let Gu := (Finset.univ : Finset (Fin 6)) \ blockColors L c3 u
  let cB : Fin 6 := c3 ⟨B5, hB5⟩
  let W7p := Finset.univ.filter fun w : Fin 12 => 7 ≤ deg2 L w
  have huW7p : u ∈ W7p := mem_filter.mpr ⟨mem_univ _, by omega⟩
  let c₁ : Fin 6 := c3 ⟨b₁, hb1L3⟩
  let c₂ : Fin 6 := c3 ⟨b₂, hb2L3⟩
  have hc12 : c₁ ≠ c₂ := hc3 ⟨b₁, hb1L3⟩ ⟨b₂, hb2L3⟩ (fun h => hb12 (congrArg Subtype.val h)) ⟨u, mem_inter.mpr ⟨hub1, hub2⟩⟩
  have hbc_u : blockColors L c3 u = {c₁, c₂} := by
    ext c; simp only [blockColors, mem_image, mem_filter, mem_attach, true_and,
      mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨b, hbL3⟩, hub, rfl⟩
      rcases hbu_all b hbL3 hub with rfl | rfl <;> simp [c₁, c₂]
    · rintro (rfl | rfl)
      · exact ⟨⟨b₁, hb1L3⟩, hub1, rfl⟩
      · exact ⟨⟨b₂, hb2L3⟩, hub2, rfl⟩
  have hGu4 : Gu.card = 4 := by
    have hc := card_sdiff_add_card_inter (Finset.univ : Finset (Fin 6)) (blockColors L c3 u)
    simp only [univ_inter, card_fin] at hc
    change Gu.card + (blockColors L c3 u).card = 6 at hc
    rw [hbc_u, card_pair hc12] at hc; omega
  let L2u := Finset.univ.filter fun v => ({u, v} : Block) ∈ L2 L
  have hL2u_eq : L2u = Finset.univ \ (b₁ ∪ b₂) := by
    ext v; simp only [L2u, mem_filter, mem_univ, true_and, mem_sdiff, mem_union]
    constructor
    · intro hvL2 hmem
      rcases hmem with hv1 | hv2
      · by_cases hvu : v = u
        · subst hvu; have h2 : ({v, v} : Block).card = 2 := (mem_filter.mp hvL2).2
          rw [Finset.pair_eq_singleton, card_singleton] at h2; omega
        · exact no_L3_pair_of_L2 L hlin hvL2 b₁ hb1L3 hub1 hv1
      · by_cases hvu : v = u
        · subst hvu; have h2 : ({v, v} : Block).card = 2 := (mem_filter.mp hvL2).2
          rw [Finset.pair_eq_singleton, card_singleton] at h2; omega
        · exact no_L3_pair_of_L2 L hlin hvL2 b₂ hb2L3 hub2 hv2
    · intro hnot
      have huv : u ≠ v := fun h => hnot (Or.inl (h ▸ hub1))
      rcases pair_L2_or_L3 L hsize hlin hcov huv with hL2 | ⟨b, hbL3, hub, hvb⟩
      · exact hL2
      · exfalso; rcases hbu_all b hbL3 hub with rfl | rfl
        · exact hnot (Or.inl hvb)
        · exact hnot (Or.inr hvb)
  have hb12_inter : b₁ ∩ b₂ = {u} := (eq_of_subset_of_card_le
    (fun z hz => by rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hub1, hub2⟩)
    (by rw [card_singleton]; exact hlin b₁ (mem_filter.mp hb1L3).1 b₂ (mem_filter.mp hb2L3).1 hb12)).symm
  have hb1u2_5 : (b₁ ∪ b₂).card = 5 := by
    have hu := card_union_add_card_inter b₁ b₂
    rw [hb12_inter, card_singleton, hb1c, hb2c] at hu; omega
  have hL2u7 : L2u.card = 7 := by
    have hc := card_sdiff_add_card_inter (Finset.univ : Block) (b₁ ∪ b₂)
    simp only [univ_inter, card_fin] at hc
    rw [← hL2u_eq, hb1u2_5] at hc; omega
  have hb1_ne_B5 : b₁ ≠ B5 := fun h => huB5 (h ▸ hub1)
  have hb2_ne_B5 : b₂ ≠ B5 := fun h => huB5 (h ▸ hub2)
  let p₁ := (b₁ ∩ B5).card
  let p₂ := (b₂ ∩ B5).card
  have hp1_le : p₁ ≤ 1 := hlin b₁ (mem_filter.mp hb1L3).1 B5 (mem_filter.mp hB5).1 hb1_ne_B5
  have hp2_le : p₂ ≤ 1 := hlin b₂ (mem_filter.mp hb2L3).1 B5 (mem_filter.mp hB5).1 hb2_ne_B5
  have hb12_B5_disj : Disjoint (b₁ ∩ B5) (b₂ ∩ B5) := by
    rw [disjoint_left]; intro z hz1 hz2
    have hzu : z ∈ b₁ ∩ b₂ := mem_inter.mpr ⟨(mem_inter.mp hz1).1, (mem_inter.mp hz2).1⟩
    rw [hb12_inter, mem_singleton] at hzu
    exact huB5 (hzu ▸ (mem_inter.mp hz1).2)
  have hL2_B5_card : (L2u ∩ B5).card = 5 - p₁ - p₂ := by
    have heq1 : (b₁ ∪ b₂) ∩ B5 = (b₁ ∩ B5) ∪ (b₂ ∩ B5) := Finset.union_inter_distrib_right b₁ b₂ B5
    have hcard_int : ((b₁ ∪ b₂) ∩ B5).card = p₁ + p₂ := by
      rw [heq1, card_union_of_disjoint hb12_B5_disj]
    have heq2 : L2u ∩ B5 = B5 \ ((b₁ ∪ b₂) ∩ B5) := by
      rw [hL2u_eq]; ext x; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, fun h => h1 h.1⟩, fun ⟨h1, h2⟩ => ⟨fun h => h2 ⟨h, h1⟩, h1⟩⟩
    have hc := card_sdiff_add_card_inter B5 ((b₁ ∪ b₂) ∩ B5)
    have hi : B5 ∩ ((b₁ ∪ b₂) ∩ B5) = (b₁ ∪ b₂) ∩ B5 := inter_eq_right.mpr inter_subset_right
    rw [hi, hcard_int, hB5c] at hc
    rw [heq2]; omega
  have hL2_U_card : (L2u \ B5).card = 2 + p₁ + p₂ := by
    have hc := card_sdiff_add_card_inter L2u B5
    rw [hL2u7, hL2_B5_card] at hc; omega
  let U_ex := (Finset.univ \ B5).erase u
  have hUex6 : U_ex.card = 6 := by
    have hU7 : (Finset.univ \ B5).card = 7 := by
      have hc := card_sdiff_add_card_inter (Finset.univ : Block) B5
      simp only [univ_inter, card_fin] at hc; omega
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, huB5⟩), hU7]
  have hW7p_eq : W7p = {u} := by
    have hsub : ({u} : Block) ⊆ W7p := Finset.singleton_subset_iff.mpr huW7p
    change W7p.card = 1 at hW1
    exact (eq_of_subset_of_card_le hsub (by rw [hW1, card_singleton])).symm
  have h_no_N : ∀ v ∈ L2u, matchedColors N v ∩ Gu = ∅ := fun v hv => by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rcases mem_inter.mp hc with ⟨hmc, hcGu⟩
    obtain ⟨e, heNc, hve⟩ := (mem_filter.mp hmc).2
    have he2 : e.card = 2 := (mem_filter.mp (hV89.1.2.2 c e heNc).1).2
    obtain ⟨m, hme, hmv⟩ := exists_mem_ne (by omega : 1 < e.card) v
    have he_eq : ({v, m} : Block) = e := eq_of_subset_of_card_le
      (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      (by rw [card_pair hmv.symm, he2])
    have hm_er : m ∈ W7p.erase u :=
      (h_repl v m c (mem_filter.mp hv).2 hcGu (he_eq ▸ heNc)).2.1
    rw [hW7p_eq, Finset.erase_singleton] at hm_er
    exact notMem_empty _ hm_er
  have hGu_blks : ∀ v ∈ L2u, Gu ⊆ blockColors L c3 v := fun v hv c hcGu => by
    have hbad := hGu_bad v (mem_filter.mp hv).2 hcGu
    rcases mem_union.mp hbad with h | h
    · exact h
    · exfalso; have hmem : c ∈ matchedColors N v ∩ Gu := mem_inter.mpr ⟨h, hcGu⟩
      rw [h_no_N v hv] at hmem; exact notMem_empty _ hmem
  have hcB_in_Gu : cB ∈ Gu := by
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (L2u ∩ B5).card)
    have hwL2u := (mem_inter.mp hw).1
    have hwB5 := (mem_inter.mp hw).2
    have hd4 := (d3_le_4_of_mem_B5_L2 L hlin hB5 hB5c hwB5 (mem_filter.mp hwL2u).2).2
    by_contra hcB_not
    have hcB_mem : cB ∈ blockColors L c3 w := mem_image.mpr
      ⟨⟨B5, hB5⟩, mem_filter.mpr ⟨mem_attach _ _, hwB5⟩, rfl⟩
    have hsub : insert cB Gu ⊆ blockColors L c3 w :=
      insert_subset_iff.mpr ⟨hcB_mem, hGu_blks w hwL2u⟩
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hcB_not, hGu4, blockColors_card L c3 hc3 w] at hle
    omega
  let Gu' := Gu.erase cB
  have hGu'3 : Gu'.card = 3 := by rw [card_erase_of_mem hcB_in_Gu, hGu4]
  have hL2_B5_le3 : (L2u ∩ B5).card ≤ 3 := by
    by_contra h4
    obtain ⟨c, hcGu'⟩ := card_pos.mp (by omega : 0 < Gu'.card)
    have hcB_ne : c ≠ cB := (mem_erase.mp hcGu').1
    have hcGu := (mem_erase.mp hcGu').2
    let T4 := L2u ∩ B5
    change ¬T4.card ≤ 3 at h4
    let Bs := ((L3 L).erase B5).filter fun b =>
      (∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c) ∧ (b ∩ T4).Nonempty
    have hcover : T4 ⊆ Bs.biUnion (fun b => b ∩ B5) := fun w hw => by
      obtain ⟨⟨b, hb⟩, hwb, hcb⟩ := mem_image.mp (hGu_blks w (mem_inter.mp hw).1 hcGu)
      have hbne : b ≠ B5 := fun h => hcB_ne (by subst b; exact hcb.symm)
      have hmem := (mem_filter.mp hwb).2
      exact mem_biUnion.mpr ⟨b, mem_filter.mpr
        ⟨mem_erase.mpr ⟨hbne, hb⟩, ⟨hb, hcb⟩, ⟨w, mem_inter.mpr ⟨hmem, hw⟩⟩⟩,
        mem_inter.mpr ⟨hmem, (mem_inter.mp hw).2⟩⟩
    have hT_to_Bs : T4.card ≤ Bs.card := by
      calc
        T4.card ≤ (Bs.biUnion (fun b => b ∩ B5)).card := card_le_card hcover
        _ ≤ ∑ b ∈ Bs, (b ∩ B5).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ Bs, 1 := sum_le_sum fun b hb => by
          obtain ⟨hbne, hbL3⟩ := mem_erase.mp (mem_filter.mp hb).1
          exact hlin b (mem_filter.mp hbL3).1 B5 (mem_filter.mp hB5).1 hbne
        _ = Bs.card := by simp
    have hBs_disj : ∀ a ∈ Bs, ∀ b ∈ Bs, a ≠ b → Disjoint (a ∩ U_ex) (b ∩ U_ex) := by
      intro a ha b hb hab
      obtain ⟨haL3, hca⟩ := (mem_filter.mp ha).2.1
      obtain ⟨hbL3, hcb⟩ := (mem_filter.mp hb).2.1
      refine Disjoint.mono inter_subset_left inter_subset_left ?_
      by_contra hnd
      exact hc3 ⟨a, haL3⟩ ⟨b, hbL3⟩ (fun h => hab (congrArg Subtype.val h))
        (Finset.not_disjoint_iff_nonempty_inter.mp hnd) (hca.trans hcb.symm)
    have hBs_ge2 : ∀ b ∈ Bs, 2 ≤ (b ∩ U_ex).card := fun b hb => by
      obtain ⟨hbne, hbL3⟩ := mem_erase.mp (mem_filter.mp hb).1
      obtain ⟨w, hw⟩ := (mem_filter.mp hb).2.2
      obtain ⟨hwb, hwT⟩ := mem_inter.mp hw
      have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
      have h1 : (b ∩ B5).card ≤ 1 := hlin b (mem_filter.mp hbL3).1 B5 (mem_filter.mp hB5).1 hbne
      have hub : u ∉ b := fun hu => no_L3_pair_of_L2 L hlin (mem_filter.mp (mem_inter.mp hwT).1).2 b hbL3 hu hwb
      have hsub : b \ B5 ⊆ b ∩ U_ex := fun z hz => by
        rcases mem_sdiff.mp hz with ⟨hzb, hzB5⟩
        exact mem_inter.mpr ⟨hzb, mem_erase.mpr ⟨fun h => hub (h ▸ hzb), mem_sdiff.mpr ⟨mem_univ _, hzB5⟩⟩⟩
      have hc := card_sdiff_add_card_inter b B5
      exact (by omega : 2 ≤ (b \ B5).card).trans (card_le_card hsub)
    have hsum : 2 * Bs.card ≤ (Bs.biUnion fun b => b ∩ U_ex).card := by
      rw [card_biUnion hBs_disj]
      calc
        2 * Bs.card = ∑ _b ∈ Bs, 2 := by simp [sum_const, mul_comm]
        _ ≤ ∑ b ∈ Bs, (b ∩ U_ex).card := sum_le_sum hBs_ge2
    have hleU : (Bs.biUnion fun b => b ∩ U_ex).card ≤ 6 :=
      (card_le_card (Finset.biUnion_subset.mpr fun _ _ => inter_subset_right)).trans_eq hUex6
    omega
  have hp1_1 : p₁ = 1 := by omega
  have hp2_1 : p₂ = 1 := by omega
  have hL2_B5_eq3 : (L2u ∩ B5).card = 3 := by omega
  have hL2_U_eq4 : (L2u \ B5).card = 4 := by omega
  let C_B := ((L3 L).erase B5).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = cB
  have hCB_subU : ∀ b ∈ C_B, b ⊆ U_ex := fun b hb x hxb => by
    rcases mem_filter.mp hb with ⟨hb_er, hbL3, hcb⟩
    have hcB_ne_c12 : cB ∉ blockColors L c3 u := (mem_sdiff.mp hcB_in_Gu).2
    have hxu : x ≠ u := by
      rintro rfl; exact hcB_ne_c12 (mem_image.mpr ⟨⟨b, hbL3⟩, mem_filter.mpr ⟨mem_attach _ _, hxb⟩, hcb⟩)
    have hxB : x ∉ B5 := fun hxB => hc3 ⟨b, hbL3⟩ ⟨B5, hB5⟩
      (fun h => (mem_erase.mp hb_er).1 (congrArg Subtype.val h)) ⟨x, mem_inter.mpr ⟨hxb, hxB⟩⟩ hcb
    exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨mem_univ _, hxB⟩⟩
  have hCB_cov : L2u \ B5 ⊆ C_B.biUnion id := fun w hw => by
    have hwL2 := (mem_sdiff.mp hw).1
    have hwB5 := (mem_sdiff.mp hw).2
    have hcB_mem := hGu_blks w hwL2 hcB_in_Gu
    obtain ⟨⟨b, hbL3⟩, hwb, hcb⟩ := mem_image.mp hcB_mem
    have hbne : b ≠ B5 := fun h => hwB5 (h ▸ (mem_filter.mp hwb).2)
    exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hbne, hbL3⟩, hbL3, hcb⟩, (mem_filter.mp hwb).2⟩
  have hCB_6 : 6 ≤ ∑ b ∈ C_B, (b ∩ U_ex).card.choose 2 := by
    have hsum4 : 4 ≤ ∑ b ∈ C_B, b.card :=
      hL2_U_eq4 ▸ (card_le_card hCB_cov).trans Finset.card_biUnion_le
    rw [sum_congr rfl fun b hb => by rw [inter_eq_left.mpr (hCB_subU b hb)]]
    by_cases hC1 : C_B.card ≤ 1
    · have hc1 : C_B.card = 1 := by
        by_contra hne; have hc0 : C_B.card = 0 := by omega
        rw [card_eq_zero.mp hc0] at hsum4; simp at hsum4
      obtain ⟨b₀, hb₀⟩ := card_eq_one.mp hc1
      rw [hb₀, sum_singleton] at hsum4 ⊢
      have := Nat.choose_le_choose 2 hsum4
      have h42 : Nat.choose 4 2 = 6 := by decide
      omega
    · have hC2 : 2 ≤ C_B.card := by omega
      calc 6 = 3 * 2 := by decide
        _ ≤ 3 * C_B.card := by omega
        _ = ∑ _b ∈ C_B, 3 := by simp [sum_const, mul_comm]
        _ ≤ ∑ b ∈ C_B, b.card.choose 2 := sum_le_sum fun b hb => by
          have hb3 : 3 ≤ b.card := (mem_filter.mp (mem_erase.mp (mem_filter.mp hb).1).2).2
          have := Nat.choose_le_choose 2 hb3
          have h32 : Nat.choose 3 2 = 3 := by decide
          omega
  let Gu'_blks := ((L3 L).erase B5).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ∈ Gu'
  have get_c_blks : ∀ c ∈ Gu', ∃ b₁' b₂' b₃' : Block, b₁' ∈ Gu'_blks ∧ b₂' ∈ Gu'_blks ∧ b₃' ∈ Gu'_blks ∧
      b₁' ≠ b₂' ∧ b₁' ≠ b₃' ∧ b₂' ≠ b₃' ∧
      (∃ hb₁', c3 ⟨b₁', hb₁'⟩ = c) ∧ (∃ hb₂', c3 ⟨b₂', hb₂'⟩ = c) ∧ (∃ hb₃', c3 ⟨b₃', hb₃'⟩ = c) ∧
      (b₁' ∩ U_ex).card = 2 ∧ (b₂' ∩ U_ex).card = 2 ∧ (b₃' ∩ U_ex).card = 2 ∧
      (b₁' ∩ U_ex) ∪ (b₂' ∩ U_ex) ∪ (b₃' ∩ U_ex) = U_ex ∧
      ∀ b ∈ L3 L, (hb : b ∈ L3 L) → c3 ⟨b, hb⟩ = c → (b = b₁' ∨ b = b₂' ∨ b = b₃') := by
    intro c hcGu'
    have hcGu := (mem_erase.mp hcGu').2
    have hcB_ne := (mem_erase.mp hcGu').1
    have hnot_c_u : c ∉ blockColors L c3 u := (mem_sdiff.mp hcGu).2
    let Bcs := Gu'_blks.filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c
    have hinj : (L2u ∩ B5).card ≤ Bcs.card := by
      refine card_le_card_of_injOn (fun w => by
        classical
        exact if h : ∃ b ∈ Bcs, w ∈ b then Classical.choose h else B5) ?_ ?_
      · intro w hw
        obtain ⟨⟨b, hb⟩, hwb, hcb⟩ := mem_image.mp (hGu_blks w (mem_inter.mp hw).1 hcGu)
        have hbne : b ≠ B5 := fun h => hcB_ne (by subst h; exact hcb.symm)
        have ex : ∃ x ∈ Bcs, w ∈ x := ⟨b, mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hbne, hb⟩, hb, hcb ▸ hcGu'⟩, hb, hcb⟩,
          (mem_filter.mp hwb).2⟩
        try dsimp only
        rw [dif_pos ex]; exact (Classical.choose_spec ex).1
      · intro w₁ hw₁ w₂ hw₂ heq
        by_contra h12
        have ex1 : ∃ x ∈ Bcs, w₁ ∈ x := by
          obtain ⟨⟨b, hb⟩, hwb, hcb⟩ := mem_image.mp (hGu_blks w₁ (mem_inter.mp hw₁).1 hcGu)
          exact ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr
            ⟨fun h => hcB_ne (by subst h; exact hcb.symm), hb⟩, hb, hcb ▸ hcGu'⟩, hb, hcb⟩, (mem_filter.mp hwb).2⟩
        have ex2 : ∃ x ∈ Bcs, w₂ ∈ x := by
          obtain ⟨⟨b, hb⟩, hwb, hcb⟩ := mem_image.mp (hGu_blks w₂ (mem_inter.mp hw₂).1 hcGu)
          exact ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr
            ⟨fun h => hcB_ne (by subst h; exact hcb.symm), hb⟩, hb, hcb ▸ hcGu'⟩, hb, hcb⟩, (mem_filter.mp hwb).2⟩
        try dsimp only at heq
        rw [dif_pos ex1, dif_pos ex2] at heq
        let b₀ := Classical.choose ex1
        have hb₀_er := (mem_filter.mp (mem_filter.mp (Classical.choose_spec ex1).1).1).1
        have hw1b : w₁ ∈ b₀ := (Classical.choose_spec ex1).2
        have hw2b : w₂ ∈ b₀ := by
          change w₂ ∈ (Classical.choose ex1)
          rw [heq]
          exact (Classical.choose_spec ex2).2
        have hsub : ({w₁, w₂} : Block) ⊆ b₀ ∩ B5 := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_inter.mpr ⟨hw1b, (mem_inter.mp hw₁).2⟩
          · exact mem_inter.mpr ⟨hw2b, (mem_inter.mp hw₂).2⟩
        have h1 := hlin b₀ (mem_filter.mp (mem_erase.mp hb₀_er).2).1 B5 (mem_filter.mp hB5).1 (mem_erase.mp hb₀_er).1
        have hc := card_le_card hsub; rw [card_pair h12] at hc; omega
    have hBcs_disj : ∀ a ∈ Bcs, ∀ b ∈ Bcs, a ≠ b → Disjoint (a ∩ U_ex) (b ∩ U_ex) := fun a ha b hb hab => by
      refine Disjoint.mono inter_subset_left inter_subset_left ?_
      by_contra hnd; rw [Finset.not_disjoint_iff_nonempty_inter] at hnd
      obtain ⟨haL3, hca⟩ := (mem_filter.mp ha).2
      obtain ⟨hbL3, hcb⟩ := (mem_filter.mp hb).2
      exact hc3 ⟨a, haL3⟩ ⟨b, hbL3⟩ (fun h => hab (congrArg Subtype.val h)) hnd
        (hca.trans hcb.symm)
    have hBcs_ge2 : ∀ b ∈ ((L3 L).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c), 2 ≤ (b ∩ U_ex).card := fun b hb => by
      rcases mem_filter.mp hb with ⟨hbL3, _, hcb⟩
      have hbne : b ≠ B5 := fun h => hcB_ne (by subst h; exact hcb.symm)
      have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
      have h1 : (b ∩ B5).card ≤ 1 := hlin b (mem_filter.mp hbL3).1 B5 (mem_filter.mp hB5).1 hbne
      have hub : u ∉ b := fun hu => hnot_c_u (mem_image.mpr ⟨⟨b, hbL3⟩, mem_filter.mpr ⟨mem_attach _ _, hu⟩, hcb⟩)
      have hsub : b \ B5 ⊆ b ∩ U_ex := fun z hz => by
        rcases mem_sdiff.mp hz with ⟨hzb, hzB5⟩
        exact mem_inter.mpr ⟨hzb, mem_erase.mpr ⟨fun h => hub (h ▸ hzb), mem_sdiff.mpr ⟨mem_univ _, hzB5⟩⟩⟩
      have hc := card_sdiff_add_card_inter b B5
      exact (by omega : 2 ≤ (b \ B5).card).trans (card_le_card hsub)
    have hBcs_le3 : ∀ C0 : Blocks,
        (∀ b ∈ C0, ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c) → C0.card ≤ 3 := fun C0 hC0 => by
      have hC0_disj : ∀ a ∈ C0, ∀ b ∈ C0, a ≠ b → Disjoint (a ∩ U_ex) (b ∩ U_ex) := fun a ha b hb hab => by
        refine Disjoint.mono inter_subset_left inter_subset_left ?_
        by_contra hnd
        obtain ⟨haL3, hca⟩ := hC0 a ha
        obtain ⟨hbL3, hcb⟩ := hC0 b hb
        exact hc3 ⟨a, haL3⟩ ⟨b, hbL3⟩ (fun h => hab (congrArg Subtype.val h))
          (Finset.not_disjoint_iff_nonempty_inter.mp hnd) (hca.trans hcb.symm)
      have hsum2 : 2 * C0.card ≤ (C0.biUnion fun b => b ∩ U_ex).card := by
        rw [card_biUnion (fun a ha b hb hab => hC0_disj a ha b hb hab)]
        calc 2 * C0.card = ∑ _b ∈ C0, 2 := by simp [sum_const, mul_comm]
          _ ≤ ∑ b ∈ C0, (b ∩ U_ex).card := sum_le_sum fun b hb =>
            hBcs_ge2 b (mem_filter.mpr ⟨(hC0 b hb).1, hC0 b hb⟩)
      have hle6 : (C0.biUnion fun b => b ∩ U_ex).card ≤ 6 :=
        (card_le_card (Finset.biUnion_subset.mpr fun _ _ => inter_subset_right)).trans_eq hUex6
      omega
    have hBcs3 : Bcs.card = 3 := by
      have hle := hBcs_le3 Bcs fun b hb => (mem_filter.mp hb).2
      omega
    obtain ⟨b₁', b₂', b₃', h12', h13', h23', hBcseq⟩ := Finset.card_eq_three.mp hBcs3
    have hb1'm : b₁' ∈ Bcs := hBcseq ▸ by simp
    have hb2'm : b₂' ∈ Bcs := hBcseq ▸ by simp
    have hb3'm : b₃' ∈ Bcs := hBcseq ▸ by simp
    have hAll : ∀ b ∈ L3 L, (hb : b ∈ L3 L) → c3 ⟨b, hb⟩ = c → b = b₁' ∨ b = b₂' ∨ b = b₃' := by
      intro b hbL3 _ hcb
      have hbne : b ≠ B5 := fun h => hcB_ne (by subst h; exact hcb.symm)
      have hbBcs : b ∈ Bcs := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hbne, hbL3⟩, hbL3, hcb ▸ hcGu'⟩, hbL3, hcb⟩
      by_contra hnot
      have h4 := hBcs_le3 (insert b Bcs) (fun x hx => by
        rcases mem_insert.mp hx with rfl | hxB
        · exact ⟨hbL3, hcb⟩
        · exact (mem_filter.mp hxB).2)
      have hnb : b ∉ Bcs := fun h => by
        rw [hBcseq] at h; simp only [mem_insert, mem_singleton] at h; exact hnot h
      rw [card_insert_of_notMem hnb, hBcs3] at h4; omega
    have hge2_1 := hBcs_ge2 b₁' (mem_filter.mpr ⟨(mem_filter.mp hb1'm).2.choose, (mem_filter.mp hb1'm).2⟩)
    have hge2_2 := hBcs_ge2 b₂' (mem_filter.mpr ⟨(mem_filter.mp hb2'm).2.choose, (mem_filter.mp hb2'm).2⟩)
    have hge2_3 := hBcs_ge2 b₃' (mem_filter.mpr ⟨(mem_filter.mp hb3'm).2.choose, (mem_filter.mp hb3'm).2⟩)
    have hdisj12 := hBcs_disj b₁' hb1'm b₂' hb2'm h12'
    have hdisj13 := hBcs_disj b₁' hb1'm b₃' hb3'm h13'
    have hdisj23 := hBcs_disj b₂' hb2'm b₃' hb3'm h23'
    have hdisj123 : Disjoint (b₁' ∩ U_ex) ((b₂' ∩ U_ex) ∪ (b₃' ∩ U_ex)) := Finset.disjoint_union_right.mpr ⟨hdisj12, hdisj13⟩
    have hsubU : (b₁' ∩ U_ex) ∪ (b₂' ∩ U_ex) ∪ (b₃' ∩ U_ex) ⊆ U_ex :=
      union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
    have hsum_eq6 : (b₁' ∩ U_ex).card + (b₂' ∩ U_ex).card + (b₃' ∩ U_ex).card ≤ 6 := by
      have := card_le_card hsubU
      rw [Finset.union_assoc, card_union_of_disjoint hdisj123, card_union_of_disjoint hdisj23, hUex6] at this
      omega
    have hc1' : (b₁' ∩ U_ex).card = 2 := by omega
    have hc2' : (b₂' ∩ U_ex).card = 2 := by omega
    have hc3' : (b₃' ∩ U_ex).card = 2 := by omega
    have heqU : (b₁' ∩ U_ex) ∪ (b₂' ∩ U_ex) ∪ (b₃' ∩ U_ex) = U_ex := by
      apply eq_of_subset_of_card_le hsubU
      rw [Finset.union_assoc, card_union_of_disjoint hdisj123, card_union_of_disjoint hdisj23, hc1', hc2', hc3', hUex6]
    exact ⟨b₁', b₂', b₃', (mem_filter.mp hb1'm).1, (mem_filter.mp hb2'm).1, (mem_filter.mp hb3'm).1,
      h12', h13', h23', (mem_filter.mp hb1'm).2, (mem_filter.mp hb2'm).2, (mem_filter.mp hb3'm).2,
      hc1', hc2', hc3', heqU, hAll⟩
  have hGu'_pairs : 9 ≤ ∑ b ∈ Gu'_blks, (b ∩ U_ex).card.choose 2 := by
    have hpart : ∑ b ∈ Gu'_blks, (b ∩ U_ex).card.choose 2 =
        ∑ c ∈ Gu', ∑ b ∈ Gu'_blks.filter (fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c), (b ∩ U_ex).card.choose 2 := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext b; simp only [mem_biUnion, mem_filter, Gu'_blks]
        constructor
        · rintro ⟨hb1, hb2, hcs⟩; exact ⟨c3 ⟨b, hb2⟩, hcs, ⟨hb1, hb2, hcs⟩, hb2, rfl⟩
        · rintro ⟨c, hcGu', ⟨hb1, hb2, _⟩, _, rfl⟩; exact ⟨hb1, hb2, hcGu'⟩
      · intro c₁ _ c₂ _ h12'
        dsimp [Function.onFun]
        rw [disjoint_left]; intro b hb1 hb2
        rcases mem_filter.mp hb1 with ⟨_, _, heq1⟩
        rcases mem_filter.mp hb2 with ⟨_, _, heq2⟩
        exact h12' (heq1.symm.trans heq2)
    rw [hpart]
    calc 9 = ∑ _c ∈ Gu', 3 := by rw [sum_const, hGu'3]; decide
      _ ≤ ∑ c ∈ Gu', ∑ b ∈ Gu'_blks.filter (fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c), (b ∩ U_ex).card.choose 2 := by
        refine sum_le_sum fun c hcGu' => ?_
        obtain ⟨b₁', b₂', b₃', h1m, h2m, h3m, h12', h13', h23', h1c, h2c, h3c, hc1', hc2', hc3', _, _⟩ := get_c_blks c hcGu'
        let Bcs := Gu'_blks.filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c
        have hsub3 : ({b₁', b₂', b₃'} : Blocks) ⊆ Bcs := fun b hb => by
          simp only [mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨h1m, h1c⟩
          · exact mem_filter.mpr ⟨h2m, h2c⟩
          · exact mem_filter.mpr ⟨h3m, h3c⟩
        calc 3 = (2 : ℕ).choose 2 + (2 : ℕ).choose 2 + (2 : ℕ).choose 2 := by decide
          _ = (b₁' ∩ U_ex).card.choose 2 + (b₂' ∩ U_ex).card.choose 2 + (b₃' ∩ U_ex).card.choose 2 := by rw [hc1', hc2', hc3']
          _ = ∑ b ∈ ({b₁', b₂', b₃'} : Blocks), (b ∩ U_ex).card.choose 2 := by
            rw [Finset.sum_insert (by simp [h12', h13']), sum_pair h23', add_assoc]
          _ ≤ ∑ b ∈ Bcs, (b ∩ U_ex).card.choose 2 := Finset.sum_le_sum_of_subset hsub3
  have hdisj_CB_Gu' : Disjoint C_B Gu'_blks := by
    rw [disjoint_left]; intro b hb1 hb2
    obtain ⟨hbL3, hcol⟩ := (mem_filter.mp hb1).2
    obtain ⟨hbL3', hmem⟩ := (mem_filter.mp hb2).2
    change c3 ⟨b, hbL3⟩ ∈ Gu' at hmem
    rw [hcol] at hmem
    exact (mem_erase.mp hmem).1 rfl
  have hlin3 : ∀ A ∈ L3 L, ∀ B ∈ L3 L, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB hAB =>
    hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hAB
  have hU15 : ∑ b ∈ L3 L, (b ∩ U_ex).card.choose 2 ≤ 15 := by
    have := sum_choose_two_inter_le_subset (L3 L) hlin3 U_ex
    have hch : U_ex.card.choose 2 = 15 := by rw [hUex6]; decide
    omega
  have hC_no_c12 : ∀ c' : Fin 6, c' = c₁ ∨ c' = c₂ → ∀ b ∈ L3 L, (hb : b ∈ L3 L) →
      c3 ⟨b, hb⟩ = c' → b = b₁ ∨ b = b₂ := by
    intro c' hc' b hbL3 _ hcb
    by_contra hnot
    push Not at hnot
    have hb_ne_B5 : b ≠ B5 := fun h => by
      subst b
      have hcB_eq : cB = c' := hcb
      have hc'_mem : c' ∈ blockColors L c3 u := by rcases hc' with rfl | rfl <;> simp [hbc_u]
      exact (mem_sdiff.mp hcB_in_Gu).2 (hcB_eq.symm ▸ hc'_mem)
    have hub : u ∉ b := fun hu => by rcases hbu_all b hbL3 hu with rfl | rfl <;> tauto
    have h1 : (b ∩ B5).card ≤ 1 := hlin b (mem_filter.mp hbL3).1 B5 (mem_filter.mp hB5).1 hb_ne_B5
    have h3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
    have hsub : b \ B5 ⊆ b ∩ U_ex := fun z hz => by
      rcases mem_sdiff.mp hz with ⟨hzb, hzB5⟩
      exact mem_inter.mpr ⟨hzb, mem_erase.mpr ⟨fun h => hub (h ▸ hzb), mem_sdiff.mpr ⟨mem_univ _, hzB5⟩⟩⟩
    have hc := card_sdiff_add_card_inter b B5
    have h2 : 2 ≤ (b ∩ U_ex).card := (by omega : 2 ≤ (b \ B5).card).trans (card_le_card hsub)
    have hb_ch : 1 ≤ (b ∩ U_ex).card.choose 2 := by
      have := Nat.choose_le_choose 2 h2
      have h22 : Nat.choose 2 2 = 1 := by decide
      omega
    have hmem : c' ∈ blockColors L c3 u := by
      rcases hc' with rfl | rfl <;> simp [hbc_u]
    have hb_not_CB : b ∉ C_B := fun h => by
      obtain ⟨hbL3', hcol⟩ := (mem_filter.mp h).2
      change c3 ⟨b, hbL3⟩ = cB at hcol
      rw [hcb] at hcol
      exact (mem_sdiff.mp hcB_in_Gu).2 (hcol ▸ hmem)
    have hb_not_Gu' : b ∉ Gu'_blks := fun h => by
      obtain ⟨hbL3', hGu'⟩ := (mem_filter.mp h).2
      change c3 ⟨b, hbL3⟩ ∈ Gu' at hGu'
      rw [hcb] at hGu'
      exact (mem_sdiff.mp (mem_erase.mp hGu').2).2 hmem
    have hsub_all : insert b (C_B ∪ Gu'_blks) ⊆ L3 L := fun x hx => by
      rcases mem_insert.mp hx with rfl | hx'
      · exact hbL3
      · rcases mem_union.mp hx' with h | h <;> exact mem_of_mem_erase (mem_filter.mp h).1
    have hsum_all : ∑ x ∈ insert b (C_B ∪ Gu'_blks), (x ∩ U_ex).card.choose 2 ≤ 15 :=
      (Finset.sum_le_sum_of_subset hsub_all).trans hU15
    rw [Finset.sum_insert (Finset.notMem_union.mpr ⟨hb_not_CB, hb_not_Gu'⟩), sum_union hdisj_CB_Gu'] at hsum_all
    omega
  have hz₁_ex : ((b₁ \ B5).erase u).Nonempty := by
    have hc := card_sdiff_add_card_inter b₁ B5
    have hs : (b₁ \ B5).card = 2 := by rw [hb1c] at hc; omega
    have hu_in : u ∈ b₁ \ B5 := mem_sdiff.mpr ⟨hub1, huB5⟩
    rw [← card_pos, card_erase_of_mem hu_in, hs]; omega
  have hz₂_ex : ((b₂ \ B5).erase u).Nonempty := by
    have hc := card_sdiff_add_card_inter b₂ B5
    have hs : (b₂ \ B5).card = 2 := by rw [hb2c] at hc; omega
    have hu_in : u ∈ b₂ \ B5 := mem_sdiff.mpr ⟨hub2, huB5⟩
    rw [← card_pos, card_erase_of_mem hu_in, hs]; omega
  obtain ⟨z₁, hz₁⟩ := hz₁_ex
  obtain ⟨z₂, hz₂⟩ := hz₂_ex
  have hz1u : z₁ ≠ u := (mem_erase.mp hz₁).1
  have hz1b1 : z₁ ∈ b₁ := (mem_sdiff.mp (mem_erase.mp hz₁).2).1
  have hz1B5 : z₁ ∉ B5 := (mem_sdiff.mp (mem_erase.mp hz₁).2).2
  have hz2u : z₂ ≠ u := (mem_erase.mp hz₂).1
  have hz2b2 : z₂ ∈ b₂ := (mem_sdiff.mp (mem_erase.mp hz₂).2).1
  have hz2B5 : z₂ ∉ B5 := (mem_sdiff.mp (mem_erase.mp hz₂).2).2
  have hz12 : z₁ ≠ z₂ := fun h => by
    have : z₁ ∈ b₁ ∩ b₂ := mem_inter.mpr ⟨hz1b1, h ▸ hz2b2⟩
    rw [hb12_inter, mem_singleton] at this
    exact hz1u this
  have hc_sep : ∃ c ∈ Gu', ∃ Ba Bb Bc : Block,
      Ba ∈ Gu'_blks ∧ Bb ∈ Gu'_blks ∧ Bc ∈ Gu'_blks ∧
      Ba ≠ Bb ∧ Ba ≠ Bc ∧ Bb ≠ Bc ∧
      (∃ hBa, c3 ⟨Ba, hBa⟩ = c) ∧ (∃ hBb, c3 ⟨Bb, hBb⟩ = c) ∧ (∃ hBc, c3 ⟨Bc, hBc⟩ = c) ∧
      z₁ ∈ Ba ∧ z₂ ∉ Ba ∧ z₂ ∈ Bb ∧ z₁ ∉ Bb ∧ z₁ ∉ Bc ∧ z₂ ∉ Bc ∧
      ∀ b ∈ L3 L, (hb : b ∈ L3 L) → c3 ⟨b, hb⟩ = c → (b = Ba ∨ b = Bb ∨ b = Bc) := by
    let Bad := Gu'.filter fun c => ∃ b ∈ L3 L, z₁ ∈ b ∧ z₂ ∈ b ∧ ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c
    have hBad1 : Bad.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro c_a hca c_b hcb
      obtain ⟨ba, hbaL3, hz1a, hz2a, _, hca_eq⟩ := (mem_filter.mp hca).2
      obtain ⟨bb, hbbL3, hz1b, hz2b, _, hcb_eq⟩ := (mem_filter.mp hcb).2
      have hba_eq : ba = bb := by
        by_contra hne
        have hsub : ({z₁, z₂} : Block) ⊆ ba ∩ bb := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
        have h1 := hlin ba (mem_filter.mp hbaL3).1 bb (mem_filter.mp hbbL3).1 hne
        have hc := card_le_card hsub; rw [card_pair hz12] at hc; omega
      subst hba_eq; exact hca_eq.symm.trans hcb_eq
    have hgood_ex : (Gu' \ Bad).Nonempty := by
      have hc := card_sdiff_add_card_inter Gu' Bad
      have hi : Gu' ∩ Bad = Bad := inter_eq_right.mpr (Finset.filter_subset _ _)
      rw [hi, hGu'3] at hc; rw [← card_pos]; omega
    obtain ⟨c, hc⟩ := hgood_ex
    rcases mem_sdiff.mp hc with ⟨hcGu', hcNotBad⟩
    obtain ⟨b₁', b₂', b₃', h1m, h2m, h3m, h12', h13', h23', h1c, h2c, h3c, hc1', hc2', hc3', heqU, hAll⟩ := get_c_blks c hcGu'
    have hz1Uex : z₁ ∈ U_ex := mem_erase.mpr ⟨hz1u, mem_sdiff.mpr ⟨mem_univ _, hz1B5⟩⟩
    have hz2Uex : z₂ ∈ U_ex := mem_erase.mpr ⟨hz2u, mem_sdiff.mpr ⟨mem_univ _, hz2B5⟩⟩
    have hno12 : ∀ b ∈ L3 L, (hb : b ∈ L3 L) → c3 ⟨b, hb⟩ = c → ¬ (z₁ ∈ b ∧ z₂ ∈ b) := by
      intro b hbL3 _ hcb hboth
      exact hcNotBad (mem_filter.mpr ⟨hcGu', b, hbL3, hboth.1, hboth.2, hbL3, hcb⟩)
    have hz1_in : z₁ ∈ b₁' ∨ z₁ ∈ b₂' ∨ z₁ ∈ b₃' := by
      rw [← heqU] at hz1Uex
      simp only [mem_union, mem_inter] at hz1Uex
      rcases hz1Uex with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> tauto
    have hz2_in : z₂ ∈ b₁' ∨ z₂ ∈ b₂' ∨ z₂ ∈ b₃' := by
      rw [← heqU] at hz2Uex
      simp only [mem_union, mem_inter] at hz2Uex
      rcases hz2Uex with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> tauto
    have check_sep : ∀ (X Y Z : Block),
        X ∈ Gu'_blks → Y ∈ Gu'_blks → Z ∈ Gu'_blks →
        X ≠ Y → X ≠ Z → Y ≠ Z →
        (∃ hX, c3 ⟨X, hX⟩ = c) → (∃ hY, c3 ⟨Y, hY⟩ = c) → (∃ hZ, c3 ⟨Z, hZ⟩ = c) →
        z₁ ∈ X → z₂ ∈ Y →
        (∀ b ∈ L3 L, (hb : b ∈ L3 L) → c3 ⟨b, hb⟩ = c → (b = X ∨ b = Y ∨ b = Z)) →
        ∃ Ba Bb Bc : Block,
          Ba ∈ Gu'_blks ∧ Bb ∈ Gu'_blks ∧ Bc ∈ Gu'_blks ∧
          Ba ≠ Bb ∧ Ba ≠ Bc ∧ Bb ≠ Bc ∧
          (∃ hBa, c3 ⟨Ba, hBa⟩ = c) ∧ (∃ hBb, c3 ⟨Bb, hBb⟩ = c) ∧ (∃ hBc, c3 ⟨Bc, hBc⟩ = c) ∧
          z₁ ∈ Ba ∧ z₂ ∉ Ba ∧ z₂ ∈ Bb ∧ z₁ ∉ Bb ∧ z₁ ∉ Bc ∧ z₂ ∉ Bc ∧
          ∀ b ∈ L3 L, (hb : b ∈ L3 L) → c3 ⟨b, hb⟩ = c → (b = Ba ∨ b = Bb ∨ b = Bc) := by
      intro X Y Z hXm hYm hZm hXY hXZ hYZ hXc hYc hZc hz1X hz2Y hAll'
      have hz2X : z₂ ∉ X := fun h => hno12 X hXc.choose hXc.choose hXc.choose_spec ⟨hz1X, h⟩
      have hne_XY : X ≠ Y := fun h => hz2X (h ▸ hz2Y)
      have hdisj_XY : Disjoint X Y := by
        by_contra hnd; rw [Finset.not_disjoint_iff_nonempty_inter] at hnd
        exact hc3 ⟨X, hXc.choose⟩ ⟨Y, hYc.choose⟩ (fun h => hne_XY (congrArg Subtype.val h)) hnd
          (hXc.choose_spec.trans hYc.choose_spec.symm)
      have hdisj_XZ : Disjoint X Z := by
        by_contra hnd; rw [Finset.not_disjoint_iff_nonempty_inter] at hnd
        exact hc3 ⟨X, hXc.choose⟩ ⟨Z, hZc.choose⟩ (fun h => hXZ (congrArg Subtype.val h)) hnd
          (hXc.choose_spec.trans hZc.choose_spec.symm)
      have hdisj_YZ : Disjoint Y Z := by
        by_contra hnd; rw [Finset.not_disjoint_iff_nonempty_inter] at hnd
        exact hc3 ⟨Y, hYc.choose⟩ ⟨Z, hZc.choose⟩ (fun h => hYZ (congrArg Subtype.val h)) hnd
          (hYc.choose_spec.trans hZc.choose_spec.symm)
      exact ⟨X, Y, Z, hXm, hYm, hZm, hne_XY, hXZ, hYZ, hXc, hYc, hZc, hz1X, hz2X, hz2Y,
        disjoint_left.mp hdisj_XY hz1X, disjoint_left.mp hdisj_XZ hz1X,
        disjoint_left.mp hdisj_YZ hz2Y, hAll'⟩
    rcases hz1_in with h1x | h1y | h1z <;> rcases hz2_in with h2x | h2y | h2z
    · exact absurd ⟨h1x, h2x⟩ (hno12 b₁' h1c.choose h1c.choose h1c.choose_spec)
    · exact ⟨c, hcGu', check_sep b₁' b₂' b₃' h1m h2m h3m h12' h13' h23' h1c h2c h3c h1x h2y hAll⟩
    · exact ⟨c, hcGu', check_sep b₁' b₃' b₂' h1m h3m h2m h13' h12' h23'.symm h1c h3c h2c h1x h2z
        (fun b hb hbb hcb => by rcases hAll b hb hbb hcb with rfl | rfl | rfl <;> tauto)⟩
    · exact ⟨c, hcGu', check_sep b₂' b₁' b₃' h2m h1m h3m h12'.symm h23' h13' h2c h1c h3c h1y h2x
        (fun b hb hbb hcb => by rcases hAll b hb hbb hcb with rfl | rfl | rfl <;> tauto)⟩
    · exact absurd ⟨h1y, h2y⟩ (hno12 b₂' h2c.choose h2c.choose h2c.choose_spec)
    · exact ⟨c, hcGu', check_sep b₂' b₃' b₁' h2m h3m h1m h23' h12'.symm h13'.symm h2c h3c h1c h1y h2z
        (fun b hb hbb hcb => by rcases hAll b hb hbb hcb with rfl | rfl | rfl <;> tauto)⟩
    · exact ⟨c, hcGu', check_sep b₃' b₁' b₂' h3m h1m h2m h13'.symm h23'.symm h12' h3c h1c h2c h1z h2x
        (fun b hb hbb hcb => by rcases hAll b hb hbb hcb with rfl | rfl | rfl <;> tauto)⟩
    · exact ⟨c, hcGu', check_sep b₃' b₂' b₁' h3m h2m h1m h23'.symm h13'.symm h12'.symm h3c h2c h1c h1z h2y
        (fun b hb hbb hcb => by rcases hAll b hb hbb hcb with rfl | rfl | rfl <;> tauto)⟩
    · exact absurd ⟨h1z, h2z⟩ (hno12 b₃' h3c.choose h3c.choose h3c.choose_spec)
  obtain ⟨c, hcGu', Ba, Bb, Bc, hBam, hBbm, hBcm, hBab, hBac, hBbc, hBac', hBbc', hBcc',
    hz1Ba, hz2Ba, hz2Bb, hz1Bb, hz1Bc, hz2Bc, hc_all⟩ := hc_sep
  have hb1_inter_B : ∀ B ∈ Gu'_blks, B ∩ B5 ⊆ L2u ∩ B5 := fun B hB => by
    obtain ⟨hBL3, hcol⟩ := (mem_filter.mp hB).2
    obtain ⟨X, Y, Z, hXm, hYm, hZm, hXY, hXZ, hYZ, _, _, _, _, _, _, _, hAll⟩ :=
      get_c_blks (c3 ⟨B, hBL3⟩) hcol
    let F : Blocks := {X, Y, Z}
    have hF3 : F.card = 3 := by
      change ({X, Y, Z} : Blocks).card = 3
      rw [card_insert_of_notMem (by simp [hXY, hXZ]), card_pair hYZ]
    have hF_G : F ⊆ Gu'_blks := fun b hb => by
      simp only [F, mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> assumption
    have hcover : L2u ∩ B5 ⊆ F.biUnion (fun b => b ∩ B5) := fun v hv => by
      obtain ⟨b, hvb, hcolb⟩ := mem_image.mp
        (hGu_blks v (mem_inter.mp hv).1 (mem_erase.mp hcol).2)
      have hbF : b.1 ∈ F := by
        simpa only [F, mem_insert, mem_singleton] using hAll b.1 b.2 b.2 hcolb
      exact mem_biUnion.mpr ⟨b.1, hbF, mem_inter.mpr ⟨(mem_filter.mp hvb).2, (mem_inter.mp hv).2⟩⟩
    have hcard : (F.biUnion (fun b => b ∩ B5)).card ≤ (L2u ∩ B5).card := by
      calc
        (F.biUnion (fun b => b ∩ B5)).card ≤ ∑ b ∈ F, (b ∩ B5).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ F, 1 := sum_le_sum fun b hb => by
          have hb_er := (mem_filter.mp (hF_G hb)).1
          exact hlin b (mem_filter.mp (mem_erase.mp hb_er).2).1 B5
            (mem_filter.mp hB5).1 (mem_erase.mp hb_er).1
        _ = (L2u ∩ B5).card := by simp [hF3, hL2_B5_eq3]
    have heq := eq_of_subset_of_card_le hcover hcard
    have hBF : B ∈ F := by
      simpa only [F, mem_insert, mem_singleton] using hAll B hBL3 hBL3 rfl
    intro v hv
    rw [heq]
    exact mem_biUnion.mpr ⟨B, hBF, hv⟩
  have hb1_disj_Bc : ∀ X ∈ ({Ba, Bb, Bc} : Blocks), ∀ Y ∈ ({b₁, b₂} : Blocks),
      (X = Bb ∨ X = Bc → Y = b₁ → Disjoint X Y) ∧ (X = Ba → Y = b₂ → Disjoint X Y) := by
    intro X hX Y hY
    have hX_mem : X ∈ Gu'_blks := by
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl <;> assumption
    have hX_c : ∃ hb : X ∈ L3 L, c3 ⟨X, hb⟩ = c := by
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl <;> assumption
    have hcGu := (mem_erase.mp hcGu').2
    have hnot_u : c ∉ blockColors L c3 u := (mem_sdiff.mp hcGu).2
    have huX : u ∉ X := fun hu => hnot_u (mem_image.mpr
      ⟨⟨X, hX_c.choose⟩, mem_filter.mpr ⟨mem_attach _ _, hu⟩, hX_c.choose_spec⟩)
    have hb1_U : ∀ x ∈ b₁, x ∉ B5 → x = u ∨ x = z₁ := fun x hxb1 hxB5 => by
      have h11 : b₁ \ B5 = {u, z₁} := eq_of_subset_of_card_le
        (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mem_sdiff.mpr ⟨by assumption, by assumption⟩)
        (by have hc := card_sdiff_add_card_inter b₁ B5; rw [hb1c] at hc; rw [card_pair hz1u.symm]; omega) |>.symm
      have hm : x ∈ b₁ \ B5 := mem_sdiff.mpr ⟨hxb1, hxB5⟩
      rw [h11, mem_insert, mem_singleton] at hm; exact hm
    have hb2_U : ∀ x ∈ b₂, x ∉ B5 → x = u ∨ x = z₂ := fun x hxb2 hxB5 => by
      have h22 : b₂ \ B5 = {u, z₂} := eq_of_subset_of_card_le
        (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mem_sdiff.mpr ⟨by assumption, by assumption⟩)
        (by have hc := card_sdiff_add_card_inter b₂ B5; rw [hb2c] at hc; rw [card_pair hz2u.symm]; omega) |>.symm
      have hm : x ∈ b₂ \ B5 := mem_sdiff.mpr ⟨hxb2, hxB5⟩
      rw [h22, mem_insert, mem_singleton] at hm; exact hm
    refine ⟨?_, ?_⟩
    · rintro (hXB | hXC) hYb
      · rw [hXB, hYb, disjoint_left]; intro x hxB hxb1
        by_cases hxB5 : x ∈ B5
        · have := hb1_inter_B Bb hBbm (mem_inter.mpr ⟨hxB, hxB5⟩)
          rw [hL2u_eq] at this; exact (mem_sdiff.mp (mem_inter.mp this).1).2 (mem_union_left _ hxb1)
        · rcases hb1_U x hxb1 hxB5 with rfl | rfl
          · exact huX (hXB.symm ▸ hxB)
          · exact hz1Bb hxB
      · rw [hXC, hYb, disjoint_left]; intro x hxB hxb1
        by_cases hxB5 : x ∈ B5
        · have := hb1_inter_B Bc hBcm (mem_inter.mpr ⟨hxB, hxB5⟩)
          rw [hL2u_eq] at this; exact (mem_sdiff.mp (mem_inter.mp this).1).2 (mem_union_left _ hxb1)
        · rcases hb1_U x hxb1 hxB5 with rfl | rfl
          · exact huX (hXC.symm ▸ hxB)
          · exact hz1Bc hxB
    · intro hXA hYb
      rw [hXA, hYb, disjoint_left]; intro x hxA hxb2
      by_cases hxB5 : x ∈ B5
      · have := hb1_inter_B Ba hBam (mem_inter.mpr ⟨hxA, hxB5⟩)
        rw [hL2u_eq] at this; exact (mem_sdiff.mp (mem_inter.mp this).1).2 (mem_union_right _ hxb2)
      · rcases hb2_U x hxb2 hxB5 with rfl | rfl
        · exact huX (hXA.symm ▸ hxA)
        · exact hz2Ba hxA
  have hdisj_Ba_b2 := (hb1_disj_Bc Ba (by simp) b₂ (by simp)).2 rfl rfl
  have hdisj_Bb_b1 := (hb1_disj_Bc Bb (by simp) b₁ (by simp)).1 (Or.inl rfl) rfl
  have hdisj_Bc_b1 := (hb1_disj_Bc Bc (by simp) b₁ (by simp)).1 (Or.inr rfl) rfl
  let c3' : ↑(L3 L) → Fin 6 := fun b =>
    if b.1 = Ba then c₂ else if b.1 = Bb ∨ b.1 = Bc then c₁ else c3 b
  have hc3'_ne_c : ∀ b : ↑(L3 L), c3' b ≠ c := fun ⟨b, hbL3⟩ => by
    dsimp only [c3']
    have hc1_ne : c₁ ≠ c := fun h => (mem_sdiff.mp (mem_erase.mp hcGu').2).2 (by simp [hbc_u, h])
    have hc2_ne : c₂ ≠ c := fun h => (mem_sdiff.mp (mem_erase.mp hcGu').2).2 (by simp [hbc_u, h])
    split_ifs with h1 h2
    · exact hc2_ne
    · exact hc1_ne
    · intro heq; rcases hc_all b hbL3 hbL3 heq with rfl | rfl | rfl <;> tauto
  have hc3'_ok : ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B := by
    intro A B hAB hI
    have h_nondisj : ¬ Disjoint A.1 B.1 := Finset.not_disjoint_iff_nonempty_inter.mpr hI
    have hBbc : Disjoint Bb Bc := by
      by_contra hnd; rw [Finset.not_disjoint_iff_nonempty_inter] at hnd
      exact hc3 ⟨Bb, hBbc'.choose⟩ ⟨Bc, hBcc'.choose⟩ (fun h => hBbc (congrArg Subtype.val h)) hnd
        (hBbc'.choose_spec.trans hBcc'.choose_spec.symm)
    have check_c1 : ∀ X : ↑(L3 L), (X.1 = Bb ∨ X.1 = Bc) → X.1 ≠ Ba →
        ∀ Y : ↑(L3 L), Y.1 ≠ Ba → ¬ (Y.1 = Bb ∨ Y.1 = Bc) → X ≠ Y → (X.1 ∩ Y.1).Nonempty →
        c₁ ≠ c3 Y := by
      intro X hX _ Y _ _ hXY hI' heq
      have hYeq := hC_no_c12 c₁ (Or.inl rfl) Y.1 Y.2 Y.2 heq.symm
      rcases hYeq with hYb1 | hYb2
      · rw [hYb1] at hI'
        rcases hX with hXb | hXc
        · rw [hXb] at hI'
          exact Finset.not_disjoint_iff_nonempty_inter.mpr hI' hdisj_Bb_b1
        · rw [hXc] at hI'
          exact Finset.not_disjoint_iff_nonempty_inter.mpr hI' hdisj_Bc_b1
      · have : c₁ = c₂ := heq.trans (by subst hYb2; rfl)
        exact hc12 this
    have check_c2 : ∀ Y : ↑(L3 L), Y.1 ≠ Ba → ¬ (Y.1 = Bb ∨ Y.1 = Bc) → Ba ≠ Y.1 →
        (Ba ∩ Y.1).Nonempty → c₂ ≠ c3 Y := by
      intro Y _ _ _ hI' heq
      have hYeq := hC_no_c12 c₂ (Or.inr rfl) Y.1 Y.2 Y.2 heq.symm
      rcases hYeq with hYb1 | hYb2
      · have : c₂ = c₁ := heq.trans (by subst hYb1; rfl)
        exact hc12.symm this
      · rw [hYb2] at hI'; exact Finset.not_disjoint_iff_nonempty_inter.mpr hI' hdisj_Ba_b2
    by_cases hA1 : A.1 = Ba
    · by_cases hB1 : B.1 = Ba
      · exact False.elim (hAB (Subtype.ext (hA1.trans hB1.symm)))
      · by_cases hB2 : B.1 = Bb ∨ B.1 = Bc
        · simpa only [c3', if_pos hA1, if_neg hB1, if_pos hB2] using hc12.symm
        · have hABa : Ba ≠ B.1 := fun h => hAB (Subtype.ext (hA1.trans h))
          have hI' : (Ba ∩ B.1).Nonempty := hA1 ▸ hI
          simpa only [c3', if_pos hA1, if_neg hB1, if_neg hB2] using check_c2 B hB1 hB2 hABa hI'
    · by_cases hA2 : A.1 = Bb ∨ A.1 = Bc
      · by_cases hB1 : B.1 = Ba
        · simpa only [c3', if_neg hA1, if_pos hA2, if_pos hB1] using hc12
        · by_cases hB2 : B.1 = Bb ∨ B.1 = Bc
          · exfalso
            rcases hA2 with hA2 | hA2 <;> rcases hB2 with hB2 | hB2
            · exact hAB (Subtype.ext (hA2.trans hB2.symm))
            · apply h_nondisj
              rw [hA2, hB2]
              exact hBbc
            · apply h_nondisj
              rw [hA2, hB2]
              exact hBbc.symm
            · exact hAB (Subtype.ext (hA2.trans hB2.symm))
          · simpa only [c3', if_neg hA1, if_pos hA2, if_neg hB1, if_neg hB2] using
              check_c1 A hA2 hA1 B hB1 hB2 hAB hI
      · by_cases hB1 : B.1 = Ba
        · have hBAa : Ba ≠ A.1 := fun h => hAB (Subtype.ext (h.symm.trans hB1.symm))
          have hI' : (Ba ∩ A.1).Nonempty := by rw [← hB1, inter_comm]; exact hI
          simpa only [c3', if_neg hA1, if_neg hA2, if_pos hB1] using (check_c2 A hA1 hA2 hBAa hI').symm
        · by_cases hB2 : B.1 = Bb ∨ B.1 = Bc
          · have hI' : (B.1 ∩ A.1).Nonempty := by rwa [inter_comm]
            simpa only [c3', if_neg hA1, if_neg hA2, if_neg hB1, if_pos hB2] using
              (check_c1 B hB2 hB1 A hA1 hA2 hAB.symm hI').symm
          · simpa only [c3', if_neg hA1, if_neg hA2, if_neg hB1, if_neg hB2] using hc3 A B hAB hI
  apply hnocol5
  refine ⟨fun b => if h : (c3' b).val < c.val then ⟨(c3' b).val, by omega⟩
    else ⟨(c3' b).val - 1, by
      have hne : c3' b ≠ c := hc3'_ne_c b
      have : (c3' b).val ≠ c.val := fun he => hne (Fin.ext he)
      omega⟩, ?_⟩
  intro A B hAB hI heq
  have hneq := hc3'_ok A B hAB hI
  have hA := hc3'_ne_c A; have hB := hc3'_ne_c B
  have hAv : (c3' A).val ≠ c.val := fun he => hA (Fin.ext he)
  have hBv : (c3' B).val ≠ c.val := fun he => hB (Fin.ext he)
  have hABv : (c3' A).val ≠ (c3' B).val := fun he => hneq (Fin.ext he)
  simp only [Fin.ext_iff] at heq
  split_ifs at heq <;> simp only [Fin.val_mk] at heq <;> omega

set_option maxHeartbeats 4000000 in
private lemma n5_eq_1_exists_valid6 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn51 : (L.filter fun b => b.card = 5).card = 1)
    (hL35 : L.card ≤ 35)
    (hL3le : (L3 L).card ≤ 15)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    (hnocol5 : ¬ ∃ c5 : ↑(L3 L) → Fin 5,
      ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c5 A ≠ c5 B)
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ N : Fin 6 → Blocks, Valid6Match L c3 N := by
  have hex : ∃ k : ℕ, ∃ N : Fin 6 → Blocks, Valid89Match L c3 N ∧ excess6 L N = k := by
    obtain ⟨N₀, hV89⟩ := n5_eq_1_exists_valid89 L hsize hlin hcov hle5 hn51 hL35 hsupp hnocol5 c3 hc3
    exact ⟨excess6 L N₀, N₀, hV89, rfl⟩
  classical
  let kmin := Nat.find hex
  obtain ⟨N, hV89, hk⟩ := Nat.find_spec hex
  have hmin : ∀ N' : Fin 6 → Blocks, Valid89Match L c3 N' → kmin ≤ excess6 L N' :=
    fun N' hV' => Nat.find_min' hex ⟨N', hV', rfl⟩
  by_cases hk0 : kmin = 0
  · refine ⟨N, hV89.1, fun v => ?_⟩
    have hsum0 : ∑ w : Fin 12, (remDeg L N w - 6) = 0 := hk.trans hk0
    have := sum_eq_zero_iff.mp hsum0 v (mem_univ v)
    omega
  exfalso
  have hpos : 0 < ∑ v : Fin 12, (remDeg L N v - 6) := by change 0 < excess6 L N; rw [hk]; omega
  obtain ⟨u, _, hu_pos⟩ := exists_ne_zero_of_sum_ne_zero (by omega : ∑ v : Fin 12, (remDeg L N v - 6) ≠ 0)
  have hu_rem7 : 7 ≤ remDeg L N u := by omega
  have hu_deg_le : remDeg L N u ≤ deg2 L u := by have := remDeg_add_matched L hV89.1 u; omega
  have hu_lt8 : ¬ (8 ≤ deg2 L u) := fun h => by have := hV89.2 u h; omega
  have hu7 : deg2 L u = 7 := by omega
  have hu_rem_eq7 : remDeg L N u = 7 := by omega
  have hu_m0 : (matchedColors N u).card = 0 := by have := remDeg_add_matched L hV89.1 u; omega
  have hu_m_empty : matchedColors N u = ∅ := card_eq_zero.mp hu_m0
  have hu_bad_eq : badColors L c3 N u = blockColors L c3 u := by
    unfold badColors; rw [hu_m_empty, union_empty]
  let Gu := (Finset.univ : Finset (Fin 6)) \ blockColors L c3 u
  obtain ⟨B5, hB5_in⟩ := card_eq_one.mp hn51
  have hB5f : B5 ∈ L.filter fun b => b.card = 5 := hB5_in ▸ mem_singleton_self _
  have hB5c : B5.card = 5 := (mem_filter.mp hB5f).2
  have hB5 : B5 ∈ L3 L := mem_filter.mpr ⟨(mem_filter.mp hB5f).1, by omega⟩
  let cB : Fin 6 := c3 ⟨B5, hB5⟩
  have hle4 := L3_erase_pentad_card_le4 L hle5 hn51 hB5 hB5c
  have hV7p := V7p_bounds L hsize hlin hcov hle5 hn51 hL35 hsupp hB5 hB5c
  let W7p := Finset.univ.filter fun w : Fin 12 => 7 ≤ deg2 L w
  have huW7p : u ∈ W7p := mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hGu_bad : ∀ v : Fin 12, ({u, v} : Block) ∈ L2 L → Gu ⊆ badColors L c3 N v := by
    intro v hvL2 c hcGu
    have huv : u ≠ v := by
      intro h
      have h2 : ({u, v} : Block).card = 2 := (mem_filter.mp hvL2).2
      rw [h, Finset.pair_eq_singleton, card_singleton] at h2; omega
    have he_rem : ({u, v} : Block) ∈ remEdges L N := by
      refine mem_sdiff.mpr ⟨hvL2, fun hU => ?_⟩
      obtain ⟨c', _, hc'⟩ := mem_biUnion.mp hU
      have hmem : c' ∈ matchedColors N u := mem_filter.mpr ⟨mem_univ _, {u, v}, hc', by simp⟩
      rw [hu_m_empty] at hmem; exact notMem_empty _ hmem
    have hcu_not : c ∉ badColors L c3 N u := by rw [hu_bad_eq]; exact (mem_sdiff.mp hcGu).2
    by_contra hcv_not
    obtain ⟨hV', hrem'⟩ := insert_edge_ValidMatch L hV89.1 u v huv he_rem c hcu_not hcv_not
    let N' := fun i => if i = c then insert {u, v} (N c) else N i
    have hV89' : Valid89Match L c3 N' := ⟨hV', fun w hw8 => by
      rw [hrem' w]; have := hV89.2 w hw8; split_ifs <;> omega⟩
    have hsum_lt : excess6 L N' < excess6 L N := by
      unfold excess6
      rw [← add_sum_erase Finset.univ _ (mem_univ u),
          ← add_sum_erase Finset.univ _ (mem_univ u)]
      have hother : ∑ w ∈ Finset.univ.erase u, (remDeg L N' w - 6) ≤
          ∑ w ∈ Finset.univ.erase u, (remDeg L N w - 6) := by
        refine sum_le_sum fun w _ => ?_
        rw [hrem' w]; split_ifs <;> omega
      have hu' : remDeg L N' u = 6 := by rw [hrem' u]; simp [hu_rem_eq7]
      omega
    have := hmin N' hV89'; omega
  have h_repl : ∀ (v m : Fin 12) (c : Fin 6), ({u, v} : Block) ∈ L2 L →
      c ∈ Gu → ({v, m} : Block) ∈ N c →
      6 ≤ remDeg L N m ∧ m ∈ W7p.erase u ∧ (matchedColors N m).card ≤ deg2 L m - 6 := by
    intro v m c hvL2 hcGu hvm_in
    have huv : u ≠ v := by
      intro h; have h2 : ({u, v} : Block).card = 2 := (mem_filter.mp hvL2).2
      rw [h, Finset.pair_eq_singleton, card_singleton] at h2; omega
    have hvm : v ≠ m := by
      intro h
      have h2 : ({v, m} : Block).card = 2 := (mem_filter.mp (hV89.1.2.2 c _ hvm_in).1).2
      rw [h, Finset.pair_eq_singleton, card_singleton] at h2; omega
    have hum : u ≠ m := by
      intro h
      have hmem : c ∈ matchedColors N u := mem_filter.mpr ⟨mem_univ _, {v, m}, hvm_in, by simp [h]⟩
      rw [hu_m_empty] at hmem; exact notMem_empty _ hmem
    have he_rem : ({u, v} : Block) ∈ remEdges L N := mem_sdiff.mpr ⟨hvL2, fun hU => by
      obtain ⟨c', _, hc'⟩ := mem_biUnion.mp hU
      have hmem : c' ∈ matchedColors N u := mem_filter.mpr ⟨mem_univ _, {u, v}, hc', by simp⟩
      rw [hu_m_empty] at hmem; exact notMem_empty _ hmem⟩
    have hcu_not : c ∉ badColors L c3 N u := by rw [hu_bad_eq]; exact (mem_sdiff.mp hcGu).2
    obtain ⟨hV', hru, hrv, hrm, hro⟩ := replace_edge_ValidMatch L hV89.1 u v m huv hvm hum he_rem c hvm_in hcu_not
    let N' := fun i => if i = c then insert {u, v} ((N c).erase {v, m}) else N i
    have hm6 : 6 ≤ remDeg L N m := by
      by_contra hm_lt6
      have hm_le5 : remDeg L N m ≤ 5 := by omega
      have hV89' : Valid89Match L c3 N' := ⟨hV', fun w hw8 => by
        by_cases hwu : w = u
        · subst hwu; rw [hru]; omega
        · by_cases hwv : w = v
          · subst hwv; rw [hrv]; exact hV89.2 w hw8
          · by_cases hwm : w = m
            · subst hwm; rw [hrm]; omega
            · rw [hro w hwu hwv hwm]; exact hV89.2 w hw8⟩
      have hsum_lt : excess6 L N' < excess6 L N := by
        unfold excess6
        rw [← add_sum_erase Finset.univ _ (mem_univ u),
            ← add_sum_erase Finset.univ _ (mem_univ u)]
        have hm_in : m ∈ Finset.univ.erase u := mem_erase.mpr ⟨hum.symm, mem_univ _⟩
        rw [← add_sum_erase (Finset.univ.erase u) _ hm_in,
            ← add_sum_erase (Finset.univ.erase u) _ hm_in]
        have hrest : ∑ w ∈ (Finset.univ.erase u).erase m, (remDeg L N' w - 6) =
            ∑ w ∈ (Finset.univ.erase u).erase m, (remDeg L N w - 6) := by
          refine sum_congr rfl fun w hw => ?_
          have hwm : w ≠ m := (mem_erase.mp hw).1
          have hwu : w ≠ u := (mem_erase.mp (mem_of_mem_erase hw)).1
          by_cases hwv : w = v
          · subst hwv; rw [hrv]
          · rw [hro w hwu hwv hwm]
        rw [hru, hrm, hrest]
        omega
      have := hmin N' hV89'; omega
    have hm_pos : 1 ≤ (matchedColors N m).card := card_pos.mpr
      ⟨c, mem_filter.mpr ⟨mem_univ _, {v, m}, hvm_in, by simp⟩⟩
    have hm_add := remDeg_add_matched L hV89.1 m
    exact ⟨hm6, mem_erase.mpr ⟨hum.symm, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩, by omega⟩
  have hm_L2_V9 : ∀ m : Fin 12, ({u, m} : Block) ∈ L2 L →
      (∃ v c, ({u, v} : Block) ∈ L2 L ∧ c ∈ Gu ∧ ({v, m} : Block) ∈ N c) →
      deg2 L m = 9 := by
    intro m hmL2 ⟨v, c, hvL2, hcGu, hvm_in⟩
    have hm6 := (h_repl v m c hvL2 hcGu hvm_in).1
    have hmm := (h_repl v m c hvL2 hcGu hvm_in).2.2
    have hbad := hGu_bad m hmL2
    have hGu_le4 : 4 ≤ Gu.card := by
      have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov u
      have hd1 := d3_ge_one L hsupp u
      have hs2 := sdeg_ge_two_mul_d3 L u
      have hc := card_sdiff_add_card_inter (Finset.univ : Finset (Fin 6)) (blockColors L c3 u)
      simp only [univ_inter, card_fin] at hc
      rw [blockColors_card L c3 hc3 u] at hc
      change Gu.card + d3 L u = 6 at hc
      omega
    have h4le : 4 ≤ d3 L m + (deg2 L m - 6) := by
      calc 4 ≤ Gu.card := hGu_le4
        _ ≤ (badColors L c3 N m).card := card_le_card hbad
        _ = d3 L m + (matchedColors N m).card := badColors_card L hV89.1 hc3 m
        _ ≤ d3 L m + (deg2 L m - 6) := Nat.add_le_add_left hmm _
    have hm6 := (h_repl v m c hvL2 hcGu hvm_in).1
    have hrm := remDeg_add_matched L hV89.1 m
    have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov m
    have hs2 := sdeg_ge_two_mul_d3 L m
    have hd9 := deg2_le_9 L hsize hlin hcov hsupp m
    omega
  by_cases huB5 : u ∈ B5
  ·
    exact valid6_mem_B5 L hsize hlin hcov hL3le hsupp c3 hc3 N hV89 u hu7 B5 hB5 hB5c hle4 hV7p hGu_bad h_repl hm_L2_V9 huB5
  ·
    obtain ⟨hd2, b₁, b₂, hb1L3, hb2L3, hb12, hb1c, hb2c, hub1, hub2, hbu_all⟩ :=
      blocks_of_deg2_eq_7_not_mem_B5 L hsize hlin hcov hle5 hn51 hB5 hB5c huB5 hu7
    by_cases hW1 : W7p.card = 1
    · exact valid6_notB5_W1 L hsize hlin hcov hnocol5 c3 hc3 N hV89 u hu7 B5 hB5 hB5c
        hGu_bad h_repl huB5 b₁ b₂ hb1L3 hb2L3 hb12 hb1c hb2c hub1 hub2 hbu_all hW1
    ·
      exact valid6_notB5_W2 L hsize hlin hcov hle5 hn51 hsupp c3 hc3 N hV89 u hu7 hu_m_empty B5 hB5 hB5c hle4 hV7p hGu_bad h_repl hm_L2_V9 huB5 b₁ b₂ hb1L3 hb2L3 hb12 hb1c hb2c hub1 hub2 hbu_all hW1

/-! ## Case n_5 = 1: Step B (`solve_n5_eq_1`) -/

private lemma stepB_V9_0_pt_arith (c bB5 bB bR : ℕ)
    (hc34 : c = 3 ∨ c = 4) (hb5 : bB5 ≤ 1) (hsum : c = bB5 + bB + bR) :
    c.choose 2 - 1 ≤ 2 * bR.choose 2 + bB * (c - 1) ∧
    (1 ≤ bB → bB5 = 0 → c.choose 2 - 1 + 2 ≤ 2 * bR.choose 2 + bB * (c - 1)) := by
  have hbB : bB ≤ 4 := by omega
  have hbR : bR ≤ 4 := by omega
  rcases hc34 with rfl | rfl
  · refine ⟨?_, ?_⟩ <;> interval_cases bB <;> interval_cases bR <;> simp [Nat.choose] <;> omega
  · refine ⟨?_, ?_⟩ <;> interval_cases bB <;> interval_cases bR <;> simp [Nat.choose] <;> omega

private lemma stepB_V9_2_arith (v7 b6 : ℕ)
    (hv7 : v7 ≤ 1) (hb6 : b6 ≤ 2) (hpos : ¬ (v7 = 0 ∧ b6 = 0))
    (h : 22 ≤ 2 * (7 - (2 + v7 + b6)).choose 2 + (4 + 4 * v7 + 5 * b6)) : False := by
  interval_cases v7 <;> interval_cases b6 <;> simp_all [Nat.choose] <;> omega

set_option maxHeartbeats 4000000 in
private lemma solve_n5_eq_1 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn51 : (L.filter fun b => b.card = 5).card = 1)
    (hL35 : L.card ≤ 35)
    (hL3le : (L3 L).card ≤ 15)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    (hnocol5 : ¬ ∃ c5 : ↑(L3 L) → Fin 5,
      ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c5 A ≠ c5 B)
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hex : ∃ k : ℕ, ∃ N : Fin 6 → Blocks, Valid6Match L c3 N ∧ (T6 L N).card = k := by
    obtain ⟨N₀, hV6⟩ := n5_eq_1_exists_valid6 L hsize hlin hcov hle5 hn51 hL35 hL3le hsupp hnocol5 c3 hc3
    exact ⟨(T6 L N₀).card, N₀, hV6, rfl⟩
  classical
  let kmin := Nat.find hex
  obtain ⟨N, hV6, hTcard⟩ := Nat.find_spec hex
  have hmin : ∀ N' : Fin 6 → Blocks, Valid6Match L c3 N' → kmin ≤ (T6 L N').card :=
    fun N' hV' => Nat.find_min' hex ⟨N', hV', rfl⟩
  refine solve_from_Valid6_forest L hsize c3 hc3 N hV6 ?_
  intro B hBT6 hBne
  by_contra hno
  push Not at hno
  have hdegB : ∀ x ∈ B, 2 ≤ ((remEdges L N).filter fun e => x ∈ e ∧ e ⊆ B).card := fun x hx => hno x hx
  have h_edge_bad : ∀ u v : Fin 12, u ≠ v → ({u, v} : Block) ∈ remEdges L N →
      u ∈ B → v ∈ B → badColors L c3 N u ∪ badColors L c3 N v = Finset.univ := by
    intro u v huv he_rem huB hvB
    ext c
    simp only [mem_union, mem_univ, iff_true]
    by_contra hneither
    push Not at hneither
    obtain ⟨hV', hrem'⟩ := insert_edge_ValidMatch L hV6.1 u v huv he_rem c hneither.1 hneither.2
    let N' : Fin 6 → Blocks := fun i => if i = c then insert {u, v} (N c) else N i
    have hV6' : Valid6Match L c3 N' := by
      refine ⟨hV', ?_⟩
      intro w
      rw [hrem' w]
      have := hV6.2 w
      split_ifs <;> omega
    have huT6 : remDeg L N u = 6 := (mem_filter.mp (hBT6 huB)).2
    have hTsub : T6 L N' ⊆ (T6 L N).erase u := by
      intro w hw
      have hw6' := (mem_filter.mp hw).2
      rw [hrem' w] at hw6'
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      · rintro rfl; simp only [true_or, ↓reduceIte] at hw6'; omega
      · split_ifs at hw6' with hwu
        · exfalso; have := hV6.2 w; omega
        · exact hw6'
    have hlt : (T6 L N').card < kmin := by
      calc (T6 L N').card ≤ ((T6 L N).erase u).card := card_le_card hTsub
        _ < (T6 L N).card := Finset.card_erase_lt_of_mem (hBT6 huB)
        _ = kmin := hTcard
    exact Nat.not_le_of_gt hlt (hmin N' hV6')
  have h_edge_sum : ∀ u v : Fin 12, u ≠ v → ({u, v} : Block) ∈ remEdges L N →
      u ∈ B → v ∈ B → 6 ≤ (badColors L c3 N u).card + (badColors L c3 N v).card := by
    intro u v huv he huB hvB
    have hun := h_edge_bad u v huv he huB hvB
    calc 6 = (Finset.univ : Finset (Fin 6)).card := by simp
      _ = (badColors L c3 N u ∪ badColors L c3 N v).card := by rw [hun]
      _ ≤ (badColors L c3 N u).card + (badColors L c3 N v).card := card_union_le _ _
  have hB3 : 3 ≤ B.card := by
    obtain ⟨x, hxB⟩ := hBne
    have hx2 : 1 < ((remEdges L N).filter fun e => x ∈ e ∧ e ⊆ B).card := by
      have := hdegB x hxB; omega
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.mp hx2
    have h1 := mem_filter.mp he₁
    have h2 := mem_filter.mp he₂
    have he1c : e₁.card = 2 := (mem_filter.mp (mem_sdiff.mp h1.1).1).2
    have he2c : e₂.card = 2 := (mem_filter.mp (mem_sdiff.mp h2.1).1).2
    obtain ⟨y₁, hy₁e, hy₁x⟩ := exists_mem_ne (by omega : 1 < e₁.card) x
    obtain ⟨y₂, hy₂e, hy₂x⟩ := exists_mem_ne (by omega : 1 < e₂.card) x
    have hy₁₂ : y₁ ≠ y₂ := by
      rintro rfl
      apply hne
      apply eq_of_subset_of_card_le
      · intro z hz
        have heq : ({x, y₁} : Block) = e₁ :=
          eq_of_subset_of_card_le (by intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl; exact h1.2.1; exact hy₁e) (by rw [card_pair hy₁x.symm, he1c])
        rw [← heq] at hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> first | exact h2.2.1 | exact hy₂e
      · omega
    have hsub : ({x, y₁, y₂} : Block) ⊆ B := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hxB
      · exact h1.2.2 hy₁e
      · exact h2.2.2 hy₂e
    refine (le_trans ?_ (card_le_card hsub))
    rw [card_insert_of_notMem (by simp [hy₁x.symm, hy₂x.symm]), card_pair hy₁₂]
  have hB_nbrs : ∀ x ∈ B, ∃ y z, y ∈ B ∧ z ∈ B ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ({x, y} : Block) ∈ remEdges L N ∧ ({x, z} : Block) ∈ remEdges L N := by
    intro x hxB
    have hx2 : 1 < ((remEdges L N).filter fun e => x ∈ e ∧ e ⊆ B).card := by
      have := hdegB x hxB; omega
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.mp hx2
    have h1 := mem_filter.mp he₁
    have h2 := mem_filter.mp he₂
    have he1c : e₁.card = 2 := (mem_filter.mp (mem_sdiff.mp h1.1).1).2
    have he2c : e₂.card = 2 := (mem_filter.mp (mem_sdiff.mp h2.1).1).2
    obtain ⟨y, hye, hyx⟩ := exists_mem_ne (by omega : 1 < e₁.card) x
    obtain ⟨z, hze, hzx⟩ := exists_mem_ne (by omega : 1 < e₂.card) x
    have he1eq : e₁ = {x, y} := (eq_of_subset_of_card_le (by
      intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl; exact h1.2.1; exact hye) (by rw [card_pair hyx.symm, he1c])).symm
    have he2eq : e₂ = {x, z} := (eq_of_subset_of_card_le (by
      intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl; exact h2.2.1; exact hze) (by rw [card_pair hzx.symm, he2c])).symm
    have hyz : y ≠ z := by rintro rfl; exact hne (he1eq.trans he2eq.symm)
    exact ⟨y, z, h1.2.2 hye, h2.2.2 hze, hyx.symm, hzx.symm, hyz, he1eq ▸ h1.1, he2eq ▸ h2.1⟩
  obtain ⟨B5, hB5_in⟩ := card_eq_one.mp hn51
  have hB5f : B5 ∈ L.filter fun b => b.card = 5 := hB5_in ▸ mem_singleton_self _
  have hB5c : B5.card = 5 := (mem_filter.mp hB5f).2
  have hB5 : B5 ∈ L3 L := mem_filter.mpr ⟨(mem_filter.mp hB5f).1, by omega⟩
  have hV89_2 := V89_card_le_two L hsize hlin hcov hle5 hn51 hL35 hsupp hB5 hB5c
  have hV7p := V7p_bounds L hsize hlin hcov hle5 hn51 hL35 hsupp hB5 hB5c
  have hle4 := L3_erase_pentad_card_le4 L hle5 hn51 hB5 hB5c
  have h_bad_char : ∀ v ∈ B, 6 ≤ deg2 L v ∧ deg2 L v ≤ 9 ∧
      (badColors L c3 N v).card ≤ 4 ∧
      (deg2 L v = 9 → v ∉ B5 ∧ d3 L v = 1 ∧ (badColors L c3 N v).card = 4) ∧
      (deg2 L v = 8 → v ∉ B5 ∧ d3 L v = 1 ∧ (badColors L c3 N v).card = 3) ∧
      (deg2 L v = 7 → v ∉ B5 → d3 L v = 2 ∧ (badColors L c3 N v).card = 3) ∧
      (deg2 L v = 7 → v ∈ B5 → d3 L v = 1 ∧ (badColors L c3 N v).card = 2) ∧
      (deg2 L v = 6 → v ∉ B5 ∧ d3 L v = 2 ∧ (badColors L c3 N v).card = 2) := by
    intro v hvB
    have hvrem : remDeg L N v = 6 := (mem_filter.mp (hBT6 hvB)).2
    have hrm := remDeg_add_matched L hV6.1 v
    have hbc := badColors_card L hV6.1 hc3 v
    have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov v
    have hd9 := deg2_le_9 L hsize hlin hcov hsupp v
    have hd1 := d3_ge_one L hsupp v
    have hs2 := sdeg_ge_two_mul_d3 L v
    refine ⟨by omega, hd9, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · intro h9
      have hvU : v ∉ B5 := fun hvB5 => by
        have := (mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c hvB5).1; omega
      exact ⟨hvU, by omega, by omega⟩
    · intro h8
      have hvU : v ∉ B5 := fun hvB5 => by
        have := (mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c hvB5).1; omega
      exact ⟨hvU, by omega, by omega⟩
    · intro h7 hvU
      have hd2 := (blocks_of_deg2_eq_7_not_mem_B5 L hsize hlin hcov hle5 hn51 hB5 hB5c hvU h7).1
      exact ⟨hd2, by omega⟩
    · intro h7 hvB5
      have hd1' := (d3_eq_1_of_deg2_eq_7_mem_B5 L hsize hlin hcov hsupp hB5 hB5c hvB5 h7).1
      exact ⟨hd1', by omega⟩
    · intro h6
      obtain ⟨hvU, hd2, _⟩ := blocks_of_deg2_eq_6 L hsize hlin hcov hle5 hn51 hsupp hB5 hB5c h6
      exact ⟨hvU, hd2, by omega⟩
  let V9B := B.filter fun v => deg2 L v = 9
  have hV9B_le2 : V9B.card ≤ 2 := by
    have hsub : V9B ⊆ Finset.univ.filter fun v => 8 ≤ deg2 L v := fun v hv =>
      mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv).2; omega⟩
    exact (card_le_card hsub).trans hV89_2
  have hbad4_V9 : ∀ v ∈ B, 4 ≤ (badColors L c3 N v).card → deg2 L v = 9 := fun v hv h4 => by
    have hch := h_bad_char v hv
    by_cases hvB5 : v ∈ B5
    · rcases (by omega : deg2 L v = 6 ∨ deg2 L v = 7 ∨ deg2 L v = 8 ∨ deg2 L v = 9) with h6 | h7 | h8 | h9
      · have := hch.2.2.2.2.2.2.2 h6; omega
      · have := hch.2.2.2.2.2.2.1 h7 hvB5; omega
      · have := hch.2.2.2.2.1 h8; omega
      · exact h9
    · rcases (by omega : deg2 L v = 6 ∨ deg2 L v = 7 ∨ deg2 L v = 8 ∨ deg2 L v = 9) with h6 | h7 | h8 | h9
      · have := hch.2.2.2.2.2.2.2 h6; omega
      · have := hch.2.2.2.2.2.1 h7 hvB5; omega
      · have := hch.2.2.2.2.1 h8; omega
      · exact h9
  have hle2_nbrs_V9 : ∀ w ∈ B, (badColors L c3 N w).card = 2 →
      2 ≤ V9B.card ∧ (∀ v ∈ V9B, ({v, w} : Block) ∈ remEdges L N →
        badColors L c3 N v ∪ badColors L c3 N w = Finset.univ) := fun w hwB hwc => by
    obtain ⟨y, z, hyB, hzB, hwy, hwz, hyz, hey, hez⟩ := hB_nbrs w hwB
    have hy4 : 4 ≤ (badColors L c3 N y).card := by have := h_edge_sum w y hwy hey hwB hyB; omega
    have hz4 : 4 ≤ (badColors L c3 N z).card := by have := h_edge_sum w z hwz hez hwB hzB; omega
    have hyV9 : y ∈ V9B := mem_filter.mpr ⟨hyB, hbad4_V9 y hyB hy4⟩
    have hzV9 : z ∈ V9B := mem_filter.mpr ⟨hzB, hbad4_V9 z hzB hz4⟩
    have hc2 : 2 ≤ V9B.card := by
      refine (le_trans ?_ (card_le_card (insert_subset_iff.mpr ⟨hyV9, Finset.singleton_subset_iff.mpr hzV9⟩)))
      rw [card_pair hyz]
    exact ⟨hc2, fun v hvV9 hevw => h_edge_bad v w (fun h => by rw [h] at hevw; exact absurd (mem_filter.mp (mem_sdiff.mp hevw).1).2 (by simp)) hevw (mem_filter.mp hvV9).1 hwB⟩
  have hV9_cases : V9B.card = 0 ∨ V9B.card = 1 ∨ V9B.card = 2 := by omega
  rcases hV9_cases with hV9_0 | hV9_1 | hV9_2
  ·
    have hB_props : ∀ w ∈ B, w ∉ B5 ∧ (deg2 L w = 7 ∨ deg2 L w = 8) ∧ (badColors L c3 N w).card = 3 := fun w hw => by
      have hch := h_bad_char w hw
      have hw_notV9 : deg2 L w ≠ 9 := fun h => by
        have hm : w ∈ V9B := mem_filter.mpr ⟨hw, h⟩
        rw [card_eq_zero.mp hV9_0] at hm; exact notMem_empty _ hm
      have hnot2 : (badColors L c3 N w).card ≠ 2 := fun h2 => by
        have := (hle2_nbrs_V9 w hw h2).1; omega
      have hw78 : deg2 L w = 7 ∨ deg2 L w = 8 := by omega
      have hbad3 : (badColors L c3 N w).card = 3 := by
        by_cases hw5 : w ∈ B5
        · rcases hw78 with h7 | h8
          · have := hch.2.2.2.2.2.2.1 h7 hw5; omega
          · have := hch.2.2.2.2.1 h8; omega
        · rcases hw78 with h7 | h8
          · have := hch.2.2.2.2.2.1 h7 hw5; omega
          · have := hch.2.2.2.2.1 h8; omega
      have hwB5 : w ∉ B5 := fun hw5 => by
        rcases hw78 with h7 | h8
        · have := (hch.2.2.2.2.2.2.1 h7 hw5).2; omega
        · exact (hch.2.2.2.2.1 h8).1 hw5
      exact ⟨hwB5, hw78, hbad3⟩
    have hno_tri : ∀ a b c : Fin 12, a ∈ B → b ∈ B → c ∈ B → a ≠ b → a ≠ c → b ≠ c →
        ({a, b} : Block) ∈ remEdges L N → ({a, c} : Block) ∈ remEdges L N →
        ({b, c} : Block) ∈ remEdges L N → False := by
      intro a b c ha hb hc hab hac hbc eab eac ebc
      have hba := (hB_props a ha).2.2
      have hbb := (hB_props b hb).2.2
      have hbc' := (hB_props c hc).2.2
      have hdab : Disjoint (badColors L c3 N a) (badColors L c3 N b) := by
        have hu := h_edge_bad a b hab eab ha hb
        have huc := card_union_add_card_inter (badColors L c3 N a) (badColors L c3 N b)
        rw [hu, card_univ, Fintype.card_fin, hba, hbb] at huc
        exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
      have hdac : Disjoint (badColors L c3 N a) (badColors L c3 N c) := by
        have hu := h_edge_bad a c hac eac ha hc
        have huc := card_union_add_card_inter (badColors L c3 N a) (badColors L c3 N c)
        rw [hu, card_univ, Fintype.card_fin, hba, hbc'] at huc
        exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
      have hdbc : Disjoint (badColors L c3 N b) (badColors L c3 N c) := by
        have hu := h_edge_bad b c hbc ebc hb hc
        have huc := card_union_add_card_inter (badColors L c3 N b) (badColors L c3 N c)
        rw [hu, card_univ, Fintype.card_fin, hbb, hbc'] at huc
        exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
      have hle6 : (badColors L c3 N a ∪ badColors L c3 N b ∪ badColors L c3 N c).card ≤ 6 :=
        (Finset.card_le_univ _).trans (by simp)
      rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdac, hdbc⟩),
        card_union_of_disjoint hdab] at hle6
      omega
    have hB4_ge : 4 ≤ B.card := by
      obtain ⟨x, hxB⟩ := hBne
      obtain ⟨y, z, hyB, hzB, hxy, hxz, hyz, exy, exz⟩ := hB_nbrs x hxB
      obtain ⟨u₁, u₂, hu1B, hu2B, hyu1, hyu2, hu12, eyu1, eyu2⟩ := hB_nbrs y hyB
      have hu1z : u₁ ≠ z := fun h => hno_tri x y z hxB hyB hzB hxy hxz hyz exy exz (h ▸ eyu1)
      have hu2z : u₂ ≠ z := fun h => hno_tri x y z hxB hyB hzB hxy hxz hyz exy exz (h ▸ eyu2)
      have h_other : ∃ w ∈ B, w ≠ x ∧ w ≠ y ∧ w ≠ z := by
        by_cases h1x : u₁ = x
        · exact ⟨u₂, hu2B, fun h => hu12 (h1x.trans h.symm), hyu2.symm, hu2z⟩
        · exact ⟨u₁, hu1B, h1x, hyu1.symm, hu1z⟩
      obtain ⟨w, hwB, hwx, hwy, hwz⟩ := h_other
      have hsub : ({x, y, z, w} : Block) ⊆ B := fun t ht => by
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
      refine (le_trans ?_ (card_le_card hsub))
      rw [card_insert_of_notMem (by simp [hxy, hxz, hwx.symm]),
        card_insert_of_notMem (by simp [hyz, hwy.symm]), card_pair hwz.symm]
    have hB_sub_W7p : B ⊆ Finset.univ.filter fun w => 7 ≤ deg2 L w := fun w hw =>
      mem_filter.mpr ⟨mem_univ _, by rcases (hB_props w hw).2.1 with h | h <;> omega⟩
    have hB4 : B.card = 4 := by have := card_le_card hB_sub_W7p; omega
    have hBU : Disjoint B B5 := by
      rw [disjoint_left]; intro w hwB hwB5; exact (hB_props w hwB).1 hwB5
    let R := (Finset.univ \ B5) \ B
    have hR3 : R.card = 3 := by
      have hU7 : (Finset.univ \ B5).card = 7 := by
        have hc := card_sdiff_add_card_inter (Finset.univ : Block) B5
        simp only [univ_inter, card_fin] at hc; omega
      have hsubU : B ⊆ Finset.univ \ B5 := fun w hw => mem_sdiff.mpr ⟨mem_univ _, (hB_props w hw).1⟩
      rw [card_sdiff_of_subset hsubU, hU7, hB4]
    have hb2R := bound_2R_sT L hsize hlin hcov hle5 hn51 hL35 hB5 hB5c hBU
    have hs_le16 : ∑ v ∈ B, sdeg L v ≤ 16 := by
      calc ∑ v ∈ B, sdeg L v ≤ ∑ _v ∈ B, 4 := sum_le_sum fun v hv => by
            have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov v
            rcases (hB_props v hv).2.1 with h | h <;> omega
        _ = 4 * B.card := by simp [sum_const, mul_comm]
        _ = 16 := by rw [hB4]
    dsimp only at hb2R
    rw [hR3] at hb2R
    have hch3 : Nat.choose 3 2 = 3 := by decide
    have hs_eq16 : ∑ v ∈ B, sdeg L v = 16 := by omega
    have hv_sdeg4 : ∀ v ∈ B, sdeg L v = 4 := fun v hv => by
      by_contra hne
      have hv_le4 : sdeg L v ≤ 4 := by
        have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov v
        rcases (hB_props v hv).2.1 with h | h <;> omega
      have hlt3 : sdeg L v ≤ 3 := by omega
      have hrest : ∑ w ∈ B.erase v, sdeg L w ≤ 12 := by
        calc ∑ w ∈ B.erase v, sdeg L w ≤ ∑ _w ∈ B.erase v, 4 := sum_le_sum fun w hw => by
              have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov w
              rcases (hB_props w (mem_of_mem_erase hw)).2.1 with h | h <;> omega
          _ = 4 * (B.erase v).card := by simp [sum_const, mul_comm]
          _ = 12 := by rw [card_erase_of_mem hv, hB4]
      rw [← add_sum_erase B _ hv] at hs_eq16; omega
    have h22 := excess_erase_pentad L hsize hlin hcov hL35 hB5 hB5c
    have hpt_b : ∀ b ∈ (L3 L).erase B5,
        excess b ≤ 2 * (b ∩ R).card.choose 2 + (b ∩ B).card * (b.card - 1) ∧
        ((b ∩ B).Nonempty → (b ∩ B5).card = 0 →
          excess b + 2 ≤ 2 * (b ∩ R).card.choose 2 + (b ∩ B).card * (b.card - 1)) := by
      intro b hb
      rcases mem_erase.mp hb with ⟨hbne, hbL3⟩
      have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
      have hb4 : b.card ≤ 4 := hle4 b hbL3 hbne
      have h1 : (b ∩ B5).card ≤ 1 := hlin b (mem_filter.mp hbL3).1 B5 (mem_filter.mp hB5).1 hbne
      have hdisj_BR : Disjoint (b ∩ B) (b ∩ R) := by
        rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp (mem_inter.mp hx2).2).2 (mem_inter.mp hx1).2
      have hdisj_B5_BR : Disjoint (b ∩ B5) ((b ∩ B) ∪ (b ∩ R)) := by
        rw [disjoint_left]; intro x hx1 hx2
        rcases mem_union.mp hx2 with hxB | hxR
        · exact (hB_props x (mem_inter.mp hxB).2).1 (mem_inter.mp hx1).2
        · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hxR).2).1).2 (mem_inter.mp hx1).2
      have hsub_b : b ⊆ (b ∩ B5) ∪ ((b ∩ B) ∪ (b ∩ R)) := fun x hxb => by
        by_cases hxB5 : x ∈ B5
        · exact mem_union_left _ (mem_inter.mpr ⟨hxb, hxB5⟩)
        · by_cases hxB : x ∈ B
          · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hxb, hxB⟩))
          · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr
              ⟨hxb, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxB5⟩, hxB⟩⟩))
      have hcard_b : b.card = (b ∩ B5).card + (b ∩ B).card + (b ∩ R).card := by
        have hle := card_le_card hsub_b
        have hge : (b ∩ B5).card + (b ∩ B).card + (b ∩ R).card ≤ b.card := by
          rw [add_assoc, ← card_union_of_disjoint hdisj_BR, ← card_union_of_disjoint hdisj_B5_BR]
          exact card_le_card (union_subset inter_subset_left (union_subset inter_subset_left inter_subset_left))
        rw [card_union_of_disjoint hdisj_B5_BR, card_union_of_disjoint hdisj_BR] at hle
        omega
      have hc34 : b.card = 3 ∨ b.card = 4 := by
        have := (mem_filter.mp hbL3).2; have := hle4 b hbL3 hbne; omega
      simpa [excess] using stepB_V9_0_pt_arith b.card (b ∩ B5).card (b ∩ B).card (b ∩ R).card hc34 h1 hcard_b
    have h_all_hit_B5 : ∀ b ∈ (L3 L).erase B5, (b ∩ B).Nonempty → 1 ≤ (b ∩ B5).card := by
      intro b₀ hb₀ hBne'
      by_contra h0
      have hb0_5 : (b₀ ∩ B5).card = 0 := by omega
      have hloss := (hpt_b b₀ hb₀).2 hBne' hb0_5
      have hsum_er : ∑ b ∈ ((L3 L).erase B5).erase b₀, excess b ≤
          ∑ b ∈ ((L3 L).erase B5).erase b₀, (2 * (b ∩ R).card.choose 2 + (b ∩ B).card * (b.card - 1)) :=
        sum_le_sum fun b hb => (hpt_b b (mem_of_mem_erase hb)).1
      have htot_sum : 22 + 2 ≤ ∑ b ∈ (L3 L).erase B5, (2 * (b ∩ R).card.choose 2 + (b ∩ B).card * (b.card - 1)) := by
        rw [← add_sum_erase ((L3 L).erase B5) _ hb₀] at h22 ⊢
        omega
      have hlin3 : ∀ A ∈ L3 L, ∀ B' ∈ L3 L, A ≠ B' → (A ∩ B').card ≤ 1 := fun A hA B' hB' hAB =>
        hlin A (mem_filter.mp hA).1 B' (mem_filter.mp hB').1 hAB
      have hR_sum : ∑ b ∈ (L3 L).erase B5, (b ∩ R).card.choose 2 ≤ R.card.choose 2 :=
        (Finset.sum_le_sum_of_subset (erase_subset _ _)).trans (sum_choose_two_inter_le_subset (L3 L) hlin3 R)
      have hB_sum := sum_inter_erase_sdeg L B hB5 hBU
      rw [sum_add_distrib, ← mul_sum, hB_sum, hs_eq16] at htot_sum
      rw [hR3] at hR_sum
      have hch3 : Nat.choose 3 2 = 3 := by decide
      omega
    have hv_7_d3 : ∀ v ∈ B, deg2 L v = 7 ∧ d3 L v = 2 ∧
        ∃ b₁ b₂ : Block, b₁ ∈ L3 L ∧ b₂ ∈ L3 L ∧ b₁ ≠ b₂ ∧
          b₁.card = 3 ∧ b₂.card = 3 ∧ v ∈ b₁ ∧ v ∈ b₂ ∧ ∀ b ∈ L3 L, v ∈ b → b = b₁ ∨ b = b₂ := fun v hv => by
      have hs4 := hv_sdeg4 v hv
      have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov v
      have hv7 : deg2 L v = 7 := by omega
      exact ⟨hv7, blocks_of_deg2_eq_7_not_mem_B5 L hsize hlin hcov hle5 hn51 hB5 hB5c (hB_props v hv).1 hv7⟩
    let Bblks := ((L3 L).erase B5).filter fun b => (b ∩ B).Nonempty
    let Rblks := ((L3 L).erase B5).filter fun b => b ∩ B = ∅
    have hBR_part : ∑ b ∈ (L3 L).erase B5, excess b = ∑ b ∈ Bblks, excess b + ∑ b ∈ Rblks, excess b := by
      rw [← Finset.sum_filter_add_sum_filter_not ((L3 L).erase B5) (fun b => (b ∩ B).Nonempty)]
      congr 1; refine sum_congr (by ext b; simp [Rblks, Finset.not_nonempty_iff_eq_empty]) (fun _ _ => rfl)
    have hBb_props : ∀ b ∈ Bblks, b.card = 3 ∧ excess b = 2 ∧ (b ∩ B5).card = 1 := fun b hb => by
      rcases mem_filter.mp hb with ⟨hb_er, v, hv⟩
      have hvB := (mem_inter.mp hv).2
      have hvb := (mem_inter.mp hv).1
      rcases mem_erase.mp hb_er with ⟨hbne, hbL3⟩
      rcases (hv_7_d3 v hvB).2.2 with ⟨b₁, b₂, _, _, _, hb1c, hb2c, _, _, hAll⟩
      have hb3 : b.card = 3 := by rcases hAll b hbL3 hvb with rfl | rfl <;> assumption
      have h1 := hlin b (mem_filter.mp hbL3).1 B5 (mem_filter.mp hB5).1 hbne
      have hge1 := h_all_hit_B5 b hb_er ⟨v, hv⟩
      have h32 : Nat.choose 3 2 = 3 := by decide
      exact ⟨hb3, by simp [excess, hb3, h32], by omega⟩
    have hsum_Bb_B : ∑ b ∈ Bblks, (b ∩ B).card = 8 := by
      have step1 : ∀ b ∈ Bblks, (b ∩ B).card = ∑ v ∈ B, (if v ∈ b then 1 else 0) := fun b _ => by
        rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [mem_inter, and_comm]
      rw [sum_congr rfl step1, sum_comm]
      calc ∑ v ∈ B, ∑ b ∈ Bblks, (if v ∈ b then 1 else 0)
          = ∑ v ∈ B, d3 L v := sum_congr rfl fun v hv => by
            rw [← sum_filter, ← card_eq_sum_ones]; unfold d3; congr 1; ext b
            simp only [Bblks, mem_filter, mem_erase]
            exact ⟨fun ⟨⟨⟨_, hb⟩, _⟩, hvb⟩ => ⟨hb, hvb⟩,
              fun ⟨hb, hvb⟩ => ⟨⟨⟨fun h => (hB_props v hv).1 (h ▸ hvb), hb⟩, ⟨v, mem_inter.mpr ⟨hvb, hv⟩⟩⟩, hvb⟩⟩
        _ = ∑ _v ∈ B, 2 := sum_congr rfl fun v hv => (hv_7_d3 v hv).2.1
        _ = 8 := by simp [sum_const, hB4]
    have hBb_1_eq : ∀ b ∈ Bblks, (b ∩ B).card = 1 ∧ (b ∩ R).card = 1 := by
      have hsum_B_le : ∑ b ∈ Bblks, excess b ≤ 16 := by
        calc ∑ b ∈ Bblks, excess b = ∑ b ∈ Bblks, 2 := sum_congr rfl fun b hb => (hBb_props b hb).2.1
          _ ≤ ∑ b ∈ Bblks, 2 * (b ∩ B).card := sum_le_sum fun b hb => by
            have : 1 ≤ (b ∩ B).card := card_pos.mpr (mem_filter.mp hb).2; omega
          _ = 2 * ∑ b ∈ Bblks, (b ∩ B).card := (mul_sum _ _ _).symm
          _ = 16 := by rw [hsum_Bb_B]
      have hlin3 : ∀ a ∈ L3 L, ∀ b ∈ L3 L, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb hab =>
        hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
      have hsum_R_le : ∑ b ∈ Rblks, excess b ≤ 6 := by
        have hpt_r : ∀ b ∈ Rblks, excess b ≤ 2 * (b ∩ R).card.choose 2 := fun b hb => by
          rcases mem_filter.mp hb with ⟨hb_er, hnoB⟩
          have hbB0 : (b ∩ B).card = 0 := by rw [hnoB, card_empty]
          have hc := (hpt_b b hb_er).1
          rw [hbB0, Nat.zero_mul, add_zero] at hc
          exact hc
        calc ∑ b ∈ Rblks, excess b ≤ ∑ b ∈ Rblks, 2 * (b ∩ R).card.choose 2 := sum_le_sum hpt_r
          _ = 2 * ∑ b ∈ Rblks, (b ∩ R).card.choose 2 := (mul_sum _ _ _).symm
          _ ≤ 2 * ∑ b ∈ L3 L, (b ∩ R).card.choose 2 := Nat.mul_le_mul_left 2
            (Finset.sum_le_sum_of_subset fun b hb => mem_of_mem_erase (mem_filter.mp hb).1)
          _ ≤ 2 * R.card.choose 2 := Nat.mul_le_mul_left 2 (sum_choose_two_inter_le_subset (L3 L) hlin3 R)
          _ = 6 := by rw [hR3, show Nat.choose 3 2 = 3 by decide]
      intro b hb
      have hcB1 : (b ∩ B).card = 1 := by
        by_contra hne1
        have hpos : 1 ≤ (b ∩ B).card := card_pos.mpr (mem_filter.mp hb).2
        have h2B : 2 ≤ (b ∩ B).card := by omega
        have hstrict : ∑ x ∈ Bblks, excess x ≤ 14 := by
          rw [← add_sum_erase Bblks _ hb]
          have hrest : ∑ x ∈ Bblks.erase b, excess x ≤ 2 * ∑ x ∈ Bblks.erase b, (x ∩ B).card := by
            rw [mul_sum]
            exact sum_le_sum fun x hx => by
              have : 1 ≤ (x ∩ B).card := card_pos.mpr (mem_filter.mp (mem_of_mem_erase hx)).2
              rw [(hBb_props x (mem_of_mem_erase hx)).2.1]; omega
          have hsum_er : (b ∩ B).card + ∑ x ∈ Bblks.erase b, (x ∩ B).card = 8 := by
            rw [add_sum_erase Bblks (fun x => (x ∩ B).card) hb, hsum_Bb_B]
          have hxb2 := (hBb_props b hb).2.1
          omega
        omega
      have hcR1 : (b ∩ R).card = 1 := by
        have hb3 := (hBb_props b hb).1
        have hdisj_BR : Disjoint (b ∩ B) (b ∩ R) := by
          rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp (mem_inter.mp hx2).2).2 (mem_inter.mp hx1).2
        have hdisj_B5_BR : Disjoint (b ∩ B5) ((b ∩ B) ∪ (b ∩ R)) := by
          rw [disjoint_left]; intro x hx1 hx2
          rcases mem_union.mp hx2 with hxB | hxR
          · exact (hB_props x (mem_inter.mp hxB).2).1 (mem_inter.mp hx1).2
          · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hxR).2).1).2 (mem_inter.mp hx1).2
        have hsub_b : b ⊆ (b ∩ B5) ∪ ((b ∩ B) ∪ (b ∩ R)) := fun x hxb => by
          by_cases hxB5 : x ∈ B5; exact mem_union_left _ (mem_inter.mpr ⟨hxb, hxB5⟩)
          by_cases hxB : x ∈ B; exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hxb, hxB⟩))
          exact mem_union_right _ (mem_union_right _ (mem_inter.mpr
            ⟨hxb, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxB5⟩, hxB⟩⟩))
        have hle1 := card_le_card hsub_b
        have hle2 : ((b ∩ B5) ∪ ((b ∩ B) ∪ (b ∩ R))).card ≤ b.card :=
          card_le_card (union_subset inter_subset_left (union_subset inter_subset_left inter_subset_left))
        rw [card_union_of_disjoint hdisj_B5_BR, card_union_of_disjoint hdisj_BR] at hle1 hle2
        have := (hBb_props b hb).2.2
        omega
      exact ⟨hcB1, hcR1⟩
    have hRblks_3 : Rblks.card = 3 ∧ ∀ b ∈ Rblks, b.card = 3 ∧ (b ∩ B5).card = 1 ∧ (b ∩ R).card = 2 := by
      have hsum_R_ge6 : 6 ≤ ∑ b ∈ Rblks, excess b := by
        have hB16 : ∑ b ∈ Bblks, excess b = 16 := by
          calc ∑ b ∈ Bblks, excess b = ∑ b ∈ Bblks, 2 * (b ∩ B).card := sum_congr rfl fun b hb => by
                rw [(hBb_props b hb).2.1, (hBb_1_eq b hb).1]
            _ = 2 * ∑ b ∈ Bblks, (b ∩ B).card := (mul_sum _ _ _).symm
            _ = 16 := by rw [hsum_Bb_B]
        omega
      have hpt_r : ∀ b ∈ Rblks, excess b ≤ 2 * (b ∩ R).card.choose 2 ∧
          (b.card = 4 → excess b + 1 ≤ 2 * (b ∩ R).card.choose 2) ∧
          ((b ∩ R).card = 3 → excess b + 1 ≤ 2 * (b ∩ R).card.choose 2) := fun b hb => by
        rcases mem_filter.mp hb with ⟨hb_er, hnoB⟩
        rcases mem_erase.mp hb_er with ⟨hbne, hbL3⟩
        have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
        have hb4 : b.card ≤ 4 := hle4 b hbL3 hbne
        have h1 := hlin b (mem_filter.mp hbL3).1 B5 (mem_filter.mp hB5).1 hbne
        have hRle : b.card - 1 ≤ (b ∩ R).card := by
          have hsub : b \ B5 ⊆ b ∩ R := fun x hx => by
            rcases mem_sdiff.mp hx with ⟨hxb, hxB5⟩
            have hxB : x ∉ B := fun h => by
              have : x ∈ b ∩ B := mem_inter.mpr ⟨hxb, h⟩
              rw [hnoB] at this; exact notMem_empty _ this
            exact mem_inter.mpr ⟨hxb, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxB5⟩, hxB⟩⟩
          have hc := card_sdiff_add_card_inter b B5
          have := card_le_card hsub; omega
        have hRle3 : (b ∩ R).card ≤ 3 := (card_le_card inter_subset_right).trans_eq hR3
        have h32 : Nat.choose 3 2 = 3 := by decide
        have h22 : Nat.choose 2 2 = 1 := by decide
        have h42 : Nat.choose 4 2 = 6 := by decide
        rcases (by omega : b.card = 3 ∨ b.card = 4) with hc3 | hc4
        · rcases (by omega : (b ∩ R).card = 2 ∨ (b ∩ R).card = 3) with hr2 | hr3
          · simp [excess, hc3, hr2, h32, h22]
          · simp [excess, hc3, hr3, h32]
        · have hr3 : (b ∩ R).card = 3 := by omega
          simp [excess, hc4, hr3, h42, h32]
      have hlin3 : ∀ a ∈ L3 L, ∀ b ∈ L3 L, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb hab =>
        hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
      have hsum_R_ch : ∑ b ∈ Rblks, (b ∩ R).card.choose 2 ≤ 3 := by
        calc ∑ b ∈ Rblks, (b ∩ R).card.choose 2
            ≤ ∑ b ∈ L3 L, (b ∩ R).card.choose 2 :=
              Finset.sum_le_sum_of_subset fun b hb => mem_of_mem_erase (mem_filter.mp hb).1
          _ ≤ R.card.choose 2 := sum_choose_two_inter_le_subset (L3 L) hlin3 R
          _ = 3 := by rw [hR3, show Nat.choose 3 2 = 3 by decide]
      have hall_ch1 : ∀ b ∈ Rblks, b.card = 3 ∧ (b ∩ B5).card = 1 ∧ (b ∩ R).card = 2 := fun b hb => by
        rcases mem_filter.mp hb with ⟨hb_er, hnoB⟩
        rcases mem_erase.mp hb_er with ⟨hbne, hbL3⟩
        have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
        have hb4 : b.card ≤ 4 := hle4 b hbL3 hbne
        have h1 := hlin b (mem_filter.mp hbL3).1 B5 (mem_filter.mp hB5).1 hbne
        have hc_ge := (hpt_r b hb).2
        have hc3 : b.card = 3 := by
          by_contra hne3
          have h4 : b.card = 4 := by omega
          have hloss := hc_ge.1 h4
          have hle : ∑ x ∈ Rblks, excess x ≤ 5 := by
            rw [← add_sum_erase Rblks _ hb]
            have hrest : ∑ x ∈ Rblks.erase b, excess x ≤ 2 * ∑ x ∈ Rblks.erase b, (x ∩ R).card.choose 2 := by
              rw [mul_sum]; exact sum_le_sum fun x hx => (hpt_r x (mem_of_mem_erase hx)).1
            have hsum_er : (b ∩ R).card.choose 2 + ∑ x ∈ Rblks.erase b, (x ∩ R).card.choose 2 ≤ 3 := by
              rw [add_sum_erase Rblks (fun x => (x ∩ R).card.choose 2) hb]; exact hsum_R_ch
            omega
          omega
        have hr2 : (b ∩ R).card = 2 := by
          by_contra hne2
          have hsub : b \ B5 ⊆ b ∩ R := fun x hx => by
            rcases mem_sdiff.mp hx with ⟨hxb, hxB5⟩
            exact mem_inter.mpr ⟨hxb, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxB5⟩,
              fun hxB => by have : x ∈ b ∩ B := mem_inter.mpr ⟨hxb, hxB⟩; rw [hnoB] at this; exact notMem_empty _ this⟩⟩
          have hc := card_sdiff_add_card_inter b B5
          have := card_le_card hsub
          have hle3 : (b ∩ R).card ≤ 3 :=
            (card_le_card inter_subset_right).trans_eq hR3
          have hr3 : (b ∩ R).card = 3 := by omega
          have hloss := hc_ge.2 hr3
          have hle : ∑ x ∈ Rblks, excess x ≤ 5 := by
            rw [← add_sum_erase Rblks _ hb]
            have hrest : ∑ x ∈ Rblks.erase b, excess x ≤ 2 * ∑ x ∈ Rblks.erase b, (x ∩ R).card.choose 2 := by
              rw [mul_sum]; exact sum_le_sum fun x hx => (hpt_r x (mem_of_mem_erase hx)).1
            have hsum_er : (b ∩ R).card.choose 2 + ∑ x ∈ Rblks.erase b, (x ∩ R).card.choose 2 ≤ 3 := by
              rw [add_sum_erase Rblks (fun x => (x ∩ R).card.choose 2) hb]; exact hsum_R_ch
            omega
          omega
        have hB5_1 : (b ∩ B5).card = 1 := by
          have hdisj : Disjoint (b ∩ B5) (b ∩ R) := by
            rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hx2).2).1).2 (mem_inter.mp hx1).2
          have hsub_all : b ⊆ (b ∩ B5) ∪ (b ∩ R) := fun x hxb => by
            by_cases hxB5 : x ∈ B5; exact mem_union_left _ (mem_inter.mpr ⟨hxb, hxB5⟩)
            have hxB : x ∉ B := fun hxB => by have : x ∈ b ∩ B := mem_inter.mpr ⟨hxb, hxB⟩; rw [hnoB] at this; exact notMem_empty _ this
            exact mem_union_right _ (mem_inter.mpr ⟨hxb, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxB5⟩, hxB⟩⟩)
          have hle1 := card_le_card hsub_all
          have hle2 := card_le_card (union_subset inter_subset_left inter_subset_left : (b ∩ B5) ∪ (b ∩ R) ⊆ b)
          rw [card_union_of_disjoint hdisj] at hle1 hle2; omega
        exact ⟨hc3, hB5_1, hr2⟩
      have hcard3 : Rblks.card = 3 := by
        have hsum_ex : ∑ b ∈ Rblks, excess b = 2 * Rblks.card := by
          calc ∑ b ∈ Rblks, excess b = ∑ _b ∈ Rblks, 2 := sum_congr rfl fun b hb => by
                have := (hall_ch1 b hb).1; simp [excess, this, show Nat.choose 3 2 = 3 by decide]
            _ = 2 * Rblks.card := by simp [sum_const, mul_comm]
        have hsum_ch : ∑ b ∈ Rblks, (b ∩ R).card.choose 2 = Rblks.card := by
          calc ∑ b ∈ Rblks, (b ∩ R).card.choose 2 = ∑ _b ∈ Rblks, 1 := sum_congr rfl fun b hb => by
                rw [(hall_ch1 b hb).2.2]; decide
            _ = Rblks.card := by simp
        omega
      exact ⟨hcard3, hall_ch1⟩
    obtain ⟨x, hxB⟩ := hBne
    obtain ⟨y, z, hyB, hzB, hxy, hxz, hyz, exy, exz⟩ := hB_nbrs x hxB
    obtain ⟨u₁, u₂, hu1B, hu2B, hyu1, hyu2, hu12, eyu1, eyu2⟩ := hB_nbrs y hyB
    have hu1z : u₁ ≠ z := fun h => hno_tri x y z hxB hyB hzB hxy hxz hyz exy exz (h ▸ eyu1)
    have hu2z : u₂ ≠ z := fun h => hno_tri x y z hxB hyB hzB hxy hxz hyz exy exz (h ▸ eyu2)
    have h_other : ∃ w ∈ B, w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ ({y, w} : Block) ∈ remEdges L N := by
      by_cases h1x : u₁ = x
      · exact ⟨u₂, hu2B, fun h => hu12 (h1x.trans h.symm), hyu2.symm, hu2z, eyu2⟩
      · exact ⟨u₁, hu1B, h1x, hyu1.symm, hu1z, eyu1⟩
    obtain ⟨w, hwB, hwx, hwy, hwz, eyw⟩ := h_other
    have hcomp : ∀ u v : Fin 12, u ≠ v → ({u, v} : Block) ∈ remEdges L N →
        u ∈ B → v ∈ B → badColors L c3 N v = Finset.univ \ badColors L c3 N u := fun u v huv heuv huB hvB => by
      have hun := h_edge_bad u v huv heuv huB hvB
      have hu3 := (hB_props u huB).2.2
      have hv3 := (hB_props v hvB).2.2
      have huc := card_union_add_card_inter (badColors L c3 N u) (badColors L c3 N v)
      rw [hun, card_univ, Fintype.card_fin, hu3, hv3] at huc
      have hdisj : Disjoint (badColors L c3 N u) (badColors L c3 N v) :=
        disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
      apply eq_of_subset_of_card_le
      · intro c hc; exact mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hdisj.symm hc⟩
      · rw [card_sdiff_of_subset (Finset.subset_univ _), card_univ, Fintype.card_fin, hu3, hv3]
    have hbad_y_eq : badColors L c3 N y = Finset.univ \ badColors L c3 N x := hcomp x y hxy exy hxB hyB
    have hbad_z_eq : badColors L c3 N z = Finset.univ \ badColors L c3 N x := hcomp x z hxz exz hxB hzB
    have hbad_w_eq : badColors L c3 N w = Finset.univ \ badColors L c3 N y := hcomp y w hwy.symm eyw hyB hwB
    have hxw_bad : badColors L c3 N w = badColors L c3 N x := by
      rw [hbad_w_eq, hbad_y_eq]
      ext c; simp only [mem_sdiff, mem_univ, true_and, not_not]
    have hyz_bad : badColors L c3 N z = badColors L c3 N y := hbad_z_eq.trans hbad_y_eq.symm
    let cB : Fin 6 := c3 ⟨B5, hB5⟩
    have hcB_not_blk : ∀ v ∈ B, cB ∉ blockColors L c3 v := fun v hv hc => by
      obtain ⟨⟨b, hbL3⟩, hvb, hcb⟩ := mem_image.mp hc
      have hbne : b ≠ B5 := fun h => (hB_props v hv).1 (h ▸ (mem_filter.mp hvb).2)
      have hbBb : b ∈ Bblks := mem_filter.mpr ⟨mem_erase.mpr ⟨hbne, hbL3⟩, ⟨v, mem_inter.mpr ⟨(mem_filter.mp hvb).2, hv⟩⟩⟩
      have hne_sub : (⟨b, hbL3⟩ : ↑(L3 L)) ≠ ⟨B5, hB5⟩ := fun h => hbne (congrArg Subtype.val h)
      have h1 := (hBb_props b hbBb).2.2
      exact hc3 ⟨b, hbL3⟩ ⟨B5, hB5⟩ hne_sub (card_pos.mp (by omega : 0 < (b ∩ B5).card)) hcb
    have h_Rblk_ne_of_2 : ∀ (r u v : Fin 12) (rb : Block),
        rb ∈ Rblks → (hrb : rb ∈ L3 L) → u ∈ B → v ∈ B → u ≠ v →
        ∀ c : Fin 6, c ∈ blockColors L c3 u → c ∈ blockColors L c3 v → c3 ⟨rb, hrb⟩ ≠ c := by
      intro _ u v rb hrb hrL3 huB hvB huv c hcu hcv hrc
      obtain ⟨⟨bu, hbuL3⟩, hubu, hcub⟩ := mem_image.mp hcu
      obtain ⟨⟨bv, hbvL3⟩, hvbv, hcvb⟩ := mem_image.mp hcv
      have hubu' := (mem_filter.mp hubu).2
      have hvbv' := (mem_filter.mp hvbv).2
      have hbu_ne : bu ≠ B5 := fun h => (hB_props u huB).1 (h ▸ hubu')
      have hbv_ne : bv ≠ B5 := fun h => (hB_props v hvB).1 (h ▸ hvbv')
      have hbuBb : bu ∈ Bblks := mem_filter.mpr ⟨mem_erase.mpr ⟨hbu_ne, hbuL3⟩, ⟨u, mem_inter.mpr ⟨hubu', huB⟩⟩⟩
      have hbvBb : bv ∈ Bblks := mem_filter.mpr ⟨mem_erase.mpr ⟨hbv_ne, hbvL3⟩, ⟨v, mem_inter.mpr ⟨hvbv', hvB⟩⟩⟩
      have hbubv : bu ≠ bv := by
        rintro rfl
        have hsub : ({u, v} : Block) ⊆ bu ∩ B := fun t ht => by
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
        have h2 := (card_pair huv).symm ▸ card_le_card hsub
        have := (hBb_1_eq bu hbuBb).1; omega
      have hrb_bu : rb ≠ bu := fun h => by
        have hno := (mem_filter.mp hrb).2
        have hne := (mem_filter.mp hbuBb).2
        rw [h] at hno; rcases hne with ⟨t, ht⟩; rw [hno] at ht; exact notMem_empty _ ht
      have hrb_bv : rb ≠ bv := fun h => by
        have hno := (mem_filter.mp hrb).2
        have hne := (mem_filter.mp hbvBb).2
        rw [h] at hno; rcases hne with ⟨t, ht⟩; rw [hno] at ht; exact notMem_empty _ ht
      have mk_disj : ∀ a b : Block, ∀ ha : a ∈ L3 L, ∀ hb : b ∈ L3 L, a ≠ b →
          c3 ⟨a, ha⟩ = c → c3 ⟨b, hb⟩ = c → Disjoint (a ∩ R) (b ∩ R) := fun a b ha hb hab hca hcb => by
        refine Disjoint.mono inter_subset_left inter_subset_left ?_
        by_contra hnd; rw [not_disjoint_iff] at hnd
        obtain ⟨t, ht1, ht2⟩ := hnd
        exact hc3 ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Subtype.val h)) ⟨t, mem_inter.mpr ⟨ht1, ht2⟩⟩ (hca.trans hcb.symm)
      have hd1 := mk_disj rb bu hrL3 hbuL3 hrb_bu hrc hcub
      have hd2 := mk_disj rb bv hrL3 hbvL3 hrb_bv hrc hcvb
      have hd3 := mk_disj bu bv hbuL3 hbvL3 hbubv hcub hcvb
      have hsub : (rb ∩ R) ∪ (bu ∩ R) ∪ (bv ∩ R) ⊆ R :=
        union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
      have hle := (card_le_card hsub).trans_eq hR3
      rw [Finset.union_assoc, card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩),
        card_union_of_disjoint hd3, (hRblks_3.2 rb hrb).2.2, (hBb_1_eq bu hbuBb).2, (hBb_1_eq bv hbvBb).2] at hle
      omega
    have h_contra_pair : ∀ a a' b b' : Fin 12,
        a ∈ B → a' ∈ B → b ∈ B → b' ∈ B → a ≠ a' → b ≠ b' →
        cB ∈ badColors L c3 N a →
        badColors L c3 N a' = badColors L c3 N a →
        badColors L c3 N b = Finset.univ \ badColors L c3 N a →
        badColors L c3 N b' = badColors L c3 N b → False := by
      intro a a' b b' ha ha' hb hb' haa' hbb' hcBa ha'_eq hb_eq hb'_eq
      have hblk_a : blockColors L c3 a = badColors L c3 N a \ {cB} := by
        have hcBa_not := hcB_not_blk a ha
        have hba_sub : blockColors L c3 a ⊆ badColors L c3 N a \ {cB} := fun c hc =>
          mem_sdiff.mpr ⟨mem_union_left _ hc, fun h => hcBa_not (mem_singleton.mp h ▸ hc)⟩
        have hc2 : (blockColors L c3 a).card = 2 := by rw [blockColors_card L c3 hc3 a]; exact (hv_7_d3 a ha).2.1
        have hs2 : (badColors L c3 N a \ {cB}).card = 2 := by
          rw [card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hcBa), card_singleton, (hB_props a ha).2.2]
        exact eq_of_subset_of_card_le hba_sub (by omega)
      have hblk_a' : blockColors L c3 a' = badColors L c3 N a \ {cB} := by
        have hcBa'_not := hcB_not_blk a' ha'
        have hba'_sub : blockColors L c3 a' ⊆ badColors L c3 N a \ {cB} := fun c hc =>
          mem_sdiff.mpr ⟨ha'_eq ▸ mem_union_left _ hc, fun h => hcBa'_not (mem_singleton.mp h ▸ hc)⟩
        have hc2 : (blockColors L c3 a').card = 2 := by rw [blockColors_card L c3 hc3 a']; exact (hv_7_d3 a' ha').2.1
        have hs2 : (badColors L c3 N a \ {cB}).card = 2 := by
          rw [card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hcBa), card_singleton, (hB_props a ha).2.2]
        exact eq_of_subset_of_card_le hba'_sub (by omega)
      have hs2 : (badColors L c3 N a \ {cB}).card = 2 := by
        rw [card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hcBa), card_singleton, (hB_props a ha).2.2]
      obtain ⟨ca, cb, hcab, hblk_eq2⟩ := card_eq_two.mp hs2
      have hca_in : ca ∈ blockColors L c3 a := hblk_a ▸ hblk_eq2 ▸ mem_insert_self _ _
      have hcb_in : cb ∈ blockColors L c3 a := hblk_a ▸ hblk_eq2 ▸ by simp
      have hca_in' : ca ∈ blockColors L c3 a' := hblk_a' ▸ hblk_eq2 ▸ mem_insert_self _ _
      have hcb_in' : cb ∈ blockColors L c3 a' := hblk_a' ▸ hblk_eq2 ▸ by simp
      have hca_bad : ca ∈ badColors L c3 N a := (mem_sdiff.mp (hblk_eq2 ▸ mem_insert_self _ _)).1
      have hcb_bad : cb ∈ badColors L c3 N a := (mem_sdiff.mp (by rw [hblk_eq2]; simp : cb ∈ badColors L c3 N a \ {cB})).1
      have hca_ne_cB : ca ≠ cB := fun h => hcB_not_blk a ha (h ▸ hca_in)
      have hcb_ne_cB : cb ≠ cB := fun h => hcB_not_blk a ha (h ▸ hcb_in)
      have hblk_b_sub : blockColors L c3 b ⊆ badColors L c3 N b := fun c hc => mem_union_left _ hc
      have hblk_b'_sub : blockColors L c3 b' ⊆ badColors L c3 N b := fun c hc => hb'_eq ▸ mem_union_left _ hc
      have hinter_b : (blockColors L c3 b ∩ blockColors L c3 b').Nonempty := by
        have huc := card_union_add_card_inter (blockColors L c3 b) (blockColors L c3 b')
        have hun : (blockColors L c3 b ∪ blockColors L c3 b').card ≤ (badColors L c3 N b).card :=
          card_le_card (union_subset hblk_b_sub hblk_b'_sub)
        have hb2 : (blockColors L c3 b).card = 2 := by rw [blockColors_card L c3 hc3 b]; exact (hv_7_d3 b hb).2.1
        have hb2' : (blockColors L c3 b').card = 2 := by rw [blockColors_card L c3 hc3 b']; exact (hv_7_d3 b' hb').2.1
        have hbb3 := (hB_props b hb).2.2
        exact card_pos.mp (by omega)
      obtain ⟨c_star, hc_star⟩ := hinter_b
      have hcs_b := (mem_inter.mp hc_star).1
      have hcs_b' := (mem_inter.mp hc_star).2
      have hcs_not_bad : c_star ∉ badColors L c3 N a := (mem_sdiff.mp (hb_eq ▸ hblk_b_sub hcs_b)).2
      have hcs_cB : c_star ≠ cB := fun h => hcs_not_bad (h ▸ hcBa)
      have hcs_ca : c_star ≠ ca := fun h => hcs_not_bad (h ▸ hca_bad)
      have hcs_cb : c_star ≠ cb := fun h => hcs_not_bad (h ▸ hcb_bad)
      let C2 : Finset (Fin 6) := Finset.univ \ {cB, ca, cb, c_star}
      have hC2_card : C2.card = 2 := by
        have hsub : ({cB, ca, cb, c_star} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
        have hc := card_sdiff_of_subset hsub
        have h4c : ({cB, ca, cb, c_star} : Finset (Fin 6)).card = 4 := by
          rw [card_insert_of_notMem (by simp [hca_ne_cB.symm, hcb_ne_cB.symm, hcs_cB.symm]),
              card_insert_of_notMem (by simp [hcab, hcs_ca.symm]),
              card_pair hcs_cb.symm]
        rw [h4c, card_fin] at hc; exact hc
      have hRb_in_C2 : ∀ r ∈ Rblks, ∃ hr : r ∈ L3 L, c3 ⟨r, hr⟩ ∈ C2 := fun r hr => by
        have hrL3 := (mem_erase.mp (mem_filter.mp hr).1).2
        have hrB5 := (hRblks_3.2 r hr).2.1
        refine ⟨hrL3, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
        simp only [mem_insert, mem_singleton, not_or]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h
          have hne_rB5 : (⟨r, hrL3⟩ : ↑(L3 L)) ≠ ⟨B5, hB5⟩ := fun heq =>
            (mem_erase.mp (mem_filter.mp hr).1).1 (congrArg Subtype.val heq)
          exact hc3 ⟨r, hrL3⟩ ⟨B5, hB5⟩ hne_rB5 (card_pos.mp (by omega : 0 < (r ∩ B5).card)) h
        · exact h_Rblk_ne_of_2 x a a' r hr hrL3 ha ha' haa' ca hca_in hca_in'
        · exact h_Rblk_ne_of_2 x a a' r hr hrL3 ha ha' haa' cb hcb_in hcb_in'
        · exact h_Rblk_ne_of_2 x b b' r hr hrL3 hb hb' hbb' c_star hcs_b hcs_b'
      have hle_2 : Rblks.card ≤ C2.card := by
        refine card_le_card_of_injOn (fun r =>
          if h : ∃ hr : r ∈ L3 L, c3 ⟨r, hr⟩ ∈ C2 then c3 ⟨r, h.choose⟩ else cB) ?_ ?_
        · intro r hr; have h := hRb_in_C2 r hr; dsimp only; rw [dif_pos h]; exact h.choose_spec
        · intro r₁ hr₁ r₂ hr₂ heq
          by_contra h12
          have h1 := hRb_in_C2 r₁ hr₁
          have h2 := hRb_in_C2 r₂ hr₂
          dsimp only at heq; rw [dif_pos h1, dif_pos h2] at heq
          have hr1R := (hRblks_3.2 r₁ hr₁).2.2
          have hr2R := (hRblks_3.2 r₂ hr₂).2.2
          have huc := card_union_add_card_inter (r₁ ∩ R) (r₂ ∩ R)
          have hun : ((r₁ ∩ R) ∪ (r₂ ∩ R)).card ≤ 3 :=
            (card_le_card (union_subset inter_subset_right inter_subset_right)).trans_eq hR3
          have hinter : (r₁ ∩ r₂).Nonempty := by
            obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < ((r₁ ∩ R) ∩ (r₂ ∩ R)).card)
            exact ⟨t, mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp ht).1).1, (mem_inter.mp (mem_inter.mp ht).2).1⟩⟩
          exact hc3 ⟨r₁, h1.choose⟩ ⟨r₂, h2.choose⟩ (fun h => h12 (congrArg Subtype.val h)) hinter heq
      omega
    by_cases hcBx : cB ∈ badColors L c3 N x
    · exact h_contra_pair x w y z hxB hwB hyB hzB hwx.symm hyz hcBx hxw_bad hbad_y_eq hyz_bad
    · have hcBy : cB ∈ badColors L c3 N y := hbad_y_eq ▸ mem_sdiff.mpr ⟨mem_univ _, hcBx⟩
      exact h_contra_pair y z x w hyB hzB hxB hwB hyz hwx.symm hcBy hyz_bad
        (by rw [hbad_y_eq]; ext c; simp only [mem_sdiff, mem_univ, true_and, not_not]) hxw_bad
  ·
    obtain ⟨v₁, hv₁_eq⟩ := card_eq_one.mp hV9_1
    have hv₁V9B : v₁ ∈ V9B := hv₁_eq ▸ mem_singleton_self _
    have hv₁B : v₁ ∈ B := (mem_filter.mp hv₁V9B).1
    have hv₁9 : deg2 L v₁ = 9 := (mem_filter.mp hv₁V9B).2
    have hB_ge3 : ∀ w ∈ B, w ≠ v₁ → 3 ≤ (badColors L c3 N w).card := fun w hw hwv₁ => by
      by_contra hlt3
      have hch := h_bad_char w hw
      have h2 : (badColors L c3 N w).card = 2 := by
        have hge2 : 2 ≤ (badColors L c3 N w).card := by
          rcases (show deg2 L w = 6 ∨ deg2 L w = 7 ∨ deg2 L w = 8 ∨ deg2 L w = 9 by omega) with h6 | h7 | h8 | h9
          · have := hch.2.2.2.2.2.2.2 h6; omega
          · by_cases hwB5 : w ∈ B5
            · have := hch.2.2.2.2.2.2.1 h7 hwB5; omega
            · have := hch.2.2.2.2.2.1 h7 hwB5; omega
          · have := hch.2.2.2.2.1 h8; omega
          · have := hch.2.2.2.1 h9; omega
        omega
      have hc2 := (hle2_nbrs_V9 w hw h2).1
      omega
    have hB_sub_U : ∀ w ∈ B, w ∉ B5 := fun w hw hwB5 => by
      by_cases hwv : w = v₁
      · subst hwv; exact (h_bad_char w hw).2.2.2.1 hv₁9 |>.1 hwB5
      · have h3 := hB_ge3 w hw hwv
        have hch := h_bad_char w hw
        have hw7 : deg2 L w ≤ 7 := (mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c hwB5).1
        have hw_ne6 : deg2 L w ≠ 6 := (mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c hwB5).2.1
        have h7 : deg2 L w = 7 := by omega
        have := (hch.2.2.2.2.2.2.1 h7 hwB5).2
        omega
    have hB_sub_W7p : B ⊆ Finset.univ.filter fun w => 7 ≤ deg2 L w := fun w hw => by
      by_cases hwv : w = v₁
      · subst hwv; exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      · have h3 := hB_ge3 w hw hwv
        have hch := h_bad_char w hw
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_contra hlt7
        have h6 : deg2 L w = 6 := by omega
        have := (hch.2.2.2.2.2.2.2 h6).2.2
        omega
    have hB_le4 : B.card ≤ 4 := (card_le_card hB_sub_W7p).trans hV7p.1
    have hBU : Disjoint B B5 := by rw [disjoint_left]; intro w hw hwB5; exact hB_sub_U w hw hwB5
    by_cases hB4 : B.card = 4
    · let R := (Finset.univ \ B5) \ B
      have hR3 : R.card = 3 := by
        have hU7 : (Finset.univ \ B5).card = 7 := by
          have hc := card_sdiff_add_card_inter (Finset.univ : Block) B5
          simp only [univ_inter, card_fin] at hc; omega
        have hsubU : B ⊆ Finset.univ \ B5 := fun w hw => mem_sdiff.mpr ⟨mem_univ _, hB_sub_U w hw⟩
        rw [card_sdiff_of_subset hsubU, hU7, hB4]
      have hb2R := bound_2R_sT L hsize hlin hcov hle5 hn51 hL35 hB5 hB5c hBU
      have hs_le14 : ∑ v ∈ B, sdeg L v ≤ 14 := by
        rw [← add_sum_erase B _ hv₁B]
        have hv1_s : sdeg L v₁ = 2 := by have := deg2_add_sdeg_eq_11 L hsize hlin hcov v₁; omega
        have hrest : ∑ v ∈ B.erase v₁, sdeg L v ≤ 12 := by
          calc ∑ v ∈ B.erase v₁, sdeg L v ≤ ∑ _v ∈ B.erase v₁, 4 := sum_le_sum fun v hv => by
                have h7 : 7 ≤ deg2 L v := (mem_filter.mp (hB_sub_W7p (mem_of_mem_erase hv))).2
                have := deg2_add_sdeg_eq_11 L hsize hlin hcov v; omega
            _ = 4 * (B.erase v₁).card := by simp [sum_const, mul_comm]
            _ = 12 := by rw [card_erase_of_mem hv₁B, hB4]
        omega
      dsimp only at hb2R
      rw [hR3] at hb2R
      have hch3 : Nat.choose 3 2 = 3 := by decide
      omega
    · have hB3_eq : B.card = 3 := by omega
      have hB2_er : (B.erase v₁).card = 2 := by rw [card_erase_of_mem hv₁B, hB3_eq]
      obtain ⟨x, y, hxy, hB_er_eq⟩ := card_eq_two.mp hB2_er
      have hx_er : x ∈ B.erase v₁ := hB_er_eq ▸ mem_insert_self _ _
      have hy_er : y ∈ B.erase v₁ := hB_er_eq ▸ by simp
      have hxv1 : x ≠ v₁ := (mem_erase.mp hx_er).1
      have hyv1 : y ≠ v₁ := (mem_erase.mp hy_er).1
      have hxB : x ∈ B := (mem_erase.mp hx_er).2
      have hyB : y ∈ B := (mem_erase.mp hy_er).2
      have hB_eq3 : B = {v₁, x, y} := by
        apply eq_of_subset_of_card_le
        · intro w hw
          rcases (show w = v₁ ∨ w ∈ B.erase v₁ from by
            by_cases h : w = v₁; exact Or.inl h; exact Or.inr (mem_erase.mpr ⟨h, hw⟩)) with rfl | h
          · simp
          · rw [hB_er_eq] at h
            rcases mem_insert.mp h with rfl | h'
            · simp
            · rw [mem_singleton.mp h']; simp
        · rw [hB3_eq, card_insert_of_notMem (by simp [hxv1.symm, hyv1.symm]), card_pair hxy]
      have get_both : ∀ a ∈ B, ∀ b c : Fin 12, b ∈ B → c ∈ B → a ≠ b → a ≠ c → b ≠ c →
          (∀ w ∈ B, w = a ∨ w = b ∨ w = c) →
          ({a, b} : Block) ∈ remEdges L N ∧ ({a, c} : Block) ∈ remEdges L N := by
        intro a ha b c hb hc hab hac hbc hAll
        obtain ⟨y', z', hy'B, hz'B, hay', haz', hy'z', hey', hez'⟩ := hB_nbrs a ha
        have hmem_pair : ∀ w ∈ B, w ≠ a → w = b ∨ w = c := fun w hw hwa => by
          rcases hAll w hw with rfl | rfl | rfl <;> tauto
        rcases hmem_pair y' hy'B hay'.symm with rfl | rfl <;> rcases hmem_pair z' hz'B haz'.symm with rfl | rfl
        · exact absurd rfl hy'z'
        · exact ⟨hey', hez'⟩
        · exact ⟨hez', hey'⟩
        · exact absurd rfl hy'z'
      have hAll3 : ∀ w ∈ B, w = v₁ ∨ w = x ∨ w = y := fun w hw => by
        rw [hB_eq3] at hw; simp only [mem_insert, mem_singleton] at hw; exact hw
      obtain ⟨ex, ey⟩ := get_both v₁ hv₁B x y hxB hyB hxv1.symm hyv1.symm hxy hAll3
      obtain ⟨exv, exy⟩ := get_both x hxB v₁ y hv₁B hyB hxv1 hxy hyv1.symm
        (fun w hw => by rcases hAll3 w hw with rfl | rfl | rfl <;> tauto)
      have hbad_x3 : (badColors L c3 N x).card = 3 := by
        have hge3 := hB_ge3 x hxB hxv1
        have hnot9 : deg2 L x ≠ 9 := fun h => hxv1 (by
          have : x ∈ V9B := mem_filter.mpr ⟨hxB, h⟩; rw [hv₁_eq, mem_singleton] at this; exact this)
        have hch := h_bad_char x hxB
        by_cases hx5 : x ∈ B5
        · rcases (by omega : deg2 L x = 6 ∨ deg2 L x = 7 ∨ deg2 L x = 8) with h6 | h7 | h8
          · have := hch.2.2.2.2.2.2.2 h6; omega
          · have := hch.2.2.2.2.2.2.1 h7 hx5; omega
          · have := hch.2.2.2.2.1 h8; omega
        · rcases (by omega : deg2 L x = 6 ∨ deg2 L x = 7 ∨ deg2 L x = 8) with h6 | h7 | h8
          · have := hch.2.2.2.2.2.2.2 h6; omega
          · have := hch.2.2.2.2.2.1 h7 hx5; omega
          · have := hch.2.2.2.2.1 h8; omega
      have hbad_y3 : (badColors L c3 N y).card = 3 := by
        have hge3 := hB_ge3 y hyB hyv1
        have hnot9 : deg2 L y ≠ 9 := fun h => hyv1 (by
          have : y ∈ V9B := mem_filter.mpr ⟨hyB, h⟩; rw [hv₁_eq, mem_singleton] at this; exact this)
        have hch := h_bad_char y hyB
        by_cases hy5 : y ∈ B5
        · rcases (by omega : deg2 L y = 6 ∨ deg2 L y = 7 ∨ deg2 L y = 8) with h6 | h7 | h8
          · have := hch.2.2.2.2.2.2.2 h6; omega
          · have := hch.2.2.2.2.2.2.1 h7 hy5; omega
          · have := hch.2.2.2.2.1 h8; omega
        · rcases (by omega : deg2 L y = 6 ∨ deg2 L y = 7 ∨ deg2 L y = 8) with h6 | h7 | h8
          · have := hch.2.2.2.2.2.2.2 h6; omega
          · have := hch.2.2.2.2.2.1 h7 hy5; omega
          · have := hch.2.2.2.2.1 h8; omega
      have hbad_v4 : (badColors L c3 N v₁).card = 4 := (h_bad_char v₁ hv₁B).2.2.2.1 hv₁9 |>.2.2
      have hdisj_xy : Disjoint (badColors L c3 N x) (badColors L c3 N y) := by
        have hu := h_edge_bad x y hxy exy hxB hyB
        have huc := card_union_add_card_inter (badColors L c3 N x) (badColors L c3 N y)
        rw [hu, card_univ, Fintype.card_fin, hbad_x3, hbad_y3] at huc
        exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
      have hun_xy : badColors L c3 N x ∪ badColors L c3 N y = Finset.univ := h_edge_bad x y hxy exy hxB hyB
      have hv1_sub : Finset.univ ⊆ badColors L c3 N v₁ := fun c _ => by
        rcases mem_union.mp (hun_xy ▸ mem_univ c) with hxc | hyc
        · have hnoty : c ∉ badColors L c3 N y := disjoint_left.mp hdisj_xy hxc
          have hu := h_edge_bad v₁ y hyv1.symm ey hv₁B hyB
          exact (mem_union.mp (hu ▸ mem_univ c)).elim id (fun h => absurd h hnoty)
        · have hnotx : c ∉ badColors L c3 N x := disjoint_left.mp hdisj_xy.symm hyc
          have hu := h_edge_bad v₁ x hxv1.symm ex hv₁B hxB
          exact (mem_union.mp (hu ▸ mem_univ c)).elim id (fun h => absurd h hnotx)
      have h6le4 := card_le_card hv1_sub
      rw [card_univ, Fintype.card_fin, hbad_v4] at h6le4; omega
  ·
    obtain ⟨v₁, v₂, hv12, hV9_eq⟩ := card_eq_two.mp hV9_2
    have hv1V9 : v₁ ∈ V9B := hV9_eq ▸ mem_insert_self _ _
    have hv2V9 : v₂ ∈ V9B := hV9_eq ▸ by simp
    have hv1B : v₁ ∈ B := (mem_filter.mp hv1V9).1
    have hv2B : v₂ ∈ B := (mem_filter.mp hv2V9).1
    have hv1_9 : deg2 L v₁ = 9 := (mem_filter.mp hv1V9).2
    have hv2_9 : deg2 L v₂ = 9 := (mem_filter.mp hv2V9).2
    have hv1U : v₁ ∉ B5 := (h_bad_char v₁ hv1B).2.2.2.1 hv1_9 |>.1
    have hv2U : v₂ ∉ B5 := (h_bad_char v₂ hv2B).2.2.2.1 hv2_9 |>.1
    have hV9_tot2 : 2 ≤ (Finset.univ.filter fun v => deg2 L v = 9).card := by
      refine (le_trans ?_ (card_le_card (insert_subset_iff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hv1_9⟩,
         Finset.singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hv2_9⟩)⟩)))
      rw [card_pair hv12]
    have hV8_0 : (Finset.univ.filter fun v => deg2 L v = 8).card = 0 := by
      have hdisj : Disjoint (Finset.univ.filter fun v => deg2 L v = 9) (Finset.univ.filter fun v => deg2 L v = 8) := by
        rw [disjoint_left]; intro v h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hsub : (Finset.univ.filter fun v => deg2 L v = 9) ∪ (Finset.univ.filter fun v => deg2 L v = 8) ⊆
          Finset.univ.filter fun v => 8 ≤ deg2 L v := fun v hv => by
        rcases mem_union.mp hv with h | h <;> exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp h).2; omega⟩
      have hle := (card_le_card hsub).trans hV89_2
      rw [card_union_of_disjoint hdisj] at hle; omega
    have hV7_le1 : (Finset.univ.filter fun v => deg2 L v = 7).card ≤ 1 := by have := hV7p.2; omega
    let B6 := B.filter fun w => deg2 L w = 6
    by_cases hB6_le2 : B6.card ≤ 2
    · let T := B \ B5
      have hTU : Disjoint T B5 := by rw [disjoint_left]; intro w h1 h2; exact (mem_sdiff.mp h1).2 h2
      let V7T := T.filter fun w => deg2 L w = 7
      let V7B5 := (B ∩ B5).filter fun w => deg2 L w = 7
      have hT_part : T = V9B ∪ V7T ∪ B6 := by
        ext w; simp only [T, V9B, V7T, B6, mem_sdiff, mem_union, mem_filter]
        constructor
        · rintro ⟨hwB, hwB5⟩
          have hch := h_bad_char w hwB
          have hw8 : deg2 L w ≠ 8 := fun h => by
            have hm : w ∈ Finset.univ.filter fun z => deg2 L z = 8 := mem_filter.mpr ⟨mem_univ _, h⟩
            rw [card_eq_zero.mp hV8_0] at hm; exact notMem_empty _ hm
          rcases (show deg2 L w = 9 ∨ deg2 L w = 7 ∨ deg2 L w = 6 by omega) with h9 | h7 | h6
          · exact Or.inl (Or.inl ⟨hwB, h9⟩)
          · exact Or.inl (Or.inr ⟨⟨hwB, hwB5⟩, h7⟩)
          · exact Or.inr ⟨hwB, h6⟩
        · rintro ((⟨hwB, h9⟩ | ⟨⟨hwB, hwB5⟩, _⟩) | ⟨hwB, h6⟩)
          · exact ⟨hwB, fun h => (h_bad_char w hwB).2.2.2.1 h9 |>.1 h⟩
          · exact ⟨hwB, hwB5⟩
          · exact ⟨hwB, (h_bad_char w hwB).2.2.2.2.2.2.2 h6 |>.1⟩
      have hV7_tot_le1 : V7T.card + V7B5.card ≤ 1 := by
        have hdisj : Disjoint V7T V7B5 := by
          rw [disjoint_left]; intro w h1 h2
          exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_inter.mp (mem_filter.mp h2).1).2
        have hsub : V7T ∪ V7B5 ⊆ Finset.univ.filter fun w => deg2 L w = 7 := fun w hw => by
          rcases mem_union.mp hw with h | h
          · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
          · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
        have hle := card_le_card hsub
        rw [card_union_of_disjoint hdisj] at hle; omega
      have hB_B5_sub : B ∩ B5 = V7B5 := by
        ext w; simp only [V7B5, mem_inter, mem_filter]
        refine ⟨fun ⟨hwB, hwB5⟩ => ⟨⟨hwB, hwB5⟩, ?_⟩, fun ⟨h, _⟩ => h⟩
        have hch := h_bad_char w hwB
        have hm := mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hB5 hB5c hwB5
        omega
      by_cases hV7T_0 : V7T.card = 0 ∧ B6.card = 0
      ·
        have hT_eq : T = V9B := by
          rw [hT_part, card_eq_zero.mp hV7T_0.1, card_eq_zero.mp hV7T_0.2, union_empty, union_empty]
        have hBB5_pos : 1 ≤ (B ∩ B5).card := by
          have hc := card_sdiff_add_card_inter B B5
          change T.card + (B ∩ B5).card = B.card at hc
          rw [hT_eq, hV9_2] at hc; omega
        have hBB5_1 : (B ∩ B5).card = 1 := by rw [hB_B5_sub] at hBB5_pos ⊢; omega
        obtain ⟨wB, hwB_eq⟩ := card_eq_one.mp hBB5_1
        have hwB_mem : wB ∈ B ∩ B5 := hwB_eq ▸ mem_singleton_self _
        have hwBB : wB ∈ B := (mem_inter.mp hwB_mem).1
        have hwBB5 : wB ∈ B5 := (mem_inter.mp hwB_mem).2
        have hwB_7 : deg2 L wB = 7 := by
          rw [hB_B5_sub] at hwB_mem; exact (mem_filter.mp hwB_mem).2
        have hwB_bad2 : (badColors L c3 N wB).card = 2 := (h_bad_char wB hwBB).2.2.2.2.2.2.1 hwB_7 hwBB5 |>.2
        have hwBv1 : wB ≠ v₁ := fun h => hv1U (h ▸ hwBB5)
        have hwBv2 : wB ≠ v₂ := fun h => hv2U (h ▸ hwBB5)
        have hB_eq3 : B = {v₁, v₂, wB} := by
          apply eq_of_subset_of_card_le
          · intro w hw
            by_cases hw5 : w ∈ B5
            · have hm : w ∈ B ∩ B5 := mem_inter.mpr ⟨hw, hw5⟩
              rw [hwB_eq, mem_singleton] at hm; simp [hm]
            · have hm : w ∈ T := mem_sdiff.mpr ⟨hw, hw5⟩
              rw [hT_eq, hV9_eq] at hm; rcases mem_insert.mp hm with rfl | h
              · simp
              · rw [mem_singleton.mp h]; simp
          · have hc := card_sdiff_add_card_inter B B5
            change T.card + (B ∩ B5).card = B.card at hc
            rw [hT_eq, hV9_2, hBB5_1] at hc
            rw [card_insert_of_notMem (by simp [hv12, hwBv1.symm]), card_pair hwBv2.symm]; omega
        have get_3 : ∀ a ∈ B, ∀ b c : Fin 12, b ∈ B → c ∈ B → a ≠ b → a ≠ c → b ≠ c →
            (∀ w ∈ B, w = a ∨ w = b ∨ w = c) →
            ({a, b} : Block) ∈ remEdges L N ∧ ({a, c} : Block) ∈ remEdges L N := by
          intro a ha b c hb hc hab hac hbc hAll
          obtain ⟨y', z', hy'B, hz'B, hay', haz', hy'z', hey', hez'⟩ := hB_nbrs a ha
          have hmem_pair : ∀ w ∈ B, w ≠ a → w = b ∨ w = c := fun w hw hwa => by
            rcases hAll w hw with rfl | rfl | rfl <;> tauto
          rcases hmem_pair y' hy'B hay'.symm with rfl | rfl <;> rcases hmem_pair z' hz'B haz'.symm with rfl | rfl
          · exact absurd rfl hy'z'
          · exact ⟨hey', hez'⟩
          · exact ⟨hez', hey'⟩
          · exact absurd rfl hy'z'
        have hAll3 : ∀ w ∈ B, w = v₁ ∨ w = v₂ ∨ w = wB := fun w hw => by
          rw [hB_eq3] at hw; simp only [mem_insert, mem_singleton] at hw; exact hw
        obtain ⟨ev12, ev1w⟩ := get_3 v₁ hv1B v₂ wB hv2B hwBB hv12 hwBv1.symm hwBv2.symm hAll3
        obtain ⟨_, ev2w⟩ := get_3 v₂ hv2B v₁ wB hv1B hwBB hv12.symm hwBv2.symm hwBv1.symm
          (fun w hw => by rcases hAll3 w hw with rfl | rfl | rfl <;> tauto)
        let cB : Fin 6 := c3 ⟨B5, hB5⟩
        have hcB_w : cB ∈ badColors L c3 N wB := mem_union_left _
          (mem_image.mpr ⟨⟨B5, hB5⟩, mem_filter.mpr ⟨mem_attach _ _, hwBB5⟩, rfl⟩)
        have hv1_bad4 : (badColors L c3 N v₁).card = 4 := (h_bad_char v₁ hv1B).2.2.2.1 hv1_9 |>.2.2
        have hv2_bad4 : (badColors L c3 N v₂).card = 4 := (h_bad_char v₂ hv2B).2.2.2.1 hv2_9 |>.2.2
        have hnot_v1 : cB ∉ badColors L c3 N v₁ := fun hc => by
          have hu := h_edge_bad v₁ wB hwBv1.symm ev1w hv1B hwBB
          have huc := card_union_add_card_inter (badColors L c3 N v₁) (badColors L c3 N wB)
          rw [hu, card_univ, Fintype.card_fin, hv1_bad4, hwB_bad2] at huc
          have h0 : (badColors L c3 N v₁ ∩ badColors L c3 N wB).card = 0 := by omega
          rw [card_eq_zero] at h0
          have hm : cB ∈ badColors L c3 N v₁ ∩ badColors L c3 N wB := mem_inter.mpr ⟨hc, hcB_w⟩
          rw [h0] at hm; exact notMem_empty _ hm
        have hnot_v2 : cB ∉ badColors L c3 N v₂ := fun hc => by
          have hu := h_edge_bad v₂ wB hwBv2.symm ev2w hv2B hwBB
          have huc := card_union_add_card_inter (badColors L c3 N v₂) (badColors L c3 N wB)
          rw [hu, card_univ, Fintype.card_fin, hv2_bad4, hwB_bad2] at huc
          have h0 : (badColors L c3 N v₂ ∩ badColors L c3 N wB).card = 0 := by omega
          rw [card_eq_zero] at h0
          have hm : cB ∈ badColors L c3 N v₂ ∩ badColors L c3 N wB := mem_inter.mpr ⟨hc, hcB_w⟩
          rw [h0] at hm; exact notMem_empty _ hm
        have hu12 := h_edge_bad v₁ v₂ hv12 ev12 hv1B hv2B
        rcases mem_union.mp (hu12 ▸ mem_univ cB) with h | h <;> first | exact hnot_v1 h | exact hnot_v2 h
      ·
        have hdisj_T1 : Disjoint V9B V7T := by
          rw [disjoint_left]; intro w h1 h2
          have := (mem_filter.mp h1).2
          have := (mem_filter.mp h2).2
          omega
        have hdisj_T2 : Disjoint (V9B ∪ V7T) B6 := by
          rw [disjoint_left]; intro w h1 h2
          have h6 := (mem_filter.mp h2).2
          rcases mem_union.mp h1 with h | h <;>
            have := (mem_filter.mp h).2 <;> omega
        have hT_card : T.card = 2 + V7T.card + B6.card := by
          rw [hT_part, card_union_of_disjoint hdisj_T2, card_union_of_disjoint hdisj_T1, hV9_2]
        have hs_eq : ∑ v ∈ T, sdeg L v = 4 + 4 * V7T.card + 5 * B6.card := by
          rw [hT_part, sum_union hdisj_T2, sum_union hdisj_T1]
          have hs9 : ∑ v ∈ V9B, sdeg L v = 4 := by
            calc ∑ v ∈ V9B, sdeg L v = ∑ _v ∈ V9B, 2 := sum_congr rfl fun v hv => by
                  have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov v
                  have h9 := (mem_filter.mp hv).2; omega
              _ = 4 := by rw [sum_const, hV9_2, smul_eq_mul]
          have hs7 : ∑ v ∈ V7T, sdeg L v = 4 * V7T.card := by
            calc ∑ v ∈ V7T, sdeg L v = ∑ _v ∈ V7T, 4 := sum_congr rfl fun v hv => by
                  have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov v
                  have h7 := (mem_filter.mp hv).2; omega
              _ = 4 * V7T.card := by rw [sum_const, smul_eq_mul, mul_comm]
          have hs6 : ∑ v ∈ B6, sdeg L v = 5 * B6.card := by
            calc ∑ v ∈ B6, sdeg L v = ∑ _v ∈ B6, 5 := sum_congr rfl fun v hv => by
                  have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov v
                  have h6 := (mem_filter.mp hv).2; omega
              _ = 5 * B6.card := by rw [sum_const, smul_eq_mul, mul_comm]
          omega
        let R := (Finset.univ \ B5) \ T
        have hR_card : R.card = 7 - T.card := by
          have hU7 : (Finset.univ \ B5).card = 7 := by
            have hc := card_sdiff_add_card_inter (Finset.univ : Block) B5
            simp only [univ_inter, card_fin] at hc; omega
          have hsubU : T ⊆ Finset.univ \ B5 := fun w hw => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩
          rw [card_sdiff_of_subset hsubU, hU7]
        have hb2R := bound_2R_sT L hsize hlin hcov hle5 hn51 hL35 hB5 hB5c hTU
        dsimp only at hb2R
        rw [hR_card, hT_card, hs_eq] at hb2R
        have hV7T_le1 : V7T.card ≤ 1 := by omega
        exact stepB_V9_2_arith V7T.card B6.card hV7T_le1 (by omega) hV7T_0 hb2R
    ·
      have hB6_ge3 : 3 ≤ B6.card := by omega
      obtain ⟨S3, hS3sub, hS3c⟩ := exists_subset_card_eq hB6_ge3
      obtain ⟨w₁, w₂, w₃, hw12, hw13, hw23, hS3_eq⟩ := Finset.card_eq_three.mp hS3c
      have hw_props : ∀ w ∈ ({w₁, w₂, w₃} : Block),
          w ∈ B ∧ deg2 L w = 6 ∧ w ∉ B5 ∧ matchedColors N w = ∅ ∧
          blockColors L c3 w = Finset.univ \ badColors L c3 N v₁ ∧
          blockColors L c3 w = Finset.univ \ badColors L c3 N v₂ ∧
          (∃ b₃ b₄ : Block, b₃ ∈ L3 L ∧ b₄ ∈ L3 L ∧ b₃ ≠ b₄ ∧ b₃.card = 3 ∧ b₄.card = 4 ∧
            w ∈ b₃ ∧ w ∈ b₄) := fun w hw => by
        have hwB6 := hS3sub (hS3_eq ▸ hw)
        have hwB := (mem_filter.mp hwB6).1
        have hw6 := (mem_filter.mp hwB6).2
        have hrm := remDeg_add_matched L hV6.1 w
        have hwrem : remDeg L N w = 6 := (mem_filter.mp (hBT6 hwB)).2
        have hm0 : matchedColors N w = ∅ := card_eq_zero.mp (by omega)
        have hbad_eq : badColors L c3 N w = blockColors L c3 w := by unfold badColors; rw [hm0, union_empty]
        obtain ⟨hwU, hd2, b₃, b₄, hb3L3, hb4L3, hb34, hb3c, hb4c, hwb3, hwb4, _⟩ :=
          blocks_of_deg2_eq_6 L hsize hlin hcov hle5 hn51 hsupp hB5 hB5c hw6
        have hw_bad2 : (badColors L c3 N w).card = 2 := by
          rw [badColors_card L hV6.1 hc3 w, hd2, card_eq_zero.mpr hm0]
        obtain ⟨y, z, hyB, hzB, hwy, hwz, hyz, hey, hez⟩ := hB_nbrs w hwB
        have hy4 : 4 ≤ (badColors L c3 N y).card := by have := h_edge_sum w y hwy hey hwB hyB; omega
        have hz4 : 4 ≤ (badColors L c3 N z).card := by have := h_edge_sum w z hwz hez hwB hzB; omega
        have hyV9 : y ∈ V9B := mem_filter.mpr ⟨hyB, hbad4_V9 y hyB hy4⟩
        have hzV9 : z ∈ V9B := mem_filter.mpr ⟨hzB, hbad4_V9 z hzB hz4⟩
        have h_univ : ∀ v ∈ V9B, ({w, v} : Block) ∈ remEdges L N →
            blockColors L c3 w = Finset.univ \ badColors L c3 N v := fun v hv hewv => by
          have hvB := (mem_filter.mp hv).1
          have hv9 := (mem_filter.mp hv).2
          have hwv : w ≠ v := fun h => by rw [h] at hewv; exact absurd (mem_filter.mp (mem_sdiff.mp hewv).1).2 (by simp)
          have hu := h_edge_bad w v hwv hewv hwB hvB
          have hv4 : (badColors L c3 N v).card = 4 := (h_bad_char v hvB).2.2.2.1 hv9 |>.2.2
          have huc := card_union_add_card_inter (badColors L c3 N w) (badColors L c3 N v)
          rw [hu, card_univ, Fintype.card_fin, hw_bad2, hv4] at huc
          have hd : Disjoint (badColors L c3 N w) (badColors L c3 N v) :=
            disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
          rw [← hbad_eq]
          apply eq_of_subset_of_card_le
          · intro c hc; exact mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hd hc⟩
          · rw [card_sdiff_of_subset (Finset.subset_univ _), card_univ, Fintype.card_fin, hv4, hw_bad2]
        have he12 : ({w, v₁} : Block) ∈ remEdges L N ∧ ({w, v₂} : Block) ∈ remEdges L N := by
          rw [hV9_eq] at hyV9 hzV9
          rcases mem_insert.mp hyV9 with rfl | hy2 <;> rcases mem_insert.mp hzV9 with rfl | hz2
          · exact absurd rfl hyz
          · have hzeq := mem_singleton.mp hz2; rw [hzeq] at hez; exact ⟨hey, hez⟩
          · have hyeq := mem_singleton.mp hy2; rw [hyeq] at hey; exact ⟨hez, hey⟩
          · rw [mem_singleton.mp hy2, mem_singleton.mp hz2] at hyz; exact absurd rfl hyz
        exact ⟨hwB, hw6, hwU, hm0, h_univ v₁ hv1V9 he12.1, h_univ v₂ hv2V9 he12.2,
          b₃, b₄, hb3L3, hb4L3, hb34, hb3c, hb4c, hwb3, hwb4⟩
      have hw1 := hw_props w₁ (by simp)
      have hw2 := hw_props w₂ (by simp)
      have hw3 := hw_props w₃ (by simp)
      let C2 := Finset.univ \ badColors L c3 N v₁
      have hC2_card : C2.card = 2 := by
        have hv4 : (badColors L c3 N v₁).card = 4 := (h_bad_char v₁ hv1B).2.2.2.1 hv1_9 |>.2.2
        rw [card_sdiff_of_subset (Finset.subset_univ _), card_univ, Fintype.card_fin, hv4]
      obtain ⟨ca, cb, hcab, hC2_eq⟩ := card_eq_two.mp hC2_card
      let U' := ((Finset.univ \ B5).erase v₁).erase v₂
      have hU'5 : U'.card = 5 := by
        have hU7 : (Finset.univ \ B5).card = 7 := by
          have hc := card_sdiff_add_card_inter (Finset.univ : Block) B5
          simp only [univ_inter, card_fin] at hc; omega
        have hv1_in : v₁ ∈ Finset.univ \ B5 := mem_sdiff.mpr ⟨mem_univ _, hv1U⟩
        have hv2_in : v₂ ∈ (Finset.univ \ B5).erase v₁ := mem_erase.mpr ⟨hv12.symm, mem_sdiff.mpr ⟨mem_univ _, hv2U⟩⟩
        rw [card_erase_of_mem hv2_in, card_erase_of_mem hv1_in, hU7]
      have hblk_U' : ∀ c ∈ C2, ∀ b ∈ L3 L, (hb : b ∈ L3 L) → c3 ⟨b, hb⟩ = c →
          b ≠ B5 → b.card - 1 ≤ (b ∩ U').card := fun c hc b hbL3 _ hcb hbB5 => by
        have hc_not_v1 : c ∉ badColors L c3 N v₁ := (mem_sdiff.mp hc).2
        have hc_not_v2 : c ∉ badColors L c3 N v₂ := by
          have hC2_v2 : C2 = Finset.univ \ badColors L c3 N v₂ :=
            hw1.2.2.2.2.1.symm.trans hw1.2.2.2.2.2.1
          exact (mem_sdiff.mp (hC2_v2 ▸ hc)).2
        have hv1b : v₁ ∉ b := fun h => hc_not_v1 (mem_union_left _ (mem_image.mpr
          ⟨⟨b, hbL3⟩, mem_filter.mpr ⟨mem_attach _ _, h⟩, hcb⟩))
        have hv2b : v₂ ∉ b := fun h => hc_not_v2 (mem_union_left _ (mem_image.mpr
          ⟨⟨b, hbL3⟩, mem_filter.mpr ⟨mem_attach _ _, h⟩, hcb⟩))
        have h1 : (b ∩ B5).card ≤ 1 := hlin b (mem_filter.mp hbL3).1 B5 (mem_filter.mp hB5).1 hbB5
        have hsub : b \ B5 ⊆ b ∩ U' := fun x hx => by
          rcases mem_sdiff.mp hx with ⟨hxb, hxB5⟩
          exact mem_inter.mpr ⟨hxb, mem_erase.mpr ⟨fun h => hv2b (h ▸ hxb),
            mem_erase.mpr ⟨fun h => hv1b (h ▸ hxb), mem_sdiff.mpr ⟨mem_univ _, hxB5⟩⟩⟩⟩
        have hc_s := card_sdiff_add_card_inter b B5
        exact (by omega : b.card - 1 ≤ (b \ B5).card).trans (card_le_card hsub)
      have hno_two_4 : ∀ c ∈ C2, ∀ a b : Block, a ∈ L3 L → b ∈ L3 L → a ≠ b →
          (ha : a ∈ L3 L) → (hb : b ∈ L3 L) → c3 ⟨a, ha⟩ = c → c3 ⟨b, hb⟩ = c →
          a.card = 4 → b.card = 4 → False := fun c hc a b haL3 hbL3 hab _ _ hca hcb ha4 hb4 => by
        have hdisj : Disjoint (a ∩ U') (b ∩ U') := by
          refine Disjoint.mono inter_subset_left inter_subset_left ?_
          by_contra hnd; rw [not_disjoint_iff] at hnd
          obtain ⟨t, ht1, ht2⟩ := hnd
          exact hc3 ⟨a, haL3⟩ ⟨b, hbL3⟩ (fun h => hab (congrArg Subtype.val h)) ⟨t, mem_inter.mpr ⟨ht1, ht2⟩⟩ (hca.trans hcb.symm)
        have haB5 : a ≠ B5 := fun h => by rw [h, hB5c] at ha4; omega
        have hbB5 : b ≠ B5 := fun h => by rw [h, hB5c] at hb4; omega
        have ha3 := hblk_U' c hc a haL3 haL3 hca haB5
        have hb3 := hblk_U' c hc b hbL3 hbL3 hcb hbB5
        have hle := card_le_card (union_subset inter_subset_right inter_subset_right :
          (a ∩ U') ∪ (b ∩ U') ⊆ U')
        rw [card_union_of_disjoint hdisj, hU'5] at hle; omega
      have hno_three : ∀ c ∈ C2, ∀ a b d : Block,
          a ∈ L3 L → b ∈ L3 L → d ∈ L3 L → a ≠ b → a ≠ d → b ≠ d →
          (ha : a ∈ L3 L) → (hb : b ∈ L3 L) → (hd : d ∈ L3 L) →
          c3 ⟨a, ha⟩ = c → c3 ⟨b, hb⟩ = c → c3 ⟨d, hd⟩ = c →
          a ≠ B5 → b ≠ B5 → d ≠ B5 → False := fun c hc a b d haL3 hbL3 hdL3 hab had hbd _ _ _ hca hcb hcd haB5 hbB5 hdB5 => by
        have mk_disj : ∀ x y : Block, ∀ hx : x ∈ L3 L, ∀ hy : y ∈ L3 L, x ≠ y →
            c3 ⟨x, hx⟩ = c → c3 ⟨y, hy⟩ = c → Disjoint (x ∩ U') (y ∩ U') := fun x y hx hy hxy hcx hcy => by
          refine Disjoint.mono inter_subset_left inter_subset_left ?_
          by_contra hnd; rw [not_disjoint_iff] at hnd
          obtain ⟨t, ht1, ht2⟩ := hnd
          exact hc3 ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hxy (congrArg Subtype.val h)) ⟨t, mem_inter.mpr ⟨ht1, ht2⟩⟩ (hcx.trans hcy.symm)
        have hd1 := mk_disj a b haL3 hbL3 hab hca hcb
        have hd2 := mk_disj a d haL3 hdL3 had hca hcd
        have hd3 := mk_disj b d hbL3 hdL3 hbd hcb hcd
        have ha2 : 2 ≤ (a ∩ U').card := Nat.le_trans (by have := (mem_filter.mp haL3).2; omega) (hblk_U' c hc a haL3 haL3 hca haB5)
        have hb2 : 2 ≤ (b ∩ U').card := Nat.le_trans (by have := (mem_filter.mp hbL3).2; omega) (hblk_U' c hc b hbL3 hbL3 hcb hbB5)
        have hd2' : 2 ≤ (d ∩ U').card := Nat.le_trans (by have := (mem_filter.mp hdL3).2; omega) (hblk_U' c hc d hdL3 hdL3 hcd hdB5)
        have hle := card_le_card (union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right :
          (a ∩ U') ∪ (b ∩ U') ∪ (d ∩ U') ⊆ U')
        rw [Finset.union_assoc, card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩),
          card_union_of_disjoint hd3, hU'5] at hle
        omega
      have get_4_and_3 : ∀ w ∈ ({w₁, w₂, w₃} : Block),
          ∃ c4 c3' : Fin 6, ∃ b4 b3 : Block, c4 ∈ C2 ∧ c3' ∈ C2 ∧ c4 ≠ c3' ∧
            b4 ∈ L3 L ∧ b3 ∈ L3 L ∧ b4.card = 4 ∧ b3.card = 3 ∧ w ∈ b4 ∧ w ∈ b3 ∧
            (∃ hb4, c3 ⟨b4, hb4⟩ = c4) ∧ (∃ hb3, c3 ⟨b3, hb3⟩ = c3') := fun w hw => by
        have hp := hw_props w hw
        obtain ⟨b₃, b₄, hb3L3, hb4L3, hb34, hb3c, hb4c, hwb3, hwb4⟩ := hp.2.2.2.2.2.2
        have hC2eq : blockColors L c3 w = C2 := hp.2.2.2.2.1
        have hc3' : c3 ⟨b₃, hb3L3⟩ ∈ C2 := hC2eq ▸ mem_image.mpr
          ⟨⟨b₃, hb3L3⟩, mem_filter.mpr ⟨mem_attach _ _, hwb3⟩, rfl⟩
        have hc4' : c3 ⟨b₄, hb4L3⟩ ∈ C2 := hC2eq ▸ mem_image.mpr
          ⟨⟨b₄, hb4L3⟩, mem_filter.mpr ⟨mem_attach _ _, hwb4⟩, rfl⟩
        have hne : c3 ⟨b₄, hb4L3⟩ ≠ c3 ⟨b₃, hb3L3⟩ := hc3 ⟨b₄, hb4L3⟩ ⟨b₃, hb3L3⟩
          (fun h => hb34.symm (congrArg Subtype.val h)) ⟨w, mem_inter.mpr ⟨hwb4, hwb3⟩⟩
        exact ⟨c3 ⟨b₄, hb4L3⟩, c3 ⟨b₃, hb3L3⟩, b₄, b₃, hc4', hc3', hne, hb4L3, hb3L3, hb4c, hb3c,
          hwb4, hwb3, ⟨hb4L3, rfl⟩, ⟨hb3L3, rfl⟩⟩
      obtain ⟨c4_1, c3_1, b4_1, b3_1, hc41, hc31, hne1, hb41L3, hb31L3, hb41c, hb31c, hw1b4, hw1b3, h41c, h31c⟩ := get_4_and_3 w₁ (by simp)
      obtain ⟨c4_2, c3_2, b4_2, b3_2, hc42, hc32, hne2, hb42L3, hb32L3, hb42c, hb32c, hw2b4, hw2b3, h42c, h32c⟩ := get_4_and_3 w₂ (by simp)
      obtain ⟨c4_3, c3_3, b4_3, b3_3, hc43, hc33, hne3, hb43L3, hb33L3, hb43c, hb33c, hw3b4, hw3b3, h43c, h33c⟩ := get_4_and_3 w₃ (by simp)
      have kill_2_share_4 : ∀ (cm co : Fin 6) (wa wb wc : Fin 12)
          (ba4 bb4 bc4 ba3 bb3 bc3 : Block),
          wa ∈ ({w₁, w₂, w₃} : Block) → wb ∈ ({w₁, w₂, w₃} : Block) →
          wc ∈ ({w₁, w₂, w₃} : Block) → wa ≠ wb → wa ≠ wc → wb ≠ wc →
          cm ∈ C2 → co ∈ C2 → cm ≠ co →
          ba4 ∈ L3 L → bb4 ∈ L3 L → ba4.card = 4 → bb4.card = 4 → wa ∈ ba4 → wb ∈ bb4 →
          (∃ ha, c3 ⟨ba4, ha⟩ = cm) → (∃ hb, c3 ⟨bb4, hb⟩ = cm) →
          ba3 ∈ L3 L → bb3 ∈ L3 L → ba3.card = 3 → bb3.card = 3 → wa ∈ ba3 → wb ∈ bb3 →
          (∃ ha, c3 ⟨ba3, ha⟩ = co) → (∃ hb, c3 ⟨bb3, hb⟩ = co) →
          bc4 ∈ L3 L → bc3 ∈ L3 L → bc4.card = 4 → bc3.card = 3 → wc ∈ bc4 → wc ∈ bc3 →
          (∃ hc4, c3 ⟨bc4, hc4⟩ = cm) ∧ (∃ hc3', c3 ⟨bc3, hc3'⟩ = co) ∨
          (∃ hc4, c3 ⟨bc4, hc4⟩ = co) ∧ (∃ hc3', c3 ⟨bc3, hc3'⟩ = cm) → False := by
        intro cm co wa wb wc ba4 bb4 bc4 ba3 bb3 bc3 hwa hwb hwc hwab hwac hwbc hcm hco hcmco
          hba4L3 hbb4L3 hba4c hbb4c hwa4 hwb4 hba4col hbb4col
          hba3L3 hbb3L3 hba3c hbb3c hwa3 hwb3 hba3col hbb3col
          hbc4L3 hbc3L3 hbc4c hbc3c hwc4 hwc3 hc_or
        have hba4_eq : ba4 = bb4 := by
          by_contra hne
          exact hno_two_4 cm hcm ba4 bb4 hba4L3 hbb4L3 hne hba4col.choose hbb4col.choose hba4col.choose_spec hbb4col.choose_spec hba4c hbb4c
        have hba3_ne_bb3 : ba3 ≠ bb3 := by
          intro h3eq
          have hsub : ({wa, wb} : Block) ⊆ ba4 ∩ ba3 := fun t ht => by
            simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact mem_inter.mpr ⟨hwa4, hwa3⟩
            · exact mem_inter.mpr ⟨hba4_eq ▸ hwb4, h3eq ▸ hwb3⟩
          have hne_blk : ba4 ≠ ba3 := fun h => by rw [h, hba3c] at hba4c; omega
          have h1 := hlin ba4 (mem_filter.mp hba4L3).1 ba3 (mem_filter.mp hba3L3).1 hne_blk
          have hc := card_le_card hsub; rw [card_pair hwab] at hc; omega
        have hba3_B5 : ba3 ≠ B5 := fun h => (hw_props wa hwa).2.2.1 (h ▸ hwa3)
        have hbb3_B5 : bb3 ≠ B5 := fun h => (hw_props wb hwb).2.2.1 (h ▸ hwb3)
        have hbc3_B5 : bc3 ≠ B5 := fun h => (hw_props wc hwc).2.2.1 (h ▸ hwc3)
        have hbc4_B5 : bc4 ≠ B5 := fun h => (hw_props wc hwc).2.2.1 (h ▸ hwc4)
        rcases hc_or with ⟨hc4m, hc3o⟩ | ⟨hc4o, hc3m⟩
        · have hbc4_eq : bc4 = ba4 := by
            by_contra hne
            exact hno_two_4 cm hcm bc4 ba4 hbc4L3 hba4L3 hne hc4m.choose hba4col.choose hc4m.choose_spec hba4col.choose_spec hbc4c hba4c
          have hbc3_in : bc3 = ba3 ∨ bc3 = bb3 := by
            by_contra hnot
            push Not at hnot
            exact hno_three co hco bc3 ba3 bb3 hbc3L3 hba3L3 hbb3L3 hnot.1 hnot.2 hba3_ne_bb3
              hc3o.choose hba3col.choose hbb3col.choose hc3o.choose_spec hba3col.choose_spec hbb3col.choose_spec
              hbc3_B5 hba3_B5 hbb3_B5
          rcases hbc3_in with hbc3_eq | hbc3_eq
          · have hsub : ({wa, wc} : Block) ⊆ ba4 ∩ ba3 := fun t ht => by
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact mem_inter.mpr ⟨hwa4, hwa3⟩
              · exact mem_inter.mpr ⟨hbc4_eq ▸ hwc4, hbc3_eq ▸ hwc3⟩
            have hne_blk : ba4 ≠ ba3 := fun h => by rw [h, hba3c] at hba4c; omega
            have h1 := hlin ba4 (mem_filter.mp hba4L3).1 ba3 (mem_filter.mp hba3L3).1 hne_blk
            have hc := card_le_card hsub; rw [card_pair hwac] at hc; omega
          · have hsub : ({wb, wc} : Block) ⊆ ba4 ∩ bb3 := fun t ht => by
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact mem_inter.mpr ⟨hba4_eq ▸ hwb4, hwb3⟩
              · exact mem_inter.mpr ⟨hbc4_eq ▸ hwc4, hbc3_eq ▸ hwc3⟩
            have hne_blk : ba4 ≠ bb3 := fun h => by rw [h, hbb3c] at hba4c; omega
            have h1 := hlin ba4 (mem_filter.mp hba4L3).1 bb3 (mem_filter.mp hbb3L3).1 hne_blk
            have hc := card_le_card hsub; rw [card_pair hwbc] at hc; omega
        · have hbc4_ne_a3 : bc4 ≠ ba3 := fun h => by rw [h, hba3c] at hbc4c; omega
          have hbc4_ne_b3 : bc4 ≠ bb3 := fun h => by rw [h, hbb3c] at hbc4c; omega
          exact hno_three co hco bc4 ba3 bb3 hbc4L3 hba3L3 hbb3L3 hbc4_ne_a3 hbc4_ne_b3 hba3_ne_bb3
            hc4o.choose hba3col.choose hbb3col.choose hc4o.choose_spec hba3col.choose_spec hbb3col.choose_spec
            hbc4_B5 hba3_B5 hbb3_B5
      have hC2_other : ∀ {a b : Fin 6}, a ∈ C2 → b ∈ C2 → a ≠ b → ∀ c ∈ C2, c ≠ a → c = b := fun {a b} ha hb hab c hc hca => by
        rw [hC2_eq] at ha hb hc
        simp only [mem_insert, mem_singleton] at ha hb hc
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
          first | exact absurd rfl hab | exact absurd rfl hca | rfl
      by_cases h12 : c4_1 = c4_2
      · have h3_12 : c3_2 = c3_1 := hC2_other hc41 hc31 hne1 c3_2 hc32 (h12 ▸ hne2.symm)
        have hc3_opt : (c4_3 = c4_1 ∧ c3_3 = c3_1) ∨ (c4_3 = c3_1 ∧ c3_3 = c4_1) := by
          by_cases h13 : c4_1 = c4_3
          · exact Or.inl ⟨h13.symm, hC2_other hc41 hc31 hne1 c3_3 hc33 (h13 ▸ hne3.symm)⟩
          · exact Or.inr ⟨hC2_other hc41 hc31 hne1 c4_3 hc43 (Ne.symm h13),
              hC2_other hc31 hc41 hne1.symm c3_3 hc33 (fun h => hne3.symm (h.trans (hC2_other hc41 hc31 hne1 c4_3 hc43 (Ne.symm h13)).symm))⟩
        exact kill_2_share_4 c4_1 c3_1 w₁ w₂ w₃ b4_1 b4_2 b4_3 b3_1 b3_2 b3_3 (by simp) (by simp) (by simp)
          hw12 hw13 hw23 hc41 hc31 hne1 hb41L3 hb42L3 hb41c hb42c hw1b4 hw2b4
          h41c ⟨hb42L3, h12 ▸ h42c.choose_spec⟩
          hb31L3 hb32L3 hb31c hb32c hw1b3 hw2b3
          h31c ⟨hb32L3, h3_12 ▸ h32c.choose_spec⟩
          hb43L3 hb33L3 hb43c hb33c hw3b4 hw3b3
          (by rcases hc3_opt with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact Or.inl ⟨⟨hb43L3, ha ▸ h43c.choose_spec⟩, ⟨hb33L3, hb ▸ h33c.choose_spec⟩⟩
              · exact Or.inr ⟨⟨hb43L3, ha ▸ h43c.choose_spec⟩, ⟨hb33L3, hb ▸ h33c.choose_spec⟩⟩)
      · by_cases h13 : c4_1 = c4_3
        · have h3_13 : c3_3 = c3_1 := hC2_other hc41 hc31 hne1 c3_3 hc33 (h13 ▸ hne3.symm)
          have hc2_eq : c4_2 = c3_1 ∧ c3_2 = c4_1 :=
            ⟨hC2_other hc41 hc31 hne1 c4_2 hc42 (Ne.symm h12),
             hC2_other hc31 hc41 hne1.symm c3_2 hc32 (fun h => hne2.symm (h.trans (hC2_other hc41 hc31 hne1 c4_2 hc42 (Ne.symm h12)).symm))⟩
          exact kill_2_share_4 c4_1 c3_1 w₁ w₃ w₂ b4_1 b4_3 b4_2 b3_1 b3_3 b3_2 (by simp) (by simp) (by simp)
            hw13 hw12 hw23.symm hc41 hc31 hne1 hb41L3 hb43L3 hb41c hb43c hw1b4 hw3b4
            h41c ⟨hb43L3, h13 ▸ h43c.choose_spec⟩
            hb31L3 hb33L3 hb31c hb33c hw1b3 hw3b3
            h31c ⟨hb33L3, h3_13 ▸ h33c.choose_spec⟩
            hb42L3 hb32L3 hb42c hb32c hw2b4 hw2b3
            (Or.inr ⟨⟨hb42L3, hc2_eq.1 ▸ h42c.choose_spec⟩, ⟨hb32L3, hc2_eq.2 ▸ h32c.choose_spec⟩⟩)
        · have h4_2 : c4_2 = c3_1 := hC2_other hc41 hc31 hne1 c4_2 hc42 (Ne.symm h12)
          have h4_3 : c4_3 = c3_1 := hC2_other hc41 hc31 hne1 c4_3 hc43 (Ne.symm h13)
          have h3_2 : c3_2 = c4_1 := hC2_other hc31 hc41 hne1.symm c3_2 hc32 (fun h => hne2.symm (h.trans h4_2.symm))
          have h3_3 : c3_3 = c4_1 := hC2_other hc31 hc41 hne1.symm c3_3 hc33 (fun h => hne3.symm (h.trans h4_3.symm))
          exact kill_2_share_4 c3_1 c4_1 w₂ w₃ w₁ b4_2 b4_3 b4_1 b3_2 b3_3 b3_1 (by simp) (by simp) (by simp)
            hw23 hw12.symm hw13.symm hc31 hc41 hne1.symm hb42L3 hb43L3 hb42c hb43c hw2b4 hw3b4
            ⟨hb42L3, h4_2 ▸ h42c.choose_spec⟩ ⟨hb43L3, h4_3 ▸ h43c.choose_spec⟩
            hb32L3 hb33L3 hb32c hb33c hw2b3 hw3b3
            ⟨hb32L3, h3_2 ▸ h32c.choose_spec⟩ ⟨hb33L3, h3_3 ▸ h33c.choose_spec⟩
            hb41L3 hb31L3 hb41c hb31c hw1b4 hw1b3 (Or.inr ⟨h41c, h31c⟩)

end E19H3Leaf

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro L hsize hlin hcov hle5 hcount hL35 hL3le hnocol5 hsupp ⟨c3, hc3⟩
  exact E19H3Leaf.solve_n5_eq_1 L hsize hlin hcov hle5 hcount hL35 hL3le (E19H3Leaf.full_supp_eq_univ L hsupp) hnocol5 c3 hc3
