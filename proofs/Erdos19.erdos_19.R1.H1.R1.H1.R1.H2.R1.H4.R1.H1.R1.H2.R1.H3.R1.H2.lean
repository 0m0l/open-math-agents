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

private def usedMatch (N : Fin 6 → Blocks) (c : Fin 6) : Block :=
  (N c).biUnion id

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

private def T6 (L : Blocks) (N : Fin 6 → Blocks) :
    Block :=
  Finset.univ.filter fun v => remDeg L N v = 6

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

private lemma exists_max_matching (E : Blocks)
    (hE2 : ∀ e ∈ E, e.card = 2) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ∀ e ∈ E, ¬ Disjoint e (M.biUnion id) := by
  let Ms := E.powerset.filter fun M => ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂
  have hne : Ms.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro e₁ he₁; simp at he₁
  obtain ⟨M, hMMs, hmax⟩ := Finset.exists_max_image Ms Finset.card hne
  rcases mem_filter.mp hMMs with ⟨hME, hMdisj⟩
  have hME' : M ⊆ E := Finset.mem_powerset.mp hME
  refine ⟨M, hME', hMdisj, ?_⟩
  intro e heE hdisj
  have henot : e ∉ M := by
    intro heM
    have hs : e ⊆ M.biUnion id := Finset.subset_biUnion_of_mem id heM
    have hle : e.card = 0 := by
      have : e ∩ M.biUnion id = e := inter_eq_left.mpr hs
      rw [disjoint_iff_inter_eq_empty.mp hdisj] at this
      simp [this.symm]
    have := hE2 e heE
    omega
  have hM' : insert e M ∈ Ms := by
    refine mem_filter.mpr ⟨Finset.mem_powerset.mpr (insert_subset_iff.mpr ⟨heE, hME'⟩), ?_⟩
    intro e₁ he₁ e₂ he₂ h12
    rcases mem_insert.mp he₁ with rfl | he₁M <;> rcases mem_insert.mp he₂ with rfl | he₂M
    · exact absurd rfl h12
    · exact hdisj.mono_right (Finset.subset_biUnion_of_mem id he₂M)
    · exact (hdisj.mono_right (Finset.subset_biUnion_of_mem id he₁M)).symm
    · exact hMdisj e₁ he₁M e₂ he₂M h12
  have hlt : M.card < (insert e M).card := by
    rw [card_insert_of_notMem henot]
    omega
  have hle := hmax (insert e M) hM'
  omega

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

private lemma n5_eq_2_O_props (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5le : (L.filter fun b => b.card = 5).card ≤ 2)
    (hL35 : L.card ≤ 35)
    {A B : Block} (hA : A ∈ L3 L) (hB : B ∈ L3 L)
    (hAc : A.card = 5) (hBc : B.card = 5) (hAB : A ≠ B) :
    let W := A ∪ B
    let O := Finset.univ \ W
    (∀ b ∈ L3 L, b ≠ A → b ≠ B → b.card ≤ 4) ∧
    13 ≤ ∑ u ∈ O, sdeg L u := by
  intro W O
  have hle4 : ∀ b ∈ L3 L, b ≠ A → b ≠ B → b.card ≤ 4 := by
    intro b hb hbA hbB
    have hb5 : b.card ≤ 5 := hle5 b (mem_filter.mp hb).1
    by_contra h5
    have hbc : b.card = 5 := by omega
    have hsub : ({A, B, b} : Blocks) ⊆ L.filter (fun x => x.card = 5) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨(mem_filter.mp hA).1, hAc⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hB).1, hBc⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hb).1, hbc⟩
    have hc3 := card_le_card hsub
    rw [card_insert_of_notMem, card_pair hbB.symm] at hc3
    · omega
    · simp [hAB, hbA.symm]
  refine ⟨hle4, ?_⟩
  have hWO : ∀ b ∈ ((L3 L).erase A).erase B, excess b ≤ (b ∩ O).card * (b.card - 1) := by
    intro b hb
    rcases mem_erase.mp hb with ⟨hbB, hb1⟩
    rcases mem_erase.mp hb1 with ⟨hbA, hbL3⟩
    have hb4 := hle4 b hbL3 hbA hbB
    have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
    have hbL : b ∈ L := (mem_filter.mp hbL3).1
    have h1 : (b ∩ A).card ≤ 1 := hlin b hbL A (mem_filter.mp hA).1 hbA
    have h2 : (b ∩ B).card ≤ 1 := hlin b hbL B (mem_filter.mp hB).1 hbB
    have hW : (b ∩ W).card ≤ 2 := by
      calc (b ∩ (A ∪ B)).card
          = (b ∩ A ∪ b ∩ B).card := by rw [Finset.inter_union_distrib_left]
        _ ≤ (b ∩ A).card + (b ∩ B).card := card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add h1 h2
    have hO : (b ∩ O).card = b.card - (b ∩ W).card := by
      have hun : b ∩ W ∪ b ∩ O = b := by
        ext x
        simp only [mem_union, mem_inter, mem_sdiff, mem_univ,
          true_and, O]
        tauto
      have hdis : Disjoint (b ∩ W) (b ∩ O) := by
        rw [disjoint_left]
        intro x h1 h2
        exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
      have hcu := card_union_of_disjoint hdis
      rw [hun] at hcu
      omega
    have hc4 : b.card = 3 ∨ b.card = 4 := by omega
    rcases hc4 with h3 | h4
    · have h32 : Nat.choose 3 2 = 3 := by decide
      simp only [excess, h3, h32]; omega
    · have h42 : Nat.choose 4 2 = 6 := by decide
      simp only [excess, h4, h42]; omega
  have hex31 := sum_excess_ge_31 L hsize hlin hcov hL35
  rw [← add_sum_erase (L3 L) _ hB] at hex31
  have hAB' : A ∈ (L3 L).erase B := mem_erase.mpr ⟨hAB, hA⟩
  rw [← add_sum_erase ((L3 L).erase B) _ hAB'] at hex31
  have h52 : Nat.choose 5 2 = 10 := by decide
  have hexA : excess A = 9 := by simp [excess, hAc, h52]
  have hexB : excess B = 9 := by simp [excess, hBc, h52]
  have h13 : 13 ≤ ∑ b ∈ ((L3 L).erase A).erase B, excess b := by
    have hcomm : ((L3 L).erase A).erase B = ((L3 L).erase B).erase A := by
      ext x; simp only [mem_erase]; tauto
    rw [hcomm]
    omega
  have hsum_le : ∑ b ∈ ((L3 L).erase A).erase B, excess b ≤
      ∑ b ∈ ((L3 L).erase A).erase B, (b ∩ O).card * (b.card - 1) :=
    sum_le_sum (fun b hb => hWO b hb)
  have hdisjA : Disjoint O A := by
    rw [disjoint_left]
    intro x hx hxA
    exact (mem_sdiff.mp hx).2 (mem_union_left B hxA)
  have hdisjB : Disjoint O B := by
    rw [disjoint_left]
    intro x hx hxB
    exact (mem_sdiff.mp hx).2 (mem_union_right A hxB)
  have hsum_eq : ∑ b ∈ ((L3 L).erase A).erase B, (b ∩ O).card * (b.card - 1) =
      ∑ u ∈ O, sdeg L u := by
    rw [← sum_inter_sdeg L O]
    rw [← add_sum_erase (L3 L) _ hB, ← add_sum_erase ((L3 L).erase B) _ hAB']
    have h0A : A ∩ O = ∅ := disjoint_iff_inter_eq_empty.mp hdisjA.symm
    have h0B : B ∩ O = ∅ := disjoint_iff_inter_eq_empty.mp hdisjB.symm
    have hcomm : ((L3 L).erase A).erase B = ((L3 L).erase B).erase A := by
      ext x; simp only [mem_erase]; tauto
    rw [hcomm]
    simp [h0A, h0B]
  omega

private lemma n5_eq_2_max_one_V9_in_O (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5le : (L.filter fun b => b.card = 5).card ≤ 2)
    (hL35 : L.card ≤ 35)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    {A B : Block} (hA : A ∈ L3 L) (hB : B ∈ L3 L)
    (hAc : A.card = 5) (hBc : B.card = 5) (hAB : A ≠ B) :
    ((Finset.univ \ (A ∪ B)).filter fun u => deg2 L u = 9).card ≤ 1 := by
  let O := Finset.univ \ (A ∪ B)
  obtain ⟨hle4, h13⟩ := n5_eq_2_O_props L hsize hlin hcov hle5 hn5le hL35 hA hB hAc hBc hAB
  by_contra hgt
  change ¬(O.filter fun u => deg2 L u = 9).card ≤ 1 at hgt
  have h2 : 2 ≤ (O.filter fun u => deg2 L u = 9).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h2
  have hxO : x ∈ O := (mem_filter.mp hx).1
  have hx9 : deg2 L x = 9 := (mem_filter.mp hx).2
  have hyO : y ∈ O := (mem_filter.mp hy).1
  have hy9 : deg2 L y = 9 := (mem_filter.mp hy).2
  have hsx : sdeg L x = 2 := by have := deg2_add_sdeg_eq_11 L hsize hlin hcov x; omega
  have hsy : sdeg L y = 2 := by have := deg2_add_sdeg_eq_11 L hsize hlin hcov y; omega
  have hO3 : O.card ≤ 3 := by
    have hAB1 := hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hAB
    have hW9 : 9 ≤ (A ∪ B).card := by
      have hu := card_union_add_card_inter A B
      omega
    have hc := card_sdiff_add_card_inter (Finset.univ : Block) (A ∪ B)
    simp only [univ_inter, card_fin] at hc
    change O.card + (A ∪ B).card = 12 at hc
    omega
  by_cases hO2 : O.card = 2
  · have hOeq : O = {x, y} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hxO, Finset.singleton_subset_iff.mpr hyO⟩)
      (by rw [card_pair hxy, hO2])).symm
    change 13 ≤ ∑ u ∈ O, sdeg L u at h13
    rw [hOeq, sum_pair hxy] at h13
    omega
  · have hOeq3 : O.card = 3 := by
      have hge2 : 2 ≤ O.card := one_lt_card.mpr ⟨x, hxO, y, hyO, hxy⟩
      omega
    have hW9 : (A ∪ B).card = 9 := by
      have hc := card_sdiff_add_card_inter (Finset.univ : Block) (A ∪ B)
      simp only [univ_inter, card_fin] at hc
      change O.card + (A ∪ B).card = 12 at hc
      omega
    have hAB1 : (A ∩ B).card = 1 := by
      have hu := card_union_add_card_inter A B
      have hle := hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hAB
      omega
    obtain ⟨w₀, hw₀⟩ := card_eq_one.mp hAB1
    have hw₀A : w₀ ∈ A := (mem_inter.mp (hw₀ ▸ mem_singleton_self _)).1
    have hw₀B : w₀ ∈ B := (mem_inter.mp (hw₀ ▸ mem_singleton_self _)).2
    have hzex : ∃ z ∈ O, z ≠ x ∧ z ≠ y := by
      by_contra hno
      have hsub : O ⊆ {x, y} := by
        intro u hu
        by_contra hm
        simp only [mem_insert, mem_singleton] at hm
        exact hno ⟨u, hu, fun h => hm (Or.inl h), fun h => hm (Or.inr h)⟩
      have hc := card_le_card hsub
      rw [card_pair hxy] at hc
      omega
    rcases hzex with ⟨z, hzO, hzx, hzy⟩
    have hex31 := sum_excess_ge_31 L hsize hlin hcov hL35
    rw [← add_sum_erase (L3 L) _ hB] at hex31
    have hAB' : A ∈ (L3 L).erase B := mem_erase.mpr ⟨hAB, hA⟩
    rw [← add_sum_erase ((L3 L).erase B) _ hAB'] at hex31
    have hex13 : 13 ≤ ∑ b ∈ (((L3 L).erase B).erase A), excess b := by
      have h52 : Nat.choose 5 2 = 10 := by decide
      have : excess A = 9 := by simp [excess, hAc, h52]
      have : excess B = 9 := by simp [excess, hBc, h52]
      omega
    let R := (((L3 L).erase B).erase A)
    let Rxy := R.filter fun b => x ∈ b ∨ y ∈ b
    let Rz := R.filter fun b => x ∉ b ∧ y ∉ b
    have hpart : ∑ b ∈ R, excess b = ∑ b ∈ Rxy, excess b + ∑ b ∈ Rz, excess b := by
      rw [← Finset.sum_filter_add_sum_filter_not R (fun b => x ∈ b ∨ y ∈ b)]
      congr 1
      refine sum_congr ?_ (fun _ _ => rfl)
      ext b; simp [Rz]
    have hRxy : ∑ b ∈ Rxy, excess b ≤ 4 := by
      have hsub : ∀ b ∈ Rxy, excess b ≤ (b ∩ {x, y}).card * (b.card - 1) := by
        intro b hb
        have hbR := (mem_filter.mp hb).1
        have hmem := (mem_filter.mp hb).2
        have hbL3 := (mem_erase.mp (mem_erase.mp hbR).2).2
        have hbB : b ≠ B := (mem_erase.mp (mem_erase.mp hbR).2).1
        have hbA : b ≠ A := (mem_erase.mp hbR).1
        have hb4 := hle4 b hbL3 hbA hbB
        have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
        have hinter : 1 ≤ (b ∩ {x, y}).card := by
          refine card_pos.mpr ?_
          rcases hmem with hxb | hyb
          · exact ⟨x, mem_inter.mpr ⟨hxb, by simp⟩⟩
          · exact ⟨y, mem_inter.mpr ⟨hyb, by simp⟩⟩
        have hc4 : b.card = 3 ∨ b.card = 4 := by omega
        rcases hmem with hxb | hyb
        · have hle_sx : b.card - 1 ≤ sdeg L x :=
            Finset.single_le_sum (f := fun t : Block => t.card - 1)
              (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hbL3, hxb⟩)
          have h32 : Nat.choose 3 2 = 3 := by decide
          have hb3eq : b.card = 3 := by omega
          simp only [excess, hb3eq, h32]
          omega
        · have hle_sy : b.card - 1 ≤ sdeg L y :=
            Finset.single_le_sum (f := fun t : Block => t.card - 1)
              (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hbL3, hyb⟩)
          have h32 : Nat.choose 3 2 = 3 := by decide
          have hb3eq : b.card = 3 := by omega
          simp only [excess, hb3eq, h32]
          omega
      calc
        ∑ b ∈ Rxy, excess b ≤ ∑ b ∈ Rxy, (b ∩ {x, y}).card * (b.card - 1) :=
          sum_le_sum hsub
        _ ≤ ∑ b ∈ L3 L, (b ∩ {x, y}).card * (b.card - 1) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro b hb
          have hbR := (mem_filter.mp hb).1
          exact (mem_erase.mp (mem_erase.mp hbR).2).2
        _ = sdeg L x + sdeg L y := by
          rw [sum_inter_sdeg, sum_pair hxy]
        _ = 4 := by omega
    have hRz : ∑ b ∈ Rz, excess b ≤ 8 := by
      have hOeq : O = {x, y, z} := by
        refine (eq_of_subset_of_card_le ?_ ?_).symm
        · intro u hu
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        · rw [card_insert_of_notMem (by simp [hxy, hzx.symm]),
            card_pair hzy.symm, hOeq3]
      have hRz_props : ∀ b ∈ Rz, b.card = 3 ∧ z ∈ b ∧ (b ∩ (A.erase w₀)).card = 1 := by
        intro b hb
        have hbR := (mem_filter.mp hb).1
        have hno := (mem_filter.mp hb).2
        have hbL3 := (mem_erase.mp (mem_erase.mp hbR).2).2
        have hbB : b ≠ B := (mem_erase.mp (mem_erase.mp hbR).2).1
        have hbA : b ≠ A := (mem_erase.mp hbR).1
        have hbL : b ∈ L := (mem_filter.mp hbL3).1
        have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
        have hb4 := hle4 b hbL3 hbA hbB
        have h1 : (b ∩ A).card ≤ 1 := hlin b hbL A (mem_filter.mp hA).1 hbA
        have h2 : (b ∩ B).card ≤ 1 := hlin b hbL B (mem_filter.mp hB).1 hbB
        have hsub : b ⊆ (b ∩ A) ∪ (b ∩ B) ∪ {z} := by
          intro u hu
          by_cases huW : u ∈ A ∪ B
          · rcases mem_union.mp huW with huA | huB
            · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hu, huA⟩))
            · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hu, huB⟩))
          · have huO : u ∈ O := mem_sdiff.mpr ⟨mem_univ _, huW⟩
            rw [hOeq] at huO
            simp only [mem_insert, mem_singleton] at huO
            rcases huO with rfl | rfl | rfl
            · exact absurd hu hno.1
            · exact absurd hu hno.2
            · exact mem_union_right _ (mem_singleton_self _)
        have hw₀b : w₀ ∉ b := by
          intro hw₀in
          have hsubA : b ∩ A ⊆ {w₀} := by
            intro u hu
            have hle1 : (b ∩ A).card ≤ 1 := h1
            have hw1 : w₀ ∈ b ∩ A := mem_inter.mpr ⟨hw₀in, hw₀A⟩
            have hcard1 : (b ∩ A).card = 1 :=
              le_antisymm hle1 (card_pos.mpr ⟨w₀, hw1⟩)
            obtain ⟨t, ht⟩ := card_eq_one.mp hcard1
            rw [ht] at hw1 hu
            rw [mem_singleton.mp hu, ← mem_singleton.mp hw1]
            exact mem_singleton_self _
          have hsubB : b ∩ B ⊆ {w₀} := by
            intro u hu
            have hw1 : w₀ ∈ b ∩ B := mem_inter.mpr ⟨hw₀in, hw₀B⟩
            have hcard1 : (b ∩ B).card = 1 :=
              le_antisymm h2 (card_pos.mpr ⟨w₀, hw1⟩)
            obtain ⟨t, ht⟩ := card_eq_one.mp hcard1
            rw [ht] at hw1 hu
            rw [mem_singleton.mp hu, ← mem_singleton.mp hw1]
            exact mem_singleton_self _
          have hsub2 : b ⊆ {w₀, z} := by
            intro u hu
            have hm := hsub hu
            simp only [mem_union, mem_singleton] at hm
            rcases hm with (huA | huB) | rfl
            · have := mem_singleton.mp (hsubA huA); simp [this]
            · have := mem_singleton.mp (hsubB huB); simp [this]
            · simp
          have hc2 := (card_le_card hsub2).trans (Finset.card_le_two)
          omega
        have hc_sub := card_le_card hsub
        have hc_le : ((b ∩ A) ∪ (b ∩ B) ∪ {z}).card ≤ (b ∩ A).card + (b ∩ B).card + 1 :=
          (card_union_le _ _).trans (by
            simpa [card_singleton] using Nat.add_le_add_right (card_union_le _ _) 1)
        have hb3eq : b.card = 3 := by omega
        have hbA1 : (b ∩ A).card = 1 := by omega
        have hzb : z ∈ b := by
          by_contra hnz
          have hsub' : b ⊆ (b ∩ A) ∪ (b ∩ B) := by
            intro u hu
            rcases mem_union.mp (hsub hu) with h12 | hzu
            · exact h12
            · exact absurd hu (mem_singleton.mp hzu ▸ hnz)
          have := (card_le_card hsub').trans (card_union_le _ _)
          omega
        have hAe : b ∩ A.erase w₀ = b ∩ A := by
          ext u
          simp only [mem_inter, mem_erase]
          constructor
          · rintro ⟨hu, _, huA⟩; exact ⟨hu, huA⟩
          · rintro ⟨hu, huA⟩; exact ⟨hu, fun h => by subst h; exact hw₀b hu, huA⟩
        exact ⟨hb3eq, hzb, by rw [hAe]; exact hbA1⟩
      have hcard_Rz : Rz.card ≤ 4 := by
        have hsum1 : Rz.card = ∑ b ∈ Rz, (b ∩ A.erase w₀).card := calc
          Rz.card = ∑ _b ∈ Rz, 1 := by simp
          _ = ∑ b ∈ Rz, (b ∩ A.erase w₀).card := sum_congr rfl (fun b hb => (hRz_props b hb).2.2.symm)
        rw [hsum1, ← card_biUnion]
        · refine (card_le_card ?_).trans (by rw [card_erase_of_mem hw₀A, hAc])
          intro u hu
          rcases mem_biUnion.mp hu with ⟨b, _hb, hu⟩
          exact (mem_inter.mp hu).2
        · intro b₁ hb₁ b₂ hb₂ h12
          dsimp only [Function.onFun]
          rw [disjoint_left]
          intro u hu1 hu2
          have hb₁R := (mem_filter.mp hb₁).1
          have hb₂R := (mem_filter.mp hb₂).1
          have hb₁L := (mem_filter.mp (mem_erase.mp (mem_erase.mp hb₁R).2).2).1
          have hb₂L := (mem_filter.mp (mem_erase.mp (mem_erase.mp hb₂R).2).2).1
          have hzu : z ≠ u := by
            intro hzeq
            subst hzeq
            have huA : z ∈ A := mem_of_mem_erase (mem_inter.mp hu1).2
            exact (mem_sdiff.mp hzO).2 (mem_union_left B huA)
          have hsub : ({z, u} : Block) ⊆ b₁ ∩ b₂ := by
            intro t ht
            simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact mem_inter.mpr ⟨(hRz_props b₁ hb₁).2.1, (hRz_props b₂ hb₂).2.1⟩
            · exact mem_inter.mpr ⟨(mem_inter.mp hu1).1, (mem_inter.mp hu2).1⟩
          have hc := card_le_card hsub
          rw [card_pair hzu] at hc
          have := hlin b₁ hb₁L b₂ hb₂L h12
          omega
      calc
        ∑ b ∈ Rz, excess b = ∑ _b ∈ Rz, 2 := by
          refine sum_congr rfl ?_
          intro b hb
          simp [excess, (hRz_props b hb).1]
        _ = 2 * Rz.card := by simp [sum_const, mul_comm]
        _ ≤ 8 := by omega
    dsimp only [R] at hpart
    omega

private lemma n5_eq_2_W_V7_diff_le_two (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5le : (L.filter fun b => b.card = 5).card ≤ 2)
    (hL35 : L.card ≤ 35)
    {A B : Block} (hA : A ∈ L3 L) (hB : B ∈ L3 L)
    (hAc : A.card = 5) (hBc : B.card = 5) (hAB : A ≠ B) :
    ((A \ B).filter fun w => deg2 L w = 7).card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ ((A \ B).filter fun w => deg2 L w = 7).card := by omega
  obtain ⟨T, hTsub, hT3⟩ := exists_subset_card_eq h3
  have hTd3 : ∀ w ∈ T, d3 L w = 1 ∧ ∀ b ∈ L3 L, w ∈ b → b = A := by
    intro w hw
    have hwF := hTsub hw
    rcases mem_filter.mp hwF with ⟨hwAB, hw7⟩
    have hwA : w ∈ A := (mem_sdiff.mp hwAB).1
    have hsum := deg2_add_sdeg_eq_11 L hsize hlin hcov w
    have hs := sdeg_ge_of_mem_pentad L hA hAc hwA
    have hs4 : sdeg L w = 4 := by omega
    have huniq : ∀ b ∈ L3 L, w ∈ b → b = A := by
      intro b hb hwb
      by_contra hne
      have hsub : ({A, b} : Blocks) ⊆ (L3 L).filter fun x => w ∈ x := by
        intro t ht
        rcases mem_insert.mp ht with rfl | ht'
        · exact mem_filter.mpr ⟨hA, hwA⟩
        · rw [mem_singleton.mp ht']; exact mem_filter.mpr ⟨hb, hwb⟩
      have hs_le := Finset.sum_le_sum_of_subset (f := fun t : Block => t.card - 1) hsub
      rw [sum_pair (Ne.symm hne), hAc] at hs_le
      have hb3 : 3 ≤ b.card := (mem_filter.mp hb).2
      change 4 + (b.card - 1) ≤ sdeg L w at hs_le
      omega
    have hfilt1 : (L3 L).filter (fun x => w ∈ x) = {A} := eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨hA, hwA⟩, fun b hb => huniq b (mem_filter.mp hb).1 (mem_filter.mp hb).2⟩
    exact ⟨by unfold d3; rw [hfilt1, card_singleton], huniq⟩
  let Arem := A \ T
  have hTA : T ⊆ A := hTsub.trans (Finset.filter_subset _ _ |>.trans sdiff_subset)
  have hArem_card : Arem.card = 2 := by
    rw [card_sdiff_of_subset hTA, hAc, hT3]
  let O := Finset.univ \ (A ∪ B)
  let S := (Arem \ B) ∪ O
  have hS4 : S.card ≤ 4 := by
    have hAB1 := hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hAB
    have hc_disj : Disjoint (Arem \ B) O := by
      rw [disjoint_left]
      intro x hx1 hx2
      exact (mem_sdiff.mp hx2).2 (mem_union_left B
        (mem_sdiff.mp (mem_sdiff.mp hx1).1).1)
    have hArem_split : (Arem \ B).card + (Arem ∩ B).card = Arem.card :=
      card_sdiff_add_card_inter Arem B
    have hO_card : O.card = 12 - (A ∪ B).card := by
      have hc := card_sdiff_add_card_inter (Finset.univ : Block) (A ∪ B)
      simp only [univ_inter, card_fin] at hc
      change O.card + (A ∪ B).card = 12 at hc
      omega
    have hW_card : (A ∪ B).card + (A ∩ B).card = 10 := by
      have hu := card_union_add_card_inter A B
      omega
    have hTB : Disjoint T B := by
      rw [disjoint_left]
      intro x hxT hxB
      exact (mem_sdiff.mp (mem_filter.mp (hTsub hxT)).1).2 hxB
    have hAB_eq : Arem ∩ B = A ∩ B := by
      ext x
      simp only [Arem, mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨hxA, _⟩, hxB⟩; exact ⟨hxA, hxB⟩
      · rintro ⟨hxA, hxB⟩; exact ⟨⟨hxA, fun hxT => disjoint_left.mp hTB hxT hxB⟩, hxB⟩
    have hAB_c : (Arem ∩ B).card = (A ∩ B).card := congrArg Finset.card hAB_eq
    rw [card_union_of_disjoint hc_disj]
    omega
  obtain ⟨hle4, _⟩ := n5_eq_2_O_props L hsize hlin hcov hle5 hn5le hL35 hA hB hAc hBc hAB
  have h13 : 13 ≤ ∑ b ∈ ((L3 L).erase A).erase B, excess b := by
    have hex31 := sum_excess_ge_31 L hsize hlin hcov hL35
    rw [← add_sum_erase (L3 L) _ hB] at hex31
    have hAB' : A ∈ (L3 L).erase B := mem_erase.mpr ⟨hAB, hA⟩
    rw [← add_sum_erase ((L3 L).erase B) _ hAB'] at hex31
    have h52 : Nat.choose 5 2 = 10 := by decide
    have : excess A = 9 := by simp [excess, hAc, h52]
    have : excess B = 9 := by simp [excess, hBc, h52]
    have hcomm : ((L3 L).erase A).erase B = ((L3 L).erase B).erase A := by
      ext x; simp only [mem_erase]; tauto
    rw [hcomm]
    omega
  have hbound : ∀ b ∈ ((L3 L).erase A).erase B, excess b ≤ 2 * (b ∩ S).card.choose 2 := by
    intro b hb
    rcases mem_erase.mp hb with ⟨hbB, hb1⟩
    rcases mem_erase.mp hb1 with ⟨hbA, hbL3⟩
    have hb4 := hle4 b hbL3 hbA hbB
    have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
    have hbL : b ∈ L := (mem_filter.mp hbL3).1
    have hbB_le : (b ∩ B).card ≤ 1 := hlin b hbL B (mem_filter.mp hB).1 hbB
    have hdisjT : Disjoint b T := by
      rw [disjoint_left]
      intro w hwb hwT
      exact hbA ((hTd3 w hwT).2 b hbL3 hwb)
    have hsub : b ⊆ (b ∩ B) ∪ (b ∩ S) := by
      intro x hx
      by_cases hxB : x ∈ B
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxB⟩)
      · by_cases hxA : x ∈ A
        · have hxnt : x ∉ T := fun h => disjoint_left.mp hdisjT hx h
          exact mem_union_right _ (mem_inter.mpr ⟨hx,
            mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxA, hxnt⟩, hxB⟩)⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hx,
            mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, by simp [hxA, hxB]⟩)⟩)
    have hcl := (card_le_card hsub).trans (card_union_le _ _)
    have hr : b.card - 1 ≤ (b ∩ S).card := by omega
    have hc4 : b.card = 3 ∨ b.card = 4 := by omega
    have h42 : Nat.choose 4 2 = 6 := by decide
    rcases hc4 with h3 | h4
    · have : 2 ≤ (b ∩ S).card := by omega
      have hch : 1 ≤ (b ∩ S).card.choose 2 := by
        calc 1 = Nat.choose 2 2 := by decide
          _ ≤ (b ∩ S).card.choose 2 := Nat.choose_le_choose 2 this
      simp [excess, h3]; omega
    · have : 3 ≤ (b ∩ S).card := by omega
      have hch : 3 ≤ (b ∩ S).card.choose 2 := by
        calc 3 = Nat.choose 3 2 := by decide
          _ ≤ (b ∩ S).card.choose 2 := Nat.choose_le_choose 2 this
      simp [excess, h4, h42]; omega
  have hsum_le := sum_le_sum hbound
  rw [← mul_sum] at hsum_le
  have hsub_F : ((L3 L).erase A).erase B ⊆ L3 L :=
    (erase_subset _ _).trans (erase_subset _ _)
  have hlin3 : ∀ a ∈ L3 L, ∀ b ∈ L3 L, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hab => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
  have hpair_le : ∑ b ∈ ((L3 L).erase A).erase B, (b ∩ S).card.choose 2 ≤ S.card.choose 2 :=
    (sum_le_sum_of_subset_of_nonneg hsub_F (fun _ _ _ => Nat.zero_le _)).trans
      (sum_choose_two_inter_le_subset (L3 L) hlin3 S)
  have hS_choose : S.card.choose 2 ≤ 6 := by
    calc S.card.choose 2 ≤ Nat.choose 4 2 := Nat.choose_le_choose 2 hS4
      _ = 6 := by decide
  omega

private lemma greedy_u_aux (L : Blocks) (c3 : ↑(L3 L) → Fin 6)
    (W : Block) :
    ∀ (N0 : Fin 6 → Blocks) (u : Fin 12)
    (S_used : Block) (cs : List (Fin 6)),
    ValidMatch L c3 N0 → cs.Nodup → u ∈ Finset.univ \ W →
    (∀ e ∈ Finset.univ.biUnion N0, u ∈ e → e ⊆ insert u S_used) →
    (∀ c ∈ cs, c ∉ badColors L c3 N0 u) →
    (∀ c ∈ cs, ((W.filter fun w => {u, w} ∈ L2 L) \ (supp3 L c3 c ∪ usedMatch N0 c ∪ S_used)).card ≥ cs.length) →
    ∃ N1 : Fin 6 → Blocks,
      ValidMatch L c3 N1 ∧
      (∀ c, c ∉ cs → N1 c = N0 c) ∧
      (∀ c ∈ cs, ∃ w ∈ W, {u, w} ∈ L2 L ∧ N1 c = insert {u, w} (N0 c)) ∧
      (∀ v : Fin 12, remDeg L N1 v ≤ remDeg L N0 v) ∧
      remDeg L N1 u = remDeg L N0 u - cs.length := by
  intro N0 u S_used cs
  induction cs generalizing N0 S_used with
  | nil =>
    intro hV _ _ _ _ _
    exact ⟨N0, hV, fun _ _ => rfl, fun _ hc => by simp at hc, fun _ => le_rfl, by simp⟩
  | cons c cs ih =>
    intro hV hnd huO hSu hbad hcard
    rw [List.nodup_cons] at hnd
    have hc_not_cs : c ∉ cs := hnd.1
    have hcand_ge : 1 ≤ ((W.filter fun w => {u, w} ∈ L2 L) \ (supp3 L c3 c ∪ usedMatch N0 c ∪ S_used)).card := by
      have := hcard c (by simp)
      simp only [List.length_cons] at this
      omega
    obtain ⟨w, hw⟩ := card_pos.mp hcand_ge
    rcases mem_sdiff.mp hw with ⟨hwf, hwnot⟩
    rcases mem_filter.mp hwf with ⟨hwW, hwL2⟩
    have huw : u ≠ w := by
      intro heq
      exact (mem_sdiff.mp huO).2 (heq ▸ hwW)
    have he_rem : ({u, w} : Block) ∈ remEdges L N0 := by
      refine mem_sdiff.mpr ⟨hwL2, ?_⟩
      intro hm
      have hsub := hSu {u, w} hm (by simp)
      have hwSu : w ∈ insert u S_used := hsub (by simp)
      simp only [mem_insert] at hwSu
      rcases hwSu with rfl | hwS
      · exact huw rfl
      · exact hwnot (mem_union_right _ hwS)
    have hcu : c ∉ badColors L c3 N0 u := hbad c (by simp)
    have hcw : c ∉ badColors L c3 N0 w := by
      intro hbw
      rcases mem_union.mp hbw with hbw3 | hbwM
      · rcases mem_image.mp hbw3 with ⟨⟨b, hbL3⟩, hwb, hcb⟩
        exact hwnot (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
          ⟨⟨b, hbL3⟩, mem_filter.mpr ⟨mem_attach _ _, hcb⟩, (mem_filter.mp hwb).2⟩)))
      · rcases (mem_filter.mp hbwM).2 with ⟨e, heNc, hwe⟩
        exact hwnot (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨e, heNc, hwe⟩)))
    obtain ⟨hV_mid, hrem_mid⟩ := insert_edge_ValidMatch L hV u w huw he_rem c hcu hcw
    let Nmid : Fin 6 → Blocks := fun i => if i = c then insert {u, w} (N0 c) else N0 i
    have hSu_mid : ∀ e ∈ Finset.univ.biUnion Nmid, u ∈ e → e ⊆ insert u (insert w S_used) := by
      intro e he hue
      rcases mem_biUnion.mp he with ⟨i, _, hi⟩
      by_cases hic : i = c
      · rw [hic] at hi
        simp only [Nmid, ↓reduceIte, mem_insert] at hi
        rcases hi with rfl | hi
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · exact (hSu e (mem_biUnion.mpr ⟨c, mem_univ _, hi⟩) hue).trans
            (Finset.insert_subset_insert u (Finset.subset_insert w S_used))
      · simp only [Nmid, if_neg hic] at hi
        exact (hSu e (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩) hue).trans
          (Finset.insert_subset_insert u (Finset.subset_insert w S_used))
    have hbad_mid : ∀ c' ∈ cs, c' ∉ badColors L c3 Nmid u := by
      intro c' hc' hbm
      have hc'ne : c' ≠ c := fun h => hc_not_cs (h ▸ hc')
      have hbad0 : c' ∉ badColors L c3 N0 u := hbad c' (by simp [hc'])
      rcases mem_union.mp hbm with h3 | hM
      · exact hbad0 (mem_union_left _ h3)
      · rcases (mem_filter.mp hM).2 with ⟨e, heNc', hue⟩
        simp only [Nmid, if_neg hc'ne] at heNc'
        exact hbad0 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ⟨e, heNc', hue⟩⟩))
    have hcard_mid : ∀ c' ∈ cs,
        ((W.filter fun x => {u, x} ∈ L2 L) \ (supp3 L c3 c' ∪ usedMatch Nmid c' ∪ insert w S_used)).card ≥
        cs.length := by
      intro c' hc'
      have hc'ne : c' ≠ c := fun h => hc_not_cs (h ▸ hc')
      have hNmid_c' : Nmid c' = N0 c' := by simp [Nmid, hc'ne]
      have hsub : ((W.filter fun x => {u, x} ∈ L2 L) \ (supp3 L c3 c' ∪ usedMatch Nmid c' ∪ insert w S_used)) =
          ((W.filter fun x => {u, x} ∈ L2 L) \ (supp3 L c3 c' ∪ usedMatch N0 c' ∪ S_used)).erase w := by
        ext x
        simp only [hNmid_c', usedMatch, mem_sdiff, mem_union, mem_insert,
          mem_erase]
        tauto
      rw [hsub]
      have h0 := hcard c' (by simp [hc'])
      simp only [List.length_cons] at h0
      have hle := Finset.pred_card_le_card_erase (s := (W.filter fun x => {u, x} ∈ L2 L) \
        (supp3 L c3 c' ∪ usedMatch N0 c' ∪ S_used)) (a := w)
      omega
    obtain ⟨N1, hN1V, hN1_out, hN1_in, hN1_rem_le, hN1_u⟩ :=
      ih Nmid (insert w S_used) hV_mid hnd.2 huO hSu_mid hbad_mid hcard_mid
    refine ⟨N1, hN1V, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hic : i ≠ c := fun h => hi (by simp [h])
      have hics : i ∉ cs := fun h => hi (by simp [h])
      rw [hN1_out i hics]
      simp [Nmid, hic]
    · intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · refine ⟨w, hwW, hwL2, ?_⟩
        rw [hN1_out _ hc_not_cs]
        simp [Nmid]
      · obtain ⟨w', hw'W, hw'L2, hN1i⟩ := hN1_in i hi
        have hine : i ≠ c := fun h => hc_not_cs (h ▸ hi)
        refine ⟨w', hw'W, hw'L2, ?_⟩
        rw [hN1i]
        simp [Nmid, hine]
    · intro v
      have hmid_le : remDeg L Nmid v ≤ remDeg L N0 v := by
        rw [hrem_mid v]
        split_ifs <;> omega
      exact (hN1_rem_le v).trans hmid_le
    · rw [hN1_u, hrem_mid u]
      have hrem0 : 1 ≤ remDeg L N0 u := by
        have : ({u, w} : Block) ∈ (remEdges L N0).filter (fun e => u ∈ e) :=
          mem_filter.mpr ⟨he_rem, by simp⟩
        exact card_pos.mpr ⟨_, this⟩
      simp only [true_or, ↓reduceIte, List.length_cons]
      omega

set_option maxHeartbeats 4000000 in
private lemma n5_eq_2_exists_valid6 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn52 : (L.filter fun b => b.card = 5).card = 2)
    (hL35 : L.card ≤ 35)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ N : Fin 6 → Blocks, Valid6Match L c3 N := by
  obtain ⟨A, B, hAB, hABset⟩ := card_eq_two.mp hn52
  have hA5 : A ∈ L.filter fun b => b.card = 5 := hABset ▸ mem_insert_self _ _
  have hB5 : B ∈ L.filter fun b => b.card = 5 := hABset ▸ by simp
  have hAL : A ∈ L := (mem_filter.mp hA5).1
  have hAc : A.card = 5 := (mem_filter.mp hA5).2
  have hBL : B ∈ L := (mem_filter.mp hB5).1
  have hBc : B.card = 5 := (mem_filter.mp hB5).2
  have hAL3 : A ∈ L3 L := mem_filter.mpr ⟨hAL, by omega⟩
  have hBL3 : B ∈ L3 L := mem_filter.mpr ⟨hBL, by omega⟩
  let W := A ∪ B
  let O := Finset.univ \ W
  have hn5le : (L.filter fun b => b.card = 5).card ≤ 2 := by omega
  obtain ⟨hle4, h13⟩ := n5_eq_2_O_props L hsize hlin hcov hle5 hn5le hL35 hAL3 hBL3 hAc hBc hAB
  have hV9le1 := n5_eq_2_max_one_V9_in_O L hsize hlin hcov hle5 hn5le hL35 hsupp hAL3 hBL3 hAc hBc hAB
  have hO3 : O.card ≤ 3 := by
    have h1 := hlin A hAL B hBL hAB
    have hu := card_union_add_card_inter A B
    have hc := card_sdiff_add_card_inter (Finset.univ : Block) (A ∪ B)
    simp only [univ_inter, card_fin] at hc
    change O.card + (A ∪ B).card = 12 at hc
    omega
  let cA := c3 ⟨A, hAL3⟩
  let cB := c3 ⟨B, hBL3⟩
  let D : Finset (Fin 6) := Finset.univ \ {cA, cB}
  have hD4 : 4 ≤ D.card := by
    have hc := card_sdiff_add_card_inter (Finset.univ : Finset (Fin 6)) {cA, cB}
    have h2 : ({cA, cB} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
    simp only [univ_inter, card_fin] at hc
    change D.card + ({cA, cB} : Finset (Fin 6)).card = 6 at hc
    omega
  let O7 := O.filter fun u => 7 ≤ deg2 L u
  have hO7le2 : O7.card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ O7.card := by omega
    have hO7eq : O7 = O := eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hsum_le : ∑ u ∈ O, sdeg L u ≤ ∑ _u ∈ O, 4 := by
      refine sum_le_sum ?_
      intro u hu
      rw [← hO7eq] at hu
      have hu7 : 7 ≤ deg2 L u := (mem_filter.mp hu).2
      have := deg2_add_sdeg_eq_11 L hsize hlin hcov u
      omega
    simp only [sum_const, smul_eq_mul] at hsum_le
    change 13 ≤ ∑ u ∈ O, sdeg L u at h13
    omega
  let OV9 := O.filter fun u => deg2 L u = 9
  have hDne : D.Nonempty := card_pos.mp (by omega)
  have hj₀ex : ∃ j₀ ∈ D, ∀ u ∈ O7,
      ((D.erase j₀) \ blockColors L c3 u).card ≥ deg2 L u - 6 := by
    by_cases h9 : OV9.Nonempty
    · obtain ⟨x₀, hx₀⟩ := h9
      have hx₀O : x₀ ∈ O := (mem_filter.mp hx₀).1
      have hx₀9 : deg2 L x₀ = 9 := (mem_filter.mp hx₀).2
      have hbc1 : (blockColors L c3 x₀).card = 1 := by
        rw [blockColors_card L c3 hc3 x₀]
        exact d3_eq_one_of_deg2_ge_8 L hsize hlin hcov hsupp (by omega)
      obtain ⟨cx, hcx⟩ := card_eq_one.mp hbc1
      let j₀ := if cx ∈ D then cx else Classical.choose hDne
      have hj₀D : j₀ ∈ D := by
        by_cases h : cx ∈ D <;> simp [j₀, h, Classical.choose_spec hDne]
      refine ⟨j₀, hj₀D, ?_⟩
      intro u hu
      have huO : u ∈ O := (mem_filter.mp hu).1
      have hu7 : 7 ≤ deg2 L u := (mem_filter.mp hu).2
      have hu9 : deg2 L u ≤ 9 := deg2_le_9 L hsize hlin hcov hsupp u
      by_cases hux : u = x₀
      · subst hux
        have hdisj : (D.erase j₀) \ blockColors L c3 u = D.erase j₀ := by
          rw [hcx, Finset.sdiff_singleton_eq_erase]
          by_cases h : cx ∈ D
          · simp [j₀, h]
          · simp [erase_eq_of_notMem (fun hm => h (mem_of_mem_erase hm))]
        rw [hdisj, card_erase_of_mem hj₀D]
        omega
      · have hu8 : deg2 L u ≤ 8 := by
          by_contra hgt
          have h9u : deg2 L u = 9 := by omega
          have hsub : ({u, x₀} : Block) ⊆ OV9 := by
            intro t ht
            simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact mem_filter.mpr ⟨huO, h9u⟩
            · exact hx₀
          have hc2 := card_le_card hsub
          rw [card_pair hux] at hc2
          change OV9.card ≤ 1 at hV9le1
          omega
        have hs := deg2_add_sdeg_eq_11 L hsize hlin hcov u
        have hd3 := sdeg_ge_two_mul_d3 L u
        have hbc_le : (blockColors L c3 u).card ≤ 2 := by
          rw [blockColors_card L c3 hc3 u]
          omega
        have hsdiff := card_sdiff_add_card_inter (D.erase j₀) (blockColors L c3 u)
        have hinter_le : ((D.erase j₀) ∩ blockColors L c3 u).card ≤ (blockColors L c3 u).card :=
          card_le_card inter_subset_right
        have hD3 : 3 ≤ (D.erase j₀).card := by
          rw [card_erase_of_mem hj₀D]; omega
        by_cases h8 : deg2 L u = 8
        · have hbc1' : (blockColors L c3 u).card = 1 := by
            rw [blockColors_card L c3 hc3 u]
            exact d3_eq_one_of_deg2_ge_8 L hsize hlin hcov hsupp (by omega)
          omega
        · omega
    · refine ⟨Classical.choose hDne, Classical.choose_spec hDne, ?_⟩
      intro u hu
      have hu7 : 7 ≤ deg2 L u := (mem_filter.mp hu).2
      have hu8 : deg2 L u ≤ 8 := by
        by_contra hgt
        have hu9 : deg2 L u = 9 := by have := deg2_le_9 L hsize hlin hcov hsupp u; omega
        exact h9 ⟨u, mem_filter.mpr ⟨(mem_filter.mp hu).1, hu9⟩⟩
      have hs := deg2_add_sdeg_eq_11 L hsize hlin hcov u
      have hd3 := sdeg_ge_two_mul_d3 L u
      have hbc_le : (blockColors L c3 u).card ≤ 2 := by
        rw [blockColors_card L c3 hc3 u]; omega
      have hD3 : 3 ≤ (D.erase (Classical.choose hDne)).card := by
        rw [card_erase_of_mem (Classical.choose_spec hDne)]; omega
      have hsdiff := card_sdiff_add_card_inter
        (D.erase (Classical.choose hDne)) (blockColors L c3 u)
      have hinter_le := card_le_card
        (inter_subset_right : (D.erase (Classical.choose hDne)) ∩ blockColors L c3 u ⊆ _)
      by_cases h8 : deg2 L u = 8
      · have hbc1' : (blockColors L c3 u).card = 1 := by
          rw [blockColors_card L c3 hc3 u]
          exact d3_eq_one_of_deg2_ge_8 L hsize hlin hcov hsupp (by omega)
        omega
      · omega
  rcases hj₀ex with ⟨j₀, hj₀D, hD3free⟩
  let D3 := D.erase j₀
  have hD3_card : 3 ≤ D3.card := by rw [card_erase_of_mem hj₀D]; omega
  have h_supp3_W_bound : ∀ c ∈ D, ∀ S₀ : Block, S₀ ⊆ O →
      (∀ (b : Block) (hb : b ∈ L3 L), c3 ⟨b, hb⟩ = c → ¬ Disjoint b S₀) →
      (supp3 L c3 c ∩ W).card ≤ 2 * S₀.card := by
    intro c hcD S₀ _ hhit
    let Bc := (L3 L).attach.filter fun b => c3 b = c
    have hinj : ∀ b₁ ∈ Bc, ∀ b₂ ∈ Bc, b₁ ≠ b₂ → Disjoint (b₁.1 ∩ S₀) (b₂.1 ∩ S₀) := by
      intro b₁ hb₁ b₂ hb₂ h12
      rw [disjoint_left]
      intro v hv1 hv2
      have hne : b₁ ≠ b₂ := h12
      have hdisj := hc3 b₁ b₂ hne ⟨v, mem_inter.mpr
        ⟨(mem_inter.mp hv1).1, (mem_inter.mp hv2).1⟩⟩
      exact hdisj ((mem_filter.mp hb₁).2.trans (mem_filter.mp hb₂).2.symm)
    have hBc_le : Bc.card ≤ S₀.card := by
      have hge1 : Bc.card ≤ ∑ b ∈ Bc, (b.1 ∩ S₀).card := by
        calc Bc.card = ∑ _b ∈ Bc, 1 := by simp
          _ ≤ ∑ b ∈ Bc, (b.1 ∩ S₀).card := by
            refine sum_le_sum ?_
            intro ⟨b, hb⟩ hbm
            have hnh := hhit b hb (mem_filter.mp hbm).2
            rw [not_disjoint_iff] at hnh
            rcases hnh with ⟨v, hvb, hvS⟩
            exact card_pos.mpr ⟨v, mem_inter.mpr ⟨hvb, hvS⟩⟩
      calc Bc.card ≤ ∑ b ∈ Bc, (b.1 ∩ S₀).card := hge1
        _ = (Bc.biUnion fun b => b.1 ∩ S₀).card := (card_biUnion hinj).symm
        _ ≤ S₀.card := card_le_card (Finset.biUnion_subset.mpr (fun _ _ => inter_subset_right))
    have hW2 : ∀ b ∈ Bc, (b.1 ∩ W).card ≤ 2 := by
      intro ⟨b, hb⟩ hbm
      have hcb : c3 ⟨b, hb⟩ = c := (mem_filter.mp hbm).2
      have hbA : b ≠ A := by rintro rfl; exact (mem_sdiff.mp hcD).2 (by simp [cA, hcb])
      have hbB : b ≠ B := by rintro rfl; exact (mem_sdiff.mp hcD).2 (by simp [cB, hcb])
      have hbL : b ∈ L := (mem_filter.mp hb).1
      calc (b ∩ (A ∪ B)).card
          = (b ∩ A ∪ b ∩ B).card := by rw [Finset.inter_union_distrib_left]
        _ ≤ (b ∩ A).card + (b ∩ B).card := card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (hlin b hbL A hAL hbA) (hlin b hbL B hBL hbB)
    have heq : supp3 L c3 c ∩ W = Bc.biUnion fun b => b.1 ∩ W := by
      ext v
      simp only [supp3, Bc, mem_inter, mem_biUnion, mem_filter]
      tauto
    rw [heq]
    calc (Bc.biUnion fun b => b.1 ∩ W).card
        ≤ ∑ b ∈ Bc, (b.1 ∩ W).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ Bc, 2 := sum_le_sum hW2
      _ = 2 * Bc.card := by simp [sum_const, mul_comm]
      _ ≤ 2 * S₀.card := Nat.mul_le_mul_left 2 hBc_le
  have hO_L2_W : ∀ u ∈ O,
      (deg2 L u : ℤ) - ((O.card - 1 : ℕ) : ℤ) ≤ ((W.filter fun w => {u, w} ∈ L2 L).card : ℤ) := by
    intro u huO
    have huL2_sub : ((L2 L).filter fun e => u ∈ e) ⊆
        ((W.filter fun w => {u, w} ∈ L2 L).image (fun w => ({u, w} : Block))) ∪
        (((O.erase u).filter fun z => {u, z} ∈ L2 L).image (fun z => ({u, z} : Block))) := by
      intro e he
      rcases mem_filter.mp he with ⟨heL2, hue⟩
      have he2 : e.card = 2 := (mem_filter.mp heL2).2
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he2
      have hother : ∃ v, v ≠ u ∧ ({a, b} : Block) = {u, v} := by
        simp only [mem_insert, mem_singleton] at hue
        rcases hue with hua | hub
        · exact ⟨b, hua ▸ hab.symm, by rw [hua]⟩
        · exact ⟨a, hub ▸ hab, by rw [hub]; exact Finset.pair_comm a b⟩
      rcases hother with ⟨v, hvu, heq⟩
      rw [heq] at heL2 ⊢
      by_cases hvW : v ∈ W
      · exact mem_union_left _ (mem_image.mpr ⟨v, mem_filter.mpr ⟨hvW, heL2⟩, rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨v,
          mem_filter.mpr ⟨mem_erase.mpr ⟨hvu, mem_sdiff.mpr ⟨mem_univ _, hvW⟩⟩, heL2⟩, rfl⟩)
    have hcard := (card_le_card huL2_sub).trans (card_union_le _ _)
    have him1 : ((W.filter fun w => {u, w} ∈ L2 L).image (fun w => ({u, w} : Block))).card ≤
        (W.filter fun w => {u, w} ∈ L2 L).card := Finset.card_image_le
    have him2 : (((O.erase u).filter fun z => {u, z} ∈ L2 L).image (fun z => ({u, z} : Block))).card ≤
        O.card - 1 := by
      refine Finset.card_image_le.trans ?_
      have hs := card_le_card (Finset.filter_subset (fun z => {u, z} ∈ L2 L) (O.erase u))
      rwa [card_erase_of_mem huO] at hs
    change deg2 L u ≤ _ at hcard
    omega
  have greedy_u := greedy_u_aux L c3 W
  have hex_N1 : ∃ N₁ : Fin 6 → Blocks,
      ValidMatch L c3 N₁ ∧
      N₁ j₀ = ∅ ∧
      (∀ u ∈ O, remDeg L N₁ u ≤ 6) ∧
      (∀ c, ∀ e ∈ N₁ c, e.card = 2 ∧ (∃ u ∈ O, ∃ w ∈ W, e = {u, w})) ∧
      (∀ c, (usedMatch N₁ c ∩ W).card ≤ 2) := by
    let N0 : Fin 6 → Blocks := fun _ => ∅
    have hV0 : ValidMatch L c3 N0 := ⟨fun _ _ _ h => by simp [N0] at h,
      fun _ _ _ => by simp [N0], fun _ _ h => by simp [N0] at h⟩
    have hO7_empty_rem : ∀ (N : Fin 6 → Blocks), ValidMatch L c3 N →
        ∀ u ∈ O, u ∉ O7 → remDeg L N u ≤ 6 := by
      intro N hVN u huO hu7
      have hu_le6 : deg2 L u ≤ 6 := by
        by_contra hgt
        exact hu7 (mem_filter.mpr ⟨huO, by omega⟩)
      have := remDeg_add_matched L hVN u
      omega
    have hblock_hit : ∀ c ∈ D, ∀ S₀ : Block, S₀ ⊆ O →
        (∀ u ∈ O \ S₀, c ∉ blockColors L c3 u) →
        ∀ (b : Block) (hb : b ∈ L3 L), c3 ⟨b, hb⟩ = c → ¬ Disjoint b S₀ := by
      intro c hcD S₀ _ hno b hb hcb hdisj
      have hOb : Disjoint b O := by
        rw [disjoint_left]
        intro u hub huO
        by_cases huS : u ∈ S₀
        · exact disjoint_left.mp hdisj hub huS
        · exact hno u (mem_sdiff.mpr ⟨huO, huS⟩) (mem_image.mpr
            ⟨⟨b, hb⟩, mem_filter.mpr ⟨mem_attach _ _, hub⟩, hcb⟩)
      have hbeA : b ≠ A := by rintro rfl; exact (mem_sdiff.mp hcD).2 (by simp [cA, hcb])
      have hbeB : b ≠ B := by rintro rfl; exact (mem_sdiff.mp hcD).2 (by simp [cB, hcb])
      have hbL : b ∈ L := (mem_filter.mp hb).1
      have hsubW : b ⊆ (b ∩ A) ∪ (b ∩ B) := by
        intro u hub
        by_cases huA : u ∈ A
        · exact mem_union_left _ (mem_inter.mpr ⟨hub, huA⟩)
        · by_cases huB : u ∈ B
          · exact mem_union_right _ (mem_inter.mpr ⟨hub, huB⟩)
          · exact absurd (mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim huA huB⟩)
              (disjoint_left.mp hOb hub)
      have h3 : 3 ≤ b.card := (mem_filter.mp hb).2
      have hc2 := (card_le_card hsubW).trans (card_union_le _ _)
      have := hlin b hbL A hAL hbeA
      have := hlin b hbL B hBL hbeB
      omega
    have hO7_sub : O7 ⊆ O := Finset.filter_subset _ _
    have hO7_cases : O7.card = 0 ∨ O7.card = 1 ∨ O7.card = 2 := by omega
    rcases hO7_cases with h0 | h1 | h2
    · refine ⟨N0, hV0, rfl, ?_, fun _ _ h => by simp [N0] at h, ?_⟩
      · intro u huO
        have hu7 : u ∉ O7 := by rw [card_eq_zero.mp h0]; simp
        exact hO7_empty_rem N0 hV0 u huO hu7
      · intro c; simp [usedMatch, N0]
    · obtain ⟨x, hxeq⟩ := card_eq_one.mp h1
      have hxO7 : x ∈ O7 := by rw [hxeq]; simp
      have hxO : x ∈ O := hO7_sub hxO7
      have hx7 : 7 ≤ deg2 L x := (mem_filter.mp hxO7).2
      obtain ⟨Cx, hCx_sub, hCx_card⟩ := exists_subset_card_eq (hD3free x hxO7)
      let cs := Cx.toList
      have hcs_nd : cs.Nodup := Finset.nodup_toList Cx
      have hcs_len : cs.length = deg2 L x - 6 := by rw [Finset.length_toList, hCx_card]
      have hbad : ∀ c ∈ cs, c ∉ badColors L c3 N0 x := by
        intro c hc hbm
        rcases mem_union.mp hbm with h3 | hM
        · exact (mem_sdiff.mp (hCx_sub (mem_toList.mp hc))).2 h3
        · simp [matchedColors, N0] at hM
      have hcard : ∀ c ∈ cs, ((W.filter fun w => {x, w} ∈ L2 L) \ (supp3 L c3 c ∪ usedMatch N0 c ∪ ∅)).card ≥ cs.length := by
        intro c hc
        have hcCx : c ∈ Cx := mem_toList.mp hc
        have hcD3 : c ∈ D3 := (mem_sdiff.mp (hCx_sub hcCx)).1
        have hcD : c ∈ D := (mem_erase.mp hcD3).2
        have hhit : ∀ (b : Block) (hb : b ∈ L3 L), c3 ⟨b, hb⟩ = c → ¬ Disjoint b (O.erase x) :=
          hblock_hit c hcD (O.erase x) (erase_subset _ _) (by
            intro u hu
            have hux : u = x := by
              have hu1 := mem_sdiff.mp hu
              by_contra hne
              exact hu1.2 (mem_erase.mpr ⟨hne, hu1.1⟩)
            subst hux
            exact (mem_sdiff.mp (hCx_sub hcCx)).2)
        have hsW := h_supp3_W_bound c hcD (O.erase x) (erase_subset _ _) hhit
        have hW_ge := hO_L2_W x hxO
        have hOe : (O.erase x).card = O.card - 1 := card_erase_of_mem hxO
        have hused0 : usedMatch N0 c = ∅ := by simp [usedMatch, N0]
        have hsdiff : ((W.filter fun w => {x, w} ∈ L2 L) \ (supp3 L c3 c ∪ usedMatch N0 c ∪ ∅)).card ≥
            (W.filter fun w => {x, w} ∈ L2 L).card - (supp3 L c3 c ∩ W).card := by
          rw [hused0, union_empty, union_empty]
          have hcap : (W.filter fun w => {x, w} ∈ L2 L) ∩ supp3 L c3 c ⊆ supp3 L c3 c ∩ W := by
            intro v hv; rw [mem_inter] at hv ⊢; exact ⟨hv.2, (mem_filter.mp hv.1).1⟩
          have hc1 := card_sdiff_add_card_inter (W.filter fun w => {x, w} ∈ L2 L) (supp3 L c3 c)
          have hc2 := card_le_card hcap
          omega
        omega
      obtain ⟨N1, hN1V, hN1_out, hN1_in, _, hN1_x⟩ :=
        greedy_u N0 x ∅ cs hV0 hcs_nd hxO (fun _ h => by simp [N0] at h) hbad hcard
      refine ⟨N1, hN1V, ?_, ?_, ?_, ?_⟩
      · have hj₀_not : j₀ ∉ cs := by
          intro hm
          exact (mem_erase.mp (mem_sdiff.mp (hCx_sub (mem_toList.mp hm))).1).1 rfl
        rw [hN1_out j₀ hj₀_not]
      · intro u huO
        by_cases hux : u = x
        · subst hux
          have hrem0 : remDeg L N0 u = deg2 L u := by
            have := remDeg_add_matched L hV0 u
            have hm0 : matchedColors N0 u = ∅ := by simp [matchedColors, N0]
            rw [hm0] at this; simp at this; exact this
          omega
        · have hu7 : u ∉ O7 := by rw [hxeq]; simp [hux]
          exact hO7_empty_rem N1 hN1V u huO hu7
      · intro c e he
        by_cases hccs : c ∈ cs
        · obtain ⟨w, hwW, hwL2, hN1c⟩ := hN1_in c hccs
          rw [hN1c, mem_insert] at he
          rcases he with rfl | he
          · have hxw : x ≠ w := by rintro rfl; exact (mem_sdiff.mp hxO).2 hwW
            exact ⟨card_pair hxw, x, hxO, w, hwW, rfl⟩
          · simp [N0] at he
        · rw [hN1_out c hccs] at he; simp [N0] at he
      · intro c
        by_cases hccs : c ∈ cs
        · obtain ⟨w, _, _, hN1c⟩ := hN1_in c hccs
          have hsub : usedMatch N1 c ∩ W ⊆ {x, w} := by
            intro v hv
            have hv1 := (mem_inter.mp hv).1
            rw [usedMatch, hN1c] at hv1
            simp only [Finset.biUnion_insert, mem_union, id_eq] at hv1
            rcases hv1 with hv1 | hv1
            · exact hv1
            · simp [N0] at hv1
          exact (card_le_card hsub).trans Finset.card_le_two
        · rw [usedMatch, hN1_out c hccs]; simp [N0]
    · obtain ⟨x, y, hxy, hxy_set⟩ := card_eq_two.mp h2
      have hxO7 : x ∈ O7 := hxy_set ▸ mem_insert_self _ _
      have hyO7 : y ∈ O7 := hxy_set ▸ by simp
      have hxO : x ∈ O := hO7_sub hxO7
      have hyO : y ∈ O := hO7_sub hyO7
      have hx7 : 7 ≤ deg2 L x := (mem_filter.mp hxO7).2
      have hy7 : 7 ≤ deg2 L y := (mem_filter.mp hyO7).2
      have hy8_or_x8 : deg2 L y ≤ 8 ∨ deg2 L x ≤ 8 := by
        by_contra hno
        push Not at hno
        have hx9 : deg2 L x = 9 := by have := deg2_le_9 L hsize hlin hcov hsupp x; omega
        have hy9 : deg2 L y = 9 := by have := deg2_le_9 L hsize hlin hcov hsupp y; omega
        have hsub : ({x, y} : Block) ⊆ OV9 := by
          intro t ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact mem_filter.mpr ⟨hxO, hx9⟩
          · exact mem_filter.mpr ⟨hyO, hy9⟩
        have hc2 := card_le_card hsub
        rw [card_pair hxy] at hc2
        change OV9.card ≤ 1 at hV9le1
        omega
      have hO3_eq : O.card = 3 := by
        by_contra hne
        have hle2 : O.card ≤ 2 := by omega
        have hOeq : O = {x, y} := (eq_of_subset_of_card_le
          (insert_subset_iff.mpr ⟨hxO, Finset.singleton_subset_iff.mpr hyO⟩)
          (by rw [card_pair hxy]; omega)).symm
        have hsx : sdeg L x ≤ 4 := by have := deg2_add_sdeg_eq_11 L hsize hlin hcov x; omega
        have hsy : sdeg L y ≤ 4 := by have := deg2_add_sdeg_eq_11 L hsize hlin hcov y; omega
        change 13 ≤ ∑ u ∈ O, sdeg L u at h13
        rw [hOeq, sum_pair hxy] at h13
        omega
      have hzex : ∃ z ∈ O, z ≠ x ∧ z ≠ y := by
        by_contra hno
        have hsub : O ⊆ {x, y} := fun t ht => by
          by_contra hm
          simp only [mem_insert, mem_singleton] at hm
          exact hno ⟨t, ht, fun h => hm (Or.inl h), fun h => hm (Or.inr h)⟩
        have hc := card_le_card hsub
        rw [card_pair hxy] at hc
        omega
      rcases hzex with ⟨z, hzO, hzx, hzy⟩
      have hOeq3 : O = {x, y, z} := by
        refine (eq_of_subset_of_card_le ?_ ?_).symm
        · intro t ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption
        · rw [card_insert_of_notMem (by simp [hxy, hzx.symm]),
            card_pair hzy.symm, hO3_eq]
      have run_pair : ∀ (a b : Fin 12), a ≠ b → a ∈ O7 → b ∈ O7 →
          O = {a, b, z} → b ≠ z → a ≠ z → deg2 L b ≤ 8 →
          ∃ N₁ : Fin 6 → Blocks,
            ValidMatch L c3 N₁ ∧
            N₁ j₀ = ∅ ∧
            (∀ u ∈ O, remDeg L N₁ u ≤ 6) ∧
            (∀ c, ∀ e ∈ N₁ c, e.card = 2 ∧ (∃ u ∈ O, ∃ w ∈ W, e = {u, w})) ∧
            (∀ c, (usedMatch N₁ c ∩ W).card ≤ 2) := by
        intro a b hab haO7 hbO7 hOeq_ab hbz haz hb8
        have haO : a ∈ O := hO7_sub haO7
        have hbO : b ∈ O := hO7_sub hbO7
        have ha7 : 7 ≤ deg2 L a := (mem_filter.mp haO7).2
        have hb7 : 7 ≤ deg2 L b := (mem_filter.mp hbO7).2
        obtain ⟨Cb, hCb_sub, hCb_card⟩ := exists_subset_card_eq (hD3free b hbO7)
        obtain ⟨Ca, hCa_sub, hCa_card⟩ := exists_subset_card_eq (hD3free a haO7)
        let csb := Cb.toList
        let csa := Ca.toList
        have hcsb_nd : csb.Nodup := Finset.nodup_toList Cb
        have hcsa_nd : csa.Nodup := Finset.nodup_toList Ca
        have hcsb_len : csb.length = deg2 L b - 6 := by rw [Finset.length_toList, hCb_card]
        have hcsa_len : csa.length = deg2 L a - 6 := by rw [Finset.length_toList, hCa_card]
        have hbad_b : ∀ c ∈ csb, c ∉ badColors L c3 N0 b := by
          intro c hc hbm
          rcases mem_union.mp hbm with h3 | hM
          · exact (mem_sdiff.mp (hCb_sub (mem_toList.mp hc))).2 h3
          · simp [matchedColors, N0] at hM
        have hcard_b : ∀ c ∈ csb, ((W.filter fun w => {b, w} ∈ L2 L) \ (supp3 L c3 c ∪ usedMatch N0 c ∪ ∅)).card ≥ csb.length := by
          intro c hc
          have hcCb : c ∈ Cb := mem_toList.mp hc
          have hcD : c ∈ D := (mem_erase.mp (mem_sdiff.mp (hCb_sub hcCb)).1).2
          have hhit : ∀ (blk : Block) (hblk : blk ∈ L3 L), c3 ⟨blk, hblk⟩ = c → ¬ Disjoint blk (O.erase b) :=
            hblock_hit c hcD (O.erase b) (erase_subset _ _) (by
              intro u hu
              have hub : u = b := by
                have hu1 := mem_sdiff.mp hu
                by_contra hne; exact hu1.2 (mem_erase.mpr ⟨hne, hu1.1⟩)
              subst hub
              exact (mem_sdiff.mp (hCb_sub hcCb)).2)
          have hsW := h_supp3_W_bound c hcD (O.erase b) (erase_subset _ _) hhit
          have hW_ge := hO_L2_W b hbO
          have hOe : (O.erase b).card = O.card - 1 := card_erase_of_mem hbO
          have hused0 : usedMatch N0 c = ∅ := by simp [usedMatch, N0]
          have hsdiff : ((W.filter fun w => {b, w} ∈ L2 L) \ (supp3 L c3 c ∪ usedMatch N0 c ∪ ∅)).card ≥
              (W.filter fun w => {b, w} ∈ L2 L).card - (supp3 L c3 c ∩ W).card := by
            rw [hused0, union_empty, union_empty]
            have hcap : (W.filter fun w => {b, w} ∈ L2 L) ∩ supp3 L c3 c ⊆ supp3 L c3 c ∩ W := by
              intro v hv; rw [mem_inter] at hv ⊢; exact ⟨hv.2, (mem_filter.mp hv.1).1⟩
            have hc1 := card_sdiff_add_card_inter (W.filter fun w => {b, w} ∈ L2 L) (supp3 L c3 c)
            have hc2 := card_le_card hcap
            omega
          omega
        obtain ⟨Nb, hNbV, hNb_out, hNb_in, _, hNb_b⟩ :=
          greedy_u N0 b ∅ csb hV0 hcsb_nd hbO (fun _ h => by simp [N0] at h) hbad_b hcard_b
        have hNb_edges : ∀ c, ∀ e ∈ Nb c, ∃ w ∈ W, e = {b, w} := by
          intro c e he
          by_cases hcb : c ∈ csb
          · obtain ⟨w, hwW, _, hNbc⟩ := hNb_in c hcb
            rw [hNbc, mem_insert] at he
            rcases he with rfl | he
            · exact ⟨w, hwW, rfl⟩
            · simp [N0] at he
          · rw [hNb_out c hcb] at he; simp [N0] at he
        have hNb_a_none : ∀ e ∈ Finset.univ.biUnion Nb, a ∉ e := by
          intro e he hae
          rcases mem_biUnion.mp he with ⟨c, _, heNc⟩
          obtain ⟨w, hwW, rfl⟩ := hNb_edges c e heNc
          simp only [mem_insert, mem_singleton] at hae
          rcases hae with rfl | rfl
          · exact hab rfl
          · exact (mem_sdiff.mp haO).2 hwW
        have hbad_a : ∀ c ∈ csa, c ∉ badColors L c3 Nb a := by
          intro c hc hbm
          have hcCa : c ∈ Ca := mem_toList.mp hc
          rcases mem_union.mp hbm with h3 | hM
          · exact (mem_sdiff.mp (hCa_sub hcCa)).2 h3
          · rcases (mem_filter.mp hM).2 with ⟨e, heNc, hae⟩
            exact hNb_a_none e (mem_biUnion.mpr ⟨c, mem_univ _, heNc⟩) hae
        have hcard_a : ∀ c ∈ csa, ((W.filter fun w => {a, w} ∈ L2 L) \ (supp3 L c3 c ∪ usedMatch Nb c ∪ ∅)).card ≥ csa.length := by
          intro c hc
          have hcCa : c ∈ Ca := mem_toList.mp hc
          have hcD : c ∈ D := (mem_erase.mp (mem_sdiff.mp (hCa_sub hcCa)).1).2
          have hW_ge := hO_L2_W a haO
          have hW_sub : ((W.filter fun w => {a, w} ∈ L2 L) \ (supp3 L c3 c ∪ usedMatch Nb c ∪ ∅)).card ≥
              (W.filter fun w => {a, w} ∈ L2 L).card - ((supp3 L c3 c ∩ W).card + (usedMatch Nb c ∩ W).card) := by
            rw [union_empty]
            have hcap : (W.filter fun w => {a, w} ∈ L2 L) ∩ (supp3 L c3 c ∪ usedMatch Nb c) ⊆
                (supp3 L c3 c ∩ W) ∪ (usedMatch Nb c ∩ W) := by
              intro v hv
              rw [mem_inter] at hv
              rcases mem_union.mp hv.2 with hv3 | hvM
              · exact mem_union_left _ (mem_inter.mpr ⟨hv3, (mem_filter.mp hv.1).1⟩)
              · exact mem_union_right _ (mem_inter.mpr ⟨hvM, (mem_filter.mp hv.1).1⟩)
            have hc1 := card_sdiff_add_card_inter (W.filter fun w => {a, w} ∈ L2 L)
              (supp3 L c3 c ∪ usedMatch Nb c)
            have hc2 := (card_le_card hcap).trans (card_union_le _ _)
            omega
          by_cases hcb : c ∈ csb
          · obtain ⟨w_b, _, _, hNbc⟩ := hNb_in c hcb
            have hcCb : c ∈ Cb := mem_toList.mp hcb
            have hhit_z : ∀ (blk : Block) (hblk : blk ∈ L3 L), c3 ⟨blk, hblk⟩ = c → ¬ Disjoint blk {z} :=
              hblock_hit c hcD {z} (Finset.singleton_subset_iff.mpr hzO) (by
                intro u hu
                have huO : u ∈ O := (mem_sdiff.mp hu).1
                have huz : u ≠ z := fun h => (mem_sdiff.mp hu).2 (by simp [h])
                rw [hOeq_ab] at huO
                simp only [mem_insert, mem_singleton] at huO
                rcases huO with rfl | rfl | rfl
                · exact (mem_sdiff.mp (hCa_sub hcCa)).2
                · exact (mem_sdiff.mp (hCb_sub hcCb)).2
                · exact absurd rfl huz)
            have hsW := h_supp3_W_bound c hcD {z} (Finset.singleton_subset_iff.mpr hzO) hhit_z
            have hused1 : (usedMatch Nb c ∩ W).card ≤ 1 := by
              have hsub : usedMatch Nb c ∩ W ⊆ {w_b} := by
                intro v hv
                have hv1 := (mem_inter.mp hv).1
                have hvW := (mem_inter.mp hv).2
                rw [usedMatch, hNbc] at hv1
                simp only [Finset.biUnion_insert, mem_union, id_eq] at hv1
                rcases hv1 with hv1 | hv1
                · simp only [mem_insert, mem_singleton] at hv1
                  rcases hv1 with rfl | rfl
                  · exact absurd hvW (mem_sdiff.mp hbO).2
                  · exact mem_singleton_self _
                · simp [N0] at hv1
              exact (card_le_card hsub).trans (by simp)
            have ha9 : deg2 L a ≤ 9 := deg2_le_9 L hsize hlin hcov hsupp a
            simp only [card_singleton] at hsW
            omega
          · have hused0 : usedMatch Nb c = ∅ := by rw [usedMatch, hNb_out c hcb]; simp [N0]
            have hhit : ∀ (blk : Block) (hblk : blk ∈ L3 L), c3 ⟨blk, hblk⟩ = c → ¬ Disjoint blk (O.erase a) :=
              hblock_hit c hcD (O.erase a) (erase_subset _ _) (by
                intro u hu
                have hua : u = a := by
                  have hu1 := mem_sdiff.mp hu
                  by_contra hne; exact hu1.2 (mem_erase.mpr ⟨hne, hu1.1⟩)
                subst hua
                exact (mem_sdiff.mp (hCa_sub hcCa)).2)
            have hsW := h_supp3_W_bound c hcD (O.erase a) (erase_subset _ _) hhit
            have hOe : (O.erase a).card = O.card - 1 := card_erase_of_mem haO
            have hu0' : (usedMatch Nb c ∩ W).card = 0 := by rw [hused0]; simp
            omega
        obtain ⟨N1, hN1V, hN1_out, hN1_in, hN1_le, hN1_a⟩ :=
          greedy_u Nb a ∅ csa hNbV hcsa_nd haO (fun e he hae => absurd hae (hNb_a_none e he)) hbad_a hcard_a
        refine ⟨N1, hN1V, ?_, ?_, ?_, ?_⟩
        · have hj₀a : j₀ ∉ csa := fun hm =>
            (mem_erase.mp (mem_sdiff.mp (hCa_sub (mem_toList.mp hm))).1).1 rfl
          have hj₀b : j₀ ∉ csb := fun hm =>
            (mem_erase.mp (mem_sdiff.mp (hCb_sub (mem_toList.mp hm))).1).1 rfl
          rw [hN1_out j₀ hj₀a, hNb_out j₀ hj₀b]
        · intro u huO
          by_cases hua : u = a
          · subst hua
            have hrem0 : remDeg L Nb u = deg2 L u := by
              have := remDeg_add_matched L hNbV u
              have hm0 : matchedColors Nb u = ∅ := by
                ext c
                simp only [matchedColors, mem_filter, mem_univ, true_and, notMem_empty,
                  iff_false]
                rintro ⟨e, he, hue⟩
                exact hNb_a_none e (mem_biUnion.mpr ⟨c, mem_univ _, he⟩) hue
              rw [hm0] at this; simp at this; exact this
            omega
          · by_cases hub : u = b
            · subst hub
              have hrem0 : remDeg L N0 u = deg2 L u := by
                have := remDeg_add_matched L hV0 u
                have hm0 : matchedColors N0 u = ∅ := by simp [matchedColors, N0]
                rw [hm0] at this; simp at this; exact this
              have := hN1_le u
              omega
            · have huz : u = z := by
                rw [hOeq_ab] at huO
                simp only [mem_insert, mem_singleton] at huO
                rcases huO with rfl | rfl | rfl <;> tauto
              subst huz
              have hz7 : u ∉ O7 := by
                intro hzO7
                rw [hxy_set] at hzO7
                have : a = x ∧ b = y ∨ a = y ∧ b = x := by
                  have ha_xy : a ∈ ({x, y} : Block) := by rwa [← hxy_set]
                  have hb_xy : b ∈ ({x, y} : Block) := by rwa [← hxy_set]
                  simp only [mem_insert, mem_singleton] at ha_xy hb_xy
                  rcases ha_xy with rfl | rfl <;> rcases hb_xy with rfl | rfl <;> tauto
                simp only [mem_insert, mem_singleton] at hzO7
                rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hzO7 with rfl | rfl <;> contradiction
              exact hO7_empty_rem N1 hN1V u huO hz7
        · intro c e he
          have he_sub : ∃ u ∈ O, ∃ w ∈ W, e = {u, w} := by
            by_cases hca : c ∈ csa
            · obtain ⟨w, hwW, _, hN1c⟩ := hN1_in c hca
              rw [hN1c, mem_insert] at he
              rcases he with rfl | he
              · exact ⟨a, haO, w, hwW, rfl⟩
              · obtain ⟨w', hw'W, rfl⟩ := hNb_edges c e he
                exact ⟨b, hbO, w', hw'W, rfl⟩
            · rw [hN1_out c hca] at he
              obtain ⟨w', hw'W, rfl⟩ := hNb_edges c e he
              exact ⟨b, hbO, w', hw'W, rfl⟩
          rcases he_sub with ⟨u, huO, w, hwW, rfl⟩
          have huw : u ≠ w := by rintro rfl; exact (mem_sdiff.mp huO).2 hwW
          exact ⟨card_pair huw, u, huO, w, hwW, rfl⟩
        · intro c
          have hex_ub : ∃ S : Block, S.card ≤ 2 ∧ usedMatch N1 c ∩ W ⊆ S := by
            by_cases hca : c ∈ csa
            · obtain ⟨w_a, _, _, hN1c⟩ := hN1_in c hca
              by_cases hcb : c ∈ csb
              · obtain ⟨w_b, _, _, hNbc⟩ := hNb_in c hcb
                refine ⟨{w_a, w_b}, Finset.card_le_two, ?_⟩
                intro v hv
                have hv1 := (mem_inter.mp hv).1
                have hvW := (mem_inter.mp hv).2
                rw [usedMatch, hN1c, hNbc] at hv1
                simp only [Finset.biUnion_insert, mem_union, id_eq, mem_insert,
                  mem_singleton] at hv1
                rcases hv1 with (rfl | rfl) | (rfl | rfl) | hv0
                · exact absurd hvW (mem_sdiff.mp haO).2
                · simp
                · exact absurd hvW (mem_sdiff.mp hbO).2
                · simp
                · simp [N0] at hv0
              · refine ⟨{w_a}, by simp, ?_⟩
                intro v hv
                have hv1 := (mem_inter.mp hv).1
                have hvW := (mem_inter.mp hv).2
                rw [usedMatch, hN1c, hNb_out c hcb] at hv1
                simp only [Finset.biUnion_insert, mem_union, id_eq, mem_insert,
                  mem_singleton] at hv1
                rcases hv1 with (rfl | rfl) | hv0
                · exact absurd hvW (mem_sdiff.mp haO).2
                · simp
                · simp [N0] at hv0
            · by_cases hcb : c ∈ csb
              · obtain ⟨w_b, _, _, hNbc⟩ := hNb_in c hcb
                refine ⟨{w_b}, by simp, ?_⟩
                intro v hv
                have hv1 := (mem_inter.mp hv).1
                have hvW := (mem_inter.mp hv).2
                rw [usedMatch, hN1_out c hca, hNbc] at hv1
                simp only [Finset.biUnion_insert, mem_union, id_eq, mem_insert,
                  mem_singleton] at hv1
                rcases hv1 with (rfl | rfl) | hv0
                · exact absurd hvW (mem_sdiff.mp hbO).2
                · simp
                · simp [N0] at hv0
              · refine ⟨∅, by simp, ?_⟩
                intro v hv
                have hv1 := (mem_inter.mp hv).1
                rw [usedMatch, hN1_out c hca, hNb_out c hcb] at hv1
                simp [N0] at hv1
          rcases hex_ub with ⟨S, hS2, hsub⟩
          exact (card_le_card hsub).trans hS2
      rcases hy8_or_x8 with hy8 | hx8
      · exact run_pair x y hxy hxO7 hyO7 hOeq3 hzy.symm hzx.symm hy8
      · have hOeq3' : O = {y, x, z} := by
          rw [hOeq3, Finset.insert_comm]
        exact run_pair y x hxy.symm hyO7 hxO7 hOeq3' hzx.symm hzy.symm hx8
  rcases hex_N1 with ⟨N₁, hN₁V, hN₁j₀, hN₁_remO, hN₁_edges, hN₁_W2⟩
  have hW_d2_le7 : ∀ w ∈ W, deg2 L w ≤ 7 := by
    intro w hwW
    have hsum := deg2_add_sdeg_eq_11 L hsize hlin hcov w
    have hs4 : 4 ≤ sdeg L w := by
      rcases mem_union.mp hwW with hwA | hwB
      · exact (sdeg_ge_of_mem_pentad L hAL3 hAc hwA).trans' (by have := d3_ge_one L hsupp w; omega)
      · exact (sdeg_ge_of_mem_pentad L hBL3 hBc hwB).trans' (by have := d3_ge_one L hsupp w; omega)
    omega
  have hW_7_d3 : ∀ w ∈ W, deg2 L w = 7 → d3 L w = 1 ∧ w ∉ A ∩ B ∧
      ((w ∈ A \ B ∧ ∀ b ∈ L3 L, w ∈ b → b = A) ∨ (w ∈ B \ A ∧ ∀ b ∈ L3 L, w ∈ b → b = B)) := by
    intro w hwW hw7
    have hsum := deg2_add_sdeg_eq_11 L hsize hlin hcov w
    have hd_ge := d3_ge_one L hsupp w
    have hnotAB : w ∉ A ∩ B := by
      intro hwAB
      have hsub : ({A, B} : Blocks) ⊆ (L3 L).filter (fun b => w ∈ b) := by
        intro b hb
        simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact mem_filter.mpr ⟨hAL3, (mem_inter.mp hwAB).1⟩
        · exact mem_filter.mpr ⟨hBL3, (mem_inter.mp hwAB).2⟩
      have hd2 : 2 ≤ d3 L w := by
        calc 2 = ({A, B} : Blocks).card := (card_pair hAB).symm
          _ ≤ d3 L w := card_le_card hsub
      rcases mem_inter.mp hwAB with ⟨hwA, _⟩
      have hs := sdeg_ge_of_mem_pentad L hAL3 hAc hwA
      omega
    rcases mem_union.mp hwW with hwA | hwB
    · have hwAB : w ∈ A \ B := mem_sdiff.mpr ⟨hwA, fun h => hnotAB (mem_inter.mpr ⟨hwA, h⟩)⟩
      have hs := sdeg_ge_of_mem_pentad L hAL3 hAc hwA
      have hd1 : d3 L w = 1 := by omega
      refine ⟨hd1, hnotAB, Or.inl ⟨hwAB, ?_⟩⟩
      intro b hb hwb
      obtain ⟨b₀, hb₀⟩ := card_eq_one.mp hd1
      have h1 : b ∈ (L3 L).filter (fun x => w ∈ x) := mem_filter.mpr ⟨hb, hwb⟩
      have h2 : A ∈ (L3 L).filter (fun x => w ∈ x) := mem_filter.mpr ⟨hAL3, hwA⟩
      rw [hb₀, mem_singleton] at h1 h2
      exact h1.trans h2.symm
    · have hwBA : w ∈ B \ A := mem_sdiff.mpr ⟨hwB, fun h => hnotAB (mem_inter.mpr ⟨h, hwB⟩)⟩
      have hs := sdeg_ge_of_mem_pentad L hBL3 hBc hwB
      have hd1 : d3 L w = 1 := by omega
      refine ⟨hd1, hnotAB, Or.inr ⟨hwBA, ?_⟩⟩
      intro b hb hwb
      obtain ⟨b₀, hb₀⟩ := card_eq_one.mp hd1
      have h1 : b ∈ (L3 L).filter (fun x => w ∈ x) := mem_filter.mpr ⟨hb, hwb⟩
      have h2 : B ∈ (L3 L).filter (fun x => w ∈ x) := mem_filter.mpr ⟨hBL3, hwB⟩
      rw [hb₀, mem_singleton] at h1 h2
      exact h1.trans h2.symm
  let T := W.filter fun w => 7 ≤ remDeg L N₁ w
  have hT_props : ∀ w ∈ T, deg2 L w = 7 ∧ matchedColors N₁ w = ∅ := by
    intro w hwT
    rcases mem_filter.mp hwT with ⟨hwW, hw_rem7⟩
    have hw7 := hW_d2_le7 w hwW
    have hrm := remDeg_add_matched L hN₁V w
    have hm0 : (matchedColors N₁ w).card = 0 := by omega
    exact ⟨by omega, card_eq_zero.mp hm0⟩
  let E_T := (L2 L).filter fun e => e ⊆ T
  obtain ⟨M, hME, hMdisj, hMmax⟩ := exists_max_matching E_T (fun e he => (mem_filter.mp (mem_filter.mp he).1).2)
  let N₂ : Fin 6 → Blocks := fun c => if c = j₀ then M else N₁ c
  have hV₂ : ValidMatch L c3 N₂ := by
    refine ⟨?_, ?_, ?_⟩
    · intro c e₁ e₂ he₁ he₂ h12
      by_cases hcj : c = j₀
      · subst hcj; simp only [N₂, ↓reduceIte] at he₁ he₂; exact hMdisj e₁ he₁ e₂ he₂ h12
      · simp only [N₂, if_neg hcj] at he₁ he₂; exact hN₁V.1 c e₁ e₂ he₁ he₂ h12
    · intro c₁ c₂ hne
      by_cases h1 : c₁ = j₀
      · subst h1
        have h2 : c₂ ≠ c₁ := hne.symm
        simp only [N₂, ↓reduceIte, if_neg h2]
        rw [disjoint_left]
        intro e heM heN₁
        have heET := hME heM
        have heT : e ⊆ T := (mem_filter.mp heET).2
        have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp heET).1).2
        obtain ⟨u, _, _, he_eq⟩ := card_eq_two.mp he2
        have huT : u ∈ T := heT (by rw [he_eq]; simp)
        have hm0 := (hT_props u huT).2
        have hinc : c₂ ∈ matchedColors N₁ u := mem_filter.mpr ⟨mem_univ _, e, heN₁, by rw [he_eq]; simp⟩
        rw [hm0] at hinc; simp at hinc
      · by_cases h2 : c₂ = j₀
        · subst h2
          simp only [N₂, if_neg h1, ↓reduceIte]
          rw [disjoint_left]
          intro e heN₁ heM
          have heET := hME heM
          have heT : e ⊆ T := (mem_filter.mp heET).2
          have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp heET).1).2
          obtain ⟨u, _, _, he_eq⟩ := card_eq_two.mp he2
          have huT : u ∈ T := heT (by rw [he_eq]; simp)
          have hm0 := (hT_props u huT).2
          have hinc : c₁ ∈ matchedColors N₁ u := mem_filter.mpr ⟨mem_univ _, e, heN₁, by rw [he_eq]; simp⟩
          rw [hm0] at hinc; simp at hinc
        · simp only [N₂, if_neg h1, if_neg h2]; exact hN₁V.2.1 c₁ c₂ hne
    · intro c e he
      by_cases hcj : c = j₀
      · subst hcj
        simp only [N₂, ↓reduceIte] at he
        have heET := hME he
        refine ⟨(mem_filter.mp heET).1, ?_⟩
        intro b hb hcb
        rw [disjoint_left]
        intro w hwe hwb
        have hwT : w ∈ T := (mem_filter.mp heET).2 hwe
        have hwW : w ∈ W := (mem_filter.mp hwT).1
        have hw7 := (hT_props w hwT).1
        obtain ⟨_, _, (⟨_, hba⟩ | ⟨_, hbb⟩)⟩ := hW_7_d3 w hwW hw7
        · have heqA := hba b hb hwb
          subst heqA
          exact (mem_sdiff.mp hj₀D).2 (by simp [cA, hcb])
        · have heqB := hbb b hb hwb
          subst heqB
          exact (mem_sdiff.mp hj₀D).2 (by simp [cB, hcb])
      · simp only [N₂, if_neg hcj] at he; exact hN₁V.2.2 c e he
  have hN₂_rem_le' : ∀ v : Fin 12, remDeg L N₂ v ≤ remDeg L N₁ v := by
    intro v
    refine card_le_card (Finset.filter_subset_filter _ ?_)
    intro e he
    simp only [remEdges, mem_sdiff] at he ⊢
    refine ⟨he.1, fun hm => he.2 ?_⟩
    rcases mem_biUnion.mp hm with ⟨c, _, heNc⟩
    by_cases hcj : c = j₀
    · subst hcj; rw [hN₁j₀] at heNc; simp at heNc
    · exact mem_biUnion.mpr ⟨c, mem_univ _, by simp [N₂, hcj, heNc]⟩
  let T' := T.filter fun w => remDeg L N₂ w = 7
  have hT'_sub : T' ⊆ T := Finset.filter_subset _ _
  have hT'_indep : ∀ u ∈ T', ∀ v ∈ T', u ≠ v → ¬ ({u, v} ∈ L2 L) := by
    intro u hu v hv huv hL2uv
    have huT := hT'_sub hu
    have hvT := hT'_sub hv
    have heET : ({u, v} : Block) ∈ E_T := by
      refine mem_filter.mpr ⟨hL2uv, ?_⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hnd := hMmax {u, v} heET
    rw [not_disjoint_iff] at hnd
    rcases hnd with ⟨z, hz1, hzM⟩
    rcases mem_biUnion.mp hzM with ⟨e, heM, hze⟩
    have hz_uv : z = u ∨ z = v := by simpa using hz1
    rcases hz_uv with rfl | rfl
    · have hc1 : 1 ≤ (matchedColors N₂ z).card :=
        card_pos.mpr ⟨j₀, mem_filter.mpr ⟨mem_univ _, ⟨e, by simp [N₂, heM], hze⟩⟩⟩
      have hrm := remDeg_add_matched L hV₂ z
      have h7 := (hT_props z huT).1
      have hrem7 := (mem_filter.mp hu).2
      omega
    · have hc1 : 1 ≤ (matchedColors N₂ z).card :=
        card_pos.mpr ⟨j₀, mem_filter.mpr ⟨mem_univ _, ⟨e, by simp [N₂, heM], hze⟩⟩⟩
      have hrm := remDeg_add_matched L hV₂ z
      have h7 := (hT_props z hvT).1
      have hrem7 := (mem_filter.mp hv).2
      omega
  have hT'_side : T' ⊆ A \ B ∨ T' ⊆ B \ A := by
    by_cases hA_ex : ∃ u ∈ T', u ∈ A \ B
    · left
      rcases hA_ex with ⟨u, huT', huAB⟩
      intro v hvT'
      have huW : u ∈ W := (mem_filter.mp (hT'_sub huT')).1
      have hvW : v ∈ W := (mem_filter.mp (hT'_sub hvT')).1
      have hu7 := (hT_props u (hT'_sub huT')).1
      have hv7 := (hT_props v (hT'_sub hvT')).1
      obtain ⟨_, _, hside_u⟩ := hW_7_d3 u huW hu7
      obtain ⟨_, _, hside_v⟩ := hW_7_d3 v hvW hv7
      rcases hside_v with ⟨hvAB, _⟩ | ⟨hvBA, hbv⟩
      · exact hvAB
      · exfalso
        rcases hside_u with ⟨_, hau⟩ | ⟨huBA, _⟩
        · have huv : u ≠ v := by
            intro heq; subst heq; exact (mem_sdiff.mp hvBA).2 (mem_sdiff.mp huAB).1
          have hL2uv : ({u, v} : Block) ∈ L2 L := by
            rw [L2_pair_iff L hsize hlin hcov huv]
            intro b hb ⟨hub, hvb⟩
            have heqA := hau b hb hub
            have heqB := hbv b hb hvb
            exact hAB (heqA.symm.trans heqB)
          exact hT'_indep u huT' v hvT' huv hL2uv
        · exact (mem_sdiff.mp huBA).2 (mem_sdiff.mp huAB).1
    · right
      push Not at hA_ex
      intro v hvT'
      have hvW : v ∈ W := (mem_filter.mp (hT'_sub hvT')).1
      have hv7 := (hT_props v (hT'_sub hvT')).1
      obtain ⟨_, _, hside_v⟩ := hW_7_d3 v hvW hv7
      rcases hside_v with ⟨hvAB, _⟩ | ⟨hvBA, _⟩
      · exact absurd hvAB (hA_ex v hvT')
      · exact hvBA
  have hT'_card_le2 : T'.card ≤ 2 := by
    have hV7A := n5_eq_2_W_V7_diff_le_two L hsize hlin hcov hle5 hn5le hL35 hAL3 hBL3 hAc hBc hAB
    have hV7B := n5_eq_2_W_V7_diff_le_two L hsize hlin hcov hle5 hn5le hL35 hBL3 hAL3 hBc hAc hAB.symm
    rcases hT'_side with hsub | hsub
    · refine (card_le_card ?_).trans hV7A
      intro w hw
      exact mem_filter.mpr ⟨hsub hw, (hT_props w (hT'_sub hw)).1⟩
    · refine (card_le_card ?_).trans hV7B
      intro w hw
      exact mem_filter.mpr ⟨hsub hw, (hT_props w (hT'_sub hw)).1⟩
  have h_opp_match : ∀ (S₁ S₂ : Block),
      ((S₁ = A \ B ∧ S₂ = B \ A) ∨ (S₁ = B \ A ∧ S₂ = A \ B)) →
      T' ⊆ S₁ →
      ∃ N₃ : Fin 6 → Blocks, Valid6Match L c3 N₃ := by
    intro S₁ S₂ hS12 hT'sub
    have hS2_ge4 : 4 ≤ S₂.card := by
      have hAB1 := hlin A hAL B hBL hAB
      rcases hS12 with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have hs := card_sdiff_add_card_inter B A
        rw [Finset.inter_comm B A] at hs
        omega
      · have hs := card_sdiff_add_card_inter A B
        omega
    have hS2_sub_W : S₂ ⊆ W := by
      rcases hS12 with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact sdiff_subset.trans (Finset.subset_union_right)
      · exact sdiff_subset.trans (Finset.subset_union_left)
    have hS_disj : Disjoint S₁ S₂ := by
      rw [disjoint_left]
      intro x hx1 hx2
      rcases hS12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (mem_sdiff.mp hx2).2 (mem_sdiff.mp hx1).1
      · exact (mem_sdiff.mp hx2).2 (mem_sdiff.mp hx1).1
    have hS2_avail : ∀ c ∈ D3, 1 ≤ (S₂ \ (supp3 L c3 c ∪ usedMatch N₁ c)).card := by
      intro c hcD3
      have hcD : c ∈ D := (mem_erase.mp hcD3).2
      let MO := O ∩ usedMatch N₁ c
      have hMO_card : MO.card = (N₁ c).card := by
        refine Finset.card_bij (fun u hu => Classical.choose (mem_biUnion.mp (mem_inter.mp hu).2)) ?_ ?_ ?_
        · intro u hu
          exact (Classical.choose_spec (mem_biUnion.mp (mem_inter.mp hu).2)).1
        · intro u₁ hu₁ u₂ hu₂ heq
          have hs1 := Classical.choose_spec (mem_biUnion.mp (mem_inter.mp hu₁).2)
          have hs2 := Classical.choose_spec (mem_biUnion.mp (mem_inter.mp hu₂).2)
          have hu1O := (mem_inter.mp hu₁).1
          have hu2O := (mem_inter.mp hu₂).1
          obtain ⟨_, u', hu'O, w', hw'W, huw'⟩ := hN₁_edges c _ hs1.1
          have heq1 : {u', w'} = Classical.choose (mem_biUnion.mp (mem_inter.mp hu₂).2) :=
            huw'.symm.trans heq
          have hu1e := hs1.2
          have hu2e := hs2.2
          rw [huw'] at hu1e
          rw [← heq1] at hu2e
          simp only [id_eq, mem_insert, mem_singleton] at hu1e hu2e
          rcases hu1e with rfl | rfl <;> rcases hu2e with rfl | rfl
          · rfl
          · exact absurd hw'W (mem_sdiff.mp hu2O).2
          · exact absurd hw'W (mem_sdiff.mp hu1O).2
          · exact absurd hw'W (mem_sdiff.mp hu1O).2
        · intro e heNc
          obtain ⟨_, u, huO, w, _, he_eq⟩ := hN₁_edges c e heNc
          have hue : u ∈ e := by first | (rw [he_eq]; simp) | (rw [← he_eq]; simp)
          have hum : u ∈ MO := mem_inter.mpr ⟨huO, mem_biUnion.mpr ⟨e, heNc, hue⟩⟩
          refine ⟨u, hum, ?_⟩
          have hs := Classical.choose_spec (mem_biUnion.mp (mem_inter.mp hum).2)
          by_contra hne
          exact disjoint_left.mp (hN₁V.1 c _ _ hs.1 heNc hne) hs.2 hue
      let Bc := (L3 L).attach.filter fun b => c3 b = c
      have hBc_hit : ∀ b ∈ Bc, ¬ Disjoint b.1 (O \ MO) := by
        intro ⟨b, hbL3⟩ hbm hdisj
        have hcb : c3 ⟨b, hbL3⟩ = c := (mem_filter.mp hbm).2
        have hbA : b ≠ A := by rintro rfl; exact (mem_sdiff.mp hcD).2 (by simp [cA, hcb])
        have hbB : b ≠ B := by rintro rfl; exact (mem_sdiff.mp hcD).2 (by simp [cB, hcb])
        have hOM : Disjoint b MO := by
          rw [disjoint_left]
          intro u hub huMO
          rcases mem_biUnion.mp (mem_inter.mp huMO).2 with ⟨e, heNc, hue⟩
          exact disjoint_left.mp ((hN₁V.2.2 c e heNc).2 b hbL3 hcb) hue hub
        have hbO_disj : Disjoint b O := by
          rw [disjoint_left]
          intro u hub huO
          by_cases huMO : u ∈ MO
          · exact disjoint_left.mp hOM hub huMO
          · exact disjoint_left.mp hdisj hub (mem_sdiff.mpr ⟨huO, huMO⟩)
        have hsubW : b ⊆ (b ∩ A) ∪ (b ∩ B) := by
          intro u hub
          by_cases huA : u ∈ A
          · exact mem_union_left _ (mem_inter.mpr ⟨hub, huA⟩)
          · by_cases huB : u ∈ B
            · exact mem_union_right _ (mem_inter.mpr ⟨hub, huB⟩)
            · exact absurd (mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim huA huB⟩)
                (disjoint_left.mp hbO_disj hub)
        have hb3 : 3 ≤ b.card := (mem_filter.mp hbL3).2
        have hbL : b ∈ L := (mem_filter.mp hbL3).1
        have hc2 := (card_le_card hsubW).trans (card_union_le _ _)
        have := hlin b hbL A hAL hbA
        have := hlin b hbL B hBL hbB
        omega
      have hinj : ∀ b₁ ∈ Bc, ∀ b₂ ∈ Bc, b₁ ≠ b₂ → Disjoint (b₁.1 ∩ (O \ MO)) (b₂.1 ∩ (O \ MO)) := by
        intro b₁ hb₁ b₂ hb₂ h12
        rw [disjoint_left]
        intro v hv1 hv2
        exact hc3 b₁ b₂ h12 ⟨v, mem_inter.mpr
          ⟨(mem_inter.mp hv1).1, (mem_inter.mp hv2).1⟩⟩
          ((mem_filter.mp hb₁).2.trans (mem_filter.mp hb₂).2.symm)
      have hBc_le : Bc.card ≤ (O \ MO).card := by
        have hge : Bc.card ≤ ∑ b ∈ Bc, (b.1 ∩ (O \ MO)).card := by
          trans ∑ _b ∈ Bc, (1 : ℕ)
          · simp
          · refine sum_le_sum ?_
            intro b hbm
            obtain ⟨v, hvb, hvO⟩ := not_disjoint_iff.mp (hBc_hit b hbm)
            exact card_pos.mpr ⟨v, mem_inter.mpr ⟨hvb, hvO⟩⟩
        calc Bc.card ≤ ∑ b ∈ Bc, (b.1 ∩ (O \ MO)).card := hge
          _ = (Bc.biUnion fun b => b.1 ∩ (O \ MO)).card := (card_biUnion hinj).symm
          _ ≤ (O \ MO).card := card_le_card (Finset.biUnion_subset.mpr (fun _ _ => inter_subset_right))
      have hOM_card : (O \ MO).card + MO.card = O.card := by
        simpa [inter_eq_right.mpr (show MO ⊆ O from inter_subset_left)] using
          card_sdiff_add_card_inter O MO
      have hsupp_S2 : (supp3 L c3 c ∩ S₂).card ≤ Bc.card := by
        have heq : supp3 L c3 c ∩ S₂ = Bc.biUnion fun b => b.1 ∩ S₂ := by
          ext v; simp only [supp3, Bc, mem_inter, mem_biUnion, mem_filter]
          exact ⟨fun ⟨⟨b, hb, hvb⟩, hvS⟩ => ⟨b, hb, hvb, hvS⟩, fun ⟨b, hb, hvb, hvS⟩ => ⟨⟨b, hb, hvb⟩, hvS⟩⟩
        rw [heq]
        calc (Bc.biUnion fun b => b.1 ∩ S₂).card
            ≤ ∑ b ∈ Bc, (b.1 ∩ S₂).card := Finset.card_biUnion_le
          _ ≤ ∑ _b ∈ Bc, 1 := by
            refine sum_le_sum ?_
            intro ⟨b, hbL3⟩ hbm
            have hcb : c3 ⟨b, hbL3⟩ = c := (mem_filter.mp hbm).2
            have hbL : b ∈ L := (mem_filter.mp hbL3).1
            rcases hS12 with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · have hbB : b ≠ B := by rintro rfl; exact (mem_sdiff.mp hcD).2 (by simp [cB, hcb])
              exact (card_le_card (Finset.inter_subset_inter_left sdiff_subset)).trans
                (hlin b hbL B hBL hbB)
            · have hbA : b ≠ A := by rintro rfl; exact (mem_sdiff.mp hcD).2 (by simp [cA, hcb])
              exact (card_le_card (Finset.inter_subset_inter_left sdiff_subset)).trans
                (hlin b hbL A hAL hbA)
          _ = Bc.card := by simp [sum_const, mul_comm]
      have hused_S2 : (usedMatch N₁ c ∩ S₂).card ≤ (N₁ c).card := by
        have hle : (usedMatch N₁ c ∩ S₂).card ≤ ∑ e ∈ N₁ c, (e ∩ S₂).card := by
          have heq : usedMatch N₁ c ∩ S₂ = (N₁ c).biUnion fun e => e ∩ S₂ := by
            ext v; simp only [usedMatch, mem_inter, mem_biUnion, id_eq]
            exact ⟨fun ⟨⟨e, he, h1⟩, h2⟩ => ⟨e, he, h1, h2⟩, fun ⟨e, he, h1, h2⟩ => ⟨⟨e, he, h1⟩, h2⟩⟩
          rw [heq]
          exact Finset.card_biUnion_le
        refine hle.trans ?_
        calc ∑ e ∈ N₁ c, (e ∩ S₂).card ≤ ∑ _e ∈ N₁ c, 1 := by
              refine sum_le_sum ?_
              intro e he
              obtain ⟨_, u, huO, w, _, rfl⟩ := hN₁_edges c e he
              have hsub : ({u, w} ∩ S₂) ⊆ {w} := by
                intro x hx
                simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
                rcases hx with ⟨rfl | rfl, hxS2⟩
                · exact absurd (hS2_sub_W hxS2) (mem_sdiff.mp huO).2
                · rfl
              exact (card_le_card hsub).trans (by simp)
          _ = (N₁ c).card := by simp [sum_const, mul_comm]
      have hcap : (S₂ ∩ (supp3 L c3 c ∪ usedMatch N₁ c)).card ≤
          (supp3 L c3 c ∩ S₂).card + (usedMatch N₁ c ∩ S₂).card := by
        have heq : S₂ ∩ (supp3 L c3 c ∪ usedMatch N₁ c) = (supp3 L c3 c ∩ S₂) ∪ (usedMatch N₁ c ∩ S₂) := by
          ext v; simp only [mem_inter, mem_union]
          exact ⟨fun ⟨h1, h2⟩ => h2.elim (fun ha => Or.inl ⟨ha, h1⟩) (fun hb => Or.inr ⟨hb, h1⟩),
            fun h => h.elim (fun ⟨ha, h1⟩ => ⟨h1, Or.inl ha⟩) (fun ⟨hb, h1⟩ => ⟨h1, Or.inr hb⟩)⟩
        rw [heq]
        exact card_union_le _ _
      have hsdiff := card_sdiff_add_card_inter S₂ (supp3 L c3 c ∪ usedMatch N₁ c)
      omega
    have hT'_match_list : ∀ (Ncur : Fin 6 → Blocks) (ws : List (Fin 12)) (cs : List (Fin 6)),
        ValidMatch L c3 Ncur → ws.Nodup → cs.Nodup → ws.length ≤ cs.length →
        (∀ w ∈ ws, w ∈ T') → (∀ c ∈ cs, c ∈ D3 ∧ Ncur c = N₁ c) →
        (∀ w ∈ ws, matchedColors Ncur w = ∅) →
        ∃ N3 : Fin 6 → Blocks,
          ValidMatch L c3 N3 ∧
          (∀ v : Fin 12, remDeg L N3 v ≤ remDeg L Ncur v) ∧
          (∀ w ∈ ws, remDeg L N3 w ≤ 6) := by
      intro Ncur ws
      induction ws generalizing Ncur with
      | nil =>
        intro cs hV _ _ _ _ _ _
        exact ⟨Ncur, hV, fun _ => le_rfl, fun _ hw => by simp at hw⟩
      | cons w ws ih =>
        intro cs hV hwnd hcnd hlen hwT' hcD3 hwM
        rcases cs with _ | ⟨c, cs⟩
        · simp at hlen
        · rw [List.nodup_cons] at hwnd hcnd
          simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
          have hw_mem : w ∈ T' := hwT' w (by simp)
          have hwS1 : w ∈ S₁ := hT'sub hw_mem
          have hwW : w ∈ W := (mem_filter.mp (hT'_sub hw_mem)).1
          have hw7 : deg2 L w = 7 := (hT_props w (hT'_sub hw_mem)).1
          have hc_mem : c ∈ D3 := (hcD3 c (by simp)).1
          have hNc : Ncur c = N₁ c := (hcD3 c (by simp)).2
          have hcD : c ∈ D := (mem_erase.mp hc_mem).2
          obtain ⟨p, hp⟩ := card_pos.mp (hS2_avail c hc_mem)
          rw [mem_sdiff, mem_union] at hp
          rcases hp with ⟨hpS2, hpnot⟩
          push Not at hpnot
          have hwp : w ≠ p := fun h => disjoint_left.mp hS_disj hwS1 (h ▸ hpS2)
          have hL2wp : ({w, p} : Block) ∈ L2 L := by
            rw [L2_pair_iff L hsize hlin hcov hwp]
            intro b hb ⟨hwb, hpb⟩
            obtain ⟨_, _, (⟨hwAB, hba⟩ | ⟨hwBA, hbb⟩)⟩ := hW_7_d3 w hwW hw7
            · have heqA := hba b hb hwb
              subst heqA
              rcases hS12 with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact (mem_sdiff.mp hpS2).2 hpb
              · exact (mem_sdiff.mp hwAB).2 (mem_sdiff.mp hwS1).1
            · have heqB := hbb b hb hwb
              subst heqB
              rcases hS12 with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact (mem_sdiff.mp hwBA).2 (mem_sdiff.mp hwS1).1
              · exact (mem_sdiff.mp hpS2).2 hpb
          have h_not_in_U : ({w, p} : Block) ∉ Finset.univ.biUnion Ncur := by
            intro hm
            rcases mem_biUnion.mp hm with ⟨c', _, heNc'⟩
            have hc'w : c' ∈ matchedColors Ncur w :=
              mem_filter.mpr ⟨mem_univ _, ⟨{w, p}, heNc', by simp⟩⟩
            rw [hwM w (by simp)] at hc'w
            simp at hc'w
          have he_rem : ({w, p} : Block) ∈ remEdges L Ncur :=
            mem_sdiff.mpr ⟨hL2wp, h_not_in_U⟩
          have hbad_w : c ∉ badColors L c3 Ncur w := by
            intro hbw
            rcases mem_union.mp hbw with h3 | hM
            · rcases mem_image.mp h3 with ⟨⟨b, hb⟩, hwb, hcb⟩
              obtain ⟨_, _, (⟨_, hba⟩ | ⟨_, hbb⟩)⟩ := hW_7_d3 w hwW hw7
              · have heqA := hba b hb (mem_filter.mp hwb).2
                subst heqA; exact (mem_sdiff.mp hcD).2 (by simp [cA, hcb])
              · have heqB := hbb b hb (mem_filter.mp hwb).2
                subst heqB; exact (mem_sdiff.mp hcD).2 (by simp [cB, hcb])
            · rw [hwM w (by simp)] at hM; simp at hM
          have hbad_p : c ∉ badColors L c3 Ncur p := by
            intro hbp
            rcases mem_union.mp hbp with h3 | hM
            · rcases mem_image.mp h3 with ⟨⟨b, hb⟩, hpb, hcb⟩
              exact hpnot.1 (mem_biUnion.mpr
                ⟨⟨b, hb⟩, mem_filter.mpr ⟨mem_attach _ _, hcb⟩, (mem_filter.mp hpb).2⟩)
            · rcases (mem_filter.mp hM).2 with ⟨e, heNc, hpe⟩
              rw [hNc] at heNc
              exact hpnot.2 (mem_biUnion.mpr ⟨e, heNc, hpe⟩)
          obtain ⟨hV_mid, hrem_mid⟩ := insert_edge_ValidMatch L hV w p hwp he_rem c hbad_w hbad_p
          let Nmid : Fin 6 → Blocks := fun i => if i = c then insert {w, p} (Ncur c) else Ncur i
          have hmid_le : ∀ v, remDeg L Nmid v ≤ remDeg L Ncur v := by
            intro v; rw [hrem_mid v]; split_ifs <;> omega
          have hwM_mid : ∀ w' ∈ ws, matchedColors Nmid w' = ∅ := by
            intro w' hw'
            have hw'ne : w' ≠ w := fun h => hwnd.1 (h ▸ hw')
            have hw'T' : w' ∈ T' := hwT' w' (by simp [hw'])
            have hw'S1 : w' ∈ S₁ := hT'sub hw'T'
            have hw'p : w' ≠ p := fun h => disjoint_left.mp hS_disj hw'S1 (h ▸ hpS2)
            ext c'
            simp only [matchedColors, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
            rintro ⟨e, he, hw'e⟩
            by_cases hc' : c' = c
            · subst c'
              simp only [Nmid, ↓reduceIte, mem_insert] at he
              rcases he with rfl | he
              · simp only [mem_insert, mem_singleton] at hw'e
                rcases hw'e with rfl | rfl <;> contradiction
              · have hinc : c ∈ matchedColors Ncur w' := mem_filter.mpr ⟨mem_univ _, ⟨e, he, hw'e⟩⟩
                rw [hwM w' (by simp [hw'])] at hinc; simp at hinc
            · simp only [Nmid, if_neg hc'] at he
              have hinc : c' ∈ matchedColors Ncur w' := mem_filter.mpr ⟨mem_univ _, ⟨e, he, hw'e⟩⟩
              rw [hwM w' (by simp [hw'])] at hinc; simp at hinc
          obtain ⟨N3, hN3V, hN3_le, hN3_ws⟩ := ih Nmid cs hV_mid hwnd.2 hcnd.2 hlen
            (fun x hx => hwT' x (by simp [hx]))
            (fun i hi => ⟨(hcD3 i (by simp [hi])).1, by
              have hic : i ≠ c := fun h => hcnd.1 (h ▸ hi)
              simp [Nmid, hic, (hcD3 i (by simp [hi])).2]⟩)
            hwM_mid
          refine ⟨N3, hN3V, fun v => (hN3_le v).trans (hmid_le v), ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with hx | hx
          · subst x
            have hdeg := remDeg_add_matched L hV w
            rw [hwM w (List.mem_cons_self), card_empty, add_zero] at hdeg
            have hrem_w : remDeg L Nmid w ≤ 6 := by
              change remDeg L (fun i => if i = c then insert {w, p} (Ncur c) else Ncur i) w ≤ 6
              rw [hrem_mid w, if_pos (Or.inl rfl)]
              omega
            exact (hN3_le w).trans hrem_w
          · exact hN3_ws x hx
    let ws := T'.toList
    let cs := D3.toList
    have hlen : ws.length ≤ cs.length := by rw [Finset.length_toList, Finset.length_toList]; omega
    have hwM2 : ∀ w ∈ ws, matchedColors N₂ w = ∅ := by
      intro w hw
      have hwT' : w ∈ T' := mem_toList.mp hw
      have hw7 : remDeg L N₂ w = 7 := (mem_filter.mp hwT').2
      have hdw7 : deg2 L w = 7 := (hT_props w (hT'_sub hwT')).1
      have hrm := remDeg_add_matched L hV₂ w
      have h0 : (matchedColors N₂ w).card = 0 := by omega
      exact card_eq_zero.mp h0
    obtain ⟨N3, hN3V, hN3_le, hN3_T'⟩ := hT'_match_list N₂ ws cs hV₂ (Finset.nodup_toList T')
      (Finset.nodup_toList D3) hlen (fun w hw => mem_toList.mp hw)
      (fun c hc => by
        have hcD3 : c ∈ D3 := mem_toList.mp hc
        exact ⟨hcD3, if_neg (mem_erase.mp hcD3).1⟩) hwM2
    refine ⟨N3, hN3V, ?_⟩
    intro v
    by_cases hvO : v ∈ O
    · exact (hN3_le v).trans ((hN₂_rem_le' v).trans (hN₁_remO v hvO))
    · have hvW : v ∈ W := by
        by_contra hnv
        exact hvO (mem_sdiff.mpr ⟨mem_univ _, hnv⟩)
      by_cases hvT' : v ∈ T'
      · exact hN3_T' v (mem_toList.mpr hvT')
      · by_cases hvT : v ∈ T
        · have hv_ne7 : remDeg L N₂ v ≠ 7 := fun h => hvT' (mem_filter.mpr ⟨hvT, h⟩)
          have h1 := hN₂_rem_le' v
          have h2 : remDeg L N₁ v ≤ 7 := by
            have := remDeg_add_matched L hN₁V v
            have := hW_d2_le7 v hvW
            omega
          have : remDeg L N₂ v ≤ 6 := by omega
          exact (hN3_le v).trans this
        · have hv_lt7 : remDeg L N₁ v < 7 := by
            by_contra hge
            exact hvT (mem_filter.mpr ⟨hvW, by omega⟩)
          exact (hN3_le v).trans ((hN₂_rem_le' v).trans (by omega))
  rcases hT'_side with hsub | hsub
  · exact h_opp_match (A \ B) (B \ A) (Or.inl ⟨rfl, rfl⟩) hsub
  · exact h_opp_match (B \ A) (A \ B) (Or.inr ⟨rfl, rfl⟩) hsub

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

private lemma solve_n5_eq_2 (L : Blocks)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn52 : (L.filter fun b => b.card = 5).card = 2)
    (hL35 : L.card ≤ 35)
    (hsupp : (L3 L).biUnion id = Finset.univ)
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hex : ∃ k : ℕ, ∃ N : Fin 6 → Blocks, Valid6Match L c3 N ∧ (T6 L N).card = k := by
    obtain ⟨N₀, hV6⟩ := n5_eq_2_exists_valid6 L hsize hlin hcov hle5 hn52 hL35 hsupp c3 hc3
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
  obtain ⟨A, B5, hAB, hABset⟩ := card_eq_two.mp hn52
  have hA5 := hABset ▸ mem_insert_self _ _
  have hB5' : B5 ∈ L.filter (fun b => b.card = 5) := hABset ▸ by simp
  have hAL3 : A ∈ L3 L := mem_filter.mpr ⟨(mem_filter.mp hA5).1, by have := (mem_filter.mp hA5).2; omega⟩
  have hBL3 : B5 ∈ L3 L := mem_filter.mpr ⟨(mem_filter.mp hB5').1, by have := (mem_filter.mp hB5').2; omega⟩
  have hAc : A.card = 5 := (mem_filter.mp hA5).2
  have hBc : B5.card = 5 := (mem_filter.mp hB5').2
  let W := A ∪ B5
  let O := Finset.univ \ W
  have hn5le : (L.filter fun b => b.card = 5).card ≤ 2 := by omega
  obtain ⟨_, h13⟩ := n5_eq_2_O_props L hsize hlin hcov hle5 hn5le hL35 hAL3 hBL3 hAc hBc hAB
  have hV9le1 := n5_eq_2_max_one_V9_in_O L hsize hlin hcov hle5 hn5le hL35 hsupp hAL3 hBL3 hAc hBc hAB
  have h_bad_T6 : ∀ v ∈ T6 L N,
      (v ∈ W → (badColors L c3 N v).card = 2) ∧
      (v ∈ O → (badColors L c3 N v).card ≤ 4 ∧
        (3 ≤ (badColors L c3 N v).card → sdeg L v ≤ 4) ∧
        ((badColors L c3 N v).card = 4 → deg2 L v = 9)) := by
    intro v hvT6
    have hvrem : remDeg L N v = 6 := (mem_filter.mp hvT6).2
    have hrm := remDeg_add_matched L hV6.1 v
    have hbc := badColors_card L hV6.1 hc3 v
    have hds := deg2_add_sdeg_eq_11 L hsize hlin hcov v
    have hd9 := deg2_le_9 L hsize hlin hcov hsupp v
    have hd1 := d3_ge_one L hsupp v
    have hs2 := sdeg_ge_two_mul_d3 L v
    refine ⟨?_, ?_⟩
    · intro hvW
      have hm : deg2 L v ≤ 7 ∧ deg2 L v ≠ 6 := by
        rcases mem_union.mp hvW with hvA | hvB
        · have h := mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hAL3 hAc hvA; exact ⟨h.1, h.2.1⟩
        · have h := mem_pentad_deg2_le7_ne6 L hsize hlin hcov hsupp hBL3 hBc hvB; exact ⟨h.1, h.2.1⟩
      have hs4 : 2 * d3 L v + 2 ≤ sdeg L v := by
        rcases mem_union.mp hvW with hvA | hvB
        · exact sdeg_ge_of_mem_pentad L hAL3 hAc hvA
        · exact sdeg_ge_of_mem_pentad L hBL3 hBc hvB
      omega
    · intro _
      refine ⟨by omega, ?_, ?_⟩
      · intro h3; omega
      · intro h4; omega
  have hBW : ∀ v ∈ B, v ∉ W := by
    intro v hvB hvW
    obtain ⟨y, z, hyB, hzB, hvy, hvz, hyz, hey, hez⟩ := hB_nbrs v hvB
    have hbv2 : (badColors L c3 N v).card = 2 := (h_bad_T6 v (hBT6 hvB)).1 hvW
    have hsy : 4 ≤ (badColors L c3 N y).card := by
      have := h_edge_sum v y hvy hey hvB hyB; omega
    have hsz : 4 ≤ (badColors L c3 N z).card := by
      have := h_edge_sum v z hvz hez hvB hzB; omega
    have hyO : y ∈ O := mem_sdiff.mpr ⟨mem_univ _, fun hyW => by
      have := (h_bad_T6 y (hBT6 hyB)).1 hyW; omega⟩
    have hzO : z ∈ O := mem_sdiff.mpr ⟨mem_univ _, fun hzW => by
      have := (h_bad_T6 z (hBT6 hzB)).1 hzW; omega⟩
    have hy9 : deg2 L y = 9 := (h_bad_T6 y (hBT6 hyB)).2 hyO |>.2.2 (by
      have := ((h_bad_T6 y (hBT6 hyB)).2 hyO).1; omega)
    have hz9 : deg2 L z = 9 := (h_bad_T6 z (hBT6 hzB)).2 hzO |>.2.2 (by
      have := ((h_bad_T6 z (hBT6 hzB)).2 hzO).1; omega)
    have hsub : ({y, z} : Block) ⊆ O.filter fun u => deg2 L u = 9 := by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact mem_filter.mpr ⟨hyO, hy9⟩
      · exact mem_filter.mpr ⟨hzO, hz9⟩
    have hc2 := card_le_card hsub
    rw [card_pair hyz] at hc2
    change (O.filter fun u => deg2 L u = 9).card ≤ 1 at hV9le1
    omega
  have hBO : B ⊆ O := fun v hv => mem_sdiff.mpr ⟨mem_univ _, hBW v hv⟩
  have hO3 : O.card ≤ 3 := by
    have h1 := hlin A (mem_filter.mp hAL3).1 B5 (mem_filter.mp hBL3).1 hAB
    have hu := card_union_add_card_inter A B5
    have hc := card_sdiff_add_card_inter (Finset.univ : Block) (A ∪ B5)
    simp only [univ_inter, card_fin] at hc
    change O.card + (A ∪ B5).card = 12 at hc
    omega
  have hBeqO : B = O := eq_of_subset_of_card_le hBO (by omega)
  have hsum12 : ∑ u ∈ O, sdeg L u ≤ 12 := by
    rw [← hBeqO]
    calc ∑ u ∈ B, sdeg L u ≤ ∑ _u ∈ B, 4 := by
          refine sum_le_sum ?_
          intro u huB
          have hu3 : 3 ≤ (badColors L c3 N u).card := by
            by_contra hu_lt3
            obtain ⟨y, z, hyB, hzB, huy, huz, hyz, hey, hez⟩ := hB_nbrs u huB
            have hy4 : (badColors L c3 N y).card = 4 := by
              have := h_edge_sum u y huy hey huB hyB
              have := ((h_bad_T6 y (hBT6 hyB)).2 (hBO hyB)).1; omega
            have hz4 : (badColors L c3 N z).card = 4 := by
              have := h_edge_sum u z huz hez huB hzB
              have := ((h_bad_T6 z (hBT6 hzB)).2 (hBO hzB)).1; omega
            have hy9 := ((h_bad_T6 y (hBT6 hyB)).2 (hBO hyB)).2.2 hy4
            have hz9 := ((h_bad_T6 z (hBT6 hzB)).2 (hBO hzB)).2.2 hz4
            have hsub : ({y, z} : Block) ⊆ O.filter fun w => deg2 L w = 9 := by
              intro t ht; simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact mem_filter.mpr ⟨hBO hyB, hy9⟩
              · exact mem_filter.mpr ⟨hBO hzB, hz9⟩
            have hc2 := (card_pair hyz).symm ▸ card_le_card hsub
            change (O.filter fun w => deg2 L w = 9).card ≤ 1 at hV9le1
            omega
          exact ((h_bad_T6 u (hBT6 huB)).2 (hBO huB)).2.1 hu3
      _ = 4 * B.card := by simp [sum_const, mul_comm]
      _ ≤ 12 := by have := card_le_card hBO; omega
  change 13 ≤ ∑ u ∈ O, sdeg L u at h13
  omega

/-! ## Case n_5 = 1: Pure degree bounds (`V89_card_le_two`, `V7p_bounds`, and Step B degree lemmas) -/

end E19H3Leaf

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro L hsize hlin hcov hle5 hcount hL35 hsupp ⟨c3, hc3⟩
  exact E19H3Leaf.solve_n5_eq_2 L hsize hlin hcov hle5 hcount hL35 (E19H3Leaf.full_supp_eq_univ L hsupp) c3 hc3
