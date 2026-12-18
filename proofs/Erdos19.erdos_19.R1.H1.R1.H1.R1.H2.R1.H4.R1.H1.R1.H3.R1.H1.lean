import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open private Block Space Frame
  CriticalCore E2 L3 highPoints
  inc deg volume neighbors
  IsProper counts g2_nbr_card_eq_deg
  Frame.size Frame.size_le Frame.linear Frame.has_four
  CriticalCore.sub CriticalCore.neighbor_of_seven CriticalCore.two_degree_lower
  CriticalCore.degree_le CriticalCore.neighbor_of_eight CriticalCore.vertex_cover
  CriticalCore.uncolorable inc_star1_card_le_one deg_eq_E2_add_L3
  deg_E2_add_two_L3_le_11 sum_pairs_in_subset
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

namespace E19TwoStarClosure

open Finset
open scoped Classical

private def fiber (K : Space) (c : Block → Fin 12) (i : Fin 12) : Space :=
  K.filter (fun b => c b = i)

private def quads (K : Space) : Space := K.filter fun b => b.card = 4

private lemma pairing (K : Space) (hK : 12 ≤ K.card)
    (hs : ∀ b ∈ K, 3 ≤ b.card)
    (hl : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : Block → Fin 12, IsProper K c ∧
      (∀ i, (fiber K c i).card ≤ 2) ∧
      (∀ i, 1 ≤ (fiber K c i).card) := by
  obtain ⟨c, hc, hm⟩ := E19Wave5.pair_color_le2_of_n_le_cutoff (r := 3) K
    (by decide) (by decide) hs hl
  let c₀ : Block → Fin 12 := fun b => if hb : b ∈ K then c ⟨b, hb⟩ else 0
  let good (f : Block → Fin 12) := IsProper K f ∧ ∀ i, (fiber K f i).card ≤ 2
  have hc₀ : good c₀ := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab hi
      simpa [c₀, ha, hb] using hc ⟨a, ha⟩ ⟨b, hb⟩ (by simpa using hab) hi
    · intro i
      have heq : (K.attach.filter fun b => c b = i).image Subtype.val = fiber K c₀ i := by
        ext b
        simp only [mem_image, mem_filter, mem_attach, true_and, fiber]
        constructor
        · rintro ⟨⟨b, hb⟩, hci, rfl⟩
          exact ⟨hb, by simpa [c₀, hb] using hci⟩
        · rintro ⟨hb, hci⟩
          exact ⟨⟨b, hb⟩, by simpa [c₀, hb] using hci, rfl⟩
      rw [← heq, card_image_of_injective _ Subtype.val_injective]
      exact hm i
  let C := (range 13).filter fun n => ∃ f, good f ∧ (K.image f).card = n
  have hC (f : Block → Fin 12) (hf : good f) : (K.image f).card ∈ C := by
    have hcard := card_le_univ (K.image f)
    rw [Fintype.card_fin] at hcard
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), f, hf, rfl⟩
  obtain ⟨n, hn, hmax⟩ := exists_max_image C id ⟨_, hC c₀ hc₀⟩
  obtain ⟨f, ⟨hfP, hf2⟩, hfn⟩ := (mem_filter.mp hn).2
  refine ⟨f, hfP, hf2, ?_⟩
  intro i
  by_contra hi
  have hi0 : i ∉ K.image f := by
    rintro hi'
    obtain ⟨b, hb, hbi⟩ := mem_image.mp hi'
    exact hi (card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hbi⟩⟩)
  have him : (K.image f).card < 12 := by
    have hsub : K.image f ⊆ univ.erase i := fun j hj =>
      mem_erase.mpr ⟨fun h => hi0 (h ▸ hj), mem_univ _⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨a, ha, b, hb, hab, habf⟩ :=
    exists_ne_map_eq_of_card_image_lt (show (K.image f).card < K.card by omega)
  let g : Block → Fin 12 := fun x => if x = a then i else f x
  have hg : good g := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy hint
      by_cases hxa : x = a
      · subst x
        have hya : y ≠ a := hxy.symm
        simpa [g, hya] using (fun h : i = f y => hi0 (mem_image.mpr ⟨y, hy, h.symm⟩))
      · by_cases hya : y = a
        · subst y
          simpa [g, hxa] using (fun h : f x = i => hi0 (mem_image.mpr ⟨x, hx, h⟩))
        · simpa [g, hxa, hya] using hfP x hx y hy hxy hint
    · intro j
      by_cases hji : j = i
      · subst j
        have hsub : fiber K g i ⊆ {a} := by
          intro x hx
          have hx' := mem_filter.mp hx
          by_cases hxa : x = a
          · simp [hxa]
          · exact (hi0 (mem_image.mpr ⟨x, hx'.1, by simpa [g, hxa] using hx'.2⟩)).elim
        exact (card_le_card hsub).trans (by simp)
      · have hsub : fiber K g j ⊆ fiber K f j := by
          intro x hx
          obtain ⟨hxK, hxj⟩ := mem_filter.mp hx
          by_cases hxa : x = a
          · exact (hji (by simpa [g, hxa] using hxj.symm)).elim
          · exact mem_filter.mpr ⟨hxK, by simpa [g, hxa] using hxj⟩
        exact (card_le_card hsub).trans (hf2 j)
  have hsub : insert i (K.image f) ⊆ K.image g := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact mem_image.mpr ⟨a, ha, by simp [g]⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
      by_cases hxa : x = a
      · subst x
        exact mem_image.mpr ⟨b, hb, by simpa [g, hab.symm] using habf.symm⟩
      · exact mem_image.mpr ⟨x, hx, by simp [g, hxa]⟩
  have := card_le_card hsub
  rw [card_insert_of_notMem hi0] at this
  have hmaxg := hmax _ (hC g hg)
  change (K.image g).card ≤ n at hmaxg
  omega

private lemma pair_surplus {K : Space} {c : Block → Fin 12}
    (hc : ∀ i, 1 ≤ (fiber K c i).card) (B : Finset (Fin 12))
    (hB : ∀ i ∈ B, 2 ≤ (fiber K c i).card) :
    12 + B.card ≤ K.card := by
  have hf : ∑ i : Fin 12, (fiber K c i).card = K.card :=
    (card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_univ _)).symm
  have h := sum_le_sum (s := (univ : Finset (Fin 12)))
    (f := fun i => 1 + if i ∈ B then 1 else 0)
    (g := fun i => (fiber K c i).card) (fun i _ => by
      split_ifs with hi
      · exact hB i hi
      · simpa using hc i)
  simpa [hf, sum_add_distrib, sum_boole, filter_mem_eq_inter] using h

private lemma quad_cost {K : Space} {c : Block → Fin 12} (B : Finset (Fin 12)) (r : ℕ)
    (hB : ∀ i ∈ B, r ≤ (quads (fiber K c i)).card) :
    B.card * r ≤ (quads K).card := by
  have hf : ∑ i : Fin 12, (quads (fiber K c i)).card = (quads K).card := by
    have heq (i : Fin 12) : quads (fiber K c i) = fiber (quads K) c i := by
      ext b; simp [quads, fiber, and_comm, and_left_comm]
    simp_rw [heq]
    exact (card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_univ _)).symm
  calc
    _ = ∑ _i ∈ B, r := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ B, (quads (fiber K c i)).card := sum_le_sum hB
    _ ≤ ∑ i : Fin 12, (quads (fiber K c i)).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := hf

private def pairCost (A : Block) (K : Space) : ℕ :=
  ∑ b ∈ K, (b ∩ A).card * ((b ∩ A).card - 1)

private lemma pair_cost {K : Space} {c : Block → Fin 12} (A : Block) (B : Finset (Fin 12))
    (hl : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1) :
    ∑ i ∈ B, pairCost A (fiber K c i) ≤ A.card * (A.card - 1) := by
  have hf : ∑ i : Fin 12, pairCost A (fiber K c i) = pairCost A K := by
    exact sum_fiberwise_of_maps_to (g := c) (t := univ) (fun _ _ => mem_univ _) _
  calc
    _ ≤ ∑ i : Fin 12, pairCost A (fiber K c i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => Nat.zero_le _)
    _ = _ := hf
    _ ≤ _ := sum_pairs_in_subset hl A

-- A blocked color hits all but at most one of the selected endpoints via its large blocks.
set_option maxHeartbeats 2000000 in
private lemma fiber_cost (A : Block) (F : Space)
    (h4 : ∀ b ∈ F, b.card ≤ 4) (h2 : F.card ≤ 2)
    (hhit : A.card ≤ (∑ b ∈ F, (b ∩ A).card) + 1) :
    (A.card = 5 → 4 ≤ pairCost A F) ∧
    (A.card = 5 → F.card ≤ 1 → 12 ≤ pairCost A F) ∧
    (A.card = 6 → 8 ≤ pairCost A F) ∧
    (A.card = 7 → 12 ≤ pairCost A F) ∧
    (A.card = 8 → 18 ≤ pairCost A F ∧ 2 ≤ F.card ∧ 1 ≤ (quads F).card) ∧
    (A.card = 9 → 2 ≤ (quads F).card) ∧ A.card ≤ 9 := by
  by_cases h0 : F = ∅
  · subst F
    simp [pairCost] at *
    omega
  by_cases h1 : F.card = 1
  · obtain ⟨b, rfl⟩ := card_eq_one.mp h1
    have hx : (b ∩ A).card ≤ 4 := (card_le_card inter_subset_left).trans (h4 b (mem_singleton_self b))
    simp only [sum_singleton, pairCost] at *
    interval_cases (b ∩ A).card <;> norm_num at * <;> omega
  have hF : F.card = 2 := by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
    omega
  obtain ⟨b, d, hbd, rfl⟩ := card_eq_two.mp hF
  have hx : (b ∩ A).card ≤ b.card := card_le_card inter_subset_left
  have hy : (d ∩ A).card ≤ d.card := card_le_card inter_subset_left
  have hb4 := h4 b (mem_insert_self b {d})
  have hd4 := h4 d (mem_insert_of_mem (mem_singleton_self d))
  have hq (hb : (b ∩ A).card = 4) : 1 ≤ (quads ({b, d} : Space)).card :=
    card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_insert_self b {d}, by omega⟩⟩
  have hq' (hd : (d ∩ A).card = 4) : 1 ≤ (quads ({b, d} : Space)).card :=
    card_pos.mpr ⟨d, mem_filter.mpr ⟨mem_insert_of_mem (mem_singleton_self d), by omega⟩⟩
  have hq₂ (hb : (b ∩ A).card = 4) (hd : (d ∩ A).card = 4) :
      2 ≤ (quads ({b, d} : Space)).card := by
    have heq : quads ({b, d} : Space) = {b, d} := by
      ext e
      simp only [quads, mem_filter, mem_insert, mem_singleton]
      constructor
      · exact And.left
      · rintro (rfl | rfl) <;> exact ⟨by simp, by omega⟩
    rw [heq, card_pair hbd]
  simp only [pairCost, sum_pair hbd, card_pair hbd] at hhit ⊢
  have hx4 : (b ∩ A).card ≤ 4 := hx.trans hb4
  have hy4 : (d ∩ A).card ≤ 4 := hy.trans hd4
  have hnum :
      (A.card = 5 → 4 ≤ (b ∩ A).card * ((b ∩ A).card - 1) + (d ∩ A).card * ((d ∩ A).card - 1)) ∧
      (A.card = 6 → 8 ≤ (b ∩ A).card * ((b ∩ A).card - 1) + (d ∩ A).card * ((d ∩ A).card - 1)) ∧
      (A.card = 7 → 12 ≤ (b ∩ A).card * ((b ∩ A).card - 1) + (d ∩ A).card * ((d ∩ A).card - 1)) ∧
      (A.card = 8 → 18 ≤ (b ∩ A).card * ((b ∩ A).card - 1) + (d ∩ A).card * ((d ∩ A).card - 1)) := by
    interval_cases (b ∩ A).card <;> interval_cases (d ∩ A).card <;> norm_num at * <;> omega
  refine ⟨hnum.1, by omega, hnum.2.1, hnum.2.2.1, ?_, ?_, by omega⟩
  · intro ha8
    refine ⟨hnum.2.2.2 ha8, le_rfl, ?_⟩
    by_cases hxb : (b ∩ A).card = 4
    · exact hq hxb
    · exact hq' (by omega)
  · intro ha9
    exact hq₂ (by omega) (by omega)

private lemma pair_of_inc {S : Space} {v : Fin 12} {b : Block} (hb : b ∈ inc (E2 S) v) :
    ∃ w : Fin 12, w ≠ v ∧ ({v, w} : Block) = b := by
  have hb' := mem_filter.mp hb
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_filter.mp hb'.1).2
  have hv := hb'.2
  rw [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨y, hxy.symm, rfl⟩
  · exact ⟨x, hxy, pair_comm _ _⟩

private lemma pair_endpoint {v w x : Fin 12} (hw : w ≠ v) (h : ({v, w} : Block) = {v, x}) :
    w = x := by
  have hm : w ∈ ({v, x} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self w)
  simpa [hw] using hm

private lemma inc_union_card {K P : Space} (hd : Disjoint K P) (v : Fin 12) :
    deg (K ∪ P) v = deg K v + (inc P v).card := by
  have heq : inc (K ∪ P) v = inc K v ∪ inc P v := by
    ext b; simp only [inc, mem_filter, mem_union]; tauto
  have hdis : Disjoint (inc K v) (inc P v) :=
    hd.mono (filter_subset _ _) (filter_subset _ _)
  rw [deg, heq, card_union_of_disjoint hdis]
  rfl

set_option maxHeartbeats 2000000 in
private lemma extend_star {S : Space} {u v : Fin 12} (huv : u ≠ v)
    (hs : ∀ b ∈ S, 2 ≤ b.card)
    (hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    (h4 : ∀ b ∈ S, b.card ≤ 4)
    (hv9 : 9 ≤ deg S v) (hv10 : deg S v ≤ 10)
    (hm16 : (L3 S).card ≤ 16) (hq4 : (quads (L3 S)).card ≤ 4)
    (hq2 : 15 ≤ (L3 S).card → (quads (L3 S)).card ≤ 2)
    (P : Space) (hP : P = ∅ ∨ P = inc (E2 S) u)
    (c : Block → Fin 12) (hc : IsProper (L3 S ∪ P) c)
    (hc1 : ∀ i, 1 ≤ (fiber (L3 S) c i).card)
    (hc2 : ∀ i, (fiber (L3 S) c i).card ≤ 2) :
    ∃ c' : Block → Fin 12, IsProper ((L3 S ∪ P) ∪ inc (E2 S) v) c' ∧
      ∀ b ∈ L3 S ∪ P, c' b = c b := by
  let M := L3 S ∪ P
  let N : Block := univ.filter fun w => w ≠ v ∧ ({v, w} : Block) ∈ E2 S ∧
    ({v, w} : Block) ∉ P
  let k := (inc P v).card
  have hPsub : P ⊆ E2 S := by
    rcases hP with h | h
    · simp [h]
    · rw [h]; exact filter_subset _ _
  have hPu : ∀ b ∈ P, u ∈ b := by
    intro b hb
    rcases hP with h | h
    · simp [h] at hb
    · rw [h, inc, mem_filter] at hb
      exact hb.2
  have hPd : ∀ w, w ≠ u → (inc P w).card ≤ 1 := by
    intro w hwu
    rcases hP with h | h
    · simp [h, inc]
    · rw [h]; exact inc_star1_card_le_one hwu
  have hk : k ≤ 1 := hPd v huv.symm
  have hdis : Disjoint (L3 S) P := by
    rw [disjoint_left]
    intro b hb hb'
    have := (mem_filter.mp hb).2
    have := (mem_filter.mp (hPsub hb')).2
    omega
  have hincP : inc P v ⊆ inc (E2 S) v := filter_subset_filter _ hPsub
  have hn : N.card + k = deg (E2 S) v := by
    have hcard : N.card = ((inc (E2 S) v) \ inc P v).card := by
      refine card_bij (fun w _ => ({v, w} : Block)) ?_ ?_ ?_
      · intro w hw
        have hw' := (mem_filter.mp hw).2
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw'.2.1, mem_insert_self _ _⟩,
          fun h => hw'.2.2 (mem_filter.mp h).1⟩
      · intro w hw x _ he
        exact pair_endpoint (mem_filter.mp hw).2.1 he
      · intro b hb
        obtain ⟨w, hw, rfl⟩ := pair_of_inc (mem_sdiff.mp hb).1
        exact ⟨w, mem_filter.mpr ⟨mem_univ _, hw, (mem_filter.mp (mem_sdiff.mp hb).1).1,
          fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨h, mem_insert_self _ _⟩)⟩, rfl⟩
    rw [hcard, card_sdiff_of_subset hincP]
    have := card_le_card hincP
    change k ≤ deg (E2 S) v at this
    change deg (E2 S) v - k + k = deg (E2 S) v
    omega
  have hrepr : ∀ b ∈ inc (E2 S) v, b ∉ M → ∃ w : {w // w ∈ N}, ({v, w.1} : Block) = b := by
    intro b hb hnot
    obtain ⟨w, hw, rfl⟩ := pair_of_inc hb
    exact ⟨⟨w, mem_filter.mpr ⟨mem_univ w, hw, (mem_filter.mp hb).1,
      fun h => hnot (mem_union_right _ h)⟩⟩, rfl⟩
  have hnot (w : {w // w ∈ N}) : ({v, w.1} : Block) ∉ M := by
    intro hb
    have hw := (mem_filter.mp w.2).2
    rcases mem_union.mp hb with h | h
    · have := (mem_filter.mp h).2
      have := card_pair hw.1.symm
      omega
    · exact hw.2.2 h
  let C : Finset (Fin 12) := univ \ (inc M v).image c
  have hcCard : C.card + deg (L3 S) v + k = 12 := by
    have hinj : Set.InjOn c (inc M v : Set Block) := by
      intro b hb d hd he
      have hb' := mem_filter.mp (mem_coe.mp hb)
      have hd' := mem_filter.mp (mem_coe.mp hd)
      by_contra hh
      exact hc b hb'.1 d hd'.1 hh ⟨v, mem_inter.mpr ⟨hb'.2, hd'.2⟩⟩ he
    dsimp only [C]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_image_of_injOn hinj, ← deg, inc_union_card hdis]
    have := card_le_univ ((inc M v).image c)
    rw [Fintype.card_fin, card_image_of_injOn hinj, ← deg, inc_union_card hdis] at this
    omega
  have hsmall : ∀ w ∈ N, deg M w ≤ 5 := by
    intro w hw
    have hw' := (mem_filter.mp hw).2
    have he : ({v, w} : Block) ∈ inc (E2 S) w :=
      mem_filter.mpr ⟨hw'.2.1, mem_insert_of_mem (mem_singleton_self w)⟩
    have hdeg := deg_E2_add_two_L3_le_11 hs hlin w
    rw [inc_union_card hdis]
    by_cases hp0 : inc P w = ∅
    · have hpos : 0 < deg (E2 S) w := card_pos.mpr ⟨_, he⟩
      simp [hp0]
      omega
    · have hwne : w ≠ u := by
        intro hwu
        subst w
        rcases hP with h | h
        · exact hp0 (by simp [h, inc])
        · exact hw'.2.2 (h.symm ▸ mem_filter.mpr
            ⟨hw'.2.1, mem_insert_of_mem (mem_singleton_self u)⟩)
      have hp1 := hPd w hwne
      obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.mpr hp0
      have hb' := mem_filter.mp hb
      have hbne : b ≠ ({v, w} : Block) := fun eq => hw'.2.2 (eq ▸ hb'.1)
      have hsub : ({b, ({v, w} : Block)} : Space) ⊆ inc (E2 S) w := by
        intro d hd
        rw [mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact mem_filter.mpr ⟨hPsub hb'.1, hb'.2⟩
        · exact he
      have hCard := card_le_card hsub
      rw [card_pair hbne, ← deg] at hCard
      omega
  let avail : {w // w ∈ N} → Finset (Fin 12) := fun w =>
    C \ (inc M w.1).image c
  have hhall : ∀ T : Finset {w // w ∈ N}, T.card ≤ (T.biUnion avail).card := by
    intro T
    by_cases hT : T = ∅
    · simp [hT]
    let A : Block := T.image Subtype.val
    let B := C \ T.biUnion avail
    have hA : A.card = T.card := card_image_of_injective _ Subtype.val_injective
    have hAsub : A ⊆ N := by
      intro x hx
      obtain ⟨w, _, rfl⟩ := mem_image.mp hx
      exact w.2
    have hAN := card_le_card hAsub
    have hApos : 0 < A.card := hA.symm ▸ card_pos.mpr (nonempty_iff_ne_empty.mpr hT)
    have hBC : B.card = C.card - (T.biUnion avail).card := by
      apply card_sdiff_of_subset
      intro i hi
      obtain ⟨w, _, hw⟩ := mem_biUnion.mp hi
      exact (mem_sdiff.mp hw).1
    have hhit : ∀ i ∈ B, ∀ w ∈ A, i ∈ (inc M w).image c := by
      intro i hi w hw
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
      obtain ⟨hiC, hiNot⟩ := mem_sdiff.mp hi
      by_contra hh
      exact hiNot (mem_biUnion.mpr ⟨x, hx, mem_sdiff.mpr ⟨hiC, hh⟩⟩)
    have hB5 : B.card ≤ 5 := by
      obtain ⟨w, hw⟩ := card_pos.mp hApos
      exact (card_le_card (fun i hi => hhit i hi w hw)).trans
        (card_image_le.trans (hsmall w (hAsub hw)))
    have hFc (i : Fin 12) (hi : i ∈ B) :
        A.card ≤ (∑ b ∈ fiber (L3 S) c i, (b ∩ A).card) + 1 := by
      let F := fiber (L3 S) c i
      let D := fiber P c i
      have hD1 : D.card ≤ 1 := by
        refine card_le_one.mpr fun b hb d hd => ?_
        obtain ⟨hbP, hbi⟩ := mem_filter.mp hb
        obtain ⟨hdP, hdi⟩ := mem_filter.mp hd
        by_contra hbd
        exact hc b (mem_union_right _ hbP) d (mem_union_right _ hdP) hbd
          ⟨u, mem_inter.mpr ⟨hPu b hbP, hPu d hdP⟩⟩ (hbi.trans hdi.symm)
      have hDhit : ∀ b ∈ D, (b ∩ A).card ≤ 1 := by
        intro b hb
        have hbP := (mem_filter.mp hb).1
        have huA : u ∉ A := by
          intro hu
          have hnu := (mem_filter.mp (hAsub hu)).2
          rcases hP with h | h
          · simp [h] at hbP
          · exact hnu.2.2 (h.symm ▸ mem_filter.mpr
              ⟨hnu.2.1, mem_insert_of_mem (mem_singleton_self u)⟩)
        have hsub : b ∩ A ⊆ b.erase u := by
          intro x hx
          obtain ⟨hxb, hxA⟩ := mem_inter.mp hx
          exact mem_erase.mpr ⟨fun e => huA (e ▸ hxA), hxb⟩
        have := card_le_card hsub
        rwa [card_erase_of_mem (hPu b hbP), (mem_filter.mp (hPsub hbP)).2] at this
      have hcover : A ⊆ F.biUnion (fun b => b ∩ A) ∪ D.biUnion (fun b => b ∩ A) := by
        intro w hw
        obtain ⟨b, hb, hcbi⟩ := mem_image.mp (hhit i hi w hw)
        obtain ⟨hbM, hwb⟩ := mem_filter.mp hb
        rcases mem_union.mp hbM with hbL | hbP
        · exact mem_union_left _ (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hbL, hcbi⟩, mem_inter.mpr ⟨hwb, hw⟩⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hbP, hcbi⟩, mem_inter.mpr ⟨hwb, hw⟩⟩)
      have hDsum : (∑ b ∈ D, (b ∩ A).card) ≤ 1 := by
        calc
          _ ≤ ∑ _b ∈ D, 1 := sum_le_sum hDhit
          _ = D.card := by simp
          _ ≤ 1 := hD1
      have hle := (card_le_card hcover).trans (card_union_le _ _)
      have hFle : (F.biUnion (fun b => b ∩ A)).card ≤ ∑ b ∈ F, (b ∩ A).card := card_biUnion_le
      have hDle : (D.biUnion (fun b => b ∩ A)).card ≤ ∑ b ∈ D, (b ∩ A).card := card_biUnion_le
      change A.card ≤ (∑ b ∈ F, (b ∩ A).card) + 1
      omega
    have hcost (i : Fin 12) (hi : i ∈ B) := fiber_cost A (fiber (L3 S) c i)
      (fun b hb => h4 b (mem_filter.mp (mem_filter.mp hb).1).1) (hc2 i) (hFc i hi)
    have hsum := pair_cost (K := L3 S) (c := c) A B
      (fun a ha b hb hab => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
    have hLB (r : ℕ) (hr : ∀ i ∈ B, r ≤ pairCost A (fiber (L3 S) c i)) :
        B.card * r ≤ A.card * (A.card - 1) := by
      calc
        _ = ∑ _i ∈ B, r := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := (sum_le_sum hr).trans hsum
    have htot := deg_eq_E2_add_L3 hs v
    have hs11 := deg_E2_add_two_L3_le_11 hs hlin v
    have hC9 : 9 ≤ C.card := by omega
    have ha10 : A.card ≤ 10 := by omega
    have hHall : A.card + B.card ≤ C.card := by
      by_cases ha4 : A.card ≤ 4
      · omega
      by_cases ha5 : A.card = 5
      · have hB4 : B.card ≤ 4 := by
          by_contra hh
          by_cases hall : ∀ i ∈ B, 2 ≤ (fiber (L3 S) c i).card
          · have := pair_surplus hc1 B hall
            omega
          · push Not at hall
            obtain ⟨i, hi, hi1⟩ := hall
            have h12 := (hcost i hi).2.1 ha5 (by omega)
            have hrest : (B.erase i).card * 4 ≤ ∑ j ∈ B.erase i, pairCost A (fiber (L3 S) c j) := by
              calc
                _ = ∑ _j ∈ B.erase i, 4 := by rw [sum_const, smul_eq_mul]
                _ ≤ _ := sum_le_sum fun j hj => (hcost j (mem_of_mem_erase hj)).1 ha5
            have hsplit := sum_erase_add B (fun j => pairCost A (fiber (L3 S) c j)) hi
            rw [card_erase_of_mem hi] at hrest
            simp [ha5] at hsum
            omega
        omega
      by_cases ha6 : A.card = 6
      · have := hLB 8 (fun i hi => (hcost i hi).2.2.1 ha6)
        simp [ha6] at this
        omega
      by_cases ha7 : A.card = 7
      · have := hLB 12 (fun i hi => (hcost i hi).2.2.2.1 ha7)
        simp [ha7] at this
        omega
      by_cases ha8 : A.card = 8
      · have hB3 := hLB 18 (fun i hi => ((hcost i hi).2.2.2.2.1 ha8).1)
        simp [ha8] at hB3
        by_cases h11 : 11 ≤ C.card
        · omega
        · have hB2 : B.card ≤ 2 := by
            by_contra hh
            have hm := pair_surplus hc1 B (fun i hi => ((hcost i hi).2.2.2.2.1 ha8).2.1)
            have hq := quad_cost B 1 (fun i hi => ((hcost i hi).2.2.2.2.1 ha8).2.2)
            have := hq2 (by omega)
            omega
          omega
      by_cases ha9 : A.card = 9
      · have := quad_cost B 2 (fun i hi => (hcost i hi).2.2.2.2.2.1 ha9)
        omega
      have hB0 : B.card = 0 := by
        by_contra hn
        obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < B.card)
        have := (hcost i hi).2.2.2.2.2.2
        omega
      omega
    omega
  obtain ⟨f, hfinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective avail).mp hhall
  let c' : Block → Fin 12 := fun b =>
    if b ∈ M then c b else
    if he : ∃ w : {w // w ∈ N}, ({v, w.1} : Block) = b then f he.choose else 0
  have hc'M : ∀ b ∈ M, c' b = c b := by
    intro b hb
    simp [c', hb]
  have hc'edge (w : {w // w ∈ N}) : c' ({v, w.1} : Block) = f w := by
    have he : ∃ z : {w // w ∈ N}, ({v, z.1} : Block) = {v, w.1} := ⟨w, rfl⟩
    have heq : he.choose = w := Subtype.ext
      (pair_endpoint (mem_filter.mp he.choose.2).2.1 he.choose_spec)
    dsimp only [c']
    rw [if_neg (hnot w), dif_pos he, heq]
  have hc_cross (a : Block) (ha : a ∈ M) (w : {w // w ∈ N})
      (hint : (a ∩ ({v, w.1} : Block)).Nonempty) : c a ≠ f w := by
    obtain ⟨x, hx⟩ := hint
    rw [mem_inter, mem_insert, mem_singleton] at hx
    have hw := mem_sdiff.mp (hf w)
    intro heq
    rcases hx.2 with rfl | rfl
    · exact (mem_sdiff.mp hw.1).2 (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hx.1⟩, heq⟩)
    · exact hw.2 (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hx.1⟩, heq⟩)
  refine ⟨c', ?_, hc'M⟩
  intro a ha b hb hab hint
  by_cases haM : a ∈ M <;> by_cases hbM : b ∈ M
  · rw [hc'M a haM, hc'M b hbM]
    exact hc a haM b hbM hab hint
  · obtain ⟨w, rfl⟩ := hrepr b ((mem_union.mp hb).resolve_left hbM) hbM
    rw [hc'M a haM, hc'edge w]
    exact hc_cross a haM w hint
  · obtain ⟨w, rfl⟩ := hrepr a ((mem_union.mp ha).resolve_left haM) haM
    rw [hc'edge w, hc'M b hbM]
    exact (hc_cross b hbM w (by rwa [inter_comm])).symm
  · obtain ⟨w, rfl⟩ := hrepr a ((mem_union.mp ha).resolve_left haM) haM
    obtain ⟨z, rfl⟩ := hrepr b ((mem_union.mp hb).resolve_left hbM) hbM
    rw [hc'edge w, hc'edge z]
    exact fun h => hab (congrArg (fun x : {w // w ∈ N} => ({v, x.1} : Block)) (hfinj h))

private lemma close {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (he : 13 ≤ (E2 L).card) (hh : (highPoints S).card = 2)
    (hm : 13 ≤ (L3 S).card) : False := by
  have hs : ∀ b ∈ S, 2 ≤ b.card := fun b hb => Frame.size h b ((CriticalCore.sub hc) hb)
  have h4 : ∀ b ∈ S, b.card ≤ 4 := fun b hb => Frame.size_le h b ((CriticalCore.sub hc) hb)
  have hl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hab => Frame.linear h a ((CriticalCore.sub hc) ha) b ((CriticalCore.sub hc) hb) hab
  have hM := card_le_card (filter_subset_filter (fun b : Block => 3 ≤ b.card) (CriticalCore.sub hc))
  change (L3 S).card ≤ (L3 L).card at hM
  have hQ : (quads (L3 S)).card ≤ (quads L).card :=
    card_le_card (filter_subset_filter _ ((filter_subset _ _).trans (CriticalCore.sub hc)))
  have hcount := counts h
  change (E2 L).card + (L3 L).card = L.card ∧
    L.card + 2 * (L3 L).card + 3 * (quads L).card = 66 ∧
    2 * volume L + (quads L).card = 3 * L.card + 66 at hcount
  obtain ⟨hcnt, hpairs, _⟩ := hcount
  have hQpos : 1 ≤ (quads L).card := by
    obtain ⟨b, hb, hb4⟩ := Frame.has_four h
    exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hb4⟩⟩
  have hm16 : (L3 S).card ≤ 16 := by omega
  have hq4 : (quads (L3 S)).card ≤ 4 := by omega
  have hq2 (hm15 : 15 ≤ (L3 S).card) : (quads (L3 S)).card ≤ 2 := by omega
  have hnc (v : Fin 12) : (neighbors S v).card = deg (E2 S) v := g2_nbr_card_eq_deg v
  have hlow (v : Fin 12) (hv : v ∉ highPoints S) : deg S v ≤ 6 := by
    have hv7 : deg S v ≤ 7 := by
      by_contra hh'
      exact hv (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    by_contra h6
    have hsub : neighbors S v ⊆ highPoints S :=
      fun w hw => CriticalCore.neighbor_of_seven hc v w hw (by omega)
    have hle := card_le_card hsub
    rw [hnc, hh] at hle
    have := CriticalCore.two_degree_lower hc v
    omega
  have hvol : volume S ≤ 80 := by
    have hsum : ∑ v ∈ highPoints S, deg S v +
        ∑ v ∈ univ \ highPoints S, deg S v = volume S := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
      exact (E19Wave5.sum_card_eq_sum_deg S).symm
    have hhi : ∑ v ∈ highPoints S, deg S v ≤ 20 := by
      calc
        _ ≤ ∑ _v ∈ highPoints S, 10 := sum_le_sum fun v _ => CriticalCore.degree_le hc v
        _ = _ := by simp [hh]
    have hlo : ∑ v ∈ univ \ highPoints S, deg S v ≤ 60 := by
      calc
        _ ≤ ∑ _v ∈ univ \ highPoints S, 6 := sum_le_sum fun v hv => hlow v (mem_sdiff.mp hv).2
        _ = _ := by simp [card_sdiff_of_subset (subset_univ (highPoints S)), hh]
    omega
  have h9 (v : Fin 12) (hv : v ∈ highPoints S) : 9 ≤ deg S v := by
    have hv8 : 8 ≤ deg S v := (mem_filter.mp hv).2
    by_contra hlt
    have hsub : neighbors S v ⊆ highPoints S := by
      intro w hw
      by_contra hn
      have := hlow w hn
      have := (CriticalCore.neighbor_of_eight hc v w hw).1 (by omega) (by omega)
      omega
    have hle := card_le_card hsub
    rw [hnc, hh] at hle
    have := CriticalCore.two_degree_lower hc v
    omega
  obtain ⟨u, v, huv, hH⟩ := card_eq_two.mp hh
  have hu9 := h9 u (hH.symm ▸ mem_insert_self u {v})
  have hv9 := h9 v (hH.symm ▸ mem_insert_of_mem (mem_singleton_self v))
  have hS : S = (L3 S ∪ inc (E2 S) u) ∪ inc (E2 S) v := by
    ext b
    simp only [mem_union, L3, E2, inc, mem_filter]
    constructor
    · intro hb
      by_cases h3 : 3 ≤ b.card
      · exact Or.inl (Or.inl ⟨hb, h3⟩)
      · have h2 : b.card = 2 := by have := hs b hb; omega
        obtain ⟨w, hw, hwb⟩ := CriticalCore.vertex_cover hc b (mem_filter.mpr ⟨hb, h2⟩)
        rw [hH, mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Or.inl (Or.inr ⟨⟨hb, h2⟩, hwb⟩)
        · exact Or.inr ⟨⟨hb, h2⟩, hwb⟩
    · rintro ((⟨hb, _⟩ | ⟨⟨hb, _⟩, _⟩) | ⟨⟨hb, _⟩, _⟩) <;> exact hb
  obtain ⟨c, hcp, hc2, hc1⟩ := pairing (L3 S) (by omega) (fun b hb => (mem_filter.mp hb).2)
    (fun a ha b hb hab => hl a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
  obtain ⟨c₁, hc₁p, hc₁eq⟩ := extend_star huv.symm hs hl h4 hu9 (CriticalCore.degree_le hc u)
    hm16 hq4 hq2 ∅ (Or.inl rfl) c (by simpa using hcp) hc1 hc2
  have hfib (i : Fin 12) : fiber (L3 S) c₁ i = fiber (L3 S) c i := by
    ext b
    simp only [fiber, mem_filter]
    exact and_congr_right fun hb => by rw [hc₁eq b (mem_union_left _ hb)]
  obtain ⟨c₂, hc₂p, _⟩ := extend_star huv hs hl h4 hv9 (CriticalCore.degree_le hc v)
    hm16 hq4 hq2 (inc (E2 S) u) (Or.inr rfl) c₁
    (by simpa using hc₁p) (fun i => hfib i ▸ hc1 i) (fun i => hfib i ▸ hc2 i)
  exact CriticalCore.uncolorable hc ⟨c₂, hS.symm ▸ hc₂p⟩

end E19TwoStarClosure

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro L S h hc he hh hm _
  exact E19TwoStarClosure.close h hc he hh hm
