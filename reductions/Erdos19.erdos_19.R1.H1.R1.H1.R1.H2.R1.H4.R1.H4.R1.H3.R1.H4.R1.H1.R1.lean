import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

/-! Reduction for unique degree-1 saturated packings: `10 ≤ |T|` and `|R| ≤ 4` vs `5 ≤ |R|`. -/

open Finset
open scoped Classical

open private d Packing Packing.size Packing.linear
  Packing.full Packing.lower Packing.upper Packing.noFive
  Packing.paired complete pair_degree_eq
  Ready SaturatedRecovery from
  OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

namespace E19H4H3H4H1R1

open E19NineStar

private abbrev V := Fin 12
private abbrev B := Finset V
private abbrev S := Finset B

private lemma deg_le_five {T : S} (hT : Packing T) (v : V) : d T v ≤ 5 := by
  have hdisj : (T.filter fun e => v ∈ e : Set B).PairwiseDisjoint (fun e => e.erase v) := by
    intro a ha b hb hne
    change Disjoint (a.erase v) (b.erase v)
    rw [Finset.disjoint_left]
    intro w hwa hwb
    have ha' := Finset.mem_coe.mp ha
    have hb' := Finset.mem_coe.mp hb
    have hwa' := mem_erase.mp hwa
    have hwb' := mem_erase.mp hwb
    have hsub : ({v, w} : B) ⊆ a ∩ b := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp ha').2, (mem_filter.mp hb').2⟩
      · exact mem_inter.mpr ⟨hwa'.2, hwb'.2⟩
    have h2 : 2 ≤ (a ∩ b).card := (card_pair hwa'.1.symm) ▸ card_le_card hsub
    have h1 := Packing.linear hT a (mem_filter.mp ha').1 b (mem_filter.mp hb').1 hne
    omega
  have hsub : ((T.filter fun e => v ∈ e).biUnion fun e => e.erase v) ⊆ univ.erase v := by
    intro w hw
    obtain ⟨e, _, hwe⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwe).1, mem_univ _⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hdisj, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hcard
  have h2 : ∑ e ∈ T.filter (fun e => v ∈ e), (e.erase v).card = 2 * d T v := by
    rw [sum_congr rfl (g := fun _ => 2) (fun e he => by
      rw [card_erase_of_mem (mem_filter.mp he).2, Packing.size hT e (mem_filter.mp he).1])]
    rw [sum_const, smul_eq_mul, Nat.mul_comm]
  omega

private lemma excess_eq {T : S} (hT : Packing T) {x : V} (hx : d T x = 1)
    (hu : ∀ y, d T y = 1 → y = x) :
    (∑ v : V, (d T v - 2)) + 23 = 3 * T.card := by
  have hd (v : V) : (d T v - 2) + (if v = x then 1 else 2) = d T v := by
    have h1 : 1 ≤ d T v := Packing.full hT v
    by_cases hv : v = x
    · subst v; simp [hx]
    · simp only [if_neg hv]
      have hne : d T v ≠ 1 := fun he => hv (hu v he)
      omega
  have hsum : (∑ y : V, (if y = x then 1 else 2)) = 23 := by
    rw [← add_sum_erase univ _ (mem_univ x), if_pos rfl]
    have hrest : (∑ y ∈ (univ : Finset V).erase x, (if y = x then 1 else 2)) = 22 := by
      rw [sum_congr rfl (g := fun _ => 2) (fun y hy => if_neg (mem_erase.mp hy).1)]
      simp [card_erase_of_mem (mem_univ x)]
    rw [hrest]
  have ha := E19H4R1Analytic.sum_deg_eq_three_mul T (Packing.size hT)
  rw [← hsum, ← sum_add_distrib, sum_congr rfl (fun v _ => hd v)]
  exact ha

private lemma card_ge_nine {T : S} (hT : Packing T) {x : V} (hx : d T x = 1)
    (hu : ∀ y, d T y = 1 → y = x) : 9 ≤ T.card := by
  by_contra! h9
  have he := excess_eq hT hx hu
  have he1 : (∑ v : V, (d T v - 2)) ≤ 1 := by omega
  have hcol := E19H4R1Analytic.exists_coloring_of_degen T 5 (by
    intro H hHT hH
    obtain ⟨b, hb⟩ := hH
    refine ⟨b, hb, ?_⟩
    have hs := Packing.size hT b (hHT hb)
    have hsum : (∑ v ∈ b, (d T v - 1)) ≤ 4 := by
      have hle := sum_le_sum_of_subset (f := fun v => d T v - 2) (subset_univ b)
      have h1 (v : V) : d T v - 1 ≤ (d T v - 2) + 1 := by omega
      calc
        _ ≤ ∑ v ∈ b, ((d T v - 2) + 1) := sum_le_sum fun v _ => h1 v
        _ = (∑ v ∈ b, (d T v - 2)) + 3 := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hs]
        _ ≤ 4 := Nat.add_le_add_right (hle.trans he1) 3
    calc
      _ ≤ {a ∈ T.erase b | (b ∩ a).Nonempty}.card :=
        card_le_card (filter_subset_filter _ (erase_subset_erase b hHT))
      _ < 5 := by
        rw [E19H4R1Analytic.block_inter_deg_eq (Packing.linear hT) (hHT hb)]
        exact Nat.lt_succ_of_le hsum)
  exact Packing.noFive hT hcol

private lemma extend_five_coloring {T S0 : S} (hT : Packing T) (hS0 : S0 ⊆ T)
    (hlow : ∀ b ∈ T \ S0, (∑ v ∈ b, (d T v - 1)) ≤ 4)
    (hcolS0 : ∃ c : S0 → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : T → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hgen : ∀ K : S, S0 ⊆ K → K ⊆ T →
      ∃ c : K → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
    intro K
    induction hn : (K \ S0).card using Nat.strong_induction_on generalizing K with
    | _ n ih =>
      intro hSK hKT
      by_cases h0 : (K \ S0).card = 0
      · have heq : K = S0 := subset_antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)) hSK
        subst heq; exact hcolS0
      · obtain ⟨b, hb⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
        have hbK : b ∈ K := (mem_sdiff.mp hb).1
        have hbnotS : b ∉ S0 := (mem_sdiff.mp hb).2
        have hbT : b ∈ T \ S0 := mem_sdiff.mpr ⟨hKT hbK, hbnotS⟩
        let K' := K.erase b
        have hSK' : S0 ⊆ K' := fun a ha => mem_erase.mpr ⟨fun h => hbnotS (h ▸ ha), hSK ha⟩
        have hK'T : K' ⊆ T := (erase_subset b K).trans hKT
        have hdiff : K' \ S0 = (K \ S0).erase b := by
          ext a; simp only [K', mem_sdiff, mem_erase]; tauto
        have hlt : (K' \ S0).card < n := by
          rw [← hn, hdiff, card_erase_of_mem hb]; omega
        obtain ⟨c', hc'⟩ := ih (K' \ S0).card hlt K' rfl hSK' hK'T
        let nbrs := K'.filter fun a => (b ∩ a).Nonempty
        have hnbrs_le : nbrs.card ≤ 4 := by
          have hsub : nbrs ⊆ (T.erase b).filter fun a => (b ∩ a).Nonempty :=
            filter_subset_filter _ (erase_subset_erase b hKT)
          calc nbrs.card
              ≤ ((T.erase b).filter fun a => (b ∩ a).Nonempty).card := card_le_card hsub
            _ = ∑ v ∈ b, (d T v - 1) := E19H4R1Analytic.block_inter_deg_eq (Packing.linear hT) (hKT hbK)
            _ ≤ 4 := hlow b hbT
        let used : Finset (Fin 5) := (K'.attach.filter fun a => (b ∩ a.1).Nonempty).image c'
        have hused_card : used.card ≤ 4 := by
          calc used.card
              ≤ (K'.attach.filter fun a => (b ∩ a.1).Nonempty).card := card_image_le
            _ = nbrs.card := by
                refine card_bij (fun a _ => a.1) (fun a ha => mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩)
                  (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩,
                    mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp ha).2⟩, rfl⟩)
            _ ≤ 4 := hnbrs_le
        have hfree : (univ \ used).Nonempty := by
          rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
        obtain ⟨col, hcol⟩ := hfree
        have hcol_not : col ∉ used := (mem_sdiff.mp hcol).2
        refine ⟨fun a => if h : a.1 = b then col else c' ⟨a.1, mem_erase.mpr ⟨h, a.2⟩⟩, ?_⟩
        intro A B hAB hint
        by_cases hA : A.1 = b <;> by_cases hB : B.1 = b
        · exact absurd (Subtype.ext (hA.trans hB.symm)) hAB
        · simp only [dif_pos hA, dif_neg hB]
          intro heq
          apply hcol_not
          refine mem_image.mpr ⟨⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩, ?_, heq.symm⟩
          exact mem_filter.mpr ⟨mem_attach _ _, hA ▸ hint⟩
        · simp only [dif_neg hA, dif_pos hB]
          intro heq
          apply hcol_not
          refine mem_image.mpr ⟨⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩, ?_, heq⟩
          rw [inter_comm] at hint
          exact mem_filter.mpr ⟨mem_attach _ _, hB ▸ hint⟩
        · simp only [dif_neg hA, dif_neg hB]
          exact hc' ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩
            (fun h => hAB (Subtype.ext (by simpa using congrArg Subtype.val h))) hint
  exact hgen T hS0 Subset.rfl

private lemma five_col_of_card_le_five {S0 : S} (h5 : S0.card ≤ 5) :
    ∃ c : S0 → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have heq : Fintype.card S0 ≤ Fintype.card (Fin 5) := by simpa using h5
  obtain ⟨f, hf⟩ := Function.Embedding.nonempty_of_card_le heq
  exact ⟨f, fun A B hAB _ h => hAB (hf h)⟩

private lemma card_triples_in_five_le_two {K : S} {U : B}
    (h3 : ∀ a ∈ K, a.card = 3)
    (hlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    (hsub : ∀ a ∈ K, a ⊆ U) (hU : U.card ≤ 5) : K.card ≤ 2 := by
  by_contra! hgt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
      ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < K.card)
    have hK1 : 2 ≤ (K.erase a).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (K.erase a).card)
    have hK2 : 1 ≤ ((K.erase a).erase b).card := by rw [card_erase_of_mem hb]; omega
    obtain ⟨c, hc⟩ := card_pos.mp hK2
    exact ⟨a, ha, b, (mem_erase.mp hb).2, c, (mem_erase.mp (mem_erase.mp hc).2).2,
      (mem_erase.mp hb).1.symm, (mem_erase.mp (mem_erase.mp hc).2).1.symm, (mem_erase.mp hc).1.symm⟩
  have ha3 := h3 a ha; have hb3 := h3 b hb; have hc3 := h3 c hc
  have hab1 := hlin a ha b hb hab
  have hac1 := hlin a ha c hc hac
  have hbc1 := hlin b hb c hc hbc
  have hun : (a ∪ b).card + (a ∩ b).card = a.card + b.card := card_union_add_card_inter a b
  have hub5 : (a ∪ b).card ≤ 5 := (card_le_card (union_subset (hsub a ha) (hsub b hb))).trans hU
  have hab_eq1 : (a ∩ b).card = 1 := by omega
  have hub_eq5 : (a ∪ b).card = 5 := by omega
  have hU_eq : a ∪ b = U := eq_of_subset_of_card_le (union_subset (hsub a ha) (hsub b hb)) (by omega)
  have hc_sub : c ⊆ a ∪ b := hU_eq.symm ▸ hsub c hc
  have hpart : c ⊆ (c ∩ a) ∪ (c ∩ b) := by
    intro v hv
    rcases mem_union.mp (hc_sub hv) with hva | hvb
    · exact mem_union_left _ (mem_inter.mpr ⟨hv, hva⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hv, hvb⟩)
  have hle := (card_le_card hpart).trans (card_union_le _ _)
  rw [inter_comm c a, inter_comm c b] at hle
  omega

private lemma match_le3_fin4 {α : Type*} [DecidableEq α] {B' : Finset α}
    (hB3 : B'.card ≤ 3) (avail : α → Finset (Fin 4))
    (h2 : ∀ b ∈ B', 2 ≤ (avail b).card)
    (hno3 : ∀ s : Finset (Fin 4), s.card = 2 → ¬ (B'.card = 3 ∧ ∀ b ∈ B', avail b = s)) :
    ∃ g : B' → Fin 4, Function.Injective g ∧ ∀ b : B', g b ∈ avail b.1 := by
  by_cases h0 : B'.card = 0
  · refine ⟨fun b => (notMem_empty b.1 (card_eq_zero.mp h0 ▸ b.2)).elim, ?_, ?_⟩
    · intro a; exact (notMem_empty a.1 (card_eq_zero.mp h0 ▸ a.2)).elim
    · intro a; exact (notMem_empty a.1 (card_eq_zero.mp h0 ▸ a.2)).elim
  by_cases h1 : B'.card = 1
  · obtain ⟨b1, hb1⟩ := card_eq_one.mp h1
    have hpos1 : 0 < (avail b1).card := by have := h2 b1 (hb1 ▸ mem_singleton_self _); omega
    obtain ⟨c1, hc1⟩ := card_pos.mp hpos1
    refine ⟨fun _ => c1, fun a b _ => Subtype.ext (by
      have ha : a.1 = b1 := mem_singleton.mp (hb1 ▸ a.2)
      have hb : b.1 = b1 := mem_singleton.mp (hb1 ▸ b.2)
      exact ha.trans hb.symm), fun a => by
      have ha : a.1 = b1 := mem_singleton.mp (hb1 ▸ a.2); rwa [ha]⟩
  by_cases h2c : B'.card = 2
  · obtain ⟨b1, b2, hne, hBeq⟩ := card_eq_two.mp h2c
    have hm1 : b1 ∈ B' := hBeq ▸ mem_insert_self _ _
    have hm2 : b2 ∈ B' := hBeq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hpos1 : 0 < (avail b1).card := by have := h2 b1 hm1; omega
    obtain ⟨c1, hc1⟩ := card_pos.mp hpos1
    have hpos2 : 0 < ((avail b2).erase c1).card := by
      have := h2 b2 hm2
      by_cases hm : c1 ∈ avail b2
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    obtain ⟨c2, hc2⟩ := card_pos.mp hpos2
    have hc2ne : c2 ≠ c1 := (mem_erase.mp hc2).1
    have hc2m : c2 ∈ avail b2 := (mem_erase.mp hc2).2
    refine ⟨fun a => if a.1 = b1 then c1 else c2, ?_, ?_⟩
    · intro a b heq
      have ha : a.1 = b1 ∨ a.1 = b2 := by simpa [hBeq] using a.2
      have hb : b.1 = b1 ∨ b.1 = b2 := by simpa [hBeq] using b.2
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Subtype.ext (ha.trans hb.symm)
      · simp only [ha, hb, ↓reduceIte, if_neg hne.symm] at heq; exact absurd heq.symm hc2ne
      · simp only [ha, hb, ↓reduceIte, if_neg hne.symm] at heq; exact absurd heq hc2ne
      · exact Subtype.ext (ha.trans hb.symm)
    · intro a
      have ha : a.1 = b1 ∨ a.1 = b2 := by simpa [hBeq] using a.2
      rcases ha with ha | ha
      · simp only [ha, ↓reduceIte]; exact hc1
      · simp only [ha, if_neg hne.symm]; exact hc2m
  · have h3c : B'.card = 3 := by omega
    obtain ⟨b1, b2, b3, h12, h13, h23, hBeq⟩ := card_eq_three.mp h3c
    have hm1 : b1 ∈ B' := hBeq ▸ by simp
    have hm2 : b2 ∈ B' := hBeq ▸ by simp
    have hm3 : b3 ∈ B' := hBeq ▸ by simp
    suffices h : ∃ c1 c2 c3 : Fin 4, c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 ∧
        c1 ∈ avail b1 ∧ c2 ∈ avail b2 ∧ c3 ∈ avail b3 by
      obtain ⟨c1, c2, c3, h12c, h13c, h23c, ha1, ha2, ha3⟩ := h
      refine ⟨fun a => if a.1 = b1 then c1 else if a.1 = b2 then c2 else c3, ?_, ?_⟩
      · intro a b heq
        have ha : a.1 = b1 ∨ a.1 = b2 ∨ a.1 = b3 := by simpa [hBeq] using a.2
        have hb : b.1 = b1 ∨ b.1 = b2 ∨ b.1 = b3 := by simpa [hBeq] using b.2
        rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
        · exact Subtype.ext (ha.trans hb.symm)
        · simp [ha, hb, h12.symm] at heq; exact absurd heq h12c
        · simp [ha, hb, h13.symm, h23.symm] at heq; exact absurd heq h13c
        · simp [ha, hb, h12.symm] at heq; exact absurd heq.symm h12c
        · exact Subtype.ext (ha.trans hb.symm)
        · simp [ha, hb, h12.symm, h13.symm, h23.symm] at heq; exact absurd heq h23c
        · simp [ha, hb, h13.symm, h23.symm] at heq; exact absurd heq.symm h13c
        · simp [ha, hb, h12.symm, h13.symm, h23.symm] at heq; exact absurd heq.symm h23c
        · exact Subtype.ext (ha.trans hb.symm)
      · intro a
        have ha : a.1 = b1 ∨ a.1 = b2 ∨ a.1 = b3 := by simpa [hBeq] using a.2
        rcases ha with ha | ha | ha
        · simp [ha, ha1]
        · simp [ha, h12.symm, ha2]
        · simp [ha, h13.symm, h23.symm, ha3]
    by_contra hno
    push Not at hno
    have hsub3 : ∀ c1 ∈ avail b1, ∀ c2 ∈ avail b2, c1 ≠ c2 → avail b3 ⊆ {c1, c2} := by
      intro c1 hc1 c2 hc2 hne c3 hc3
      by_contra hnot
      simp only [mem_insert, mem_singleton, not_or] at hnot
      exact hno c1 c2 c3 hne (Ne.symm hnot.1) (Ne.symm hnot.2) hc1 hc2 hc3
    have hpos1 : 0 < (avail b1).card := by have := h2 b1 hm1; omega
    obtain ⟨c1, hc1⟩ := card_pos.mp hpos1
    have hpos2 : 0 < ((avail b2).erase c1).card := by
      have := h2 b2 hm2
      by_cases hm : c1 ∈ avail b2
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    obtain ⟨c2, hc2e⟩ := card_pos.mp hpos2
    have hc2 : c2 ∈ avail b2 := (mem_erase.mp hc2e).2
    have hc12 : c1 ≠ c2 := (mem_erase.mp hc2e).1.symm
    have h3eq : avail b3 = {c1, c2} :=
      eq_of_subset_of_card_le (hsub3 c1 hc1 c2 hc2 hc12) (by rw [card_pair hc12]; exact h2 b3 hm3)
    have h1sub : avail b1 ⊆ {c1, c2} := by
      intro x hx
      by_contra hnot
      simp only [mem_insert, mem_singleton, not_or] at hnot
      have hsub' := hsub3 x hx c2 hc2 hnot.2
      rw [h3eq] at hsub'
      have : c1 ∈ ({x, c2} : Finset (Fin 4)) := hsub' (mem_insert_self _ _)
      simp only [mem_insert, mem_singleton] at this
      exact this.elim (fun h => hnot.1 h.symm) hc12
    have h2sub : avail b2 ⊆ {c1, c2} := by
      intro x hx
      by_contra hnot
      simp only [mem_insert, mem_singleton, not_or] at hnot
      have hsub' := hsub3 c1 hc1 x hx (Ne.symm hnot.1)
      rw [h3eq] at hsub'
      have : c2 ∈ ({c1, x} : Finset (Fin 4)) := hsub' (mem_insert_of_mem (mem_singleton_self _))
      simp only [mem_insert, mem_singleton] at this
      exact this.elim hc12.symm (fun h => hnot.2 h.symm)
    have h1eq : avail b1 = {c1, c2} :=
      eq_of_subset_of_card_le h1sub (by rw [card_pair hc12]; exact h2 b1 hm1)
    have h2eq : avail b2 = {c1, c2} :=
      eq_of_subset_of_card_le h2sub (by rw [card_pair hc12]; exact h2 b2 hm2)
    exact hno3 {c1, c2} (card_pair hc12) ⟨h3c, fun b hb => by
      have : b = b1 ∨ b = b2 ∨ b = b3 := by simpa [hBeq] using hb
      rcases this with rfl | rfl | rfl; exact h1eq; exact h2eq; exact h3eq⟩

private lemma col_AB_22 {T A' B' : S} (hT : Packing T) {v1 v2 : V}
    (hA'T : A' ⊆ T) (hB'T : B' ⊆ T)
    (hA'p : ∀ a ∈ A', v1 ∈ a ∧ v2 ∉ a) (hB'p : ∀ b ∈ B', v2 ∈ b ∧ v1 ∉ b)
    (hA'4 : A'.card ≤ 4) (hB'3 : B'.card ≤ 3) :
    ∃ c : ↑(A' ∪ B') → Fin 4, ∀ X Y, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c X ≠ c Y := by
  have hA'emb : ∃ fA : A' → Fin 4, Function.Injective fA := by
    have : Fintype.card A' ≤ Fintype.card (Fin 4) := by simpa using hA'4
    obtain ⟨f, hf⟩ := Function.Embedding.nonempty_of_card_le this
    exact ⟨f, hf⟩
  obtain ⟨fA, hfA⟩ := hA'emb
  let hitA (b : B) : Finset (Fin 4) :=
    (A'.attach.filter fun a => (b ∩ a.1).Nonempty).image fA
  let avail (b : B) : Finset (Fin 4) := univ \ hitA b
  have hhit_le2 : ∀ b ∈ B', (hitA b).card ≤ 2 := by
    intro b hb
    have hbT := hB'T hb
    have hbv2 := (hB'p b hb).1
    have hbv1 := (hB'p b hb).2
    have hdisjA : (A'.filter fun a => (b ∩ a).Nonempty : Set B).PairwiseDisjoint (fun a => b ∩ a) := by
      intro a1 ha1 a2 ha2 hne
      change Disjoint (b ∩ a1) (b ∩ a2)
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have ha1' := (mem_filter.mp (Finset.mem_coe.mp ha1)).1
      have ha2' := (mem_filter.mp (Finset.mem_coe.mp ha2)).1
      have hwv1 : w ≠ v1 := fun h => hbv1 (h ▸ (mem_inter.mp hw1).1)
      have hsub : ({v1, w} : B) ⊆ a1 ∩ a2 := fun u hu => by
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_inter.mpr ⟨(hA'p a1 ha1').1, (hA'p a2 ha2').1⟩
        · exact mem_inter.mpr ⟨(mem_inter.mp hw1).2, (mem_inter.mp hw2).2⟩
      have hle := Packing.linear hT a1 (hA'T ha1') a2 (hA'T ha2') hne
      have h2' : 2 ≤ (a1 ∩ a2).card := (card_pair hwv1.symm) ▸ card_le_card hsub
      omega
    have hsub_er : ((A'.filter fun a => (b ∩ a).Nonempty).biUnion fun a => b ∩ a) ⊆ b.erase v2 := by
      intro w hw
      obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hw
      have hw2 : w ≠ v2 := fun h => (hA'p a (mem_filter.mp ha).1).2 (h ▸ (mem_inter.mp hwa).2)
      exact mem_erase.mpr ⟨hw2, (mem_inter.mp hwa).1⟩
    have hcard_er : (A'.filter fun a => (b ∩ a).Nonempty).card ≤ 2 := by
      have hle := card_le_card hsub_er
      rw [card_biUnion hdisjA, card_erase_of_mem hbv2, Packing.size hT b hbT] at hle
      have hge : (A'.filter fun a => (b ∩ a).Nonempty).card ≤
          ∑ a ∈ A'.filter fun a => (b ∩ a).Nonempty, (b ∩ a).card := by
        calc (A'.filter fun a => (b ∩ a).Nonempty).card
            = ∑ _a ∈ A'.filter fun a => (b ∩ a).Nonempty, 1 := by simp
          _ ≤ _ := sum_le_sum fun a ha => card_pos.mpr (mem_filter.mp ha).2
      omega
    calc (hitA b).card
        ≤ (A'.attach.filter fun a => (b ∩ a.1).Nonempty).card := card_image_le
      _ = (A'.filter fun a => (b ∩ a).Nonempty).card := by
          refine card_bij (fun a _ => a.1) (fun a ha => mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩,
              mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp ha).2⟩, rfl⟩)
      _ ≤ 2 := hcard_er
  have hav2 : ∀ b ∈ B', 2 ≤ (avail b).card := fun b hb => by
    dsimp only [avail]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := hhit_le2 b hb; omega
  have hno3 : ∀ s : Finset (Fin 4), s.card = 2 → ¬ (B'.card = 3 ∧ ∀ b ∈ B', avail b = s) := by
    intro s hs ⟨hB'eq3, hall⟩
    have hcomp : (univ \ s).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hs]
    obtain ⟨c1, c2, hc12, hceq⟩ := card_eq_two.mp hcomp
    obtain ⟨b1, hb1⟩ := card_pos.mp (by omega : 0 < B'.card)
    have hhit_eq : ∀ b ∈ B', hitA b = {c1, c2} := fun b hb => by
      have ha := hall b hb
      dsimp only [avail] at ha
      have h1 : hitA b = univ \ (univ \ hitA b) := by ext c; simp
      rw [h1, ha, hceq]
    obtain ⟨a1, ha1, hfa1⟩ := mem_image.mp ((hhit_eq b1 hb1) ▸ mem_insert_self c1 {c2})
    obtain ⟨a2, ha2, hfa2⟩ := mem_image.mp ((hhit_eq b1 hb1) ▸ mem_insert_of_mem (mem_singleton_self c2))
    have ha12 : a1 ≠ a2 := fun h => hc12 (hfa1.symm.trans (h ▸ hfa2))
    have hdisjB : (B' : Set B).PairwiseDisjoint (fun b => b.erase v2) := by
      intro x hx y hy hxy
      change Disjoint (x.erase v2) (y.erase v2)
      rw [Finset.disjoint_left]; intro w hwx hwy
      have hx' := Finset.mem_coe.mp hx; have hy' := Finset.mem_coe.mp hy
      have hsub : ({v2, w} : B) ⊆ x ∩ y := fun u hu => by
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_inter.mpr ⟨(hB'p x hx').1, (hB'p y hy').1⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hwx).2, (mem_erase.mp hwy).2⟩
      have hle := Packing.linear hT x (hB'T hx') y (hB'T hy') hxy
      have h2' : 2 ≤ (x ∩ y).card := (card_pair (mem_erase.mp hwx).1.symm) ▸ card_le_card hsub
      omega
    have hsub4 : (B'.biUnion fun b => b.erase v2) ⊆ (a1.1.erase v1) ∪ (a2.1.erase v1) := by
      intro w hw
      obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hw
      obtain ⟨a1', ha1', hfa1'⟩ := mem_image.mp ((hhit_eq b hb) ▸ mem_insert_self c1 {c2})
      obtain ⟨a2', ha2', hfa2'⟩ := mem_image.mp ((hhit_eq b hb) ▸ mem_insert_of_mem (mem_singleton_self c2))
      have he1 : a1' = a1 := hfA (hfa1'.trans hfa1.symm)
      have he2 : a2' = a2 := hfA (hfa2'.trans hfa2.symm)
      obtain ⟨u1, hu1⟩ := (mem_filter.mp (he1 ▸ ha1')).2
      obtain ⟨u2, hu2⟩ := (mem_filter.mp (he2 ▸ ha2')).2
      have hu1b := (mem_inter.mp hu1).1; have hu1a := (mem_inter.mp hu1).2
      have hu2b := (mem_inter.mp hu2).1; have hu2a := (mem_inter.mp hu2).2
      have hu1v2 : u1 ≠ v2 := fun h => (hA'p a1.1 a1.2).2 (h ▸ hu1a)
      have hu2v2 : u2 ≠ v2 := fun h => (hA'p a2.1 a2.2).2 (h ▸ hu2a)
      have hu12 : u1 ≠ u2 := fun h => by
        have hsub : ({v1, u1} : B) ⊆ a1.1 ∩ a2.1 := fun q hq => by
          simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact mem_inter.mpr ⟨(hA'p a1.1 a1.2).1, (hA'p a2.1 a2.2).1⟩
          · exact mem_inter.mpr ⟨hu1a, h ▸ hu2a⟩
        have hu1v1 : u1 ≠ v1 := fun h' => (hB'p b hb).2 (h' ▸ hu1b)
        have hle := Packing.linear hT a1.1 (hA'T a1.2) a2.1 (hA'T a2.2) (fun h' => ha12 (Subtype.ext h'))
        have h2' : 2 ≤ (a1.1 ∩ a2.1).card := (card_pair hu1v1.symm) ▸ card_le_card hsub
        omega
      have hbeq : b.erase v2 = {u1, u2} := (eq_of_subset_of_card_le
        (fun q hq => by
          simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact mem_erase.mpr ⟨hu1v2, hu1b⟩
          · exact mem_erase.mpr ⟨hu2v2, hu2b⟩)
        (by rw [card_erase_of_mem (hB'p b hb).1, Packing.size hT b (hB'T hb), card_pair hu12])).symm
      rw [hbeq] at hwb; simp only [mem_insert, mem_singleton] at hwb
      rcases hwb with rfl | rfl
      · exact mem_union_left _ (mem_erase.mpr ⟨fun h' => (hB'p b hb).2 (h' ▸ hu1b), hu1a⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun h' => (hB'p b hb).2 (h' ▸ hu2b), hu2a⟩)
    have hcard6 : (B'.biUnion fun b => b.erase v2).card = 6 := by
      rw [card_biUnion hdisjB, sum_congr rfl (g := fun _ => 2) (fun b hb => by
        rw [card_erase_of_mem (hB'p b hb).1, Packing.size hT b (hB'T hb)])]
      rw [sum_const, smul_eq_mul, hB'eq3]
    have hcard4 : ((a1.1.erase v1) ∪ (a2.1.erase v1)).card ≤ 4 := by
      calc ((a1.1.erase v1) ∪ (a2.1.erase v1)).card
          ≤ (a1.1.erase v1).card + (a2.1.erase v1).card := card_union_le _ _
        _ = 4 := by
          rw [card_erase_of_mem (hA'p a1.1 a1.2).1, Packing.size hT a1.1 (hA'T a1.2),
            card_erase_of_mem (hA'p a2.1 a2.2).1, Packing.size hT a2.1 (hA'T a2.2)]
    have hle := card_le_card hsub4
    omega
  obtain ⟨gB, hgB_inj, hgB_mem⟩ := match_le3_fin4 hB'3 avail hav2 hno3
  refine ⟨fun X => if h : X.1 ∈ A' then fA ⟨X.1, h⟩
      else gB ⟨X.1, (mem_union.mp X.2).resolve_left h⟩, ?_⟩
  intro X Y hXY hint
  by_cases hX : X.1 ∈ A' <;> by_cases hY : Y.1 ∈ A'
  · simp only [dif_pos hX, dif_pos hY]
    exact fun h => hXY (Subtype.ext (by simpa using congrArg Subtype.val (hfA h)))
  · simp only [dif_pos hX, dif_neg hY]
    intro heq
    have hY' : Y.1 ∈ B' := (mem_union.mp Y.2).resolve_left hY
    have hmem := hgB_mem ⟨Y.1, hY'⟩
    dsimp only [avail] at hmem
    apply (mem_sdiff.mp hmem).2
    rw [← heq]
    refine mem_image.mpr ⟨⟨X.1, hX⟩, mem_filter.mpr ⟨mem_attach _ _, ?_⟩, rfl⟩
    rwa [inter_comm]
  · simp only [dif_neg hX, dif_pos hY]
    intro heq
    have hX' : X.1 ∈ B' := (mem_union.mp X.2).resolve_left hX
    have hmem := hgB_mem ⟨X.1, hX'⟩
    dsimp only [avail] at hmem
    apply (mem_sdiff.mp hmem).2
    rw [heq]
    exact mem_image.mpr ⟨⟨Y.1, hY⟩, mem_filter.mpr ⟨mem_attach _ _, hint⟩, rfl⟩
  · simp only [dif_neg hX, dif_neg hY]
    exact fun h => hXY (Subtype.ext (by simpa using congrArg Subtype.val (hgB_inj h)))

private lemma no_nine_1111 {T S0 : S} {H : B} (hT : Packing T) (hT9 : T.card = 9)
    (hS0T : S0 ⊆ T) (hS0_gt5 : 5 < S0.card) (hH4 : H.card = 4)
    (hHdeg : ∀ v : V, v ∈ H ↔ 3 ≤ d T v)
    (hHdeg3 : ∀ v ∈ H, d T v = 3)
    (hS0_inter : ∀ b ∈ S0, 2 ≤ (b ∩ H).card)
    (hlow : ∀ b ∈ T \ S0, (∑ v ∈ b, (d T v - 1)) ≤ 4) : False := by
  have hdisjP : (S0 : Set B).PairwiseDisjoint (fun b => (b ∩ H).powersetCard 2) := by
    intro a ha b hb hne
    change Disjoint ((a ∩ H).powersetCard 2) ((b ∩ H).powersetCard 2)
    rw [Finset.disjoint_left]; intro p hpa hpb
    have ha' := Finset.mem_coe.mp ha; have hb' := Finset.mem_coe.mp hb
    have hp2 := (mem_powersetCard.mp hpa).2
    have hsub : p ⊆ a ∩ b := fun w hw =>
      mem_inter.mpr ⟨(mem_inter.mp ((mem_powersetCard.mp hpa).1 hw)).1,
        (mem_inter.mp ((mem_powersetCard.mp hpb).1 hw)).1⟩
    have hle := Packing.linear hT a (hS0T ha') b (hS0T hb') hne
    have h2' : 2 ≤ (a ∩ b).card := hp2 ▸ card_le_card hsub
    omega
  have hsubP : (S0.biUnion fun b => (b ∩ H).powersetCard 2) ⊆ H.powersetCard 2 := by
    intro p hp
    obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp hpb).1.trans inter_subset_right, (mem_powersetCard.mp hpb).2⟩
  have hsumP : ∑ b ∈ S0, ((b ∩ H).card.choose 2) ≤ 6 := by
    have hle := card_le_card hsubP
    rw [card_biUnion hdisjP, card_powersetCard, hH4] at hle
    simpa only [card_powersetCard, show (4 : ℕ).choose 2 = 6 by decide] using hle
  have hch_ge1 : ∀ b ∈ S0, 1 ≤ (b ∩ H).card.choose 2 := fun b hb => by
    have h2 := hS0_inter b hb
    have h3 : (b ∩ H).card ≤ 3 := (card_le_card inter_subset_left).trans (Packing.size hT b (hS0T hb)).le
    interval_cases (b ∩ H).card <;> decide
  have hS0_eq6 : S0.card = 6 := by
    have h1 : S0.card ≤ ∑ b ∈ S0, ((b ∩ H).card.choose 2) := by
      calc S0.card = ∑ _b ∈ S0, 1 := by simp
        _ ≤ _ := sum_le_sum hch_ge1
    omega
  have hall_eq2 : ∀ b ∈ S0, (b ∩ H).card = 2 := fun b hb => by
    by_contra hne2
    have h2 := hS0_inter b hb
    have h3 : (b ∩ H).card ≤ 3 := (card_le_card inter_subset_left).trans (Packing.size hT b (hS0T hb)).le
    have h3eq : (b ∩ H).card = 3 := by omega
    have hsplit := add_sum_erase S0 (fun a => (a ∩ H).card.choose 2) hb
    have hrest : 5 ≤ ∑ a ∈ S0.erase b, ((a ∩ H).card.choose 2) := by
      calc 5 = (S0.erase b).card := by rw [card_erase_of_mem hb, hS0_eq6]
        _ = ∑ _a ∈ S0.erase b, 1 := by simp
        _ ≤ _ := sum_le_sum fun a ha => hch_ge1 a (mem_erase.mp ha).2
    rw [h3eq] at hsplit; norm_num at hsplit; omega
  have hS0_clique : ∀ a ∈ S0, ∀ b ∈ S0, (a ∩ b).Nonempty := by
    intro a ha b hb
    by_contra hnot
    have hdisj : Disjoint a b := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)
    have hab : a ≠ b := fun h => by
      subst h; have h0 := card_eq_zero.mpr (disjoint_self.mp hdisj)
      have h3 := Packing.size hT a (hS0T ha); omega
    have hrest4 : ((S0.erase a).erase b).card = 4 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, hS0_eq6]
    have hemb : Fintype.card ↑((S0.erase a).erase b) ≤ Fintype.card (Fin 4) := by
      rw [Fintype.card_coe, Fintype.card_fin]; exact hrest4.le
    obtain ⟨f4, hf4⟩ := Function.Embedding.nonempty_of_card_le hemb
    apply Packing.noFive hT
    refine extend_five_coloring hT hS0T hlow ⟨fun X =>
      if h : X.1 = a ∨ X.1 = b then ⟨4, by decide⟩
      else (f4 ⟨X.1, mem_erase.mpr ⟨fun hb' => h (Or.inr hb'), mem_erase.mpr ⟨fun ha' => h (Or.inl ha'), X.2⟩⟩⟩).castSucc, ?_⟩
    intro X Y hXY hint
    by_cases hX : X.1 = a ∨ X.1 = b <;> by_cases hY : Y.1 = a ∨ Y.1 = b
    · exfalso
      rcases hX with hX | hX <;> rcases hY with hY | hY
      · exact hXY (Subtype.ext (hX.trans hY.symm))
      · rw [hX, hY, disjoint_iff_inter_eq_empty.mp hdisj] at hint; exact hint.elim fun _ hv => notMem_empty _ hv
      · rw [hX, hY, inter_comm, disjoint_iff_inter_eq_empty.mp hdisj] at hint; exact hint.elim fun _ hv => notMem_empty _ hv
      · exact hXY (Subtype.ext (hX.trans hY.symm))
    · simp only [dif_pos hX, dif_neg hY]; intro h; have := congrArg Fin.val h; simp at this; omega
    · simp only [dif_neg hX, dif_pos hY]; intro h; have := congrArg Fin.val h; simp at this; omega
    · simp only [dif_neg hX, dif_neg hY]; intro h
      exact absurd (Subtype.ext (by simpa using congrArg Subtype.val (hf4 (Fin.castSucc_inj.mp h)))) hXY
  have hH_full : ∀ v ∈ H, ∀ t ∈ T, v ∈ t → t ∈ S0 := by
    have hsum_S0 : ∑ v ∈ H, d S0 v = 12 := by
      have h1 : ∑ v ∈ H, d S0 v = ∑ b ∈ S0, (b ∩ H).card := by
        calc ∑ v ∈ H, d S0 v
            = ∑ v ∈ H, ∑ b ∈ S0, if v ∈ b then 1 else 0 := by simp [d]
          _ = ∑ b ∈ S0, ∑ v ∈ H, if v ∈ b then 1 else 0 := sum_comm
          _ = ∑ b ∈ S0, (b ∩ H).card := by
              refine sum_congr rfl fun b _ => ?_
              rw [← sum_filter, ← card_eq_sum_ones]; congr 1; ext v; simp [and_comm]
      rw [h1, sum_congr rfl (g := fun _ => 2) hall_eq2, sum_const, smul_eq_mul, hS0_eq6]
    have hsum_T : ∑ v ∈ H, d T v = 12 := by
      rw [sum_congr rfl hHdeg3, sum_const, smul_eq_mul, hH4]
    have hle_v : ∀ v ∈ H, d S0 v ≤ d T v := fun v _ => card_le_card (filter_subset_filter _ hS0T)
    intro v hv t ht hvt
    have heq_v : d S0 v = d T v := by
      by_contra hne
      have hlt : d S0 v < d T v := Nat.lt_of_le_of_ne (hle_v v hv) hne
      have hstrict := sum_lt_sum (fun u hu => hle_v u hu) ⟨v, hv, hlt⟩
      omega
    have hfeq : S0.filter (fun a => v ∈ a) = T.filter (fun a => v ∈ a) :=
      eq_of_subset_of_card_le (filter_subset_filter _ hS0T) heq_v.ge
    exact (mem_filter.mp (hfeq.symm ▸ mem_filter.mpr ⟨ht, hvt⟩)).1
  let P3 : B := (S0.biUnion id) \ H
  have hP3_deg : ∀ w ∈ P3, d S0 w = 2 ∧ d T w = 2 := by
    intro w hw
    have hwU := (mem_sdiff.mp hw).1
    have hwH := (mem_sdiff.mp hw).2
    obtain ⟨b, hbS, hwb⟩ := mem_biUnion.mp hwU
    have hcomp_card : (H \ (b ∩ H)).card = 2 := by
      rw [card_sdiff_of_subset inter_subset_right, hH4, hall_eq2 b hbS]
    have hbi_eq : (S0.biUnion fun a => (a ∩ H).powersetCard 2) = H.powersetCard 2 := by
      refine eq_of_subset_of_card_le hsubP ?_
      rw [card_biUnion hdisjP, card_powersetCard, hH4]
      have : ∑ a ∈ S0, ((a ∩ H).powersetCard 2).card = 6 := by
        rw [sum_congr rfl (g := fun _ => 1) (fun a ha => by rw [card_powersetCard, hall_eq2 a ha]; rfl)]
        rw [sum_const, smul_eq_mul, mul_one, hS0_eq6]
      rw [this]; decide
    have hcm : H \ (b ∩ H) ∈ S0.biUnion fun a => (a ∩ H).powersetCard 2 := by
      rw [hbi_eq]; exact mem_powersetCard.mpr ⟨sdiff_subset, hcomp_card⟩
    obtain ⟨b', hb'S, hb'p⟩ := mem_biUnion.mp hcm
    have hb'H : b' ∩ H = H \ (b ∩ H) :=
      (eq_of_subset_of_card_le (mem_powersetCard.mp hb'p).1 (by rw [hcomp_card, hall_eq2 b' hb'S])).symm
    have hbb' : b ≠ b' := fun h => by
      subst h
      obtain ⟨q, hq⟩ := card_pos.mp (by rw [hall_eq2 b hbS]; omega : 0 < (b ∩ H).card)
      exact (mem_sdiff.mp (hb'H ▸ hq)).2 hq
    obtain ⟨u, hu⟩ := hS0_clique b hbS b' hb'S
    have hub := (mem_inter.mp hu).1; have hub' := (mem_inter.mp hu).2
    have huH : u ∉ H := fun h => (mem_sdiff.mp (hb'H ▸ mem_inter.mpr ⟨hub', h⟩)).2 (mem_inter.mpr ⟨hub, h⟩)
    have hbw1 : (b \ H).card = 1 := by
      have h := card_sdiff_add_card_inter b H
      rw [Packing.size hT b (hS0T hbS), hall_eq2 b hbS] at h; omega
    have huw : u = w := by
      obtain ⟨z, hz⟩ := card_eq_one.mp hbw1
      exact (mem_singleton.mp (hz ▸ mem_sdiff.mpr ⟨hub, huH⟩)).trans
        (mem_singleton.mp (hz ▸ mem_sdiff.mpr ⟨hwb, hwH⟩)).symm
    have hwb' : w ∈ b' := huw ▸ hub'
    have hdS2 : 2 ≤ d S0 w := by
      have hsub : ({b, b'} : S) ⊆ S0.filter fun a => w ∈ a := fun a ha => by
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact mem_filter.mpr ⟨hbS, hwb⟩
        · exact mem_filter.mpr ⟨hb'S, hwb'⟩
      exact (card_pair hbb') ▸ card_le_card hsub
    have hdST : d S0 w ≤ d T w := card_le_card (filter_subset_filter _ hS0T)
    have hdTle2 : d T w ≤ 2 := by
      by_contra! hgt2; exact hwH ((hHdeg w).mpr hgt2)
    omega
  have hP3_card : P3.card = 3 := by
    have hsum : ∑ w ∈ P3, d S0 w = 6 := by
      have h1 : ∑ w ∈ P3, d S0 w = ∑ b ∈ S0, (b \ H).card := by
        calc ∑ w ∈ P3, d S0 w
            = ∑ w ∈ P3, ∑ b ∈ S0, if w ∈ b then 1 else 0 := by simp [d]
          _ = ∑ b ∈ S0, ∑ w ∈ P3, if w ∈ b then 1 else 0 := sum_comm
          _ = ∑ b ∈ S0, (b \ H).card := by
              refine sum_congr rfl fun b hb => ?_
              rw [← sum_filter, ← card_eq_sum_ones]; congr 1
              ext w; simp only [P3, mem_filter, mem_sdiff, mem_biUnion, id]
              exact ⟨fun ⟨⟨_, hwH⟩, hwb⟩ => ⟨hwb, hwH⟩, fun ⟨hwb, hwH⟩ => ⟨⟨⟨b, hb, hwb⟩, hwH⟩, hwb⟩⟩
      rw [h1, sum_congr rfl (g := fun _ => 1) (fun b hb => by
        have h := card_sdiff_add_card_inter b H
        rw [Packing.size hT b (hS0T hb), hall_eq2 b hb] at h; omega)]
      rw [sum_const, smul_eq_mul, mul_one, hS0_eq6]
    rw [sum_congr rfl (g := fun _ => 2) (fun w hw => (hP3_deg w hw).1), sum_const, smul_eq_mul] at hsum
    omega
  have hrem_in5 : ∀ t ∈ T \ S0, t ⊆ univ \ (H ∪ P3) := by
    intro t ht w hwt
    have htT := (mem_sdiff.mp ht).1
    have htnot := (mem_sdiff.mp ht).2
    refine mem_sdiff.mpr ⟨mem_univ _, fun hwHP => ?_⟩
    rcases mem_union.mp hwHP with hwH | hwP
    · exact htnot (hH_full w hwH t htT hwt)
    · have heq := (hP3_deg w hwP).1.trans (hP3_deg w hwP).2.symm
      have hfeq : S0.filter (fun a => w ∈ a) = T.filter (fun a => w ∈ a) :=
        eq_of_subset_of_card_le (filter_subset_filter _ hS0T) heq.ge
      exact htnot (mem_filter.mp (hfeq.symm ▸ mem_filter.mpr ⟨htT, hwt⟩)).1
  have hU5 : (univ \ (H ∪ P3)).card ≤ 5 := by
    have hdisjHP : Disjoint H P3 := disjoint_sdiff_self_right
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_union_of_disjoint hdisjHP, hH4, hP3_card]
  have hrem_le2 : (T \ S0).card ≤ 2 :=
    card_triples_in_five_le_two (fun a ha => Packing.size hT a (mem_sdiff.mp ha).1)
      (fun a ha b hb => Packing.linear hT a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
      hrem_in5 hU5
  have hrem_eq3 : (T \ S0).card = 3 := by
    rw [card_sdiff_of_subset hS0T, hT9, hS0_eq6]
  omega

set_option maxHeartbeats 800000 in
private lemma card_ge_ten {T : S} (hT : Packing T) {x : V} (hx : d T x = 1)
    (hu : ∀ y, d T y = 1 → y = x) : 10 ≤ T.card := by
  have hge9 := card_ge_nine hT hx hu
  by_contra! hlt10
  have hT9 : T.card = 9 := by omega
  have hex := excess_eq hT hx hu
  have hex4 : ∑ v : V, (d T v - 2) = 4 := by omega
  let e (v : V) : ℕ := d T v - 2
  let H : B := univ.filter fun v => 3 ≤ d T v
  have he_pos (v : V) : v ∈ H ↔ 1 ≤ e v := by simp [H, e]; omega
  have hsumH : ∑ v ∈ H, e v = 4 := by
    rw [← hex4]
    refine sum_subset (f := e) (subset_univ H) ?_
    intro v _ hv; have := (he_pos v).not.mp hv; omega
  have he_le3 (v : V) : e v ≤ 3 := by have := deg_le_five hT v; dsimp only [e]; omega
  let S0 : S := T.filter fun b => 2 ≤ ∑ v ∈ b, e v
  have hlow : ∀ b ∈ T \ S0, (∑ v ∈ b, (d T v - 1)) ≤ 4 := by
    intro b hb
    have hbT : b ∈ T := (mem_sdiff.mp hb).1
    have hbnot : ¬ 2 ≤ ∑ v ∈ b, e v := fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hbT, h⟩)
    have hs := Packing.size hT b hbT
    have h1 (v : V) : d T v - 1 ≤ e v + 1 := by dsimp only [e]; omega
    calc ∑ v ∈ b, (d T v - 1)
        ≤ ∑ v ∈ b, (e v + 1) := sum_le_sum fun v _ => h1 v
      _ = (∑ v ∈ b, e v) + 3 := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hs]
      _ ≤ 4 := by omega
  have hnot5 := Packing.noFive hT
  have hS0_gt5 : 5 < S0.card := by
    by_contra! hle5
    exact hnot5 (extend_five_coloring hT (filter_subset _ _) hlow (five_col_of_card_le_five hle5))
  by_cases h3e : ∃ v ∈ H, e v = 3
  · obtain ⟨v1, hv1H, hv1e⟩ := h3e
    have hrest : ∑ v ∈ H.erase v1, e v = 1 := by have h := add_sum_erase H e hv1H; omega
    have hS0_sub : S0 ⊆ T.filter fun b => v1 ∈ b := by
      intro b hb
      have hbT := (mem_filter.mp hb).1; have hge2 := (mem_filter.mp hb).2
      refine mem_filter.mpr ⟨hbT, ?_⟩
      by_contra hv1b
      have hsub : b ∩ H ⊆ H.erase v1 := fun w hw =>
        mem_erase.mpr ⟨fun heq => hv1b (heq ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
      have hsum_b : ∑ v ∈ b, e v = ∑ v ∈ b ∩ H, e v := by
        refine (sum_subset inter_subset_left ?_).symm
        intro w hwb hwnot; have hnotH : w ∉ H := fun h => hwnot (mem_inter.mpr ⟨hwb, h⟩)
        have := (he_pos w).not.mp hnotH; omega
      have hle1 := (sum_le_sum_of_subset (f := e) hsub).trans (le_of_eq hrest)
      omega
    have hle5 : S0.card ≤ 5 := (card_le_card hS0_sub).trans (deg_le_five hT v1)
    omega
  push Not at h3e
  by_cases h2e : ∃ v ∈ H, e v = 2
  · obtain ⟨v1, hv1H, hv1e⟩ := h2e
    have hrest : ∑ v ∈ H.erase v1, e v = 2 := by have h := add_sum_erase H e hv1H; omega
    by_cases h2e2 : ∃ v2 ∈ H.erase v1, e v2 = 2
    · obtain ⟨v2, hv2er, hv2e⟩ := h2e2
      have hv2ne : v2 ≠ v1 := (mem_erase.mp hv2er).1
      have hv2H : v2 ∈ H := (mem_erase.mp hv2er).2
      have hHeq : H = {v1, v2} := by
        ext w; constructor
        · intro hw; by_contra hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
          have hwer : w ∈ (H.erase v1).erase v2 := mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, hw⟩⟩
          have h1 := add_sum_erase (H.erase v1) e hv2er
          have h2 : e w ≤ ∑ u ∈ (H.erase v1).erase v2, e u := single_le_sum (fun _ _ => Nat.zero_le _) hwer
          have h3 := (he_pos w).mp hw; omega
        · intro hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl; exact hv1H; exact hv2H
      have hd1 : d T v1 = 4 := by dsimp only [e] at hv1e; have := (he_pos v1).mp hv1H; omega
      have hd2 : d T v2 = 4 := by dsimp only [e] at hv2e; have := (he_pos v2).mp hv2H; omega
      have hS0_v12 : ∀ b ∈ S0, v1 ∈ b ∨ v2 ∈ b := by
        intro b hb; have hge2 := (mem_filter.mp hb).2; by_contra hneither; push Not at hneither
        have h0 : ∑ v ∈ b, e v = 0 := sum_eq_zero fun w hw => by
          by_contra hne0
          have hwH : w ∈ H := (he_pos w).mpr (Nat.pos_of_ne_zero hne0)
          rw [hHeq] at hwH; simp only [mem_insert, mem_singleton] at hwH
          rcases hwH with rfl | rfl; exact hneither.1 hw; exact hneither.2 hw
        omega
      have hcolS0 : ∃ c : S0 → Fin 5, ∀ X Y, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c X ≠ c Y := by
        by_cases hboth : ∃ a0 ∈ S0, v1 ∈ a0 ∧ v2 ∈ a0
        · obtain ⟨a0, ha0S, hv1a0, hv2a0⟩ := hboth
          let A' := (S0.erase a0).filter fun a => v1 ∈ a
          let B' := (S0.erase a0).filter fun b => v1 ∉ b
          have hA'p : ∀ a ∈ A', v1 ∈ a ∧ v2 ∉ a := fun a ha => by
            refine ⟨(mem_filter.mp ha).2, fun hv2a => ?_⟩
            have hne : a ≠ a0 := (mem_erase.mp (mem_filter.mp ha).1).1
            have hsub : ({v1, v2} : B) ⊆ a ∩ a0 := fun w hw => by
              simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, hv1a0⟩
              · exact mem_inter.mpr ⟨hv2a, hv2a0⟩
            have hle := Packing.linear hT a (mem_filter.mp (mem_erase.mp (mem_filter.mp ha).1).2).1
              a0 (mem_filter.mp ha0S).1 hne
            have h2' : 2 ≤ (a ∩ a0).card := (card_pair hv2ne.symm) ▸ card_le_card hsub
            omega
          have hB'p : ∀ b ∈ B', v2 ∈ b ∧ v1 ∉ b := fun b hb =>
            ⟨(hS0_v12 b (mem_erase.mp (mem_filter.mp hb).1).2).resolve_left (mem_filter.mp hb).2,
              (mem_filter.mp hb).2⟩
          have hA'4 : A'.card ≤ 4 :=
            (card_le_card (fun a ha => mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp (mem_filter.mp ha).1).2).1, (mem_filter.mp ha).2⟩)).trans (by change d T v1 ≤ 4; omega)
          have hB'3 : B'.card ≤ 3 := by
            have hsub : B' ⊆ (T.filter fun b => v2 ∈ b).erase a0 := fun b hb =>
              mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hb).1).1,
                mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp (mem_filter.mp hb).1).2).1, (hB'p b hb).1⟩⟩
            have ha0m : a0 ∈ T.filter fun b => v2 ∈ b := mem_filter.mpr ⟨(mem_filter.mp ha0S).1, hv2a0⟩
            calc B'.card ≤ ((T.filter fun b => v2 ∈ b).erase a0).card := card_le_card hsub
              _ = d T v2 - 1 := card_erase_of_mem ha0m
              _ = 3 := by omega
          have hABeq : A' ∪ B' = S0.erase a0 := by ext a; simp only [A', B', mem_union, mem_filter]; tauto
          obtain ⟨c4, hc4⟩ := col_AB_22 hT
            (fun a ha => (mem_filter.mp (mem_erase.mp (mem_filter.mp ha).1).2).1)
            (fun b hb => (mem_filter.mp (mem_erase.mp (mem_filter.mp hb).1).2).1) hA'p hB'p hA'4 hB'3
          refine ⟨fun X => if h : X.1 = a0 then ⟨4, by decide⟩
              else (c4 ⟨X.1, hABeq.symm ▸ mem_erase.mpr ⟨h, X.2⟩⟩).castSucc, ?_⟩
          intro X Y hXY hint
          by_cases hX : X.1 = a0 <;> by_cases hY : Y.1 = a0
          · exact absurd (Subtype.ext (hX.trans hY.symm)) hXY
          · simp only [dif_pos hX, dif_neg hY]; intro h; have := congrArg Fin.val h; simp at this; omega
          · simp only [dif_neg hX, dif_pos hY]; intro h; have := congrArg Fin.val h; simp at this; omega
          · simp only [dif_neg hX, dif_neg hY]; intro h
            exact hc4 ⟨X.1, hABeq.symm ▸ mem_erase.mpr ⟨hX, X.2⟩⟩
              ⟨Y.1, hABeq.symm ▸ mem_erase.mpr ⟨hY, Y.2⟩⟩
              (fun he => hXY (Subtype.ext (by simpa using congrArg Subtype.val he))) hint (Fin.castSucc_inj.mp h)
        · push Not at hboth
          let A' := S0.filter fun a => v1 ∈ a
          let Bfull := S0.filter fun b => v1 ∉ b
          have hA'p : ∀ a ∈ A', v1 ∈ a ∧ v2 ∉ a := fun a ha =>
            ⟨(mem_filter.mp ha).2, hboth a (mem_filter.mp ha).1 (mem_filter.mp ha).2⟩
          have hA'4 : A'.card ≤ 4 :=
            (card_le_card (fun a ha => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩)).trans (by change d T v1 ≤ 4; omega)
          have hBfull_le4 : Bfull.card ≤ 4 :=
            (card_le_card (fun b hb => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,
              (hS0_v12 b (mem_filter.mp hb).1).resolve_left (mem_filter.mp hb).2⟩)).trans (by change d T v2 ≤ 4; omega)
          by_cases hB3 : Bfull.card ≤ 3
          · have hABeq : A' ∪ Bfull = S0 := by ext a; simp only [A', Bfull, mem_union, mem_filter]; tauto
            obtain ⟨c4, hc4⟩ := col_AB_22 hT
              (fun a ha => (mem_filter.mp (mem_filter.mp ha).1).1)
              (fun b hb => (mem_filter.mp (mem_filter.mp hb).1).1) hA'p
              (fun b hb => ⟨(hS0_v12 b (mem_filter.mp hb).1).resolve_left (mem_filter.mp hb).2, (mem_filter.mp hb).2⟩)
              hA'4 hB3
            refine ⟨fun X => (c4 ⟨X.1, hABeq.symm ▸ X.2⟩).castSucc, fun X Y hXY hint h => ?_⟩
            exact hc4 ⟨X.1, hABeq.symm ▸ X.2⟩ ⟨Y.1, hABeq.symm ▸ Y.2⟩
              (fun he => hXY (Subtype.ext (by simpa using congrArg Subtype.val he))) hint (Fin.castSucc_inj.mp h)
          · obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < Bfull.card)
            let B' := Bfull.erase b0
            have hB'3 : B'.card ≤ 3 := by rw [card_erase_of_mem hb0]; omega
            have hABeq : A' ∪ B' = S0.erase b0 := by
              ext a; simp only [A', B', Bfull, mem_union, mem_erase, mem_filter]
              have hb0not : v1 ∉ b0 := (mem_filter.mp hb0).2
              constructor
              · rintro (⟨haS, hav1⟩ | ⟨hne, haS, _⟩)
                · exact ⟨fun h => hb0not (h ▸ hav1), haS⟩
                · exact ⟨hne, haS⟩
              · rintro ⟨hne, haS⟩
                by_cases hv : v1 ∈ a
                · exact Or.inl ⟨haS, hv⟩
                · exact Or.inr ⟨hne, haS, hv⟩
            obtain ⟨c4, hc4⟩ := col_AB_22 hT
              (fun a ha => (mem_filter.mp (mem_filter.mp ha).1).1)
              (fun b hb => (mem_filter.mp (mem_filter.mp (mem_erase.mp hb).2).1).1) hA'p
              (fun b hb => ⟨(hS0_v12 b (mem_filter.mp (mem_erase.mp hb).2).1).resolve_left
                (mem_filter.mp (mem_erase.mp hb).2).2, (mem_filter.mp (mem_erase.mp hb).2).2⟩) hA'4 hB'3
            refine ⟨fun X => if h : X.1 = b0 then ⟨4, by decide⟩
                else (c4 ⟨X.1, hABeq.symm ▸ mem_erase.mpr ⟨h, X.2⟩⟩).castSucc, ?_⟩
            intro X Y hXY hint
            by_cases hX : X.1 = b0 <;> by_cases hY : Y.1 = b0
            · exact absurd (Subtype.ext (hX.trans hY.symm)) hXY
            · simp only [dif_pos hX, dif_neg hY]; intro h; have := congrArg Fin.val h; simp at this; omega
            · simp only [dif_neg hX, dif_pos hY]; intro h; have := congrArg Fin.val h; simp at this; omega
            · simp only [dif_neg hX, dif_neg hY]; intro h
              exact hc4 ⟨X.1, hABeq.symm ▸ mem_erase.mpr ⟨hX, X.2⟩⟩
                ⟨Y.1, hABeq.symm ▸ mem_erase.mpr ⟨hY, Y.2⟩⟩
                (fun he => hXY (Subtype.ext (by simpa using congrArg Subtype.val he))) hint (Fin.castSucc_inj.mp h)
      exact hnot5 (extend_five_coloring hT (filter_subset _ _) hlow hcolS0)
    · have hS0_le5 : S0.card ≤ 5 := by
        have hle1 : ∀ v ∈ H.erase v1, e v = 1 := fun v hv => by
          have h1 := (he_pos v).mp (mem_erase.mp hv).2
          have h2 := h3e v (mem_erase.mp hv).2
          have h3 : e v ≠ 2 := fun h => h2e2 ⟨v, hv, h⟩
          have h4 := he_le3 v
          omega
        have hcard2 : (H.erase v1).card = 2 := by
          have hsum := sum_congr rfl (g := fun _ => 1) hle1
          rw [hrest, sum_const, smul_eq_mul, mul_one] at hsum; omega
        obtain ⟨v2, v3, hv23, hHeq⟩ := card_eq_two.mp hcard2
        have hS0_sub : S0 ⊆ (T.filter fun b => v1 ∈ b) ∪ (T.filter fun b => v2 ∈ b ∧ v3 ∈ b) := by
          intro b hb
          have hbT := (mem_filter.mp hb).1; have hge2 := (mem_filter.mp hb).2
          by_cases hv1b : v1 ∈ b
          · exact mem_union_left _ (mem_filter.mpr ⟨hbT, hv1b⟩)
          · refine mem_union_right _ (mem_filter.mpr ⟨hbT, ?_⟩)
            have hsub : b ∩ H ⊆ {v2, v3} := fun w hw => by
              rw [← hHeq]; exact mem_erase.mpr ⟨fun h => hv1b (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
            have hsum_b : ∑ v ∈ b, e v = ∑ v ∈ b ∩ H, e v := by
              refine (sum_subset inter_subset_left ?_).symm
              intro w hwb hwnot; have hnotH : w ∉ H := fun h => hwnot (mem_inter.mpr ⟨hwb, h⟩)
              have := (he_pos w).not.mp hnotH; omega
            have hcard_b : (b ∩ H).card = ∑ v ∈ b ∩ H, e v := by
              rw [sum_congr rfl (g := fun _ => 1) (fun w hw => hle1 w (hHeq.symm ▸ hsub hw))]; simp
            have hcard2' : 2 ≤ (b ∩ H).card := by omega
            have heq' : b ∩ H = {v2, v3} := eq_of_subset_of_card_le hsub (by rw [card_pair hv23]; exact hcard2')
            exact ⟨(mem_inter.mp (heq'.symm ▸ mem_insert_self v2 {v3})).1,
              (mem_inter.mp (heq'.symm ▸ mem_insert_of_mem (mem_singleton_self v3))).1⟩
        have h1 : (T.filter fun b => v1 ∈ b).card = 4 := by
          dsimp only [e] at hv1e; have := (he_pos v1).mp hv1H; change d T v1 = 4; omega
        have h2 : (T.filter fun b => v2 ∈ b ∧ v3 ∈ b).card ≤ 1 := by
          refine card_le_one.mpr fun a ha b hb => ?_
          by_contra hne
          have hsub : ({v2, v3} : B) ⊆ a ∩ b := fun w hw => by
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_filter.mp ha).2.1, (mem_filter.mp hb).2.1⟩
            · exact mem_inter.mpr ⟨(mem_filter.mp ha).2.2, (mem_filter.mp hb).2.2⟩
          have hle := Packing.linear hT a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
          have h2' : 2 ≤ (a ∩ b).card := (card_pair hv23) ▸ card_le_card hsub
          omega
        calc S0.card ≤ ((T.filter fun b => v1 ∈ b) ∪ (T.filter fun b => v2 ∈ b ∧ v3 ∈ b)).card := card_le_card hS0_sub
          _ ≤ (T.filter fun b => v1 ∈ b).card + (T.filter fun b => v2 ∈ b ∧ v3 ∈ b).card := card_union_le _ _
          _ ≤ 5 := by omega
      omega
  · push Not at h2e
    have hall1 : ∀ v ∈ H, e v = 1 := fun v hv => by
      have := (he_pos v).mp hv; have := h3e v hv; have := h2e v hv; have := he_le3 v; omega
    have hH4 : H.card = 4 := by
      have h := sum_congr rfl (g := fun _ => 1) hall1
      rw [hsumH, sum_const, smul_eq_mul, mul_one] at h; omega
    have hS0_inter : ∀ b ∈ S0, 2 ≤ (b ∩ H).card := fun b hb => by
      have hge2 := (mem_filter.mp hb).2
      have hsum_b : ∑ v ∈ b, e v = ∑ v ∈ b ∩ H, e v := by
        refine (sum_subset inter_subset_left ?_).symm
        intro w hwb hwnot; have hnotH : w ∉ H := fun h => hwnot (mem_inter.mpr ⟨hwb, h⟩)
        have := (he_pos w).not.mp hnotH; omega
      have hcard_b : (b ∩ H).card = ∑ v ∈ b ∩ H, e v := by
        rw [sum_congr rfl (g := fun _ => 1) (fun w hw => hall1 w (mem_inter.mp hw).2)]; simp
      omega
    exact no_nine_1111 hT hT9 (filter_subset _ _) hS0_gt5 hH4 (fun v => by simp [H])
      (fun v hv => by have := hall1 v hv; dsimp only [e] at this; have := (he_pos v).mp hv; omega)
      hS0_inter hlow

private lemma R_card_bound {T : S} (hT : Packing T) {x : V} (hx : d T x = 1)
    (hu : ∀ y, d T y = 1 → y = x) :
    let R := univ.filter fun y => y ≠ x ∧ d T y = 2
    3 * T.card ≤ (11 - R.card) * (10 - R.card) / 2 + 4 * R.card + 2 := by
  intro R
  let H : B := univ.filter fun y => 3 ≤ d T y
  have hdisj1 : Disjoint ({x} : B) R := disjoint_singleton_left.mpr fun h => (mem_filter.mp h).2.1 rfl
  have hdisj2 : Disjoint (insert x R) H := disjoint_left.mpr fun v hv1 hv2 => by
    have hv3 := (mem_filter.mp hv2).2
    rcases mem_insert.mp hv1 with rfl | hvR
    · omega
    · have := (mem_filter.mp hvR).2.2; omega
  have hunion : insert x R ∪ H = univ := by
    ext v; simp only [mem_union, mem_insert, mem_univ, iff_true, R, H, mem_filter, true_and]
    have h1 := Packing.full hT v
    by_cases hv : v = x
    · exact Or.inl (Or.inl hv)
    · have hne : d T v ≠ 1 := fun h => hv (hu v h)
      by_cases h2 : d T v = 2
      · exact Or.inl (Or.inr ⟨hv, h2⟩)
      · exact Or.inr (by omega)
  have hHcard : H.card = 11 - R.card := by
    have h := card_union_of_disjoint hdisj2
    rw [hunion, card_univ, Fintype.card_fin, card_insert_of_notMem (disjoint_singleton_left.mp hdisj1)] at h
    omega
  have hsumH : ∑ v ∈ H, d T v + 2 * R.card + 1 = 3 * T.card := by
    have ha : ∑ v : V, d T v = 3 * T.card := E19H4R1Analytic.sum_deg_eq_three_mul T (Packing.size hT)
    rw [← hunion, sum_union hdisj2, sum_insert (disjoint_singleton_left.mp hdisj1), hx] at ha
    have hR : ∑ v ∈ R, d T v = 2 * R.card := by
      rw [sum_congr rfl (g := fun _ => 2) (fun v hv => (mem_filter.mp hv).2.2), sum_const, smul_eq_mul, Nat.mul_comm]
    rw [hR] at ha; omega
  have hdc : ∑ t ∈ T, (t ∩ H).card = ∑ v ∈ H, d T v := by
    calc ∑ t ∈ T, (t ∩ H).card
        = ∑ t ∈ T, ∑ v ∈ H, if v ∈ t then 1 else 0 := by
            refine sum_congr rfl fun t _ => ?_
            rw [← sum_filter, ← card_eq_sum_ones]; congr 1; ext v; simp [and_comm]
      _ = ∑ v ∈ H, ∑ t ∈ T, if v ∈ t then 1 else 0 := sum_comm
      _ = ∑ v ∈ H, d T v := by simp [d]
  have hdisjP : (T : Set B).PairwiseDisjoint (fun t => (t ∩ H).powersetCard 2) := by
    intro a ha b hb hne
    change Disjoint ((a ∩ H).powersetCard 2) ((b ∩ H).powersetCard 2)
    rw [Finset.disjoint_left]; intro p hpa hpb
    have ha' := Finset.mem_coe.mp ha; have hb' := Finset.mem_coe.mp hb
    have hp2 := (mem_powersetCard.mp hpa).2
    have hsub : p ⊆ a ∩ b := fun w hw =>
      mem_inter.mpr ⟨(mem_inter.mp ((mem_powersetCard.mp hpa).1 hw)).1,
        (mem_inter.mp ((mem_powersetCard.mp hpb).1 hw)).1⟩
    have hle := Packing.linear hT a ha' b hb' hne
    have h2' : 2 ≤ (a ∩ b).card := hp2 ▸ card_le_card hsub
    omega
  have hsubP : (T.biUnion fun t => (t ∩ H).powersetCard 2) ⊆ H.powersetCard 2 := by
    intro p hp
    obtain ⟨t, _, hpt⟩ := mem_biUnion.mp hp
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp hpt).1.trans inter_subset_right, (mem_powersetCard.mp hpt).2⟩
  have hpair_le : ∑ t ∈ T, ((t ∩ H).card.choose 2) ≤ H.card.choose 2 := by
    have hle := card_le_card hsubP
    rw [card_biUnion hdisjP, card_powersetCard] at hle
    simpa only [card_powersetCard] using hle
  have hpt : ∀ t ∈ T, 2 * (t ∩ H).card ≤ (t ∩ H).card.choose 2 + 3 := fun t ht => by
    have hk3 : (t ∩ H).card ≤ 3 := (card_le_card inter_subset_left).trans (Packing.size hT t ht).le
    interval_cases (t ∩ H).card <;> decide
  have hsum_pt : 2 * (∑ t ∈ T, (t ∩ H).card) ≤ (∑ t ∈ T, (t ∩ H).card.choose 2) + 3 * T.card := by
    calc 2 * (∑ t ∈ T, (t ∩ H).card)
        = ∑ t ∈ T, (2 * (t ∩ H).card) := mul_sum _ _ _
      _ ≤ ∑ t ∈ T, ((t ∩ H).card.choose 2 + 3) := sum_le_sum hpt
      _ = (∑ t ∈ T, (t ∩ H).card.choose 2) + 3 * T.card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm]
  have hch_eq : H.card.choose 2 = (11 - R.card) * (10 - R.card) / 2 := by
    rw [hHcard, Nat.choose_two_right]
    have hRle : R.card ≤ 11 := by
      have : R ⊆ univ.erase x := fun v hv => mem_erase.mpr ⟨(mem_filter.mp hv).2.1, mem_univ _⟩
      exact (card_le_card this).trans (by rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin])
    have : 11 - R.card - 1 = 10 - R.card := by omega
    rw [this]
  omega

private lemma card_le_twelve_of_five_le_R {T : S} (hT : Packing T) {x : V} (hx : d T x = 1)
    (hu : ∀ y, d T y = 1 → y = x)
    (hR5 : 5 ≤ (univ.filter fun y => y ≠ x ∧ d T y = 2).card) : T.card ≤ 12 := by
  have hb := R_card_bound hT hx hu
  dsimp only at hb
  set R := univ.filter fun y => y ≠ x ∧ d T y = 2
  have hlin_bound : 3 * T.card + 3 * R.card ≤ 56 := by
    let H : B := univ.filter fun y => 3 ≤ d T y
    have hdisj1 : Disjoint ({x} : B) R := disjoint_singleton_left.mpr fun h => (mem_filter.mp h).2.1 rfl
    have hdisj2 : Disjoint (insert x R) H := disjoint_left.mpr fun v hv1 hv2 => by
      have hv3 := (mem_filter.mp hv2).2
      rcases mem_insert.mp hv1 with rfl | hvR; omega; have := (mem_filter.mp hvR).2.2; omega
    have hunion : insert x R ∪ H = univ := by
      ext v; simp only [mem_union, mem_insert, mem_univ, iff_true, R, H, mem_filter, true_and]
      have h1 := Packing.full hT v
      by_cases hv : v = x
      · exact Or.inl (Or.inl hv)
      · have hne : d T v ≠ 1 := fun h => hv (hu v h)
        by_cases h2 : d T v = 2; exact Or.inl (Or.inr ⟨hv, h2⟩); exact Or.inr (by omega)
    have hHcard : H.card = 11 - R.card := by
      have h := card_union_of_disjoint hdisj2
      rw [hunion, card_univ, Fintype.card_fin, card_insert_of_notMem (disjoint_singleton_left.mp hdisj1)] at h
      omega
    have ha : ∑ v : V, d T v = 3 * T.card := E19H4R1Analytic.sum_deg_eq_three_mul T (Packing.size hT)
    rw [← hunion, sum_union hdisj2, sum_insert (disjoint_singleton_left.mp hdisj1), hx] at ha
    have hR : ∑ v ∈ R, d T v = 2 * R.card := by
      rw [sum_congr rfl (g := fun _ => 2) (fun v hv => (mem_filter.mp hv).2.2), sum_const, smul_eq_mul, Nat.mul_comm]
    have hHle : ∑ v ∈ H, d T v ≤ 5 * H.card := by
      calc ∑ v ∈ H, d T v ≤ ∑ _v ∈ H, 5 := sum_le_sum fun v _ => deg_le_five hT v
        _ = 5 * H.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    have hRle11 : R.card ≤ 11 := by
      have : R ⊆ univ.erase x := fun v hv => mem_erase.mpr ⟨(mem_filter.mp hv).2.1, mem_univ _⟩
      exact (card_le_card this).trans (by rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin])
    omega
  set r := R.card
  have hr11 : r ≤ 11 := by
    have : R ⊆ univ.erase x := fun v hv => mem_erase.mpr ⟨(mem_filter.mp hv).2.1, mem_univ _⟩
    exact (card_le_card this).trans (by rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin])
  interval_cases r <;> norm_num at hb <;> omega

end E19H4H3H4H1R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1

open E19NineStar E19H4H3H4H1R1
open scoped Classical

/-- Unique degree-1 packing with at most 4 points of degree 2 (covers all 13 ≤ |T| ≤ 15). -/
def H1 : Prop := ∀ T, Packing T → ∀ x, d T x = 1 →
  (∀ y, d T y = 1 → y = x) → 10 ≤ T.card →
  (univ.filter fun y => y ≠ x ∧ d T y = 2).card ≤ 4 → SaturatedRecovery T

/-- Unique degree-1 packing with at least 5 points of degree 2 (forces 10 ≤ |T| ≤ 12). -/
def H2 : Prop := ∀ T, Packing T → ∀ x, d T x = 1 →
  (∀ y, d T y = 1 → y = x) → 10 ≤ T.card → T.card ≤ 12 →
  5 ≤ (univ.filter fun y => y ≠ x ∧ d T y = 2).card → SaturatedRecovery T

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro h1 h2 T hT x hx _ huniq
  have h10 := card_ge_ten hT hx huniq
  by_cases hR : (univ.filter fun y => y ≠ x ∧ d T y = 2).card ≤ 4
  · exact h1 T hT x hx huniq h10 hR
  · have hR5 : 5 ≤ (univ.filter fun y => y ≠ x ∧ d T y = 2).card := by omega
    have h12 := card_le_twelve_of_five_le_R hT hx huniq hR5
    exact h2 T hT x hx huniq h10 h12 hR5

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1
