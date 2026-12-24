import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1

private abbrev Block13 := Finset (Fin 13)


/-!
# 7-Coloring (`6×6 + 3`) and Degree Lower Bound for `|L3| = 13, Δ_3 = 5, α(L3) ≤ 2`

Provides:
1. `sum_d3_ge_9_of_alpha2`: every `t ∈ L3` has `∑_{v ∈ t} d3(v) ≥ 9`.
2. `exists_7color_6x6_3_of_alpha2`: every `|L3| = 13, Δ_3 = 5, ¬ K_7, ¬ 3STAR, α(L3) ≤ 2`
   has a proper 7-coloring `(c3, S)` with `v0 ∈ S 0..4`, `v0 ∉ S 5, S 6`, `|S 0..5| ≤ 6`,
   `|S 6| ≤ 3`, and `|{c : v ∈ S c}| ≤ d3 v`.
-/

namespace E19H3Alpha2

open Finset E19BatchAEngine
open scoped Classical


/-- For `|L3| = 13`, `¬ K_7`, and `α(L3) ≤ 2`, every `t ∈ L3` has `∑_{v ∈ t} d3(v) ≥ 9`. -/
lemma sum_d3_ge_9_of_alpha2 (L3 : Finset Block13)
    (hcard3 : ∀ b ∈ L3, b.card = 3)
    (hL13 : L3.card = 13)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (halpha2 : ∀ a ∈ L3, ∀ b ∈ L3, ∀ c ∈ L3, Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (t : Block13) (ht : t ∈ L3) :
    9 ≤ ∑ v ∈ t, (L3.filter fun b => v ∈ b).card := by
  let D := L3.filter fun b => Disjoint b t
  have hD_inter : ∀ a ∈ D, ∀ b ∈ D, (a ∩ b).Nonempty := fun a ha b hb => by
    by_contra hnot
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnot
    exact halpha2 t ht a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
      (mem_filter.mp ha).2.symm (mem_filter.mp hb).2.symm hnot
  have hD_le6 : D.card ≤ 6 := by
    by_contra hgt; push Not at hgt
    obtain ⟨K7, hK7_sub, hK7_c⟩ := exists_subset_card_eq (show 7 ≤ D.card by omega)
    exact hnoK7 K7 (hK7_sub.trans (filter_subset _ _)) hK7_c fun a ha b hb =>
      hD_inter a (hK7_sub ha) b (hK7_sub hb)
  let I := L3.filter fun b => ¬ Disjoint b t
  have hI_ge7 : 7 ≤ I.card := by
    have hsp := card_filter_add_card_filter_not (s := L3) (p := fun b => Disjoint b t)
    rw [hL13] at hsp; change D.card + I.card = 13 at hsp; omega
  have ht_I : t ∈ I := mem_filter.mpr ⟨ht, fun hd => by
    have h3 := hcard3 t ht; obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < t.card)
    exact Finset.disjoint_left.mp hd hx hx⟩
  -- Every b ∈ I.erase t intersects t in at least 1 vertex (uniquely by linearity!)
  have hI_sub : I.erase t ⊆ t.biUnion fun v => (L3.filter fun b => v ∈ b).erase t := fun b hb => by
    have hne : b ≠ t := (mem_erase.mp hb).1
    have hbL : b ∈ L3 := (mem_filter.mp (mem_erase.mp hb).2).1
    have hnd : ¬ Disjoint b t := (mem_filter.mp (mem_erase.mp hb).2).2
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨v, hvb, hvt⟩ := hnd
    exact mem_biUnion.mpr ⟨v, hvt, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hbL, hvb⟩⟩⟩
  have hI_le : (I.erase t).card ≤ ∑ v ∈ t, ((L3.filter fun b => v ∈ b).card - 1) := by
    calc (I.erase t).card ≤ (t.biUnion fun v => (L3.filter fun b => v ∈ b).erase t).card := card_le_card hI_sub
      _ ≤ ∑ v ∈ t, ((L3.filter fun b => v ∈ b).erase t).card := card_biUnion_le
      _ = ∑ v ∈ t, ((L3.filter fun b => v ∈ b).card - 1) := sum_congr rfl fun v hv => by
            rw [card_erase_of_mem (mem_filter.mpr ⟨ht, hv⟩)]
  have hsum_add : ∑ v ∈ t, ((L3.filter fun b => v ∈ b).card - 1) + 3 =
      ∑ v ∈ t, (L3.filter fun b => v ∈ b).card := by
    calc _ = ∑ v ∈ t, ((L3.filter fun b => v ∈ b).card - 1) + ∑ _v ∈ t, 1 := by
            rw [sum_const, smul_eq_mul, mul_one, hcard3 t ht]
      _ = ∑ v ∈ t, ((L3.filter fun b => v ∈ b).card - 1 + 1) := sum_add_distrib.symm
      _ = ∑ v ∈ t, (L3.filter fun b => v ∈ b).card := sum_congr rfl fun v hv => by
            have : 1 ≤ (L3.filter fun b => v ∈ b).card := card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hv⟩⟩; omega
  rw [card_erase_of_mem ht_I] at hI_le
  omega

set_option maxHeartbeats 800000 in
/-- Every `|L3| = 13, Δ_3 = 5, ¬ K_7, ¬ 3STAR, α(L3) ≤ 2` hypergraph has a `6×6 + 3`
star-5 7-coloring `(c3, S)` with `v0 ∈ S 0..4`, `v0 ∉ S 5, S 6`, `|S 0..5| ≤ 6`, `|S 6| ≤ 3`. -/
lemma exists_7color_6x6_3_of_alpha2 (L3 : Finset Block13)
    (hcard3 : ∀ b ∈ L3, b.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hL13 : L3.card = 13)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = Finset.univ.image sOf)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (hno3star : ∀ s0 ∈ L3, ∃ t ∈ L3, Disjoint t s0)
    (halpha2 : ∀ a ∈ L3, ∀ b ∈ L3, ∀ c ∈ L3, Disjoint a b → Disjoint a c → ¬ Disjoint b c) :
    ∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Block13),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧
      (∀ c : Fin 5, v0 ∈ S ⟨c.1, by omega⟩ ∧ (S ⟨c.1, by omega⟩).card ≤ 6) ∧
      (v0 ∉ S 5 ∧ (S 5).card ≤ 6) ∧
      (v0 ∉ S 6 ∧ (S 6).card ≤ 3) ∧
      (∀ v : Fin 13, (Finset.univ.filter fun c : Fin 7 => v ∈ S c).card ≤ (L3.filter fun b => v ∈ b).card) ∧
      (∀ c : Fin 5, ∃ gc ∈ L3, v0 ∉ gc ∧ S ⟨c.1, by omega⟩ ⊆ sOf c ∪ gc) ∧
      (∃ p ∈ L3, ∃ q ∈ L3, v0 ∉ p ∧ v0 ∉ q ∧ Disjoint p q ∧ S 5 = p ∪ q) ∧
      (∃ t6 ∈ L3, v0 ∉ t6 ∧ S 6 ⊆ t6) := by
  let T := L3.filter fun b => v0 ∉ b
  have hStar_c : (L3.filter fun b => v0 ∈ b).card = 5 := by
    rw [hStar_eq, card_image_of_injective _ hsOf_inj, card_univ, Fintype.card_fin]
  have hT8 : T.card = 8 := by
    have hsp := card_filter_add_card_filter_not (s := L3) (p := fun b => v0 ∈ b)
    rw [hL13, hStar_c] at hsp; change 5 + T.card = 13 at hsp; omega
  have hstar_disj : ∀ c1 c2 : Fin 5, c1 ≠ c2 → Disjoint ((sOf c1).erase v0) ((sOf c2).erase v0) := fun c1 c2 h12 =>
    Finset.disjoint_left.mpr fun x h1 h2 => by
      have hxne : x ≠ v0 := (mem_erase.mp h1).1
      have hsub : ({v0, x} : Block13) ⊆ sOf c1 ∩ sOf c2 :=
        insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
      have hle := (card_le_card hsub).trans (hlin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => h12 (hsOf_inj h)))
      rw [card_pair hxne.symm] at hle; omega
  -- Helper 1: no triple in T can hit 4 distinct star rays!
  have hhit_le3 : ∀ t ∈ T, (Finset.univ.filter fun c : Fin 5 => (t ∩ sOf c).Nonempty).card ≤ 3 := fun t ht => by
    have hpick : ∀ c ∈ Finset.univ.filter (fun c : Fin 5 => (t ∩ sOf c).Nonempty), ∃ x ∈ t, x ∈ (sOf c).erase v0 := fun c hc => by
      obtain ⟨x, hx⟩ := (mem_filter.mp hc).2
      exact ⟨x, (mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2 (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩⟩
    have hle := card_le_card_of_injOn
      (fun c => if h : c ∈ Finset.univ.filter (fun c : Fin 5 => (t ∩ sOf c).Nonempty) then (hpick c h).choose else v0)
      (fun c hc => by
        have hc' := mem_coe.mp hc; dsimp only; rw [dif_pos hc']
        exact mem_coe.mpr (hpick c hc').choose_spec.1)
      (fun c1 h1 c2 h2 heq => by
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        exact Finset.disjoint_left.mp (hstar_disj c1 c2 hne) (hpick c1 h1').choose_spec.2
          (heq ▸ (hpick c2 h2').choose_spec.2))
    exact hle.trans (le_of_eq (hcard3 t (mem_filter.mp ht).1))
  -- Helper 2: at most 4 triples in T can hit BOTH sOf c1 and sOf c2 (c1 ≠ c2)!
  have hhit2_le4 : ∀ c1 c2 : Fin 5, c1 ≠ c2 →
      (T.filter fun t => (t ∩ sOf c1).Nonempty ∧ (t ∩ sOf c2).Nonempty).card ≤ 4 := fun c1 c2 h12 => by
    let S2 := T.filter fun t => (t ∩ sOf c1).Nonempty ∧ (t ∩ sOf c2).Nonempty
    have hpick : ∀ t ∈ S2, ∃ p ∈ ((sOf c1).erase v0) ×ˢ ((sOf c2).erase v0), p.1 ∈ t ∧ p.2 ∈ t := fun t ht => by
      have htT := (mem_filter.mp ht).1
      obtain ⟨x1, hx1⟩ := (mem_filter.mp ht).2.1
      obtain ⟨x2, hx2⟩ := (mem_filter.mp ht).2.2
      exact ⟨(x1, x2), mem_product.mpr
        ⟨mem_erase.mpr ⟨fun h => (mem_filter.mp htT).2 (h ▸ (mem_inter.mp hx1).1), (mem_inter.mp hx1).2⟩,
         mem_erase.mpr ⟨fun h => (mem_filter.mp htT).2 (h ▸ (mem_inter.mp hx2).1), (mem_inter.mp hx2).2⟩⟩,
        (mem_inter.mp hx1).1, (mem_inter.mp hx2).1⟩
    have hle := card_le_card_of_injOn
      (fun t => if h : t ∈ S2 then (hpick t h).choose else (v0, v0))
      (fun t ht => by have ht' := mem_coe.mp ht; dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hpick t ht').choose_spec.1)
      (fun t1 h1 t2 h2 heq => by
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        let p := (hpick t1 h1').choose
        have hp_prod := (hpick t1 h1').choose_spec.1
        have hp_ne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp (hstar_disj c1 c2 h12)
          (mem_product.mp hp_prod).1 (h ▸ (mem_product.mp hp_prod).2)
        have hp1 : p.1 ∈ t1 ∧ p.2 ∈ t1 := (hpick t1 h1').choose_spec.2
        have hp2 : p.1 ∈ t2 ∧ p.2 ∈ t2 := by dsimp only [p]; rw [heq]; exact (hpick t2 h2').choose_spec.2
        have hsub : ({p.1, p.2} : Block13) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨hp1.1, hp2.1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp1.2, hp2.2⟩))
        have := (card_le_card hsub).trans (hlin t1 (mem_filter.mp (mem_filter.mp h1').1).1 t2 (mem_filter.mp (mem_filter.mp h2').1).1 hne)
        rw [card_pair hp_ne] at this; omega)
    rw [card_product, card_erase_of_mem (hsOf_v0 c1), card_erase_of_mem (hsOf_v0 c2),
      hcard3 _ (hsOf_mem c1), hcard3 _ (hsOf_mem c2)] at hle
    exact hle
  -- Helper 3: at most 3 triples in T can hit ALL THREE of K (|K| = 3)!
  have hhit3_le3 : ∀ K : Finset (Fin 5), K.card = 3 →
      (T.filter fun t => ∀ c ∈ K, (t ∩ sOf c).Nonempty).card ≤ 3 := fun K hK3 => by
    by_contra hgt; push Not at hgt
    obtain ⟨P4, hP4_sub, hP4_c⟩ := exists_subset_card_eq (show 4 ≤ (T.filter fun t => ∀ c ∈ K, (t ∩ sOf c).Nonempty).card by omega)
    have hP4_T : P4 ⊆ T := hP4_sub.trans (filter_subset _ _)
    have hP4_L : P4 ⊆ L3 := hP4_T.trans (filter_subset _ _)
    have hex_c4 : ∃ c4 : Fin 5, c4 ∉ K := by
      have hpos : 0 < (Finset.univ \ K).card := by rw [card_sdiff_of_subset (subset_univ K), card_univ, Fintype.card_fin, hK3]; omega
      obtain ⟨c4, hc4⟩ := card_pos.mp hpos; exact ⟨c4, (mem_sdiff.mp hc4).2⟩
    obtain ⟨c4, hc4nK⟩ := hex_c4
    -- Every t ∈ P4 is disjoint from sOf c4 (since t hits 3 rays in K and |t| = 3)!
    have hP4_disj4 : ∀ t ∈ P4, Disjoint t (sOf c4) := fun t ht => by
      by_contra hnd
      have hne4 : (t ∩ sOf c4).Nonempty := by
        obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hnd; exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
      have hsub : insert c4 K ⊆ Finset.univ.filter fun c : Fin 5 => (t ∩ sOf c).Nonempty :=
        insert_subset (mem_filter.mpr ⟨mem_univ c4, hne4⟩)
          (fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp (hP4_sub ht)).2 c hc⟩)
      have := (card_le_card hsub).trans (hhit_le3 t (hP4_T ht))
      rw [card_insert_of_notMem hc4nK, hK3] at this; omega
    -- Hence P4 is pairwise intersecting (else {t1, t2, sOf c4} contradicts α(L3) ≤ 2)!
    have hP4_inter : ∀ a ∈ P4, ∀ b ∈ P4, (a ∩ b).Nonempty := fun a ha b hb => by
      by_contra hnot
      rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnot
      exact halpha2 (sOf c4) (hsOf_mem c4) a (hP4_L ha) b (hP4_L hb) (hP4_disj4 a ha).symm (hP4_disj4 b hb).symm hnot
    -- Then P4 ∪ K.image sOf is a K_7!
    have hdj_PK : Disjoint P4 (K.image sOf) := Finset.disjoint_left.mpr fun t h1 h2 => by
      obtain ⟨c, _, rfl⟩ := mem_image.mp h2; exact (mem_filter.mp (hP4_T h1)).2 (hsOf_v0 c)
    have hK7_c : (P4 ∪ K.image sOf).card = 7 := by
      rw [card_union_of_disjoint hdj_PK, hP4_c, card_image_of_injective K hsOf_inj, hK3]
    refine hnoK7 (P4 ∪ K.image sOf) (union_subset hP4_L (image_subset_iff.mpr fun c _ => hsOf_mem c)) hK7_c fun a ha b hb => ?_
    rcases mem_union.mp ha with haP | haK <;> rcases mem_union.mp hb with hbP | hbK
    · exact hP4_inter a haP b hbP
    · obtain ⟨c, hcK, rfl⟩ := mem_image.mp hbK; exact (mem_filter.mp (hP4_sub haP)).2 c hcK
    · obtain ⟨c, hcK, rfl⟩ := mem_image.mp haK; rw [inter_comm]; exact (mem_filter.mp (hP4_sub hbP)).2 c hcK
    · obtain ⟨c1, _, rfl⟩ := mem_image.mp haK; obtain ⟨c2, _, rfl⟩ := mem_image.mp hbK
      exact ⟨v0, mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩⟩
  -- Helper 4: package a matching `g : Fin 5 → Block13` + pair `(p, q)` + leftover `t6` into `(c3, S)`!
  have hpack : ∀ (g : Fin 5 → Block13) (p q t6 : Block13),
      (∀ c : Fin 5, g c ∈ T ∧ Disjoint (g c) (sOf c)) → Function.Injective g →
      p ∈ T → q ∈ T → t6 ∈ T → Disjoint p q →
      (∀ c, g c ≠ p) → (∀ c, g c ≠ q) → (∀ c, g c ≠ t6) → p ≠ t6 → q ≠ t6 →
      ∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧
        (∀ c : Fin 5, v0 ∈ S ⟨c.1, by omega⟩ ∧ (S ⟨c.1, by omega⟩).card ≤ 6) ∧
        (v0 ∉ S 5 ∧ (S 5).card ≤ 6) ∧
        (v0 ∉ S 6 ∧ (S 6).card ≤ 3) ∧
        (∀ v : Fin 13, (Finset.univ.filter fun c : Fin 7 => v ∈ S c).card ≤ (L3.filter fun b => v ∈ b).card) ∧
        (∀ c : Fin 5, ∃ gc ∈ L3, v0 ∉ gc ∧ S ⟨c.1, by omega⟩ ⊆ sOf c ∪ gc) ∧
        (∃ p ∈ L3, ∃ q ∈ L3, v0 ∉ p ∧ v0 ∉ q ∧ Disjoint p q ∧ S 5 = p ∪ q) ∧
        (∃ t6 ∈ L3, v0 ∉ t6 ∧ S 6 ⊆ t6) := by
    intro g p q t6 hg hginj hpT hqT ht6T hpq hgp hgq hgt6 hpt6 hqt6
    have hp_ne_q : p ≠ q := fun h => by
      have h3 := hcard3 p (mem_filter.mp hpT).1; obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < p.card)
      exact Finset.disjoint_left.mp hpq hx (h ▸ hx)
    have hT_eq : T = (Finset.univ.image g) ∪ {p, q, t6} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · refine union_subset (image_subset_iff.mpr fun c _ => (hg c).1)
          (insert_subset hpT (insert_subset hqT (singleton_subset_iff.mpr ht6T)))
      · have hdj : Disjoint (Finset.univ.image g) {p, q, t6} := Finset.disjoint_left.mpr fun x h1 h2 => by
          obtain ⟨c, _, rfl⟩ := mem_image.mp h1
          simp only [mem_insert, mem_singleton] at h2
          rcases h2 with h | h | h; exact hgp c h; exact hgq c h; exact hgt6 c h
        rw [card_union_of_disjoint hdj, card_image_of_injective _ hginj, card_univ, Fintype.card_fin,
          card_insert_of_notMem (by simp [hp_ne_q, hpt6]), card_pair hqt6, hT8]
    let c3 : ↑L3 → Fin 7 := fun A =>
      if h : ∃ c : Fin 5, sOf c = A.1 then ⟨h.choose.1, by omega⟩
      else if h2 : ∃ c : Fin 5, g c = A.1 then ⟨h2.choose.1, by omega⟩
      else if A.1 = p ∨ A.1 = q then 5
      else 6
    let S : Fin 7 → Block13 := fun c => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
    have hc3_star : ∀ c : Fin 5, c3 ⟨sOf c, hsOf_mem c⟩ = ⟨c.1, by omega⟩ := fun c => by
      dsimp only [c3]; rw [dif_pos ⟨c, rfl⟩]
      exact Fin.ext (congrArg (fun x : Fin 5 => x.1) (hsOf_inj (Exists.choose_spec (⟨c, rfl⟩ : ∃ c' : Fin 5, sOf c' = sOf c))))
    have hc3_g : ∀ c : Fin 5, c3 ⟨g c, (mem_filter.mp (hg c).1).1⟩ = ⟨c.1, by omega⟩ := fun c => by
      have hn : ¬ ∃ c' : Fin 5, sOf c' = g c := by rintro ⟨c', hc'⟩; exact (mem_filter.mp (hg c).1).2 (hc' ▸ hsOf_v0 c')
      dsimp only [c3]; rw [dif_neg hn, dif_pos ⟨c, rfl⟩]
      exact Fin.ext (congrArg (fun x : Fin 5 => x.1) (hginj (Exists.choose_spec (⟨c, rfl⟩ : ∃ c' : Fin 5, g c' = g c))))
    have hc3_p : c3 ⟨p, (mem_filter.mp hpT).1⟩ = 5 := by
      have h1 : ¬ ∃ c' : Fin 5, sOf c' = p := by rintro ⟨c', hc'⟩; exact (mem_filter.mp hpT).2 (hc' ▸ hsOf_v0 c')
      have h2 : ¬ ∃ c' : Fin 5, g c' = p := by rintro ⟨c', hc'⟩; exact hgp c' hc'
      dsimp only [c3]; rw [dif_neg h1, dif_neg h2, if_pos (Or.inl rfl)]
    have hc3_q : c3 ⟨q, (mem_filter.mp hqT).1⟩ = 5 := by
      have h1 : ¬ ∃ c' : Fin 5, sOf c' = q := by rintro ⟨c', hc'⟩; exact (mem_filter.mp hqT).2 (hc' ▸ hsOf_v0 c')
      have h2 : ¬ ∃ c' : Fin 5, g c' = q := by rintro ⟨c', hc'⟩; exact hgq c' hc'
      dsimp only [c3]; rw [dif_neg h1, dif_neg h2, if_pos (Or.inr rfl)]
    have hc3_t6 : c3 ⟨t6, (mem_filter.mp ht6T).1⟩ = 6 := by
      have h1 : ¬ ∃ c' : Fin 5, sOf c' = t6 := by rintro ⟨c', hc'⟩; exact (mem_filter.mp ht6T).2 (hc' ▸ hsOf_v0 c')
      have h2 : ¬ ∃ c' : Fin 5, g c' = t6 := by rintro ⟨c', hc'⟩; exact hgt6 c' hc'
      dsimp only [c3]; rw [dif_neg h1, dif_neg h2, if_neg (by push Not; exact ⟨hpt6.symm, hqt6.symm⟩)]
    -- Classify every A : ↑L3!
    have hclass : ∀ A : ↑L3, (∃ c : Fin 5, A.1 = sOf c) ∨ (∃ c : Fin 5, A.1 = g c) ∨ A.1 = p ∨ A.1 = q ∨ A.1 = t6 := fun A => by
      by_cases hv : v0 ∈ A.1
      · obtain ⟨c, _, hc⟩ := mem_image.mp (hStar_eq ▸ mem_filter.mpr ⟨A.2, hv⟩); exact Or.inl ⟨c, hc.symm⟩
      · have hAT : A.1 ∈ T := mem_filter.mpr ⟨A.2, hv⟩
        rw [hT_eq] at hAT
        rcases mem_union.mp hAT with h1 | h2
        · obtain ⟨c, _, hc⟩ := mem_image.mp h1; exact Or.inr (Or.inl ⟨c, hc.symm⟩)
        · simp only [mem_insert, mem_singleton] at h2; exact Or.inr (Or.inr h2)
    have hproper : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun A B hAB hne heq => by
      have hsub_val : ∀ (X : ↑L3), (∃ c : Fin 5, X.1 = sOf c ∧ c3 X = ⟨c.1, by omega⟩) ∨
          (∃ c : Fin 5, X.1 = g c ∧ c3 X = ⟨c.1, by omega⟩) ∨
          (X.1 = p ∧ c3 X = 5) ∨ (X.1 = q ∧ c3 X = 5) ∨ (X.1 = t6 ∧ c3 X = 6) := fun X => by
        rcases hclass X with ⟨c, h⟩ | ⟨c, h⟩ | h | h | h
        · exact Or.inl ⟨c, h, by have : X = ⟨sOf c, hsOf_mem c⟩ := Subtype.ext h; rw [this, hc3_star c]⟩
        · exact Or.inr (Or.inl ⟨c, h, by have : X = ⟨g c, (mem_filter.mp (hg c).1).1⟩ := Subtype.ext h; rw [this, hc3_g c]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h, by have : X = ⟨p, (mem_filter.mp hpT).1⟩ := Subtype.ext h; rw [this, hc3_p]⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by have : X = ⟨q, (mem_filter.mp hqT).1⟩ := Subtype.ext h; rw [this, hc3_q]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, by have : X = ⟨t6, (mem_filter.mp ht6T).1⟩ := Subtype.ext h; rw [this, hc3_t6]⟩)))
      rcases hsub_val A with ⟨ca, hA, hcA⟩ | ⟨ca, hA, hcA⟩ | ⟨hA, hcA⟩ | ⟨hA, hcA⟩ | ⟨hA, hcA⟩ <;>
      rcases hsub_val B with ⟨cb, hB, hcB⟩ | ⟨cb, hB, hcB⟩ | ⟨hB, hcB⟩ | ⟨hB, hcB⟩ | ⟨hB, hcB⟩
      all_goals try (rw [hcA, hcB] at heq; exact absurd heq (by decide))
      all_goals try (have hval : (c3 A).1 = (c3 B).1 := congrArg Fin.val heq; rw [hcA, hcB] at hval; simp at hval; omega)
      · have hval : (c3 A).1 = (c3 B).1 := congrArg Fin.val heq; rw [hcA, hcB] at hval
        have hceq : ca = cb := Fin.ext hval
        exact hAB (Subtype.ext (by rw [hA, hB, hceq]))
      · have hval : (c3 A).1 = (c3 B).1 := congrArg Fin.val heq; rw [hcA, hcB] at hval
        have hceq : ca = cb := Fin.ext hval; subst hceq
        rw [hA, hB] at hne; exact Finset.not_disjoint_iff.mpr (by obtain ⟨x, hx⟩ := hne; exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩) (hg ca).2.symm
      · have hval : (c3 A).1 = (c3 B).1 := congrArg Fin.val heq; rw [hcA, hcB] at hval
        have hceq : ca = cb := Fin.ext hval; subst hceq
        rw [hA, hB] at hne; exact Finset.not_disjoint_iff.mpr (by obtain ⟨x, hx⟩ := hne; exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩) (hg ca).2
      · have hval : (c3 A).1 = (c3 B).1 := congrArg Fin.val heq; rw [hcA, hcB] at hval
        have hceq : ca = cb := Fin.ext hval
        exact hAB (Subtype.ext (by rw [hA, hB, hceq]))
      · exact hAB (Subtype.ext (by rw [hA, hB]))
      · rw [hA, hB] at hne; exact Finset.not_disjoint_iff.mpr (by obtain ⟨x, hx⟩ := hne; exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩) hpq
      · rw [hA, hB] at hne; exact Finset.not_disjoint_iff.mpr (by obtain ⟨x, hx⟩ := hne; exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩) hpq.symm
      · exact hAB (Subtype.ext (by rw [hA, hB]))
      · exact hAB (Subtype.ext (by rw [hA, hB]))
    have hS_cov : ∀ A : ↑L3, A.1 ⊆ S (c3 A) := fun A v hv => mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hv⟩
    have hS_star_sub : ∀ c : Fin 5, S ⟨c.1, by omega⟩ ⊆ sOf c ∪ g c := fun c v hv => by
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hv
      have hcA := (mem_filter.mp hA).2
      rcases hclass A with ⟨c', h⟩ | ⟨c', h⟩ | h | h | h
      · have heqA : A = ⟨sOf c', hsOf_mem c'⟩ := Subtype.ext h
        rw [heqA, hc3_star c'] at hcA; have hc' : c' = c := Fin.ext (congrArg (fun x : Fin 7 => x.1) hcA); subst hc'
        exact mem_union_left _ (h ▸ hvA)
      · have heqA : A = ⟨g c', (mem_filter.mp (hg c').1).1⟩ := Subtype.ext h
        rw [heqA, hc3_g c'] at hcA; have hc' : c' = c := Fin.ext (congrArg (fun x : Fin 7 => x.1) hcA); subst hc'
        exact mem_union_right _ (h ▸ hvA)
      · have heqA : A = ⟨p, (mem_filter.mp hpT).1⟩ := Subtype.ext h; rw [heqA, hc3_p] at hcA
        have hval := congrArg Fin.val hcA; simp at hval; omega
      · have heqA : A = ⟨q, (mem_filter.mp hqT).1⟩ := Subtype.ext h; rw [heqA, hc3_q] at hcA
        have hval := congrArg Fin.val hcA; simp at hval; omega
      · have heqA : A = ⟨t6, (mem_filter.mp ht6T).1⟩ := Subtype.ext h; rw [heqA, hc3_t6] at hcA
        have hval := congrArg Fin.val hcA; simp at hval; omega
    have hS_star : ∀ c : Fin 5, v0 ∈ S ⟨c.1, by omega⟩ ∧ (S ⟨c.1, by omega⟩).card ≤ 6 := fun c => by
      refine ⟨hc3_star c ▸ hS_cov ⟨sOf c, hsOf_mem c⟩ (hsOf_v0 c), ?_⟩
      calc (S ⟨c.1, by omega⟩).card ≤ (sOf c ∪ g c).card := card_le_card (hS_star_sub c)
        _ ≤ (sOf c).card + (g c).card := card_union_le _ _
        _ = 6 := by rw [hcard3 _ (hsOf_mem c), hcard3 _ (mem_filter.mp (hg c).1).1]
    have hS_5_sub : S 5 ⊆ p ∪ q := fun v hv => by
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hv; have hcA := (mem_filter.mp hA).2
      rcases hclass A with ⟨c', h⟩ | ⟨c', h⟩ | h | h | h
      · have : A = ⟨sOf c', hsOf_mem c'⟩ := Subtype.ext h; rw [this, hc3_star c'] at hcA
        have hval := congrArg Fin.val hcA; simp at hval; omega
      · have : A = ⟨g c', (mem_filter.mp (hg c').1).1⟩ := Subtype.ext h; rw [this, hc3_g c'] at hcA
        have hval := congrArg Fin.val hcA; simp at hval; omega
      · exact mem_union_left _ (h ▸ hvA)
      · exact mem_union_right _ (h ▸ hvA)
      · have : A = ⟨t6, (mem_filter.mp ht6T).1⟩ := Subtype.ext h; rw [this, hc3_t6] at hcA
        have hval := congrArg Fin.val hcA; simp at hval
    have hS_5 : v0 ∉ S 5 ∧ (S 5).card ≤ 6 := by
      refine ⟨fun hv0 => by rcases mem_union.mp (hS_5_sub hv0) with h | h; exact (mem_filter.mp hpT).2 h; exact (mem_filter.mp hqT).2 h,
        (card_le_card hS_5_sub).trans ((card_union_le p q).trans (by rw [hcard3 p (mem_filter.mp hpT).1, hcard3 q (mem_filter.mp hqT).1]))⟩
    have hS_6_sub : S 6 ⊆ t6 := fun v hv => by
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hv; have hcA := (mem_filter.mp hA).2
      rcases hclass A with ⟨c', h⟩ | ⟨c', h⟩ | h | h | h
      · have : A = ⟨sOf c', hsOf_mem c'⟩ := Subtype.ext h; rw [this, hc3_star c'] at hcA
        have hval := congrArg Fin.val hcA; simp at hval; omega
      · have : A = ⟨g c', (mem_filter.mp (hg c').1).1⟩ := Subtype.ext h; rw [this, hc3_g c'] at hcA
        have hval := congrArg Fin.val hcA; simp at hval; omega
      · have : A = ⟨p, (mem_filter.mp hpT).1⟩ := Subtype.ext h; rw [this, hc3_p] at hcA
        have hval := congrArg Fin.val hcA; simp at hval
      · have : A = ⟨q, (mem_filter.mp hqT).1⟩ := Subtype.ext h; rw [this, hc3_q] at hcA
        have hval := congrArg Fin.val hcA; simp at hval
      · exact h ▸ hvA
    have hS_6 : v0 ∉ S 6 ∧ (S 6).card ≤ 3 :=
      ⟨fun hv0 => (mem_filter.mp ht6T).2 (hS_6_sub hv0), (card_le_card hS_6_sub).trans (le_of_eq (hcard3 t6 (mem_filter.mp ht6T).1))⟩
    have hvcnt : ∀ v : Fin 13, (Finset.univ.filter fun c : Fin 7 => v ∈ S c).card ≤ (L3.filter fun b => v ∈ b).card := fun v => by
      have hmap : ∀ c ∈ Finset.univ.filter (fun c : Fin 7 => v ∈ S c), ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1 := fun c hc => by
        obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp (mem_filter.mp hc).2; exact ⟨A, (mem_filter.mp hA).2, hvA⟩
      exact card_le_card_of_injOn
        (fun c => if h : c ∈ Finset.univ.filter (fun c : Fin 7 => v ∈ S c) then (hmap c h).choose.1 else ∅)
        (fun c hc => by have hc' := mem_coe.mp hc; dsimp only; rw [dif_pos hc']; exact mem_coe.mpr (mem_filter.mpr ⟨(hmap c hc').choose.2, (hmap c hc').choose_spec.2⟩))
        (fun c1 h1 c2 h2 heq => by
          have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2; dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
          have hAeq : (hmap c1 h1').choose = (hmap c2 h2').choose := Subtype.ext heq
          rw [← (hmap c1 h1').choose_spec.1, ← (hmap c2 h2').choose_spec.1, hAeq])
    exact ⟨c3, S, hproper, hS_cov, hS_star, hS_5, hS_6, hvcnt,
      fun c => ⟨g c, (mem_filter.mp (hg c).1).1, (mem_filter.mp (hg c).1).2, hS_star_sub c⟩,
      ⟨p, (mem_filter.mp hpT).1, q, (mem_filter.mp hqT).1, (mem_filter.mp hpT).2, (mem_filter.mp hqT).2, hpq,
        subset_antisymm hS_5_sub (union_subset (hc3_p ▸ hS_cov ⟨p, (mem_filter.mp hpT).1⟩) (hc3_q ▸ hS_cov ⟨q, (mem_filter.mp hqT).1⟩))⟩,
      ⟨t6, (mem_filter.mp ht6T).1, (mem_filter.mp ht6T).2, hS_6_sub⟩⟩
  -- Split into Case 1 (∃ c1, |{t ∈ T : Disjoint t (sOf c1)}| = 1) vs Case 2 (∀ c, ≥ 2)!
  by_cases hcase1 : ∃ c1 : Fin 5, (T.filter fun t => Disjoint t (sOf c1)).card ≤ 1
  · obtain ⟨c1, hc1_le1⟩ := hcase1
    -- By ¬ 3STAR, ∃ p ∈ T, Disjoint p (sOf c1)!
    have hex_p : ∃ p ∈ T, Disjoint p (sOf c1) := by
      obtain ⟨p, hpL, hpd⟩ := hno3star (sOf c1) (hsOf_mem c1)
      exact ⟨p, mem_filter.mpr ⟨hpL, fun hv0 => Finset.disjoint_left.mp hpd hv0 (hsOf_v0 c1)⟩, hpd⟩
    obtain ⟨p, hpT, hp_disj⟩ := hex_p
    have hp_uniq : T.filter (fun t => Disjoint t (sOf c1)) = {p} :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨hpT, hp_disj⟩)) (by rw [card_singleton]; exact hc1_le1) |> Eq.symm
    -- Every t ∈ T.erase p intersects sOf c1!
    have hall_hit_c1 : ∀ t ∈ T.erase p, (t ∩ sOf c1).Nonempty := fun t ht => by
      by_contra hnot; rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnot
      have hm : t ∈ ({p} : Finset Block13) := hp_uniq ▸ mem_filter.mpr ⟨(mem_erase.mp ht).2, hnot⟩
      exact (mem_erase.mp ht).1 (mem_singleton.mp hm)
    -- Since |(T.erase p)| = 7 and ¬ K_7, ∃ a, b ∈ T.erase p with Disjoint a b!
    have hex_ab : ∃ a ∈ T.erase p, ∃ b ∈ T.erase p, Disjoint a b := by
      by_contra hall; push Not at hall
      refine hnoK7 (T.erase p) ((erase_subset _ _).trans (filter_subset _ _)) (by rw [card_erase_of_mem hpT, hT8]) fun a ha b hb => ?_
      exact by obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (hall a ha b hb); exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
    obtain ⟨a, haTp, b, hbTp, hab⟩ := hex_ab
    have ha_ne_b : a ≠ b := fun h => by
      have h3 := hcard3 a (mem_filter.mp (mem_erase.mp haTp).2).1
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < a.card)
      exact Finset.disjoint_left.mp hab hx (h ▸ hx)
    let T2 := ((T.erase p).erase a).erase b
    have hT2_c : T2.card = 5 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ha_ne_b.symm, hbTp⟩), card_erase_of_mem haTp, card_erase_of_mem hpT, hT8]
    -- Apply Hall's Marriage Theorem to Fin 5 \ {c1} → T2!
    let C4 := (Finset.univ : Finset (Fin 5)).erase c1
    have hHall : ∀ K ⊆ C4, K.card ≤ (K.biUnion fun c => T2.filter fun t => Disjoint t (sOf c)).card := fun K hKC4 => by
      by_cases hK0 : K.card = 0
      · omega
      · have hbi_eq : K.biUnion (fun c => T2.filter fun t => Disjoint t (sOf c)) =
            T2.filter fun t => ∃ c ∈ K, Disjoint t (sOf c) := by
          ext t; simp only [mem_biUnion, mem_filter]; exact ⟨fun ⟨c, hc, ht, hd⟩ => ⟨ht, c, hc, hd⟩, fun ⟨ht, c, hc, hd⟩ => ⟨c, hc, ht, hd⟩⟩
        rw [hbi_eq]
        have hsp := card_filter_add_card_filter_not (s := T2) (p := fun t => ∃ c ∈ K, Disjoint t (sOf c))
        rw [hT2_c] at hsp
        have hK_le4 : K.card ≤ 4 := (card_le_card hKC4).trans (by rw [card_erase_of_mem (mem_univ c1), card_univ, Fintype.card_fin])
        suffices hcomp : (T2.filter fun t => ¬ ∃ c ∈ K, Disjoint t (sOf c)).card ≤ 5 - K.card by omega
        have hc1_nK : c1 ∉ K := fun h => (mem_erase.mp (hKC4 h)).1 rfl
        have hcomp_hit : ∀ t ∈ T2.filter (fun t => ¬ ∃ c ∈ K, Disjoint t (sOf c)),
            ∀ c ∈ insert c1 K, (t ∩ sOf c).Nonempty := fun t ht c hc => by
          rcases mem_insert.mp hc with rfl | hcK
          · exact hall_hit_c1 t ((erase_subset _ _).trans (erase_subset _ _) (mem_filter.mp ht).1)
          · have hnot := (mem_filter.mp ht).2; push Not at hnot
            obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (hnot c hcK); exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
        have hT2_sub_T : T2 ⊆ T := (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
        set k := K.card with hk
        interval_cases k
        · omega
        · obtain ⟨c2, rfl⟩ := card_eq_one.mp hk.symm
          have h12 : c1 ≠ c2 := fun h => hc1_nK (h ▸ mem_singleton_self c2)
          have hsub : (T2.filter fun t => ¬ ∃ c ∈ ({c2} : Finset (Fin 5)), Disjoint t (sOf c)) ⊆
              T.filter fun t => (t ∩ sOf c1).Nonempty ∧ (t ∩ sOf c2).Nonempty := fun t ht =>
            mem_filter.mpr ⟨hT2_sub_T (mem_filter.mp ht).1,
              hcomp_hit t ht c1 (mem_insert_self c1 _),
              hcomp_hit t ht c2 (mem_insert_of_mem (mem_singleton_self c2))⟩
          exact (card_le_card hsub).trans (hhit2_le4 c1 c2 h12)
        · have hsub : (T2.filter fun t => ¬ ∃ c ∈ K, Disjoint t (sOf c)) ⊆
              T.filter fun t => ∀ c ∈ insert c1 K, (t ∩ sOf c).Nonempty := fun t ht =>
            mem_filter.mpr ⟨hT2_sub_T (mem_filter.mp ht).1, hcomp_hit t ht⟩
          exact (card_le_card hsub).trans (hhit3_le3 (insert c1 K) (by rw [card_insert_of_notMem hc1_nK, ← hk]))
        · -- k = 3: insert c1 K has size 4, impossible for any t ∈ T!
          suffices hemp : (T2.filter fun t => ¬ ∃ c ∈ K, Disjoint t (sOf c)) = ∅ by rw [hemp, card_empty]; omega
          refine eq_empty_iff_forall_notMem.mpr fun t ht => ?_
          have hsub : insert c1 K ⊆ Finset.univ.filter fun c : Fin 5 => (t ∩ sOf c).Nonempty := fun c hc =>
            mem_filter.mpr ⟨mem_univ c, hcomp_hit t ht c hc⟩
          have := (card_le_card hsub).trans (hhit_le3 t (hT2_sub_T (mem_filter.mp ht).1))
          rw [card_insert_of_notMem hc1_nK, ← hk] at this; omega
        · -- k = 4: insert c1 K has size 5, impossible!
          suffices hemp : (T2.filter fun t => ¬ ∃ c ∈ K, Disjoint t (sOf c)) = ∅ by rw [hemp, card_empty]; omega
          refine eq_empty_iff_forall_notMem.mpr fun t ht => ?_
          have hsub : insert c1 K ⊆ Finset.univ.filter fun c : Fin 5 => (t ∩ sOf c).Nonempty := fun c hc =>
            mem_filter.mpr ⟨mem_univ c, hcomp_hit t ht c hc⟩
          have := (card_le_card hsub).trans (hhit_le3 t (hT2_sub_T (mem_filter.mp ht).1))
          rw [card_insert_of_notMem hc1_nK, ← hk] at this; omega
    obtain ⟨f4, hf4_inj, hf4_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective (t := fun c : ↑C4 => T2.filter fun t => Disjoint t (sOf c.1))).mp
        (fun s => by
          have h1 := hHall (s.image Subtype.val) (image_subset_iff.mpr fun x _ => x.2)
          rw [card_image_of_injective s Subtype.val_injective] at h1
          have h2 : (s.image Subtype.val).biUnion (fun c => T2.filter fun t => Disjoint t (sOf c)) =
              s.biUnion (fun c => T2.filter fun t => Disjoint t (sOf c.1)) := by
            ext t; simp only [mem_biUnion, mem_image]
            exact ⟨fun ⟨c, ⟨x, hxs, hxc⟩, ht⟩ => ⟨x, hxs, hxc ▸ ht⟩, fun ⟨x, hxs, ht⟩ => ⟨x.1, ⟨x, hxs, rfl⟩, ht⟩⟩
          rw [h2] at h1; exact h1)
    let g : Fin 5 → Block13 := fun c => if h : c ∈ C4 then f4 ⟨c, h⟩ else p
    have hg_spec : ∀ c : Fin 5, g c ∈ T ∧ Disjoint (g c) (sOf c) := fun c => by
      dsimp only [g]; split_ifs with h
      · have hm := hf4_mem ⟨c, h⟩
        exact ⟨((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))) (mem_filter.mp hm).1, (mem_filter.mp hm).2⟩
      · have hcc1 : c = c1 := by by_contra hne; exact h (mem_erase.mpr ⟨hne, mem_univ c⟩)
        subst hcc1; exact ⟨hpT, hp_disj⟩
    have hginj : Function.Injective g := fun c c' heq => by
      dsimp only [g] at heq
      split_ifs at heq with h1 h2 h2
      · exact congrArg Subtype.val (hf4_inj heq)
      · exact absurd (heq ▸ (mem_filter.mp (hf4_mem ⟨c, h1⟩)).1)
          (fun hm => (mem_erase.mp (mem_erase.mp (mem_erase.mp hm).2).2).1 rfl)
      · exact absurd (heq.symm ▸ (mem_filter.mp (hf4_mem ⟨c', h2⟩)).1)
          (fun hm => (mem_erase.mp (mem_erase.mp (mem_erase.mp hm).2).2).1 rfl)
      · have e1 : c = c1 := by by_contra h; exact h1 (mem_erase.mpr ⟨h, mem_univ c⟩)
        have e2 : c' = c1 := by by_contra h; exact h2 (mem_erase.mpr ⟨h, mem_univ c'⟩)
        rw [e1, e2]
    -- Find leftover t6 ∈ T2 \ C4.attach.image f4!
    have hrem_pos : 0 < (T2 \ Finset.univ.image f4).card := by
      have hsub : Finset.univ.image f4 ⊆ T2 := image_subset_iff.mpr fun x _ => (mem_filter.mp (hf4_mem x)).1
      rw [card_sdiff_of_subset hsub, hT2_c, card_image_of_injective _ hf4_inj, card_univ, Fintype.card_coe,
        card_erase_of_mem (mem_univ c1), card_univ, Fintype.card_fin]; omega
    obtain ⟨t6, ht6_mem⟩ := card_pos.mp hrem_pos
    have ht6_T2 : t6 ∈ T2 := (mem_sdiff.mp ht6_mem).1
    have ht6_nf4 : t6 ∉ Finset.univ.image f4 := (mem_sdiff.mp ht6_mem).2
    refine hpack g a b t6 hg_spec hginj (mem_erase.mp haTp).2 (mem_erase.mp hbTp).2
      (((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))) ht6_T2) hab
      (fun c h => by
        dsimp only [g] at h; split_ifs at h with hc
        · exact (mem_erase.mp (mem_erase.mp (h ▸ (mem_filter.mp (hf4_mem ⟨c, hc⟩)).1)).2).1 rfl
        · exact (mem_erase.mp haTp).1 h.symm)
      (fun c h => by
        dsimp only [g] at h; split_ifs at h with hc
        · exact (mem_erase.mp (h ▸ (mem_filter.mp (hf4_mem ⟨c, hc⟩)).1)).1 rfl
        · exact (mem_erase.mp hbTp).1 h.symm)
      (fun c h => by
        dsimp only [g] at h; split_ifs at h with hc
        · exact ht6_nf4 (mem_image.mpr ⟨⟨c, hc⟩, mem_univ _, h⟩)
        · exact (mem_erase.mp (mem_erase.mp (mem_erase.mp (h ▸ ht6_T2)).2).2).1 rfl)
      (fun h => (mem_erase.mp (mem_erase.mp (h ▸ ht6_T2)).2).1 rfl)
      (fun h => (mem_erase.mp (h ▸ ht6_T2)).1 rfl)
  · -- Case 2: ∀ c : Fin 5, 2 ≤ (T.filter fun t => Disjoint t (sOf c)).card!
    push Not at hcase1
    have hex_pq : ∃ p ∈ T, ∃ q ∈ T, Disjoint p q := by
      by_contra hall; push Not at hall
      obtain ⟨K7, hK7_sub, hK7_c⟩ := exists_subset_card_eq (show 7 ≤ T.card by omega)
      exact hnoK7 K7 (hK7_sub.trans (filter_subset _ _)) hK7_c fun a ha b hb => by
        obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (hall a (hK7_sub ha) b (hK7_sub hb)); exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
    obtain ⟨p, hpT, q, hqT, hpq⟩ := hex_pq
    have hp_ne_q : p ≠ q := fun h => by
      have h3 := hcard3 p (mem_filter.mp hpT).1; obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < p.card)
      exact Finset.disjoint_left.mp hpq hx (h ▸ hx)
    let T1 := (T.erase p).erase q
    have hT1_c : T1.card = 6 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hp_ne_q.symm, hqT⟩), card_erase_of_mem hpT, hT8]
    have hT1_sub_T : T1 ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
    -- Apply Hall's Marriage Theorem to Fin 5 → T1!
    have hHall : ∀ K : Finset (Fin 5), K.card ≤ (K.biUnion fun c => T1.filter fun t => Disjoint t (sOf c)).card := fun K => by
      by_cases hK0 : K.card = 0
      · omega
      · have hbi_eq : K.biUnion (fun c => T1.filter fun t => Disjoint t (sOf c)) =
            T1.filter fun t => ∃ c ∈ K, Disjoint t (sOf c) := by
          ext t; simp only [mem_biUnion, mem_filter]; exact ⟨fun ⟨c, hc, ht, hd⟩ => ⟨ht, c, hc, hd⟩, fun ⟨ht, c, hc, hd⟩ => ⟨c, hc, ht, hd⟩⟩
        rw [hbi_eq]
        have hsp := card_filter_add_card_filter_not (s := T1) (p := fun t => ∃ c ∈ K, Disjoint t (sOf c))
        rw [hT1_c] at hsp
        have hK_le5 : K.card ≤ 5 := (card_le_univ K).trans (by rw [Fintype.card_fin])
        suffices hcomp : (T1.filter fun t => ¬ ∃ c ∈ K, Disjoint t (sOf c)).card ≤ 6 - K.card by omega
        have hcomp_hit : ∀ t ∈ T1.filter (fun t => ¬ ∃ c ∈ K, Disjoint t (sOf c)),
            ∀ c ∈ K, (t ∩ sOf c).Nonempty := fun t ht c hc => by
          have hnot := (mem_filter.mp ht).2; push Not at hnot
          obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (hnot c hc); exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
        set k := K.card with hk
        interval_cases k
        · omega
        · -- k = 1: K = {c0}, need ∃ t ∈ T1, Disjoint t (sOf c0)!
          obtain ⟨c0, rfl⟩ := card_eq_one.mp hk.symm
          have hge2 := hcase1 c0
          -- Cannot have BOTH p and q disjoint from sOf c0 (contradicts α(L3) ≤ 2)!
          have hnotboth : ¬ (Disjoint p (sOf c0) ∧ Disjoint q (sOf c0)) := fun ⟨hd1, hd2⟩ =>
            halpha2 (sOf c0) (hsOf_mem c0) p (mem_filter.mp hpT).1 q (mem_filter.mp hqT).1 hd1.symm hd2.symm hpq
          have hex_t : ∃ t ∈ T1, Disjoint t (sOf c0) := by
            by_contra hno; push Not at hno
            have hsub : T.filter (fun t => Disjoint t (sOf c0)) ⊆ {p, q} := fun t ht => by
              by_contra hnpq
              simp only [mem_insert, mem_singleton, not_or] at hnpq
              exact hno t (mem_erase.mpr ⟨hnpq.2, mem_erase.mpr ⟨hnpq.1, (mem_filter.mp ht).1⟩⟩) (mem_filter.mp ht).2
            have heq : T.filter (fun t => Disjoint t (sOf c0)) = {p, q} :=
              eq_of_subset_of_card_le hsub (by rw [card_pair hp_ne_q]; exact hge2)
            have hp0 : p ∈ T.filter (fun t => Disjoint t (sOf c0)) := heq.symm ▸ mem_insert_self p {q}
            have hq0 : q ∈ T.filter (fun t => Disjoint t (sOf c0)) := heq.symm ▸ mem_insert_of_mem (mem_singleton_self q)
            exact hnotboth ⟨(mem_filter.mp hp0).2, (mem_filter.mp hq0).2⟩
          obtain ⟨t0, ht0_T1, ht0_d⟩ := hex_t
          have ht0_ncomp : t0 ∉ T1.filter (fun t => ¬ ∃ c ∈ ({c0} : Finset (Fin 5)), Disjoint t (sOf c)) := fun h =>
            (mem_filter.mp h).2 ⟨c0, mem_singleton_self c0, ht0_d⟩
          have hsub : (T1.filter fun t => ¬ ∃ c ∈ ({c0} : Finset (Fin 5)), Disjoint t (sOf c)) ⊆ T1.erase t0 := fun t ht =>
            mem_erase.mpr ⟨fun h => ht0_ncomp (h ▸ ht), (mem_filter.mp ht).1⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem ht0_T1, hT1_c])
        · obtain ⟨c1, c2, h12, rfl⟩ := card_eq_two.mp hk.symm
          have hsub : (T1.filter fun t => ¬ ∃ c ∈ ({c1, c2} : Finset (Fin 5)), Disjoint t (sOf c)) ⊆
              T.filter fun t => (t ∩ sOf c1).Nonempty ∧ (t ∩ sOf c2).Nonempty := fun t ht =>
            mem_filter.mpr ⟨hT1_sub_T (mem_filter.mp ht).1,
              hcomp_hit t ht c1 (mem_insert_self c1 _),
              hcomp_hit t ht c2 (mem_insert_of_mem (mem_singleton_self c2))⟩
          exact (card_le_card hsub).trans (hhit2_le4 c1 c2 h12)
        · have hsub : (T1.filter fun t => ¬ ∃ c ∈ K, Disjoint t (sOf c)) ⊆
              T.filter fun t => ∀ c ∈ K, (t ∩ sOf c).Nonempty := fun t ht =>
            mem_filter.mpr ⟨hT1_sub_T (mem_filter.mp ht).1, hcomp_hit t ht⟩
          exact (card_le_card hsub).trans (hhit3_le3 K hk.symm)
        · suffices hemp : (T1.filter fun t => ¬ ∃ c ∈ K, Disjoint t (sOf c)) = ∅ by rw [hemp, card_empty]; omega
          refine eq_empty_iff_forall_notMem.mpr fun t ht => ?_
          have hsub : K ⊆ Finset.univ.filter fun c : Fin 5 => (t ∩ sOf c).Nonempty := fun c hc =>
            mem_filter.mpr ⟨mem_univ c, hcomp_hit t ht c hc⟩
          have := (card_le_card hsub).trans (hhit_le3 t (hT1_sub_T (mem_filter.mp ht).1)); omega
        · suffices hemp : (T1.filter fun t => ¬ ∃ c ∈ K, Disjoint t (sOf c)) = ∅ by rw [hemp, card_empty]; omega
          refine eq_empty_iff_forall_notMem.mpr fun t ht => ?_
          have hsub : K ⊆ Finset.univ.filter fun c : Fin 5 => (t ∩ sOf c).Nonempty := fun c hc =>
            mem_filter.mpr ⟨mem_univ c, hcomp_hit t ht c hc⟩
          have := (card_le_card hsub).trans (hhit_le3 t (hT1_sub_T (mem_filter.mp ht).1)); omega
    obtain ⟨g, hginj, hgmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective (t := fun c : Fin 5 => T1.filter fun t => Disjoint t (sOf c))).mp hHall
    have hrem_pos : 0 < (T1 \ Finset.univ.image g).card := by
      have hsub : Finset.univ.image g ⊆ T1 := image_subset_iff.mpr fun c _ => (mem_filter.mp (hgmem c)).1
      rw [card_sdiff_of_subset hsub, hT1_c, card_image_of_injective _ hginj, card_univ, Fintype.card_fin]; omega
    obtain ⟨t6, ht6_mem⟩ := card_pos.mp hrem_pos
    have ht6_T1 : t6 ∈ T1 := (mem_sdiff.mp ht6_mem).1
    have ht6_ng : t6 ∉ Finset.univ.image g := (mem_sdiff.mp ht6_mem).2
    refine hpack g p q t6 (fun c => ⟨hT1_sub_T (mem_filter.mp (hgmem c)).1, (mem_filter.mp (hgmem c)).2⟩)
      hginj hpT hqT (hT1_sub_T ht6_T1) hpq
      (fun c h => (mem_erase.mp (mem_erase.mp (h ▸ (mem_filter.mp (hgmem c)).1)).2).1 rfl)
      (fun c h => (mem_erase.mp (h ▸ (mem_filter.mp (hgmem c)).1)).1 rfl)
      (fun c h => ht6_ng (mem_image.mpr ⟨c, mem_univ c, h⟩))
      (fun h => (mem_erase.mp (mem_erase.mp (h ▸ ht6_T1)).2).1 rfl)
      (fun h => (mem_erase.mp (h ▸ ht6_T1)).1 rfl)

end E19H3Alpha2


/-!
# Exact Structural Bounds for `|L3| = 13, Δ_3 = 5, ¬ K_7, α(L3) ≤ 2`

Proves `alpha2_struct_bounds` via normalization into 2 shapes (`{1,3,5},{7,9,11}` and
`{1,3,5},{2,7,9}`) plus pure kernel `by rfl` verification of the 1,308-node exact DFS
(pure kernel `rfl`).
-/

namespace E19H3Alpha2DFS

open Finset E19BatchAEngine E19H3Alpha2
open scoped Classical


structure Tri where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq

def memTri (v : Nat) (t : Tri) : Bool :=
  v == t.a || v == t.b || v == t.c

def disjTri (t1 t2 : Tri) : Bool :=
  !(memTri t1.a t2 || memTri t1.b t2 || memTri t1.c t2)

def linTri (t1 t2 : Tri) : Bool :=
  let m1 := memTri t1.a t2
  let m2 := memTri t1.b t2
  let m3 := memTri t1.c t2
  !((m1 && m2) || (m1 && m3) || (m2 && m3))

def starTri : List Tri :=
  [⟨0, 1, 2⟩, ⟨0, 3, 4⟩, ⟨0, 5, 6⟩, ⟨0, 7, 8⟩, ⟨0, 9, 10⟩]

def starDeg (v : Nat) : Nat :=
  if v == 0 then 5 else if v ≤ 10 then 1 else 0

def countIn (v : Nat) : List Tri → Nat
  | [] => 0
  | t :: ts => (if memTri v t then 1 else 0) + countIn v ts

def degOf (chosen : List Tri) (v : Nat) : Nat :=
  starDeg v + countIn v chosen

def hasDisjPair : List Tri → Bool
  | [] => false
  | t :: rest => rest.any (disjTri t) || hasDisjPair rest

def alpha2Ok (all : List Tri) (t : Tri) : Bool :=
  !hasDisjPair (all.filter (disjTri t))

def checkSol (chosen : List Tri) : Bool :=
  let d := degOf chosen
  let vs := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  let d0 := vs.filter (fun v => d v == 0)
  let d1 := vs.filter (fun v => d v == 1)
  let d2 := vs.filter (fun v => d v == 2)
  let act := vs.filter (fun v => d v ≤ 2)
  let sn := act.foldl (fun acc v => acc + (7 - 2 * d v)) 0
  let p1 := d0.length ≤ 2 && d1.length ≤ 2 && d2.length ≤ 2 && act.length ≤ 4 && sn ≤ 16
  let p2 := (d0.length != 2 || act.length == 2) &&
            (d0.length != 1 || (act.length ≤ 2 && d 11 != 1 && d 12 != 1))
  let p3 := d0.length != 0 ||
            ((d 11 == 2 && d 12 == 2) || (d 11 == 1 && 3 ≤ d 12) || (d 12 == 1 && 3 ≤ d 11))
  let p4 := chosen.all fun t => (act.filter (fun v => memTri v t)).length ≤ 1
  let p5 := chosen.all fun p => chosen.all fun q =>
    !disjTri p q || (act.filter (fun v => memTri v p || memTri v q)).length ≤ 1
  let p6 := !(d 11 == 2 && d 12 == 2) || chosen.all fun p => chosen.all fun q =>
    !disjTri p q || (memTri 11 p || memTri 11 q || memTri 12 p || memTri 12 q)
  p1 && p2 && p3 && p4 && p5 && p6

def hasLen : Nat → List Tri → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, _ :: xs => hasLen k xs

def filterNext (t : Tri) (newDisj : List Tri) (chosen' : List Tri) : List Tri → List Tri
  | [] => []
  | u :: rest =>
    if linTri t u &&
       !(disjTri t u && newDisj.any (disjTri u)) &&
       degOf chosen' u.a < 5 && degOf chosen' u.b < 5 && degOf chosen' u.c < 5 then
      u :: filterNext t newDisj chosen' rest
    else
      filterNext t newDisj chosen' rest

def dfsGo (k : Nat) (recFn : List Tri → List Tri → Bool) (chosen : List Tri) : List Tri → Bool
  | [] => true
  | t :: rest =>
    if !hasLen k rest then true
    else
      let chosen' := t :: chosen
      let newDisj := (starTri ++ chosen).filter (disjTri t)
      let rest' := filterNext t newDisj chosen' rest
      recFn chosen' rest' && dfsGo k recFn chosen rest

def dfs : Nat → List Tri → List Tri → Bool
  | 0, chosen, _ => checkSol chosen
  | k + 1, chosen, cands => dfsGo k (dfs k) chosen cands

def allTri12 : List Tri :=
  (List.range 12).flatMap fun i =>
    let a := i + 1
    (List.range (12 - a)).flatMap fun j =>
      let b := a + 1 + j
      (List.range (12 - b)).map fun l =>
        let c := b + 1 + l
        ⟨a, b, c⟩

def initCands (fixed : List Tri) : List Tri :=
  allTri12.filter fun t =>
    (starTri ++ fixed).all (linTri t) &&
    alpha2Ok (starTri ++ fixed) t

def fixed1 : List Tri := [⟨1, 3, 5⟩, ⟨7, 9, 11⟩]
def fixed2 : List Tri := [⟨1, 3, 5⟩, ⟨2, 7, 9⟩]

lemma shape1_ok : dfs 6 fixed1 (initCands fixed1) = true := by rfl
lemma shape2_ok : dfs 6 fixed2 (initCands fixed2) = true := by rfl

lemma allTri12_valid : ∀ t ∈ allTri12,
    1 ≤ t.a ∧ t.a < t.b ∧ t.b < t.c ∧ t.c < 13 := by
  intro t ht
  simp only [allTri12, List.mem_flatMap, List.mem_map, List.mem_range] at ht
  rcases ht with ⟨i, hi, j, hj, l, hl, rfl⟩
  dsimp only; omega

lemma allTri12_nodup : allTri12.Nodup := by
  have h1 : (List.range 12).Nodup := List.nodup_range
  rw [allTri12, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ => (List.nodup_range).map (fun l1 l2 h => by injection h; omega), ?_⟩
    exact List.nodup_range.imp fun {j1 j2} hne => by
      intro x hx1 hx2
      simp only [List.mem_map, List.mem_range] at hx1 hx2
      obtain ⟨l1, _, rfl⟩ := hx1; obtain ⟨l2, _, heq⟩ := hx2
      injection heq; omega
  · exact h1.imp fun {i1 i2} hne => by
      intro x hx1 hx2
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx1 hx2
      obtain ⟨j1, _, l1, _, rfl⟩ := hx1; obtain ⟨j2, _, l2, _, heq⟩ := hx2
      injection heq; omega

lemma allTri12_mem (a b c : Fin 13) (ha : 1 ≤ a.1) (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    Tri.mk a.1 b.1 c.1 ∈ allTri12 := by
  revert a b c
  decide

lemma countIn_starTri (v : Fin 13) : countIn v.1 starTri = starDeg v.1 := by
  revert v; decide

lemma countIn_append (v : Nat) (l1 l2 : List Tri) :
    countIn v (l1 ++ l2) = countIn v l1 + countIn v l2 := by
  induction l1 with
  | nil => simp [countIn]
  | cons x xs ih => simp [countIn, ih, Nat.add_assoc]

lemma countIn_perm (v : Nat) {l1 l2 : List Tri} (h : l1.Perm l2) :
    countIn v l1 = countIn v l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [countIn, ih]
  | swap x y l => simp [countIn]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma countIn_pos_of_mem {v : Nat} {t : Tri} {l : List Tri} (ht : t ∈ l) (hv : memTri v t = true) :
    1 ≤ countIn v l := by
  induction l with
  | nil => cases ht
  | cons x xs ih =>
    simp only [List.mem_cons] at ht
    simp only [countIn]
    rcases ht with rfl | hxs
    · rw [hv]; simp only [↓reduceIte]; omega
    · have := ih hxs; omega

lemma hasLen_of_le : ∀ (k : Nat) (l : List Tri), k ≤ l.length → hasLen k l = true
  | 0, _, _ => rfl
  | _ + 1, [], h => by simp at h
  | k + 1, _ :: xs, h => hasLen_of_le k xs (by simp at h; omega)

lemma sublist_filterNext {t : Tri} {newDisj chosen' : List Tri} :
    ∀ {xs rest : List Tri}, xs.Sublist rest →
      (∀ u ∈ xs, linTri t u = true ∧
        (!(disjTri t u && newDisj.any (disjTri u))) = true ∧
        degOf chosen' u.a < 5 ∧ degOf chosen' u.b < 5 ∧ degOf chosen' u.c < 5) →
      xs.Sublist (filterNext t newDisj chosen' rest)
  | [], _, _, _ => List.nil_sublist _
  | u :: us, [], hsub, _ => by cases hsub
  | u :: us, r :: rs, hsub, hok => by
    cases hsub with
    | cons _ hsub' =>
      dsimp only [filterNext]
      split_ifs
      · exact List.Sublist.cons _ (sublist_filterNext hsub' hok)
      · exact sublist_filterNext hsub' hok
    | cons_cons _ hsub' =>
      have hu := hok u (List.mem_cons_self ..)
      have hcond : (linTri t u && !(disjTri t u && newDisj.any (disjTri u)) &&
          decide (degOf chosen' u.a < 5) && decide (degOf chosen' u.b < 5) &&
          decide (degOf chosen' u.c < 5)) = true := by
        simp [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2]
      dsimp only [filterNext]
      rw [if_pos (by simpa using hcond)]
      exact List.Sublist.cons_cons _ (sublist_filterNext hsub' fun x hx => hok x (List.mem_cons_of_mem _ hx))

lemma memTri_a (t : Tri) : memTri t.a t = true := by simp [memTri]
lemma memTri_b (t : Tri) : memTri t.b t = true := by simp [memTri]
lemma memTri_c (t : Tri) : memTri t.c t = true := by simp [memTri]

lemma dfs_sound : ∀ (k : Nat) (chosen cands target : List Tri),
    dfs k chosen cands = true →
    target.length = k →
    target.Sublist cands →
    target.Pairwise (fun x y => linTri x y = true) →
    (∀ v : Nat, degOf (target ++ chosen) v ≤ 5) →
    (∀ x ∈ starTri ++ target ++ chosen, ∀ y ∈ starTri ++ target ++ chosen,
      ∀ z ∈ starTri ++ target ++ chosen,
      disjTri x y = true → disjTri x z = true → disjTri y z = false) →
    ∃ L : List Tri, L.Perm (target ++ chosen) ∧ checkSol L = true := by
  intro k
  induction k with
  | zero =>
    intro chosen cands target h smooth _ _ _ _
    cases target with
    | nil => exact ⟨chosen, List.Perm.refl _, h⟩
    | cons _ _ => simp at smooth
  | succ k ih =>
    intro chosen cands target h hlen hsub hlin hdeg halpha
    cases target with
    | nil => simp at hlen
    | cons t ts =>
      have hts_len : ts.length = k := by simp at hlen; omega
      have hpw := List.pairwise_cons.mp hlin
      have hgo : ∀ (cs : List Tri), dfsGo k (dfs k) chosen cs = true →
          (t :: ts).Sublist cs →
          ∃ L : List Tri, L.Perm ((t :: ts) ++ chosen) ∧ checkSol L = true := by
        intro cs
        induction cs with
        | nil => intro _ hs; cases hs
        | cons r rs ih_cs =>
          intro hcs hs
          have hlen_rs : k ≤ rs.length := by
            cases hs with
            | cons _ hs' =>
              have := hs'.length_le; simp [hts_len] at this; omega
            | cons_cons _ hs' =>
              have := hs'.length_le; omega
          have hhas : hasLen k rs = true := hasLen_of_le k rs hlen_rs
          dsimp only [dfsGo] at hcs
          rw [hhas] at hcs
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcs
          cases hs with
          | cons _ hs' => exact ih_cs hcs.2 hs'
          | cons_cons _ hs' =>
            let chosen' := t :: chosen
            let newDisj := (starTri ++ chosen).filter (disjTri t)
            let rest' := filterNext t newDisj chosen' rs
            have hperm_step : (ts ++ chosen').Perm ((t :: ts) ++ chosen) := by
              change (ts ++ t :: chosen).Perm (t :: (ts ++ chosen))
              exact List.perm_middle
            have hsub_rest' : ts.Sublist rest' := sublist_filterNext hs' fun u hu => by
              refine ⟨hpw.1 u hu, ?_, ?_, ?_, ?_⟩
              · by_cases hdu : disjTri t u = true
                · simp only [hdu, Bool.true_and, Bool.not_eq_true']
                  rw [List.any_eq_false]
                  intro w hw
                  have hw' := List.mem_filter.mp hw
                  have ht_all : t ∈ starTri ++ (t :: ts) ++ chosen := by simp
                  have hu_all : u ∈ starTri ++ (t :: ts) ++ chosen := by simp [hu]
                  have hw_all : w ∈ starTri ++ (t :: ts) ++ chosen := by
                    rcases List.mem_append.mp hw'.1 with h1 | h2
                    · simp [h1]
                    · simp [h2]
                  have hbad := halpha t ht_all u hu_all w hw_all hdu hw'.2
                  simp [hbad]
                · simp [hdu]
              · have hd5 := hdeg u.a
                have hperm_c : countIn u.a (ts ++ chosen') = countIn u.a ((t :: ts) ++ chosen) :=
                  countIn_perm u.a hperm_step
                have hpos : 1 ≤ countIn u.a ts := countIn_pos_of_mem hu (memTri_a u)
                dsimp only [degOf] at hd5 ⊢
                rw [countIn_append] at hperm_c; omega
              · have hd5 := hdeg u.b
                have hperm_c : countIn u.b (ts ++ chosen') = countIn u.b ((t :: ts) ++ chosen) :=
                  countIn_perm u.b hperm_step
                have hpos : 1 ≤ countIn u.b ts := countIn_pos_of_mem hu (memTri_b u)
                dsimp only [degOf] at hd5 ⊢
                rw [countIn_append] at hperm_c; omega
              · have hd5 := hdeg u.c
                have hperm_c : countIn u.c (ts ++ chosen') = countIn u.c ((t :: ts) ++ chosen) :=
                  countIn_perm u.c hperm_step
                have hpos : 1 ≤ countIn u.c ts := countIn_pos_of_mem hu (memTri_c u)
                dsimp only [degOf] at hd5 ⊢
                rw [countIn_append] at hperm_c; omega
            have hdeg' : ∀ v : Nat, degOf (ts ++ chosen') v ≤ 5 := fun v => by
              dsimp only [degOf]; rw [countIn_perm v hperm_step]; exact hdeg v
            have halpha' : ∀ x ∈ starTri ++ ts ++ chosen', ∀ y ∈ starTri ++ ts ++ chosen',
                ∀ z ∈ starTri ++ ts ++ chosen',
                disjTri x y = true → disjTri x z = true → disjTri y z = false := by
              have hmem_sub : ∀ x, x ∈ starTri ++ ts ++ chosen' → x ∈ starTri ++ (t :: ts) ++ chosen := fun x hx => by
                simp only [chosen', List.mem_append, List.mem_cons] at hx ⊢; tauto
              exact fun x hx y hy z hz => halpha x (hmem_sub x hx) y (hmem_sub y hy) z (hmem_sub z hz)
            obtain ⟨L, hLP, hLc⟩ := ih chosen' rest' ts hcs.1 hts_len hsub_rest' hpw.2 hdeg' halpha'
            exact ⟨L, hLP.trans hperm_step, hLc⟩
      exact hgo cands h hsub

/-! ### Translation from `Tri` back to `Finset (Fin 13)` -/

def toBlock (t : Tri) : Block13 :=
  if h : t.a < 13 ∧ t.b < 13 ∧ t.c < 13 then
    {⟨t.a, h.1⟩, ⟨t.b, h.2.1⟩, ⟨t.c, h.2.2⟩}
  else ∅

lemma mem_toBlock_iff (t : Tri) (ha : t.a < 13) (hb : t.b < 13) (hc : t.c < 13) (v : Fin 13) :
    v ∈ toBlock t ↔ memTri v.1 t = true := by
  unfold toBlock memTri
  rw [dif_pos ⟨ha, hb, hc⟩]
  simp only [mem_insert, mem_singleton, Bool.or_eq_true, beq_iff_eq, Fin.ext_iff, or_assoc]

lemma disjTri_iff (t1 t2 : Tri) (h1 : t1.a < 13 ∧ t1.b < 13 ∧ t1.c < 13)
    (h2 : t2.a < 13 ∧ t2.b < 13 ∧ t2.c < 13) :
    disjTri t1 t2 = true ↔ Disjoint (toBlock t1) (toBlock t2) := by
  rw [Finset.disjoint_left]
  constructor
  · intro hd v hv1 hv2
    rw [mem_toBlock_iff t1 h1.1 h1.2.1 h1.2.2] at hv1
    rw [mem_toBlock_iff t2 h2.1 h2.2.1 h2.2.2] at hv2
    unfold disjTri at hd; unfold memTri at hv1
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.or_eq_true, beq_iff_eq] at hd hv1
    rcases hv1 with (h | h) | h <;> rw [h] at hv2 <;> simp_all
  · intro hd
    unfold disjTri
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra h; simp only [Bool.not_eq_false] at h
      exact hd ((mem_toBlock_iff t1 h1.1 h1.2.1 h1.2.2 ⟨t1.a, h1.1⟩).mpr (memTri_a t1))
        ((mem_toBlock_iff t2 h2.1 h2.2.1 h2.2.2 ⟨t1.a, h1.1⟩).mpr h)
    · by_contra h; simp only [Bool.not_eq_false] at h
      exact hd ((mem_toBlock_iff t1 h1.1 h1.2.1 h1.2.2 ⟨t1.b, h1.2.1⟩).mpr (memTri_b t1))
        ((mem_toBlock_iff t2 h2.1 h2.2.1 h2.2.2 ⟨t1.b, h1.2.1⟩).mpr h)
    · by_contra h; simp only [Bool.not_eq_false] at h
      exact hd ((mem_toBlock_iff t1 h1.1 h1.2.1 h1.2.2 ⟨t1.c, h1.2.2⟩).mpr (memTri_c t1))
        ((mem_toBlock_iff t2 h2.1 h2.2.1 h2.2.2 ⟨t1.c, h1.2.2⟩).mpr h)

lemma linTri_of_card_le1 (t1 t2 : Tri)
    (h1 : t1.a < 13 ∧ t1.b < 13 ∧ t1.c < 13) (h1d : t1.a < t1.b ∧ t1.b < t1.c)
    (h2 : t2.a < 13 ∧ t2.b < 13 ∧ t2.c < 13)
    (hcard : (toBlock t1 ∩ toBlock t2).card ≤ 1) :
    linTri t1 t2 = true := by
  unfold linTri
  by_contra h
  simp only [Bool.not_eq_true', Bool.not_eq_false] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  have hmem : ∀ (x : Nat) (hx : x < 13), memTri x t1 = true → memTri x t2 = true →
      (⟨x, hx⟩ : Fin 13) ∈ toBlock t1 ∩ toBlock t2 := fun x hx hx1 hx2 =>
    mem_inter.mpr ⟨(mem_toBlock_iff t1 h1.1 h1.2.1 h1.2.2 _).mpr hx1,
      (mem_toBlock_iff t2 h2.1 h2.2.1 h2.2.2 _).mpr hx2⟩
  rcases h with (⟨ha, hb⟩ | ⟨ha, hc⟩) | ⟨hb, hc⟩
  · have hsub : ({⟨t1.a, h1.1⟩, ⟨t1.b, h1.2.1⟩} : Block13) ⊆ toBlock t1 ∩ toBlock t2 :=
      insert_subset (hmem _ h1.1 (memTri_a t1) ha) (singleton_subset_iff.mpr (hmem _ h1.2.1 (memTri_b t1) hb))
    have hle := (card_le_card hsub).trans hcard
    rw [card_pair (by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega)] at hle; omega
  · have hsub : ({⟨t1.a, h1.1⟩, ⟨t1.c, h1.2.2⟩} : Block13) ⊆ toBlock t1 ∩ toBlock t2 :=
      insert_subset (hmem _ h1.1 (memTri_a t1) ha) (singleton_subset_iff.mpr (hmem _ h1.2.2 (memTri_c t1) hc))
    have hle := (card_le_card hsub).trans hcard
    rw [card_pair (by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega)] at hle; omega
  · have hsub : ({⟨t1.b, h1.2.1⟩, ⟨t1.c, h1.2.2⟩} : Block13) ⊆ toBlock t1 ∩ toBlock t2 :=
      insert_subset (hmem _ h1.2.1 (memTri_b t1) hb) (singleton_subset_iff.mpr (hmem _ h1.2.2 (memTri_c t1) hc))
    have hle := (card_le_card hsub).trans hcard
    rw [card_pair (by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega)] at hle; omega

lemma toBlock_inj_sorted {t1 t2 : Tri}
    (h1 : t1.a < 13 ∧ t1.b < 13 ∧ t1.c < 13) (h1s : t1.a < t1.b ∧ t1.b < t1.c)
    (h2 : t2.a < 13 ∧ t2.b < 13 ∧ t2.c < 13) (h2s : t2.a < t2.b ∧ t2.b < t2.c)
    (heq : toBlock t1 = toBlock t2) : t1 = t2 := by
  have hiff : ∀ x < 13, (x = t1.a ∨ x = t1.b ∨ x = t1.c) ↔ (x = t2.a ∨ x = t2.b ∨ x = t2.c) := fun x hx => by
    have := Finset.ext_iff.mp heq ⟨x, hx⟩
    rw [mem_toBlock_iff t1 h1.1 h1.2.1 h1.2.2, mem_toBlock_iff t2 h2.1 h2.2.1 h2.2.2] at this
    simpa [memTri, or_assoc] using this
  have ha1 := (hiff t1.a h1.1).mp (Or.inl rfl)
  have hb1 := (hiff t1.b h1.2.1).mp (Or.inr (Or.inl rfl))
  have hc1 := (hiff t1.c h1.2.2).mp (Or.inr (Or.inr rfl))
  have ha2 := (hiff t2.a h2.1).mpr (Or.inl rfl)
  have hb2 := (hiff t2.b h2.2.1).mpr (Or.inr (Or.inl rfl))
  have hc2 := (hiff t2.c h2.2.2).mpr (Or.inr (Or.inr rfl))
  cases t1; cases t2; dsimp at *; congr <;> omega

lemma starTri_valid : ∀ t ∈ starTri,
    t.a < 13 ∧ t.b < 13 ∧ t.c < 13 ∧ t.a < t.b ∧ t.b < t.c := by decide

lemma starTri_has_zero : ∀ u ∈ starTri, (0 : Fin 13) ∈ toBlock u := by decide

lemma fixed1_valid : ∀ t ∈ fixed1,
    1 ≤ t.a ∧ t.a < t.b ∧ t.b < t.c ∧ t.c < 13 := by decide

lemma fixed2_valid : ∀ t ∈ fixed2,
    1 ≤ t.a ∧ t.a < t.b ∧ t.b < t.c ∧ t.c < 13 := by decide

/-- Helper: given a normalized `L3` (star at `0`, rays `(1,2),(3,4),(5,6),(7,8),(9,10)`)
containing `fixed1` or `fixed2`, extract all 8 structural bounds from `dfs_sound` + `checkSol`. -/
lemma normalized_struct_bounds (L3 : Finset Block13)
    (hcard3 : ∀ b ∈ L3, b.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hL13 : L3.card = 13)
    (hstar : ∀ t ∈ starTri, toBlock t ∈ L3)
    (hstar_eq : L3.filter (fun b => (0 : Fin 13) ∈ b) = (starTri.map toBlock).toFinset)
    (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (halpha2 : ∀ a ∈ L3, ∀ b ∈ L3, ∀ c ∈ L3, Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (fixed : List Tri)
    (hfixed_ok : dfs 6 fixed (initCands fixed) = true)
    (hfixed_val : ∀ t ∈ fixed, 1 ≤ t.a ∧ t.a < t.b ∧ t.b < t.c ∧ t.c < 13)
    (hfixed_nodup : fixed.Nodup)
    (hfixed_len : fixed.length = 2)
    (hfixed_in : ∀ t ∈ fixed, toBlock t ∈ L3) :
    let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
    let T := L3.filter fun b => (0 : Fin 13) ∉ b
    let OutStar : Block13 := {(11 : Fin 13), (12 : Fin 13)}
    let D0 := Finset.univ.filter fun v : Fin 13 => d3 v = 0
    let D1 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
    let D2 := Finset.univ.filter fun v : Fin 13 => d3 v = 2
    let act := Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2
    D0.card ≤ 2 ∧ D1.card ≤ 2 ∧ D2.card ≤ 2 ∧ act.card ≤ 4 ∧
    (∑ v ∈ act, (7 - 2 * d3 v)) ≤ 16 ∧
    (D0.card = 2 → act.card = 2) ∧
    (D0.card = 1 → act.card ≤ 2 ∧ ∀ w ∈ OutStar, d3 w ≠ 1) ∧
    (D0.card = 0 →
      (∀ w ∈ OutStar, d3 w = 2) ∨
      (∃ u ∈ OutStar, d3 u = 1 ∧ ∀ w ∈ OutStar, w ≠ u → 3 ≤ d3 w)) ∧
    (∀ t ∈ T, (t ∩ act).card ≤ 1) ∧
    (∀ p ∈ T, ∀ q ∈ T, Disjoint p q → ((p ∪ q) ∩ act).card ≤ 1) ∧
    ((∀ w ∈ OutStar, d3 w = 2) → ∀ p ∈ T, ∀ q ∈ T, Disjoint p q → ((p ∪ q) ∩ OutStar).Nonempty) := by
  intro d3 T OutStar D0 D1 D2 act
  have hstar_card : (L3.filter fun b => (0 : Fin 13) ∈ b).card = 5 := by
    rw [hstar_eq]; decide
  have hT8 : T.card = 8 := by
    have hsp := card_filter_add_card_filter_not (s := L3) (p := fun b => (0 : Fin 13) ∈ b)
    rw [hL13, hstar_card] at hsp; change 5 + T.card = 13 at hsp; omega
  have hfixed_T : ∀ t ∈ fixed, toBlock t ∈ T := fun t ht => by
    refine mem_filter.mpr ⟨hfixed_in t ht, fun h0 => ?_⟩
    have hv := hfixed_val t ht
    rw [mem_toBlock_iff t (by omega) (by omega) hv.2.2.2] at h0
    simp [memTri] at h0; omega
  -- Every b ∈ T has a unique sorted Tri representation in allTri12!
  have hT_repr : ∀ b ∈ T, ∃ t ∈ allTri12, toBlock t = b := fun b hb => by
    have hb3 : b.card = 3 := hcard3 b (mem_filter.mp hb).1
    have hb0 : (0 : Fin 13) ∉ b := (mem_filter.mp hb).2
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hb3
    have hmk : ∀ (p q r : Fin 13), p.1 < q.1 → q.1 < r.1 →
        ({p, q, r} : Block13) = {x, y, z} → ∃ t ∈ allTri12, toBlock t = {x, y, z} := fun p q r hpq hqr heq => by
      have hp1 : 1 ≤ p.1 := by
        by_contra h0; push Not at h0
        have hp0 : p = 0 := Fin.ext (by omega)
        exact hb0 (heq ▸ hp0 ▸ mem_insert_self _ _)
      refine ⟨⟨p.1, q.1, r.1⟩, allTri12_mem p q r hp1 hpq hqr, ?_⟩
      rw [← heq]; ext w
      rw [mem_toBlock_iff _ p.2 q.2 r.2]
      simp [memTri, Fin.ext_iff, or_assoc]
    have h1 : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
    have h2 : x.1 ≠ z.1 := fun h => hxz (Fin.ext h)
    have h3 : y.1 ≠ z.1 := fun h => hyz (Fin.ext h)
    rcases lt_or_gt_of_ne h1 with hxy' | hyx'
    · rcases lt_or_gt_of_ne h3 with hyz' | hzy'
      · exact hmk x y z hxy' hyz' rfl
      · rcases lt_or_gt_of_ne h2 with hxz' | hzx'
        · exact hmk x z y hxz' hzy' (by ext w; simp; tauto)
        · exact hmk z x y hzx' hxy' (by ext w; simp; tauto)
    · rcases lt_or_gt_of_ne h2 with hxz' | hzx'
      · exact hmk y x z hyx' hxz' (by ext w; simp; tauto)
      · rcases lt_or_gt_of_ne h3 with hyz' | hzy'
        · exact hmk y z x hyz' hzx' (by ext w; simp; tauto)
        · exact hmk z y x hzy' hyx' (by ext w; simp; tauto)
  let fixedSet : Finset Block13 := (fixed.map toBlock).toFinset
  have hfixedSet_sub : fixedSet ⊆ T := by
    intro b hb
    rw [List.mem_toFinset, List.mem_map] at hb
    obtain ⟨t, ht, rfl⟩ := hb; exact hfixed_T t ht
  have hfixedSet_card : fixedSet.card = 2 := by
    rw [List.toFinset_card_of_nodup]
    · rw [List.length_map, hfixed_len]
    · exact hfixed_nodup.map_on fun t1 h1 t2 h2 heq => by
        have v1 := hfixed_val t1 h1; have v2 := hfixed_val t2 h2
        exact toBlock_inj_sorted ⟨by omega, by omega, v1.2.2.2⟩ ⟨v1.2.1, v1.2.2.1⟩
          ⟨by omega, by omega, v2.2.2.2⟩ ⟨v2.2.1, v2.2.2.1⟩ heq
  let target : List Tri := (initCands fixed).filter fun t => toBlock t ∈ T \ fixedSet
  have htarget_sub : target.Sublist (initCands fixed) := List.filter_sublist
  have htarget_nodup : target.Nodup :=
    (allTri12_nodup.filter _).filter _
  have htarget_val : ∀ t ∈ target, 1 ≤ t.a ∧ t.a < t.b ∧ t.b < t.c ∧ t.c < 13 := fun t ht =>
    allTri12_valid t (List.mem_filter.mp (List.mem_filter.mp ht).1).1
  have htarget_in_T : ∀ t ∈ target, toBlock t ∈ T \ fixedSet := fun t ht =>
    of_decide_eq_true (List.mem_filter.mp ht).2
  -- Show every b ∈ T \ fixedSet is toBlock t for some t ∈ target!
  have hT_diff_in_target : ∀ b ∈ T \ fixedSet, ∃ t ∈ target, toBlock t = b := fun b hb => by
    obtain ⟨t, ht_all, htb⟩ := hT_repr b (mem_sdiff.mp hb).1
    have htv := allTri12_valid t ht_all
    have hbL : toBlock t ∈ L3 := htb.symm ▸ (mem_filter.mp (mem_sdiff.mp hb).1).1
    have hb0 : (0 : Fin 13) ∉ toBlock t := htb.symm ▸ (mem_filter.mp (mem_sdiff.mp hb).1).2
    have hnot_sf : ∀ u ∈ starTri ++ fixed, toBlock t ≠ toBlock u := fun u hu heq => by
      rcases List.mem_append.mp hu with hs | hf
      · exact hb0 (heq ▸ starTri_has_zero u hs)
      · exact (mem_sdiff.mp hb).2 (htb ▸ heq ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hf, rfl⟩))
    have ht_init : t ∈ initCands fixed := by
      refine List.mem_filter.mpr ⟨ht_all, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
      · rw [List.all_eq_true]
        intro u hu
        have huL : toBlock u ∈ L3 := by
          rcases List.mem_append.mp hu with hs | hf
          · exact hstar u hs
          · exact hfixed_in u hf
        have huv : u.a < 13 ∧ u.b < 13 ∧ u.c < 13 := by
          rcases List.mem_append.mp hu with hs | hf
          · have v := starTri_valid u hs; exact ⟨v.1, v.2.1, v.2.2.1⟩
          · have v := hfixed_val u hf; exact ⟨by omega, by omega, v.2.2.2⟩
        exact linTri_of_card_le1 t u ⟨by omega, by omega, htv.2.2.2⟩ ⟨htv.2.1, htv.2.2.1⟩ huv
          (hlin (toBlock t) hbL (toBlock u) huL (hnot_sf u hu))
      · unfold alpha2Ok
        rw [Bool.not_eq_true']
        by_contra hdp; simp only [Bool.not_eq_false] at hdp
        -- Extract two disjoint triples u, w from (starTri ++ fixed).filter (disjTri t)!
        have hex_pair : ∀ (l : List Tri), hasDisjPair l = true → ∃ u ∈ l, ∃ w ∈ l, disjTri u w = true := by
          intro l
          induction l with
          | nil => intro h; simp [hasDisjPair] at h
          | cons x xs ih =>
            intro h; simp only [hasDisjPair, Bool.or_eq_true] at h
            rcases h with h1 | h2
            · rw [List.any_eq_true] at h1; obtain ⟨w, hw, hdw⟩ := h1
              exact ⟨x, List.mem_cons_self .., w, List.mem_cons_of_mem _ hw, hdw⟩
            · obtain ⟨u, hu, w, hw, hduw⟩ := ih h2
              exact ⟨u, List.mem_cons_of_mem _ hu, w, List.mem_cons_of_mem _ hw, hduw⟩
        obtain ⟨u, hu, w, hw, hduw⟩ := hex_pair _ hdp
        have hu' := List.mem_filter.mp hu; have hw' := List.mem_filter.mp hw
        have hmemL : ∀ x ∈ starTri ++ fixed, toBlock x ∈ L3 ∧ (x.a < 13 ∧ x.b < 13 ∧ x.c < 13) := fun x hx => by
          rcases List.mem_append.mp hx with hs | hf
          · have v := starTri_valid x hs; exact ⟨hstar x hs, v.1, v.2.1, v.2.2.1⟩
          · have v := hfixed_val x hf; exact ⟨hfixed_in x hf, by omega, by omega, v.2.2.2⟩
        have huL := hmemL u hu'.1; have hwL := hmemL w hw'.1
        exact halpha2 (toBlock t) hbL (toBlock u) huL.1 (toBlock w) hwL.1
          ((disjTri_iff t u ⟨by omega, by omega, htv.2.2.2⟩ huL.2).mp hu'.2)
          ((disjTri_iff t w ⟨by omega, by omega, htv.2.2.2⟩ hwL.2).mp hw'.2)
          ((disjTri_iff u w huL.2 hwL.2).mp hduw)
    exact ⟨t, List.mem_filter.mpr ⟨ht_init, decide_eq_true (htb.symm ▸ hb)⟩, htb⟩
  -- Hence (target ++ fixed).map toBlock is a bijection with T!
  have htarget_len : target.length = 6 := by
    have himg : (target.map toBlock).toFinset = T \ fixedSet := by
      ext b; rw [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact htarget_in_T t ht
      · exact hT_diff_in_target b
    have hnd_map : (target.map toBlock).Nodup := htarget_nodup.map_on fun t1 h1 t2 h2 heq => by
      have v1 := htarget_val t1 h1; have v2 := htarget_val t2 h2
      exact toBlock_inj_sorted ⟨by omega, by omega, v1.2.2.2⟩ ⟨v1.2.1, v1.2.2.1⟩
        ⟨by omega, by omega, v2.2.2.2⟩ ⟨v2.2.1, v2.2.2.1⟩ heq
    have hc := congrArg Finset.card himg
    rw [List.toFinset_card_of_nodup hnd_map, List.length_map, card_sdiff_of_subset hfixedSet_sub, hT8, hfixedSet_card] at hc
    omega
  -- Verify all hypotheses of dfs_sound!
  have hall_in_T : ∀ t ∈ target ++ fixed, toBlock t ∈ T ∧ (1 ≤ t.a ∧ t.a < t.b ∧ t.b < t.c ∧ t.c < 13) := fun t ht => by
    rcases List.mem_append.mp ht with h1 | h2
    · exact ⟨(mem_sdiff.mp (htarget_in_T t h1)).1, htarget_val t h1⟩
    · exact ⟨hfixed_T t h2, hfixed_val t h2⟩
  have htf_nodup : (target ++ fixed).Nodup := by
    rw [List.nodup_append]
    refine ⟨htarget_nodup, hfixed_nodup, fun t1 h1 t2 h2 heq => ?_⟩
    subst heq
    exact (mem_sdiff.mp (htarget_in_T t1 h1)).2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t1, h2, rfl⟩))
  have htf_img : ((target ++ fixed).map toBlock).toFinset = T := by
    ext b; rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact (hall_in_T t ht).1
    · intro hb
      by_cases hf : b ∈ fixedSet
      · rw [List.mem_toFinset, List.mem_map] at hf
        obtain ⟨t, ht, rfl⟩ := hf; exact ⟨t, List.mem_append_right _ ht, rfl⟩
      · obtain ⟨t, ht, rfl⟩ := hT_diff_in_target b (mem_sdiff.mpr ⟨hb, hf⟩)
        exact ⟨t, List.mem_append_left _ ht, rfl⟩
  have htf_map_nodup : ((target ++ fixed).map toBlock).Nodup := htf_nodup.map_on fun t1 h1 t2 h2 heq => by
    have v1 := (hall_in_T t1 h1).2; have v2 := (hall_in_T t2 h2).2
    exact toBlock_inj_sorted ⟨by omega, by omega, v1.2.2.2⟩ ⟨v1.2.1, v1.2.2.1⟩
      ⟨by omega, by omega, v2.2.2.2⟩ ⟨v2.2.1, v2.2.2.1⟩ heq
  -- Prove degOf (target ++ fixed) v.1 = d3 v for all v : Fin 13!
  have hdeg_eq : ∀ v : Fin 13, degOf (target ++ fixed) v.1 = d3 v := fun v => by
    have hsplit : d3 v = ((L3.filter fun b => (0 : Fin 13) ∈ b).filter fun b => v ∈ b).card +
        (T.filter fun b => v ∈ b).card := by
      dsimp only [d3, T]
      rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun b h1 h2 => by
        have h2' := (mem_filter.mp h2).1
        have h1' := (mem_filter.mp h1).1
        exact (mem_filter.mp h2').2 (mem_filter.mp h1').2)]
      congr 1; ext b; simp only [mem_union, mem_filter]; tauto
    have hcount_list : ∀ (l : List Tri), (∀ t ∈ l, t.a < 13 ∧ t.b < 13 ∧ t.c < 13) →
        (l.map toBlock).Nodup →
        countIn v.1 l = ((l.map toBlock).toFinset.filter fun b => v ∈ b).card := by
      intro l
      induction l with
      | nil => intros; simp [countIn]
      | cons x xs ih =>
        intro hval hnd
        have hx := hval x (List.mem_cons_self ..)
        have hxs := fun t ht => hval t (List.mem_cons_of_mem _ ht)
        have hnd' := List.nodup_cons.mp hnd
        have hnot : toBlock x ∉ (xs.map toBlock).toFinset := by
          rw [List.mem_toFinset]; exact hnd'.1
        simp only [countIn, List.map_cons, List.toFinset_cons]
        rw [ih hxs hnd'.2]
        rw [filter_insert]
        by_cases hvx : v ∈ toBlock x
        · rw [if_pos hvx, card_insert_of_notMem (fun h => hnot (mem_filter.mp h).1)]
          rw [(mem_toBlock_iff x hx.1 hx.2.1 hx.2.2 v).mp hvx]; simp only [↓reduceIte]; omega
        · rw [if_neg hvx]
          have hmf : memTri v.1 x = false := by
            by_contra ht; simp only [Bool.not_eq_false] at ht
            exact hvx ((mem_toBlock_iff x hx.1 hx.2.1 hx.2.2 v).mpr ht)
          rw [hmf]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    have hstar_nd : (starTri.map toBlock).Nodup := by decide
    have h1 := hcount_list starTri (fun t ht => let v := starTri_valid t ht; ⟨v.1, v.2.1, v.2.2.1⟩) hstar_nd
    have h2 := hcount_list (target ++ fixed) (fun t ht => let v := (hall_in_T t ht).2; ⟨by omega, by omega, v.2.2.2⟩) htf_map_nodup
    rw [countIn_starTri v, ← hstar_eq] at h1
    rw [htf_img] at h2
    dsimp only [degOf]; omega
  -- Apply dfs_sound!
  obtain ⟨L, hLPerm, hLcheck⟩ := dfs_sound 6 fixed (initCands fixed) target hfixed_ok htarget_len htarget_sub
    (by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have h1 := htarget_val target[i] (List.getElem_mem hi)
      have h2 := htarget_val target[j] (List.getElem_mem hj)
      have hne : toBlock target[i] ≠ toBlock target[j] := fun heq => by
        have ht_eq := toBlock_inj_sorted ⟨by omega, by omega, h1.2.2.2⟩ ⟨h1.2.1, h1.2.2.1⟩
          ⟨by omega, by omega, h2.2.2.2⟩ ⟨h2.2.1, h2.2.2.1⟩ heq
        have := (List.nodup_iff_injective_getElem.mp htarget_nodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) ht_eq
        simp at this; omega
      exact linTri_of_card_le1 _ _ ⟨by omega, by omega, h1.2.2.2⟩ ⟨h1.2.1, h1.2.2.1⟩
        ⟨by omega, by omega, h2.2.2.2⟩
        (hlin _ (mem_filter.mp (mem_sdiff.mp (htarget_in_T _ (List.getElem_mem hi))).1).1
              _ (mem_filter.mp (mem_sdiff.mp (htarget_in_T _ (List.getElem_mem hj))).1).1 hne))
    (fun v => by
      by_cases hv : v < 13
      · rw [show v = (⟨v, hv⟩ : Fin 13).1 from rfl, hdeg_eq ⟨v, hv⟩]; exact hd5 ⟨v, hv⟩
      · have hc0 : countIn v (target ++ fixed) = 0 := by
          have : ∀ l : List Tri, (∀ t ∈ l, t.a < 13 ∧ t.b < 13 ∧ t.c < 13) → countIn v l = 0 := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons x xs ih =>
              intro h; have hx := h x (List.mem_cons_self ..)
              have hm : memTri v x = false := by
                simp only [memTri, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
              simp [countIn, hm, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
          exact this _ fun t ht => let q := (hall_in_T t ht).2; ⟨by omega, by omega, q.2.2.2⟩
        dsimp only [degOf, starDeg]; rw [hc0]; split_ifs <;> omega)
    (fun x hx y hy z hz hxy hxz => by
      have hmemL : ∀ u ∈ starTri ++ target ++ fixed, toBlock u ∈ L3 ∧ (u.a < 13 ∧ u.b < 13 ∧ u.c < 13) := fun u hu => by
        rw [List.append_assoc] at hu
        rcases List.mem_append.mp hu with hs | htf
        · have v := starTri_valid u hs; exact ⟨hstar u hs, v.1, v.2.1, v.2.2.1⟩
        · have v := hall_in_T u htf; exact ⟨(mem_filter.mp v.1).1, by omega, by omega, v.2.2.2.2⟩
      have hxL := hmemL x hx; have hyL := hmemL y hy; have hzL := hmemL z hz
      by_contra hyz; simp only [Bool.not_eq_false] at hyz
      exact halpha2 (toBlock x) hxL.1 (toBlock y) hyL.1 (toBlock z) hzL.1
        ((disjTri_iff x y hxL.2 hyL.2).mp hxy)
        ((disjTri_iff x z hxL.2 hzL.2).mp hxz)
        ((disjTri_iff y z hyL.2 hzL.2).mp hyz))
  -- Unpack checkSol L = true using hdegL and L.Perm (target ++ fixed)!
  have hdegL : ∀ v : Fin 13, degOf L v.1 = d3 v := fun v => by
    dsimp only [degOf]; rw [countIn_perm v.1 hLPerm]; exact hdeg_eq v
  have hL_val : ∀ t ∈ L, t.a < 13 ∧ t.b < 13 ∧ t.c < 13 := fun t ht => by
    have := (hall_in_T t (hLPerm.subset ht)).2; exact ⟨by omega, by omega, this.2.2.2⟩
  have hL_T_iff : ∀ b : Block13, b ∈ T ↔ ∃ t ∈ L, toBlock t = b := fun b => by
    rw [← htf_img, List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨t, hLPerm.symm.subset ht, h⟩, fun ⟨t, ht, h⟩ => ⟨t, hLPerm.subset ht, h⟩⟩
  -- Helper: relate (vs.filter p).length to (Finset.univ.filter p').card!
  have hvs_eq : ∀ (p : Fin 13 → Bool),
      (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat).filter (fun n => if h : n < 13 then p ⟨n, h⟩ else false)).length =
      (Finset.univ.filter fun v : Fin 13 => p v = true).card := fun p => by
    have hmap : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat) =
        (List.finRange 13).map Fin.val := by decide
    rw [hmap, List.filter_map, List.length_map]
    have hfn : ((fun n => if h : n < 13 then p ⟨n, h⟩ else false) ∘ Fin.val) = p := by
      funext v; simp [v.2]
    rw [hfn]
    have hnd : ((List.finRange 13).filter p).Nodup := (List.nodup_finRange 13).filter p
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext v; simp
  have hvs_filter_eq : ∀ (f : Nat → Bool) (g : Fin 13 → Bool),
      (∀ v : Fin 13, f v.1 = g v) →
      (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat).filter f).length =
      (Finset.univ.filter fun v : Fin 13 => g v = true).card := fun f g hfg => by
    rw [← hvs_eq g]
    congr 1
    apply List.filter_congr
    intro n hn
    have hn13 : n < 13 := by simp at hn; omega
    simp [hn13, hfg ⟨n, hn13⟩]
  -- Extract each boolean conjunct from checkSol L = true!
  dsimp only [checkSol] at hLcheck
  simp only [Bool.and_eq_true] at hLcheck
  rcases hLcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd0c, hd1c⟩, hd2c⟩, hactc⟩, hsnc⟩, ⟨hp2a, hp2b⟩⟩, hp3⟩, hp4⟩, hp5⟩, hp6⟩
  simp only [decide_eq_true_eq] at hd0c hd1c hd2c hactc hsnc
  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hp2a hp2b hp3
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hp6
  have hD0_eq : (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat).filter fun v => degOf L v == 0).length =
      D0.card := by
    simpa [D0] using hvs_filter_eq (fun v => degOf L v == 0) (fun v => decide (d3 v = 0))
      (fun v => by rw [hdegL v]; by_cases h : d3 v = 0 <;> simp [h])
  have hD1_eq : (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat).filter fun v => degOf L v == 1).length =
      D1.card := by
    simpa [D1] using hvs_filter_eq (fun v => degOf L v == 1) (fun v => decide (d3 v = 1))
      (fun v => by rw [hdegL v]; by_cases h : d3 v = 1 <;> simp [h])
  have hD2_eq : (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat).filter fun v => degOf L v == 2).length =
      D2.card := by
    simpa [D2] using hvs_filter_eq (fun v => degOf L v == 2) (fun v => decide (d3 v = 2))
      (fun v => by rw [hdegL v]; by_cases h : d3 v = 2 <;> simp [h])
  have hact_eq : (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat).filter fun v => decide (degOf L v ≤ 2)).length =
      act.card := by
    simpa [act] using hvs_filter_eq (fun v => decide (degOf L v ≤ 2)) (fun v => decide (d3 v ≤ 2))
      (fun v => by simp [hdegL v])
  -- Relate sn foldl to Finset.sum!
  have hsn_eq : ((([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat).filter fun v => decide (degOf L v ≤ 2)).foldl
      (fun acc v => acc + (7 - 2 * degOf L v)) 0) =
      ∑ v ∈ act, (7 - 2 * d3 v) := by
    have hfold_sum : ∀ (l : List Nat) (f : Nat → Nat) (init : Nat),
        l.foldl (fun acc v => acc + f v) init = init + (l.map f).sum := by
      intro l f
      induction l with
      | nil => intro init; simp
      | cons x xs ih => intro init; simp [ih, Nat.add_assoc]
    rw [hfold_sum, Nat.zero_add]
    have hmap : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat) =
        (List.finRange 13).map Fin.val := by decide
    rw [hmap, List.filter_map, List.map_map]
    have hcongr1 : (List.finRange 13).filter ((fun v => decide (degOf L v ≤ 2)) ∘ Fin.val) =
        (List.finRange 13).filter (fun v : Fin 13 => decide (d3 v ≤ 2)) :=
      List.filter_congr fun v _ => by simp [hdegL v]
    rw [hcongr1]
    have hcongr2 : List.map ((fun v => 7 - 2 * degOf L v) ∘ Fin.val)
          ((List.finRange 13).filter (fun v : Fin 13 => decide (d3 v ≤ 2))) =
        List.map (fun v : Fin 13 => 7 - 2 * d3 v)
          ((List.finRange 13).filter (fun v : Fin 13 => decide (d3 v ≤ 2))) :=
      List.map_congr_left fun v _ => by simp [hdegL v]
    rw [hcongr2]
    have hnd := (List.nodup_finRange 13).filter (fun v : Fin 13 => decide (d3 v ≤ 2))
    rw [← List.sum_toFinset (fun v : Fin 13 => 7 - 2 * d3 v) hnd]
    congr 1; ext v; simp [act]
  have hd11 : degOf L 11 = d3 ⟨11, by omega⟩ := hdegL ⟨11, by omega⟩
  have hd12 : degOf L 12 = d3 ⟨12, by omega⟩ := hdegL ⟨12, by omega⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h2; rw [← hD0_eq] at h2; rw [← hact_eq]; rcases hp2a with h | h; exact absurd h2 h; exact h
  · intro h1; rw [← hD0_eq] at h1
    rcases hp2b with h | ⟨⟨hact2, h11⟩, h12⟩
    · exact absurd h1 h
    · refine ⟨by omega, fun w hw => ?_⟩
      simp only [OutStar, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · change d3 ⟨11, by omega⟩ ≠ 1; omega
      · change d3 ⟨12, by omega⟩ ≠ 1; omega
  · intro h0; rw [← hD0_eq] at h0
    rcases hp3 with h | ((⟨h11, h12⟩ | ⟨h11, h12⟩) | ⟨h12, h11⟩)
    · exact absurd h0 h
    · left; intro w hw; simp only [OutStar, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · change d3 ⟨11, by omega⟩ = 2; omega
      · change d3 ⟨12, by omega⟩ = 2; omega
    · right; refine ⟨⟨11, by omega⟩, mem_insert_self _ _, by omega, fun w hw hne => ?_⟩
      simp only [OutStar, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact absurd rfl hne
      · change 3 ≤ d3 ⟨12, by omega⟩; omega
    · right; refine ⟨⟨12, by omega⟩, mem_insert_of_mem (mem_singleton_self _), by omega, fun w hw hne => ?_⟩
      simp only [OutStar, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · change 3 ≤ d3 ⟨11, by omega⟩; omega
      · exact absurd rfl hne
  · intro b hb
    obtain ⟨t, htL, rfl⟩ := (hL_T_iff b).mp hb
    have htv := hL_val t htL
    have hpt : (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat).filter
        (fun v => memTri v t && decide (degOf L v ≤ 2))).length ≤ 1 := by
      have := List.all_eq_true.mp hp4 t htL
      simp only [decide_eq_true_eq] at this
      rw [← List.filter_filter]; exact this
    have hcard_eq := hvs_filter_eq (fun v => memTri v t && decide (degOf L v ≤ 2))
      (fun v : Fin 13 => decide (v ∈ toBlock t ∩ act))
      (fun v => by
        simp only [act, mem_inter, mem_filter, mem_univ, true_and, mem_toBlock_iff t htv.1 htv.2.1 htv.2.2,
          hdegL v]
        by_cases h1 : d3 v ≤ 2 <;> by_cases h2 : memTri v.1 t = true <;> simp [h1, h2])
    have heq2 : (Finset.univ.filter fun v : Fin 13 => decide (v ∈ toBlock t ∩ act) = true) =
        toBlock t ∩ act := by ext v; simp
    rw [heq2] at hcard_eq; omega
  · intro p hp q hq hdpq
    obtain ⟨tp, htpL, rfl⟩ := (hL_T_iff p).mp hp
    obtain ⟨tq, htqL, rfl⟩ := (hL_T_iff q).mp hq
    have hpv := hL_val tp htpL; have hqv := hL_val tq htqL
    have hdt : disjTri tp tq = true := (disjTri_iff tp tq hpv hqv).mpr hdpq
    have hpt : (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat).filter
        (fun v => (memTri v tp || memTri v tq) && decide (degOf L v ≤ 2))).length ≤ 1 := by
      have := List.all_eq_true.mp (List.all_eq_true.mp hp5 tp htpL) tq htqL
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, hdt,
        Bool.true_eq_false, false_or] at this
      rw [← List.filter_filter]; exact this
    have hcard_eq := hvs_filter_eq (fun v => (memTri v tp || memTri v tq) && decide (degOf L v ≤ 2))
      (fun v : Fin 13 => decide (v ∈ (toBlock tp ∪ toBlock tq) ∩ act))
      (fun v => by
        simp only [act, mem_inter, mem_union, mem_filter, mem_univ, true_and,
          mem_toBlock_iff tp hpv.1 hpv.2.1 hpv.2.2, mem_toBlock_iff tq hqv.1 hqv.2.1 hqv.2.2, hdegL v]
        by_cases h1 : d3 v ≤ 2 <;> by_cases h2 : memTri v.1 tp = true <;> by_cases h3 : memTri v.1 tq = true <;>
          simp [h1, h2, h3])
    have heq2 : (Finset.univ.filter fun v : Fin 13 => decide (v ∈ (toBlock tp ∪ toBlock tq) ∩ act) = true) =
        (toBlock tp ∪ toBlock tq) ∩ act := by ext v; simp
    rw [heq2] at hcard_eq; omega
  · intro hout2 p hp q hq hdpq
    have h11 : degOf L 11 = 2 := by rw [hd11]; exact hout2 ⟨11, by omega⟩ (mem_insert_self _ _)
    have h12 : degOf L 12 = 2 := by rw [hd12]; exact hout2 ⟨12, by omega⟩ (mem_insert_of_mem (mem_singleton_self _))
    rcases hp6 with hnot | hall
    · exfalso; rw [Bool.and_eq_false_iff] at hnot
      rcases hnot with h | h <;> simp [h11, h12] at h
    · obtain ⟨tp, htpL, rfl⟩ := (hL_T_iff p).mp hp
      obtain ⟨tq, htqL, rfl⟩ := (hL_T_iff q).mp hq
      have hpv := hL_val tp htpL; have hqv := hL_val tq htqL
      have hdt : disjTri tp tq = true := (disjTri_iff tp tq hpv hqv).mpr hdpq
      have hhit := List.all_eq_true.mp (List.all_eq_true.mp hall tp htpL) tq htqL
      simp only [Bool.or_eq_true, Bool.not_eq_true', hdt, Bool.true_eq_false, false_or] at hhit
      rcases hhit with ((h | h) | h) | h
      · exact ⟨⟨11, by omega⟩, mem_inter.mpr ⟨mem_union_left _ ((mem_toBlock_iff tp hpv.1 hpv.2.1 hpv.2.2 _).mpr h), mem_insert_self _ _⟩⟩
      · exact ⟨⟨11, by omega⟩, mem_inter.mpr ⟨mem_union_right _ ((mem_toBlock_iff tq hqv.1 hqv.2.1 hqv.2.2 _).mpr h), mem_insert_self _ _⟩⟩
      · exact ⟨⟨12, by omega⟩, mem_inter.mpr ⟨mem_union_left _ ((mem_toBlock_iff tp hpv.1 hpv.2.1 hpv.2.2 _).mpr h), mem_insert_of_mem (mem_singleton_self _)⟩⟩
      · exact ⟨⟨12, by omega⟩, mem_inter.mpr ⟨mem_union_right _ ((mem_toBlock_iff tq hqv.1 hqv.2.1 hqv.2.2 _).mpr h), mem_insert_of_mem (mem_singleton_self _)⟩⟩

end E19H3Alpha2DFS


/-!
# Complete Closer for `BASE.H2.R1.H3.R1.H3` (`|L3| = 13, Δ_3 = 5, ¬ K_7, ¬ 3STAR, α(L3) ≤ 2`)

1. `alpha2_struct_bounds`: normalizes any `|L3| = 13, Δ_3 = 5, ¬ K_7, α(L3) ≤ 2` hypergraph
   into Shape 1 (`{1,3,5},{7,9,11}`) or Shape 2 (`{1,3,5},{2,7,9}`) via `Equiv.Perm (Fin 13)`
   and transports all 8 structural bounds from `normalized_struct_bounds`.
2. `avail_lb_l3_nbr`: general `L3`-neighbor availability lower bound (`12 - 2*d3(v) - (|Sc|-1)`).
3. `close_of_k7_alpha2`: proves `False` via `exists_7color_6x6_3_of_alpha2`,
   `exists_global_balanced_schedule` on `Fin 5`, and `close_of_k7_exact_sched`.
-/

namespace E19H3Alpha2Norm

open Finset E19BatchAEngine E19H1Infra E19H1Closers1 E19H3Alpha2 E19H3Alpha2DFS
open scoped Classical


private lemma starTri_toFinset_eq : (starTri.map toBlock).toFinset =
    Finset.univ.image (fun r : Fin 5 => ({(0 : Fin 13), ⟨2 * r.1 + 1, by omega⟩, ⟨2 * r.1 + 2, by omega⟩} : Block13)) := by
  decide

private lemma toBlock_135 :
    ({⟨2 * (0 : Fin 5).1 + 1, by omega⟩, ⟨2 * (1 : Fin 5).1 + 1, by omega⟩, ⟨2 * (2 : Fin 5).1 + 1, by omega⟩} : Block13) =
    toBlock ⟨1, 3, 5⟩ := by decide

private lemma toBlock_7911 :
    ({⟨2 * (3 : Fin 5).1 + 1, by omega⟩, ⟨2 * (4 : Fin 5).1 + 1, by omega⟩, (11 : Fin 13)} : Block13) =
    toBlock ⟨7, 9, 11⟩ := by decide

private lemma toBlock_279 :
    ({⟨2 * (0 : Fin 5).1 + 2, by omega⟩, ⟨2 * (3 : Fin 5).1 + 1, by omega⟩, ⟨2 * (4 : Fin 5).1 + 1, by omega⟩} : Block13) =
    toBlock ⟨2, 7, 9⟩ := by decide

/-! ### Helper 1: Transport `normalized_struct_bounds` through an `Equiv.Perm (Fin 13)` -/

private lemma transport_struct_bounds (L3 : Finset Block13)
    (hcard3 : ∀ b ∈ L3, b.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hL13 : L3.card = 13)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (_hsOf_mem : ∀ c, sOf c ∈ L3) (_hsOf_v0 : ∀ c, v0 ∈ sOf c) (_hsOf_inj : Function.Injective sOf)
    (_hStar_eq : L3.filter (fun b => v0 ∈ b) = Finset.univ.image sOf)
    (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (halpha2 : ∀ a ∈ L3, ∀ b ∈ L3, ∀ c ∈ L3, Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (π : Equiv.Perm (Fin 13))
    (hπ_v0 : π v0 = 0)
    (hπ_star : (L3.image (fun b => b.image π)).filter (fun b => (0 : Fin 13) ∈ b) =
      (starTri.map toBlock).toFinset)
    (hπ_out : ((Finset.univ.erase v0) \ Finset.univ.biUnion fun c : Fin 5 => (sOf c).erase v0).image π =
      {(11 : Fin 13), (12 : Fin 13)})
    (fixed : List Tri)
    (hfixed_ok : dfs 6 fixed (initCands fixed) = true)
    (hfixed_val : ∀ t ∈ fixed, 1 ≤ t.a ∧ t.a < t.b ∧ t.b < t.c ∧ t.c < 13)
    (hfixed_nodup : fixed.Nodup)
    (hfixed_len : fixed.length = 2)
    (hfixed_in : ∀ t ∈ fixed, toBlock t ∈ L3.image (fun b => b.image π)) :
    let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
    let T := L3.filter fun b => v0 ∉ b
    let OutStar : Block13 := (Finset.univ.erase v0) \ Finset.univ.biUnion fun c : Fin 5 => (sOf c).erase v0
    let D0 := Finset.univ.filter fun v : Fin 13 => d3 v = 0
    let D1 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
    let D2 := Finset.univ.filter fun v : Fin 13 => d3 v = 2
    let act := Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2
    D0.card ≤ 2 ∧ D1.card ≤ 2 ∧ D2.card ≤ 2 ∧ act.card ≤ 4 ∧
    (∑ v ∈ act, (7 - 2 * d3 v)) ≤ 16 ∧
    (D0.card = 2 → act.card = 2) ∧
    (D0.card = 1 → act.card ≤ 2 ∧ ∀ w ∈ OutStar, d3 w ≠ 1) ∧
    (D0.card = 0 →
      (∀ w ∈ OutStar, d3 w = 2) ∨
      (∃ u ∈ OutStar, d3 u = 1 ∧ ∀ w ∈ OutStar, w ≠ u → 3 ≤ d3 w)) ∧
    (∀ t ∈ T, (t ∩ act).card ≤ 1) ∧
    (∀ p ∈ T, ∀ q ∈ T, Disjoint p q → ((p ∪ q) ∩ act).card ≤ 1) ∧
    ((∀ w ∈ OutStar, d3 w = 2) → ∀ p ∈ T, ∀ q ∈ T, Disjoint p q → ((p ∪ q) ∩ OutStar).Nonempty) := by
  intro d3 T OutStar D0 D1 D2 act
  let f : Block13 → Block13 := fun b => b.image π
  have hf_inj : Function.Injective f := fun a b hab => by
    ext x
    have := Finset.ext_iff.mp hab (π x)
    simp only [f, mem_image, π.injective.eq_iff, exists_eq_right] at this
    exact this
  let L3' := L3.image f
  have hL3'_card : L3'.card = 13 := by rw [card_image_of_injective _ hf_inj, hL13]
  have hL3'_card3 : ∀ b ∈ L3', b.card = 3 := fun b hb => by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    rw [card_image_of_injective _ π.injective, hcard3 a ha]
  have hL3'_lin : ∀ a ∈ L3', ∀ b ∈ L3', a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb hne => by
    obtain ⟨a0, ha0, rfl⟩ := mem_image.mp ha
    obtain ⟨b0, hb0, rfl⟩ := mem_image.mp hb
    have hne0 : a0 ≠ b0 := fun h => hne (by rw [h])
    have hinter : f a0 ∩ f b0 = f (a0 ∩ b0) := (Finset.image_inter _ _ π.injective).symm
    rw [hinter, card_image_of_injective _ π.injective]; exact hlin a0 ha0 b0 hb0 hne0
  have hd3_eq : ∀ v : Fin 13, (L3'.filter fun b => π v ∈ b).card = d3 v := fun v => by
    have heq : L3'.filter (fun b => π v ∈ b) = (L3.filter fun b => v ∈ b).image f := by
      ext b; simp only [L3', f, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hv⟩
        obtain ⟨x, hxa, hxv⟩ := mem_image.mp hv
        have hx : x = v := π.injective hxv; subst hx
        exact ⟨a, ⟨ha, hxa⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hva⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, mem_image_of_mem π hva⟩
    rw [heq, card_image_of_injective _ hf_inj]
  have hL3'_d5 : ∀ u : Fin 13, (L3'.filter fun b => u ∈ b).card ≤ 5 := fun u => by
    rw [← π.apply_symm_apply u, hd3_eq]; exact hd5 (π.symm u)
  have hL3'_star : ∀ t ∈ starTri, toBlock t ∈ L3' := fun t ht => by
    have hmem : toBlock t ∈ (starTri.map toBlock).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)
    rw [← hπ_star] at hmem
    exact (mem_filter.mp hmem).1
  have hL3'_alpha2 : ∀ a ∈ L3', ∀ b ∈ L3', ∀ c ∈ L3', Disjoint a b → Disjoint a c → ¬ Disjoint b c :=
    fun a ha b hb c hc hab hac hbc => by
      obtain ⟨a0, ha0, rfl⟩ := mem_image.mp ha
      obtain ⟨b0, hb0, rfl⟩ := mem_image.mp hb
      obtain ⟨c0, hc0, rfl⟩ := mem_image.mp hc
      have hdj : ∀ x y : Block13, Disjoint (f x) (f y) → Disjoint x y := fun x y h =>
        Finset.disjoint_left.mpr fun v hvx hvy =>
          Finset.disjoint_left.mp h (mem_image_of_mem π hvx) (mem_image_of_mem π hvy)
      exact halpha2 a0 ha0 b0 hb0 c0 hc0 (hdj _ _ hab) (hdj _ _ hac) (hdj _ _ hbc)
  have hnorm := normalized_struct_bounds L3' hL3'_card3 hL3'_lin hL3'_card hL3'_star hπ_star
    hL3'_d5 hL3'_alpha2 fixed hfixed_ok hfixed_val hfixed_nodup hfixed_len hfixed_in
  dsimp only at hnorm
  rcases hnorm with ⟨hD0', hD1', hD2', hact', hsn', h2', h1', h04', ht1', hpq1', hout'⟩
  -- Relate D0', D1', D2', act', OutStar', T' via π!
  have himg_filter : ∀ (P : ℕ → Prop) [DecidablePred P],
      (Finset.univ.filter fun u : Fin 13 => P ((L3'.filter fun b => u ∈ b).card)) =
      (Finset.univ.filter fun v : Fin 13 => P (d3 v)).image π := fun P _ => by
    ext u; simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hP; refine ⟨π.symm u, ?_, π.apply_symm_apply u⟩
      rw [← hd3_eq, π.apply_symm_apply]; exact hP
    · rintro ⟨v, hv, rfl⟩; rw [hd3_eq]; exact hv
  have hD0_eq : (Finset.univ.filter fun u : Fin 13 => (L3'.filter fun b => u ∈ b).card = 0) = D0.image π :=
    himg_filter (· = 0)
  have hD1_eq : (Finset.univ.filter fun u : Fin 13 => (L3'.filter fun b => u ∈ b).card = 1) = D1.image π :=
    himg_filter (· = 1)
  have hD2_eq : (Finset.univ.filter fun u : Fin 13 => (L3'.filter fun b => u ∈ b).card = 2) = D2.image π :=
    himg_filter (· = 2)
  have hact_eq : (Finset.univ.filter fun u : Fin 13 => (L3'.filter fun b => u ∈ b).card ≤ 2) = act.image π :=
    himg_filter (· ≤ 2)
  rw [hD0_eq, card_image_of_injective _ π.injective] at hD0' h2' h1' h04'
  rw [hD1_eq, card_image_of_injective _ π.injective] at hD1'
  rw [hD2_eq, card_image_of_injective _ π.injective] at hD2'
  rw [hact_eq, card_image_of_injective _ π.injective] at hact' h2' h1'
  have hsn_eq : (∑ u ∈ Finset.univ.filter (fun u : Fin 13 => (L3'.filter fun b => u ∈ b).card ≤ 2),
      (7 - 2 * (L3'.filter fun b => u ∈ b).card)) = ∑ v ∈ act, (7 - 2 * d3 v) := by
    rw [hact_eq, Finset.sum_image (fun x _ y _ h => π.injective h)]
    exact sum_congr rfl fun v _ => by rw [hd3_eq v]
  rw [hsn_eq] at hsn'
  have hT_mem : ∀ b ∈ T, f b ∈ L3'.filter fun b' => (0 : Fin 13) ∉ b' := fun b hb => by
    refine mem_filter.mpr ⟨mem_image_of_mem f (mem_filter.mp hb).1, fun h0 => ?_⟩
    obtain ⟨x, hxb, hx0⟩ := mem_image.mp h0
    have : x = v0 := π.injective (hx0.trans hπ_v0.symm)
    exact (mem_filter.mp hb).2 (this ▸ hxb)
  refine ⟨hD0', hD1', hD2', hact', hsn', h2', ?_, ?_, ?_, ?_, ?_⟩
  · intro h1
    obtain ⟨hact2, hout_ne1⟩ := h1' h1
    refine ⟨hact2, fun w hw => ?_⟩
    have hπw : π w ∈ ({(11 : Fin 13), (12 : Fin 13)} : Block13) := hπ_out ▸ mem_image_of_mem π hw
    have := hout_ne1 (π w) hπw
    rwa [hd3_eq] at this
  · intro h0
    rcases h04' h0 with hall2 | ⟨u', hu', hd1u', hall3⟩
    · left; intro w hw
      have := hall2 (π w) (hπ_out ▸ mem_image_of_mem π hw)
      rwa [hd3_eq] at this
    · right
      rw [← hπ_out] at hu'; obtain ⟨u, hu, rfl⟩ := mem_image.mp hu'
      refine ⟨u, hu, by rwa [← hd3_eq], fun w hw hne => ?_⟩
      have := hall3 (π w) (hπ_out ▸ mem_image_of_mem π hw) (fun h => hne (π.injective h))
      rwa [hd3_eq] at this
  · intro t ht
    have h1 := ht1' (f t) (hT_mem t ht)
    rw [hact_eq, ← Finset.image_inter _ _ π.injective, card_image_of_injective _ π.injective] at h1
    exact h1
  · intro p hp q hq hdpq
    have hdpq' : Disjoint (f p) (f q) := Finset.disjoint_left.mpr fun u hu1 hu2 => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu1
      obtain ⟨y, hy, hxy⟩ := mem_image.mp hu2
      exact Finset.disjoint_left.mp hdpq hx (π.injective hxy ▸ hy)
    have h1 := hpq1' (f p) (hT_mem p hp) (f q) (hT_mem q hq) hdpq'
    rw [hact_eq, ← Finset.image_union, ← Finset.image_inter _ _ π.injective,
      card_image_of_injective _ π.injective] at h1
    exact h1
  · intro hout2 p hp q hq hdpq
    have hout2' : ∀ w ∈ ({(11 : Fin 13), (12 : Fin 13)} : Block13), (L3'.filter fun b => w ∈ b).card = 2 := fun w hw => by
      rw [← hπ_out] at hw; obtain ⟨x, hx, rfl⟩ := mem_image.mp hw; rw [hd3_eq]; exact hout2 x hx
    have hdpq' : Disjoint (f p) (f q) := Finset.disjoint_left.mpr fun u hu1 hu2 => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu1
      obtain ⟨y, hy, hxy⟩ := mem_image.mp hu2
      exact Finset.disjoint_left.mp hdpq hx (π.injective hxy ▸ hy)
    obtain ⟨u, hu⟩ := hout' hout2' (f p) (hT_mem p hp) (f q) (hT_mem q hq) hdpq'
    rw [← hπ_out, ← Finset.image_union, ← Finset.image_inter _ _ π.injective] at hu
    obtain ⟨x, hx, _⟩ := mem_image.mp hu
    exact ⟨x, hx⟩

/-! ### Helper 2: Full Normalization (`alpha2_struct_bounds`) -/

set_option maxHeartbeats 800000 in
/-- Structural bounds for every `|L3| = 13, Δ_3 = 5, ¬ K_7, α(L3) ≤ 2` hypergraph. -/
lemma alpha2_struct_bounds (L3 : Finset Block13)
    (hcard3 : ∀ b ∈ L3, b.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hL13 : L3.card = 13)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = Finset.univ.image sOf)
    (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (halpha2 : ∀ a ∈ L3, ∀ b ∈ L3, ∀ c ∈ L3, Disjoint a b → Disjoint a c → ¬ Disjoint b c) :
    let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
    let T := L3.filter fun b => v0 ∉ b
    let OutStar : Block13 := (Finset.univ.erase v0) \ Finset.univ.biUnion fun c : Fin 5 => (sOf c).erase v0
    let D0 := Finset.univ.filter fun v : Fin 13 => d3 v = 0
    let D1 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
    let D2 := Finset.univ.filter fun v : Fin 13 => d3 v = 2
    let act := Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2
    D0.card ≤ 2 ∧ D1.card ≤ 2 ∧ D2.card ≤ 2 ∧ act.card ≤ 4 ∧
    (∑ v ∈ act, (7 - 2 * d3 v)) ≤ 16 ∧
    (D0.card = 2 → act.card = 2) ∧
    (D0.card = 1 → act.card ≤ 2 ∧ ∀ w ∈ OutStar, d3 w ≠ 1) ∧
    (D0.card = 0 →
      (∀ w ∈ OutStar, d3 w = 2) ∨
      (∃ u ∈ OutStar, d3 u = 1 ∧ ∀ w ∈ OutStar, w ≠ u → 3 ≤ d3 w)) ∧
    (∀ t ∈ T, (t ∩ act).card ≤ 1) ∧
    (∀ p ∈ T, ∀ q ∈ T, Disjoint p q → ((p ∪ q) ∩ act).card ≤ 1) ∧
    ((∀ w ∈ OutStar, d3 w = 2) → ∀ p ∈ T, ∀ q ∈ T, Disjoint p q → ((p ∪ q) ∩ OutStar).Nonempty) := by
  intro d3 T OutStar D0 D1 D2 act
  let Vstar : Block13 := Finset.univ.biUnion fun c : Fin 5 => (sOf c).erase v0
  have hStar_c : (L3.filter fun b => v0 ∈ b).card = 5 := by
    rw [hStar_eq, card_image_of_injective _ hsOf_inj, card_univ, Fintype.card_fin]
  have hT8 : T.card = 8 := by
    have hsp := card_filter_add_card_filter_not (s := L3) (p := fun b => v0 ∈ b)
    rw [hL13, hStar_c] at hsp; change 5 + T.card = 13 at hsp; omega
  have hray_card : ∀ c : Fin 5, ((sOf c).erase v0).card = 2 := fun c => by
    rw [card_erase_of_mem (hsOf_v0 c), hcard3 _ (hsOf_mem c)]
  have hray_disj : ∀ c1 c2 : Fin 5, c1 ≠ c2 → Disjoint ((sOf c1).erase v0) ((sOf c2).erase v0) := fun c1 c2 h12 =>
    Finset.disjoint_left.mpr fun x hx1 hx2 => by
      have hne : x ≠ v0 := (mem_erase.mp hx1).1
      have hsub : ({v0, x} : Block13) ⊆ sOf c1 ∩ sOf c2 :=
        insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩))
      have hle := (card_le_card hsub).trans (hlin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => h12 (hsOf_inj h)))
      rw [card_pair hne.symm] at hle; omega
  have hVstar_c : Vstar.card = 10 := by
    rw [card_biUnion (fun c1 _ c2 _ h12 => hray_disj c1 c2 h12)]
    simp [hray_card]
  have hVstar_sub : Vstar ⊆ Finset.univ.erase v0 := fun x hx => by
    obtain ⟨c, _, hxc⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨(mem_erase.mp hxc).1, mem_univ x⟩
  have hOut_c : OutStar.card = 2 := by
    dsimp only [OutStar]; rw [card_sdiff_of_subset hVstar_sub, card_erase_of_mem (mem_univ v0),
      card_univ, Fintype.card_fin, hVstar_c]
  -- Helper: build a permutation π from any ordering (c0..c4) of Fin 5, ray-splits (x_r, y_r), OutStar = {z1, z2}!
  have hbuild_perm : ∀ (cr : Fin 5 → Fin 5) (hcr : Function.Injective cr)
      (xr yr : Fin 5 → Fin 13)
      (hray_eq : ∀ r : Fin 5, (sOf (cr r)).erase v0 = {xr r, yr r} ∧ xr r ≠ yr r)
      (z1 z2 : Fin 13) (hout_eq : OutStar = {z1, z2} ∧ z1 ≠ z2),
      ∃ π : Equiv.Perm (Fin 13),
        π v0 = 0 ∧
        (∀ r : Fin 5, π (xr r) = ⟨2 * r.1 + 1, by omega⟩ ∧ π (yr r) = ⟨2 * r.1 + 2, by omega⟩) ∧
        π z1 = 11 ∧ π z2 = 12 ∧
        (L3.image (fun b => b.image π)).filter (fun b => (0 : Fin 13) ∈ b) = (starTri.map toBlock).toFinset ∧
        OutStar.image π = {(11 : Fin 13), (12 : Fin 13)} := by
    intro cr hcr xr yr hray_eq z1 z2 hout_eq
    let g : Fin 13 → Fin 13 := fun i =>
      if i.1 = 0 then v0
      else if h1 : i.1 ≤ 10 then
        let r : Fin 5 := ⟨(i.1 - 1) / 2, by omega⟩
        if i.1 % 2 = 1 then xr r else yr r
      else if i.1 = 11 then z1
      else z2
    have hxr_mem : ∀ r : Fin 5, xr r ∈ (sOf (cr r)).erase v0 := fun r =>
      (hray_eq r).1 ▸ mem_insert_self _ _
    have hyr_mem : ∀ r : Fin 5, yr r ∈ (sOf (cr r)).erase v0 := fun r =>
      (hray_eq r).1 ▸ mem_insert_of_mem (mem_singleton_self _)
    have hz1_mem : z1 ∈ OutStar := hout_eq.1 ▸ mem_insert_self _ _
    have hz2_mem : z2 ∈ OutStar := hout_eq.1 ▸ mem_insert_of_mem (mem_singleton_self _)
    have hg_inj : Function.Injective g := by
      -- Prove g i = g j → i = j by classifying into v0 / ray r / OutStar!
      have hdisj_v0_ray : ∀ r x, x ∈ (sOf (cr r)).erase v0 → x ≠ v0 := fun r x hx => (mem_erase.mp hx).1
      have hdisj_v0_out : ∀ x, x ∈ OutStar → x ≠ v0 := fun x hx => (mem_erase.mp (mem_sdiff.mp hx).1).1
      have hdisj_ray_out : ∀ r x, x ∈ (sOf (cr r)).erase v0 → x ∉ OutStar := fun r x hx ho =>
        (mem_sdiff.mp ho).2 (mem_biUnion.mpr ⟨cr r, mem_univ _, hx⟩)
      have hsame_ray : ∀ r1 r2 x, x ∈ (sOf (cr r1)).erase v0 → x ∈ (sOf (cr r2)).erase v0 → r1 = r2 := fun r1 r2 x h1 h2 => by
        by_contra hne
        exact Finset.disjoint_left.mp (hray_disj (cr r1) (cr r2) (fun h => hne (hcr h))) h1 h2
      intro i j hij
      have hgi : (i.1 = 0 ∧ g i = v0) ∨
          (∃ h : 1 ≤ i.1 ∧ i.1 ≤ 10, let r : Fin 5 := ⟨(i.1 - 1) / 2, by omega⟩;
            g i ∈ (sOf (cr r)).erase v0 ∧ ((i.1 % 2 = 1 ∧ g i = xr r) ∨ (i.1 % 2 = 0 ∧ g i = yr r))) ∨
          ((i.1 = 11 ∧ g i = z1) ∨ (i.1 = 12 ∧ g i = z2)) := by
        dsimp only [g]
        by_cases h0 : i.1 = 0
        · left; exact ⟨h0, if_pos h0⟩
        · by_cases h10 : i.1 ≤ 10
          · right; left; refine ⟨⟨by omega, h10⟩, ?_⟩
            rw [if_neg h0, dif_pos h10]
            by_cases hm : i.1 % 2 = 1
            · rw [if_pos hm]; exact ⟨hxr_mem _, Or.inl ⟨hm, rfl⟩⟩
            · rw [if_neg hm]; exact ⟨hyr_mem _, Or.inr ⟨by omega, rfl⟩⟩
          · right; right
            rw [if_neg h0, dif_neg h10]
            by_cases h11 : i.1 = 11
            · left; exact ⟨h11, if_pos h11⟩
            · right; exact ⟨by have := i.2; omega, if_neg h11⟩
      have hgj : (j.1 = 0 ∧ g j = v0) ∨
          (∃ h : 1 ≤ j.1 ∧ j.1 ≤ 10, let r : Fin 5 := ⟨(j.1 - 1) / 2, by omega⟩;
            g j ∈ (sOf (cr r)).erase v0 ∧ ((j.1 % 2 = 1 ∧ g j = xr r) ∨ (j.1 % 2 = 0 ∧ g j = yr r))) ∨
          ((j.1 = 11 ∧ g j = z1) ∨ (j.1 = 12 ∧ g j = z2)) := by
        dsimp only [g]
        by_cases h0 : j.1 = 0
        · left; exact ⟨h0, if_pos h0⟩
        · by_cases h10 : j.1 ≤ 10
          · right; left; refine ⟨⟨by omega, h10⟩, ?_⟩
            rw [if_neg h0, dif_pos h10]
            by_cases hm : j.1 % 2 = 1
            · rw [if_pos hm]; exact ⟨hxr_mem _, Or.inl ⟨hm, rfl⟩⟩
            · rw [if_neg hm]; exact ⟨hyr_mem _, Or.inr ⟨by omega, rfl⟩⟩
          · right; right
            rw [if_neg h0, dif_neg h10]
            by_cases h11 : j.1 = 11
            · left; exact ⟨h11, if_pos h11⟩
            · right; exact ⟨by have := j.2; omega, if_neg h11⟩
      rcases hgi with ⟨hi0, hgi0⟩ | ⟨hi10, hgir, hgi_xy⟩ | (⟨hi11, hgi11⟩ | ⟨hi12, hgi12⟩) <;>
      rcases hgj with ⟨hj0, hgj0⟩ | ⟨hj10, hgjr, hgj_xy⟩ | (⟨hj11, hgj11⟩ | ⟨hj12, hgj12⟩)
      · exact Fin.ext (by omega)
      · exfalso; exact hdisj_v0_ray _ _ hgjr (hij.symm.trans hgi0)
      · exfalso; exact hdisj_v0_out z1 hz1_mem (hgj11.symm.trans (hij.symm.trans hgi0))
      · exfalso; exact hdisj_v0_out z2 hz2_mem (hgj12.symm.trans (hij.symm.trans hgi0))
      · exfalso; exact hdisj_v0_ray _ _ hgir (hij.trans hgj0)
      · have hreq : (⟨(i.1 - 1) / 2, by omega⟩ : Fin 5) = ⟨(j.1 - 1) / 2, by omega⟩ :=
          hsame_ray _ _ (g i) hgir (hij ▸ hgjr)
        have hdiveq : (i.1 - 1) / 2 = (j.1 - 1) / 2 := congrArg Fin.val hreq
        rcases hgi_xy with ⟨him, hgix⟩ | ⟨him, hgiy⟩ <;> rcases hgj_xy with ⟨hjm, hgjx⟩ | ⟨hjm, hgjy⟩
        · exact Fin.ext (by omega)
        · exfalso; rw [hreq] at hgix; exact (hray_eq _).2 (hgix.symm.trans (hij.trans hgjy))
        · exfalso; rw [hreq] at hgiy; exact (hray_eq _).2 (hgjx.symm.trans (hij.symm.trans hgiy))
        · exact Fin.ext (by omega)
      · exfalso; exact hdisj_ray_out _ _ hgir (by rw [hij, hgj11]; exact hz1_mem)
      · exfalso; exact hdisj_ray_out _ _ hgir (by rw [hij, hgj12]; exact hz2_mem)
      · exfalso; exact hdisj_v0_out z1 hz1_mem (hgi11.symm.trans (hij.trans hgj0))
      · exfalso; exact hdisj_ray_out _ _ hgjr (by rw [← hij, hgi11]; exact hz1_mem)
      · exact Fin.ext (by omega)
      · exfalso; exact hout_eq.2 (hgi11.symm.trans (hij.trans hgj12))
      · exfalso; exact hdisj_v0_out z2 hz2_mem (hgi12.symm.trans (hij.trans hgj0))
      · exfalso; exact hdisj_ray_out _ _ hgjr (by rw [← hij, hgi12]; exact hz2_mem)
      · exfalso; exact hout_eq.2 (hgj11.symm.trans (hij.symm.trans hgi12))
      · exact Fin.ext (by omega)
    let e : Equiv.Perm (Fin 13) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    let π : Equiv.Perm (Fin 13) := e.symm
    have hπ_apply : ∀ i : Fin 13, π (g i) = i := fun i => e.symm_apply_apply i
    have hπ_v0 : π v0 = 0 := hπ_apply 0
    have hπ_xr : ∀ r : Fin 5, π (xr r) = ⟨2 * r.1 + 1, by omega⟩ := fun r => by
      have hgval : g ⟨2 * r.1 + 1, by omega⟩ = xr r := by
        dsimp only [g]
        rw [if_neg (by omega), dif_pos (by omega), if_pos (by omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      rw [← hgval]; exact hπ_apply ⟨2 * r.1 + 1, by omega⟩
    have hπ_yr : ∀ r : Fin 5, π (yr r) = ⟨2 * r.1 + 2, by omega⟩ := fun r => by
      have hgval : g ⟨2 * r.1 + 2, by omega⟩ = yr r := by
        dsimp only [g]
        rw [if_neg (by omega), dif_pos (by omega), if_neg (by omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      rw [← hgval]; exact hπ_apply ⟨2 * r.1 + 2, by omega⟩
    have hπ_z1 : π z1 = 11 := by
      have hgval : g 11 = z1 := by simp [g]
      exact hgval ▸ hπ_apply 11
    have hπ_z2 : π z2 = 12 := by
      have hgval : g 12 = z2 := by simp [g]
      exact hgval ▸ hπ_apply 12
    have hπ_star : (L3.image (fun b => b.image π)).filter (fun b => (0 : Fin 13) ∈ b) =
        (starTri.map toBlock).toFinset := by
      have hcr_surj : Function.Surjective cr := (Finite.injective_iff_surjective.mp hcr)
      have hstar_img : ∀ r : Fin 5, (sOf (cr r)).image π =
          ({(0 : Fin 13), ⟨2 * r.1 + 1, by omega⟩, ⟨2 * r.1 + 2, by omega⟩} : Block13) := fun r => by
        have hs_eq : sOf (cr r) = {v0, xr r, yr r} := by
          rw [← insert_erase (hsOf_v0 (cr r)), (hray_eq r).1]
        rw [hs_eq, image_insert, image_insert, image_singleton, hπ_v0, hπ_xr r, hπ_yr r]
      rw [starTri_toFinset_eq]
      ext B
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨b, hbL, rfl⟩, h0⟩
        obtain ⟨x, hxb, hx0⟩ := mem_image.mp h0
        have hxv0 : x = v0 := π.injective (hx0.trans hπ_v0.symm)
        have hbStar : b ∈ L3.filter fun b => v0 ∈ b := mem_filter.mpr ⟨hbL, hxv0 ▸ hxb⟩
        rw [hStar_eq] at hbStar
        obtain ⟨c, _, rfl⟩ := mem_image.mp hbStar
        obtain ⟨r, rfl⟩ := hcr_surj c
        exact ⟨r, (hstar_img r).symm⟩
      · rintro ⟨r, rfl⟩
        refine ⟨⟨sOf (cr r), hsOf_mem (cr r), hstar_img r⟩, mem_insert_self _ _⟩
    have hπ_out : OutStar.image π = {(11 : Fin 13), (12 : Fin 13)} := by
      rw [hout_eq.1, image_insert, image_singleton, hπ_z1, hπ_z2]
    exact ⟨π, hπ_v0, fun r => ⟨hπ_xr r, hπ_yr r⟩, hπ_z1, hπ_z2, hπ_star, hπ_out⟩
  -- Find a disjoint pair (a, b) in T (by hnoK7 on a 7-subset of T)!
  have hex_ab : ∃ a ∈ T, ∃ b ∈ T, Disjoint a b := by
    obtain ⟨K7, hK7_sub, hK7_c⟩ := exists_subset_card_eq (show 7 ≤ T.card by omega)
    have hnot := hnoK7 K7 (hK7_sub.trans (filter_subset _ _)) hK7_c
    push Not at hnot
    obtain ⟨a, ha, b, hb, hne⟩ := hnot
    rw [← disjoint_iff_inter_eq_empty] at hne
    exact ⟨a, hK7_sub ha, b, hK7_sub hb, hne⟩
  obtain ⟨a0, ha0T, b0, hb0T, hab0_disj⟩ := hex_ab
  -- Every ray is hit by a0 ∪ b0 (by halpha2)!
  have hall_rays_hit : ∀ c : Fin 5, ((a0 ∪ b0) ∩ (sOf c).erase v0).Nonempty := fun c => by
    by_contra hnot; rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnot
    have hda : Disjoint (sOf c) a0 := Finset.disjoint_left.mpr fun x hxs hxa => by
      have hxne : x ≠ v0 := fun h => (mem_filter.mp ha0T).2 (h ▸ hxa)
      exact Finset.disjoint_left.mp hnot (mem_union_left _ hxa) (mem_erase.mpr ⟨hxne, hxs⟩)
    have hdb : Disjoint (sOf c) b0 := Finset.disjoint_left.mpr fun x hxs hxb => by
      have hxne : x ≠ v0 := fun h => (mem_filter.mp hb0T).2 (h ▸ hxb)
      exact Finset.disjoint_left.mp hnot (mem_union_right _ hxb) (mem_erase.mpr ⟨hxne, hxs⟩)
    exact halpha2 (sOf c) (hsOf_mem c) a0 (mem_filter.mp ha0T).1 b0 (mem_filter.mp hb0T).1 hda hdb hab0_disj
  have hhit_le1 : ∀ t ∈ T, ∀ c : Fin 5, (t ∩ (sOf c).erase v0).card ≤ 1 := fun t ht c => by
    have hne : t ≠ sOf c := fun h => (mem_filter.mp ht).2 (h ▸ hsOf_v0 c)
    exact (card_le_card (inter_subset_inter_left (erase_subset _ _))).trans
      (hlin t (mem_filter.mp ht).1 (sOf c) (hsOf_mem c) hne)
  -- Helper: cardinality of t ∩ Vstar equals #{c : (t ∩ ray c).Nonempty}!
  have hcard_inter_Vstar : ∀ t ∈ T,
      (t ∩ Vstar).card = (Finset.univ.filter fun c : Fin 5 => (t ∩ (sOf c).erase v0).Nonempty).card := fun t ht => by
    have hbiu : t ∩ Vstar = Finset.univ.biUnion fun c : Fin 5 => t ∩ (sOf c).erase v0 := by
      ext x; simp [Vstar]
    rw [hbiu, card_biUnion (fun c1 _ c2 _ h12 => (hray_disj c1 c2 h12).mono inter_subset_right inter_subset_right)]
    calc ∑ c : Fin 5, (t ∩ (sOf c).erase v0).card
        = ∑ c : Fin 5, if (t ∩ (sOf c).erase v0).Nonempty then 1 else 0 := sum_congr rfl fun c _ => by
          split_ifs with h
          · have h1 := hhit_le1 t ht c; have h2 := card_pos.mpr h; omega
          · exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
      _ = (Finset.univ.filter fun c : Fin 5 => (t ∩ (sOf c).erase v0).Nonempty).card := by
          rw [sum_boole, Nat.cast_id]
  have hab_Vstar_ge5 : 5 ≤ ((a0 ∪ b0) ∩ Vstar).card := by
    have hbiu : (a0 ∪ b0) ∩ Vstar = Finset.univ.biUnion fun c : Fin 5 => (a0 ∪ b0) ∩ (sOf c).erase v0 := by
      ext x; simp [Vstar]
    rw [hbiu, card_biUnion (fun c1 _ c2 _ h12 => (hray_disj c1 c2 h12).mono inter_subset_right inter_subset_right)]
    calc 5 = ∑ _c : Fin 5, 1 := by simp
      _ ≤ ∑ c : Fin 5, ((a0 ∪ b0) ∩ (sOf c).erase v0).card :=
          sum_le_sum fun c _ => card_pos.mpr (hall_rays_hit c)
  have hab_Vstar_split : ((a0 ∪ b0) ∩ Vstar).card = (a0 ∩ Vstar).card + (b0 ∩ Vstar).card := by
    rw [union_inter_distrib_right, card_union_of_disjoint (hab0_disj.mono inter_subset_left inter_subset_left)]
  have ha0_le3 : (a0 ∩ Vstar).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (hcard3 a0 (mem_filter.mp ha0T).1))
  have hb0_le3 : (b0 ∩ Vstar).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (hcard3 b0 (mem_filter.mp hb0T).1))
  -- Split into Shape 1 (|(a ∪ b) ∩ Vstar| = 5) vs Shape 2 (|(a ∪ b) ∩ Vstar| = 6)!
  by_cases hshape1 : ((a0 ∪ b0) ∩ Vstar).card = 5
  · -- WLOG (a, b) has |a ∩ Vstar| = 3 and |b ∩ Vstar| = 2!
    have hex_ord : ∃ a ∈ T, ∃ b ∈ T, Disjoint a b ∧ (a ∩ Vstar).card = 3 ∧ (b ∩ Vstar).card = 2 ∧
        ∀ c : Fin 5, ((a ∪ b) ∩ (sOf c).erase v0).Nonempty := by
      by_cases ha3 : (a0 ∩ Vstar).card = 3
      · exact ⟨a0, ha0T, b0, hb0T, hab0_disj, ha3, by omega, hall_rays_hit⟩
      · exact ⟨b0, hb0T, a0, ha0T, hab0_disj.symm, by omega, by omega, fun c => by rw [union_comm]; exact hall_rays_hit c⟩
    obtain ⟨a, haT, b, hbT, hab_disj, haV3, hbV2, hhit_all⟩ := hex_ord
    let Ca := Finset.univ.filter fun c : Fin 5 => (a ∩ (sOf c).erase v0).Nonempty
    have hCa3 : Ca.card = 3 := by rw [← hcard_inter_Vstar a haT, haV3]
    let Cb := Finset.univ \ Ca
    have hCb2 : Cb.card = 2 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hCa3]
    obtain ⟨c0, c1, c2, h01, h02, h12, hCa_eq⟩ := card_eq_three.mp hCa3
    obtain ⟨c3, c4, h34, hCb_eq⟩ := card_eq_two.mp hCb2
    let cr : Fin 5 → Fin 5 := fun r =>
      match r.1 with
      | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => c4
    have hcr_mem_Ca : ∀ r : Fin 5, r.1 < 3 → cr r ∈ Ca := fun r hr => by
      fin_cases r <;> simp [cr, hCa_eq] at hr ⊢
    have hcr_mem_Cb : ∀ r : Fin 5, 3 ≤ r.1 → cr r ∈ Cb := fun r hr => by
      fin_cases r <;> simp [cr, hCb_eq] at hr ⊢
    have hcr_inj : Function.Injective cr := fun r1 r2 heq => by
      have hdisj_ab : ∀ x ∈ Ca, ∀ y ∈ Cb, x ≠ y := fun x hx y hy hxy => (mem_sdiff.mp hy).2 (hxy ▸ hx)
      by_cases h1 : r1.1 < 3 <;> by_cases h2 : r2.1 < 3
      · fin_cases r1 <;> fin_cases r2 <;> simp only [cr] at heq h1 h2 ⊢
        all_goals first | rfl | omega | exact absurd heq h01 | exact absurd heq h02 | exact absurd heq h12 |
          exact absurd heq.symm h01 | exact absurd heq.symm h02 | exact absurd heq.symm h12
      · exfalso; exact hdisj_ab (cr r1) (hcr_mem_Ca r1 h1) (cr r2) (hcr_mem_Cb r2 (by omega)) heq
      · exfalso; exact hdisj_ab (cr r2) (hcr_mem_Ca r2 h2) (cr r1) (hcr_mem_Cb r1 (by omega)) heq.symm
      · fin_cases r1 <;> fin_cases r2 <;> simp only [cr] at heq h1 h2 ⊢
        all_goals first | rfl | omega | exact absurd heq h34 | exact absurd heq.symm h34
    have hcr_ne : ∀ r1 r2 : Fin 5, r1 ≠ r2 → cr r1 ≠ cr r2 := fun r1 r2 hne h => hne (hcr_inj h)
    -- Pick xr r ∈ a (for r < 3) or ∈ b (for r ≥ 3), and yr r the ray partner!
    have hex_xr : ∀ r : Fin 5, ∃ x ∈ (sOf (cr r)).erase v0, (if r.1 < 3 then x ∈ a else x ∈ b) := fun r => by
      by_cases hr : r.1 < 3
      · obtain ⟨x, hx⟩ := (mem_filter.mp (hcr_mem_Ca r hr)).2
        exact ⟨x, (mem_inter.mp hx).2, by rw [if_pos hr]; exact (mem_inter.mp hx).1⟩
      · obtain ⟨x, hx⟩ := hhit_all (cr r)
        rcases mem_union.mp (mem_inter.mp hx).1 with hxa | hxb
        · exfalso; exact (mem_sdiff.mp (hcr_mem_Cb r (by omega))).2
            (mem_filter.mpr ⟨mem_univ _, ⟨x, mem_inter.mpr ⟨hxa, (mem_inter.mp hx).2⟩⟩⟩)
        · exact ⟨x, (mem_inter.mp hx).2, by rw [if_neg hr]; exact hxb⟩
    let xr : Fin 5 → Fin 13 := fun r => (hex_xr r).choose
    have hxr_ray : ∀ r, xr r ∈ (sOf (cr r)).erase v0 := fun r => (hex_xr r).choose_spec.1
    have hxr_ab : ∀ r, if r.1 < 3 then xr r ∈ a else xr r ∈ b := fun r => (hex_xr r).choose_spec.2
    have hex_yr : ∀ r : Fin 5, ∃ y ∈ (sOf (cr r)).erase v0, y ≠ xr r := fun r => by
      have hpos : 0 < (((sOf (cr r)).erase v0).erase (xr r)).card := by
        rw [card_erase_of_mem (hxr_ray r), hray_card]; omega
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      exact ⟨y, (mem_erase.mp hy).2, (mem_erase.mp hy).1⟩
    let yr : Fin 5 → Fin 13 := fun r => (hex_yr r).choose
    have hyr_ray : ∀ r, yr r ∈ (sOf (cr r)).erase v0 := fun r => (hex_yr r).choose_spec.1
    have hray_eq : ∀ r : Fin 5, (sOf (cr r)).erase v0 = {xr r, yr r} ∧ xr r ≠ yr r := fun r => by
      have hne : xr r ≠ yr r := (hex_yr r).choose_spec.2.symm
      refine ⟨(eq_of_subset_of_card_le
        (insert_subset (hxr_ray r) (singleton_subset_iff.mpr (hex_yr r).choose_spec.1))
        (by rw [card_pair hne, hray_card])).symm, hne⟩
    -- Pick z1 ∈ b ∩ OutStar and z2 the other element of OutStar!
    have hb_out_pos : 0 < (b ∩ OutStar).card := by
      have hsub : b \ (b ∩ Vstar) ⊆ b ∩ OutStar := fun x hx => by
        have hxb := (mem_sdiff.mp hx).1
        have hxnV : x ∉ Vstar := fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hxb, h⟩)
        have hxne : x ≠ v0 := fun h => (mem_filter.mp hbT).2 (h ▸ hxb)
        exact mem_inter.mpr ⟨hxb, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxne, mem_univ x⟩, hxnV⟩⟩
      have hle := card_le_card hsub
      rw [card_sdiff_of_subset inter_subset_left, hcard3 b (mem_filter.mp hbT).1, hbV2] at hle; omega
    obtain ⟨z1, hz1⟩ := card_pos.mp hb_out_pos
    have hz1_b : z1 ∈ b := (mem_inter.mp hz1).1
    have hz1_out : z1 ∈ OutStar := (mem_inter.mp hz1).2
    have hex_z2 : ∃ z2 ∈ OutStar, z2 ≠ z1 := by
      have hpos : 0 < (OutStar.erase z1).card := by rw [card_erase_of_mem hz1_out, hOut_c]; omega
      obtain ⟨z2, hz2⟩ := card_pos.mp hpos; exact ⟨z2, (mem_erase.mp hz2).2, (mem_erase.mp hz2).1⟩
    obtain ⟨z2, hz2_out, hz2_ne⟩ := hex_z2
    have hout_eq : OutStar = {z1, z2} ∧ z1 ≠ z2 :=
      ⟨(eq_of_subset_of_card_le (insert_subset hz1_out (singleton_subset_iff.mpr hz2_out))
        (by rw [card_pair hz2_ne.symm, hOut_c])).symm, hz2_ne.symm⟩
    obtain ⟨π, hπ_v0, hπ_xy, hπ_z1, hπ_z2, hπ_star, hπ_out⟩ :=
      hbuild_perm cr hcr_inj xr yr hray_eq z1 z2 hout_eq
    have ha_eq : a = {xr 0, xr 1, xr 2} := by
      have hsub : ({xr 0, xr 1, xr 2} : Block13) ⊆ a := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · simpa using hxr_ab 0
        · simpa using hxr_ab 1
        · simpa using hxr_ab 2
      have hne01 : xr 0 ≠ xr 1 := fun h =>
        Finset.disjoint_left.mp (hray_disj (cr 0) (cr 1) (hcr_ne 0 1 (by decide))) (hxr_ray 0) (by rw [h]; exact hxr_ray 1)
      have hne02 : xr 0 ≠ xr 2 := fun h =>
        Finset.disjoint_left.mp (hray_disj (cr 0) (cr 2) (hcr_ne 0 2 (by decide))) (hxr_ray 0) (by rw [h]; exact hxr_ray 2)
      have hne12 : xr 1 ≠ xr 2 := fun h =>
        Finset.disjoint_left.mp (hray_disj (cr 1) (cr 2) (hcr_ne 1 2 (by decide))) (hxr_ray 1) (by rw [h]; exact hxr_ray 2)
      exact (eq_of_subset_of_card_le hsub (by
        rw [card_insert_of_notMem (by simp [hne01, hne02]), card_pair hne12, hcard3 a (mem_filter.mp haT).1])).symm
    have hb_eq : b = {xr 3, xr 4, z1} := by
      have hsub : ({xr 3, xr 4, z1} : Block13) ⊆ b := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · simpa using hxr_ab 3
        · simpa using hxr_ab 4
        · exact hz1_b
      have hne34 : xr 3 ≠ xr 4 := fun h =>
        Finset.disjoint_left.mp (hray_disj (cr 3) (cr 4) (hcr_ne 3 4 (by decide))) (hxr_ray 3) (by rw [h]; exact hxr_ray 4)
      have hne3z : xr 3 ≠ z1 := fun h => (mem_sdiff.mp hz1_out).2 (h ▸ mem_biUnion.mpr ⟨cr 3, mem_univ _, hxr_ray 3⟩)
      have hne4z : xr 4 ≠ z1 := fun h => (mem_sdiff.mp hz1_out).2 (h ▸ mem_biUnion.mpr ⟨cr 4, mem_univ _, hxr_ray 4⟩)
      exact (eq_of_subset_of_card_le hsub (by
        rw [card_insert_of_notMem (by simp [hne34, hne3z]), card_pair hne4z, hcard3 b (mem_filter.mp hbT).1])).symm
    have hfixed_in : ∀ t ∈ fixed1, toBlock t ∈ L3.image (fun b => b.image π) := fun t ht => by
      simp only [fixed1, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · refine mem_image.mpr ⟨a, (mem_filter.mp haT).1, ?_⟩
        rw [ha_eq, image_insert, image_insert, image_singleton, (hπ_xy 0).1, (hπ_xy 1).1, (hπ_xy 2).1]
        exact toBlock_135
      · refine mem_image.mpr ⟨b, (mem_filter.mp hbT).1, ?_⟩
        rw [hb_eq, image_insert, image_insert, image_singleton, (hπ_xy 3).1, (hπ_xy 4).1, hπ_z1]
        exact toBlock_7911
    exact transport_struct_bounds L3 hcard3 hlin hL13 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq
      hd5 halpha2 π hπ_v0 hπ_star hπ_out fixed1 shape1_ok fixed1_valid (by decide) rfl hfixed_in
  · -- Shape 2: |(a0 ∪ b0) ∩ Vstar| = 6, so |a0 ∩ Vstar| = 3 and |b0 ∩ Vstar| = 3!
    have haV3 : (a0 ∩ Vstar).card = 3 := by omega
    have hbV3 : (b0 ∩ Vstar).card = 3 := by omega
    let Ca := Finset.univ.filter fun c : Fin 5 => (a0 ∩ (sOf c).erase v0).Nonempty
    let Cb := Finset.univ.filter fun c : Fin 5 => (b0 ∩ (sOf c).erase v0).Nonempty
    have hCa3 : Ca.card = 3 := by rw [← hcard_inter_Vstar a0 ha0T, haV3]
    have hCb3 : Cb.card = 3 := by rw [← hcard_inter_Vstar b0 hb0T, hbV3]
    have hunion : Ca ∪ Cb = Finset.univ := by
      ext c; simp only [Ca, Cb, mem_union, mem_filter, mem_univ, true_and, iff_true]
      obtain ⟨x, hx⟩ := hall_rays_hit c
      rcases mem_union.mp (mem_inter.mp hx).1 with hxa | hxb
      · left; exact ⟨x, mem_inter.mpr ⟨hxa, (mem_inter.mp hx).2⟩⟩
      · right; exact ⟨x, mem_inter.mpr ⟨hxb, (mem_inter.mp hx).2⟩⟩
    have hinter1 : (Ca ∩ Cb).card = 1 := by
      have hcu := card_union_add_card_inter Ca Cb
      rw [hunion, card_univ, Fintype.card_fin, hCa3, hCb3] at hcu; omega
    obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hinter1
    have hc0_Ca : c0 ∈ Ca := (mem_inter.mp (hc0_eq ▸ mem_singleton_self c0)).1
    have hc0_Cb : c0 ∈ Cb := (mem_inter.mp (hc0_eq ▸ mem_singleton_self c0)).2
    have hCa_er : (Ca.erase c0).card = 2 := by rw [card_erase_of_mem hc0_Ca, hCa3]
    have hCb_er : (Cb.erase c0).card = 2 := by rw [card_erase_of_mem hc0_Cb, hCb3]
    obtain ⟨c1, c2, h12, hCa_er_eq⟩ := card_eq_two.mp hCa_er
    obtain ⟨c3, c4, h34, hCb_er_eq⟩ := card_eq_two.mp hCb_er
    have hCa_eq : Ca = {c0, c1, c2} := by rw [← insert_erase hc0_Ca, hCa_er_eq]
    have hCb_eq : Cb = {c0, c3, c4} := by rw [← insert_erase hc0_Cb, hCb_er_eq]
    let cr : Fin 5 → Fin 5 := fun r =>
      match r.1 with
      | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => c4
    have hcr_inj : Function.Injective cr := fun r1 r2 heq => by
      have hc1_ne0 : c1 ≠ c0 := (mem_erase.mp (hCa_er_eq ▸ mem_insert_self _ _)).1
      have hc2_ne0 : c2 ≠ c0 := (mem_erase.mp (hCa_er_eq ▸ mem_insert_of_mem (mem_singleton_self _))).1
      have hc3_ne0 : c3 ≠ c0 := (mem_erase.mp (hCb_er_eq ▸ mem_insert_self _ _)).1
      have hc4_ne0 : c4 ≠ c0 := (mem_erase.mp (hCb_er_eq ▸ mem_insert_of_mem (mem_singleton_self _))).1
      have hdisj_er : ∀ x ∈ Ca.erase c0, ∀ y ∈ Cb.erase c0, x ≠ y := fun x hx y hy hxy => by
        have hmem : x ∈ Ca ∩ Cb := mem_inter.mpr ⟨(mem_erase.mp hx).2, hxy ▸ (mem_erase.mp hy).2⟩
        rw [hc0_eq, mem_singleton] at hmem; exact (mem_erase.mp hx).1 hmem
      have hcr_er_a : ∀ r : Fin 5, r.1 = 1 ∨ r.1 = 2 → cr r ∈ Ca.erase c0 := fun r hr => by
        fin_cases r <;> simp [cr, hCa_er_eq] at hr ⊢
      have hcr_er_b : ∀ r : Fin 5, r.1 = 3 ∨ r.1 = 4 → cr r ∈ Cb.erase c0 := fun r hr => by
        fin_cases r <;> simp [cr, hCb_er_eq] at hr ⊢
      by_cases h10 : r1.1 = 0 <;> by_cases h20 : r2.1 = 0
      · exact Fin.ext (by omega)
      · fin_cases r1 <;> fin_cases r2 <;> simp only [cr] at heq h10 h20 ⊢
        all_goals first | omega | exact absurd heq.symm hc1_ne0 | exact absurd heq.symm hc2_ne0 |
          exact absurd heq.symm hc3_ne0 | exact absurd heq.symm hc4_ne0
      · fin_cases r1 <;> fin_cases r2 <;> simp only [cr] at heq h10 h20 ⊢
        all_goals first | omega | exact absurd heq hc1_ne0 | exact absurd heq hc2_ne0 |
          exact absurd heq hc3_ne0 | exact absurd heq hc4_ne0
      · by_cases h1 : r1.1 < 3 <;> by_cases h2 : r2.1 < 3
        · fin_cases r1 <;> fin_cases r2 <;> simp only [cr] at heq h10 h20 h1 h2 ⊢
          all_goals first | rfl | omega | exact absurd heq h12 | exact absurd heq.symm h12
        · exfalso; exact hdisj_er (cr r1) (hcr_er_a r1 (by omega)) (cr r2) (hcr_er_b r2 (by have := r2.2; omega)) heq
        · exfalso; exact hdisj_er (cr r2) (hcr_er_a r2 (by omega)) (cr r1) (hcr_er_b r1 (by have := r1.2; omega)) heq.symm
        · fin_cases r1 <;> fin_cases r2 <;> simp only [cr] at heq h10 h20 h1 h2 ⊢
          all_goals first | rfl | omega | exact absurd heq h34 | exact absurd heq.symm h34
    have hcr_ne : ∀ r1 r2 : Fin 5, r1 ≠ r2 → cr r1 ≠ cr r2 := fun r1 r2 hne h => hne (hcr_inj h)
    have hex_xr : ∀ r : Fin 5, ∃ x ∈ (sOf (cr r)).erase v0, (if r.1 < 3 then x ∈ a0 else x ∈ b0) := fun r => by
      by_cases hr : r.1 < 3
      · have hcrCa : cr r ∈ Ca := by fin_cases r <;> simp [cr, hCa_eq] at hr ⊢
        obtain ⟨x, hx⟩ := (mem_filter.mp hcrCa).2
        exact ⟨x, (mem_inter.mp hx).2, by rw [if_pos hr]; exact (mem_inter.mp hx).1⟩
      · have hcrCb : cr r ∈ Cb := by fin_cases r <;> simp [cr, hCb_eq] at hr ⊢
        obtain ⟨x, hx⟩ := (mem_filter.mp hcrCb).2
        exact ⟨x, (mem_inter.mp hx).2, by rw [if_neg hr]; exact (mem_inter.mp hx).1⟩
    let xr : Fin 5 → Fin 13 := fun r => (hex_xr r).choose
    have hxr_ray : ∀ r, xr r ∈ (sOf (cr r)).erase v0 := fun r => (hex_xr r).choose_spec.1
    have hxr_ab : ∀ r, if r.1 < 3 then xr r ∈ a0 else xr r ∈ b0 := fun r => (hex_xr r).choose_spec.2
    have hex_yr : ∀ r : Fin 5, ∃ y ∈ (sOf (cr r)).erase v0, y ≠ xr r := fun r => by
      have hpos : 0 < (((sOf (cr r)).erase v0).erase (xr r)).card := by
        rw [card_erase_of_mem (hxr_ray r), hray_card]; omega
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      exact ⟨y, (mem_erase.mp hy).2, (mem_erase.mp hy).1⟩
    let yr : Fin 5 → Fin 13 := fun r => (hex_yr r).choose
    have hyr_ray : ∀ r, yr r ∈ (sOf (cr r)).erase v0 := fun r => (hex_yr r).choose_spec.1
    have hray_eq : ∀ r : Fin 5, (sOf (cr r)).erase v0 = {xr r, yr r} ∧ xr r ≠ yr r := fun r => by
      have hne : xr r ≠ yr r := (hex_yr r).choose_spec.2.symm
      refine ⟨(eq_of_subset_of_card_le
        (insert_subset (hxr_ray r) (singleton_subset_iff.mpr (hex_yr r).choose_spec.1))
        (by rw [card_pair hne, hray_card])).symm, hne⟩
    -- Notice yr 0 ∈ b0 (since c0 ∈ Cb, xr 0 ∈ a0, Disjoint a0 b0, and ray c0 = {xr 0, yr 0})!
    have hyr0_b0 : yr 0 ∈ b0 := by
      obtain ⟨y, hy⟩ := (mem_filter.mp hc0_Cb).2
      have hy_ray : y ∈ (sOf (cr 0)).erase v0 := (mem_inter.mp hy).2
      rw [(hray_eq 0).1, mem_insert, mem_singleton] at hy_ray
      rcases hy_ray with rfl | rfl
      · exfalso; exact Finset.disjoint_left.mp hab0_disj (by simpa using hxr_ab 0) (mem_inter.mp hy).1
      · exact (mem_inter.mp hy).1
    obtain ⟨z1, z2, hz12, hout_pair⟩ := card_eq_two.mp hOut_c
    obtain ⟨π, hπ_v0, hπ_xy, hπ_z1, hπ_z2, hπ_star, hπ_out⟩ :=
      hbuild_perm cr hcr_inj xr yr hray_eq z1 z2 ⟨hout_pair, hz12⟩
    have ha_eq : a0 = {xr 0, xr 1, xr 2} := by
      have hsub : ({xr 0, xr 1, xr 2} : Block13) ⊆ a0 := fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · simpa using hxr_ab 0
        · simpa using hxr_ab 1
        · simpa using hxr_ab 2
      have hne01 : xr 0 ≠ xr 1 := fun h =>
        Finset.disjoint_left.mp (hray_disj (cr 0) (cr 1) (hcr_ne 0 1 (by decide))) (hxr_ray 0) (by rw [h]; exact hxr_ray 1)
      have hne02 : xr 0 ≠ xr 2 := fun h =>
        Finset.disjoint_left.mp (hray_disj (cr 0) (cr 2) (hcr_ne 0 2 (by decide))) (hxr_ray 0) (by rw [h]; exact hxr_ray 2)
      have hne12 : xr 1 ≠ xr 2 := fun h =>
        Finset.disjoint_left.mp (hray_disj (cr 1) (cr 2) (hcr_ne 1 2 (by decide))) (hxr_ray 1) (by rw [h]; exact hxr_ray 2)
      exact (eq_of_subset_of_card_le hsub (by
        rw [card_insert_of_notMem (by simp [hne01, hne02]), card_pair hne12, hcard3 a0 (mem_filter.mp ha0T).1])).symm
    have hb_eq : b0 = {yr 0, xr 3, xr 4} := by
      have hsub : ({yr 0, xr 3, xr 4} : Block13) ⊆ b0 := fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hyr0_b0
        · simpa using hxr_ab 3
        · simpa using hxr_ab 4
      have hne03 : yr 0 ≠ xr 3 := fun h =>
        Finset.disjoint_left.mp (hray_disj (cr 0) (cr 3) (hcr_ne 0 3 (by decide))) (hyr_ray 0) (by rw [h]; exact hxr_ray 3)
      have hne04 : yr 0 ≠ xr 4 := fun h =>
        Finset.disjoint_left.mp (hray_disj (cr 0) (cr 4) (hcr_ne 0 4 (by decide))) (hyr_ray 0) (by rw [h]; exact hxr_ray 4)
      have hne34 : xr 3 ≠ xr 4 := fun h =>
        Finset.disjoint_left.mp (hray_disj (cr 3) (cr 4) (hcr_ne 3 4 (by decide))) (hxr_ray 3) (by rw [h]; exact hxr_ray 4)
      exact (eq_of_subset_of_card_le hsub (by
        rw [card_insert_of_notMem (by simp [hne03, hne04]), card_pair hne34, hcard3 b0 (mem_filter.mp hb0T).1])).symm
    have hfixed_in : ∀ t ∈ fixed2, toBlock t ∈ L3.image (fun b => b.image π) := fun t ht => by
      simp only [fixed2, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · refine mem_image.mpr ⟨a0, (mem_filter.mp ha0T).1, ?_⟩
        rw [ha_eq, image_insert, image_insert, image_singleton, (hπ_xy 0).1, (hπ_xy 1).1, (hπ_xy 2).1]
        exact toBlock_135
      · refine mem_image.mpr ⟨b0, (mem_filter.mp hb0T).1, ?_⟩
        rw [hb_eq, image_insert, image_insert, image_singleton, (hπ_xy 0).2, (hπ_xy 3).1, (hπ_xy 4).1]
        exact toBlock_279
    exact transport_struct_bounds L3 hcard3 hlin hL13 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq
      hd5 halpha2 π hπ_v0 hπ_star hπ_out fixed2 shape2_ok fixed2_valid (by decide) rfl hfixed_in

/-! ### Helper 3: `L3`-Neighbor Availability Lower Bound -/

/-- If `v ∉ Sc` and some `t ∈ L3` contains both `v` and some `u ∈ Sc`, then
`12 - 2 * d3 v - (Sc.card - 1) ≤ avail(v, Sc)`. -/
lemma avail_lb_l3_nbr (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (Sc : Block13) (v : Fin 13) (hvnotSc : v ∉ Sc)
    (u : Fin 13) (huSc : u ∈ Sc) (t : Block13) (htL : t ∈ L) (ht3 : 3 ≤ t.card)
    (hvt : v ∈ t) (hut : u ∈ t) :
    12 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card - (Sc.card - 1) ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e Sc).card := by
  let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
  have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
  have hEv_card : Ev.card + 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 12 := h12
  let Ebad := Ev.filter fun e => ¬ Disjoint e Sc
  have hsplit : (Ev.filter fun e => Disjoint e Sc).card + Ebad.card = Ev.card :=
    card_filter_add_card_filter_not _
  have hbad_le : Ebad.card ≤ (Sc.erase u).card := by
    have hmap : ∀ e ∈ Ebad, ∃ w ∈ Sc.erase u, e = {v, w} := fun e he => by
      have heEv : e ∈ Ev := (mem_filter.mp he).1
      obtain ⟨w, hwe, hwSc⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
      have hwne_v : w ≠ v := fun h => hvnotSc (h ▸ hwSc)
      have he_eq : e = {v, w} := (eq_of_subset_of_card_le
        (insert_subset (mem_filter.mp heEv).2.2 (singleton_subset_iff.mpr hwe))
        (by rw [card_pair hwne_v.symm, (mem_filter.mp heEv).2.1])).symm
      have hwne_u : w ≠ u := fun hwu => by
        have hene : e ≠ t := fun h => by have := (mem_filter.mp heEv).2.1; rw [h] at this; omega
        have hsub : ({v, w} : Block13) ⊆ e ∩ t :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp heEv).2.2, hvt⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwe, hwu.symm ▸ hut⟩))
        have hle := (card_le_card hsub).trans (hlin e (mem_filter.mp heEv).1 t htL hene)
        rw [card_pair hwne_v.symm] at hle; omega
      exact ⟨w, mem_erase.mpr ⟨hwne_u, hwSc⟩, he_eq⟩
    refine card_le_card_of_injOn (fun e => if h : e ∈ Ebad then (hmap e h).choose else u)
      (fun e he => by
        have he' := mem_coe.mp he; dsimp only; rw [dif_pos he']; exact mem_coe.mpr (hmap e he').choose_spec.1)
      (fun e1 h1 e2 h2 heq => by
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2; dsimp only at heq
        rw [dif_pos h1', dif_pos h2'] at heq
        rw [(hmap e1 h1').choose_spec.2, (hmap e2 h2').choose_spec.2, heq])
  rw [card_erase_of_mem huSc] at hbad_le
  change 12 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card - (Sc.card - 1) ≤
    (Ev.filter fun e => Disjoint e Sc).card
  omega

end E19H3Alpha2Norm


/-!
# Complete Closer for `BASE.H2.R1.H3.R1.H3` (`|L3| = 13, Δ_3 = 5, ¬ K_7, ¬ 3STAR, α(L3) ≤ 2`)

Modularly closes `BASE.H2.R1.H3.R1.H3` via:
1. `cols7_of_inj5`: tiny standalone injectivity helper for `Fin 7` color orderings `[5, f 0..f 4, 6]`.
2. `close_of_k7_alpha2_spec`: handles the `(1, 0, 1)` case where `w ∈ OutStar ∩ D2 ∩ S 6`.
3. `alpha2_load_le2`: proves `∀ c : Fin 5, load c ≤ 2` from `exists_global_balanced_schedule`.
4. `alpha2_exists_perm`: constructs `perm : Fin 5 ≃ Fin 5` separating any 2 `Tight1` vertices.
5. `close_of_k7_alpha2`: main closer calling `close_of_k7_exact_sched`.
-/

namespace E19H3Alpha2Close

open Finset E19BatchAEngine E19H1Infra E19H1Closers1 E19H3Alpha2 E19H3Alpha2DFS E19H3Alpha2Norm
open scoped Classical


private lemma filter_disj_le_of_eq {E : Finset Block13} {A B : Block13} {n : ℕ}
    {p : DecidablePred (fun e => Disjoint e A)} {q : DecidablePred (fun e => Disjoint e B)}
    (hAB : A = B) (hle : n ≤ (@Finset.filter _ _ q E).card) :
    n ≤ (@Finset.filter _ _ p E).card := by
  subst hAB; convert hle

private lemma cols7_of_inj5 (f : Fin 5 → Fin 5) (hf : Function.Injective f) :
    Function.Injective (fun t : Fin 7 =>
      if t.1 = 0 then (5 : Fin 7)
      else if h : t.1 ≤ 5 then ⟨(f ⟨t.1 - 1, by omega⟩).1, by omega⟩
      else 6) := by
  intro t1 t2 heq
  dsimp only at heq
  by_cases h10 : t1.1 = 0 <;> by_cases h20 : t2.1 = 0
  · exact Fin.ext (by omega)
  · rw [if_pos h10, if_neg h20] at heq
    split_ifs at heq with h25
    · have := congrArg Fin.val heq; dsimp at this; omega
    · exact absurd heq (by decide)
  · rw [if_neg h10, if_pos h20] at heq
    split_ifs at heq with h15
    · have := congrArg Fin.val heq; dsimp at this; omega
    · exact absurd heq (by decide)
  · rw [if_neg h10, if_neg h20] at heq
    by_cases h15 : t1.1 ≤ 5 <;> by_cases h25 : t2.1 ≤ 5
    · rw [dif_pos h15, dif_pos h25] at heq
      have hp : f ⟨t1.1 - 1, by omega⟩ = f ⟨t2.1 - 1, by omega⟩ := Fin.ext (congrArg (fun x : Fin 7 => x.1) heq)
      have := congrArg Fin.val (hf hp); dsimp at this; exact Fin.ext (by omega)
    · rw [dif_pos h15, dif_neg h25] at heq; have := congrArg Fin.val heq; dsimp at this; omega
    · rw [dif_neg h15, dif_pos h25] at heq; have := congrArg Fin.val heq; dsimp at this; omega
    · have := t1.2; have := t2.2; exact Fin.ext (by omega)

private lemma inj_fin5_of_triple (a b c d e : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hde : d ≠ e) :
    Function.Injective (fun r : Fin 5 =>
      match r.1 with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e) := by
  intro r1 r2 heq
  fin_cases r1 <;> fin_cases r2 <;> dsimp only at heq ⊢
  all_goals first
    | rfl
    | exact absurd heq hab | exact absurd heq hac | exact absurd heq hbc
    | exact absurd heq.symm hab | exact absurd heq.symm hac | exact absurd heq.symm hbc
    | exact absurd heq hda | exact absurd heq hdb | exact absurd heq hdc
    | exact absurd heq.symm hda | exact absurd heq.symm hdb | exact absurd heq.symm hdc
    | exact absurd heq hea | exact absurd heq heb | exact absurd heq hec
    | exact absurd heq.symm hea | exact absurd heq.symm heb | exact absurd heq.symm hec
    | exact absurd heq hde | exact absurd heq.symm hde

set_option maxHeartbeats 800000 in
/-- Helper: special case `D0 = {s}`, `act = {s, w}`, `w ∈ OutStar ∩ D2 ∩ S 6`. -/
private lemma close_of_k7_alpha2_spec (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L.filter fun b => 3 ≤ b.card)
    (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Block13)
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    (hS_star : ∀ c : Fin 5, v0 ∈ S ⟨c.1, by omega⟩ ∧ (S ⟨c.1, by omega⟩).card ≤ 6)
    (hS_5 : v0 ∉ S 5 ∧ (S 5).card ≤ 6)
    (hS_6 : v0 ∉ S 6 ∧ (S 6).card ≤ 3)
    (hvcnt : ∀ v : Fin 13, (Finset.univ.filter fun c : Fin 7 => v ∈ S c).card ≤
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card)
    (t6 : Block13) (ht6L : t6 ∈ L.filter fun b => 3 ≤ b.card) (ht60 : v0 ∉ t6) (hsub6 : S 6 ⊆ t6)
    (s w : Fin 13) (hsw : s ≠ w)
    (hds0 : ((L.filter fun b => 3 ≤ b.card).filter fun b => s ∈ b).card = 0)
    (hdw2 : ((L.filter fun b => 3 ≤ b.card).filter fun b => w ∈ b).card = 2)
    (hwOut : w ∈ (Finset.univ.erase v0) \ Finset.univ.biUnion fun c : Fin 5 => (sOf c).erase v0)
    (hwS6 : w ∈ S 6)
    (hact_eq_sw : (Finset.univ.filter fun v : Fin 13 =>
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) = {s, w}) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  have hds0' : d3 s = 0 := hds0
  have hdw2' : d3 w = 2 := hdw2
  let Vstar : Block13 := Finset.univ.biUnion fun c : Fin 5 => (sOf c).erase v0
  let OutStar : Block13 := (Finset.univ.erase v0) \ Vstar
  have hcard3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have h1 := (mem_filter.mp hb).2; have h2 := hb3 b (mem_filter.mp hb).1; omega
  have hL3_lin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  have hOut_c : OutStar.card = 2 := by
    have hray_d : ∀ c1 c2 : Fin 5, c1 ≠ c2 → Disjoint ((sOf c1).erase v0) ((sOf c2).erase v0) := fun c1 c2 h12 =>
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        have hsub : ({v0, x} : Block13) ⊆ sOf c1 ∩ sOf c2 :=
          insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩))
        have := (card_le_card hsub).trans (hL3_lin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => h12 (hsOf_inj h)))
        rw [card_pair (mem_erase.mp hx1).1.symm] at this; omega
    have hV10 : Vstar.card = 10 := by
      rw [card_biUnion (fun c1 _ c2 _ h => hray_d c1 c2 h)]
      simp [card_erase_of_mem (hsOf_v0 _), hcard3 _ (hsOf_mem _)]
    have hVsub : Vstar ⊆ Finset.univ.erase v0 := fun x hx => by
      obtain ⟨c, _, hxc⟩ := mem_biUnion.mp hx; exact mem_erase.mpr ⟨(mem_erase.mp hxc).1, mem_univ _⟩
    dsimp only [OutStar]; rw [card_sdiff_of_subset hVsub, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin, hV10]
  have hs_out : s ∈ OutStar := by
    have hsne0 : s ≠ v0 := fun h => by
      have hpos : 1 ≤ d3 v0 := card_pos.mpr ⟨sOf 0, mem_filter.mpr ⟨hsOf_mem 0, hsOf_v0 0⟩⟩
      change d3 s = 0 at hds0; rw [h] at hds0; omega
    have hsnV : s ∉ Vstar := fun h => by
      obtain ⟨c, _, hsc⟩ := mem_biUnion.mp h
      have hpos : 1 ≤ d3 s := card_pos.mpr ⟨sOf c, mem_filter.mpr ⟨hsOf_mem c, (mem_erase.mp hsc).2⟩⟩
      change d3 s = 0 at hds0; omega
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hsne0, mem_univ _⟩, hsnV⟩
  have hOut_eq : OutStar = {s, w} := (eq_of_subset_of_card_le
    (insert_subset hs_out (singleton_subset_iff.mpr hwOut)) (by rw [card_pair hsw, hOut_c])).symm
  have hs_notS : ∀ c : Fin 7, s ∉ S c := fun c hsc => by
    have h1 := hvcnt s; change (Finset.univ.filter fun c : Fin 7 => s ∈ S c).card ≤ d3 s at h1
    have hpos : 1 ≤ (Finset.univ.filter fun c : Fin 7 => s ∈ S c).card :=
      card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hsc⟩⟩
    change d3 s = 0 at hds0; omega
  have hav_gen6 : ∀ (v : Fin 13) (c : Fin 7), (S c).card ≤ 6 → v ∉ S c →
      12 - 2 * d3 v - 6 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card := fun v c hSc hvnot =>
    le_trans (by change 12 - 2 * d3 v - 6 ≤ 12 - 2 * d3 v - (S c).card; omega)
      (avail_lb_general L hsize hlin hcov hb3 (S c) v hvnot)
  have hav_c6 : ∀ (v : Fin 13), v ∉ S 6 →
      12 - 2 * d3 v - 3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S 6)).card := fun v hvnot =>
    le_trans (by have hSc := hS_6.2; change 12 - 2 * d3 v - 3 ≤ 12 - 2 * d3 v - (S 6).card; omega)
      (avail_lb_general L hsize hlin hcov hb3 (S 6) v hvnot)
  have hwt6 : w ∈ t6 := hsub6 hwS6
  have ht6_er2 : (t6.erase w).card = 2 := by rw [card_erase_of_mem hwt6, hcard3 t6 ht6L]
  obtain ⟨u1, u2, hu12, ht6_er_eq⟩ := card_eq_two.mp ht6_er2
  have hu_in_V : ∀ u ∈ t6.erase w, u ∈ Vstar := fun u hu => by
    have hut6 : u ∈ t6 := (mem_erase.mp hu).2
    have hne_w : u ≠ w := (mem_erase.mp hu).1
    have hne_v0 : u ≠ v0 := fun h => ht60 (h ▸ hut6)
    have hne_s : u ≠ s := fun h => by
      have hpos : 1 ≤ d3 u := card_pos.mpr ⟨t6, mem_filter.mpr ⟨ht6L, hut6⟩⟩
      change d3 s = 0 at hds0; rw [h] at hpos; omega
    by_contra hnotV
    have huO : u ∈ OutStar := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne_v0, mem_univ _⟩, hnotV⟩
    rw [hOut_eq, mem_insert, mem_singleton] at huO
    exact huO.elim hne_s hne_w
  have hu1_t6 : u1 ∈ t6 := (mem_erase.mp (ht6_er_eq ▸ mem_insert_self _ _)).2
  have hu2_t6 : u2 ∈ t6 := (mem_erase.mp (ht6_er_eq ▸ mem_insert_of_mem (mem_singleton_self _))).2
  obtain ⟨c1, _, hu1_c1⟩ := mem_biUnion.mp (hu_in_V u1 (ht6_er_eq ▸ mem_insert_self _ _))
  obtain ⟨c2, _, hu2_c2⟩ := mem_biUnion.mp (hu_in_V u2 (ht6_er_eq ▸ mem_insert_of_mem (mem_singleton_self _)))
  have hc12 : c1 ≠ c2 := fun h => by
    subst h
    have hne : t6 ≠ sOf c1 := fun heq => ht60 (heq ▸ hsOf_v0 c1)
    have hsub : ({u1, u2} : Block13) ⊆ t6 ∩ sOf c1 :=
      insert_subset (mem_inter.mpr ⟨hu1_t6, (mem_erase.mp hu1_c1).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu2_t6, (mem_erase.mp hu2_c2).2⟩))
    have := (card_le_card hsub).trans (hL3_lin t6 ht6L (sOf c1) (hsOf_mem c1) hne)
    rw [card_pair hu12] at this; omega
  have hcol_lt5 : ∀ c : Fin 5, (c3 ⟨sOf c, hsOf_mem c⟩).1 < 5 := fun c => by
    have hne5 : c3 ⟨sOf c, hsOf_mem c⟩ ≠ 5 := fun h => hS_5.1 (h ▸ hS_cov ⟨sOf c, hsOf_mem c⟩ (hsOf_v0 c))
    have hne6 : c3 ⟨sOf c, hsOf_mem c⟩ ≠ 6 := fun h => hS_6.1 (h ▸ hS_cov ⟨sOf c, hsOf_mem c⟩ (hsOf_v0 c))
    have hlt := (c3 ⟨sOf c, hsOf_mem c⟩).2; omega
  let k1 : Fin 5 := ⟨(c3 ⟨sOf c1, hsOf_mem c1⟩).1, hcol_lt5 c1⟩
  let k2 : Fin 5 := ⟨(c3 ⟨sOf c2, hsOf_mem c2⟩).1, hcol_lt5 c2⟩
  have hk12 : k1 ≠ k2 := fun h => by
    have heq : c3 ⟨sOf c1, hsOf_mem c1⟩ = c3 ⟨sOf c2, hsOf_mem c2⟩ := Fin.ext (congrArg (fun x : Fin 5 => x.1) h)
    exact hc3 ⟨sOf c1, hsOf_mem c1⟩ ⟨sOf c2, hsOf_mem c2⟩
      (fun h' => hc12 (hsOf_inj (congrArg Subtype.val h')))
      ⟨v0, mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩⟩ heq
  have hav_wk : ∀ (k : Fin 5) (u : Fin 13), u ∈ t6 → u ∈ S ⟨k.1, by omega⟩ → w ∉ S ⟨k.1, by omega⟩ →
      3 ≤ ((L.filter fun e => e.card = 2 ∧ w ∈ e).filter fun e => Disjoint e (S ⟨k.1, by omega⟩)).card := by
    intro k u hut6 huSk hwSk
    let k7 : Fin 7 := ⟨k.1, by omega⟩
    have h6 : (S k7).card ≤ 6 := (hS_star k).2
    exact le_trans (by change 3 ≤ 12 - 2 * d3 w - ((S k7).card - 1); omega)
      (avail_lb_l3_nbr L hsize hlin hcov hb3 (S k7) w hwSk u huSk t6
        (mem_filter.mp ht6L).1 (mem_filter.mp ht6L).2 hwt6 hut6)
  have hu1_Sk1 : u1 ∈ S ⟨k1.1, by omega⟩ := hS_cov ⟨sOf c1, hsOf_mem c1⟩ (mem_erase.mp hu1_c1).2
  have hu2_Sk2 : u2 ∈ S ⟨k2.1, by omega⟩ := hS_cov ⟨sOf c2, hsOf_mem c2⟩ (mem_erase.mp hu2_c2).2
  have hw_in_le1 : ((Finset.univ.filter fun c : Fin 7 => w ∈ S c).erase 6).card ≤ 1 := by
    have h2 := hvcnt w; change (Finset.univ.filter fun c : Fin 7 => w ∈ S c).card ≤ d3 w at h2
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ 6, hwS6⟩)]; change d3 w = 2 at hdw2; omega
  by_cases hwS5 : w ∈ S 5
  · have hw_not5 : ∀ c : Fin 5, w ∉ S ⟨c.1, by omega⟩ := fun c hwc => by
      have hcne5 : (⟨c.1, by omega⟩ : Fin 7) ≠ 5 := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hcne6 : (⟨c.1, by omega⟩ : Fin 7) ≠ 6 := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hsub : ({5, ⟨c.1, by omega⟩} : Finset (Fin 7)) ⊆ (Finset.univ.filter fun x : Fin 7 => w ∈ S x).erase 6 :=
        insert_subset (mem_erase.mpr ⟨by decide, mem_filter.mpr ⟨mem_univ _, hwS5⟩⟩)
          (singleton_subset_iff.mpr (mem_erase.mpr ⟨hcne6, mem_filter.mpr ⟨mem_univ _, hwc⟩⟩))
      have := (card_le_card hsub).trans hw_in_le1; rw [card_pair hcne5.symm] at this; omega
    have hrem3 : (Finset.univ \ ({k1, k2} : Finset (Fin 5))).card = 3 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hk12]
    obtain ⟨k3, k4, k5, hk34, hk35, hk45, hrem_eq⟩ := card_eq_three.mp hrem3
    have hk3_n : k3 ≠ k1 ∧ k3 ≠ k2 := by have := mem_sdiff.mp (hrem_eq ▸ mem_insert_self k3 _); simp at this; tauto
    have hk4_n : k4 ≠ k1 ∧ k4 ≠ k2 := by have := mem_sdiff.mp (hrem_eq ▸ mem_insert_of_mem (mem_insert_self k4 _)); simp at this; tauto
    have hk5_n : k5 ≠ k1 ∧ k5 ≠ k2 := by have := mem_sdiff.mp (hrem_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self k5))); simp at this; tauto
    let f5 : Fin 5 → Fin 5 := fun r => match r.1 with | 0 => k3 | 1 => k1 | 2 => k2 | 3 => k4 | _ => k5
    have hf5_inj : Function.Injective f5 :=
      inj_fin5_of_triple k3 k1 k2 k4 k5 hk3_n.1 hk3_n.2 hk12 hk34.symm hk4_n.1 hk4_n.2 hk35.symm hk5_n.1 hk5_n.2 hk45
    let cols : Fin 7 → Fin 7 := fun t =>
      if t.1 = 0 then 5 else if h : t.1 ≤ 5 then ⟨(f5 ⟨t.1 - 1, by omega⟩).1, by omega⟩ else 6
    have hcol0 : cols 0 = 5 := rfl
    have hcol1 : cols 1 = ⟨k3.1, by omega⟩ := rfl
    have hcol2 : cols 2 = ⟨k1.1, by omega⟩ := rfl
    have hcol3 : cols 3 = ⟨k2.1, by omega⟩ := rfl
    have hcol4 : cols 4 = ⟨k4.1, by omega⟩ := rfl
    have hcol6 : cols 6 = 6 := rfl
    let A : Fin 7 → Block13 := fun t =>
      match t.1 with | 0 => {s} | 1 => {s, w} | 2 => {s, w} | 3 => {s, w} | 4 => {s} | 5 => ∅ | _ => {s}
    refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols (cols7_of_inj5 f5 hf5_inj) s A ?_
      (fun t v => if v = s then 2 else if t.1 = 1 then 2 else if t.1 = 2 then 2 else 1) ?_ ?_
    · intro v
      by_cases hvs : v = s
      · rw [hvs]
        have heq : (Finset.univ.filter fun t : Fin 7 => s ∈ A t) = {0, 1, 2, 3, 4, 6} := by ext t; fin_cases t <;> simp [A]
        change (Finset.univ.filter fun t : Fin 7 => s ∈ A t).card =
          if d3 s ≤ 2 then 7 - 2 * d3 s - (if s = s then 1 else 0) else 0
        rw [heq, if_pos (by omega), if_pos rfl, hds0']; decide
      · by_cases hvw : v = w
        · rw [hvw]
          have heq : (Finset.univ.filter fun t : Fin 7 => w ∈ A t) = {1, 2, 3} := by ext t; fin_cases t <;> simp [A, hsw.symm]
          change (Finset.univ.filter fun t : Fin 7 => w ∈ A t).card =
            if d3 w ≤ 2 then 7 - 2 * d3 w - (if w = s then 1 else 0) else 0
          rw [heq, if_pos (by omega), if_neg hsw.symm, hdw2']; decide
        · have hnot : ¬ d3 v ≤ 2 := fun h => by
            have hm : v ∈ ({s, w} : Block13) := hact_eq_sw ▸ mem_filter.mpr ⟨mem_univ _, h⟩
            exact (mem_insert.mp hm).elim hvs (fun h' => hvw (mem_singleton.mp h'))
          have hemp : (Finset.univ.filter fun t : Fin 7 => v ∈ A t) = ∅ := by ext t; fin_cases t <;> simp [A, hvs, hvw]
          change (Finset.univ.filter fun t : Fin 7 => v ∈ A t).card =
            if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = s then 1 else 0) else 0
          rw [hemp, if_neg hnot]; rfl
    · intro t v hv
      fin_cases t <;> dsimp only at hv ⊢
      · simp only [A, mem_singleton] at hv; rw [hv]
        have h0 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 0 ∧ s ∈ A t') = ∅ := by ext x; fin_cases x <;> simp
        rw [h0, card_empty]; simp only [↓reduceIte]
        exact filter_disj_le_of_eq (congrArg S hcol0) (le_trans (by omega) (hav_gen6 s 5 hS_5.2 (hs_notS 5)))
      · simp only [A, mem_insert, mem_singleton] at hv; rcases hv with hv' | hv' <;> rw [hv']
        · have h1 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 1 ∧ s ∈ A t') = {0} := by ext x; fin_cases x <;> simp [A]
          rw [h1, card_singleton]; simp only [↓reduceIte]
          exact filter_disj_le_of_eq (congrArg S hcol1) (le_trans (by omega) (hav_gen6 s ⟨k3.1, by omega⟩ (hS_star k3).2 (hs_notS _)))
        · have h1 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 1 ∧ w ∈ A t') = ∅ := by ext x; fin_cases x <;> simp [A, hsw.symm]
          rw [h1, card_empty, if_neg hsw.symm]; simp only [↓reduceIte]
          exact filter_disj_le_of_eq (congrArg S hcol1) (le_trans (by omega) (hav_gen6 w ⟨k3.1, by omega⟩ (hS_star k3).2 (hw_not5 k3)))
      · simp only [A, mem_insert, mem_singleton] at hv; rcases hv with hv' | hv' <;> rw [hv']
        · have h2 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 2 ∧ s ∈ A t') = {0, 1} := by ext x; fin_cases x <;> simp [A]
          rw [h2]; simp only [↓reduceIte]
          have hc : ({0, 1} : Finset (Fin 7)).card = 2 := by decide
          exact filter_disj_le_of_eq (congrArg S hcol2) (le_trans (by omega) (hav_gen6 s ⟨k1.1, by omega⟩ (hS_star k1).2 (hs_notS _)))
        · have h2 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 2 ∧ w ∈ A t') = {1} := by ext x; fin_cases x <;> simp [A, hsw.symm]
          rw [h2, card_singleton, if_neg hsw.symm]; simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
          exact filter_disj_le_of_eq (congrArg S hcol2) (le_trans (by omega) (hav_wk k1 u1 hu1_t6 hu1_Sk1 (hw_not5 k1)))
      · simp only [A, mem_insert, mem_singleton] at hv; rcases hv with hv' | hv' <;> rw [hv']
        · have h3 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 3 ∧ s ∈ A t') = {0, 1, 2} := by ext x; fin_cases x <;> simp [A]
          rw [h3]; simp only [↓reduceIte]
          have hc : ({0, 1, 2} : Finset (Fin 7)).card = 3 := by decide
          exact filter_disj_le_of_eq (congrArg S hcol3) (le_trans (by omega) (hav_gen6 s ⟨k2.1, by omega⟩ (hS_star k2).2 (hs_notS _)))
        · have h3 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 3 ∧ w ∈ A t') = {1, 2} := by ext x; fin_cases x <;> simp [A, hsw.symm]
          rw [h3, if_neg hsw.symm]; simp only [show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
          have hc : ({1, 2} : Finset (Fin 7)).card = 2 := by decide
          exact filter_disj_le_of_eq (congrArg S hcol3) (le_trans (by omega) (hav_wk k2 u2 hu2_t6 hu2_Sk2 (hw_not5 k2)))
      · simp only [A, mem_singleton] at hv; rw [hv]
        have h4 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 4 ∧ s ∈ A t') = {0, 1, 2, 3} := by ext x; fin_cases x <;> simp [A]
        rw [h4]; simp only [↓reduceIte]
        have hc : ({0, 1, 2, 3} : Finset (Fin 7)).card = 4 := by decide
        exact filter_disj_le_of_eq (congrArg S hcol4) (le_trans (by omega) (hav_gen6 s ⟨k4.1, by omega⟩ (hS_star k4).2 (hs_notS _)))
      · simp [A] at hv
      · simp only [A, mem_singleton] at hv; rw [hv]
        have h6 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ s ∈ A t') = {0, 1, 2, 3, 4} := by ext x; fin_cases x <;> simp [A]
        rw [h6]; simp only [↓reduceIte]
        have hc : ({0, 1, 2, 3, 4} : Finset (Fin 7)).card = 5 := by decide
        exact filter_disj_le_of_eq (congrArg S hcol6) (le_trans (by omega) (hav_c6 s (hs_notS 6)))
    · intro t b
      have hA_sub : A t ⊆ {s, w} := by fin_cases t <;> simp [A]
      by_cases hb0 : b = 0
      · subst hb0
        suffices hemp : ((A t).filter fun v => (if v = s then 2 else if t.1 = 1 then 2 else if t.1 = 2 then 2 else 1) ≤ 0) = ∅ by
          rw [hemp, card_empty]
        exact eq_empty_iff_forall_notMem.mpr fun v hv => by have hsc := (mem_filter.mp hv).2; split_ifs at hsc <;> omega
      · by_cases hb1 : b = 1
        · subst hb1
          have hsub : ((A t).filter fun v => (if v = s then 2 else if t.1 = 1 then 2 else if t.1 = 2 then 2 else 1) ≤ 1) ⊆ {w} := fun v hv => by
            have hvA := hA_sub (mem_filter.mp hv).1; have hsc := (mem_filter.mp hv).2
            rcases mem_insert.mp hvA with rfl | hvw
            · rw [if_pos rfl] at hsc; omega
            · exact hvw
          exact (card_le_card hsub).trans (by rw [card_singleton])
        · exact (card_le_card ((filter_subset _ _).trans hA_sub)).trans (by rw [card_pair hsw]; omega)
  · -- w ∉ S 5!
    have hex_kgood : ∃ (kg : Fin 5) (ug : Fin 13), ug ∈ t6 ∧ ug ∈ S ⟨kg.1, by omega⟩ ∧ w ∉ S ⟨kg.1, by omega⟩ := by
      by_cases h1 : w ∉ S ⟨k1.1, by omega⟩
      · exact ⟨k1, u1, hu1_t6, hu1_Sk1, h1⟩
      · push Not at h1
        by_cases h2 : w ∉ S ⟨k2.1, by omega⟩
        · exact ⟨k2, u2, hu2_t6, hu2_Sk2, h2⟩
        · push Not at h2; exfalso
          have hne16 : (⟨k1.1, by omega⟩ : Fin 7) ≠ 6 := by intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hne26 : (⟨k2.1, by omega⟩ : Fin 7) ≠ 6 := by intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hne12 : (⟨k1.1, by omega⟩ : Fin 7) ≠ ⟨k2.1, by omega⟩ := fun h => hk12 (Fin.ext (congrArg (fun x : Fin 7 => x.1) h))
          have hsub : ({⟨k1.1, by omega⟩, ⟨k2.1, by omega⟩} : Finset (Fin 7)) ⊆
              (Finset.univ.filter fun c : Fin 7 => w ∈ S c).erase 6 :=
            insert_subset (mem_erase.mpr ⟨hne16, mem_filter.mpr ⟨mem_univ _, h1⟩⟩)
              (singleton_subset_iff.mpr (mem_erase.mpr ⟨hne26, mem_filter.mpr ⟨mem_univ _, h2⟩⟩))
          have := (card_le_card hsub).trans hw_in_le1; rw [card_pair hne12] at this; omega
    obtain ⟨kg, ug, hug_t6, hug_S, hwg⟩ := hex_kgood
    have hex_kf : ∃ kf : Fin 5, kf ≠ kg ∧ w ∉ S ⟨kf.1, by omega⟩ := by
      have hbad_le1 : (Finset.univ.filter fun c : Fin 5 => w ∈ S ⟨c.1, by omega⟩).card ≤ 1 := by
        have hinj : (Finset.univ.filter fun c : Fin 5 => w ∈ S ⟨c.1, by omega⟩).card ≤
            ((Finset.univ.filter fun c : Fin 7 => w ∈ S c).erase 6).card :=
          card_le_card_of_injOn (fun c : Fin 5 => (⟨c.1, by omega⟩ : Fin 7))
            (fun c hc => mem_coe.mpr (mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hc)).2⟩⟩))
            (fun c1 _ c2 _ h => Fin.ext (congrArg (fun x : Fin 7 => x.1) h))
        exact hinj.trans hw_in_le1
      have hpos : 0 < ((Finset.univ.erase kg) \ Finset.univ.filter fun c : Fin 5 => w ∈ S ⟨c.1, by omega⟩).card := by
        have := card_sdiff_add_card_inter (Finset.univ.erase kg) (Finset.univ.filter fun c : Fin 5 => w ∈ S ⟨c.1, by omega⟩)
        have h1 : (Finset.univ.erase kg).card = 4 := by rw [card_erase_of_mem (mem_univ kg), card_univ, Fintype.card_fin]
        have h2 := (card_le_card (inter_subset_right (s₁ := Finset.univ.erase kg))).trans hbad_le1; omega
      obtain ⟨kf, hkf⟩ := card_pos.mp hpos
      exact ⟨kf, (mem_erase.mp (mem_sdiff.mp hkf).1).1, fun h => (mem_sdiff.mp hkf).2 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
    obtain ⟨kf, hkf_ne, hwf⟩ := hex_kf
    have hrem3 : (Finset.univ \ ({kf, kg} : Finset (Fin 5))).card = 3 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hkf_ne]
    obtain ⟨r1, r2, r3, hr12, hr13, hr23, hrem3_eq⟩ := card_eq_three.mp hrem3
    have hr1_n : r1 ≠ kf ∧ r1 ≠ kg := by have := mem_sdiff.mp (hrem3_eq ▸ mem_insert_self r1 _); simp at this; tauto
    have hr2_n : r2 ≠ kf ∧ r2 ≠ kg := by have := mem_sdiff.mp (hrem3_eq ▸ mem_insert_of_mem (mem_insert_self r2 _)); simp at this; tauto
    have hr3_n : r3 ≠ kf ∧ r3 ≠ kg := by have := mem_sdiff.mp (hrem3_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self r3))); simp at this; tauto
    let f5 : Fin 5 → Fin 5 := fun r => match r.1 with | 0 => kf | 1 => kg | 2 => r1 | 3 => r2 | _ => r3
    have hf5_inj : Function.Injective f5 :=
      inj_fin5_of_triple kf kg r1 r2 r3 hkf_ne hr1_n.1.symm hr1_n.2.symm hr2_n.1 hr2_n.2 hr12.symm hr3_n.1 hr3_n.2 hr13.symm hr23
    let cols : Fin 7 → Fin 7 := fun t =>
      if t.1 = 0 then 5 else if h : t.1 ≤ 5 then ⟨(f5 ⟨t.1 - 1, by omega⟩).1, by omega⟩ else 6
    have hcol0 : cols 0 = 5 := rfl
    have hcol1 : cols 1 = ⟨kf.1, by omega⟩ := rfl
    have hcol2 : cols 2 = ⟨kg.1, by omega⟩ := rfl
    have hcol3 : cols 3 = ⟨r1.1, by omega⟩ := rfl
    have hcol4 : cols 4 = ⟨r2.1, by omega⟩ := rfl
    have hcol6 : cols 6 = 6 := rfl
    let A : Fin 7 → Block13 := fun t =>
      match t.1 with | 0 => {s, w} | 1 => {s, w} | 2 => {s, w} | 3 => {s} | 4 => {s} | 5 => ∅ | _ => {s}
    refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols (cols7_of_inj5 f5 hf5_inj) s A ?_
      (fun t v => if v = s then 2 else if t.1 = 0 then 2 else 1) ?_ ?_
    · intro v
      by_cases hvs : v = s
      · rw [hvs]
        have heq : (Finset.univ.filter fun t : Fin 7 => s ∈ A t) = {0, 1, 2, 3, 4, 6} := by ext t; fin_cases t <;> simp [A]
        change (Finset.univ.filter fun t : Fin 7 => s ∈ A t).card =
          if d3 s ≤ 2 then 7 - 2 * d3 s - (if s = s then 1 else 0) else 0
        rw [heq, if_pos (by omega), if_pos rfl, hds0']; decide
      · by_cases hvw : v = w
        · rw [hvw]
          have heq : (Finset.univ.filter fun t : Fin 7 => w ∈ A t) = {0, 1, 2} := by ext t; fin_cases t <;> simp [A, hsw.symm]
          change (Finset.univ.filter fun t : Fin 7 => w ∈ A t).card =
            if d3 w ≤ 2 then 7 - 2 * d3 w - (if w = s then 1 else 0) else 0
          rw [heq, if_pos (by omega), if_neg hsw.symm, hdw2']; decide
        · have hnot : ¬ d3 v ≤ 2 := fun h => by
            have hm : v ∈ ({s, w} : Block13) := hact_eq_sw ▸ mem_filter.mpr ⟨mem_univ _, h⟩
            exact (mem_insert.mp hm).elim hvs (fun h' => hvw (mem_singleton.mp h'))
          have hemp : (Finset.univ.filter fun t : Fin 7 => v ∈ A t) = ∅ := by ext t; fin_cases t <;> simp [A, hvs, hvw]
          change (Finset.univ.filter fun t : Fin 7 => v ∈ A t).card =
            if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = s then 1 else 0) else 0
          rw [hemp, if_neg hnot]; rfl
    · intro t v hv
      fin_cases t <;> dsimp only at hv ⊢
      · simp only [A, mem_insert, mem_singleton] at hv; rcases hv with hv' | hv' <;> rw [hv']
        · have h0 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 0 ∧ s ∈ A t') = ∅ := by ext x; fin_cases x <;> simp
          rw [h0, card_empty]; simp only [↓reduceIte]
          exact filter_disj_le_of_eq (congrArg S hcol0) (le_trans (by omega) (hav_gen6 s 5 hS_5.2 (hs_notS 5)))
        · have h0 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 0 ∧ w ∈ A t') = ∅ := by ext x; fin_cases x <;> simp
          rw [h0, card_empty, if_neg hsw.symm]; simp only [↓reduceIte]
          exact filter_disj_le_of_eq (congrArg S hcol0) (le_trans (by omega) (hav_gen6 w 5 hS_5.2 hwS5))
      · simp only [A, mem_insert, mem_singleton] at hv; rcases hv with hv' | hv' <;> rw [hv']
        · have h1 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 1 ∧ s ∈ A t') = {0} := by ext x; fin_cases x <;> simp [A]
          rw [h1, card_singleton]; simp only [↓reduceIte]
          exact filter_disj_le_of_eq (congrArg S hcol1) (le_trans (by omega) (hav_gen6 s ⟨kf.1, by omega⟩ (hS_star kf).2 (hs_notS _)))
        · have h1 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 1 ∧ w ∈ A t') = {0} := by ext x; fin_cases x <;> simp [A, hsw.symm]
          rw [h1, card_singleton, if_neg hsw.symm]; simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
          exact filter_disj_le_of_eq (congrArg S hcol1) (le_trans (by omega) (hav_gen6 w ⟨kf.1, by omega⟩ (hS_star kf).2 hwf))
      · simp only [A, mem_insert, mem_singleton] at hv; rcases hv with hv' | hv' <;> rw [hv']
        · have h2 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 2 ∧ s ∈ A t') = {0, 1} := by ext x; fin_cases x <;> simp [A]
          rw [h2]; simp only [↓reduceIte]
          have hc : ({0, 1} : Finset (Fin 7)).card = 2 := by decide
          exact filter_disj_le_of_eq (congrArg S hcol2) (le_trans (by omega) (hav_gen6 s ⟨kg.1, by omega⟩ (hS_star kg).2 (hs_notS _)))
        · have h2 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 2 ∧ w ∈ A t') = {0, 1} := by ext x; fin_cases x <;> simp [A, hsw.symm]
          rw [h2, if_neg hsw.symm]; simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte]
          have hc : ({0, 1} : Finset (Fin 7)).card = 2 := by decide
          exact filter_disj_le_of_eq (congrArg S hcol2) (le_trans (by omega) (hav_wk kg ug hug_t6 hug_S hwg))
      · simp only [A, mem_singleton] at hv; rw [hv]
        have h3 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 3 ∧ s ∈ A t') = {0, 1, 2} := by ext x; fin_cases x <;> simp [A]
        rw [h3]; simp only [↓reduceIte]
        have hc : ({0, 1, 2} : Finset (Fin 7)).card = 3 := by decide
        exact filter_disj_le_of_eq (congrArg S hcol3) (le_trans (by omega) (hav_gen6 s ⟨r1.1, by omega⟩ (hS_star r1).2 (hs_notS _)))
      · simp only [A, mem_singleton] at hv; rw [hv]
        have h4 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 4 ∧ s ∈ A t') = {0, 1, 2, 3} := by ext x; fin_cases x <;> simp [A]
        rw [h4]; simp only [↓reduceIte]
        have hc : ({0, 1, 2, 3} : Finset (Fin 7)).card = 4 := by decide
        exact filter_disj_le_of_eq (congrArg S hcol4) (le_trans (by omega) (hav_gen6 s ⟨r2.1, by omega⟩ (hS_star r2).2 (hs_notS _)))
      · simp [A] at hv
      · simp only [A, mem_singleton] at hv; rw [hv]
        have h6 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ s ∈ A t') = {0, 1, 2, 3, 4} := by ext x; fin_cases x <;> simp [A]
        rw [h6]; simp only [↓reduceIte]
        have hc : ({0, 1, 2, 3, 4} : Finset (Fin 7)).card = 5 := by decide
        exact filter_disj_le_of_eq (congrArg S hcol6) (le_trans (by omega) (hav_c6 s (hs_notS 6)))
    · intro t b
      have hA_sub : A t ⊆ {s, w} := by fin_cases t <;> simp [A]
      by_cases hb0 : b = 0
      · subst hb0
        suffices hemp : ((A t).filter fun v => (if v = s then 2 else if t.1 = 0 then 2 else 1) ≤ 0) = ∅ by
          rw [hemp, card_empty]
        exact eq_empty_iff_forall_notMem.mpr fun v hv => by have hsc := (mem_filter.mp hv).2; split_ifs at hsc <;> omega
      · by_cases hb1 : b = 1
        · subst hb1
          have hsub : ((A t).filter fun v => (if v = s then 2 else if t.1 = 0 then 2 else 1) ≤ 1) ⊆ {w} := fun v hv => by
            have hvA := hA_sub (mem_filter.mp hv).1; have hsc := (mem_filter.mp hv).2
            rcases mem_insert.mp hvA with rfl | hvw
            · rw [if_pos rfl] at hsc; omega
            · exact hvw
          exact (card_le_card hsub).trans (by rw [card_singleton])
        · exact (card_le_card ((filter_subset _ _).trans hA_sub)).trans (by rw [card_pair hsw]; omega)

/-- Helper: balanced schedule on `Fin 5` has load ≤ 2 on every color. -/
private lemma alpha2_load_le2
    (d3 : Fin 13 → ℕ) (S : Fin 7 → Block13) (s : Fin 13) (rem : Fin 13 → ℕ)
    (Sch : Fin 13 → Finset (Fin 5))
    (act D0 D1 D2 : Block13)
    (hact_def : act = Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2)
    (hD0_def : D0 = Finset.univ.filter fun v : Fin 13 => d3 v = 0)
    (hD1_def : D1 = Finset.univ.filter fun v : Fin 13 => d3 v = 1)
    (hD2_def : D2 = Finset.univ.filter fun v : Fin 13 => d3 v = 2)
    (hD0_le2 : D0.card ≤ 2) (hD1_le2 : D1.card ≤ 2) (hD2_le2 : D2.card ≤ 2)
    (hD0_2 : D0.card = 2 → act.card = 2) (hD0_1 : D0.card = 1 → act.card ≤ 2)
    (hD0_notS : ∀ v, d3 v = 0 → ∀ c : Fin 7, v ∉ S c)
    (hrem_def : ∀ v : Fin 13, rem v = if d3 v ≤ 2 then
      (7 - 2 * d3 v - (if v = s then 1 else 0)) - (if v ∉ S 5 then 1 else 0) - (if v ∉ S 6 then 1 else 0) else 0)
    (hrem_slack : ∀ v ∈ act, rem v + (Finset.univ.filter fun c : Fin 5 => v ∈ S ⟨c.1, by omega⟩).card + d3 v ≤ 5)
    (hsum_rem_le9 : ∑ v ∈ act, rem v ≤ 9)
    (hS5_act_le1 : (S 5 ∩ act).card ≤ 1) (hS6_act_le1 : (S 6 ∩ act).card ≤ 1)
    (hs_act : s ∈ act)
    (hS_star_act_le3 : ∀ c : Fin 5, (S ⟨c.1, by omega⟩ ∩ act).card ≤ 3)
    (hs_rem0_D1 : D0.card = 0 → (∃ u ∈ act, rem u = 0) → D1 = ∅)
    (hSch_c : ∀ v : Fin 13, (Sch v).card = rem v)
    (hcut : ∀ c_hi c_lo : Fin 5,
      (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card + 2 ≤
        (Finset.univ.filter fun v : Fin 13 => c_hi ∈ Sch v).card →
      ∃ K : Finset (Fin 5), c_hi ∈ K ∧ c_lo ∉ K ∧
        (∀ c ∈ K, (Finset.univ.filter fun v : Fin 13 => c_hi ∈ Sch v).card - 1 ≤
          (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card) ∧
        (∀ c ∈ K, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ K, c' ∈ Sch v ∨ v ∈ S ⟨c'.1, by omega⟩)) :
    ∀ c : Fin 5, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card ≤ 2 := by
  let load : Fin 5 → ℕ := fun c => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card
  have hsum_load : ∑ c : Fin 5, load c = ∑ v ∈ act, rem v := by
    have h1 := sum_load_eq_sum_need Sch rem hSch_c
    have h2 : ∑ v : Fin 13, rem v = ∑ v ∈ act, rem v := by
      rw [← sum_subset (subset_univ act)]
      intro v _ hv; rw [hrem_def v, if_neg (fun h => hv (hact_def ▸ mem_filter.mpr ⟨mem_univ _, h⟩))]
    change ∑ c : Fin 5, load c = ∑ v : Fin 13, rem v at h1; omega
  by_contra hbad; push Not at hbad
  obtain ⟨c_hi, hc_hi⟩ := hbad
  have hex_lo : ∃ c_lo : Fin 5, load c_lo ≤ 1 := by
    by_contra hno; push Not at hno
    have hge10 : 10 ≤ ∑ c : Fin 5, load c := by
      calc 10 = ∑ _c : Fin 5, 2 := by simp
        _ ≤ ∑ c : Fin 5, load c := sum_le_sum fun c _ => hno c
    omega
  obtain ⟨c_lo, hc_lo⟩ := hex_lo
  have hchi_gt : load c_lo + 2 ≤ load c_hi := by dsimp only [load] at hc_hi hc_lo ⊢; omega
  obtain ⟨K, hc_hiK, hc_lonK, hK_ge, hK_forb⟩ := hcut c_hi c_lo hchi_gt
  have hsumK_ge : 2 * K.card + 1 ≤ ∑ c ∈ K, load c := by
    have hge2 : ∀ c ∈ K, 2 ≤ load c := fun c hc => by
      have h1 := hK_ge c hc; dsimp only [load] at hc_hi ⊢; omega
    rw [← Finset.add_sum_erase _ _ hc_hiK]
    have hrest : 2 * (K.erase c_hi).card ≤ ∑ c ∈ K.erase c_hi, load c := by
      calc 2 * (K.erase c_hi).card = ∑ _c ∈ K.erase c_hi, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ K.erase c_hi, load c := sum_le_sum fun c hc => hge2 c (mem_erase.mp hc).2
    rw [card_erase_of_mem hc_hiK] at hrest
    have hKpos : 1 ≤ K.card := card_pos.mpr ⟨c_hi, hc_hiK⟩
    have hc_hi' : 3 ≤ load c_hi := by dsimp only [load]; omega
    omega
  let Kc := Finset.univ \ K
  have hsumK_le : ∑ c ∈ K, load c ≤ ∑ v ∈ act, (Sch v ∩ K).card := by
    have h1 := sum_load_over_sub Sch K
    have h2 : ∑ v : Fin 13, (Sch v ∩ K).card = ∑ v ∈ act, (Sch v ∩ K).card := by
      rw [← sum_subset (subset_univ act)]
      intro v _ hv
      have hr0 : rem v = 0 := by rw [hrem_def v, if_neg (fun h => hv (hact_def ▸ mem_filter.mpr ⟨mem_univ _, h⟩))]
      have h0 := hSch_c v; rw [hr0] at h0
      have := card_le_card (inter_subset_left (s₁ := Sch v) (s₂ := K)); omega
    change ∑ c ∈ K, load c = ∑ v : Fin 13, (Sch v ∩ K).card at h1; omega
  have hforced : ∀ v ∈ act, (Sch v ∩ K).card ≤
      rem v - (Kc.filter fun c : Fin 5 => v ∉ S ⟨c.1, by omega⟩).card := fun v hv => by
    by_cases hne : (Sch v ∩ K).Nonempty
    · obtain ⟨c, hc⟩ := hne
      have hsub : Kc.filter (fun c' : Fin 5 => v ∉ S ⟨c'.1, by omega⟩) ⊆ Sch v \ K := fun c' hc' => by
        have hc'nK := (mem_sdiff.mp (mem_filter.mp hc').1).2
        have hor := hK_forb c (mem_inter.mp hc).2 v (mem_inter.mp hc).1 c' hc'nK
        exact mem_sdiff.mpr ⟨hor.resolve_right (mem_filter.mp hc').2, hc'nK⟩
      have hle := card_le_card hsub
      have hsp := card_sdiff_add_card_inter (Sch v) K; rw [hSch_c v] at hsp; omega
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
  have hforced_d3 : ∀ v ∈ act,
      rem v - (Kc.filter fun c : Fin 5 => v ∉ S ⟨c.1, by omega⟩).card ≤ K.card - d3 v := fun v hv => by
    have hsl := hrem_slack v hv
    have hsp1 := card_filter_add_card_filter_not (s := Kc) (p := fun c : Fin 5 => v ∈ S ⟨c.1, by omega⟩)
    have hKc_c : Kc.card + K.card = 5 := by
      dsimp only [Kc]; rw [card_sdiff_of_subset (subset_univ K), card_univ, Fintype.card_fin]
      have := card_le_univ K; rw [Fintype.card_fin] at this; omega
    have hle_forb := card_le_card (show Kc.filter (fun c : Fin 5 => v ∈ S ⟨c.1, by omega⟩) ⊆
      Finset.univ.filter (fun c : Fin 5 => v ∈ S ⟨c.1, by omega⟩) from fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩)
    omega
  have hK_bounds : 1 ≤ K.card ∧ K.card ≤ 4 := by
    refine ⟨card_pos.mpr ⟨c_hi, hc_hiK⟩, ?_⟩
    have hpos : 1 ≤ (Finset.univ \ K).card := card_pos.mpr ⟨c_lo, mem_sdiff.mpr ⟨mem_univ _, hc_lonK⟩⟩
    rw [card_sdiff_of_subset (subset_univ K), card_univ, Fintype.card_fin] at hpos; omega
  have hD01_le2 : (D0 ∪ D1).card ≤ 2 := by
    have hsub_act : D0 ∪ D1 ⊆ act := union_subset
      (fun v hv => hact_def ▸ mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp (hD0_def ▸ hv)).2; omega⟩)
      (fun v hv => hact_def ▸ mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp (hD1_def ▸ hv)).2; omega⟩)
    by_cases h0 : D0.card = 0
    · rw [card_eq_zero.mp h0, empty_union]; exact hD1_le2
    · by_cases h1 : D0.card = 1
      · exact (card_le_card hsub_act).trans (hD0_1 h1)
      · exact (card_le_card hsub_act).trans (le_of_eq (hD0_2 (by omega)))
  have hK_cases : K.card = 1 ∨ K.card = 2 ∨ K.card = 3 ∨ K.card = 4 := by omega
  rcases hK_cases with hK1 | hK2 | hK3 | hK4
  · have hle : ∑ v ∈ act, (Sch v ∩ K).card ≤ (D0 ∪ D1).card := by
      calc ∑ v ∈ act, (Sch v ∩ K).card
          ≤ ∑ v ∈ act, (if v ∈ D0 ∪ D1 then 1 else 0) := sum_le_sum fun v hv => by
            have h1 := (hforced v hv).trans (hforced_d3 v hv)
            by_cases h01 : v ∈ D0 ∪ D1
            · rw [if_pos h01]; omega
            · rw [if_neg h01]; have hd := (mem_filter.mp (hact_def ▸ hv)).2
              have hne0 : d3 v ≠ 0 := fun h => h01 (mem_union_left _ (hD0_def ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
              have hne1 : d3 v ≠ 1 := fun h => h01 (mem_union_right _ (hD1_def ▸ mem_filter.mpr ⟨mem_univ _, h⟩)); omega
        _ = (act.filter fun v => v ∈ D0 ∪ D1).card := by rw [sum_boole, Nat.cast_id]
        _ ≤ (D0 ∪ D1).card := card_le_card (fun v hv => (mem_filter.mp hv).2)
    omega
  · have hle : ∑ v ∈ act, (Sch v ∩ K).card ≤ 2 * (D0 ∪ D1).card := by
      calc ∑ v ∈ act, (Sch v ∩ K).card
          ≤ ∑ v ∈ act, (if v ∈ D0 ∪ D1 then 2 else 0) := sum_le_sum fun v hv => by
            have h1 := (hforced v hv).trans (hforced_d3 v hv)
            by_cases h01 : v ∈ D0 ∪ D1
            · rw [if_pos h01]; omega
            · rw [if_neg h01]; have hd := (mem_filter.mp (hact_def ▸ hv)).2
              have hne0 : d3 v ≠ 0 := fun h => h01 (mem_union_left _ (hD0_def ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
              have hne1 : d3 v ≠ 1 := fun h => h01 (mem_union_right _ (hD1_def ▸ mem_filter.mpr ⟨mem_univ _, h⟩)); omega
        _ = (act.filter fun v => v ∈ D0 ∪ D1).card * 2 := by rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
        _ ≤ 2 * (D0 ∪ D1).card := by
            have := card_le_card (show act.filter (fun v => v ∈ D0 ∪ D1) ⊆ D0 ∪ D1 from fun v hv => (mem_filter.mp hv).2); omega
    omega
  · by_cases h0 : D0.card = 0
    · have hle : ∑ v ∈ act, (Sch v ∩ K).card ≤ 2 * D1.card + D2.card := by
        calc ∑ v ∈ act, (Sch v ∩ K).card
            ≤ ∑ v ∈ act, ((if v ∈ D1 then 2 else 0) + (if v ∈ D2 then 1 else 0)) := sum_le_sum fun v hv => by
              have h1 := (hforced v hv).trans (hforced_d3 v hv)
              have hd := (mem_filter.mp (hact_def ▸ hv)).2
              have hne0 : d3 v ≠ 0 := fun h => by
                have : 0 < D0.card := card_pos.mpr ⟨v, by rw [hD0_def]; exact mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
              by_cases h1v : v ∈ D1
              · rw [if_pos h1v]; have := (mem_filter.mp (hD1_def ▸ h1v)).2; omega
              · have h2v : v ∈ D2 := hD2_def ▸ mem_filter.mpr ⟨mem_univ _, by
                  have hne1 : d3 v ≠ 1 := fun h => h1v (hD1_def ▸ mem_filter.mpr ⟨mem_univ _, h⟩); omega⟩
                rw [if_neg h1v, if_pos h2v]; have := (mem_filter.mp (hD2_def ▸ h2v)).2; omega
          _ = (act.filter fun v => v ∈ D1).card * 2 + (act.filter fun v => v ∈ D2).card := by
              rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, sum_boole, Nat.cast_id]
          _ ≤ 2 * D1.card + D2.card := by
              have s1 := card_le_card (show act.filter (fun v => v ∈ D1) ⊆ D1 from fun v hv => (mem_filter.mp hv).2)
              have s2 := card_le_card (show act.filter (fun v => v ∈ D2) ⊆ D2 from fun v hv => (mem_filter.mp hv).2); omega
      omega
    · have hact_le2 : act.card ≤ 2 := by
        by_cases h1 : D0.card = 1; exact hD0_1 h1; exact le_of_eq (hD0_2 (by omega))
      have hle : ∑ v ∈ act, (Sch v ∩ K).card ≤ 3 * act.card := by
        calc ∑ v ∈ act, (Sch v ∩ K).card ≤ ∑ _v ∈ act, 3 := sum_le_sum fun v _ => (card_le_card inter_subset_right).trans (le_of_eq hK3)
          _ = 3 * act.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
  · have hKc_eq : Kc = {c_lo} := by
      have hKc1 : Kc.card = 1 := by
        dsimp only [Kc]; rw [card_sdiff_of_subset (subset_univ K), card_univ, Fintype.card_fin, hK4]
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, hc_lonK⟩)) (by rw [card_singleton, hKc1])).symm
    by_cases hex : ∃ v0' ∈ act, v0' ∉ S ⟨c_lo.1, by omega⟩ ∧ 1 ≤ rem v0'
    · obtain ⟨v0', hv0'_act, hv0'_nS, hv0'_r1⟩ := hex
      have hle_sum : ∑ v ∈ act, (Sch v ∩ K).card ≤ (∑ v ∈ act, rem v) - 1 := by
        rw [← Finset.add_sum_erase _ _ hv0'_act, ← Finset.add_sum_erase _ _ hv0'_act]
        have hstrict : (Sch v0' ∩ K).card ≤ rem v0' - 1 := by
          have h1 := hforced v0' hv0'_act
          have h1c : (Kc.filter fun c : Fin 5 => v0' ∉ S ⟨c.1, by omega⟩).card = 1 := by
            rw [hKc_eq, filter_singleton, if_pos hv0'_nS, card_singleton]
          omega
        have hrest : ∑ v ∈ act.erase v0', (Sch v ∩ K).card ≤ ∑ v ∈ act.erase v0', rem v :=
          sum_le_sum fun v _ => (card_le_card inter_subset_left).trans (le_of_eq (hSch_c v))
        omega
      omega
    · push Not at hex
      have hle_rem : ∑ v ∈ act, (Sch v ∩ K).card ≤ ∑ v ∈ act, rem v :=
        sum_le_sum fun v _ => (card_le_card inter_subset_left).trans (le_of_eq (hSch_c v))
      by_cases hD0ne : D0.Nonempty
      · obtain ⟨u, hu⟩ := hD0ne
        have hdu0 := (mem_filter.mp (hD0_def ▸ hu)).2
        have huact : u ∈ act := hact_def ▸ mem_filter.mpr ⟨mem_univ _, by omega⟩
        have hrem_u : 1 ≤ rem u := by rw [hrem_def u, if_pos (by omega), hdu0]; split_ifs <;> omega
        have := hex u huact (hD0_notS u hdu0 ⟨c_lo.1, by omega⟩); omega
      · have hD00 : D0.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hD0ne)
        by_cases hall1 : ∀ v ∈ act, 1 ≤ rem v
        · by_cases hact4 : act.card = 4
          · have hpos : 0 < (act \ (S ⟨c_lo.1, by omega⟩ ∩ act)).card := by
              rw [card_sdiff_of_subset inter_subset_right, hact4]; have := hS_star_act_le3 c_lo; omega
            obtain ⟨u, hu⟩ := card_pos.mp hpos
            have huact := (mem_sdiff.mp hu).1
            have := hex u huact (fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨h, huact⟩))
            have := hall1 u huact; omega
          · have hle3 : act.card ≤ 3 := by
              have hsub : act ⊆ D1 ∪ D2 := fun v hv => by
                have hd := (mem_filter.mp (hact_def ▸ hv)).2
                have hne0 : d3 v ≠ 0 := fun h => hD0ne ⟨v, hD0_def ▸ mem_filter.mpr ⟨mem_univ _, h⟩⟩
                by_cases h1 : d3 v = 1
                · exact mem_union_left _ (hD1_def ▸ mem_filter.mpr ⟨mem_univ _, h1⟩)
                · exact mem_union_right _ (hD2_def ▸ mem_filter.mpr ⟨mem_univ _, by omega⟩)
              have := (card_le_card hsub).trans (card_union_le D1 D2); omega
            have hraw : ∑ v ∈ act, (7 - 2 * d3 v) ≤ 2 * D1.card + 3 * act.card := by
              have hpt : ∀ v ∈ act, 7 - 2 * d3 v ≤ 3 + (if v ∈ D1 then 2 else 0) := fun v hv => by
                have hne0 : d3 v ≠ 0 := fun h => hD0ne ⟨v, hD0_def ▸ mem_filter.mpr ⟨mem_univ _, h⟩⟩
                by_cases h1 : v ∈ D1
                · rw [if_pos h1]; have := (mem_filter.mp (hD1_def ▸ h1)).2; omega
                · rw [if_neg h1]; have hd := (mem_filter.mp (hact_def ▸ hv)).2
                  have hne1 : d3 v ≠ 1 := fun h => h1 (hD1_def ▸ mem_filter.mpr ⟨mem_univ _, h⟩); omega
              calc ∑ v ∈ act, (7 - 2 * d3 v) ≤ ∑ v ∈ act, (3 + if v ∈ D1 then 2 else 0) := sum_le_sum hpt
                _ = act.card * 3 + (act.filter fun v => v ∈ D1).card * 2 := by
                    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
                _ ≤ 2 * D1.card + 3 * act.card := by
                    have := card_le_card (show act.filter (fun v => v ∈ D1) ⊆ D1 from fun v hv => (mem_filter.mp hv).2); omega
            have hrem_eq : ∑ v ∈ act, rem v + (act.filter fun v => v ∉ S 5).card + (act.filter fun v => v ∉ S 6).card + 1 =
                ∑ v ∈ act, (7 - 2 * d3 v) := by
              have hpt : ∀ v ∈ act, rem v + (if v ∉ S 5 then 1 else 0) + (if v ∉ S 6 then 1 else 0) +
                  (if v = s then 1 else 0) = 7 - 2 * d3 v := fun v hv => by
                have hd := (mem_filter.mp (hact_def ▸ hv)).2; rw [hrem_def v, if_pos hd]; split_ifs <;> omega
              have hsum := sum_congr rfl hpt
              rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id,
                Finset.sum_ite_eq' act s (fun _ => 1), if_pos hs_act] at hsum; exact hsum
            have h5c : (act.filter fun v => v ∉ S 5).card + (S 5 ∩ act).card = act.card := by
              have hsp := card_filter_add_card_filter_not (s := act) (p := fun v => v ∈ S 5)
              have heq : act.filter (fun v => v ∈ S 5) = S 5 ∩ act := by ext v; simp [and_comm]
              rw [heq] at hsp; omega
            have h6c : (act.filter fun v => v ∉ S 6).card + (S 6 ∩ act).card = act.card := by
              have hsp := card_filter_add_card_filter_not (s := act) (p := fun v => v ∈ S 6)
              have heq : act.filter (fun v => v ∈ S 6) = S 6 ∩ act := by ext v; simp [and_comm]
              rw [heq] at hsp; omega
            omega
        · push Not at hall1
          obtain ⟨u0, hu0, hu0_r0⟩ := hall1
          have hD1_emp := hs_rem0_D1 hD00 ⟨u0, hu0, Nat.lt_one_iff.mp hu0_r0⟩
          have hsub : act ⊆ D2 := fun v hv => by
            have hd := (mem_filter.mp (hact_def ▸ hv)).2
            have hne0 : d3 v ≠ 0 := fun h => hD0ne ⟨v, hD0_def ▸ mem_filter.mpr ⟨mem_univ _, h⟩⟩
            have hne1 : d3 v ≠ 1 := fun h => by
              have : v ∈ D1 := hD1_def ▸ mem_filter.mpr ⟨mem_univ _, h⟩; rw [hD1_emp] at this; exact notMem_empty _ this
            exact hD2_def ▸ mem_filter.mpr ⟨mem_univ _, by omega⟩
          have hrem_le6 : ∑ v ∈ act, rem v ≤ 6 := by
            calc ∑ v ∈ act, rem v ≤ ∑ _v ∈ act, 3 := sum_le_sum fun v hv => by
                  have h2 := (mem_filter.mp (hD2_def ▸ hsub hv)).2
                  rw [hrem_def v, if_pos (by omega), h2]; split_ifs <;> omega
              _ = act.card * 3 := by rw [sum_const, smul_eq_mul]
              _ ≤ 6 := by have := (card_le_card hsub).trans hD2_le2; omega
          omega

/-- Helper: given `Sch` on `Fin 5` and `Tight1` (vertices with worst-case score 1),
construct `perm : Fin 5 ≃ Fin 5` so at every step at most 1 vertex has score ≤ 1. -/
private lemma alpha2_exists_perm
    (_d3 : Fin 13 → ℕ) (S : Fin 7 → Block13) (_s : Fin 13) (need rem av5 lastPrev : Fin 13 → ℕ)
    (Sch : Fin 13 → Finset (Fin 5))
    (act Tight1 : Block13)
    (hTight1_def : Tight1 = act.filter fun v => 1 ≤ rem v ∧ av5 v - lastPrev v = 1)
    (hSch_c : ∀ v : Fin 13, (Sch v).card = rem v)
    (hneed_ge2 : ∀ v ∈ act, 2 ≤ need v)
    (hrem_eq : ∀ v ∈ act, rem v = need v - (if v ∉ S 5 then 1 else 0) - (if v ∉ S 6 then 1 else 0))
    (hlastPrev_eq : ∀ v ∈ act, lastPrev v = need v - (if v ∉ S 6 then 1 else 0) - 1)
    (hscore5_ge1 : ∀ v ∈ act, 1 ≤ rem v → 1 ≤ av5 v - lastPrev v)
    (hT1_pair : Tight1.card ≤ 1 ∨ ∃ u w : Fin 13, u ≠ w ∧ Tight1 = {u, w} ∧ rem u ≠ rem w) :
    ∃ perm : Fin 5 ≃ Fin 5, ∀ j : Fin 5,
      ((act.filter fun v => perm j ∈ Sch v).filter fun v =>
        av5 v - ((if v ∉ S 5 then 1 else 0) +
          (Finset.univ.filter fun j' : Fin 5 => j'.1 < j.1 ∧ perm j' ∈ Sch v).card) ≤ 1).card ≤ 1 := by
  have hsub_T1_gen : ∀ (perm : Fin 5 ≃ Fin 5) (j : Fin 5) (v : Fin 13),
      v ∈ (act.filter fun v => perm j ∈ Sch v).filter (fun v =>
        av5 v - ((if v ∉ S 5 then 1 else 0) +
          (Finset.univ.filter fun j' : Fin 5 => j'.1 < j.1 ∧ perm j' ∈ Sch v).card) ≤ 1) →
      v ∈ Tight1 := fun perm j v hv => by
    have hvact := (mem_filter.mp (mem_filter.mp hv).1).1
    have hvj := (mem_filter.mp (mem_filter.mp hv).1).2
    have hsc := (mem_filter.mp hv).2
    have hrem1 : 1 ≤ rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨_, hvj⟩
    have hge1 := hscore5_ge1 v hvact hrem1
    have hprev_le : (if v ∉ S 5 then 1 else 0) +
        (Finset.univ.filter fun j' : Fin 5 => j'.1 < j.1 ∧ perm j' ∈ Sch v).card ≤ lastPrev v := by
      have hsub : (Finset.univ.filter fun j' : Fin 5 => j'.1 < j.1 ∧ perm j' ∈ Sch v) ⊆
          (Finset.univ.filter fun j' : Fin 5 => perm j' ∈ Sch v).erase j := fun j' hj' =>
        mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hj').2.1; rw [h] at this; omega,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj').2.2⟩⟩
      have hcard_f : (Finset.univ.filter fun j' : Fin 5 => perm j' ∈ Sch v).card = (Sch v).card :=
        card_bij (fun x _ => perm x) (fun x hx => (mem_filter.mp hx).2)
          (fun _ _ _ _ h => perm.injective h)
          (fun c hc => ⟨perm.symm c, mem_filter.mpr ⟨mem_univ _, by simpa using hc⟩, by simp⟩)
      have hle := card_le_card hsub
      have hj_mem : j ∈ Finset.univ.filter fun j' : Fin 5 => perm j' ∈ Sch v := mem_filter.mpr ⟨mem_univ j, hvj⟩
      rw [card_erase_of_mem hj_mem, hcard_f, hSch_c v] at hle
      have h2 := hneed_ge2 v hvact; have hr := hrem_eq v hvact; have hlp := hlastPrev_eq v hvact
      split_ifs at hle hr hlp ⊢ <;> omega
    exact hTight1_def ▸ mem_filter.mpr ⟨hvact, hrem1, by omega⟩
  rcases hT1_pair with ht1 | ⟨u, w, huw, hT1_eq, hrem_ne⟩
  · exact ⟨Equiv.refl _, fun j => (card_le_card fun v hv => hsub_T1_gen (Equiv.refl _) j v hv).trans ht1⟩
  · have huT : u ∈ Tight1 := hT1_eq ▸ mem_insert_self u {w}
    have hwT : w ∈ Tight1 := hT1_eq ▸ mem_insert_of_mem (mem_singleton_self w)
    have hSch_ne : (Sch u).card ≠ (Sch w).card := by rw [hSch_c u, hSch_c w]; exact hrem_ne
    have hex_symm : ∃ c_last : Fin 5, (c_last ∈ Sch u ∧ c_last ∉ Sch w) ∨ (c_last ∈ Sch w ∧ c_last ∉ Sch u) := by
      by_cases hlt : (Sch u).card < (Sch w).card
      · have hpos : 0 < (Sch w \ Sch u).card := by
          have := card_sdiff_add_card_inter (Sch w) (Sch u)
          have := card_le_card (inter_subset_right (s₁ := Sch w) (s₂ := Sch u)); omega
        obtain ⟨c, hc⟩ := card_pos.mp hpos; exact ⟨c, Or.inr ⟨(mem_sdiff.mp hc).1, (mem_sdiff.mp hc).2⟩⟩
      · have hpos : 0 < (Sch u \ Sch w).card := by
          have := card_sdiff_add_card_inter (Sch u) (Sch w)
          have := card_le_card (inter_subset_right (s₁ := Sch u) (s₂ := Sch w)); omega
        obtain ⟨c, hc⟩ := card_pos.mp hpos; exact ⟨c, Or.inl ⟨(mem_sdiff.mp hc).1, (mem_sdiff.mp hc).2⟩⟩
    obtain ⟨c_last, hc_last⟩ := hex_symm
    let perm : Fin 5 ≃ Fin 5 := Equiv.swap c_last 4
    have hswap4 : perm 4 = c_last := Equiv.swap_apply_right c_last 4
    refine ⟨perm, fun j => ?_⟩
    by_cases hj4 : j = 4
    · subst hj4
      rcases hc_last with ⟨_, hw_out⟩ | ⟨_, hu_out⟩
      · have hsub : ((act.filter fun v => perm 4 ∈ Sch v).filter fun v =>
            av5 v - ((if v ∉ S 5 then 1 else 0) +
              (Finset.univ.filter fun j' : Fin 5 => j'.1 < (4 : Fin 5).1 ∧ perm j' ∈ Sch v).card) ≤ 1) ⊆ {u} := fun v hv => by
          have hvT := hsub_T1_gen perm 4 v hv; rw [hT1_eq, mem_insert, mem_singleton] at hvT
          rcases hvT with hvu | hvw
          · rw [hvu]; exact mem_singleton_self u
          · exfalso; rw [hvw] at hv; exact hw_out (hswap4 ▸ (mem_filter.mp (mem_filter.mp hv).1).2)
        exact (card_le_card hsub).trans (by rw [card_singleton])
      · have hsub : ((act.filter fun v => perm 4 ∈ Sch v).filter fun v =>
            av5 v - ((if v ∉ S 5 then 1 else 0) +
              (Finset.univ.filter fun j' : Fin 5 => j'.1 < (4 : Fin 5).1 ∧ perm j' ∈ Sch v).card) ≤ 1) ⊆ {w} := fun v hv => by
          have hvT := hsub_T1_gen perm 4 v hv; rw [hT1_eq, mem_insert, mem_singleton] at hvT
          rcases hvT with hvu | hvw
          · exfalso; rw [hvu] at hv; exact hu_out (hswap4 ▸ (mem_filter.mp (mem_filter.mp hv).1).2)
          · rw [hvw]; exact mem_singleton_self w
        exact (card_le_card hsub).trans (by rw [card_singleton])
    · have hjlt4 : j.1 < 4 := by have := j.2; have hne : j.1 ≠ 4 := fun h => hj4 (Fin.ext h); omega
      have hstrict : ∀ v ∈ Tight1, c_last ∈ Sch v → perm j ∈ Sch v →
          2 ≤ av5 v - ((if v ∉ S 5 then 1 else 0) +
            (Finset.univ.filter fun j' : Fin 5 => j'.1 < j.1 ∧ perm j' ∈ Sch v).card) := fun v hv hc_v hj_v => by
        have hvact := (mem_filter.mp (hTight1_def ▸ hv)).1
        have hsc1 := (mem_filter.mp (hTight1_def ▸ hv)).2.2
        have hsub : (Finset.univ.filter fun j' : Fin 5 => j'.1 < j.1 ∧ perm j' ∈ Sch v) ⊆
            ((Finset.univ.filter fun j' : Fin 5 => perm j' ∈ Sch v).erase j).erase 4 := fun j' hj' =>
          mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hj').2.1; rw [h] at this; change 4 < j.1 at this; omega,
            mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hj').2.1; rw [h] at this; omega,
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj').2.2⟩⟩⟩
        have hcard_f : (Finset.univ.filter fun j' : Fin 5 => perm j' ∈ Sch v).card = (Sch v).card :=
          card_bij (fun x _ => perm x) (fun x hx => (mem_filter.mp hx).2)
            (fun _ _ _ _ h => perm.injective h)
            (fun c hc => ⟨perm.symm c, mem_filter.mpr ⟨mem_univ _, by simpa using hc⟩, by simp⟩)
        have h4_mem : (4 : Fin 5) ∈ (Finset.univ.filter fun j' : Fin 5 => perm j' ∈ Sch v).erase j :=
          mem_erase.mpr ⟨Ne.symm hj4, mem_filter.mpr ⟨mem_univ _, hswap4.symm ▸ hc_v⟩⟩
        have hj_mem : j ∈ Finset.univ.filter fun j' : Fin 5 => perm j' ∈ Sch v := mem_filter.mpr ⟨mem_univ j, hj_v⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem h4_mem, card_erase_of_mem hj_mem, hcard_f, hSch_c v] at hle
        have h2 : 2 ≤ rem v := by
          have hsub2 : ({perm j, c_last} : Finset (Fin 5)) ⊆ Sch v := insert_subset hj_v (singleton_subset_iff.mpr hc_v)
          have hne_c : perm j ≠ c_last := fun h => hj4 (perm.injective (h.trans hswap4.symm))
          have := card_le_card hsub2; rw [card_pair hne_c, hSch_c v] at this; exact this
        have hne2 := hneed_ge2 v hvact; have hr := hrem_eq v hvact; have hlp := hlastPrev_eq v hvact
        split_ifs at hle hsc1 hr hlp ⊢ <;> omega
      rcases hc_last with ⟨hu_in, _⟩ | ⟨hw_in, _⟩
      · have hsub : ((act.filter fun v => perm j ∈ Sch v).filter fun v =>
            av5 v - ((if v ∉ S 5 then 1 else 0) +
              (Finset.univ.filter fun j' : Fin 5 => j'.1 < j.1 ∧ perm j' ∈ Sch v).card) ≤ 1) ⊆ {w} := fun v hv => by
          have hvT := hsub_T1_gen perm j v hv; rw [hT1_eq, mem_insert, mem_singleton] at hvT
          rcases hvT with hvu | hvw
          · exfalso; rw [hvu] at hv; have h2 := hstrict u huT hu_in (mem_filter.mp (mem_filter.mp hv).1).2
            have h1 := (mem_filter.mp hv).2; omega
          · rw [hvw]; exact mem_singleton_self w
        exact (card_le_card hsub).trans (by rw [card_singleton])
      · have hsub : ((act.filter fun v => perm j ∈ Sch v).filter fun v =>
            av5 v - ((if v ∉ S 5 then 1 else 0) +
              (Finset.univ.filter fun j' : Fin 5 => j'.1 < j.1 ∧ perm j' ∈ Sch v).card) ≤ 1) ⊆ {u} := fun v hv => by
          have hvT := hsub_T1_gen perm j v hv; rw [hT1_eq, mem_insert, mem_singleton] at hvT
          rcases hvT with hvu | hvw
          · rw [hvu]; exact mem_singleton_self u
          · exfalso; rw [hvw] at hv; have h2 := hstrict w hwT hw_in (mem_filter.mp (mem_filter.mp hv).1).2
            have h1 := (mem_filter.mp hv).2; omega
        exact (card_le_card hsub).trans (by rw [card_singleton])

set_option maxHeartbeats 800000 in
/-- Closes `BASE.H2.R1.H3.R1.H3` (`Δ_3 = 5`, `|L3| = 13`, `¬ K_7`, `¬ 3STAR`, `α(L3) ≤ 2`). -/
theorem close_of_k7_alpha2 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hL13 : (L.filter fun b => 3 ≤ b.card).card = 13)
    (hv5 : ∃ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 5)
    (hd5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
    (hnoK7 : ∀ K7 ⊆ L.filter fun b => 3 ≤ b.card, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (hno3star : ∀ s0 ∈ L.filter fun b => 3 ≤ b.card, ∃ t ∈ L.filter fun b => 3 ≤ b.card, Disjoint t s0)
    (halpha2 : ∀ a ∈ L.filter fun b => 3 ≤ b.card, ∀ b ∈ L.filter fun b => 3 ≤ b.card,
      ∀ c ∈ L.filter fun b => 3 ≤ b.card, Disjoint a b → Disjoint a c → ¬ Disjoint b c) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  have hcard3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have h1 := (mem_filter.mp hb).2; have h2 := hb3 b (mem_filter.mp hb).1; omega
  have hL3_lin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  obtain ⟨v0, hv0_5⟩ := hv5
  have hv0_5' : (L3.filter fun b => v0 ∈ b).card = 5 := hv0_5
  obtain ⟨sOf, hsOf_inj, hStar_eq⟩ : ∃ sOf : Fin 5 → Block13, Function.Injective sOf ∧
      L3.filter (fun b => v0 ∈ b) = Finset.univ.image sOf := by
    let e := (L3.filter fun b => v0 ∈ b).equivFinOfCardEq hv0_5'
    refine ⟨fun c => (e.symm c).1, fun c1 c2 h => e.symm.injective (Subtype.ext h), ?_⟩
    ext b; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun hb => ⟨e ⟨b, hb⟩, by simp⟩, fun ⟨c, hc⟩ => hc ▸ (e.symm c).2⟩
  have hsOf_mem : ∀ c : Fin 5, sOf c ∈ L3 := fun c => by
    have hm : sOf c ∈ L3.filter fun b => v0 ∈ b := by rw [hStar_eq]; exact mem_image_of_mem sOf (mem_univ c)
    exact (mem_filter.mp hm).1
  have hsOf_v0 : ∀ c : Fin 5, v0 ∈ sOf c := fun c => by
    have hm : sOf c ∈ L3.filter fun b => v0 ∈ b := by rw [hStar_eq]; exact mem_image_of_mem sOf (mem_univ c)
    exact (mem_filter.mp hm).2
  obtain ⟨c3, S, hc3, hS_cov, hS_star, hS_5, hS_6, hvcnt, hS_star_sub, hS_5_sub, hS_6_sub⟩ :=
    exists_7color_6x6_3_of_alpha2 L3 hcard3 hL3_lin hL13 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq
      hnoK7 hno3star halpha2
  have hstruct := alpha2_struct_bounds L3 hcard3 hL3_lin hL13 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq
    hd5 hnoK7 halpha2
  dsimp only at hstruct
  let T := L3.filter fun b => v0 ∉ b
  let Vstar : Block13 := Finset.univ.biUnion fun c : Fin 5 => (sOf c).erase v0
  let OutStar : Block13 := (Finset.univ.erase v0) \ Vstar
  let D0 := Finset.univ.filter fun v : Fin 13 => d3 v = 0
  let D1 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
  let D2 := Finset.univ.filter fun v : Fin 13 => d3 v = 2
  let act := Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2
  change D0.card ≤ 2 ∧ D1.card ≤ 2 ∧ D2.card ≤ 2 ∧ act.card ≤ 4 ∧
    (∑ v ∈ act, (7 - 2 * d3 v)) ≤ 16 ∧
    (D0.card = 2 → act.card = 2) ∧
    (D0.card = 1 → act.card ≤ 2 ∧ ∀ w ∈ OutStar, d3 w ≠ 1) ∧
    (D0.card = 0 →
      (∀ w ∈ OutStar, d3 w = 2) ∨
      (∃ u ∈ OutStar, d3 u = 1 ∧ ∀ w ∈ OutStar, w ≠ u → 3 ≤ d3 w)) ∧
    (∀ t ∈ T, (t ∩ act).card ≤ 1) ∧
    (∀ p ∈ T, ∀ q ∈ T, Disjoint p q → ((p ∪ q) ∩ act).card ≤ 1) ∧
    ((∀ w ∈ OutStar, d3 w = 2) → ∀ p ∈ T, ∀ q ∈ T, Disjoint p q → ((p ∪ q) ∩ OutStar).Nonempty) at hstruct
  rcases hstruct with ⟨hD0_le2, hD1_le2, hD2_le2, hact_le4, hsn_le16, hD0_2, hD0_1, hD0_0,
    ht_act_le1, hpq_act_le1, hout2_hit⟩
  have hv0_nact : v0 ∉ act := fun h => by
    have := (mem_filter.mp h).2; change d3 v0 ≤ 2 at this; rw [show d3 v0 = 5 from hv0_5'] at this; omega
  have hOut_c : OutStar.card = 2 := by
    have hray_d : ∀ c1 c2 : Fin 5, c1 ≠ c2 → Disjoint ((sOf c1).erase v0) ((sOf c2).erase v0) := fun c1 c2 h12 =>
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        have hsub : ({v0, x} : Block13) ⊆ sOf c1 ∩ sOf c2 :=
          insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩))
        have := (card_le_card hsub).trans (hL3_lin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => h12 (hsOf_inj h)))
        rw [card_pair (mem_erase.mp hx1).1.symm] at this; omega
    have hV10 : Vstar.card = 10 := by
      rw [card_biUnion (fun c1 _ c2 _ h => hray_d c1 c2 h)]
      simp [card_erase_of_mem (hsOf_v0 _), hcard3 _ (hsOf_mem _)]
    have hVsub : Vstar ⊆ Finset.univ.erase v0 := fun x hx => by
      obtain ⟨c, _, hxc⟩ := mem_biUnion.mp hx; exact mem_erase.mpr ⟨(mem_erase.mp hxc).1, mem_univ _⟩
    dsimp only [OutStar]; rw [card_sdiff_of_subset hVsub, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin, hV10]
  have hS5_act_le1 : (S 5 ∩ act).card ≤ 1 := by
    obtain ⟨p, hpL, q, hqL, hp0, hq0, hpq, heq5⟩ := hS_5_sub
    rw [heq5]; exact hpq_act_le1 p (mem_filter.mpr ⟨hpL, hp0⟩) q (mem_filter.mpr ⟨hqL, hq0⟩) hpq
  have hS6_act_le1 : (S 6 ∩ act).card ≤ 1 := by
    obtain ⟨t6, ht6L, ht60, hsub6⟩ := hS_6_sub
    exact (card_le_card (inter_subset_inter_right hsub6)).trans (ht_act_le1 t6 (mem_filter.mpr ⟨ht6L, ht60⟩))
  have hS_star_act_le3 : ∀ c : Fin 5, (S ⟨c.1, by omega⟩ ∩ act).card ≤ 3 := fun c => by
    obtain ⟨gc, hgcL, hgc0, hsub_c⟩ := hS_star_sub c
    have hgc1 := ht_act_le1 gc (mem_filter.mpr ⟨hgcL, hgc0⟩)
    have hs2 : (sOf c ∩ act).card ≤ 2 := by
      have hsub : sOf c ∩ act ⊆ (sOf c).erase v0 := fun v hv =>
        mem_erase.mpr ⟨fun h => hv0_nact (h ▸ (mem_inter.mp hv).2), (mem_inter.mp hv).1⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem (hsOf_v0 c), hcard3 _ (hsOf_mem c)])
    calc (S ⟨c.1, by omega⟩ ∩ act).card ≤ ((sOf c ∪ gc) ∩ act).card := card_le_card (inter_subset_inter_right hsub_c)
      _ = (sOf c ∩ act ∪ gc ∩ act).card := by rw [union_inter_distrib_right]
      _ ≤ (sOf c ∩ act).card + (gc ∩ act).card := card_union_le _ _
      _ ≤ 3 := by omega
  have hav_Vstar : ∀ (v : Fin 13) (c : Fin 5), v ∈ Vstar → v ∉ S ⟨c.1, by omega⟩ →
      12 - 2 * d3 v - 5 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S ⟨c.1, by omega⟩)).card := by
    intro v c hvV hvnot
    obtain ⟨cv, _, hvcv⟩ := mem_biUnion.mp hvV
    let c7 : Fin 7 := ⟨c.1, by omega⟩
    have hc6 : (S c7).card ≤ 6 := (hS_star c).2
    exact le_trans (by change 12 - 2 * d3 v - 5 ≤ 12 - 2 * d3 v - ((S c7).card - 1); omega)
      (avail_lb_l3_nbr L hsize hlin hcov hb3 (S c7) v hvnot v0 (hS_star c).1
        (sOf cv) (mem_filter.mp (hsOf_mem cv)).1 (mem_filter.mp (hsOf_mem cv)).2 (mem_erase.mp hvcv).2 (hsOf_v0 cv))
  have hav_gen6 : ∀ (v : Fin 13) (c : Fin 7), (S c).card ≤ 6 → v ∉ S c →
      12 - 2 * d3 v - 6 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card := fun v c hSc hvnot =>
    le_trans (by change 12 - 2 * d3 v - 6 ≤ 12 - 2 * d3 v - (S c).card; omega)
      (avail_lb_general L hsize hlin hcov hb3 (S c) v hvnot)
  have hav_c6 : ∀ (v : Fin 13), v ∉ S 6 →
      12 - 2 * d3 v - 3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S 6)).card := fun v hvnot =>
    le_trans (by have hSc := hS_6.2; change 12 - 2 * d3 v - 3 ≤ 12 - 2 * d3 v - (S 6).card; omega)
      (avail_lb_general L hsize hlin hcov hb3 (S 6) v hvnot)
  have hact_part : ∀ v ∈ act, v ∈ Vstar ∨ v ∈ OutStar := fun v hv => by
    have hvne : v ≠ v0 := fun h => hv0_nact (h ▸ hv)
    by_cases hV : v ∈ Vstar; exact Or.inl hV; exact Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvne, mem_univ v⟩, hV⟩)
  have hVstar_d1_n56 : ∀ v ∈ Vstar, d3 v = 1 → v ∉ S 5 ∧ v ∉ S 6 := fun v hvV hd1 => by
    obtain ⟨cv, _, hvcv⟩ := mem_biUnion.mp hvV
    have hvc : v ∈ S (c3 ⟨sOf cv, hsOf_mem cv⟩) := hS_cov ⟨sOf cv, hsOf_mem cv⟩ (mem_erase.mp hvcv).2
    have hc_ne5 : c3 ⟨sOf cv, hsOf_mem cv⟩ ≠ 5 := fun h => hS_5.1 (h ▸ hS_cov ⟨sOf cv, hsOf_mem cv⟩ (hsOf_v0 cv))
    have hc_ne6 : c3 ⟨sOf cv, hsOf_mem cv⟩ ≠ 6 := fun h => hS_6.1 (h ▸ hS_cov ⟨sOf cv, hsOf_mem cv⟩ (hsOf_v0 cv))
    have hle1 : (Finset.univ.filter fun c : Fin 7 => v ∈ S c).card ≤ 1 := by
      have := hvcnt v; change (Finset.univ.filter fun c : Fin 7 => v ∈ S c).card ≤ d3 v at this; omega
    refine ⟨fun h5 => ?_, fun h6 => ?_⟩
    · have hsub : ({c3 ⟨sOf cv, hsOf_mem cv⟩, 5} : Finset (Fin 7)) ⊆ Finset.univ.filter fun c : Fin 7 => v ∈ S c :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hvc⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, h5⟩))
      have := (card_le_card hsub).trans hle1; rw [card_pair hc_ne5] at this; omega
    · have hsub : ({c3 ⟨sOf cv, hsOf_mem cv⟩, 6} : Finset (Fin 7)) ⊆ Finset.univ.filter fun c : Fin 7 => v ∈ S c :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hvc⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, h6⟩))
      have := (card_le_card hsub).trans hle1; rw [card_pair hc_ne6] at this; omega
  have hD0_notS : ∀ v, d3 v = 0 → ∀ c : Fin 7, v ∉ S c := fun v hd0 c hvc => by
    have h1 := hvcnt v; change (Finset.univ.filter fun c : Fin 7 => v ∈ S c).card ≤ d3 v at h1
    have hpos : 1 ≤ (Finset.univ.filter fun c : Fin 7 => v ∈ S c).card :=
      card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hvc⟩⟩; omega
  -- Case 0: act = ∅!
  by_cases hact_emp : act = ∅
  · refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov
      (fun t : Fin 7 => t) Function.injective_id v0 (fun _ => ∅)
      (fun v => by
        have hnot : ¬ d3 v ≤ 2 := fun h => by
          have : v ∈ act := mem_filter.mpr ⟨mem_univ _, h⟩; rw [hact_emp] at this; exact notMem_empty _ this
        change (Finset.univ.filter fun t : Fin 7 => v ∈ (∅ : Block13)).card =
          if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = v0 then 1 else 0) else 0
        rw [if_neg hnot]; simp)
      (fun _ _ => 0) (fun _ _ hv => absurd hv (notMem_empty _)) (fun _ _ => by simp)
  have hact_ne : act.Nonempty := nonempty_iff_ne_empty.mpr hact_emp
  -- Special case: D0.card = 1 ∧ ∃ w ∈ OutStar, d3 w = 2 ∧ w ∈ S 6!
  by_cases hspec : D0.card = 1 ∧ ∃ w ∈ OutStar, d3 w = 2 ∧ w ∈ S 6
  · obtain ⟨hD01, w, hwOut, hdw2, hwS6⟩ := hspec
    obtain ⟨s0, hs0_eq⟩ := card_eq_one.mp hD01
    have hs0D0 : s0 ∈ D0 := by rw [hs0_eq]; exact mem_singleton_self s0
    have hds0 : d3 s0 = 0 := (mem_filter.mp hs0D0).2
    have hsw : s0 ≠ w := fun h => by rw [h] at hds0; omega
    have hact_eq_sw : act = {s0, w} := (eq_of_subset_of_card_le
      (insert_subset (mem_filter.mpr ⟨mem_univ _, by omega⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, by omega⟩)))
      (by rw [card_pair hsw]; exact (hD0_1 hD01).1)).symm
    obtain ⟨t6, ht6L, ht60, hsub6⟩ := hS_6_sub
    exact close_of_k7_alpha2_spec L hsize hlin hcov hb3 hMcore v0 sOf hsOf_mem hsOf_v0 hsOf_inj
      c3 hc3 S hS_cov hS_star hS_5 hS_6 hvcnt t6 ht6L ht60 hsub6 s0 w hsw hds0 hdw2 hwOut hwS6 hact_eq_sw
  -- MAIN UNIFIED CASE!
  let P2 := (act ∩ OutStar) ∩ S 6
  let P3 := OutStar ∩ D1
  let P4b := act.filter fun v => v ∉ S 5
  let s : Fin 13 :=
    if h1 : D0.Nonempty then h1.choose
    else if h2 : P2.Nonempty then h2.choose
    else if h3 : P3.Nonempty then h3.choose
    else if h4 : D1.Nonempty then h4.choose
    else if h5 : P4b.Nonempty then h5.choose
    else hact_ne.choose
  have hs_act : s ∈ act := by
    dsimp only [s]; split_ifs with h1 h2 h3 h4 h5
    · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp h1.choose_spec).2; omega⟩
    · exact (mem_inter.mp (mem_inter.mp h2.choose_spec).1).1
    · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp (mem_inter.mp h3.choose_spec).2).2; omega⟩
    · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp h4.choose_spec).2; omega⟩
    · exact (mem_filter.mp h5.choose_spec).1
    · exact hact_ne.choose_spec
  have hs_D0 : D0.Nonempty → s ∈ D0 := fun h1 => by dsimp only [s]; rw [dif_pos h1]; exact h1.choose_spec
  have hs_P2 : D0 = ∅ → P2.Nonempty → s ∈ P2 := fun h0 h2 => by
    dsimp only [s]; rw [dif_neg (by simp [h0]), dif_pos h2]; exact h2.choose_spec
  have hs_P3 : D0 = ∅ → P2 = ∅ → P3.Nonempty → s ∈ P3 := fun h0 h2 h3 => by
    dsimp only [s]; rw [dif_neg (by simp [h0]), dif_neg (by simp [h2]), dif_pos h3]; exact h3.choose_spec
  have hs_D1 : D0 = ∅ → P2 = ∅ → P3 = ∅ → D1.Nonempty → s ∈ D1 := fun h0 h2 h3 h4 => by
    dsimp only [s]; rw [dif_neg (by simp [h0]), dif_neg (by simp [h2]), dif_neg (by simp [h3]), dif_pos h4]; exact h4.choose_spec
  have hs_P4b : D0 = ∅ → P2 = ∅ → P3 = ∅ → D1 = ∅ → P4b.Nonempty → s ∈ P4b := fun h0 h2 h3 h4 h5 => by
    dsimp only [s]; rw [dif_neg (by simp [h0]), dif_neg (by simp [h2]), dif_neg (by simp [h3]),
      dif_neg (by simp [h4]), dif_pos h5]; exact h5.choose_spec
  let need : Fin 13 → ℕ := fun v => if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = s then 1 else 0) else 0
  let rem : Fin 13 → ℕ := fun v =>
    if d3 v ≤ 2 then need v - (if v ∉ S 5 then 1 else 0) - (if v ∉ S 6 then 1 else 0) else 0
  have hneed_ge2 : ∀ v ∈ act, 2 ≤ need v := fun v hv => by
    have hd := (mem_filter.mp hv).2; dsimp only [need]; rw [if_pos hd]; split_ifs <;> omega
  have hrem_slack : ∀ v ∈ act,
      rem v + (Finset.univ.filter fun c : Fin 5 => v ∈ S ⟨c.1, by omega⟩).card + d3 v ≤ 5 := fun v hv => by
    have hd := (mem_filter.mp hv).2
    have hcnt := hvcnt v; change (Finset.univ.filter fun c : Fin 7 => v ∈ S c).card ≤ d3 v at hcnt
    have hsplit7 : (Finset.univ.filter fun c : Fin 5 => v ∈ S ⟨c.1, by omega⟩).card +
        (if v ∈ S 5 then 1 else 0) + (if v ∈ S 6 then 1 else 0) ≤
        (Finset.univ.filter fun c : Fin 7 => v ∈ S c).card := by
      let A5 : Finset (Fin 7) := (Finset.univ.filter fun c : Fin 5 => v ∈ S ⟨c.1, by omega⟩).image
        (fun c : Fin 5 => (⟨c.1, by omega⟩ : Fin 7))
      let B5 : Finset (Fin 7) := if v ∈ S 5 then {5} else ∅
      let B6 : Finset (Fin 7) := if v ∈ S 6 then {6} else ∅
      have hA5c : A5.card = (Finset.univ.filter fun c : Fin 5 => v ∈ S ⟨c.1, by omega⟩).card :=
        card_image_of_injective _ (fun x y h => Fin.ext (congrArg (fun z : Fin 7 => z.1) h))
      have hB5c : B5.card = if v ∈ S 5 then 1 else 0 := by dsimp only [B5]; split_ifs <;> simp
      have hB6c : B6.card = if v ∈ S 6 then 1 else 0 := by dsimp only [B6]; split_ifs <;> simp
      have hd1 : Disjoint A5 B5 := Finset.disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨c, _, rfl⟩ := mem_image.mp hx1; dsimp only [B5] at hx2; split_ifs at hx2 with h5
        · rw [mem_singleton] at hx2; have := congrArg Fin.val hx2; dsimp at this; omega
        · exact notMem_empty _ hx2
      have hd2 : Disjoint (A5 ∪ B5) B6 := Finset.disjoint_left.mpr fun x hx1 hx2 => by
        dsimp only [B6] at hx2; split_ifs at hx2 with h6
        · rw [mem_singleton] at hx2; subst hx2
          rcases mem_union.mp hx1 with hA | hB
          · obtain ⟨c, _, hc⟩ := mem_image.mp hA; have := congrArg Fin.val hc; dsimp at this; omega
          · dsimp only [B5] at hB; split_ifs at hB with h5
            · rw [mem_singleton] at hB; exact absurd hB (by decide)
            · exact notMem_empty _ hB
        · exact notMem_empty _ hx2
      have hsub : A5 ∪ B5 ∪ B6 ⊆ Finset.univ.filter fun c : Fin 7 => v ∈ S c := fun x hx => by
        rcases mem_union.mp hx with hAB | h6
        · rcases mem_union.mp hAB with hA | h5
          · obtain ⟨c, hc, rfl⟩ := mem_image.mp hA; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩
          · dsimp only [B5] at h5; split_ifs at h5 with hv5
            · rw [mem_singleton] at h5; subst h5; exact mem_filter.mpr ⟨mem_univ _, hv5⟩
            · exact absurd h5 (notMem_empty _)
        · dsimp only [B6] at h6; split_ifs at h6 with hv6
          · rw [mem_singleton] at h6; subst h6; exact mem_filter.mpr ⟨mem_univ _, hv6⟩
          · exact absurd h6 (notMem_empty _)
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hA5c, hB5c, hB6c] at hle; exact hle
    dsimp only [rem, need]; rw [if_pos hd, if_pos hd]
    by_cases h5 : v ∈ S 5 <;> by_cases h6 : v ∈ S 6 <;> split_ifs at hsplit7 ⊢ <;> omega
  have hrem_le_elig : ∀ v : Fin 13, rem v ≤ (Finset.univ.filter fun c : Fin 5 => v ∉ S ⟨c.1, by omega⟩).card := fun v => by
    by_cases hv : v ∈ act
    · have h1 := hrem_slack v hv
      have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
        (p := fun c : Fin 5 => v ∈ S ⟨c.1, by omega⟩)
      rw [card_univ, Fintype.card_fin] at hsp; omega
    · dsimp only [rem]; rw [if_neg (fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩))]; omega
  have hsum_rem_le9 : ∑ v ∈ act, rem v ≤ 9 := by
    have hrem_eq : ∑ v ∈ act, rem v + (act.filter fun v => v ∉ S 5).card + (act.filter fun v => v ∉ S 6).card + 1 =
        ∑ v ∈ act, (7 - 2 * d3 v) := by
      have hpt : ∀ v ∈ act, rem v + (if v ∉ S 5 then 1 else 0) + (if v ∉ S 6 then 1 else 0) +
          (if v = s then 1 else 0) = 7 - 2 * d3 v := fun v hv => by
        have hd := (mem_filter.mp hv).2; dsimp only [rem, need]; rw [if_pos hd, if_pos hd]; split_ifs <;> omega
      have hsum := sum_congr rfl hpt
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id,
        Finset.sum_ite_eq' act s (fun _ => 1), if_pos hs_act] at hsum; exact hsum
    have h5c : (act.filter fun v => v ∉ S 5).card + (S 5 ∩ act).card = act.card := by
      have hsp := card_filter_add_card_filter_not (s := act) (p := fun v => v ∈ S 5)
      have heq : act.filter (fun v => v ∈ S 5) = S 5 ∩ act := by ext v; simp [and_comm]
      rw [heq] at hsp; omega
    have h6c : (act.filter fun v => v ∉ S 6).card + (S 6 ∩ act).card = act.card := by
      have hsp := card_filter_add_card_filter_not (s := act) (p := fun v => v ∈ S 6)
      have heq : act.filter (fun v => v ∈ S 6) = S 6 ∩ act := by ext v; simp [and_comm]
      rw [heq] at hsp; omega
    by_cases hD02 : D0.card = 2
    · have hact2 := hD0_2 hD02
      have hD0eq : D0 = act := eq_of_subset_of_card_le
        (fun v hv => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv).2; omega⟩) (by omega)
      have hS50 : (S 5 ∩ act).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
        have hvD0 : v ∈ D0 := by rw [hD0eq]; exact (mem_inter.mp hv).2
        exact hD0_notS v (mem_filter.mp hvD0).2 5 (mem_inter.mp hv).1)
      have hS60 : (S 6 ∩ act).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
        have hvD0 : v ∈ D0 := by rw [hD0eq]; exact (mem_inter.mp hv).2
        exact hD0_notS v (mem_filter.mp hvD0).2 6 (mem_inter.mp hv).1)
      have hraw14 : ∑ v ∈ act, (7 - 2 * d3 v) = 14 := by
        calc ∑ v ∈ act, (7 - 2 * d3 v) = ∑ _v ∈ act, 7 := sum_congr rfl fun v hv => by
              have hvD0 : v ∈ D0 := by rw [hD0eq]; exact hv
              have := (mem_filter.mp hvD0).2; omega
          _ = 14 := by rw [sum_const, smul_eq_mul, hact2]
      omega
    · by_cases hD01 : D0.card = 1
      · have hsD0 : s ∈ D0 := hs_D0 (card_pos.mp (by omega))
        have hds0 : d3 s = 0 := (mem_filter.mp hsD0).2
        have h1_5 : 1 ≤ (act.filter fun v => v ∉ S 5).card := card_pos.mpr ⟨s, mem_filter.mpr ⟨hs_act, hD0_notS s hds0 5⟩⟩
        have h1_6 : 1 ≤ (act.filter fun v => v ∉ S 6).card := card_pos.mpr ⟨s, mem_filter.mpr ⟨hs_act, hD0_notS s hds0 6⟩⟩
        have hraw_le12 : ∑ v ∈ act, (7 - 2 * d3 v) ≤ 12 := by
          rw [← Finset.add_sum_erase _ _ hs_act]
          have hle1 : (act.erase s).card ≤ 1 := by rw [card_erase_of_mem hs_act]; have := (hD0_1 hD01).1; omega
          have hrest : ∑ v ∈ act.erase s, (7 - 2 * d3 v) ≤ 5 := by
            calc ∑ v ∈ act.erase s, (7 - 2 * d3 v) ≤ ∑ _v ∈ act.erase s, 5 := sum_le_sum fun v hv => by
                  have hne0 : d3 v ≠ 0 := fun h0 => by
                    have hsub : ({s, v} : Block13) ⊆ D0 := insert_subset hsD0 (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, h0⟩))
                    have := card_le_card hsub; rw [card_pair (mem_erase.mp hv).1.symm, hD01] at this; omega
                  omega
              _ = (act.erase s).card * 5 := by rw [sum_const, smul_eq_mul]
              _ ≤ 5 := by omega
          omega
        omega
      · have hD00 : D0.card = 0 := by omega
        by_cases hact4 : act.card = 4
        · omega
        · have hraw_le : ∑ v ∈ act, (7 - 2 * d3 v) ≤ 2 * D1.card + 3 * act.card := by
            have hpt : ∀ v ∈ act, 7 - 2 * d3 v ≤ 3 + (if v ∈ D1 then 2 else 0) := fun v hv => by
              have hne0 : d3 v ≠ 0 := fun h0 => by have : 0 < D0.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h0⟩⟩; omega
              by_cases h1 : v ∈ D1
              · rw [if_pos h1]; have := (mem_filter.mp h1).2; omega
              · rw [if_neg h1]; have hd := (mem_filter.mp hv).2
                have hne1 : d3 v ≠ 1 := fun h => h1 (mem_filter.mpr ⟨mem_univ _, h⟩); omega
            calc ∑ v ∈ act, (7 - 2 * d3 v) ≤ ∑ v ∈ act, (3 + if v ∈ D1 then 2 else 0) := sum_le_sum hpt
              _ = act.card * 3 + (act.filter fun v => v ∈ D1).card * 2 := by
                  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
              _ ≤ 2 * D1.card + 3 * act.card := by
                  have := card_le_card (show act.filter (fun v => v ∈ D1) ⊆ D1 from fun v hv => (mem_filter.mp hv).2); omega
          omega
  -- Balanced schedule on Fin 5!
  let forbid5 : Fin 13 → Finset (Fin 5) := fun v => Finset.univ.filter fun c : Fin 5 => v ∈ S ⟨c.1, by omega⟩
  have hfeas5 : ∀ v : Fin 13, rem v + (forbid5 v).card ≤ 5 := fun v => by
    have h1 := hrem_le_elig v
    have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
      (p := fun c : Fin 5 => v ∈ S ⟨c.1, by omega⟩)
    rw [card_univ, Fintype.card_fin] at hsp; dsimp only [forbid5]; omega
  obtain ⟨Sch, _ord5, hSch_c, hSch_f_disj, _, hcut_raw⟩ := exists_global_balanced_schedule (k := 5) (m := 13)
    forbid5 rem hfeas5
  have hSch_f : ∀ v : Fin 13, ∀ c ∈ Sch v, v ∉ S ⟨c.1, by omega⟩ := fun v c hc hvS =>
    Finset.disjoint_left.mp (hSch_f_disj v) hc (mem_filter.mpr ⟨mem_univ c, hvS⟩)
  have hcut : ∀ c_hi c_lo : Fin 5,
      (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card + 2 ≤
        (Finset.univ.filter fun v : Fin 13 => c_hi ∈ Sch v).card →
      ∃ K : Finset (Fin 5), c_hi ∈ K ∧ c_lo ∉ K ∧
        (∀ c ∈ K, (Finset.univ.filter fun v : Fin 13 => c_hi ∈ Sch v).card - 1 ≤
          (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card) ∧
        (∀ c ∈ K, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ K, c' ∈ Sch v ∨ v ∈ S ⟨c'.1, by omega⟩) := fun c_hi c_lo h => by
    obtain ⟨R, h1, h2, h3, h4⟩ := hcut_raw c_hi c_lo h
    exact ⟨R, h1, h2, h3, fun c hc v hcv c' hc' =>
      (h4 c hc v hcv c' hc').imp_right fun hf =>
        (mem_filter.mp (show c' ∈ Finset.univ.filter (fun c : Fin 5 => v ∈ S ⟨c.1, by omega⟩) from hf)).2⟩
  have hload_le2 : ∀ c : Fin 5, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card ≤ 2 :=
    alpha2_load_le2 d3 S s rem Sch act D0 D1 D2 rfl rfl rfl rfl hD0_le2 hD1_le2 hD2_le2
      hD0_2 (fun h => (hD0_1 h).1) hD0_notS (fun v => by dsimp only [rem, need]; split_ifs <;> rfl)
      hrem_slack hsum_rem_le9 hS5_act_le1 hS6_act_le1 hs_act hS_star_act_le3
      (fun hD00 ⟨u0, hu0, hu0_r0⟩ => by
        have hdu0_2 : d3 u0 = 2 ∧ u0 = s ∧ s ∉ S 6 := by
          have hd := (mem_filter.mp hu0).2
          have hne0 : d3 u0 ≠ 0 := fun h0 => by
            have : 0 < D0.card := card_pos.mpr ⟨u0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩; omega
          dsimp only [rem, need] at hu0_r0; rw [if_pos hd, if_pos hd] at hu0_r0
          split_ifs at hu0_r0 with hs h5 h6
          all_goals first | omega | exact ⟨by omega, hs, by rwa [← hs]⟩
        have hP2_emp : P2 = ∅ := by
          by_contra h2; exact hdu0_2.2.2 (mem_inter.mp (hs_P2 (card_eq_zero.mp hD00) (nonempty_iff_ne_empty.mpr h2))).2
        have hP3_emp : P3 = ∅ := by
          by_contra h3
          have := (mem_filter.mp (mem_inter.mp (hs_P3 (card_eq_zero.mp hD00) hP2_emp (nonempty_iff_ne_empty.mpr h3))).2).2
          rw [← hdu0_2.2.1] at this; omega
        by_contra hne
        have := (mem_filter.mp (hs_D1 (card_eq_zero.mp hD00) hP2_emp hP3_emp (nonempty_iff_ne_empty.mpr hne))).2
        rw [← hdu0_2.2.1] at this; omega)
      hSch_c hcut
  -- Score lower bound on Fin 5!
  let av5 : Fin 13 → ℕ := fun v => if v ∈ Vstar then 12 - 2 * d3 v - 5 else 12 - 2 * d3 v - 6
  let lastPrev : Fin 13 → ℕ := fun v => need v - (if v ∉ S 6 then 1 else 0) - 1
  have hscore5_ge1 : ∀ v ∈ act, 1 ≤ rem v → 1 ≤ av5 v - lastPrev v := fun v hv _ => by
    have hd := (mem_filter.mp hv).2
    by_cases hd0 : d3 v = 0
    · have hv6 := hD0_notS v hd0 6
      dsimp only [av5, lastPrev, need]; rw [if_pos hd, if_pos hv6, hd0]; split_ifs <;> omega
    · by_cases hvV : v ∈ Vstar
      · by_cases hd1 : d3 v = 1
        · have hv6 := (hVstar_d1_n56 v hvV hd1).2
          dsimp only [av5, lastPrev, need]; rw [if_pos hvV, if_pos hd, if_pos hv6, hd1]; split_ifs <;> omega
        · have hd2 : d3 v = 2 := by omega
          dsimp only [av5, lastPrev, need]; rw [if_pos hvV, if_pos hd, hd2]; split_ifs <;> omega
      · have hvOut : v ∈ OutStar := (hact_part v hv).resolve_left hvV
        by_cases hv6 : v ∈ S 6
        · have hD00 : D0.card = 0 := by
            by_contra hne
            by_cases h1 : D0.card = 1
            · by_cases hd1 : d3 v = 1
              · exact (hD0_1 h1).2 v hvOut hd1
              · exact hspec ⟨h1, v, hvOut, by omega, hv6⟩
            · have hD0eq : D0 = act := eq_of_subset_of_card_le
                (fun u hu => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hu).2; omega⟩) (by have := hD0_2 (by omega); omega)
              have hvD0 : v ∈ D0 := by rw [hD0eq]; exact hv
              have := (mem_filter.mp hvD0).2; omega
          have hsP2 := hs_P2 (card_eq_zero.mp hD00) ⟨v, mem_inter.mpr ⟨mem_inter.mpr ⟨hv, hvOut⟩, hv6⟩⟩
          have hvs : v = s := by
            by_contra hne
            have hsub : ({v, s} : Block13) ⊆ S 6 ∩ act :=
              insert_subset (mem_inter.mpr ⟨hv6, hv⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hsP2).2, hs_act⟩))
            have := (card_le_card hsub).trans hS6_act_le1; rw [card_pair hne] at this; omega
          dsimp only [av5, lastPrev, need]; rw [if_neg hvV, if_pos hd, if_pos hvs, if_neg (by simpa using hv6)]; omega
        · dsimp only [av5, lastPrev, need]; rw [if_neg hvV, if_pos hd, if_pos hv6]; split_ifs <;> omega
  -- Classify Tight1 and obtain perm : Fin 5 ≃ Fin 5!
  let Tight1 := act.filter fun v => 1 ≤ rem v ∧ av5 v - lastPrev v = 1
  have hT1_pair : Tight1.card ≤ 1 ∨ ∃ u w : Fin 13, u ≠ w ∧ Tight1 = {u, w} ∧ rem u ≠ rem w := by
    by_cases ht1 : Tight1.card ≤ 1
    · exact Or.inl ht1
    · right
      have hD00 : D0.card = 0 := by
        by_contra hne
        have hsD0 : s ∈ D0 := hs_D0 (card_pos.mp (by omega))
        have hsnT : s ∉ Tight1 := fun h => by
          have hds0 := (mem_filter.mp hsD0).2; have hsc := (mem_filter.mp h).2.2
          have hv6 := hD0_notS s hds0 6
          dsimp only [av5, lastPrev, need] at hsc; rw [if_pos (show d3 s ≤ 2 by omega), if_pos rfl, if_pos hv6, hds0] at hsc
          split_ifs at hsc <;> omega
        have hsub : Tight1 ⊆ act.erase s := fun v hv => mem_erase.mpr ⟨fun h => hsnT (h ▸ hv), (mem_filter.mp hv).1⟩
        have hact2 : act.card ≤ 2 := by
          by_cases h1 : D0.card = 1; exact (hD0_1 h1).1; exact le_of_eq (hD0_2 (by omega))
        have := card_le_card hsub; rw [card_erase_of_mem hs_act] at this; omega
      have hT1_sub : Tight1 ⊆ OutStar ∩ D2 := by
        rcases hD0_0 hD00 with hall2 | ⟨u, huOut, hdu1, hall3⟩
        · have hD2_eq : D2 = OutStar := (eq_of_subset_of_card_le
            (fun w hw => mem_filter.mpr ⟨mem_univ _, hall2 w hw⟩) (by rw [hOut_c]; exact hD2_le2)).symm
          intro v hv
          have hvact := (mem_filter.mp hv).1; have hd := (mem_filter.mp hvact).2
          have hne0 : d3 v ≠ 0 := fun h0 => by have : 0 < D0.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h0⟩⟩; omega
          by_cases hd2 : d3 v = 2
          · have hvD2 : v ∈ D2 := mem_filter.mpr ⟨mem_univ _, hd2⟩; exact mem_inter.mpr ⟨hD2_eq ▸ hvD2, hvD2⟩
          · exfalso; have hd1 : d3 v = 1 := by omega
            have hvV : v ∈ Vstar := (hact_part v hvact).resolve_right (fun hO => by have := hall2 v hO; omega)
            have hv6 := (hVstar_d1_n56 v hvV hd1).2; have hsc := (mem_filter.mp hv).2.2
            dsimp only [av5, lastPrev, need] at hsc; rw [if_pos hvV, if_pos hd, if_pos hv6, hd1] at hsc; split_ifs at hsc <;> omega
        · exfalso; have huact : u ∈ act := mem_filter.mpr ⟨mem_univ _, by omega⟩
          by_cases hu6 : u ∈ S 6
          · have hsub : Tight1 ⊆ {u} := fun v hv => by
              rw [mem_singleton]; by_contra hvu
              have hvact := (mem_filter.mp hv).1
              have hvn6 : v ∉ S 6 := fun hv6 => by
                have hsub2 : ({u, v} : Block13) ⊆ S 6 ∩ act :=
                  insert_subset (mem_inter.mpr ⟨hu6, huact⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv6, hvact⟩))
                have := (card_le_card hsub2).trans hS6_act_le1; rw [card_pair (Ne.symm hvu)] at this; omega
              have hvV : v ∈ Vstar := (hact_part v hvact).resolve_right (fun hvO => by
                have := hall3 v hvO hvu; have := (mem_filter.mp hvact).2; omega)
              have hsc := (mem_filter.mp hv).2.2; have hd := (mem_filter.mp hvact).2
              have hne0 : d3 v ≠ 0 := fun h0 => by have : 0 < D0.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h0⟩⟩; omega
              dsimp only [av5, lastPrev, need] at hsc; rw [if_pos hvV, if_pos hd, if_pos hvn6] at hsc; split_ifs at hsc <;> omega
            have := card_le_card hsub; rw [card_singleton] at this; omega
          · have hP2_emp : P2 = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
              have hvact := (mem_inter.mp (mem_inter.mp hv).1).1; have hvOut := (mem_inter.mp (mem_inter.mp hv).1).2
              by_cases hvu : v = u
              · exact hu6 (hvu ▸ (mem_inter.mp hv).2)
              · have := hall3 v hvOut hvu; have := (mem_filter.mp hvact).2; omega
            have hsP3 := hs_P3 (card_eq_zero.mp hD00) hP2_emp ⟨u, mem_inter.mpr ⟨huOut, mem_filter.mpr ⟨mem_univ _, hdu1⟩⟩⟩
            have hsu : s = u := by
              by_contra hne; have := hall3 s (mem_inter.mp hsP3).1 hne; have := (mem_filter.mp (mem_inter.mp hsP3).2).2; omega
            have hsub : Tight1 ⊆ S 6 ∩ act := fun v hv => by
              have hvact := (mem_filter.mp hv).1; refine mem_inter.mpr ⟨?_, hvact⟩
              by_contra hvn6
              have hsc := (mem_filter.mp hv).2.2; have hd := (mem_filter.mp hvact).2
              have hne0 : d3 v ≠ 0 := fun h0 => by have : 0 < D0.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h0⟩⟩; omega
              by_cases hvu : v = u
              · subst hvu; dsimp only [av5, lastPrev, need] at hsc
                rw [if_neg (fun hV => (mem_sdiff.mp huOut).2 hV), if_pos hd, if_pos hsu.symm, if_pos hu6, hdu1] at hsc; omega
              · have hvV : v ∈ Vstar := (hact_part v hvact).resolve_right (fun hvO => by have := hall3 v hvO hvu; omega)
                dsimp only [av5, lastPrev, need] at hsc; rw [if_pos hvV, if_pos hd, if_pos hvn6] at hsc; split_ifs at hsc <;> omega
            have := (card_le_card hsub).trans hS6_act_le1; omega
      have hT1_card2 : Tight1.card = 2 := by
        have hle := (card_le_card hT1_sub).trans ((card_le_card inter_subset_right).trans hD2_le2); omega
      obtain ⟨u, w, huw, hT1_eq⟩ := card_eq_two.mp hT1_card2
      have huT : u ∈ Tight1 := hT1_eq ▸ mem_insert_self u {w}
      have hwT : w ∈ Tight1 := hT1_eq ▸ mem_insert_of_mem (mem_singleton_self w)
      have huOut : u ∈ OutStar := (mem_inter.mp (hT1_sub huT)).1
      have hwOut : w ∈ OutStar := (mem_inter.mp (hT1_sub hwT)).1
      have hdu2 : d3 u = 2 := (mem_filter.mp (mem_inter.mp (hT1_sub huT)).2).2
      have hdw2 : d3 w = 2 := (mem_filter.mp (mem_inter.mp (hT1_sub hwT)).2).2
      have hOut_eq_uw : OutStar = {u, w} := (eq_of_subset_of_card_le
        (insert_subset huOut (singleton_subset_iff.mpr hwOut)) (by rw [card_pair huw, hOut_c])).symm
      have hS5_hit : u ∈ S 5 ∨ w ∈ S 5 := by
        obtain ⟨p, hpL, q, hqL, hp0, hq0, hpq, heq5⟩ := hS_5_sub
        have hall2 : ∀ x ∈ OutStar, d3 x = 2 := fun x hx => by
          rw [hOut_eq_uw, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        obtain ⟨x, hx⟩ := hout2_hit hall2 p (mem_filter.mpr ⟨hpL, hp0⟩) q (mem_filter.mpr ⟨hqL, hq0⟩) hpq
        have hxS5 : x ∈ S 5 := heq5.symm ▸ (mem_inter.mp hx).1
        have hxuw := (mem_inter.mp hx).2; rw [hOut_eq_uw, mem_insert, mem_singleton] at hxuw
        rcases hxuw with rfl | rfl; exact Or.inl hxS5; exact Or.inr hxS5
      have hnotboth5 : ¬ (u ∈ S 5 ∧ w ∈ S 5) := fun ⟨h1, h2⟩ => by
        have hsub : ({u, w} : Block13) ⊆ S 5 ∩ act :=
          insert_subset (mem_inter.mpr ⟨h1, (mem_filter.mp huT).1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, (mem_filter.mp hwT).1⟩))
        have := (card_le_card hsub).trans hS5_act_le1; rw [card_pair huw] at this; omega
      have hnotboth6 : ¬ (u ∈ S 6 ∧ w ∈ S 6) := fun ⟨h1, h2⟩ => by
        have hsub : ({u, w} : Block13) ⊆ S 6 ∩ act :=
          insert_subset (mem_inter.mpr ⟨h1, (mem_filter.mp huT).1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, (mem_filter.mp hwT).1⟩))
        have := (card_le_card hsub).trans hS6_act_le1; rw [card_pair huw] at this; omega
      have hif_s : ∀ v ∈ ({u, w} : Block13), v ∈ S 6 → v = s := fun v hv hv6 => by
        have hvOut : v ∈ OutStar := hOut_eq_uw ▸ hv
        have hvact : v ∈ act := by
          simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl
          exact (mem_filter.mp huT).1; exact (mem_filter.mp hwT).1
        have hsP2 := hs_P2 (card_eq_zero.mp hD00) ⟨v, mem_inter.mpr ⟨mem_inter.mpr ⟨hvact, hvOut⟩, hv6⟩⟩
        by_contra hne
        have hsub : ({v, s} : Block13) ⊆ S 6 ∩ act :=
          insert_subset (mem_inter.mpr ⟨hv6, hvact⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hsP2).2, hs_act⟩))
        have := (card_le_card hsub).trans hS6_act_le1; rw [card_pair hne] at this; omega
      have hrem_ne : rem u ≠ rem w := by
        have hrem_u1 : 1 ≤ rem u := (mem_filter.mp huT).2.1
        have hrem_w1 : 1 ≤ rem w := (mem_filter.mp hwT).2.1
        have hn6_ns : u ∉ S 6 → w ∉ S 6 → (u ∈ S 5 → s ≠ u) ∧ (w ∈ S 5 → s ≠ w) := fun hun6 hwn6 => by
          have hP2_emp : P2 = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvOut := (mem_inter.mp (mem_inter.mp hv).1).2; rw [hOut_eq_uw, mem_insert, mem_singleton] at hvOut
            rcases hvOut with rfl | rfl; exact hun6 (mem_inter.mp hv).2; exact hwn6 (mem_inter.mp hv).2
          have hP3_emp : P3 = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvOut := (mem_inter.mp hv).1; have hd1 := (mem_filter.mp (mem_inter.mp hv).2).2
            rw [hOut_eq_uw, mem_insert, mem_singleton] at hvOut; rcases hvOut with rfl | rfl <;> omega
          by_cases hD1ne : D1.Nonempty
          · have hs1 := (mem_filter.mp (hs_D1 (card_eq_zero.mp hD00) hP2_emp hP3_emp hD1ne)).2
            exact ⟨fun _ h => by rw [h] at hs1; omega, fun _ h => by rw [h] at hs1; omega⟩
          · have hD1_emp : D1 = ∅ := not_nonempty_iff_eq_empty.mp hD1ne
            refine ⟨fun hu5 hsu => ?_, fun hw5 hsw => ?_⟩
            · have hsP4b := hs_P4b (card_eq_zero.mp hD00) hP2_emp hP3_emp hD1_emp
                ⟨w, mem_filter.mpr ⟨(mem_filter.mp hwT).1, fun hw5 => hnotboth5 ⟨hu5, hw5⟩⟩⟩
              exact (mem_filter.mp hsP4b).2 (hsu ▸ hu5)
            · have hsP4b := hs_P4b (card_eq_zero.mp hD00) hP2_emp hP3_emp hD1_emp
                ⟨u, mem_filter.mpr ⟨(mem_filter.mp huT).1, fun hu5 => hnotboth5 ⟨hu5, hw5⟩⟩⟩
              exact (mem_filter.mp hsP4b).2 (hsw ▸ hw5)
        -- Split cleanly on the 2 cases of hS5_hit!
        have hcase : ∀ (a b : Fin 13), a ≠ b → d3 a = 2 → d3 b = 2 → a ∈ S 5 → b ∉ S 5 →
            ¬ (a ∈ S 6 ∧ b ∈ S 6) → 1 ≤ rem a → 1 ≤ rem b →
            (a ∈ S 6 → a = s) → (b ∈ S 6 → b = s) →
            (a ∉ S 6 → b ∉ S 6 → s ≠ a) → rem a ≠ rem b := fun a b hab hda hdb ha5 hb5 hnb6 hra hrb has hbs hnsa => by
          dsimp only [rem, need] at hra hrb ⊢
          have hda2 : d3 a ≤ 2 := by omega
          have hdb2 : d3 b ≤ 2 := by omega
          rw [if_pos hda2, if_pos hda2, hda] at hra ⊢
          rw [if_pos hdb2, if_pos hdb2, hdb] at hrb ⊢
          have hna5 : ¬ (a ∉ S 5) := not_not.mpr ha5
          by_cases ha6 : a ∈ S 6
          · have h1 := has ha6; have h2 : b ≠ s := fun h => hab (h1.trans h.symm)
            have hb6 : b ∉ S 6 := fun h => hnb6 ⟨ha6, h⟩
            have hna6 : ¬ (a ∉ S 6) := not_not.mpr ha6
            rw [if_pos h1, if_neg hna5, if_neg hna6, if_neg h2, if_pos hb5, if_pos hb6]; omega
          · by_cases hb6 : b ∈ S 6
            · have h2 := hbs hb6; have h1 : a ≠ s := fun h => hab (h.trans h2.symm)
              have hnb6' : ¬ (b ∉ S 6) := not_not.mpr hb6
              rw [if_neg h1, if_neg hna5, if_pos ha6, if_pos h2, if_pos hb5, if_neg hnb6']; omega
            · have h1 : a ≠ s := (hnsa ha6 hb6).symm
              by_cases h2 : b = s
              · rw [if_pos h2, if_pos hb5, if_pos hb6] at hrb; omega
              · rw [if_neg h1, if_neg hna5, if_pos ha6, if_neg h2, if_pos hb5, if_pos hb6]; omega
        rcases hS5_hit with hu5 | hw5
        · exact hcase u w huw hdu2 hdw2 hu5 (fun h => hnotboth5 ⟨hu5, h⟩) hnotboth6 hrem_u1 hrem_w1
            (hif_s u (mem_insert_self _ _)) (hif_s w (mem_insert_of_mem (mem_singleton_self _)))
            (fun h1 h2 => (hn6_ns h1 h2).1 hu5)
        · exact (hcase w u huw.symm hdw2 hdu2 hw5 (fun h => hnotboth5 ⟨h, hw5⟩) (fun ⟨h1, h2⟩ => hnotboth6 ⟨h2, h1⟩)
            hrem_w1 hrem_u1 (hif_s w (mem_insert_of_mem (mem_singleton_self _))) (hif_s u (mem_insert_self _ _))
            (fun h1 h2 => (hn6_ns h2 h1).2 hw5)).symm
      exact ⟨u, w, huw, hT1_eq, hrem_ne⟩
  obtain ⟨perm, hperm⟩ := alpha2_exists_perm d3 S s need rem av5 lastPrev Sch act Tight1
    rfl hSch_c hneed_ge2 (fun v hv => by dsimp only [rem]; rw [if_pos (mem_filter.mp hv).2])
    (fun _ _ => rfl) hscore5_ge1 hT1_pair
  -- Assemble the 7-step exact schedule!
  let cols : Fin 7 → Fin 7 := fun t =>
    if t.1 = 0 then 5 else if h : t.1 ≤ 5 then ⟨(perm ⟨t.1 - 1, by omega⟩).1, by omega⟩ else 6
  let A : Fin 7 → Block13 := fun t =>
    if t.1 = 0 then act.filter fun v => v ∉ S 5
    else if h : t.1 ≤ 5 then act.filter fun v => perm ⟨t.1 - 1, by omega⟩ ∈ Sch v
    else act.filter fun v => v ∉ S 6
  let score : Fin 7 → Fin 13 → ℕ := fun t v =>
    if t.1 = 0 then 12 - 2 * d3 v - 6
    else if h : t.1 ≤ 5 then
      av5 v - ((if v ∉ S 5 then 1 else 0) +
        (Finset.univ.filter fun j' : Fin 5 => j'.1 < t.1 - 1 ∧ perm j' ∈ Sch v).card)
    else if v = s then 4 else 3
  refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov
    cols (cols7_of_inj5 perm perm.injective) s A ?_ score ?_ ?_
  · intro v
    by_cases hv : v ∈ act
    · have hd := (mem_filter.mp hv).2; have h2 := hneed_ge2 v hv
      have hsp : (Finset.univ.filter fun t : Fin 7 => v ∈ A t).card =
          (if v ∉ S 5 then 1 else 0) + (Sch v).card + (if v ∉ S 6 then 1 else 0) := by
        let S0 : Finset (Fin 7) := if v ∉ S 5 then {0} else ∅
        let Sm : Finset (Fin 7) := (Finset.univ.filter fun j : Fin 5 => perm j ∈ Sch v).image
          (fun j : Fin 5 => (⟨j.1 + 1, by omega⟩ : Fin 7))
        let S6 : Finset (Fin 7) := if v ∉ S 6 then {6} else ∅
        have heq : (Finset.univ.filter fun t : Fin 7 => v ∈ A t) = S0 ∪ Sm ∪ S6 := by
          ext t; simp only [mem_filter, mem_univ, true_and, mem_union, A, S0, Sm, S6]
          by_cases ht0 : t.1 = 0
          · have ht0' : t = 0 := Fin.ext ht0; subst ht0'
            simp only [↓reduceIte, mem_filter, hv, true_and, mem_image, mem_univ, Fin.val_zero]
            refine ⟨fun h5 => Or.inl (Or.inl (by simp [h5])), ?_⟩
            rintro ((h | ⟨j, _, hj⟩) | h)
            · by_cases h5 : v ∉ S 5
              · exact h5
              · rw [if_neg h5] at h; exact absurd h (notMem_empty _)
            · have := congrArg Fin.val hj; dsimp at this; omega
            · by_cases h6 : v ∉ S 6
              · rw [if_pos h6, mem_singleton] at h; exact absurd h (by decide)
              · rw [if_neg h6] at h; exact absurd h (notMem_empty _)
          · by_cases ht5 : t.1 ≤ 5
            · rw [if_neg ht0, dif_pos ht5]; simp only [mem_filter, hv, true_and, mem_image, mem_univ]
              refine ⟨fun hSch => Or.inl (Or.inr ⟨⟨t.1 - 1, by omega⟩, hSch, Fin.ext (by dsimp; omega)⟩), ?_⟩
              rintro ((h | ⟨j, hj, hjt⟩) | h)
              · by_cases h5 : v ∉ S 5
                · rw [if_pos h5, mem_singleton] at h; exact absurd (congrArg Fin.val h) ht0
                · rw [if_neg h5] at h; exact absurd h (notMem_empty _)
              · have hjeq : j = ⟨t.1 - 1, by omega⟩ := Fin.ext (by
                  have hval := congrArg (fun x : Fin 7 => x.1) hjt; change j.1 + 1 = t.1 at hval; change j.1 = t.1 - 1; omega)
                exact hjeq ▸ hj
              · by_cases h6 : v ∉ S 6
                · rw [if_pos h6, mem_singleton] at h; have := congrArg Fin.val h; dsimp at this; omega
                · rw [if_neg h6] at h; exact absurd h (notMem_empty _)
            · have ht6 : t = 6 := Fin.ext (by have := t.2; omega); subst ht6
              simp only [show (6 : Fin 7).1 = 6 from rfl, show ¬ (6 : ℕ) = 0 by omega,
                show ¬ (6 : ℕ) ≤ 5 by omega, ↓reduceIte, ↓reduceDIte, mem_filter, hv, true_and, mem_image, mem_univ]
              refine ⟨fun h6 => Or.inr (by simp [h6]), ?_⟩
              rintro ((h | ⟨j, _, hj⟩) | h)
              · by_cases h5 : v ∉ S 5
                · rw [if_pos h5, mem_singleton] at h; exact absurd h (by decide)
                · rw [if_neg h5] at h; exact absurd h (notMem_empty _)
              · have := congrArg Fin.val hj; dsimp at this; omega
              · by_cases h6 : v ∉ S 6
                · exact h6
                · rw [if_neg h6] at h; exact absurd h (notMem_empty _)
        have hd1 : Disjoint S0 Sm := Finset.disjoint_left.mpr fun t h1 h2 => by
          obtain ⟨j, _, rfl⟩ := mem_image.mp h2; dsimp only [S0] at h1
          by_cases h5 : v ∉ S 5
          · rw [if_pos h5, mem_singleton] at h1; have := congrArg (fun x : Fin 7 => x.1) h1; change j.1 + 1 = 0 at this; omega
          · rw [if_neg h5] at h1; exact notMem_empty _ h1
        have hd2 : Disjoint (S0 ∪ Sm) S6 := Finset.disjoint_left.mpr fun t h1 h2 => by
          dsimp only [S6] at h2
          by_cases h6 : v ∉ S 6
          · rw [if_pos h6, mem_singleton] at h2; subst h2; rcases mem_union.mp h1 with h0 | hm
            · dsimp only [S0] at h0
              by_cases h5 : v ∉ S 5
              · rw [if_pos h5, mem_singleton] at h0; exact absurd h0 (by decide)
              · rw [if_neg h5] at h0; exact notMem_empty _ h0
            · obtain ⟨j, _, hj⟩ := mem_image.mp hm; have := congrArg (fun x : Fin 7 => x.1) hj; change j.1 + 1 = 6 at this; omega
          · rw [if_neg h6] at h2; exact notMem_empty _ h2
        have hSm_c : Sm.card = (Sch v).card := by
          dsimp only [Sm]
          rw [card_image_of_injective _ (fun j1 j2 h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
          exact card_bij (fun j _ => perm j) (fun j hj => (mem_filter.mp hj).2)
            (fun _ _ _ _ h => perm.injective h)
            (fun c hc => ⟨perm.symm c, mem_filter.mpr ⟨mem_univ _, by simpa using hc⟩, by simp⟩)
        rw [heq, card_union_of_disjoint hd2, card_union_of_disjoint hd1, hSm_c]
        have h0c : S0.card = if v ∉ S 5 then 1 else 0 := by dsimp only [S0]; split_ifs <;> simp
        have h6c : S6.card = if v ∉ S 6 then 1 else 0 := by dsimp only [S6]; split_ifs <;> simp
        rw [h0c, h6c]
      rw [hsp, hSch_c v]
      change (if v ∉ S 5 then 1 else 0) + rem v + (if v ∉ S 6 then 1 else 0) = need v
      dsimp only [rem]; rw [if_pos hd]; split_ifs <;> omega
    · have hd : ¬ d3 v ≤ 2 := fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hemp : (Finset.univ.filter fun t : Fin 7 => v ∈ A t) = ∅ := by
        ext t; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, A]
        split_ifs <;> intro h <;> exact hv (mem_filter.mp h).1
      change (Finset.univ.filter fun t : Fin 7 => v ∈ A t).card =
        if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = s then 1 else 0) else 0
      rw [hemp, if_neg hd]; rfl
  · intro t v hv
    by_cases ht0 : t.1 = 0
    · have hv_mem : v ∈ act.filter fun v => v ∉ S 5 := by dsimp only [A] at hv; rwa [if_pos ht0] at hv
      have hvn5 := (mem_filter.mp hv_mem).2
      have h0 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') = ∅ := by ext x; simp [ht0]
      have hcol : cols t = 5 := by dsimp only [cols]; rw [if_pos ht0]
      dsimp only [score]; rw [if_pos ht0, h0, card_empty]
      exact filter_disj_le_of_eq (congrArg S hcol) (le_trans (by omega) (hav_gen6 v 5 hS_5.2 hvn5))
    · by_cases ht5 : t.1 ≤ 5
      · have hv_mem : v ∈ act.filter fun v => perm ⟨t.1 - 1, by omega⟩ ∈ Sch v := by
          dsimp only [A] at hv; rwa [if_neg ht0, dif_pos ht5] at hv
        have hvact := (mem_filter.mp hv_mem).1; have hvSch := (mem_filter.mp hv_mem).2
        have hvnS : v ∉ S ⟨(perm ⟨t.1 - 1, by omega⟩).1, by omega⟩ := hSch_f v _ hvSch
        have hprev_eq : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card =
            (if v ∉ S 5 then 1 else 0) +
              (Finset.univ.filter fun j' : Fin 5 => j'.1 < t.1 - 1 ∧ perm j' ∈ Sch v).card := by
          let P0 : Finset (Fin 7) := if v ∉ S 5 then {0} else ∅
          let Pm : Finset (Fin 7) := (Finset.univ.filter fun j' : Fin 5 => j'.1 < t.1 - 1 ∧ perm j' ∈ Sch v).image
            (fun j' : Fin 5 => (⟨j'.1 + 1, by omega⟩ : Fin 7))
          have heq : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') = P0 ∪ Pm := by
            ext t'; simp only [mem_filter, mem_univ, true_and, mem_union, P0, Pm, mem_image]
            constructor
            · rintro ⟨hlt, hvt'⟩
              by_cases ht'0 : t'.1 = 0
              · left; have ht'eq : t' = 0 := Fin.ext ht'0; subst ht'eq
                have hvt'0 : v ∈ act.filter fun v => v ∉ S 5 := by dsimp only [A] at hvt'; rwa [if_pos ht'0] at hvt'
                have h5 := (mem_filter.mp hvt'0).2; rw [if_pos h5]; exact mem_singleton_self 0
              · right; have ht'5 : t'.1 ≤ 5 := by omega
                have hvt'm : v ∈ act.filter fun v => perm ⟨t'.1 - 1, by omega⟩ ∈ Sch v := by
                  dsimp only [A] at hvt'; rwa [if_neg ht'0, dif_pos ht'5] at hvt'
                have hS := (mem_filter.mp hvt'm).2
                exact ⟨⟨t'.1 - 1, by omega⟩, ⟨by change t'.1 - 1 < t.1 - 1; omega, hS⟩, Fin.ext (by change t'.1 - 1 + 1 = t'.1; omega)⟩
            · rintro (h0 | ⟨j', ⟨hjl, hjS⟩, rfl⟩)
              · by_cases h5 : v ∉ S 5
                · rw [if_pos h5, mem_singleton] at h0; subst h0
                  refine ⟨by omega, ?_⟩
                  dsimp only [A]; rw [if_pos (show (0 : Fin 7).1 = 0 from rfl)]; exact mem_filter.mpr ⟨hvact, h5⟩
                · rw [if_neg h5] at h0; exact absurd h0 (notMem_empty _)
              · refine ⟨by change j'.1 + 1 < t.1; omega, ?_⟩
                dsimp only [A]; rw [if_neg (by change j'.1 + 1 ≠ 0; omega), dif_pos (by omega)]
                exact mem_filter.mpr ⟨hvact, by convert hjS using 2; exact Fin.ext (by change j'.1 + 1 - 1 = j'.1; omega)⟩
          have hdj : Disjoint P0 Pm := Finset.disjoint_left.mpr fun x hx1 hx2 => by
            obtain ⟨j', _, rfl⟩ := mem_image.mp hx2; dsimp only [P0] at hx1
            by_cases h5 : v ∉ S 5
            · rw [if_pos h5, mem_singleton] at hx1; have := congrArg (fun x : Fin 7 => x.1) hx1; change j'.1 + 1 = 0 at this; omega
            · rw [if_neg h5] at hx1; exact notMem_empty _ hx1
          rw [heq, card_union_of_disjoint hdj,
            card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg (fun x : Fin 7 => x.1) h; change a.1 + 1 = b.1 + 1 at this; omega))]
          have h0c : P0.card = if v ∉ S 5 then 1 else 0 := by dsimp only [P0]; split_ifs <;> simp
          rw [h0c]
        have hcol : cols t = ⟨(perm ⟨t.1 - 1, by omega⟩).1, by omega⟩ := by dsimp only [cols]; rw [if_neg ht0, dif_pos ht5]
        have hav_le : av5 v ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e =>
            Disjoint e (S ⟨(perm ⟨t.1 - 1, by omega⟩).1, by omega⟩)).card := by
          dsimp only [av5]; split_ifs with hvV
          · exact hav_Vstar v (perm ⟨t.1 - 1, by omega⟩) hvV hvnS
          · exact hav_gen6 v _ (hS_star (perm ⟨t.1 - 1, by omega⟩)).2 hvnS
        have hrem1 : 1 ≤ rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨_, hvSch⟩
        have hge1 := hscore5_ge1 v hvact hrem1
        have hprev_le : (if v ∉ S 5 then 1 else 0) +
            (Finset.univ.filter fun j' : Fin 5 => j'.1 < t.1 - 1 ∧ perm j' ∈ Sch v).card ≤ lastPrev v := by
          have hsub : (Finset.univ.filter fun j' : Fin 5 => j'.1 < t.1 - 1 ∧ perm j' ∈ Sch v) ⊆
              (Finset.univ.filter fun j' : Fin 5 => perm j' ∈ Sch v).erase ⟨t.1 - 1, by omega⟩ := fun j' hj' =>
            mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hj').2.1; rw [h] at this; dsimp at this; omega,
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj').2.2⟩⟩
          have hcard_f : (Finset.univ.filter fun j' : Fin 5 => perm j' ∈ Sch v).card = (Sch v).card :=
            card_bij (fun j _ => perm j) (fun j hj => (mem_filter.mp hj).2)
              (fun _ _ _ _ h => perm.injective h)
              (fun c hc => ⟨perm.symm c, mem_filter.mpr ⟨mem_univ _, by simpa using hc⟩, by simp⟩)
          have hle := card_le_card hsub
          have ht_mem : (⟨t.1 - 1, by omega⟩ : Fin 5) ∈ Finset.univ.filter fun j' : Fin 5 => perm j' ∈ Sch v :=
            mem_filter.mpr ⟨mem_univ _, hvSch⟩
          rw [card_erase_of_mem ht_mem, hcard_f, hSch_c v] at hle
          have hd := (mem_filter.mp hvact).2; have h2 := hneed_ge2 v hvact
          dsimp only [lastPrev, rem] at hle hrem1 ⊢; rw [if_pos hd] at hle hrem1; split_ifs at hle hrem1 ⊢ <;> omega
        dsimp only [score]; rw [if_neg ht0, dif_pos ht5, hprev_eq]
        exact filter_disj_le_of_eq (congrArg S hcol) (le_trans (by omega) hav_le)
      · have hv_mem : v ∈ act.filter fun v => v ∉ S 6 := by
          dsimp only [A] at hv; rwa [if_neg ht0, dif_neg ht5] at hv
        have hvact := (mem_filter.mp hv_mem).1; have hvn6 := (mem_filter.mp hv_mem).2
        have hcol : cols t = 6 := by dsimp only [cols]; rw [if_neg ht0, dif_neg ht5]
        have hprev6 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card ≤ need v - 1 := by
          have hle : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card ≤
              (if v ∉ S 5 then 1 else 0) + (Sch v).card := by
            let P0 : Finset (Fin 7) := if v ∉ S 5 then {0} else ∅
            let Pm : Finset (Fin 7) := (Finset.univ.filter fun j : Fin 5 => perm j ∈ Sch v).image
              (fun j : Fin 5 => (⟨j.1 + 1, by omega⟩ : Fin 7))
            have hsub2 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') ⊆ P0 ∪ Pm := fun t' ht' => by
              have hlt := (mem_filter.mp ht').2.1; have hvt' := (mem_filter.mp ht').2.2
              by_cases ht'0 : t'.1 = 0
              · apply mem_union_left
                have ht'eq : t' = 0 := Fin.ext ht'0; subst ht'eq
                have hvt'0 : v ∈ act.filter fun v => v ∉ S 5 := by dsimp only [A] at hvt'; rwa [if_pos ht'0] at hvt'
                have h5 := (mem_filter.mp hvt'0).2; dsimp only [P0]; rw [if_pos h5]; exact mem_singleton_self 0
              · apply mem_union_right
                have ht'5 : t'.1 ≤ 5 := by have := t.2; omega
                have hvt'm : v ∈ act.filter fun v => perm ⟨t'.1 - 1, by omega⟩ ∈ Sch v := by
                  dsimp only [A] at hvt'; rwa [if_neg ht'0, dif_pos ht'5] at hvt'
                have hS := (mem_filter.mp hvt'm).2
                exact mem_image.mpr ⟨⟨t'.1 - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, hS⟩, Fin.ext (by change t'.1 - 1 + 1 = t'.1; omega)⟩
            have hcard_m : Pm.card = (Sch v).card := by
              dsimp only [Pm]
              rw [card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg (fun x : Fin 7 => x.1) h; change a.1 + 1 = b.1 + 1 at this; omega))]
              exact card_bij (fun j _ => perm j) (fun j hj => (mem_filter.mp hj).2)
                (fun _ _ _ _ h => perm.injective h)
                (fun c hc => ⟨perm.symm c, mem_filter.mpr ⟨mem_univ _, by simpa using hc⟩, by simp⟩)
            have h0c : P0.card = if v ∉ S 5 then 1 else 0 := by dsimp only [P0]; split_ifs <;> simp
            exact (card_le_card hsub2).trans ((card_union_le P0 Pm).trans (by rw [h0c, hcard_m]))
          rw [hSch_c v] at hle
          have hd := (mem_filter.mp hvact).2; have h2 := hneed_ge2 v hvact
          dsimp only [rem] at hle; rw [if_pos hd, if_pos hvn6] at hle; split_ifs at hle <;> omega
        dsimp only [score]; rw [if_neg ht0, dif_neg ht5]
        have hd := (mem_filter.mp hvact).2; dsimp only [need] at hprev6; rw [if_pos hd] at hprev6
        exact filter_disj_le_of_eq (congrArg S hcol) (le_trans (by split_ifs at hprev6 ⊢ <;> omega) (hav_c6 v hvn6))
  · intro t b
    by_cases ht0 : t.1 = 0
    · have hA0 : A t = act.filter fun v => v ∉ S 5 := by dsimp only [A]; rw [if_pos ht0]
      rw [hA0]
      by_cases hb1 : b ≤ 1
      · suffices hemp : ((act.filter fun v => v ∉ S 5).filter fun v => score t v ≤ b) = ∅ by rw [hemp, card_empty]; omega
        refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
        have hd := (mem_filter.mp (mem_filter.mp (mem_filter.mp hv).1).1).2
        have hsc := (mem_filter.mp hv).2; dsimp only [score] at hsc; rw [if_pos ht0] at hsc; omega
      · by_cases hb3 : b ≤ 3
        · have hsub : ((act.filter fun v => v ∉ S 5).filter fun v => score t v ≤ b) ⊆ D2 := fun v hv => by
            have hd := (mem_filter.mp (mem_filter.mp (mem_filter.mp hv).1).1).2
            have hsc := (mem_filter.mp hv).2; dsimp only [score] at hsc; rw [if_pos ht0] at hsc
            exact mem_filter.mpr ⟨mem_univ _, by omega⟩
          exact (card_le_card hsub).trans (by omega)
        · exact (card_le_card ((filter_subset _ _).trans (filter_subset _ _))).trans (by omega)
    · by_cases ht5 : t.1 ≤ 5
      · let j : Fin 5 := ⟨t.1 - 1, by omega⟩
        have hAt : A t = act.filter fun v => perm j ∈ Sch v := by dsimp only [A]; rw [if_neg ht0, dif_pos ht5]
        have hAt_le2 : (A t).card ≤ 2 := by
          rw [hAt]
          exact (card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)).trans (hload_le2 (perm j))
        by_cases hb0 : b = 0
        · subst hb0
          suffices hemp : ((A t).filter fun v => score t v ≤ 0) = ∅ by rw [hemp, card_empty]
          refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
          have hvAt := (mem_filter.mp hv).1; rw [hAt] at hvAt
          have hvact := (mem_filter.mp hvAt).1; have hvSch := (mem_filter.mp hvAt).2
          have hrem1 : 1 ≤ rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨_, hvSch⟩
          have hge1 := hscore5_ge1 v hvact hrem1
          have hprev_le : (if v ∉ S 5 then 1 else 0) +
              (Finset.univ.filter fun j' : Fin 5 => j'.1 < t.1 - 1 ∧ perm j' ∈ Sch v).card ≤ lastPrev v := by
            have hsub : (Finset.univ.filter fun j' : Fin 5 => j'.1 < t.1 - 1 ∧ perm j' ∈ Sch v) ⊆
                (Finset.univ.filter fun j' : Fin 5 => perm j' ∈ Sch v).erase j := fun j' hj' =>
              mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hj').2.1; rw [h] at this; dsimp [j] at this; omega,
                mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj').2.2⟩⟩
            have hcard_f : (Finset.univ.filter fun j' : Fin 5 => perm j' ∈ Sch v).card = (Sch v).card :=
              card_bij (fun x _ => perm x) (fun x hx => (mem_filter.mp hx).2)
                (fun _ _ _ _ h => perm.injective h)
                (fun c hc => ⟨perm.symm c, mem_filter.mpr ⟨mem_univ _, by simpa using hc⟩, by simp⟩)
            have hle := card_le_card hsub
            have hj_mem : j ∈ Finset.univ.filter fun j' : Fin 5 => perm j' ∈ Sch v :=
              mem_filter.mpr ⟨mem_univ j, hvSch⟩
            rw [card_erase_of_mem hj_mem, hcard_f, hSch_c v] at hle
            have hd := (mem_filter.mp hvact).2; have h2 := hneed_ge2 v hvact
            dsimp only [lastPrev, rem] at hle hrem1 ⊢; rw [if_pos hd] at hle hrem1; split_ifs at hle hrem1 ⊢ <;> omega
          have hsc := (mem_filter.mp hv).2; dsimp only [score] at hsc; rw [if_neg ht0, dif_pos ht5] at hsc; omega
        · by_cases hb1 : b = 1
          · subst hb1
            have h1 := hperm j; rw [hAt]; convert h1 using 2
            ext v; simp only [mem_filter, score, if_neg ht0, dif_pos ht5]; rfl
          · exact (card_le_card (filter_subset _ _)).trans (by omega)
      · have hA6 : A t = act.filter fun v => v ∉ S 6 := by dsimp only [A]; rw [if_neg ht0, dif_neg ht5]
        rw [hA6]
        by_cases hb2 : b ≤ 2
        · suffices hemp : ((act.filter fun v => v ∉ S 6).filter fun v => score t v ≤ b) = ∅ by rw [hemp, card_empty]; omega
          refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
          have hsc := (mem_filter.mp hv).2; dsimp only [score] at hsc; rw [if_neg ht0, dif_neg ht5] at hsc
          split_ifs at hsc <;> omega
        · by_cases hb3 : b = 3
          · subst hb3
            have hsub : ((act.filter fun v => v ∉ S 6).filter fun v => score t v ≤ 3) ⊆ act.erase s := fun v hv => by
              have hsc := (mem_filter.mp hv).2; dsimp only [score] at hsc; rw [if_neg ht0, dif_neg ht5] at hsc
              have hne : v ≠ s := fun h => by rw [if_pos h] at hsc; omega
              exact mem_erase.mpr ⟨hne, (mem_filter.mp (mem_filter.mp hv).1).1⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hs_act]; omega)
          · exact (card_le_card ((filter_subset _ _).trans (filter_subset _ _))).trans (by omega)

end E19H3Alpha2Close

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro L L3 hsize hlin hcov hb3 hMcore hL13 hv5 hd5 hnoK7 hno3star halpha2
  exact E19H3Alpha2Close.close_of_k7_alpha2 L hsize hlin hcov hb3 hMcore hL13 hv5 hd5 hnoK7 hno3star halpha2
