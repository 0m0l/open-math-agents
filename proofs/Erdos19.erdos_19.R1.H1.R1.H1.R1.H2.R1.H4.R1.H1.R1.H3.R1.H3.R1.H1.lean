import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Composed from the merged reduction and its child proofs.

/-! Restrictions on six-high-point critical cores. -/

open private Block Space Frame CriticalCore E2 L3 highPoints
  deg inc volume Colorable IsProper sum_pairs_in_subset counts neighbors
  Frame.size Frame.linear Frame.cover Frame.size_le Frame.card_le Frame.has_four
  CriticalCore.sub CriticalCore.degree_le CriticalCore.volume_le CriticalCore.uncolorable CriticalCore.erase_colorable
  CriticalCore.vertex_cover CriticalCore.two_degree_lower CriticalCore.neighbor_of_eight g2_nbr_card_eq_deg deg_eq_E2_add_L3
  sum_inc_card_sub_one_le_11 linSpace
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open private sum_inc_card_sub_one_eq_11 IsLinSpace.mk from
  OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

open private incident_sum from
  OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

open private kempe_color_hits_partner_12 from
  OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

open Finset
open scoped Classical

namespace E19SixPoint

private lemma high_lb {S : Space} {v : Fin 12} (hv : v ∈ highPoints S) : 8 ≤ deg S v :=
  (mem_filter.mp hv).2

private lemma high_card_mul {S : Space} {U : Block} (hU : U ⊆ highPoints S) :
    8 * U.card ≤ ∑ v ∈ U, deg S v := by
  calc
    _ = ∑ _v ∈ U, 8 := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun _ hv => high_lb (hU hv)

private lemma full_of_high_sum {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hbound : 2 * (∑ v ∈ highPoints S, deg S v) +
      (S.filter fun b => (b ∩ highPoints S).card = 0 ∨ 3 ≤ (b ∩ highPoints S).card).card ≤
      2 * S.card + 30)
    (hs : 50 ≤ ∑ v ∈ highPoints S, deg S v) :
    S = L ∧ L.card = 35 ∧
      ∀ b ∈ S, 1 ≤ (b ∩ highPoints S).card ∧ (b ∩ highPoints S).card ≤ 2 := by
  have hle := card_le_card (CriticalCore.sub hc)
  have hL := Frame.card_le h
  refine ⟨eq_of_subset_of_card_le (CriticalCore.sub hc) (by omega), by omega, ?_⟩
  intro b hb
  by_contra hn
  have hm : b ∈ S.filter (fun e => (e ∩ highPoints S).card = 0 ∨
      3 ≤ (e ∩ highPoints S).card) := mem_filter.mpr ⟨hb, by omega⟩
  have := card_pos.mpr ⟨b, hm⟩
  omega

private lemma volume_large_full {L : Space} (h : Frame L) (h35 : L.card = 35) :
    83 ≤ volume L := by
  have hsub : L.filter (fun b => b.card = 4) ⊆ L.filter (fun b => 3 ≤ b.card) := by
    intro b hb
    simp only [mem_filter] at hb ⊢
    exact ⟨hb.1, by omega⟩
  have hle := card_le_card hsub
  have hp := (counts h).2.1
  have hv := (counts h).2.2
  change L.card + 2 * (L.filter fun b => 3 ≤ b.card).card +
    3 * (L.filter fun b => b.card = 4).card = 66 at hp
  omega

private lemma pair_unique {L : Space} (h : Frame L) {b c : Block}
    (hb : b ∈ L) (hc : c ∈ L) {u v : Fin 12} (huv : u ≠ v)
    (hub : u ∈ b) (hvb : v ∈ b) (huc : u ∈ c) (hvc : v ∈ c) : b = c := by
  by_contra hne
  have hs : ({u, v} : Block) ⊆ b ∩ c := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_inter.mpr ⟨hub, huc⟩
    · obtain rfl := mem_singleton.mp hw
      exact mem_inter.mpr ⟨hvb, hvc⟩
  have h2 := card_le_card hs
  rw [card_pair huv] at h2
  have := Frame.linear h b hb c hc hne
  omega

private lemma full_of_volume_ge_84 {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hvol : 84 ≤ volume S) :
    S = L ∧ L.card = 35 ∧
      ((L.filter fun b => b.card = 4).card = 1 ∨ (L.filter fun b => b.card = 4).card = 3) := by
  let D := L \ S
  have hcard : D.card + S.card = L.card := card_sdiff_add_card_eq_card (CriticalCore.sub hc)
  have hsum : volume S + volume D = volume L := by
    rw [volume, volume, volume, ← sum_union disjoint_sdiff,
      union_sdiff_of_subset (CriticalCore.sub hc)]
  have hlow : 2 * D.card ≤ volume D := by
    calc
      _ = ∑ _b ∈ D, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun b hb => Frame.size h b (mem_sdiff.mp hb).1
  have hp := (counts h).2.2
  obtain ⟨b, hb, hb4⟩ := Frame.has_four h
  have hq : 0 < (L.filter fun a => a.card = 4).card :=
    card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hb4⟩⟩
  have hmax := Frame.card_le h
  refine ⟨eq_of_subset_of_card_le (CriticalCore.sub hc) (by omega), by omega, by omega⟩

theorem full_of_pair_eight_six {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {u v : Fin 12} (huv : u ≠ v) (he : ({u, v} : Block) ∈ S)
    (hu : deg S u = 8) (hv : deg S v = 6) :
    S = L ∧ L.card = 35 ∧
      ((L.filter fun b => b.card = 4).card = 1 ∨ (L.filter fun b => b.card = 4).card = 3) := by
  have hk := (E19H4H1Kempe.kempe_rule1_fin12 L S (Frame.size h) (Frame.linear h)
    (Frame.cover h) (CriticalCore.sub hc) (CriticalCore.uncolorable hc)
    (CriticalCore.erase_colorable hc) huv he).2.2.2.1
  change (13 - deg S u) * (13 - deg S v + 1) +
    (13 - deg S v) * (13 - deg S u + 1) + 4 * (deg S u + deg S v - 14) ≤
      volume S - 2 at hk
  rw [hu, hv] at hk
  exact full_of_volume_ge_84 h hc (by omega)

private def quad (S : Space) : Space := S.filter fun b => b.card = 4

private lemma local_weight {L S : Space} (h : Frame L) (hsub : S ⊆ L) (v : Fin 12) :
    ∑ b ∈ inc S v, (b.card - 1) = deg S v + deg (L3 S) v + deg (quad S) v := by
  have hpoint (b : Block) (hb : b ∈ inc S v) :
      b.card - 1 = 1 + (if 3 ≤ b.card then 1 else 0) + (if b.card = 4 then 1 else 0) := by
    have hL := hsub (mem_filter.mp hb).1
    have h2 := Frame.size h b hL
    have h4 := Frame.size_le h b hL
    interval_cases b.card <;> decide
  rw [sum_congr rfl hpoint, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
    ← card_filter, ← card_filter]
  have hf (p : Block → Prop) [DecidablePred p] :
      (inc S v).filter p = inc (S.filter p) v := by
    ext b
    simp only [inc, mem_filter]
    tauto
  rw [hf, hf]
  rfl

private theorem some_eight_pair_leaves_high {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hU : (highPoints S).card = 6) (h33 : 33 ≤ S.card)
    (hbound : 2 * (∑ v ∈ highPoints S, deg S v) +
      (S.filter fun b => (b ∩ highPoints S).card = 0 ∨ 3 ≤ (b ∩ highPoints S).card).card ≤
      2 * S.card + 30) :
    ∃ u v : Fin 12, deg S u = 8 ∧ v ∉ highPoints S ∧ u ≠ v ∧ ({u, v} : Block) ∈ S := by
  classical
  by_contra hn
  let U := highPoints S
  let E := U.filter fun u => deg S u = 8
  let D := U \ E
  let K := (L3 S).filter fun b => (b ∩ E).Nonempty
  have hLE : ∀ u ∈ E, neighbors S u = U.erase u := by
    intro u hu
    have hsub : neighbors S u ⊆ U.erase u := by
      intro v hv
      have ⟨hvu, he⟩ := (mem_filter.mp hv).2
      exact mem_erase.mpr ⟨hvu, by
        by_contra hvU
        exact hn ⟨u, v, (mem_filter.mp hu).2, hvU, hvu.symm, (mem_filter.mp he).1⟩⟩
    have hcard : (neighbors S u).card = deg (E2 S) u := g2_nbr_card_eq_deg u
    have h8 := (mem_filter.mp hu).2
    have hg := CriticalCore.two_degree_lower hc u
    apply eq_of_subset_of_card_le hsub
    rw [card_erase_of_mem (mem_filter.mp hu).1, hU, hcard]
    omega
  have h3 {u : Fin 12} (hu : u ∈ E) : deg (L3 S) u = 3 := by
    have hex := deg_eq_E2_add_L3 (fun b hb => Frame.size h b (CriticalCore.sub hc hb)) u
    have hg : (neighbors S u).card = deg (E2 S) u := g2_nbr_card_eq_deg u
    rw [hLE u hu, card_erase_of_mem (mem_filter.mp hu).1, hU] at hg
    have h8 := (mem_filter.mp hu).2
    omega
  have hweight (u : Fin 12) : deg S u + deg (L3 S) u + deg (quad S) u ≤ 11 := by
    rw [← local_weight h (CriticalCore.sub hc)]
    exact sum_inc_card_sub_one_le_11 (fun a ha b hb hab =>
      Frame.linear h a (CriticalCore.sub hc ha) b (CriticalCore.sub hc hb) hab) u
  have hKpoint {b : Block} (hb : b ∈ K) :
      ∃ u ∈ E, b ∩ U = {u} ∧ b.card = 3 := by
    obtain ⟨hbL3, u, hu⟩ := mem_filter.mp hb
    obtain ⟨hub, huE⟩ := mem_inter.mp hu
    have hbS : b ∈ S := (mem_filter.mp hbL3).1
    have hbc : 3 ≤ b.card := (mem_filter.mp hbL3).2
    have h4 := Frame.size_le h b (CriticalCore.sub hc hbS)
    have h8 := (mem_filter.mp huE).2
    have hzero : deg (quad S) u = 0 := by have := h3 huE; have := hweight u; omega
    refine ⟨u, huE, ?_, ?_⟩
    · ext v
      simp only [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hvb, hvU⟩
        by_contra hvu
        change v ≠ u at hvu
        have hvn : v ∈ neighbors S u := hLE u huE ▸ mem_erase.mpr ⟨hvu, hvU⟩
        have hp : ({u, v} : Block) ∈ S := (mem_filter.mp (mem_filter.mp hvn).2.2).1
        have heq := pair_unique h (CriticalCore.sub hc hbS) (CriticalCore.sub hc hp)
            hvu.symm hub hvb (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
        have := card_pair hvu.symm
        rw [heq] at hbc
        omega
      · rintro rfl
        exact ⟨hub, (mem_filter.mp huE).1⟩
    · by_contra hb3
      have hb4 : b.card = 4 := by omega
      have hpos : 0 < deg (quad S) u :=
        card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨hbS, hb4⟩, hub⟩⟩
      omega
  have hKcard : K.card = 3 * E.card := by
    have hx : ∑ b ∈ L3 S, (b ∩ E).card = 3 * E.card := by
      rw [← incident_sum, sum_congr rfl (fun u hu => h3 hu)]
      simp [Nat.mul_comm]
    have hf (b : Block) (hb : b ∈ L3 S) :
        (b ∩ E).card = if (b ∩ E).Nonempty then 1 else 0 := by
      split_ifs with hne
      · obtain ⟨u, hu, heq, _⟩ := hKpoint (mem_filter.mpr ⟨hb, hne⟩)
        have hsub : b ∩ E ⊆ b ∩ U := fun v hv =>
          mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_filter.mp (mem_inter.mp hv).2).1⟩
        have hle := card_le_card hsub
        rw [heq, card_singleton] at hle
        have := card_pos.mpr hne
        omega
      · exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
    rw [sum_congr rfl hf, ← card_filter] at hx
    exact hx
  have hKsub : K ⊆ L3 L :=
    (filter_subset _ _).trans (filter_subset_filter _ (CriticalCore.sub hc))
  have hqsub : quad L ⊆ L3 L := by
    intro b hb
    have ⟨hbL, h4⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hbL, by omega⟩
  have hdis : Disjoint K (quad L) := by
    rw [disjoint_left]
    intro b hb hq
    have h4 := (mem_filter.mp hq).2
    obtain ⟨_, _, _, h3⟩ := hKpoint hb
    omega
  have hlen := card_le_card (union_subset hKsub hqsub)
  rw [card_union_of_disjoint hdis] at hlen
  obtain ⟨q, hqL, hq4⟩ := Frame.has_four h
  have hq : q ∈ quad L := mem_filter.mpr ⟨hqL, hq4⟩
  have hqpos := card_pos.mpr ⟨q, hq⟩
  have hp := (counts h).2.1
  change L.card + 2 * (L3 L).card + 3 * (quad L).card = 66 at hp
  have hSL := card_le_card (CriticalCore.sub hc)
  have h35 := Frame.card_le h
  have hE4 : E.card ≤ 4 := by omega
  have hD2 : D.card + E.card = 6 := (card_sdiff_add_card_eq_card (filter_subset _ _)).trans hU
  have hd9 {v : Fin 12} (hv : v ∈ D) : 9 ≤ deg S v := by
    have hm := mem_sdiff.mp hv
    have hv8 := high_lb hm.1
    have hne : deg S v ≠ 8 := fun he => hm.2 (mem_filter.mpr ⟨hm.1, he⟩)
    omega
  have hDs : 9 * D.card ≤ ∑ v ∈ D, deg S v := by
    calc
      _ = ∑ _v ∈ D, 9 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun _ hv => hd9 hv
  have hEs : ∑ v ∈ E, deg S v = 8 * E.card := by
    calc
      _ = ∑ _v ∈ E, 8 := sum_congr rfl fun _ hv => (mem_filter.mp hv).2
      _ = _ := by simp [Nat.mul_comm]
  have hsplit : (∑ v ∈ D, deg S v) + 8 * E.card = ∑ v ∈ highPoints S, deg S v := by
    rw [← hEs, ← sum_union (disjoint_sdiff_self_left : Disjoint D E),
      sdiff_union_of_subset (show E ⊆ U from filter_subset _ _)]
  have h50 : 50 ≤ ∑ v ∈ highPoints S, deg S v := by omega
  have hEeq : E.card = 4 := by omega
  have hDeg9 (v : Fin 12) (hv : v ∈ D) : deg S v = 9 := by
    have heq := add_sum_erase D (deg S) hv
    have hDcard : (D.erase v).card = 1 := by rw [card_erase_of_mem hv]; omega
    have hlow : 9 ≤ ∑ w ∈ D.erase v, deg S w := by
      calc
        9 = ∑ _w ∈ D.erase v, 9 := by simp [hDcard]
        _ ≤ _ := sum_le_sum fun _ hw => hd9 (mem_of_mem_erase hw)
    have := hd9 hv
    omega
  obtain ⟨hEq, hL35, hoccup⟩ := full_of_high_sum h hc hbound h50
  let J := L3 L \ K
  have hq1 : (quad L).card = 1 := by omega
  have hJcard : J.card = 2 := by
    have he := card_sdiff_add_card_eq_card hKsub
    change J.card + K.card = (L3 L).card at he
    omega
  have hqJ : q ∈ J :=
    mem_sdiff.mpr ⟨hqsub hq, fun hqK => (disjoint_left.mp hdis) hqK hq⟩
  have htExists : 0 < (J.erase q).card := by rw [card_erase_of_mem hqJ, hJcard]; decide
  obtain ⟨t, ht⟩ := card_pos.mp htExists
  obtain ⟨htq, htJ⟩ := mem_erase.mp ht
  have hJpair : J = {q, t} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hqJ (singleton_subset_iff.mpr htJ)
    · rw [card_pair htq.symm, hJcard]
  have hqonly : quad L = {q} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hq) (by simp [hq1])
  have hstar (v : Fin 12) (hv : v ∈ D) : inc (L3 L) v ⊆ J := by
    intro b hb
    obtain ⟨hbL, hvb⟩ := mem_filter.mp hb
    refine mem_sdiff.mpr ⟨hbL, fun hbK => ?_⟩
    obtain ⟨u, huE, heq, _⟩ := hKpoint hbK
    have hvm : v ∈ ({u} : Block) := heq ▸ mem_inter.mpr ⟨hvb, (mem_sdiff.mp hv).1⟩
    obtain rfl := mem_singleton.mp hvm
    exact (mem_sdiff.mp hv).2 huE
  have hnod (v : Fin 12) (hv : v ∈ D) : v ∉ t := by
    have h9 : deg L v = 9 := hEq ▸ hDeg9 v hv
    have hlocal := local_weight h (Subset.rfl : L ⊆ L) v
    have h11 : ∑ b ∈ inc L v, (b.card - 1) = 11 :=
      sum_inc_card_sub_one_eq_11 (IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)) v
    rw [h11, h9] at hlocal
    have hqv : v ∈ q := by
      by_contra hvq
      have hstarq : inc (quad L) v = ∅ := by simp [inc, hqonly, hvq]
      have hz : deg (quad L) v = 0 := by simp [deg, hstarq]
      have hsub : inc (L3 L) v ⊆ {t} := by
        intro b hb
        have hm := hstar v hv hb
        rw [hJpair, mem_insert] at hm
        rcases hm with rfl | ht'
        · exact (hvq (mem_filter.mp hb).2).elim
        · exact ht'
      have hle := card_le_card hsub
      rw [card_singleton, ← deg] at hle
      omega
    intro hvt
    have htwo : ({q, t} : Space) ⊆ inc (L3 L) v := by
      intro b hb
      rcases mem_insert.mp hb with rfl | hb'
      · exact mem_filter.mpr ⟨hqsub hq, hqv⟩
      · obtain rfl := mem_singleton.mp hb'
        exact mem_filter.mpr ⟨(mem_sdiff.mp htJ).1, hvt⟩
    have hle := card_le_card htwo
    rw [card_pair htq.symm, ← deg] at hle
    have hpos : 0 < deg (quad L) v := card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, hqv⟩⟩
    omega
  have htS : t ∈ S := hEq.symm ▸ (mem_filter.mp (mem_sdiff.mp htJ).1).1
  obtain ⟨v, hvt⟩ := card_pos.mp (show 0 < (t ∩ U).card from (hoccup t htS).1)
  obtain ⟨hvt, hvU⟩ := mem_inter.mp hvt
  by_cases hvE : v ∈ E
  · have htK : t ∈ K := mem_filter.mpr ⟨mem_filter.mpr ⟨htS, (mem_filter.mp (mem_sdiff.mp htJ).1).2⟩,
      ⟨v, mem_inter.mpr ⟨hvt, hvE⟩⟩⟩
    exact (mem_sdiff.mp htJ).2 htK
  · exact hnod v (mem_sdiff.mpr ⟨hvU, hvE⟩) hvt

theorem six_point_pair_restriction {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hU : (highPoints S).card = 6) (h33 : 33 ≤ S.card)
    (hbound : 2 * (∑ v ∈ highPoints S, deg S v) +
      (S.filter fun b => (b ∩ highPoints S).card = 0 ∨ 3 ≤ (b ∩ highPoints S).card).card ≤
      2 * S.card + 30) :
    (77 ≤ volume S) ∧
    (∃ u v : Fin 12, u ≠ v ∧ ({u, v} : Block) ∈ S ∧ deg S u = 8 ∧ deg S v = 7) ∨
    (S = L ∧ L.card = 35 ∧
      ((L.filter fun b => b.card = 4).card = 1 ∨ (L.filter fun b => b.card = 4).card = 3) ∧
      ∃ u v : Fin 12, u ≠ v ∧ ({u, v} : Block) ∈ S ∧ deg S u = 8 ∧ deg S v = 6) := by
  obtain ⟨u, v, hu, hv, huv, he⟩ := some_eight_pair_leaves_high h hc hU h33 hbound
  have hnot8 : ¬ 8 ≤ deg S v := fun h8 => hv (mem_filter.mpr ⟨mem_univ _, h8⟩)
  have hk := E19H4H1Kempe.kempe_rule1_fin12 L S (Frame.size h) (Frame.linear h)
    (Frame.cover h) (CriticalCore.sub hc) (CriticalCore.uncolorable hc)
    (CriticalCore.erase_colorable hc) huv he
  have h14 := hk.1
  change 14 ≤ deg S u + deg S v at h14
  rcases (show deg S v = 6 ∨ deg S v = 7 by omega) with h6 | h7
  · obtain ⟨hEq, h35, hq⟩ := full_of_pair_eight_six h hc huv he hu h6
    exact Or.inr ⟨hEq, h35, hq, u, v, huv, he, hu, h6⟩
  · have hv77 := hk.2.2.2.1
    change (13 - deg S u) * (13 - deg S v + 1) +
      (13 - deg S v) * (13 - deg S u + 1) + 4 * (deg S u + deg S v - 14) ≤
        volume S - 2 at hv77
    rw [hu, h7] at hv77
    exact Or.inl ⟨by omega, u, v, huv, he, hu, h7⟩

private lemma outside_degree_le {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {v : Fin 12} (hv : v ∉ highPoints S)
    (hpos : ∀ b ∈ inc S v, (b ∩ highPoints S).Nonempty) :
    deg S v ≤ (highPoints S).card := by
  classical
  let U := highPoints S
  let f (b : Block) : Fin 12 :=
    if hb : b ∈ inc S v then (hpos b hb).choose else v
  have hmem (b : Block) (hb : b ∈ inc S v) : f b ∈ b ∩ U := by
    rw [show f b = (hpos b hb).choose from dif_pos hb]
    exact (hpos b hb).choose_spec
  have hInj : Set.InjOn f (inc S v : Set Block) := by
    intro a ha b hb he
    have ha' := mem_filter.mp (mem_coe.mp ha)
    have hb' := mem_filter.mp (mem_coe.mp hb)
    have hfa := mem_inter.mp (hmem a (mem_coe.mp ha))
    have hfb := mem_inter.mp (hmem b (mem_coe.mp hb))
    have hne : v ≠ f a := fun hvf => hv (hvf.symm ▸ hfa.2)
    exact pair_unique h (CriticalCore.sub hc ha'.1) (CriticalCore.sub hc hb'.1)
      hne ha'.2 hfa.1 hb'.2 (he.symm ▸ hfb.1)
  have hsub : (inc S v).image f ⊆ U := by
    intro w hw
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hw
    exact (mem_inter.mp (hmem b hb)).2
  rw [show deg S v = (inc S v).card from rfl, ← card_image_of_injOn hInj]
  exact card_le_card hsub

theorem degree_seven_has_low_block {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hU : (highPoints S).card = 6) {v : Fin 12} (hv : deg S v = 7) :
    ∃ b ∈ S, v ∈ b ∧ (b ∩ highPoints S).card = 0 := by
  by_contra hn
  have hvU : v ∉ highPoints S := fun hm => by have := high_lb hm; omega
  have hlow := outside_degree_le h hc hvU (fun b hb => by
    by_contra h
    exact hn ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2,
      card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)⟩)
  omega

theorem six_point_small_core {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hU : (highPoints S).card = 6) (h33 : 33 ≤ S.card)
    (hbound : 2 * (∑ v ∈ highPoints S, deg S v) +
      (S.filter fun b => (b ∩ highPoints S).card = 0 ∨ 3 ≤ (b ∩ highPoints S).card).card ≤
      2 * S.card + 30)
    (hsmall : S.card ≤ 34) :
    S.card = 34 ∧ ∀ v ∈ highPoints S, deg S v = 8 := by
  have hcase := six_point_pair_restriction h hc hU h33 hbound
  have hbad : 0 < (S.filter fun b => (b ∩ highPoints S).card = 0 ∨
      3 ≤ (b ∩ highPoints S).card).card := by
    rcases hcase with ⟨_, _, v, _, _, _, hv⟩ | ⟨hEq, h35, _⟩
    · obtain ⟨b, hb, _, heq⟩ := degree_seven_has_low_block h hc hU hv
      exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, Or.inl heq⟩⟩
    · rw [hEq] at hsmall
      omega
  let U := highPoints S
  have hhi : 48 ≤ ∑ v ∈ U, deg S v := by
    have hl := high_card_mul (S := S) (U := U) (Subset.rfl)
    rw [hU] at hl
    exact hl
  change 2 * (∑ v ∈ U, deg S v) +
    (S.filter fun b => (b ∩ U).card = 0 ∨ 3 ≤ (b ∩ U).card).card ≤ 2 * S.card + 30 at hbound
  change 0 < (S.filter fun b => (b ∩ U).card = 0 ∨ 3 ≤ (b ∩ U).card).card at hbad
  refine ⟨by omega, fun v hv => ?_⟩
  have hE := hU
  change U.card = 6 at hE
  have hR : 40 ≤ ∑ w ∈ U.erase v, deg S w := by
    have hr := high_card_mul (S := S) (U := U.erase v) (erase_subset v U)
    rw [card_erase_of_mem hv, hE] at hr
    exact hr
  have hv8 := high_lb hv
  have hr := add_sum_erase U (deg S) hv
  omega

theorem six_point_charge {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hU : (highPoints S).card = 6) :
    (∑ v ∈ highPoints S, deg S v) +
      (S.filter fun b => (b ∩ highPoints S).card = 0 ∨
        3 ≤ (b ∩ highPoints S).card).card ≤ S.card + 15 := by
  let U := highPoints S
  have hi := sum_pairs_in_subset
    (fun a ha b hb hab => Frame.linear h a (CriticalCore.sub hc ha) b (CriticalCore.sub hc hb) hab) U
  have hpoint (b : Block) (hb : b ∈ S) :
      2 * (b ∩ U).card + 2 * (if (b ∩ U).card = 0 ∨ 3 ≤ (b ∩ U).card then 1 else 0) ≤
        2 + (b ∩ U).card * ((b ∩ U).card - 1) := by
    have hle := (card_le_card (show b ∩ U ⊆ b from inter_subset_left)).trans
      (Frame.size_le h b (CriticalCore.sub hc hb))
    interval_cases (b ∩ U).card <;> decide
  have hsum := sum_le_sum hpoint
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const, smul_eq_mul] at hsum
  rw [← incident_sum] at hsum
  change U.card = 6 at hU
  change (∑ v ∈ U, deg S v) +
    (S.filter fun b => (b ∩ U).card = 0 ∨ 3 ≤ (b ∩ U).card).card ≤ S.card + 15
  rw [hU] at hi
  omega

theorem six_point_low_block {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hU : (highPoints S).card = 6) (h34 : S.card = 34)
    (h7 : ∃ v : Fin 12, deg S v = 7) :
    ∃ t ∈ S, (t ∩ highPoints S).card = 0 ∧
      (∀ b ∈ S, b ≠ t →
        1 ≤ (b ∩ highPoints S).card ∧ (b ∩ highPoints S).card ≤ 2) ∧
      (∀ v : Fin 12, deg S v = 7 → v ∈ t) := by
  let U := highPoints S
  let F := S.filter fun b => (b ∩ U).card = 0 ∨ 3 ≤ (b ∩ U).card
  have hh := high_card_mul (S := S) (U := U) (Subset.rfl)
  rw [hU] at hh
  have hc' := six_point_charge h hc hU
  change (∑ v ∈ U, deg S v) + F.card ≤ S.card + 15 at hc'
  obtain ⟨v, hv⟩ := h7
  obtain ⟨t, ht, _, ht0⟩ := degree_seven_has_low_block h hc hU hv
  have htF : t ∈ F := mem_filter.mpr ⟨ht, Or.inl ht0⟩
  have hF : F = {t} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr htF) (by rw [card_singleton]; omega)
  refine ⟨t, ht, ht0, ?_, ?_⟩
  · intro b hb hbt
    by_contra hn
    change ¬ (1 ≤ (b ∩ U).card ∧ (b ∩ U).card ≤ 2) at hn
    have hm : b ∈ F := mem_filter.mpr ⟨hb, by omega⟩
    rw [hF, mem_singleton] at hm
    exact hbt hm
  · intro w hw
    obtain ⟨b, hb, hwb, hb0⟩ := degree_seven_has_low_block h hc hU hw
    have hm : b ∈ F := mem_filter.mpr ⟨hb, Or.inl hb0⟩
    rw [hF, mem_singleton] at hm
    exact hm ▸ hwb

private lemma incident_unique_high {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {t : Block} (ht : t ∈ S) (_ht0 : (t ∩ highPoints S).card = 0)
    (hother : ∀ b ∈ S, b ≠ t → 1 ≤ (b ∩ highPoints S).card ∧ (b ∩ highPoints S).card ≤ 2)
    (hU : (highPoints S).card = 6)
    {v : Fin 12} (hv : deg S v = 7) (hvt : v ∈ t) :
    ∀ b ∈ inc S v, b ≠ t → (b ∩ highPoints S).card = 1 := by
  classical
  let F := (inc S v).erase t
  let U := highPoints S
  have hcard : F.card = 6 := by
    have htinc : t ∈ inc S v := mem_filter.mpr ⟨ht, hvt⟩
    change ((inc S v).erase t).card = 6
    rw [card_erase_of_mem htinc]
    change deg S v - 1 = 6
    omega
  have hvU : v ∉ U := fun h => by have := high_lb h; omega
  have hdis : (F : Set Block).PairwiseDisjoint (fun b => b ∩ U) := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro w hwa hwb
    have ha' := mem_filter.mp (mem_of_mem_erase (mem_coe.mp ha))
    have hb' := mem_filter.mp (mem_of_mem_erase (mem_coe.mp hb))
    have hwv : w ≠ v := fun e => hvU (e ▸ (mem_inter.mp hwa).2)
    exact hab (pair_unique h (CriticalCore.sub hc ha'.1) (CriticalCore.sub hc hb'.1)
      hwv (mem_inter.mp hwa).1 ha'.2 (mem_inter.mp hwb).1 hb'.2)
  have hle : ∑ b ∈ F, (b ∩ U).card ≤ 6 := by
    rw [← card_biUnion hdis, ← hU]
    refine card_le_card fun w hw => ?_
    obtain ⟨b, _, hw⟩ := mem_biUnion.mp hw
    exact (mem_inter.mp hw).2
  have hp (b : Block) (hb : b ∈ F) : 1 ≤ (b ∩ U).card := by
    obtain ⟨hbne, hbinc⟩ := mem_erase.mp hb
    exact (hother b (mem_filter.mp hbinc).1 hbne).1
  intro b hb hbt
  have hbF : b ∈ F := mem_erase.mpr ⟨hbt, hb⟩
  have hlower : (F.erase b).card ≤ ∑ a ∈ F.erase b, (a ∩ U).card := by
    calc
      _ = ∑ _a ∈ F.erase b, 1 := by simp
      _ ≤ _ := sum_le_sum fun _ ha => hp _ (mem_of_mem_erase ha)
  rw [card_erase_of_mem hbF, hcard] at hlower
  have he := add_sum_erase F (fun a => (a ∩ U).card) hbF
  have hbp := hp b hbF
  change (b ∩ U).card = 1
  omega

private lemma low_seven_quad_bound {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {t : Block} (ht : t ∈ S) (ht0 : (t ∩ highPoints S).card = 0)
    (hother : ∀ b ∈ S, b ≠ t → 1 ≤ (b ∩ highPoints S).card ∧ (b ∩ highPoints S).card ≤ 2)
    (hU : (highPoints S).card = 6)
    {v : Fin 12} (hv : deg S v = 7) (hvt : v ∈ t) :
    deg (quad S) v ≤ 1 + (if t.card = 4 then 1 else 0) := by
  classical
  let U := highPoints S
  let W : Block := univ \ U
  let F := (inc (quad S) v).erase t
  have hU6 : U.card = 6 := hU
  have hW : W.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU]
  have htW : t ⊆ W := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, fun hxu => ?_⟩
    have hz := card_eq_zero.mp ht0
    have hpos : x ∈ t ∩ U := mem_inter.mpr ⟨hx, hxu⟩
    rw [hz] at hpos
    exact notMem_empty _ hpos
  have h3 : 3 ≤ t.card := by
    have h2 := Frame.size h t (CriticalCore.sub hc ht)
    by_contra! hlt
    have ht2 : t.card = 2 := by omega
    obtain ⟨w, hwU, hwt⟩ := CriticalCore.vertex_cover hc t (mem_filter.mpr ⟨ht, ht2⟩)
    exact (mem_sdiff.mp (htW hwt)).2 hwU
  have hfive : (W \ t).card ≤ 3 := by
    rw [card_sdiff_of_subset htW, hW]
    omega
  have hp (b : Block) (hb : b ∈ F) : 2 ≤ (b ∩ (W \ t)).card := by
    obtain ⟨hbt, hbinc⟩ := mem_erase.mp hb
    obtain ⟨hbQ, hvb⟩ := mem_filter.mp hbinc
    obtain ⟨hbS, hb4⟩ := mem_filter.mp hbQ
    have hbu := incident_unique_high h hc ht ht0 hother hU hv hvt b (mem_filter.mpr ⟨hbS, hvb⟩) hbt
    have hBW : (b ∩ W).card = 3 := by
      have heq : b ∩ W = b \ U := by ext x; simp [W]
      have hsum := card_inter_add_card_sdiff b U
      rw [heq]
      change (b ∩ U).card = 1 at hbu
      omega
    have hbt' : ((b ∩ W) ∩ t).card ≤ 1 := by
      exact (card_le_card (show (b ∩ W) ∩ t ⊆ b ∩ t from fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩)).trans
        (Frame.linear h b (CriticalCore.sub hc hbS) t (CriticalCore.sub hc ht) hbt)
    have hsum := card_inter_add_card_sdiff (b ∩ W) t
    have heq : b ∩ (W \ t) = (b ∩ W) \ t := by ext x; simp only [mem_inter, mem_sdiff]; tauto
    rw [heq]
    omega
  have hdis : (F : Set Block).PairwiseDisjoint (fun b => b ∩ (W \ t)) := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro w hwa hwb
    have ha' := mem_filter.mp (mem_of_mem_erase (mem_coe.mp ha))
    have hb' := mem_filter.mp (mem_of_mem_erase (mem_coe.mp hb))
    have hwv : w ≠ v := fun he => (mem_sdiff.mp (mem_inter.mp hwa).2).2 (he.symm ▸ hvt)
    exact hab (pair_unique h (CriticalCore.sub hc (mem_filter.mp ha'.1).1)
      (CriticalCore.sub hc (mem_filter.mp hb'.1).1)
      hwv (mem_inter.mp hwa).1 ha'.2 (mem_inter.mp hwb).1 hb'.2)
  have hsum : 2 * F.card ≤ (W \ t).card := by
    calc
      _ = ∑ _b ∈ F, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ b ∈ F, (b ∩ (W \ t)).card := sum_le_sum hp
      _ = ((F.biUnion fun b => b ∩ (W \ t))).card := (card_biUnion hdis).symm
      _ ≤ _ := card_le_card fun w hw => by
        obtain ⟨b, _, hw⟩ := mem_biUnion.mp hw
        exact (mem_inter.mp hw).2
  have hF : F.card ≤ 1 := by omega
  by_cases ht4 : t.card = 4
  · have hm : t ∈ inc (quad S) v := mem_filter.mpr ⟨mem_filter.mpr ⟨ht, ht4⟩, hvt⟩
    rw [show deg (quad S) v = (inc (quad S) v).card from rfl, ← card_erase_add_one hm]
    simp only [ht4, if_true]
    change F.card + 1 ≤ 2
    omega
  · have hm : t ∉ inc (quad S) v := fun hh => ht4 (mem_filter.mp (mem_filter.mp hh).1).2
    simp only [ht4, if_false, add_zero]
    rwa [show deg (quad S) v = (inc (quad S) v).card from rfl, ← erase_eq_of_notMem hm]

private lemma no_full_34 {L : Space} (h : Frame L) (hc : CriticalCore L L)
    (hU : (highPoints L).card = 6) (h34 : L.card = 34)
    (hH : ∀ v ∈ highPoints L, deg L v = 8) (h7 : ∃ v : Fin 12, deg L v = 7) :
    False := by
  classical
  let U := highPoints L
  let W : Block := univ \ U
  let Q := quad L
  let X := L3 L
  let A := W.filter fun v => deg L v = 4
  let C := W.filter fun v => deg L v = 7
  obtain ⟨t, ht, ht0, hother, ht7⟩ := six_point_low_block h hc hU h34 h7
  have hU6 : U.card = 6 := hU
  have hW : W.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU]
  have hqX : Q ⊆ X := by
    intro b hb
    exact mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2; omega⟩
  have hp := (counts h).2.1
  have hvol := (counts h).2.2
  change L.card + 2 * X.card + 3 * Q.card = 66 at hp
  change 2 * volume L + Q.card = 3 * L.card + 66 at hvol
  have hqLX := card_le_card hqX
  obtain ⟨b, hb, hb4⟩ := Frame.has_four h
  have hqp : 0 < Q.card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hb4⟩⟩
  have hqcases : Q.card = 2 ∨ Q.card = 4 ∨ Q.card = 6 := by omega
  have h83 : volume L ≤ 83 := by omega
  have hloc (v : Fin 12) : deg L v + deg X v + deg Q v = 11 := by
    have hw := local_weight h (Subset.rfl : L ⊆ L) v
    have h11 : ∑ b ∈ inc L v, (b.card - 1) = 11 :=
      sum_inc_card_sub_one_eq_11 (IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)) v
    exact hw.symm.trans h11
  have hdeg_le (v : Fin 12) : deg Q v ≤ deg X v := card_le_card (filter_subset_filter _ hqX)
  have hlow_le (v : Fin 12) : 4 ≤ deg L v := by
    have h11 : ∑ b ∈ inc L v, (b.card - 1) = 11 :=
      sum_inc_card_sub_one_eq_11 (IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)) v
    have hm (a : Block) (ha : a ∈ inc L v) : a.card - 1 ≤ 3 := by
      have := Frame.size_le h a (mem_filter.mp ha).1
      omega
    have he := sum_le_sum hm
    rw [h11, sum_const, smul_eq_mul] at he
    change 11 ≤ deg L v * 3 at he
    omega
  have hlows (v : Fin 12) (hv : v ∈ W) :
      (deg L v = 4 ∧ deg Q v = 3) ∨
        (deg L v = 5 ∧ deg Q v = 1) ∨ deg L v = 7 := by
    have hvU := (mem_sdiff.mp hv).2
    have hle : deg L v ≤ 7 := by
      by_contra! hn
      exact hvU (mem_filter.mpr ⟨mem_univ _, hn⟩)
    by_cases hv7 : deg L v = 7
    · exact Or.inr (Or.inr hv7)
    have he0 : deg (E2 L) v = 0 := by
      by_contra! hn
      have hn' : (inc (E2 L) v).card ≠ 0 := hn
      obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero hn')
      obtain ⟨heE, hve⟩ := mem_filter.mp he
      obtain ⟨w, hwU, hwe⟩ := CriticalCore.vertex_cover hc e heE
      have hwv : w ≠ v := fun h => hvU (h ▸ hwU)
      have he2 := (mem_filter.mp heE).2
      have heq : ({w, v} : Block) = e := by
        apply eq_of_subset_of_card_le
        · exact insert_subset hwe (singleton_subset_iff.mpr hve)
        · rw [card_pair hwv, he2]
      have hnbr : v ∈ neighbors L w := mem_filter.mpr ⟨mem_univ _, hwv.symm, heq.symm ▸ heE⟩
      exact hv7 (by
        have hge := (CriticalCore.neighbor_of_eight hc w v hnbr).1 h83 (hH w hwU)
        omega)
    have heq := deg_eq_E2_add_L3 (Frame.size h) v
    change deg L v = deg (E2 L) v + deg X v at heq
    have he := hloc v
    have hlo := hlow_le v
    omega
  have hWsplit : (∑ v ∈ W, deg L v) + A.card = 30 + 2 * C.card := by
    have hp (v : Fin 12) (hv : v ∈ W) :
        deg L v + (if deg L v = 4 then 1 else 0) =
          5 + 2 * (if deg L v = 7 then 1 else 0) := by
      rcases hlows v hv with ⟨h4, _⟩ | ⟨h5, _⟩ | h7 <;> simp [*]
    have he := sum_congr rfl hp
    simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const, smul_eq_mul, hW] at he
    exact he
  have hWvol : (∑ v ∈ W, deg L v) + 48 = volume L := by
    have hs : ∑ v ∈ U, deg L v = 48 := by
      calc
        _ = ∑ _v ∈ U, 8 := sum_congr rfl hH
        _ = _ := by simp [hU6]
    rw [← hs, add_comm, ← sum_union disjoint_sdiff,
      union_sdiff_of_subset (subset_univ U), incident_sum]
    simp [volume]
  have hAQ (v : Fin 12) (hv : v ∈ A) : deg Q v = 3 := by
    obtain ⟨hvW, hv4⟩ := mem_filter.mp hv
    rcases hlows v hvW with ⟨_, h⟩ | ⟨_, _⟩ | h <;> omega
  have hAone (hq : Q.card ≤ 4) : A.card ≤ 1 := by
    by_contra! hn
    obtain ⟨u, v, hu, hv, huv⟩ := one_lt_card_iff.mp hn
    let F := inc Q u
    let G := inc Q v
    have hu3 := hAQ u hu
    have hv3 := hAQ v hv
    have hsum : (F ∪ G).card + (F ∩ G).card = 6 := by
      rw [card_union_add_card_inter]
      change deg Q u + deg Q v = 6
      omega
    have hle : (F ∪ G).card ≤ Q.card := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have hi : (F ∩ G).card ≤ 1 := by
      by_contra! hn
      obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.mp hn
      have ha1 := mem_filter.mp (mem_inter.mp ha).1
      have ha2 := mem_filter.mp (mem_inter.mp ha).2
      have hb1 := mem_filter.mp (mem_inter.mp hb).1
      have hb2 := mem_filter.mp (mem_inter.mp hb).2
      exact hab (pair_unique h (mem_filter.mp ha1.1).1 (mem_filter.mp hb1.1).1 huv
        ha1.2 ha2.2 hb1.2 hb2.2)
    have := hAQ u hu
    have := hAQ v hv
    omega
  have hAempty (hq : Q.card = 2) : A.card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hl : deg Q v ≤ Q.card := card_le_card (filter_subset _ _)
    have := hAQ v hv
    omega
  have hqlo :
      2 * Q.card + (if t.card = 4 then 2 else 0) ≤ ∑ v ∈ W, deg Q v := by
    rw [incident_sum]
    have hbL (b : Block) (hb : b ∈ Q) : b ∈ L := (mem_filter.mp hb).1
    have hp (b : Block) (hb : b ∈ Q) :
        2 + (if b = t then 2 else 0) ≤ (b ∩ W).card := by
      have hsum := card_inter_add_card_sdiff b U
      have h4 := (mem_filter.mp hb).2
      have heq : b ∩ W = b \ U := by ext v; simp [W]
      rw [heq]
      by_cases hbt : b = t
      · subst b
        simp only [if_true]
        change (t ∩ U).card = 0 at ht0
        omega
      · simp only [hbt, if_false, add_zero]
        have hhi := (hother b (hbL b hb) hbt).2
        change (b ∩ U).card ≤ 2 at hhi
        omega
    have hsum := sum_le_sum hp
    simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq', mul_comm] at hsum
    have htQ : t ∈ Q ↔ t.card = 4 := by simp [Q, quad, ht]
    simpa only [htQ] using hsum
  have hqhi :
      2 * (∑ v ∈ U, deg Q v) ≤ 18 := by
    have hl := sum_le_sum fun v (_ : v ∈ U) => hdeg_le v
    have hs : ∑ v ∈ U, (deg X v + deg Q v) = 18 := by
      calc
        _ = ∑ _v ∈ U, 3 := sum_congr rfl fun v hv => by
          have := hloc v
          have := hH v hv
          omega
        _ = _ := by simp [hU6]
    rw [sum_add_distrib] at hs
    omega
  have hqt :
      (∑ v ∈ U, deg Q v) + (∑ v ∈ W, deg Q v) = 4 * Q.card := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ U), incident_sum]
    simp only [inter_univ]
    calc
      _ = ∑ _b ∈ Q, 4 := sum_congr rfl fun _ hb => (mem_filter.mp hb).2
      _ = _ := by simp [Nat.mul_comm]
  have hqlo_hi : (∑ v ∈ W, deg Q v) + 9 ≥ 4 * Q.card := by omega
  have hqmax :
      (∑ v ∈ W, deg Q v) ≤
        6 + 2 * A.card + (if t.card = 4 then 1 else 0) * C.card := by
    have hpoint (v : Fin 12) (hv : v ∈ W) :
        deg Q v ≤ 1 + 2 * (if deg L v = 4 then 1 else 0) +
          (if t.card = 4 then 1 else 0) * (if deg L v = 7 then 1 else 0) := by
      rcases hlows v hv with ⟨h4, h⟩ | ⟨h5, h⟩ | hv7
      · simp [h4, h]
      · simp [h5, h]
      · have hle := low_seven_quad_bound h hc ht ht0 hother hU hv7 (ht7 v hv7)
        simpa [hv7] using hle
    have he := sum_le_sum hpoint
    simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const, smul_eq_mul,
      mul_one, hW] at he
    exact he
  have hAC : A.card + C.card ≤ 6 := by
    have hd : Disjoint A C := by
      rw [disjoint_left]
      intro v ha hc
      have h4 := (mem_filter.mp ha).2
      have h7 := (mem_filter.mp hc).2
      omega
    have hl : (A ∪ C).card ≤ W.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint hd, hW] at hl
    exact hl
  rcases hqcases with hq | hq | hq
  · have := hAempty hq
    omega
  · have hA := hAone (by omega)
    have hc2 : C.card = 2 := by omega
    have ha0 : A.card = 0 := by omega
    by_cases ht4 : t.card = 4 <;> simp [ht4, hc2, ha0] at hqlo hqmax <;> omega
  · by_cases ht4 : t.card = 4
    · have htri : (X \ Q).Nonempty := by
        apply card_pos.mp
        rw [card_sdiff_of_subset hqX]
        omega
      obtain ⟨b, hb⟩ := htri
      obtain ⟨hbX, hbQ⟩ := mem_sdiff.mp hb
      have hbt : b ≠ t := fun he => hbQ (he.symm ▸ mem_filter.mpr ⟨ht, ht4⟩)
      have hbp := (hother b (mem_filter.mp hbX).1 hbt).1
      have hgt : (∑ v ∈ U, deg Q v) < ∑ v ∈ U, deg X v := by
        rw [incident_sum, incident_sum]
        have hsub : Q ⊆ X.erase b :=
          fun a ha => mem_erase.mpr ⟨fun he => hbQ (he ▸ ha), hqX ha⟩
        have hle := sum_le_sum_of_subset_of_nonneg (f := fun a => (a ∩ U).card)
          hsub fun _ _ _ => Nat.zero_le _
        have hs := add_sum_erase X (fun a => (a ∩ U).card) hbX
        change 1 ≤ (b ∩ U).card at hbp
        omega
      have hsum : (∑ v ∈ U, deg Q v) + (∑ v ∈ U, deg X v) = 18 := by
        rw [← sum_add_distrib]
        calc
          _ = ∑ _v ∈ U, 3 := sum_congr rfl fun v hv => by
            have := hloc v
            have := hH v hv
            omega
          _ = _ := by simp [hU6]
      simp [ht4] at hqmax
      omega
    · simp [ht4] at hqmax
      omega

theorem six_point_frame_35 {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hU : (highPoints S).card = 6) (h33 : 33 ≤ S.card)
    (hbound : 2 * (∑ v ∈ highPoints S, deg S v) +
      (S.filter fun b => (b ∩ highPoints S).card = 0 ∨ 3 ≤ (b ∩ highPoints S).card).card ≤
      2 * S.card + 30) :
    L.card = 35 ∧ (S.card = 34 ∨ S = L) := by
  have hl := Frame.card_le h
  have hs := card_le_card (CriticalCore.sub hc)
  by_cases hsmall : S.card ≤ 34
  · obtain ⟨h34, h8⟩ := six_point_small_core h hc hU h33 hbound hsmall
    have h7 : ∃ v : Fin 12, deg S v = 7 := by
      rcases six_point_pair_restriction h hc hU h33 hbound with ⟨_, _, v, _, _, _, hv⟩ | ⟨heq, h35, _⟩
      · exact ⟨v, hv⟩
      · rw [heq] at hsmall
        omega
    have hn : L.card ≠ 34 := by
      intro h34L
      have heq : S = L := eq_of_subset_of_card_le (CriticalCore.sub hc) (by omega)
      subst S
      exact no_full_34 h hc hU h34L h8 h7
    exact ⟨by omega, Or.inl h34⟩
  · exact ⟨by omega, Or.inr (eq_of_subset_of_card_le (CriticalCore.sub hc) (by omega))⟩

theorem eight_six_in_one_quad_all_eight {L : Space} (h : Frame L) (hc : CriticalCore L L)
    (hU : (highPoints L).card = 6) (h35 : L.card = 35)
    (hQ : (quad L).card = 1) (hH : ∀ v ∈ highPoints L, deg L v = 8) :
    ∃ u v : Fin 12, u ≠ v ∧ ({u, v} : Block) ∈ L ∧ deg L u = 8 ∧ deg L v = 6 := by
  classical
  by_contra hn
  let U := highPoints L
  let W : Block := univ \ U
  let C := W.filter fun v => deg L v = 7
  have hU6 : U.card = 6 := hU
  have hW : W.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU6]
  have hvol := (counts h).2.2
  change 2 * volume L + (quad L).card = 3 * L.card + 66 at hvol
  have h85 : volume L = 85 := by omega
  have hLlow (v : Fin 12) (hv : v ∈ W) : deg L v = 5 ∨ deg L v = 7 := by
    have hvU := (mem_sdiff.mp hv).2
    by_cases hv7 : deg L v = 7
    · exact Or.inr hv7
    have hv6 : deg L v ≤ 6 := by
      by_contra! hl
      by_cases h8 : 8 ≤ deg L v
      · exact hvU (mem_filter.mpr ⟨mem_univ _, h8⟩)
      · omega
    have hz : deg (E2 L) v = 0 := by
      by_contra hnon
      have hpos : 0 < (inc (E2 L) v).card := Nat.pos_of_ne_zero hnon
      obtain ⟨e, he⟩ := card_pos.mp hpos
      obtain ⟨he2, hve⟩ := mem_filter.mp he
      obtain ⟨u, huU, hue⟩ := CriticalCore.vertex_cover hc e he2
      have huv : u ≠ v := fun heq => hvU (heq ▸ huU)
      have heq : ({u, v} : Block) = e :=
        eq_of_subset_of_card_le (insert_subset hue (singleton_subset_iff.mpr hve))
          (by rw [card_pair huv, (mem_filter.mp he2).2])
      have heL : ({u, v} : Block) ∈ L := heq.symm ▸ (mem_filter.mp he2).1
      have hu8 := hH u huU
      have h14 := (E19H4H1Kempe.kempe_rule1_fin12 L L (Frame.size h) (Frame.linear h)
        (Frame.cover h) (CriticalCore.sub hc) (CriticalCore.uncolorable hc)
        (CriticalCore.erase_colorable hc) huv heL).1
      change 14 ≤ deg L u + deg L v at h14
      exact hn ⟨u, v, huv, heL, hu8, by omega⟩
    have hloc := local_weight h (Subset.rfl : L ⊆ L) v
    have h11 : ∑ b ∈ inc L v, (b.card - 1) = 11 :=
      sum_inc_card_sub_one_eq_11 (IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)) v
    rw [h11] at hloc
    have hs := deg_eq_E2_add_L3 (Frame.size h) v
    have hl : deg (quad L) v ≤ (quad L).card := card_le_card (filter_subset _ _)
    exact Or.inl (by omega)
  have hWsum : ∑ v ∈ W, deg L v = 30 + 2 * C.card := by
    have hpoint (v : Fin 12) (hv : v ∈ W) :
        deg L v = 5 + 2 * (if deg L v = 7 then 1 else 0) := by
      rcases hLlow v hv with h | h <;> simp [h]
    have he := sum_congr rfl hpoint
    simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const, smul_eq_mul,
      hW] at he
    exact he
  have hUsum : ∑ v ∈ U, deg L v = 48 := by
    calc
      _ = ∑ _v ∈ U, 8 := sum_congr rfl hH
      _ = _ := by simp [hU6]
  have hsum : (∑ v ∈ U, deg L v) + (∑ v ∈ W, deg L v) = volume L := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ U), incident_sum]
    simp [volume]
  omega

end E19SixPoint

namespace E19SixTight

private def free (M : Space) (c : Block → Fin 12) (u : Fin 12) : Finset (Fin 12) :=
  univ.filter fun i => ∀ b ∈ M, u ∈ b → c b ≠ i

private def fiber (M : Space) (c : Block → Fin 12) (i : Fin 12) : Space :=
  M.filter fun b => c b = i

private lemma free_count {S : Space} {e : Block} {u : Fin 12} (hu : u ∈ e) (he : e ∈ S)
    {c : Block → Fin 12} (hp : IsProper (S.erase e) c) :
    (free (S.erase e) c u).card + deg S u = 13 := by
  classical
  let M := S.erase e
  let used := (inc M u).image c
  have hused : free M c u = univ \ used := by
    ext i
    simp only [free, used, mem_sdiff, mem_filter, mem_univ, true_and, mem_image, inc]
    push Not
    aesop
  have hinj : Set.InjOn c (inc M u : Set Block) := by
    intro b hb d hd hcd
    by_contra hbd
    change b ≠ d at hbd
    obtain ⟨hbM, hub⟩ := mem_filter.mp (mem_coe.mp hb)
    obtain ⟨hdM, hud⟩ := mem_filter.mp (mem_coe.mp hd)
    exact hp b hbM d hdM hbd ⟨u, mem_inter.mpr ⟨hub, hud⟩⟩ hcd
  have hinc : inc M u = (inc S u).erase e := by
    ext b
    simp only [inc, M, mem_filter, mem_erase]
    tauto
  have hc := card_sdiff_add_card_eq_card (subset_univ used)
  rw [← hused, show used.card = (inc M u).card from card_image_of_injOn hinj, hinc,
    card_univ, Fintype.card_fin] at hc
  have he' : e ∈ inc S u := mem_filter.mpr ⟨he, hu⟩
  have ha := card_erase_add_one he'
  change (free M c u).card + deg S u = 13
  change _ + 1 = deg S u at ha
  omega

private lemma load_control {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {u v : Fin 12} (huv : u ≠ v) (he : ({u, v} : Block) ∈ S)
    {c : Block → Fin 12} (hp : IsProper (S.erase {u, v}) c)
    {i : Fin 12} (hi : i ∈ free (S.erase {u, v}) c u)
    (hn : (free (S.erase {u, v}) c v).Nonempty) :
    let M := S.erase ({u, v} : Block)
    let B := free M c v
    let C := (fiber M c i).biUnion id
    B.card + 1 ≤ volume (fiber M c i) ∧
      (volume (fiber M c i) = B.card + 1 →
        ∀ X ∈ M, u ∈ X → (X ∩ C).card ≤ 1) := by
  classical
  let M := S.erase ({u, v} : Block)
  let B := free M c v
  let C := (fiber M c i).biUnion id
  have heM : ({u, v} : Block) ∉ M := notMem_erase _ _
  have hnot : ¬ Colorable (insert ({u, v} : Block) M) := by
    rw [show insert ({u, v} : Block) M = S from insert_erase he]
    exact CriticalCore.uncolorable hc
  have hhit (j : Fin 12) (hj : j ∈ B) :=
    kempe_color_hits_partner_12 huv heM hnot hp (mem_filter.mp hi).2 (mem_filter.mp hj).2
  obtain ⟨j, hj⟩ := hn
  obtain ⟨_, _, _, _, _, Y, hYM, hiY, hvY, _⟩ := hhit j hj
  have hvC : v ∈ C := mem_biUnion.mpr ⟨Y, mem_filter.mpr ⟨hYM, hiY⟩, hvY⟩
  have hchoose (j : Fin 12) (hj : j ∈ B) :
      ∃ z ∈ C.erase v, ∃ b ∈ M, c b = j ∧ u ∈ b ∧ z ∈ b.erase u := by
    obtain ⟨_, X, hXM, hcX, huX, _, _, _, _, z, hzX, Z, hZM, hcZ, hzZ⟩ := hhit j hj
    have hzv : z ≠ v := by
      intro heq
      have hvX := heq ▸ mem_of_mem_erase hzX
      have hsub : ({u, v} : Block) ⊆ X ∩ ({u, v} : Block) := by
        intro w hw
        refine mem_inter.mpr ⟨?_, hw⟩
        rcases mem_insert.mp hw with rfl | h'
        · exact huX
        · obtain rfl := mem_singleton.mp h'
          exact hvX
      have h2 := card_le_card hsub
      rw [card_pair huv] at h2
      have hle := Frame.linear h X (CriticalCore.sub hc (mem_of_mem_erase hXM)) _
        (CriticalCore.sub hc he) (mem_erase.mp hXM).1
      omega
    exact ⟨z, mem_erase.mpr ⟨hzv, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZM, hcZ⟩, hzZ⟩⟩,
      X, hXM, hcX, huX, hzX⟩
  let f (j : Fin 12) : Fin 12 := if hj : j ∈ B then (hchoose j hj).choose else v
  have hspec (j : Fin 12) (hj : j ∈ B) :
      f j ∈ C.erase v ∧ ∃ b ∈ M, c b = j ∧ u ∈ b ∧ f j ∈ b.erase u := by
    rw [show f j = (hchoose j hj).choose from dif_pos hj]
    exact (hchoose j hj).choose_spec
  have hinj : Set.InjOn f (B : Set (Fin 12)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    obtain ⟨_, b, hb, hc₁, hub, hfb⟩ := hspec j₁ (mem_coe.mp hj₁)
    obtain ⟨_, d, hd, hc₂, hud, hfd⟩ := hspec j₂ (mem_coe.mp hj₂)
    by_cases hbd : b = d
    · exact hc₁.symm.trans (hbd ▸ hc₂)
    · have hne := (mem_erase.mp hfb).1
      have hsub : ({f j₁, u} : Block) ⊆ b ∩ d := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_inter.mpr ⟨mem_of_mem_erase hfb, heq ▸ mem_of_mem_erase hfd⟩
        · obtain rfl := mem_singleton.mp hw
          exact mem_inter.mpr ⟨hub, hud⟩
      have h2 := card_le_card hsub
      rw [card_pair hne] at h2
      have := Frame.linear h b (CriticalCore.sub hc (mem_of_mem_erase hb)) d
        (CriticalCore.sub hc (mem_of_mem_erase hd)) hbd
      omega
  have hle : B.card ≤ (C.erase v).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card (image_subset_iff.mpr fun j hj => (hspec j hj).1)
  have hadd := card_erase_add_one hvC
  have hC : C.card ≤ volume (fiber M c i) := card_biUnion_le
  change B.card + 1 ≤ volume (fiber M c i) ∧ _
  refine ⟨by omega, fun hvol X hXM huX => ?_⟩
  change volume (fiber M c i) = B.card + 1 at hvol
  have hf : B.image f = C.erase v :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun j hj => (hspec j hj).1) (by
      rw [card_image_of_injOn hinj]
      omega)
  have hwitness (w : Fin 12) (hw : w ∈ X ∩ C) : f (c X) = w := by
    obtain ⟨hwX, hwC⟩ := mem_inter.mp hw
    have hvX : v ∉ X := by
      intro hvX
      apply (mem_erase.mp hXM).1
      exact E19SixPoint.pair_unique h (CriticalCore.sub hc (mem_of_mem_erase hXM))
        (CriticalCore.sub hc he) huv huX hvX (mem_insert_self _ _)
        (mem_insert_of_mem (mem_singleton_self _))
    have hwE : w ∈ C.erase v := mem_erase.mpr ⟨fun e => hvX (e ▸ hwX), hwC⟩
    rw [← hf] at hwE
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hwE
    obtain ⟨_, D, hDM, hcD, huD, hwD⟩ := hspec j hj
    have hXD := E19SixPoint.pair_unique h (CriticalCore.sub hc (mem_of_mem_erase hXM))
      (CriticalCore.sub hc (mem_of_mem_erase hDM)) (mem_erase.mp hwD).1.symm
      huX hwX huD (mem_of_mem_erase hwD)
    rw [hXD, hcD]
  exact card_le_one.mpr fun a ha b hb => (hwitness a ha).symm.trans (hwitness b hb)

theorem tight_loads {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {u v : Fin 12} (huv : u ≠ v) (he : ({u, v} : Block) ∈ S)
    (hu : deg S u = 8) (hv : deg S v = 6) :
    ∃ c : Block → Fin 12, IsProper (S.erase {u, v}) c ∧
      let A := free (S.erase {u, v}) c u
      let B := free (S.erase {u, v}) c v
      A.card = 5 ∧ B.card = 7 ∧ Disjoint A B ∧
        (∀ i ∈ A, 8 ≤ volume (fiber (S.erase {u, v}) c i)) ∧
        (∀ i ∈ B, 6 ≤ volume (fiber (S.erase {u, v}) c i)) ∧
        (∑ i ∈ A, (volume (fiber (S.erase {u, v}) c i) - 8)) +
          (∑ i ∈ B, (volume (fiber (S.erase {u, v}) c i) - 6)) ≤ 1 := by
  classical
  let M := S.erase ({u, v} : Block)
  obtain ⟨c, hp⟩ := CriticalCore.erase_colorable hc _ he
  change IsProper M c at hp
  let A := free M c u
  let B := free M c v
  have hAc : A.card = 5 := by
    have hf := free_count (mem_insert_self u {v}) he hp
    change A.card + deg S u = 13 at hf
    omega
  have hBc : B.card = 7 := by
    have hf := free_count (mem_insert_of_mem (mem_singleton_self v)) he hp
    change B.card + deg S v = 13 at hf
    omega
  have hAn : A.Nonempty := card_pos.mp (by omega)
  have hBn : B.Nonempty := card_pos.mp (by omega)
  have hnot : ¬ Colorable (insert ({u, v} : Block) M) := by
    rw [show insert ({u, v} : Block) M = S from insert_erase he]
    exact CriticalCore.uncolorable hc
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro i hi hj
    exact (kempe_color_hits_partner_12 huv (notMem_erase _ _) hnot hp
      (mem_filter.mp hi).2 (mem_filter.mp hj).2).1 rfl
  have hAu (i : Fin 12) (hi : i ∈ A) : 8 ≤ volume (fiber M c i) := by
    have hl := (load_control h hc huv he hp hi hBn).1
    change B.card + 1 ≤ volume (fiber M c i) at hl
    omega
  have hBv (i : Fin 12) (hi : i ∈ B) : 6 ≤ volume (fiber M c i) := by
    have hes : ({v, u} : Block) ∈ S := by rwa [pair_comm]
    have hps : IsProper (S.erase {v, u}) c := by rwa [pair_comm]
    have his : i ∈ free (S.erase {v, u}) c v := by rwa [pair_comm]
    have hns : (free (S.erase {v, u}) c u).Nonempty := by rwa [pair_comm]
    have hl := (load_control h hc huv.symm hes hps his hns).1
    rw [pair_comm v u] at hl
    change A.card + 1 ≤ volume (fiber M c i) at hl
    omega
  have hall : A ∪ B = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hAB, hAc, hBc, card_univ, Fintype.card_fin]
  have hFib : volume M = ∑ i : Fin 12, volume (fiber M c i) :=
    (sum_fiberwise_of_maps_to (s := M) (t := univ) (g := c)
      (f := fun b => b.card) (fun _ _ => mem_univ _)).symm
  have hsum := add_sum_erase S (fun b => b.card) he
  rw [card_pair huv] at hsum
  change 2 + volume M = volume S at hsum
  have h85 := CriticalCore.volume_le hc
  have hAeq : (∑ i ∈ A, (volume (fiber M c i) - 8)) + 40 =
      ∑ i ∈ A, volume (fiber M c i) := by
    calc
      _ = (∑ i ∈ A, (volume (fiber M c i) - 8)) + ∑ _i ∈ A, 8 := by simp [hAc]
      _ = _ := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i hi => by
          have := hAu i hi
          omega
  have hBeq : (∑ i ∈ B, (volume (fiber M c i) - 6)) + 42 =
      ∑ i ∈ B, volume (fiber M c i) := by
    calc
      _ = (∑ i ∈ B, (volume (fiber M c i) - 6)) + ∑ _i ∈ B, 6 := by simp [hBc]
      _ = _ := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i hi => by
          have := hBv i hi
          omega
  rw [← hall, sum_union hAB, ← hAeq, ← hBeq] at hFib
  refine ⟨c, hp, hAc, hBc, hAB, hAu, hBv, ?_⟩
  change (∑ i ∈ A, (volume (fiber M c i) - 8)) +
    (∑ i ∈ B, (volume (fiber M c i) - 6)) ≤ 1
  omega

private lemma tight_partner {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    {X Y : Block} {i : Fin 12} (hY : Y ∈ M) (hYi : c Y = i)
    (hXY : (X ∩ Y).Nonempty) (hbound : (X ∩ (fiber M c i).biUnion id).card ≤ 1) :
    ∀ Z ∈ M, c Z = i → (X ∩ Z).Nonempty → Z = Y := by
  intro Z hZ hZi hXZ
  obtain ⟨w, hw⟩ := hXY
  obtain ⟨z, hz⟩ := hXZ
  have hhit (T : Block) (hT : T ∈ M) (hi : c T = i) {a : Fin 12} (ha : a ∈ X ∩ T) :
      a ∈ X ∩ (fiber M c i).biUnion id :=
    mem_inter.mpr ⟨(mem_inter.mp ha).1,
      mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hT, hi⟩, (mem_inter.mp ha).2⟩⟩
  have he := card_le_one.mp hbound w (hhit Y hY hYi hw) z (hhit Z hZ hZi hz)
  by_contra hn
  exact hp Z hZ Y hY hn ⟨z, mem_inter.mpr
    ⟨(mem_inter.mp hz).2, he ▸ (mem_inter.mp hw).2⟩⟩ (hZi.trans hYi.symm)

private lemma swap_tight {L : Space} (h : Frame L) (hc : CriticalCore L L)
    {u v : Fin 12} (huv : u ≠ v) (he : ({u, v} : Block) ∈ L)
    (hv : deg L v = 6)
    {c : Block → Fin 12} {i j : Fin 12} {X Y : Block}
    (hp : IsProper (L.erase {u, v}) c)
    (hi : i ∈ free (L.erase {u, v}) c u) (hj : j ∈ free (L.erase {u, v}) c v)
    (hA : (free (L.erase {u, v}) c u).card = 5)
    (hB : (free (L.erase {u, v}) c v).card = 7)
    (hXi : X ∈ L.erase {u, v}) (hYi : Y ∈ L.erase {u, v})
    (huX : u ∈ X) (hvY : v ∈ Y) (hcX : c X = j) (hcY : c Y = i)
    (hXY : (X ∩ Y).Nonempty)
    (hvolA : volume (fiber (L.erase {u, v}) c i) = 8)
    (hvolB : volume (fiber (L.erase {u, v}) c j) = 6) :
    X.card + 2 ≤ Y.card := by
  let M := L.erase ({u, v} : Block)
  have hne : i ≠ j := fun e => (mem_filter.mp hi).2 X hXi huX (hcX.trans e.symm)
  have hdiff : X ≠ Y := fun e => hne (hcY.symm.trans (e ▸ hcX))
  change (free M c u).card = 5 at hA
  change (free M c v).card = 7 at hB
  change volume (fiber M c i) = 8 at hvolA
  change volume (fiber M c j) = 6 at hvolB
  have hBn : (free M c v).Nonempty := card_pos.mp (by omega)
  have hXb := (load_control h hc huv he hp hi hBn).2 (by
    change volume (fiber M c i) = (free M c v).card + 1
    omega) X hXi huX
  have hes : ({v, u} : Block) ∈ L := by rwa [pair_comm]
  have hps : IsProper (L.erase {v, u}) c := by rwa [pair_comm]
  have hjs : j ∈ free (L.erase {v, u}) c v := by rwa [pair_comm]
  have hAn : (free (L.erase {v, u}) c u).Nonempty := by
    rw [pair_comm]
    exact card_pos.mp (by change 0 < (free M c u).card; omega)
  have hYb := (load_control h hc huv.symm hes hps hjs hAn).2
  rw [pair_comm v u] at hYb
  have hYbound := hYb (by
    change volume (fiber M c j) = (free M c u).card + 1
    omega) Y hYi hvY
  have hXu := tight_partner hp hYi hcY hXY hXb
  have hYv := tight_partner hp hXi hcX (by rwa [inter_comm]) hYbound
  let d (Z : Block) := if Z = X then i else if Z = Y then j else c Z
  have hdX : d X = i := if_pos rfl
  have hdY : d Y = j := by simp [d, hdiff.symm]
  have hdother (Z : Block) (hx : Z ≠ X) (hy : Z ≠ Y) : d Z = c Z := by simp [d, hx, hy]
  have hpd : IsProper M d := by
    intro P hP Q hQ hPQ hmeet hcol
    by_cases hPX : P = X
    · subst P
      by_cases hQY : Q = Y
      · subst Q
        exact hne (hdX ▸ hdY ▸ hcol)
      · rw [hdX, hdother Q hPQ.symm hQY] at hcol
        exact hQY (hXu Q hQ hcol.symm hmeet)
    by_cases hPY : P = Y
    · subst P
      by_cases hQX : Q = X
      · subst Q
        exact hne (hdY ▸ hdX ▸ hcol).symm
      · rw [hdY, hdother Q hQX hPQ.symm] at hcol
        exact hQX (hYv Q hQ hcol.symm hmeet)
    by_cases hQX : Q = X
    · subst Q
      rw [hdother P hPX hPY, hdX] at hcol
      exact hPY (hXu P hP hcol (by rwa [inter_comm]))
    by_cases hQY : Q = Y
    · subst Q
      rw [hdother P hPX hPY, hdY] at hcol
      exact hPX (hYv P hP hcol (by rwa [inter_comm]))
    exact hp P hP Q hQ hPQ hmeet ((hdother P hPX hPY) ▸ (hdother Q hQX hQY) ▸ hcol)
  have hfree : j ∈ free M d u := by
    refine mem_filter.mpr ⟨mem_univ _, fun Z hZ huZ hcol => ?_⟩
    by_cases hZX : Z = X
    · subst Z
      exact hne (hdX.symm.trans hcol)
    by_cases hZY : Z = Y
    · subst Z
      exact (mem_filter.mp hi).2 Y hYi huZ hcY
    exact hp Z hZ X hXi hZX ⟨u, mem_inter.mpr ⟨huZ, huX⟩⟩
      ((hdother Z hZX hZY).symm.trans (hcol.trans hcX.symm))
  have hfd := free_count (mem_insert_of_mem (mem_singleton_self v)) he hpd
  change (free M d v).card + deg L v = 13 at hfd
  rw [hv] at hfd
  have hlower := (load_control h hc huv he hpd hfree
    (card_pos.mp (by omega : 0 < (free M d v).card))).1
  have hXold : X ∈ fiber M c j := mem_filter.mpr ⟨hXi, hcX⟩
  have hYnew : Y ∈ fiber M d j := mem_filter.mpr ⟨hYi, hdY⟩
  have hfib : (fiber M c j).erase X = (fiber M d j).erase Y := by
    ext Z
    simp only [fiber, mem_erase, mem_filter]
    by_cases hx : Z = X
    · subst Z
      simp [hdX, hne]
    by_cases hy : Z = Y
    · subst Z
      simp [hcY, hne]
    simp [hx, hy, hdother Z hx hy]
  have hs := add_sum_erase (fiber M c j) (fun b => b.card) hXold
  have ht := add_sum_erase (fiber M d j) (fun b => b.card) hYnew
  rw [hfib] at hs
  let extra := ∑ b ∈ (fiber M d j).erase Y, b.card
  change X.card + extra = volume (fiber M c j) at hs
  change Y.card + extra = volume (fiber M d j) at ht
  change (free M d v).card + 1 ≤ volume (fiber M d j) at hlower
  omega

theorem no_eight_six {L : Space} (h : Frame L) (hc : CriticalCore L L)
    {u v : Fin 12} (huv : u ≠ v) (he : ({u, v} : Block) ∈ L)
    (hu : deg L u = 8) (hv : deg L v = 6) : False := by
  classical
  let M := L.erase ({u, v} : Block)
  obtain ⟨c, hp, hAc, hBc, hAB, hAl, hBl, hslack⟩ := tight_loads h hc huv he hu hv
  let A := free M c u
  let B := free M c v
  change A.card = 5 at hAc
  change B.card = 7 at hBc
  change Disjoint A B at hAB
  change ∀ i ∈ A, 8 ≤ volume (fiber M c i) at hAl
  change ∀ j ∈ B, 6 ≤ volume (fiber M c j) at hBl
  change (∑ i ∈ A, (volume (fiber M c i) - 8)) +
    (∑ j ∈ B, (volume (fiber M c j) - 6)) ≤ 1 at hslack
  have hall : A ∪ B = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hAB, hAc, hBc, card_univ, Fintype.card_fin]
  have hAu {Y : Block} (hY : Y ∈ M) (hvY : v ∈ Y) : c Y ∈ A := by
    have hmem : c Y ∈ A ∪ B := hall ▸ mem_univ _
    exact (mem_union.mp hmem).resolve_right (fun hm => (mem_filter.mp hm).2 Y hY hvY rfl)
  have hBv {X : Block} (hX : X ∈ M) (huX : u ∈ X) : c X ∈ B := by
    have hmem : c X ∈ A ∪ B := hall ▸ mem_univ _
    exact (mem_union.mp hmem).resolve_left (fun hm => (mem_filter.mp hm).2 X hX huX rfl)
  have hchoose (I : Finset (Fin 12)) (bound : ℕ)
      (hl : ∀ i ∈ I, bound ≤ volume (fiber M c i))
      (hs : (∑ i ∈ I, (volume (fiber M c i) - bound)) ≤ 1)
      {i j : Fin 12} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
      volume (fiber M c i) = bound ∨ volume (fiber M c j) = bound := by
    by_contra! hn
    have ht := add_sum_erase I (fun k => volume (fiber M c k) - bound) hi
    have he := single_le_sum (f := fun k => volume (fiber M c k) - bound)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hij.symm, hj⟩)
    have := hl i hi
    have := hl j hj
    omega
  have hXexists : ∃ X ∈ M, u ∈ X ∧ 3 ≤ X.card ∧ volume (fiber M c (c X)) = 6 := by
    let F := inc (L3 L) u
    have hloc := E19SixPoint.local_weight h (Subset.rfl : L ⊆ L) u
    have h11 : ∑ b ∈ inc L u, (b.card - 1) = 11 :=
      sum_inc_card_sub_one_eq_11 (IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)) u
    have hq : deg (E19SixPoint.quad L) u ≤ F.card := card_le_card (by
      intro a ha
      obtain ⟨haQ, hua⟩ := mem_filter.mp ha
      obtain ⟨haL, ha4⟩ := mem_filter.mp haQ
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨haL, by omega⟩, hua⟩)
    change ∑ b ∈ inc L u, (b.card - 1) = deg L u + F.card + deg (E19SixPoint.quad L) u at hloc
    have hF : 2 ≤ F.card := by omega
    obtain ⟨X, hX⟩ := card_pos.mp (show 0 < F.card by omega)
    obtain ⟨Z, hZ'⟩ := card_pos.mp (show 0 < (F.erase X).card by
      rw [card_erase_of_mem hX]; omega)
    obtain ⟨hZX, hZ⟩ := mem_erase.mp hZ'
    have hf {T : Block} (hT : T ∈ F) : T ∈ M ∧ u ∈ T ∧ 3 ≤ T.card := by
      obtain ⟨ht, huT⟩ := mem_filter.mp hT
      obtain ⟨htL, ht3⟩ := mem_filter.mp ht
      exact ⟨mem_erase.mpr ⟨fun eq => by rw [eq, card_pair huv] at ht3; omega, htL⟩, huT, ht3⟩
    obtain ⟨hXM, huX, hX3⟩ := hf hX
    obtain ⟨hZM, huZ, hZ3⟩ := hf hZ
    have hcol := hp Z hZM X hXM hZX ⟨u, mem_inter.mpr ⟨huZ, huX⟩⟩
    rcases hchoose B 6 hBl (by omega) (hBv hZM huZ) (hBv hXM huX) hcol with hZ6 | hX6
    · exact ⟨Z, hZM, huZ, hZ3, hZ6⟩
    · exact ⟨X, hXM, huX, hX3, hX6⟩
  obtain ⟨X, hXM, huX, hX3, hX6⟩ := hXexists
  have hvX : v ∉ X := by
    intro hvX
    exact (mem_erase.mp hXM).1 (E19SixPoint.pair_unique h (mem_of_mem_erase hXM) he
      huv huX hvX (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)))
  have hX2 : 2 ≤ (X.erase u).card := by rw [card_erase_of_mem huX]; omega
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (X.erase u).card by omega)
  obtain ⟨z, hz'⟩ := card_pos.mp (show 0 < ((X.erase u).erase w).card by
    rw [card_erase_of_mem hw]; omega)
  obtain ⟨hzw, hz⟩ := mem_erase.mp hz'
  have hpartner {p : Fin 12} (hpX : p ∈ X.erase u) :
      ∃ Y ∈ M, v ∈ Y ∧ p ∈ Y := by
    obtain ⟨hpu, hpX⟩ := mem_erase.mp hpX
    have hvp : v ≠ p := fun e => hvX (e.symm ▸ hpX)
    obtain ⟨Y, hYL, hvY, hpY⟩ := Frame.cover h v p hvp
    have hYe : Y ≠ ({u, v} : Block) := by
      intro e
      rw [e, mem_insert, mem_singleton] at hpY
      exact hpY.elim hpu hvp.symm
    exact ⟨Y, mem_erase.mpr ⟨hYe, hYL⟩, hvY, hpY⟩
  obtain ⟨Y, hYM, hvY, hwY⟩ := hpartner hw
  obtain ⟨Z, hZM, hvZ, hzZ⟩ := hpartner hz
  have hYZ : Y ≠ Z := by
    intro e
    have hXY := E19SixPoint.pair_unique h (mem_of_mem_erase hXM) (mem_of_mem_erase hYM)
      hzw (mem_of_mem_erase hz) (mem_of_mem_erase hw) (e.symm ▸ hzZ) hwY
    exact hvX (hXY.symm ▸ hvY)
  have hcol := hp Y hYM Z hZM hYZ ⟨v, mem_inter.mpr ⟨hvY, hvZ⟩⟩
  have hclose {D : Block} (hDM : D ∈ M) (hvD : v ∈ D)
      (hXD : (X ∩ D).Nonempty) (hD8 : volume (fiber M c (c D)) = 8) : False := by
    have hb := swap_tight h hc huv he hv hp (hAu hDM hvD) (hBv hXM huX) hAc hBc
      hXM hDM huX hvD rfl rfl hXD hD8 hX6
    have hmax := Frame.size_le h D (mem_of_mem_erase hDM)
    omega
  rcases hchoose A 8 hAl (by omega) (hAu hYM hvY) (hAu hZM hvZ) hcol with hY8 | hZ8
  · exact hclose hYM hvY ⟨w, mem_inter.mpr ⟨mem_of_mem_erase hw, hwY⟩⟩ hY8
  · exact hclose hZM hvZ ⟨z, mem_inter.mpr ⟨mem_of_mem_erase hz, hzZ⟩⟩ hZ8

private lemma pair_partner_used {S : Space} {u v w : Fin 12}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (he : ({u, v} : Block) ∈ S) (hu : ({u, w} : Block) ∈ S)
    (hnot : ¬ Colorable S) {c : Block → Fin 12}
    (hp : IsProper (S.erase {u, v}) c) {i : Fin 12}
    (hi : i ∈ free (S.erase {u, v}) c u)
    (hj : c ({u, w} : Block) ∈ free (S.erase {u, v}) c v) :
    i ∈ (inc (S.erase {u, v}) w).image c := by
  let M := S.erase ({u, v} : Block)
  have hnot' : ¬ Colorable (insert ({u, v} : Block) M) := by
    rw [insert_erase he]
    exact hnot
  have huM : ({u, w} : Block) ∈ M := by
    refine mem_erase.mpr ⟨fun heq => ?_, hu⟩
    have hw : w ∈ ({u, v} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp [huw.symm, hvw.symm] at hw
  obtain ⟨_, X, hXM, hiX, huX, _, _, _, _, z, hzX, Z, hZM, hiZ, hzZ⟩ :=
    kempe_color_hits_partner_12 huv (notMem_erase _ _) hnot' hp (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have heq : X = ({u, w} : Block) := by
    by_contra hne
    exact hp X hXM _ huM hne ⟨u, mem_inter.mpr ⟨huX, mem_insert_self _ _⟩⟩ hiX
  have hzw : z = w := by
    rw [heq] at hzX
    have ⟨hzu, hz⟩ := mem_erase.mp hzX
    rcases mem_insert.mp hz with hh | hh
    · exact (hzu hh).elim
    · exact mem_singleton.mp hh
  exact mem_image.mpr ⟨Z, mem_filter.mpr ⟨hZM, hzw ▸ hzZ⟩, hiZ⟩

theorem common_pair_neighbors_le_two {L S : Space} (hc : CriticalCore L S)
    {u v : Fin 12} (huv : u ≠ v) (he : ({u, v} : Block) ∈ S)
    (h15 : deg S u + deg S v = 15) :
    (univ.filter fun w : Fin 12 => w ≠ u ∧ w ≠ v ∧
      ({u, w} : Block) ∈ S ∧ ({v, w} : Block) ∈ S).card ≤ 2 := by
  classical
  let M := S.erase ({u, v} : Block)
  let N := univ.filter fun w : Fin 12 => w ≠ u ∧ w ≠ v ∧
    ({u, w} : Block) ∈ S ∧ ({v, w} : Block) ∈ S
  have hnot := CriticalCore.uncolorable hc
  obtain ⟨c, hp⟩ := CriticalCore.erase_colorable hc _ he
  change IsProper M c at hp
  let A := free M c u
  let B := free M c v
  let C := univ \ (A ∪ B)
  have hAc := free_count (mem_insert_self u {v}) he hp
  have hBc := free_count (mem_insert_of_mem (mem_singleton_self v)) he hp
  change A.card + deg S u = 13 at hAc
  change B.card + deg S v = 13 at hBc
  have hnot' : ¬ Colorable (insert ({u, v} : Block) M) := by
    rw [insert_erase he]
    exact hnot
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro i hi hj
    exact (kempe_color_hits_partner_12 huv (notMem_erase _ _) hnot' hp
      (mem_filter.mp hi).2 (mem_filter.mp hj).2).1 rfl
  have hABc : (A ∪ B).card = 11 := by
    rw [card_union_of_disjoint hAB]
    omega
  have hCc : C.card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hABc]
  have huM (w : Fin 12) (hw : w ∈ N) : ({u, w} : Block) ∈ M := by
    obtain ⟨hwu, hwv, huS, hvS⟩ := (mem_filter.mp hw).2
    refine mem_erase.mpr ⟨fun heq => ?_, huS⟩
    have hh : w ∈ ({u, v} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp [hwu, hwv] at hh
  have hvM (w : Fin 12) (hw : w ∈ N) : ({v, w} : Block) ∈ M := by
    obtain ⟨hwu, hwv, huS, hvS⟩ := (mem_filter.mp hw).2
    refine mem_erase.mpr ⟨fun heq => ?_, hvS⟩
    have hh : w ∈ ({u, v} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp [hwu, hwv] at hh
  have hsome (w : Fin 12) (hw : w ∈ N) :
      c ({u, w} : Block) ∈ C ∨ c ({v, w} : Block) ∈ C := by
    obtain ⟨hwu, hwv, huS, hvS⟩ := (mem_filter.mp hw).2
    have hau : c ({u, w} : Block) ∉ A := fun hm =>
      (mem_filter.mp hm).2 _ (huM w hw) (mem_insert_self _ _) rfl
    have hbv : c ({v, w} : Block) ∉ B := fun hm =>
      (mem_filter.mp hm).2 _ (hvM w hw) (mem_insert_self _ _) rfl
    by_contra hn
    have hub : c ({u, w} : Block) ∈ B := by
      by_contra hn'
      exact hn (Or.inl (mem_sdiff.mpr ⟨mem_univ _, fun hm => (mem_union.mp hm).elim hau hn'⟩))
    have hva : c ({v, w} : Block) ∈ A := by
      by_contra hn'
      exact hn (Or.inr (mem_sdiff.mpr ⟨mem_univ _, fun hm => (mem_union.mp hm).elim hn' hbv⟩))
    have hsub : A ∪ B ⊆ (inc M w).image c := by
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact pair_partner_used huv hwu.symm hwv.symm he huS hnot hp hi hub
      · have he' : ({v, u} : Block) ∈ S := by rwa [pair_comm]
        have hp' : IsProper (S.erase {v, u}) c := by rwa [pair_comm]
        have hi' : i ∈ free (S.erase {v, u}) c v := by rwa [pair_comm]
        have hj' : c ({v, w} : Block) ∈ free (S.erase {v, u}) c u := by rwa [pair_comm]
        have heq := pair_partner_used huv.symm hwv.symm hwu.symm he' hvS hnot hp' hi' hj'
        rwa [pair_comm v u] at heq
    have hle := (card_le_card hsub).trans (card_image_le.trans
      (card_le_card (filter_subset_filter _ (erase_subset _ _))))
    rw [hABc] at hle
    change 11 ≤ deg S w at hle
    have := CriticalCore.degree_le hc w
    omega
  let N₁ := N.filter fun w => c ({u, w} : Block) ∈ C
  let N₂ := N.filter fun w => c ({v, w} : Block) ∈ C
  have hnU : N ⊆ N₁ ∪ N₂ := by
    intro w hw
    exact (hsome w hw).elim
      (fun hw' => mem_union_left _ (mem_filter.mpr ⟨hw, hw'⟩))
      (fun hw' => mem_union_right _ (mem_filter.mpr ⟨hw, hw'⟩))
  have hbound (x : Fin 12) (hM : ∀ w ∈ N, ({x, w} : Block) ∈ M)
      (hne : ∀ w ∈ N, w ≠ x) :
      (N.filter fun w => c ({x, w} : Block) ∈ C).card ≤ 1 := by
    let P := N.filter fun w => c ({x, w} : Block) ∈ C
    let f (w : Fin 12) := c ({x, w} : Block)
    have hInj : Set.InjOn f (P : Set (Fin 12)) := by
      intro w hw z hz hcol
      have hwN := (mem_filter.mp (mem_coe.mp hw)).1
      have hzN := (mem_filter.mp (mem_coe.mp hz)).1
      have heq : ({x, w} : Block) = {x, z} := by
        by_contra hn
        exact hp _ (hM w hwN) _ (hM z hzN) hn
          ⟨x, mem_inter.mpr ⟨mem_insert_self _ _, mem_insert_self _ _⟩⟩ hcol
      have hwz : w ∈ ({x, z} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp hwz with hh | hh
      · exact (hne w hwN hh).elim
      · exact mem_singleton.mp hh
    have hsub : P.image f ⊆ C := by
      intro i hi
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hw).2
    exact (card_image_of_injOn hInj).symm.trans_le ((card_le_card hsub).trans_eq hCc)
  have h1 : N₁.card ≤ 1 := hbound u huM fun w hw => (mem_filter.mp hw).2.1
  have h2 : N₂.card ≤ 1 := hbound v hvM fun w hw => (mem_filter.mp hw).2.2.1
  have hf := (card_le_card hnU).trans (card_union_le N₁ N₂)
  change N.card ≤ 2
  omega

end E19SixTight

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1

private def Incidence (S : Space) : Prop :=
  2 * (∑ v ∈ highPoints S, deg S v) +
    (S.filter fun b => (b ∩ highPoints S).card = 0 ∨ 3 ≤ (b ∩ highPoints S).card).card ≤
    2 * S.card + 30

private def BlockDegree (S : Space) : Prop :=
  ∀ b ∈ S, 12 ≤ ∑ v ∈ b, (deg S v - 1)

private def Triangle (S : Space) : Prop :=
  ∀ u v w : Fin 12, u ≠ v → u ≠ w → v ≠ w →
    ({u, v} : Block) ∈ S → ({u, w} : Block) ∈ S → ({v, w} : Block) ∈ S →
    deg S u + deg S v ≠ 14

private def PairProfile (S : Space) (k : ℕ) : Prop :=
  ∃ u v : Fin 12, u ≠ v ∧ ({u, v} : Block) ∈ S ∧ deg S u = 8 ∧ deg S v = k

/-- The 34-block core omits one block of a 35-block frame. -/
def H1 : Prop := ∀ (L S : Space), Frame L → CriticalCore L S →
  (highPoints S).card = 6 → Incidence S → BlockDegree S → Triangle S →
  L.card = 35 → S.card = 34 → (∀ v ∈ highPoints S, deg S v = 8) →
  77 ≤ volume S → PairProfile S 7 →
  (∃ t ∈ S, (t ∩ highPoints S).card = 0 ∧
    (∀ b ∈ S, b ≠ t →
      1 ≤ (b ∩ highPoints S).card ∧ (b ∩ highPoints S).card ≤ 2) ∧
    (∀ v : Fin 12, deg S v = 7 → v ∈ t)) → False

/-- The full frame has an eight–seven pair and no eight–six pair. -/
def H2 : Prop := ∀ (L : Space), Frame L → CriticalCore L L →
  (highPoints L).card = 6 → Incidence L → BlockDegree L → Triangle L →
  L.card = 35 → 77 ≤ volume L → PairProfile L 7 → ¬ PairProfile L 6 →
  (∑ v ∈ highPoints L, deg L v) ≤ 49 →
  ((L.filter fun b => b.card = 4).card ≠ 1 ∨ (∑ v ∈ highPoints L, deg L v) = 49) → False

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro h34 h7 L S h hc hU hge hinc hdeg htri
  obtain ⟨hL35, hsplit⟩ := E19SixPoint.six_point_frame_35 h hc hU hge hinc
  have hclose6 (hp : PairProfile S 6) : False := by
    obtain ⟨u, v, huv, he, hu, hv⟩ := hp
    obtain ⟨hEq, _, _⟩ := E19SixPoint.full_of_pair_eight_six h hc huv he hu hv
    subst S
    exact E19SixTight.no_eight_six h hc huv he hu hv
  by_cases he6 : PairProfile S 6
  · exact hclose6 he6
  have hp7 : (77 ≤ volume S) ∧ PairProfile S 7 := by
    rcases E19SixPoint.six_point_pair_restriction h hc hU hge hinc with h' | h'
    · exact h'
    · exact (he6 h'.2.2.2).elim
  obtain ⟨_, v, _, _, _, hv⟩ := hp7.2
  rcases hsplit with hsmall | hfull
  · obtain ⟨_, hex⟩ := E19SixPoint.six_point_small_core h hc hU hge hinc (by omega)
    exact h34 L S h hc hU hinc hdeg htri hL35 hsmall hex hp7.1 hp7.2
      (E19SixPoint.six_point_low_block h hc hU hsmall ⟨v, hv⟩)
  · subst S
    have hbound := E19SixPoint.six_point_charge h hc hU
    obtain ⟨b, hb, _, hz⟩ := E19SixPoint.degree_seven_has_low_block h hc hU hv
    have hpos : 0 < (L.filter fun b => (b ∩ highPoints L).card = 0 ∨
        3 ≤ (b ∩ highPoints L).card).card :=
      card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, Or.inl hz⟩⟩
    have hsum49 : (∑ v ∈ highPoints L, deg L v) ≤ 49 := by omega
    have hextra : (L.filter fun b => b.card = 4).card ≠ 1 ∨
        (∑ v ∈ highPoints L, deg L v) = 49 := by
      by_cases hq : (L.filter fun b => b.card = 4).card = 1
      · refine Or.inr ?_
        by_contra hn
        have h8all (w : Fin 12) (hw : w ∈ highPoints L) : deg L w = 8 := by
          have hlow := E19SixPoint.high_card_mul (S := L)
            (U := (highPoints L).erase w) (erase_subset _ _)
          rw [card_erase_of_mem hw, hU] at hlow
          have hann := add_sum_erase (highPoints L) (deg L) hw
          have hw8 := E19SixPoint.high_lb hw
          omega
        exact he6 (E19SixPoint.eight_six_in_one_quad_all_eight h hc hU hL35 hq h8all)
      · exact Or.inl hq
    exact h7 L h hc hU hinc hdeg htri hL35 hp7.1 hp7.2 he6 hsum49 hextra

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1


namespace Child0

/-! First-step Kempe obstruction eliminates every eight-seven pair in the 34-block core. -/

open private Block Space Frame CriticalCore E2 neighbors deg inc IsProper
  CriticalCore.sub CriticalCore.uncolorable CriticalCore.erase_colorable
  CriticalCore.volume_le volume
  Frame.linear Frame.size Frame.cover
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open private kempe_color_hits_partner_12
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

namespace E19SixCoreNoEightSeven

open Finset
open scoped Classical

private def used (M : Space) (c : Block → Fin 12) (v : Fin 12) : Block :=
  (inc M v).image c

private def free (M : Space) (c : Block → Fin 12) (v : Fin 12) : Block :=
  univ \ used M c v

private lemma used_inj {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    (x : Fin 12) : Set.InjOn c (inc M x : Set Block) := by
  intro a ha b hb heq
  by_contra hne
  obtain ⟨haM, hxa⟩ := mem_filter.mp (mem_coe.mp ha)
  obtain ⟨hbM, hxb⟩ := mem_filter.mp (mem_coe.mp hb)
  exact hp a haM b hbM hne ⟨x, mem_inter.mpr ⟨hxa, hxb⟩⟩ heq

private lemma card_used {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    (x : Fin 12) : (used M c x).card = deg M x :=
  card_image_of_injOn (used_inj hp x)

private lemma mem_used {M : Space} {c : Block → Fin 12} {x : Fin 12}
    {b : Block} (hb : b ∈ M) (hxb : x ∈ b) : c b ∈ used M c x :=
  mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hxb⟩, rfl⟩

private lemma free_spec {M : Space} {c : Block → Fin 12} {x i : Fin 12}
    (hi : i ∈ free M c x) {b : Block} (hb : b ∈ M) (hxb : x ∈ b) : c b ≠ i := by
  intro h
  exact (mem_sdiff.mp hi).2 (h ▸ mem_used hb hxb)


private lemma pair_mem_of_neighbor {S : Space} {v w : Fin 12} (hw : w ∈ neighbors S v) :
    w ≠ v ∧ ({v, w} : Block) ∈ S :=
  ⟨(mem_filter.mp hw).2.1, (mem_filter.mp (mem_filter.mp hw).2.2).1⟩


private lemma free_size {M : Space} {c : Block → Fin 12} (hp : IsProper M c) (x : Fin 12) :
    (free M c x).card + deg M x = 12 := by
  change (univ \ used M c x).card + deg M x = 12
  rw [← card_used hp, card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]

private lemma erase_degree {S : Space} {e : Block} (he : e ∈ S) {x : Fin 12} (hx : x ∈ e) :
    deg (S.erase e) x + 1 = deg S x := by
  have heq : inc (S.erase e) x = (inc S x).erase e := by
    ext b
    simp only [inc, mem_erase, mem_filter]
    tauto
  unfold deg
  rw [heq]
  exact card_erase_add_one (mem_filter.mpr ⟨he, hx⟩)

private lemma used_cover {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c) :
    used (S.erase {x,y}) c x ∪ used (S.erase {x,y}) c y = univ := by
  let e : Block := {x,y}
  let M := S.erase e
  have he : e ∈ S := (pair_mem_of_neighbor hy).2
  have hn : ¬ ∃ f : Block → Fin 12, IsProper (insert e M) f := by
    rw [show insert e M = S from insert_erase he]
    exact CriticalCore.uncolorable hc
  ext i
  simp only [mem_union,mem_univ,iff_true]
  by_contra! h
  have hx' : i ∈ free M c x := mem_sdiff.mpr ⟨mem_univ _,h.1⟩
  have hy' : i ∈ free M c y := mem_sdiff.mpr ⟨mem_univ _,h.2⟩
  exact (kempe_color_hits_partner_12 (pair_mem_of_neighbor hy).1.symm
    (notMem_erase _ _) hn hp (fun _ => free_spec hx') (fun _ => free_spec hy')).1 rfl

private lemma one_shared {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hdeg : deg S x + deg S y = 15)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) :
    ∃ k : Fin 12, used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k} := by
  let M := S.erase ({x,y} : Block)
  have he := (pair_mem_of_neighbor hy).2
  have hh := card_union_add_card_inter (used M c x) (used M c y)
  rw [used_cover hc hy hp,card_univ,Fintype.card_fin,card_used hp,card_used hp] at hh
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self _ _)
  have hdy : deg M y + 1 = deg S y := erase_degree he (mem_insert_of_mem (mem_singleton_self _))
  change 12 + (used M c x ∩ used M c y).card = deg M x + deg M y at hh
  apply card_eq_one.mp
  change (used M c x ∩ used M c y).card = 1
  omega

private def support (M : Space) (c : Block → Fin 12) (i : Fin 12) : Block :=
  (M.filter fun b => c b = i).biUnion id

private lemma support_iff {M : Space} {c : Block → Fin 12} {z i : Fin 12} :
    z ∈ support M c i ↔ i ∈ used M c z := by
  simp only [support,mem_biUnion,mem_filter,id_eq,used,mem_image,inc]
  tauto

private lemma support_card {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    (i : Fin 12) : (support M c i).card = ∑ b ∈ M.filter (fun b => c b = i), b.card := by
  apply card_biUnion
  intro a ha b hb hab
  rw [Function.onFun,disjoint_left]
  intro z hza hzb
  obtain ⟨haM,hai⟩ := mem_filter.mp (mem_coe.mp ha)
  obtain ⟨hbM,hbi⟩ := mem_filter.mp (mem_coe.mp hb)
  exact hp a haM b hbM hab ⟨z,mem_inter.mpr ⟨hza,hzb⟩⟩ (hai.trans hbi.symm)

private lemma sum_support_card {M : Space} {c : Block → Fin 12} (hp : IsProper M c) :
    ∑ i : Fin 12, (support M c i).card = ∑ b ∈ M, b.card := by
  simp only [support_card hp]
  exact sum_fiberwise_of_maps_to (t := univ) (fun _ _ => mem_univ _) _

private lemma frame_unique {L : Space} (h : Frame L) {a b : Block}
    (ha : a ∈ L) (hb : b ∈ L) {x z : Fin 12} (hxz : x ≠ z)
    (hxa : x ∈ a) (hza : z ∈ a) (hxb : x ∈ b) (hzb : z ∈ b) : a = b := by
  by_contra hn
  have hs : ({x,z} : Block) ⊆ a ∩ b := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_inter.mpr ⟨hxa,hxb⟩
    · obtain rfl := mem_singleton.mp hw
      exact mem_inter.mpr ⟨hza,hzb⟩
  have hc := card_le_card hs
  rw [card_pair hxz] at hc
  have hl := Frame.linear h a ha b hb hn
  omega

set_option maxHeartbeats 800000 in
/-- A color needs a distinct point for every block it hits through the
center, in addition to its point at the other endpoint. -/
theorem support_load {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    {i : Fin 12} (hi : i ∈ used (S.erase {x,y}) c y)
    (P : Space) (hP : P ⊆ inc (S.erase {x,y}) x)
    (hHit : ∀ b ∈ P, ∃ z ∈ b.erase x, i ∈ used (S.erase {x,y}) c z) :
    P.card + 1 ≤ (support (S.erase {x,y}) c i).card := by
  classical
  let M := S.erase ({x,y} : Block)
  let U := support M c i
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  have hyU : y ∈ U := support_iff.mpr hi
  choose p hp hp' using hHit
  let f : Block → Fin 12 := fun b => if hb : b ∈ P then p b hb else x
  have hpt (b : Block) (hb : b ∈ P) :
      f b ∈ b.erase x ∧ f b ∈ U := by
    simpa only [f,dif_pos hb] using And.intro (hp b hb) (support_iff.mpr (hp' b hb))
  have hsub : P.image f ⊆ U.erase y := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨hbM,hxb⟩ := mem_filter.mp (hP hb)
    obtain ⟨hzb,hzU⟩ := hpt b hb
    refine mem_erase.mpr ⟨fun heq => ?_,hzU⟩
    have he' : b = ({x,y} : Block) := frame_unique h
      (CriticalCore.sub hc (mem_of_mem_erase hbM)) (CriticalCore.sub hc he) hxy
      hxb (heq ▸ mem_of_mem_erase hzb) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _))
    exact (mem_erase.mp hbM).1 he'
  have hfi : Set.InjOn f (P : Set Block) := by
    intro b hb a ha hba
    have hb' := mem_coe.mp hb
    have ha' := mem_coe.mp ha
    obtain ⟨hbM,hxb⟩ := mem_filter.mp (hP hb')
    obtain ⟨haM,hxa⟩ := mem_filter.mp (hP ha')
    have hzb := (hpt b hb').1
    have hza := (hpt a ha').1
    exact frame_unique h (CriticalCore.sub hc (mem_of_mem_erase hbM))
      (CriticalCore.sub hc (mem_of_mem_erase haM)) (mem_erase.mp hzb).1.symm hxb
      (mem_of_mem_erase hzb) hxa (hba.symm ▸ mem_of_mem_erase hza)
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hfi] at hcard
  have heq := card_erase_add_one hyU
  change P.card + 1 ≤ U.card
  omega


private lemma neighbor_rev {S : Space} {x y : Fin 12} (h : y ∈ neighbors S x) :
    x ∈ neighbors S y := by
  obtain ⟨_,hyx,he⟩ := mem_filter.mp h
  rw [pair_comm x y] at he
  exact mem_filter.mpr ⟨mem_univ _,hyx.symm,he⟩

private lemma hit {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c) {b : Block}
    (hb : b ∈ S.erase {x,y}) (hx : x ∈ b)
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c x)
    (hj : c b ∈ free (S.erase {x,y}) c y) :
    ∃ z ∈ b.erase x, i ∈ used (S.erase {x,y}) c z := by
  have hn : ¬ ∃ f : Block → Fin 12, IsProper (insert {x,y} (S.erase {x,y})) f := by
    rw [insert_erase (pair_mem_of_neighbor hy).2]
    exact CriticalCore.uncolorable hc
  obtain ⟨_,X,hXM,hcX,hxX,_,_,_,_,z,hzX,Z,hZM,hcZ,hzZ⟩ :=
    kempe_color_hits_partner_12 (pair_mem_of_neighbor hy).1.symm (notMem_erase _ _) hn hp
      (fun _ => free_spec hi) (fun _ => free_spec hj)
  have hX : X = b := used_inj hp x
    (mem_coe.mpr (mem_filter.mpr ⟨hXM,hxX⟩))
    (mem_coe.mpr (mem_filter.mpr ⟨hb,hx⟩)) hcX
  exact ⟨z,hX ▸ hzX,hcZ ▸ mem_used hZM hzZ⟩

private lemma unique_shared {M : Space} {c : Block → Fin 12} {x y k : Fin 12}
    (hC : used M c x ∩ used M c y = {k}) {b : Block} (hb : b ∈ M)
    (hx : x ∈ b) (hn : c b ≠ k) : c b ∈ free M c y := by
  refine mem_sdiff.mpr ⟨mem_univ _,fun hy => ?_⟩
  exact hn (mem_singleton.mp (hC ▸ mem_inter.mpr ⟨mem_used hb hx,hy⟩))

private lemma mem_pair_other {x z w : Fin 12} (h : w ∈ ({x,z} : Block)) (hne : w ≠ x) :
    w = z := mem_singleton.mp ((mem_insert.mp h).resolve_left hne)

private def Hits (M : Space) (c : Block → Fin 12) (x : Fin 12)
    (b : Block) (i : Fin 12) : Prop :=
  ∃ z ∈ b.erase x, i ∈ used M c z

private lemma hits_reverse {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c) {b : Block}
    (hb : b ∈ S.erase {x,y}) (hyb : y ∈ b)
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c y)
    (hj : c b ∈ free (S.erase {x,y}) c x) :
    Hits (S.erase {x,y}) c y b i := by
  rw [← pair_comm y x] at hp hb hi hj ⊢
  exact hit hc (neighbor_rev hy) hp hb hyb hi hj

private lemma update_proper {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    {X : Block} {i : Fin 12} (hi : ∀ z ∈ X, i ∈ free M c z) :
    IsProper M (fun b => if b = X then i else c b) := by
  classical
  have havoid (b : Block) (hb : b ∈ M) (h : (X ∩ b).Nonempty) : c b ≠ i := by
    obtain ⟨v,hv⟩ := h
    exact free_spec (hi v (mem_inter.mp hv).1) hb (mem_inter.mp hv).2
  intro a ha b hb hab hint
  change (if a = X then i else c a) ≠ (if b = X then i else c b)
  by_cases haX : a = X
  · rw [if_pos haX, if_neg (haX ▸ hab).symm]
    exact (havoid b hb (haX ▸ hint)).symm
  · by_cases hbX : b = X
    · rw [if_neg haX, if_pos hbX]
      rw [inter_comm, hbX] at hint
      exact havoid a ha hint
    · simpa only [if_neg haX, if_neg hbX] using hp a ha b hb hab hint

private lemma endpoint_separate {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {b : Block}
    (hb : b ∈ S.erase {x,y}) (hx : x ∈ b) : y ∉ b := by
  intro hyb
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  exact (mem_erase.mp hb).1 (frame_unique h
    (CriticalCore.sub hc (mem_of_mem_erase hb)) (CriticalCore.sub hc he) hxy
    hx hyb (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)))

/- If the shared block at the first endpoint can take a missing color, the
other shared block meets every color missing at its endpoint. The old shared
color also covers the first block in addition to its new first-step targets. -/
set_option maxHeartbeats 1000000 in
private lemma deficit_transfer {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    {k : Fin 12} {X Y : Block} (hp : IsProper (S.erase {x,y}) c)
    (hxM : X ∈ S.erase {x,y}) (hyM : Y ∈ S.erase {x,y})
    (hxX : x ∈ X) (hyY : y ∈ Y) (hxk : c X = k) (hyk : c Y = k)
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c x)
    (hmiss : ¬ Hits (S.erase {x,y}) c x X i) :
    (∀ j ∈ free (S.erase {x,y}) c y, Hits (S.erase {x,y}) c y Y j) ∧
      deg (S.erase {x,y}) x + X.card ≤ (support (S.erase {x,y}) c k).card := by
  classical
  let M := S.erase ({x,y} : Block)
  have hik : i ≠ k := fun hh => free_spec hi hxM hxX (hxk.trans hh.symm)
  have hnY : Y ≠ X := fun hh => endpoint_separate h hc hy hxM hxX (hh ▸ hyY)
  let f : Block → Fin 12 := fun b => if b = X then i else c b
  have hfX : f X = i := if_pos rfl
  have hfY : f Y = k := (if_neg hnY).trans hyk
  have hf : IsProper M f := update_proper hp (fun z hz => by
    by_cases hzx : z = x
    · exact hzx.symm ▸ hi
    · exact mem_sdiff.mpr ⟨mem_univ _,fun hh => hmiss ⟨z,mem_erase.mpr ⟨hzx,hz⟩,hh⟩⟩)
  have hkfree : k ∈ free M f x := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hused
    obtain ⟨b,hb,hbk⟩ := mem_image.mp hused
    by_cases hbX : b = X
    · exact hik (hfX.symm.trans (hbX ▸ hbk))
    · have hbc : c b = k := (if_neg hbX).symm.trans hbk
      exact hbX (used_inj hp x (mem_coe.mpr hb)
        (mem_coe.mpr (mem_filter.mpr ⟨hxM,hxX⟩)) (hbc.trans hxk.symm))
  have hjne (j : Fin 12) (hj : j ∈ free M c y) : j ≠ i ∧ j ≠ k := by
    refine ⟨fun hji => ?_, fun hjk => free_spec hj hyM hyY (hyk.trans hjk.symm)⟩
    rcases mem_union.mp (used_cover hc hy hp ▸ mem_univ i) with hu | hu
    · exact (mem_sdiff.mp hi).2 hu
    · exact (mem_sdiff.mp hj).2 (hji.symm ▸ hu)
  have hpres (z j : Fin 12) (hji : j ≠ i) (hjk : j ≠ k) :
      j ∈ used M f z ↔ j ∈ used M c z := by
    simp only [used,mem_image]
    constructor <;> rintro ⟨b,hb,hcol⟩ <;> refine ⟨b,hb,?_⟩
    · have hbX : b ≠ X := fun hh => hji ((hh ▸ hcol).symm.trans hfX)
      exact (if_neg hbX).symm.trans hcol
    · have hbX : b ≠ X := fun hh => hjk ((hh ▸ hcol).symm.trans hxk)
      exact (if_neg hbX).trans hcol
  constructor
  · intro j hj
    have hh := hjne j hj
    have hjf : j ∈ free M f y := mem_sdiff.mpr
      ⟨mem_univ _,fun hh' => (mem_sdiff.mp hj).2 ((hpres y j hh.1 hh.2).mp hh')⟩
    obtain ⟨z,hz,hu⟩ := hits_reverse hc hy hf hyM hyY hjf (hfY.symm ▸ hkfree)
    exact ⟨z,hz,(hpres z j hh.1 hh.2).mp hu⟩
  · let P := (inc M x).erase X
    have hhit (b : Block) (hb : b ∈ P) : Hits M f x b k := by
      obtain ⟨hbX,hb⟩ := mem_erase.mp hb
      obtain ⟨hbM,hxb⟩ := mem_filter.mp hb
      have hbk : c b ≠ k := fun hh => hbX (used_inj hp x (mem_coe.mpr hb)
        (mem_coe.mpr (mem_filter.mpr ⟨hxM,hxX⟩)) (hh.trans hxk.symm))
      have hbi : c b ≠ i := free_spec hi hbM hxb
      have hfree := unique_shared hk hbM hxb hbk
      have hfb : f b ∈ free M f y := by
        rw [show f b = c b from if_neg hbX]
        exact mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_sdiff.mp hfree).2
          ((hpres y (c b) hbi hbk).mp hh)⟩
      exact hit hc hy hf hbM hxb hkfree hfb
    have hload := support_load h hc hy (hfY ▸ mem_used (c := f) hyM hyY)
      P (erase_subset _ _) hhit
    have hPc : P.card + 1 = deg M x :=
      card_erase_add_one (mem_filter.mpr ⟨hxM,hxX⟩)
    have hsub : support M f k ⊆ support M c k := by
      intro z hz
      obtain ⟨b,hb,hfbk⟩ := mem_image.mp (support_iff.mp hz)
      have hbX : b ≠ X := fun hh => hik (hfX.symm.trans (hh ▸ hfbk))
      exact support_iff.mpr (mem_image.mpr ⟨b,hb,(if_neg hbX).symm.trans hfbk⟩)
    have hXS : X ⊆ support M c k := fun z hz => support_iff.mpr (hxk ▸ mem_used hxM hz)
    have hdis : Disjoint X (support M f k) := by
      rw [disjoint_left]
      intro z hz hs
      obtain ⟨b,hb,hbk⟩ := mem_image.mp (support_iff.mp hs)
      obtain ⟨hbM,hzb⟩ := mem_filter.mp hb
      have hbX : b ≠ X := fun hh => hik (hfX.symm.trans (hh ▸ hbk))
      exact hp b hbM X hxM hbX ⟨z,mem_inter.mpr ⟨hzb,hz⟩⟩
        ((if_neg hbX).symm.trans (hbk.trans hxk.symm))
    have hh := card_le_card (union_subset hXS hsub)
    rw [card_union_of_disjoint hdis] at hh
    change P.card + 1 ≤ (support M f k).card at hload
    change deg M x + X.card ≤ (support M c k).card
    omega

set_option maxHeartbeats 1200000 in
private lemma shared_volume {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hdeg : deg S x + deg S y = 15)
    {c : Block → Fin 12} {k : Fin 12} {X Y : Block}
    (hp : IsProper (S.erase {x,y}) c)
    (hxM : X ∈ S.erase {x,y}) (hyM : Y ∈ S.erase {x,y})
    (hxX : x ∈ X) (hyY : y ∈ Y) (hxk : c X = k) (hyk : c Y = k)
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    (extra : ℕ) (hext : extra ≤ 1)
    (hsatX : extra = 1 → ∀ i ∈ free (S.erase {x,y}) c x, Hits (S.erase {x,y}) c x X i)
    (hsatY : ∀ j ∈ free (S.erase {x,y}) c y, Hits (S.erase {x,y}) c y Y j) :
    let M := S.erase ({x,y} : Block)
    (free M c x).card * (deg M x + extra) +
      (free M c y).card * (deg M y + 1) + (support M c k).card + 2 ≤ volume S := by
  classical
  let e : Block := {x,y}
  let M := S.erase e
  let A := free M c x
  let B := free M c y
  let K : Block := {k}
  let P := (inc M x).erase X
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  have hdx := erase_degree he (mem_insert_self x {y})
  have hdy := erase_degree he (mem_insert_of_mem (mem_singleton_self y))
  have hxsize := free_size hp x
  have hysize := free_size hp y
  have hxk' := hxk ▸ mem_used (c := c) hxM hxX
  have hyk' := hyk ▸ mem_used (c := c) hyM hyY
  have hcov := used_cover hc hy hp
  have hAB : Disjoint A B := disjoint_left.mpr fun i hi hj => by
    rcases mem_union.mp (hcov.symm ▸ mem_univ i) with hx | hy
    · exact (mem_sdiff.mp hi).2 hx
    · exact (mem_sdiff.mp hj).2 hy
  have hABK : Disjoint (A ∪ B) K := disjoint_left.mpr fun i hab hik => by
    obtain rfl := mem_singleton.mp hik
    rcases mem_union.mp hab with hx | hy
    · exact (mem_sdiff.mp hx).2 hxk'
    · exact (mem_sdiff.mp hy).2 hyk'
  have hall : A ∪ B ∪ K = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hABK,card_union_of_disjoint hAB,
      show K.card = 1 from card_singleton _,card_univ,Fintype.card_fin]
    change A.card + deg M x = 12 at hxsize
    change B.card + deg M y = 12 at hysize
    change deg M x + 1 = deg S x at hdx
    change deg M y + 1 = deg S y at hdy
    omega
  have hA (i : Fin 12) (hi : i ∈ A) : deg M x + extra ≤ (support M c i).card := by
    have hiY := (mem_union.mp (hcov.symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
    have hh (b : Block) (hb : b ∈ inc M x) (hbX : b ≠ X) : Hits M c x b i := by
      obtain ⟨hbM,hxb⟩ := mem_filter.mp hb
      have hbk : c b ≠ k := fun hbc => hbX (used_inj hp x (mem_coe.mpr hb)
        (mem_coe.mpr (mem_filter.mpr ⟨hxM,hxX⟩)) (hbc.trans hxk.symm))
      exact hit hc hy hp hbM hxb hi (unique_shared hk hbM hxb hbk)
    by_cases hzero : extra = 0
    · rw [hzero,add_zero]
      have hload := support_load h hc hy hiY P (erase_subset _ _) (fun b hb =>
        hh b (mem_of_mem_erase hb) (mem_erase.mp hb).1)
      have hPc : P.card + 1 = deg M x := card_erase_add_one (mem_filter.mpr ⟨hxM,hxX⟩)
      change P.card + 1 ≤ (support M c i).card at hload
      rwa [hPc] at hload
    · have hone : extra = 1 := by omega
      rw [hone]
      exact support_load h hc hy hiY (inc M x) (Subset.rfl) (fun b hb => by
        by_cases heq : b = X
        · exact heq ▸ hsatX hone i hi
        · exact hh b hb heq)
  have hB (i : Fin 12) (hi : i ∈ B) : deg M y + 1 ≤ (support M c i).card := by
    have hiX := (mem_union.mp (hcov.symm ▸ mem_univ i)).resolve_right (mem_sdiff.mp hi).2
    have hrev := neighbor_rev hy
    rw [← pair_comm y x] at hiX
    have hload := support_load h hc hrev hiX (inc M y) (by rw [pair_comm y x]) (fun b hb => by
      rw [pair_comm y x]
      obtain ⟨hbM,hyb⟩ := mem_filter.mp hb
      by_cases hbk : c b = k
      · have heq := used_inj hp y (mem_coe.mpr hb)
          (mem_coe.mpr (mem_filter.mpr ⟨hyM,hyY⟩)) (hbk.trans hyk.symm)
        exact heq ▸ hsatY i hi
      · exact hits_reverse hc hy hp hbM hyb hi (unique_shared
          (show used M c y ∩ used M c x = {k} by rwa [inter_comm]) hbM hyb hbk))
    rwa [pair_comm y x] at hload
  have hAs := sum_le_sum (s := A) (fun i hi => hA i hi)
  have hBs := sum_le_sum (s := B) (fun i hi => hB i hi)
  rw [sum_const,smul_eq_mul] at hAs hBs
  have hs := sum_support_card hp
  rw [← hall,sum_union hABK,sum_union hAB,show K = {k} from rfl,sum_singleton] at hs
  have hvol := add_sum_erase S (fun b => b.card) he
  rw [card_pair hxy] at hvol
  change 2 + ∑ b ∈ M, b.card = volume S at hvol
  change (∑ i ∈ A, (support M c i).card) + (∑ i ∈ B, (support M c i).card) +
    (support M c k).card = ∑ b ∈ M, b.card at hs
  change A.card * (deg M x + extra) + B.card * (deg M y + 1) + (support M c k).card + 2 ≤ _
  omega

set_option maxHeartbeats 1000000 in
private lemma deficit_impossible {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x)
    (hdeg : (deg S x = 8 ∧ deg S y = 7) ∨ (deg S x = 7 ∧ deg S y = 8))
    {c : Block → Fin 12} {k : Fin 12} {X Y : Block}
    (hp : IsProper (S.erase {x,y}) c)
    (hxM : X ∈ S.erase {x,y}) (hyM : Y ∈ S.erase {x,y})
    (hxX : x ∈ X) (hyY : y ∈ Y) (hxk : c X = k) (hyk : c Y = k)
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c x)
    (hmiss : ¬ Hits (S.erase {x,y}) c x X i) : False := by
  let M := S.erase ({x,y} : Block)
  obtain ⟨hsat,hload⟩ := deficit_transfer h hc hy hp hxM hyM hxX hyY hxk hyk hk hi hmiss
  have hsum : deg S x + deg S y = 15 := by rcases hdeg with hdeg | hdeg <;> omega
  have hvol := shared_volume h hc hy hsum hp hxM hyM hxX hyY hxk hyk hk 0 (by decide)
    (by omega) hsat
  have he := (pair_mem_of_neighbor hy).2
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self x {y})
  have hdy : deg M y + 1 = deg S y :=
    erase_degree he (mem_insert_of_mem (mem_singleton_self y))
  have ha : (free M c x).card + deg M x = 12 := free_size hp x
  have hb : (free M c y).card + deg M y = 12 := free_size hp y
  have hX := Frame.size h X (CriticalCore.sub hc (mem_of_mem_erase hxM))
  have hcap := CriticalCore.volume_le hc
  change (free M c x).card * (deg M x + 0) +
    (free M c y).card * (deg M y + 1) + (support M c k).card + 2 ≤ _ at hvol
  change deg M x + X.card ≤ (support M c k).card at hload
  rcases hdeg with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have h1 : (free M c x).card = 5 := by omega
    have h2 : (free M c y).card = 6 := by omega
    rw [h1,h2] at hvol
    omega
  · have h1 : (free M c x).card = 6 := by omega
    have h2 : (free M c y).card = 5 := by omega
    rw [h1,h2] at hvol
    omega

set_option maxHeartbeats 1100000 in
theorem no_eight_seven {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx : deg S x = 8) (hy7 : deg S y = 7) :
    False := by
  classical
  let e : Block := {x,y}
  let M := S.erase e
  have he := (pair_mem_of_neighbor hy).2
  obtain ⟨c,hp⟩ := CriticalCore.erase_colorable hc e he
  obtain ⟨k,hk⟩ := one_shared hc hy (by omega : deg S x + deg S y = 15) hp
  have hkm : k ∈ used M c x ∩ used M c y := hk.symm ▸ mem_singleton_self k
  obtain ⟨hkx,hky⟩ := mem_inter.mp hkm
  obtain ⟨X,hX,hxk⟩ := mem_image.mp hkx
  obtain ⟨Y,hY,hyk⟩ := mem_image.mp hky
  obtain ⟨hxM,hxX⟩ := mem_filter.mp hX
  obtain ⟨hyM,hyY⟩ := mem_filter.mp hY
  have hsatX (i : Fin 12) (hi : i ∈ free M c x) : Hits M c x X i := by
    by_contra hf
    exact deficit_impossible h hc hy (Or.inl ⟨hx,hy7⟩) hp hxM hyM hxX hyY hxk hyk hk hi hf
  have hsatY (i : Fin 12) (hi : i ∈ free M c y) : Hits M c y Y i := by
    by_contra hf
    have hrev := neighbor_rev hy
    refine deficit_impossible h hc hrev (Or.inr ⟨hy7,hx⟩) (by rwa [pair_comm y x])
      (by rwa [pair_comm y x]) (by rwa [pair_comm y x]) hyY hxX hyk hxk ?_ (i := i) ?_ ?_
    · rw [pair_comm y x, inter_comm]
      exact hk
    · rwa [pair_comm y x]
    · rwa [pair_comm y x]
  have hvol := shared_volume h hc hy (by omega : deg S x + deg S y = 15)
    hp hxM hyM hxX hyY hxk hyk hk 1 (by decide) (fun _ => hsatX) hsatY
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self x {y})
  have hdy : deg M y + 1 = deg S y :=
    erase_degree he (mem_insert_of_mem (mem_singleton_self y))
  have ha : (free M c x).card + deg M x = 12 := free_size hp x
  have hb : (free M c y).card + deg M y = 12 := free_size hp y
  have h1 : (free M c x).card = 5 := by omega
  have h2 : (free M c y).card = 6 := by omega
  have h3 : 2 ≤ (support M c k).card := by
    have hs : X ⊆ support M c k := fun z hz => support_iff.mpr (hxk ▸ mem_used hxM hz)
    exact (Frame.size h X (CriticalCore.sub hc (mem_of_mem_erase hxM))).trans (card_le_card hs)
  have hcap := CriticalCore.volume_le hc
  change (free M c x).card * (deg M x + 1) +
    (free M c y).card * (deg M y + 1) + (support M c k).card + 2 ≤ _ at hvol
  rw [h1,h2] at hvol
  omega


end E19SixCoreNoEightSeven

theorem result :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro L S h hc _ _ _ _ _ _ _ _ hp7 _
  obtain ⟨u, v, huv, he, hu8, hv7⟩ := hp7
  have hv : v ∈ neighbors S u :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm,
      Finset.mem_filter.mpr ⟨he, Finset.card_pair huv⟩⟩
  exact E19SixCoreNoEightSeven.no_eight_seven h hc hv hu8 hv7

end Child0

namespace Child1

/-! First-step Kempe obstruction eliminates every eight-seven pair in the full 35-block frame. -/

open private Block Space Frame CriticalCore E2 neighbors deg inc IsProper
  CriticalCore.sub CriticalCore.uncolorable CriticalCore.erase_colorable
  CriticalCore.volume_le volume
  Frame.linear Frame.size Frame.cover
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open private kempe_color_hits_partner_12
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

namespace E19SixFullNoEightSeven

open Finset
open scoped Classical

private def used (M : Space) (c : Block → Fin 12) (v : Fin 12) : Block :=
  (inc M v).image c

private def free (M : Space) (c : Block → Fin 12) (v : Fin 12) : Block :=
  univ \ used M c v

private lemma used_inj {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    (x : Fin 12) : Set.InjOn c (inc M x : Set Block) := by
  intro a ha b hb heq
  by_contra hne
  obtain ⟨haM, hxa⟩ := mem_filter.mp (mem_coe.mp ha)
  obtain ⟨hbM, hxb⟩ := mem_filter.mp (mem_coe.mp hb)
  exact hp a haM b hbM hne ⟨x, mem_inter.mpr ⟨hxa, hxb⟩⟩ heq

private lemma card_used {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    (x : Fin 12) : (used M c x).card = deg M x :=
  card_image_of_injOn (used_inj hp x)

private lemma mem_used {M : Space} {c : Block → Fin 12} {x : Fin 12}
    {b : Block} (hb : b ∈ M) (hxb : x ∈ b) : c b ∈ used M c x :=
  mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hxb⟩, rfl⟩

private lemma free_spec {M : Space} {c : Block → Fin 12} {x i : Fin 12}
    (hi : i ∈ free M c x) {b : Block} (hb : b ∈ M) (hxb : x ∈ b) : c b ≠ i := by
  intro h
  exact (mem_sdiff.mp hi).2 (h ▸ mem_used hb hxb)


private lemma pair_mem_of_neighbor {S : Space} {v w : Fin 12} (hw : w ∈ neighbors S v) :
    w ≠ v ∧ ({v, w} : Block) ∈ S :=
  ⟨(mem_filter.mp hw).2.1, (mem_filter.mp (mem_filter.mp hw).2.2).1⟩


private lemma free_size {M : Space} {c : Block → Fin 12} (hp : IsProper M c) (x : Fin 12) :
    (free M c x).card + deg M x = 12 := by
  change (univ \ used M c x).card + deg M x = 12
  rw [← card_used hp, card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]

private lemma erase_degree {S : Space} {e : Block} (he : e ∈ S) {x : Fin 12} (hx : x ∈ e) :
    deg (S.erase e) x + 1 = deg S x := by
  have heq : inc (S.erase e) x = (inc S x).erase e := by
    ext b
    simp only [inc, mem_erase, mem_filter]
    tauto
  unfold deg
  rw [heq]
  exact card_erase_add_one (mem_filter.mpr ⟨he, hx⟩)

private lemma used_cover {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c) :
    used (S.erase {x,y}) c x ∪ used (S.erase {x,y}) c y = univ := by
  let e : Block := {x,y}
  let M := S.erase e
  have he : e ∈ S := (pair_mem_of_neighbor hy).2
  have hn : ¬ ∃ f : Block → Fin 12, IsProper (insert e M) f := by
    rw [show insert e M = S from insert_erase he]
    exact CriticalCore.uncolorable hc
  ext i
  simp only [mem_union,mem_univ,iff_true]
  by_contra! h
  have hx' : i ∈ free M c x := mem_sdiff.mpr ⟨mem_univ _,h.1⟩
  have hy' : i ∈ free M c y := mem_sdiff.mpr ⟨mem_univ _,h.2⟩
  exact (kempe_color_hits_partner_12 (pair_mem_of_neighbor hy).1.symm
    (notMem_erase _ _) hn hp (fun _ => free_spec hx') (fun _ => free_spec hy')).1 rfl

private lemma one_shared {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hdeg : deg S x + deg S y = 15)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) :
    ∃ k : Fin 12, used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k} := by
  let M := S.erase ({x,y} : Block)
  have he := (pair_mem_of_neighbor hy).2
  have hh := card_union_add_card_inter (used M c x) (used M c y)
  rw [used_cover hc hy hp,card_univ,Fintype.card_fin,card_used hp,card_used hp] at hh
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self _ _)
  have hdy : deg M y + 1 = deg S y := erase_degree he (mem_insert_of_mem (mem_singleton_self _))
  change 12 + (used M c x ∩ used M c y).card = deg M x + deg M y at hh
  apply card_eq_one.mp
  change (used M c x ∩ used M c y).card = 1
  omega

private def support (M : Space) (c : Block → Fin 12) (i : Fin 12) : Block :=
  (M.filter fun b => c b = i).biUnion id

private lemma support_iff {M : Space} {c : Block → Fin 12} {z i : Fin 12} :
    z ∈ support M c i ↔ i ∈ used M c z := by
  simp only [support,mem_biUnion,mem_filter,id_eq,used,mem_image,inc]
  tauto

private lemma support_card {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    (i : Fin 12) : (support M c i).card = ∑ b ∈ M.filter (fun b => c b = i), b.card := by
  apply card_biUnion
  intro a ha b hb hab
  rw [Function.onFun,disjoint_left]
  intro z hza hzb
  obtain ⟨haM,hai⟩ := mem_filter.mp (mem_coe.mp ha)
  obtain ⟨hbM,hbi⟩ := mem_filter.mp (mem_coe.mp hb)
  exact hp a haM b hbM hab ⟨z,mem_inter.mpr ⟨hza,hzb⟩⟩ (hai.trans hbi.symm)

private lemma sum_support_card {M : Space} {c : Block → Fin 12} (hp : IsProper M c) :
    ∑ i : Fin 12, (support M c i).card = ∑ b ∈ M, b.card := by
  simp only [support_card hp]
  exact sum_fiberwise_of_maps_to (t := univ) (fun _ _ => mem_univ _) _

private lemma frame_unique {L : Space} (h : Frame L) {a b : Block}
    (ha : a ∈ L) (hb : b ∈ L) {x z : Fin 12} (hxz : x ≠ z)
    (hxa : x ∈ a) (hza : z ∈ a) (hxb : x ∈ b) (hzb : z ∈ b) : a = b := by
  by_contra hn
  have hs : ({x,z} : Block) ⊆ a ∩ b := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_inter.mpr ⟨hxa,hxb⟩
    · obtain rfl := mem_singleton.mp hw
      exact mem_inter.mpr ⟨hza,hzb⟩
  have hc := card_le_card hs
  rw [card_pair hxz] at hc
  have hl := Frame.linear h a ha b hb hn
  omega

set_option maxHeartbeats 800000 in
/-- A color needs a distinct point for every block it hits through the
center, in addition to its point at the other endpoint. -/
theorem support_load {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    {i : Fin 12} (hi : i ∈ used (S.erase {x,y}) c y)
    (P : Space) (hP : P ⊆ inc (S.erase {x,y}) x)
    (hHit : ∀ b ∈ P, ∃ z ∈ b.erase x, i ∈ used (S.erase {x,y}) c z) :
    P.card + 1 ≤ (support (S.erase {x,y}) c i).card := by
  classical
  let M := S.erase ({x,y} : Block)
  let U := support M c i
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  have hyU : y ∈ U := support_iff.mpr hi
  choose p hp hp' using hHit
  let f : Block → Fin 12 := fun b => if hb : b ∈ P then p b hb else x
  have hpt (b : Block) (hb : b ∈ P) :
      f b ∈ b.erase x ∧ f b ∈ U := by
    simpa only [f,dif_pos hb] using And.intro (hp b hb) (support_iff.mpr (hp' b hb))
  have hsub : P.image f ⊆ U.erase y := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨hbM,hxb⟩ := mem_filter.mp (hP hb)
    obtain ⟨hzb,hzU⟩ := hpt b hb
    refine mem_erase.mpr ⟨fun heq => ?_,hzU⟩
    have he' : b = ({x,y} : Block) := frame_unique h
      (CriticalCore.sub hc (mem_of_mem_erase hbM)) (CriticalCore.sub hc he) hxy
      hxb (heq ▸ mem_of_mem_erase hzb) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _))
    exact (mem_erase.mp hbM).1 he'
  have hfi : Set.InjOn f (P : Set Block) := by
    intro b hb a ha hba
    have hb' := mem_coe.mp hb
    have ha' := mem_coe.mp ha
    obtain ⟨hbM,hxb⟩ := mem_filter.mp (hP hb')
    obtain ⟨haM,hxa⟩ := mem_filter.mp (hP ha')
    have hzb := (hpt b hb').1
    have hza := (hpt a ha').1
    exact frame_unique h (CriticalCore.sub hc (mem_of_mem_erase hbM))
      (CriticalCore.sub hc (mem_of_mem_erase haM)) (mem_erase.mp hzb).1.symm hxb
      (mem_of_mem_erase hzb) hxa (hba.symm ▸ mem_of_mem_erase hza)
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hfi] at hcard
  have heq := card_erase_add_one hyU
  change P.card + 1 ≤ U.card
  omega


private lemma neighbor_rev {S : Space} {x y : Fin 12} (h : y ∈ neighbors S x) :
    x ∈ neighbors S y := by
  obtain ⟨_,hyx,he⟩ := mem_filter.mp h
  rw [pair_comm x y] at he
  exact mem_filter.mpr ⟨mem_univ _,hyx.symm,he⟩

private lemma hit {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c) {b : Block}
    (hb : b ∈ S.erase {x,y}) (hx : x ∈ b)
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c x)
    (hj : c b ∈ free (S.erase {x,y}) c y) :
    ∃ z ∈ b.erase x, i ∈ used (S.erase {x,y}) c z := by
  have hn : ¬ ∃ f : Block → Fin 12, IsProper (insert {x,y} (S.erase {x,y})) f := by
    rw [insert_erase (pair_mem_of_neighbor hy).2]
    exact CriticalCore.uncolorable hc
  obtain ⟨_,X,hXM,hcX,hxX,_,_,_,_,z,hzX,Z,hZM,hcZ,hzZ⟩ :=
    kempe_color_hits_partner_12 (pair_mem_of_neighbor hy).1.symm (notMem_erase _ _) hn hp
      (fun _ => free_spec hi) (fun _ => free_spec hj)
  have hX : X = b := used_inj hp x
    (mem_coe.mpr (mem_filter.mpr ⟨hXM,hxX⟩))
    (mem_coe.mpr (mem_filter.mpr ⟨hb,hx⟩)) hcX
  exact ⟨z,hX ▸ hzX,hcZ ▸ mem_used hZM hzZ⟩

private lemma unique_shared {M : Space} {c : Block → Fin 12} {x y k : Fin 12}
    (hC : used M c x ∩ used M c y = {k}) {b : Block} (hb : b ∈ M)
    (hx : x ∈ b) (hn : c b ≠ k) : c b ∈ free M c y := by
  refine mem_sdiff.mpr ⟨mem_univ _,fun hy => ?_⟩
  exact hn (mem_singleton.mp (hC ▸ mem_inter.mpr ⟨mem_used hb hx,hy⟩))

private lemma mem_pair_other {x z w : Fin 12} (h : w ∈ ({x,z} : Block)) (hne : w ≠ x) :
    w = z := mem_singleton.mp ((mem_insert.mp h).resolve_left hne)

private def Hits (M : Space) (c : Block → Fin 12) (x : Fin 12)
    (b : Block) (i : Fin 12) : Prop :=
  ∃ z ∈ b.erase x, i ∈ used M c z

private lemma hits_reverse {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c) {b : Block}
    (hb : b ∈ S.erase {x,y}) (hyb : y ∈ b)
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c y)
    (hj : c b ∈ free (S.erase {x,y}) c x) :
    Hits (S.erase {x,y}) c y b i := by
  rw [← pair_comm y x] at hp hb hi hj ⊢
  exact hit hc (neighbor_rev hy) hp hb hyb hi hj

private lemma update_proper {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    {X : Block} {i : Fin 12} (hi : ∀ z ∈ X, i ∈ free M c z) :
    IsProper M (fun b => if b = X then i else c b) := by
  classical
  have havoid (b : Block) (hb : b ∈ M) (h : (X ∩ b).Nonempty) : c b ≠ i := by
    obtain ⟨v,hv⟩ := h
    exact free_spec (hi v (mem_inter.mp hv).1) hb (mem_inter.mp hv).2
  intro a ha b hb hab hint
  change (if a = X then i else c a) ≠ (if b = X then i else c b)
  by_cases haX : a = X
  · rw [if_pos haX, if_neg (haX ▸ hab).symm]
    exact (havoid b hb (haX ▸ hint)).symm
  · by_cases hbX : b = X
    · rw [if_neg haX, if_pos hbX]
      rw [inter_comm, hbX] at hint
      exact havoid a ha hint
    · simpa only [if_neg haX, if_neg hbX] using hp a ha b hb hab hint

private lemma endpoint_separate {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {b : Block}
    (hb : b ∈ S.erase {x,y}) (hx : x ∈ b) : y ∉ b := by
  intro hyb
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  exact (mem_erase.mp hb).1 (frame_unique h
    (CriticalCore.sub hc (mem_of_mem_erase hb)) (CriticalCore.sub hc he) hxy
    hx hyb (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)))

/- If the shared block at the first endpoint can take a missing color, the
other shared block meets every color missing at its endpoint. The old shared
color also covers the first block in addition to its new first-step targets. -/
set_option maxHeartbeats 1000000 in
private lemma deficit_transfer {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    {k : Fin 12} {X Y : Block} (hp : IsProper (S.erase {x,y}) c)
    (hxM : X ∈ S.erase {x,y}) (hyM : Y ∈ S.erase {x,y})
    (hxX : x ∈ X) (hyY : y ∈ Y) (hxk : c X = k) (hyk : c Y = k)
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c x)
    (hmiss : ¬ Hits (S.erase {x,y}) c x X i) :
    (∀ j ∈ free (S.erase {x,y}) c y, Hits (S.erase {x,y}) c y Y j) ∧
      deg (S.erase {x,y}) x + X.card ≤ (support (S.erase {x,y}) c k).card := by
  classical
  let M := S.erase ({x,y} : Block)
  have hik : i ≠ k := fun hh => free_spec hi hxM hxX (hxk.trans hh.symm)
  have hnY : Y ≠ X := fun hh => endpoint_separate h hc hy hxM hxX (hh ▸ hyY)
  let f : Block → Fin 12 := fun b => if b = X then i else c b
  have hfX : f X = i := if_pos rfl
  have hfY : f Y = k := (if_neg hnY).trans hyk
  have hf : IsProper M f := update_proper hp (fun z hz => by
    by_cases hzx : z = x
    · exact hzx.symm ▸ hi
    · exact mem_sdiff.mpr ⟨mem_univ _,fun hh => hmiss ⟨z,mem_erase.mpr ⟨hzx,hz⟩,hh⟩⟩)
  have hkfree : k ∈ free M f x := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hused
    obtain ⟨b,hb,hbk⟩ := mem_image.mp hused
    by_cases hbX : b = X
    · exact hik (hfX.symm.trans (hbX ▸ hbk))
    · have hbc : c b = k := (if_neg hbX).symm.trans hbk
      exact hbX (used_inj hp x (mem_coe.mpr hb)
        (mem_coe.mpr (mem_filter.mpr ⟨hxM,hxX⟩)) (hbc.trans hxk.symm))
  have hjne (j : Fin 12) (hj : j ∈ free M c y) : j ≠ i ∧ j ≠ k := by
    refine ⟨fun hji => ?_, fun hjk => free_spec hj hyM hyY (hyk.trans hjk.symm)⟩
    rcases mem_union.mp (used_cover hc hy hp ▸ mem_univ i) with hu | hu
    · exact (mem_sdiff.mp hi).2 hu
    · exact (mem_sdiff.mp hj).2 (hji.symm ▸ hu)
  have hpres (z j : Fin 12) (hji : j ≠ i) (hjk : j ≠ k) :
      j ∈ used M f z ↔ j ∈ used M c z := by
    simp only [used,mem_image]
    constructor <;> rintro ⟨b,hb,hcol⟩ <;> refine ⟨b,hb,?_⟩
    · have hbX : b ≠ X := fun hh => hji ((hh ▸ hcol).symm.trans hfX)
      exact (if_neg hbX).symm.trans hcol
    · have hbX : b ≠ X := fun hh => hjk ((hh ▸ hcol).symm.trans hxk)
      exact (if_neg hbX).trans hcol
  constructor
  · intro j hj
    have hh := hjne j hj
    have hjf : j ∈ free M f y := mem_sdiff.mpr
      ⟨mem_univ _,fun hh' => (mem_sdiff.mp hj).2 ((hpres y j hh.1 hh.2).mp hh')⟩
    obtain ⟨z,hz,hu⟩ := hits_reverse hc hy hf hyM hyY hjf (hfY.symm ▸ hkfree)
    exact ⟨z,hz,(hpres z j hh.1 hh.2).mp hu⟩
  · let P := (inc M x).erase X
    have hhit (b : Block) (hb : b ∈ P) : Hits M f x b k := by
      obtain ⟨hbX,hb⟩ := mem_erase.mp hb
      obtain ⟨hbM,hxb⟩ := mem_filter.mp hb
      have hbk : c b ≠ k := fun hh => hbX (used_inj hp x (mem_coe.mpr hb)
        (mem_coe.mpr (mem_filter.mpr ⟨hxM,hxX⟩)) (hh.trans hxk.symm))
      have hbi : c b ≠ i := free_spec hi hbM hxb
      have hfree := unique_shared hk hbM hxb hbk
      have hfb : f b ∈ free M f y := by
        rw [show f b = c b from if_neg hbX]
        exact mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_sdiff.mp hfree).2
          ((hpres y (c b) hbi hbk).mp hh)⟩
      exact hit hc hy hf hbM hxb hkfree hfb
    have hload := support_load h hc hy (hfY ▸ mem_used (c := f) hyM hyY)
      P (erase_subset _ _) hhit
    have hPc : P.card + 1 = deg M x :=
      card_erase_add_one (mem_filter.mpr ⟨hxM,hxX⟩)
    have hsub : support M f k ⊆ support M c k := by
      intro z hz
      obtain ⟨b,hb,hfbk⟩ := mem_image.mp (support_iff.mp hz)
      have hbX : b ≠ X := fun hh => hik (hfX.symm.trans (hh ▸ hfbk))
      exact support_iff.mpr (mem_image.mpr ⟨b,hb,(if_neg hbX).symm.trans hfbk⟩)
    have hXS : X ⊆ support M c k := fun z hz => support_iff.mpr (hxk ▸ mem_used hxM hz)
    have hdis : Disjoint X (support M f k) := by
      rw [disjoint_left]
      intro z hz hs
      obtain ⟨b,hb,hbk⟩ := mem_image.mp (support_iff.mp hs)
      obtain ⟨hbM,hzb⟩ := mem_filter.mp hb
      have hbX : b ≠ X := fun hh => hik (hfX.symm.trans (hh ▸ hbk))
      exact hp b hbM X hxM hbX ⟨z,mem_inter.mpr ⟨hzb,hz⟩⟩
        ((if_neg hbX).symm.trans (hbk.trans hxk.symm))
    have hh := card_le_card (union_subset hXS hsub)
    rw [card_union_of_disjoint hdis] at hh
    change P.card + 1 ≤ (support M f k).card at hload
    change deg M x + X.card ≤ (support M c k).card
    omega

set_option maxHeartbeats 1200000 in
private lemma shared_volume {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hdeg : deg S x + deg S y = 15)
    {c : Block → Fin 12} {k : Fin 12} {X Y : Block}
    (hp : IsProper (S.erase {x,y}) c)
    (hxM : X ∈ S.erase {x,y}) (hyM : Y ∈ S.erase {x,y})
    (hxX : x ∈ X) (hyY : y ∈ Y) (hxk : c X = k) (hyk : c Y = k)
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    (extra : ℕ) (hext : extra ≤ 1)
    (hsatX : extra = 1 → ∀ i ∈ free (S.erase {x,y}) c x, Hits (S.erase {x,y}) c x X i)
    (hsatY : ∀ j ∈ free (S.erase {x,y}) c y, Hits (S.erase {x,y}) c y Y j) :
    let M := S.erase ({x,y} : Block)
    (free M c x).card * (deg M x + extra) +
      (free M c y).card * (deg M y + 1) + (support M c k).card + 2 ≤ volume S := by
  classical
  let e : Block := {x,y}
  let M := S.erase e
  let A := free M c x
  let B := free M c y
  let K : Block := {k}
  let P := (inc M x).erase X
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  have hdx := erase_degree he (mem_insert_self x {y})
  have hdy := erase_degree he (mem_insert_of_mem (mem_singleton_self y))
  have hxsize := free_size hp x
  have hysize := free_size hp y
  have hxk' := hxk ▸ mem_used (c := c) hxM hxX
  have hyk' := hyk ▸ mem_used (c := c) hyM hyY
  have hcov := used_cover hc hy hp
  have hAB : Disjoint A B := disjoint_left.mpr fun i hi hj => by
    rcases mem_union.mp (hcov.symm ▸ mem_univ i) with hx | hy
    · exact (mem_sdiff.mp hi).2 hx
    · exact (mem_sdiff.mp hj).2 hy
  have hABK : Disjoint (A ∪ B) K := disjoint_left.mpr fun i hab hik => by
    obtain rfl := mem_singleton.mp hik
    rcases mem_union.mp hab with hx | hy
    · exact (mem_sdiff.mp hx).2 hxk'
    · exact (mem_sdiff.mp hy).2 hyk'
  have hall : A ∪ B ∪ K = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hABK,card_union_of_disjoint hAB,
      show K.card = 1 from card_singleton _,card_univ,Fintype.card_fin]
    change A.card + deg M x = 12 at hxsize
    change B.card + deg M y = 12 at hysize
    change deg M x + 1 = deg S x at hdx
    change deg M y + 1 = deg S y at hdy
    omega
  have hA (i : Fin 12) (hi : i ∈ A) : deg M x + extra ≤ (support M c i).card := by
    have hiY := (mem_union.mp (hcov.symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
    have hh (b : Block) (hb : b ∈ inc M x) (hbX : b ≠ X) : Hits M c x b i := by
      obtain ⟨hbM,hxb⟩ := mem_filter.mp hb
      have hbk : c b ≠ k := fun hbc => hbX (used_inj hp x (mem_coe.mpr hb)
        (mem_coe.mpr (mem_filter.mpr ⟨hxM,hxX⟩)) (hbc.trans hxk.symm))
      exact hit hc hy hp hbM hxb hi (unique_shared hk hbM hxb hbk)
    by_cases hzero : extra = 0
    · rw [hzero,add_zero]
      have hload := support_load h hc hy hiY P (erase_subset _ _) (fun b hb =>
        hh b (mem_of_mem_erase hb) (mem_erase.mp hb).1)
      have hPc : P.card + 1 = deg M x := card_erase_add_one (mem_filter.mpr ⟨hxM,hxX⟩)
      change P.card + 1 ≤ (support M c i).card at hload
      rwa [hPc] at hload
    · have hone : extra = 1 := by omega
      rw [hone]
      exact support_load h hc hy hiY (inc M x) (Subset.rfl) (fun b hb => by
        by_cases heq : b = X
        · exact heq ▸ hsatX hone i hi
        · exact hh b hb heq)
  have hB (i : Fin 12) (hi : i ∈ B) : deg M y + 1 ≤ (support M c i).card := by
    have hiX := (mem_union.mp (hcov.symm ▸ mem_univ i)).resolve_right (mem_sdiff.mp hi).2
    have hrev := neighbor_rev hy
    rw [← pair_comm y x] at hiX
    have hload := support_load h hc hrev hiX (inc M y) (by rw [pair_comm y x]) (fun b hb => by
      rw [pair_comm y x]
      obtain ⟨hbM,hyb⟩ := mem_filter.mp hb
      by_cases hbk : c b = k
      · have heq := used_inj hp y (mem_coe.mpr hb)
          (mem_coe.mpr (mem_filter.mpr ⟨hyM,hyY⟩)) (hbk.trans hyk.symm)
        exact heq ▸ hsatY i hi
      · exact hits_reverse hc hy hp hbM hyb hi (unique_shared
          (show used M c y ∩ used M c x = {k} by rwa [inter_comm]) hbM hyb hbk))
    rwa [pair_comm y x] at hload
  have hAs := sum_le_sum (s := A) (fun i hi => hA i hi)
  have hBs := sum_le_sum (s := B) (fun i hi => hB i hi)
  rw [sum_const,smul_eq_mul] at hAs hBs
  have hs := sum_support_card hp
  rw [← hall,sum_union hABK,sum_union hAB,show K = {k} from rfl,sum_singleton] at hs
  have hvol := add_sum_erase S (fun b => b.card) he
  rw [card_pair hxy] at hvol
  change 2 + ∑ b ∈ M, b.card = volume S at hvol
  change (∑ i ∈ A, (support M c i).card) + (∑ i ∈ B, (support M c i).card) +
    (support M c k).card = ∑ b ∈ M, b.card at hs
  change A.card * (deg M x + extra) + B.card * (deg M y + 1) + (support M c k).card + 2 ≤ _
  omega

set_option maxHeartbeats 1000000 in
private lemma deficit_impossible {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x)
    (hdeg : (deg S x = 8 ∧ deg S y = 7) ∨ (deg S x = 7 ∧ deg S y = 8))
    {c : Block → Fin 12} {k : Fin 12} {X Y : Block}
    (hp : IsProper (S.erase {x,y}) c)
    (hxM : X ∈ S.erase {x,y}) (hyM : Y ∈ S.erase {x,y})
    (hxX : x ∈ X) (hyY : y ∈ Y) (hxk : c X = k) (hyk : c Y = k)
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c x)
    (hmiss : ¬ Hits (S.erase {x,y}) c x X i) : False := by
  let M := S.erase ({x,y} : Block)
  obtain ⟨hsat,hload⟩ := deficit_transfer h hc hy hp hxM hyM hxX hyY hxk hyk hk hi hmiss
  have hsum : deg S x + deg S y = 15 := by rcases hdeg with hdeg | hdeg <;> omega
  have hvol := shared_volume h hc hy hsum hp hxM hyM hxX hyY hxk hyk hk 0 (by decide)
    (by omega) hsat
  have he := (pair_mem_of_neighbor hy).2
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self x {y})
  have hdy : deg M y + 1 = deg S y :=
    erase_degree he (mem_insert_of_mem (mem_singleton_self y))
  have ha : (free M c x).card + deg M x = 12 := free_size hp x
  have hb : (free M c y).card + deg M y = 12 := free_size hp y
  have hX := Frame.size h X (CriticalCore.sub hc (mem_of_mem_erase hxM))
  have hcap := CriticalCore.volume_le hc
  change (free M c x).card * (deg M x + 0) +
    (free M c y).card * (deg M y + 1) + (support M c k).card + 2 ≤ _ at hvol
  change deg M x + X.card ≤ (support M c k).card at hload
  rcases hdeg with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have h1 : (free M c x).card = 5 := by omega
    have h2 : (free M c y).card = 6 := by omega
    rw [h1,h2] at hvol
    omega
  · have h1 : (free M c x).card = 6 := by omega
    have h2 : (free M c y).card = 5 := by omega
    rw [h1,h2] at hvol
    omega

set_option maxHeartbeats 1100000 in
theorem no_eight_seven {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx : deg S x = 8) (hy7 : deg S y = 7) :
    False := by
  classical
  let e : Block := {x,y}
  let M := S.erase e
  have he := (pair_mem_of_neighbor hy).2
  obtain ⟨c,hp⟩ := CriticalCore.erase_colorable hc e he
  obtain ⟨k,hk⟩ := one_shared hc hy (by omega : deg S x + deg S y = 15) hp
  have hkm : k ∈ used M c x ∩ used M c y := hk.symm ▸ mem_singleton_self k
  obtain ⟨hkx,hky⟩ := mem_inter.mp hkm
  obtain ⟨X,hX,hxk⟩ := mem_image.mp hkx
  obtain ⟨Y,hY,hyk⟩ := mem_image.mp hky
  obtain ⟨hxM,hxX⟩ := mem_filter.mp hX
  obtain ⟨hyM,hyY⟩ := mem_filter.mp hY
  have hsatX (i : Fin 12) (hi : i ∈ free M c x) : Hits M c x X i := by
    by_contra hf
    exact deficit_impossible h hc hy (Or.inl ⟨hx,hy7⟩) hp hxM hyM hxX hyY hxk hyk hk hi hf
  have hsatY (i : Fin 12) (hi : i ∈ free M c y) : Hits M c y Y i := by
    by_contra hf
    have hrev := neighbor_rev hy
    refine deficit_impossible h hc hrev (Or.inr ⟨hy7,hx⟩) (by rwa [pair_comm y x])
      (by rwa [pair_comm y x]) (by rwa [pair_comm y x]) hyY hxX hyk hxk ?_ (i := i) ?_ ?_
    · rw [pair_comm y x, inter_comm]
      exact hk
    · rwa [pair_comm y x]
    · rwa [pair_comm y x]
  have hvol := shared_volume h hc hy (by omega : deg S x + deg S y = 15)
    hp hxM hyM hxX hyY hxk hyk hk 1 (by decide) (fun _ => hsatX) hsatY
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self x {y})
  have hdy : deg M y + 1 = deg S y :=
    erase_degree he (mem_insert_of_mem (mem_singleton_self y))
  have ha : (free M c x).card + deg M x = 12 := free_size hp x
  have hb : (free M c y).card + deg M y = 12 := free_size hp y
  have h1 : (free M c x).card = 5 := by omega
  have h2 : (free M c y).card = 6 := by omega
  have h3 : 2 ≤ (support M c k).card := by
    have hs : X ⊆ support M c k := fun z hz => support_iff.mpr (hxk ▸ mem_used hxM hz)
    exact (Frame.size h X (CriticalCore.sub hc (mem_of_mem_erase hxM))).trans (card_le_card hs)
  have hcap := CriticalCore.volume_le hc
  change (free M c x).card * (deg M x + 1) +
    (free M c y).card * (deg M y + 1) + (support M c k).card + 2 ≤ _ at hvol
  rw [h1,h2] at hvol
  omega


end E19SixFullNoEightSeven

theorem result :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro L h hc _ _ _ _ _ _ hp7 _ _ _
  obtain ⟨u, v, huv, he, hu8, hv7⟩ := hp7
  have hv : v ∈ neighbors L u :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm,
      Finset.mem_filter.mpr ⟨he, Finset.card_pair huv⟩⟩
  exact E19SixFullNoEightSeven.no_eight_seven h hc hv hu8 hv7

end Child1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.main Child0.result Child1.result
