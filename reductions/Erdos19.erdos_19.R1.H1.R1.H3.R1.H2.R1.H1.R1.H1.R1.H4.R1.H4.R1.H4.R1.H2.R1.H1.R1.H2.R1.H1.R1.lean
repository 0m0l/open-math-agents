import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2.R1.H1.R1` (Fano K7 core + deg5/n0=2/H=0 closers)
-/

namespace E19H23Fano

open Finset E19BatchAEngine E19H1Infra E19H1Closers1
open scoped Classical

/-- In a linear 3-uniform family with `d_3 <= 5`, any 7-clique `K7` has max degree `<= 3`. -/
lemma fano_clique7_deg_le3 (L : Finset (Finset (Fin 13)))
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hd5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
    (K7 : Finset (Finset (Fin 13)))
    (hK7_sub : K7 ⊆ L.filter fun b => 3 ≤ b.card)
    (hK7_card : K7.card = 7)
    (hK7_cliq : ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (v : Fin 13) :
    (K7.filter fun b => v ∈ b).card ≤ 3 := by
  let L3 := L.filter fun b => 3 ≤ b.card
  have hle5 : (K7.filter fun b => v ∈ b).card ≤ 5 :=
    (card_le_card (filter_subset_filter _ hK7_sub)).trans (hd5 v)
  have hex_miss : ∃ b ∈ K7, v ∉ b := by
    by_contra hall
    push Not at hall
    have heq : K7.filter (fun b => v ∈ b) = K7 := filter_true_of_mem hall
    rw [heq, hK7_card] at hle5; omega
  obtain ⟨b, hbK7, hvnb⟩ := hex_miss
  have hb3' : b.card = 3 := by
    have h1 := (mem_filter.mp (hK7_sub hbK7)).2
    have h2 := hb3 b (mem_filter.mp (hK7_sub hbK7)).1
    omega
  have hex_pt : ∀ a ∈ K7.filter fun t => v ∈ t, ∃ x ∈ b, x ∈ a := fun a ha => by
    obtain ⟨x, hx⟩ := hK7_cliq a (mem_filter.mp ha).1 b hbK7
    exact ⟨x, (mem_inter.mp hx).2, (mem_inter.mp hx).1⟩
  have hinj : Set.InjOn (fun a => if h : a ∈ K7.filter fun t => v ∈ t then (hex_pt a h).choose else v)
      (K7.filter fun t => v ∈ t : Set (Finset (Fin 13))) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have ha₁' : a₁ ∈ K7.filter fun t => v ∈ t := ha₁
    have ha₂' : a₂ ∈ K7.filter fun t => v ∈ t := ha₂
    simp only [dif_pos ha₁', dif_pos ha₂'] at heq
    set x := (hex_pt a₁ ha₁').choose
    have hx_b : x ∈ b := (hex_pt a₁ ha₁').choose_spec.1
    have hx_a1 : x ∈ a₁ := (hex_pt a₁ ha₁').choose_spec.2
    have hx_a2 : x ∈ a₂ := heq ▸ (hex_pt a₂ ha₂').choose_spec.2
    have hxv : x ≠ v := fun h => hvnb (h ▸ hx_b)
    by_contra hne
    have hsub : ({v, x} : Finset (Fin 13)) ⊆ a₁ ∩ a₂ :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha₁').2, (mem_filter.mp ha₂').2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx_a1, hx_a2⟩))
    have hle := (card_le_card hsub).trans (hlin a₁ (mem_filter.mp (hK7_sub (mem_filter.mp ha₁').1)).1
      a₂ (mem_filter.mp (hK7_sub (mem_filter.mp ha₂').1)).1 hne)
    rw [card_pair hxv.symm] at hle; omega
  have himg : (K7.filter fun t => v ∈ t).image
      (fun a => if h : a ∈ K7.filter fun t => v ∈ t then (hex_pt a h).choose else v) ⊆ b := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    simp only [dif_pos ha]
    exact (hex_pt a ha).choose_spec.1
  calc (K7.filter fun t => v ∈ t).card
      = ((K7.filter fun t => v ∈ t).image
          (fun a => if h : a ∈ K7.filter fun t => v ∈ t then (hex_pt a h).choose else v)).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ b.card := card_le_card himg
    _ = 3 := hb3'

/-- Any 7-clique `K7` in a linear 3-uniform family with `d_3 <= 5` is a Fano plane `PG(2,2)` on 7 vertices:
`VF = K7.biUnion id` has card 7, every `v ∈ VF` has `d_{K7}(v) = 3`, and every pair in `VF` lies in `K7`. -/
lemma fano_structure_of_clique7 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hd5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
    (K7 : Finset (Finset (Fin 13)))
    (hK7_sub : K7 ⊆ L.filter fun b => 3 ≤ b.card)
    (hK7_card : K7.card = 7)
    (hK7_cliq : ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty) :
    let VF := K7.biUnion id
    VF.card = 7 ∧
    (∀ v ∈ VF, (K7.filter fun b => v ∈ b).card = 3) ∧
    (∀ u ∈ VF, ∀ w ∈ VF, u ≠ w → ∃ a ∈ K7, u ∈ a ∧ w ∈ a) := by
  intro VF
  have hd_le3 : ∀ v : Fin 13, (K7.filter fun b => v ∈ b).card ≤ 3 :=
    fano_clique7_deg_le3 L hsize hlin hb3 hd5 K7 hK7_sub hK7_card hK7_cliq
  have ha_card3 : ∀ a ∈ K7, a.card = 3 := fun a ha => by
    have h1 := (mem_filter.mp (hK7_sub ha)).2
    have h2 := hb3 a (mem_filter.mp (hK7_sub ha)).1
    omega
  -- Pick a0 ∈ K7; show every b ∈ K7 \ {a0} meets a0 in 1 vertex, forcing each x ∈ a0 to have d_{K7}(x) = 3.
  obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < K7.card)
  have ha0_c : a0.card = 3 := ha_card3 a0 ha0
  have hsum_a0 : ∑ v ∈ a0, ((K7.erase a0).filter fun b => v ∈ b).card = 6 := by
    calc ∑ v ∈ a0, ((K7.erase a0).filter fun b => v ∈ b).card
        = ∑ v ∈ a0, ∑ b ∈ K7.erase a0, if v ∈ b then 1 else 0 :=
            sum_congr rfl fun v _ => by rw [card_filter]
      _ = ∑ b ∈ K7.erase a0, ∑ v ∈ a0, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ K7.erase a0, (a0 ∩ b).card := sum_congr rfl fun b _ => by
            rw [← card_filter]; congr 1
      _ = ∑ _b ∈ K7.erase a0, 1 := sum_congr rfl fun b hb => by
            have hpos : 1 ≤ (a0 ∩ b).card := card_pos.mpr (hK7_cliq a0 ha0 b (mem_of_mem_erase hb))
            have hle1 : (a0 ∩ b).card ≤ 1 := hlin a0 (mem_filter.mp (hK7_sub ha0)).1
              b (mem_filter.mp (hK7_sub (mem_of_mem_erase hb))).1 (ne_of_mem_erase hb).symm
            omega
      _ = 6 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem ha0, hK7_card]
  have ha0_deg2 : ∀ v ∈ a0, ((K7.erase a0).filter fun b => v ∈ b).card = 2 := by
    have hle2 : ∀ v ∈ a0, ((K7.erase a0).filter fun b => v ∈ b).card ≤ 2 := fun v hv => by
      have h1 := hd_le3 v
      have hsp : (K7.filter fun b => v ∈ b) = insert a0 ((K7.erase a0).filter fun b => v ∈ b) := by
        ext b; simp only [mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨hb, hvb⟩; by_cases h : b = a0
          · exact Or.inl h
          · exact Or.inr ⟨⟨h, hb⟩, hvb⟩
        · rintro (rfl | ⟨⟨_, hb⟩, hvb⟩)
          · exact ⟨ha0, hv⟩
          · exact ⟨hb, hvb⟩
      have hnot : a0 ∉ (K7.erase a0).filter fun b => v ∈ b := by simp
      rw [hsp, card_insert_of_notMem hnot] at h1; omega
    intro v hv
    by_contra hne
    have hlt : ((K7.erase a0).filter fun b => v ∈ b).card < 2 := by have := hle2 v hv; omega
    have hsum_lt : ∑ w ∈ a0, ((K7.erase a0).filter fun b => w ∈ b).card < ∑ _w ∈ a0, 2 :=
      sum_lt_sum (fun w hw => hle2 w hw) ⟨v, hv, hlt⟩
    rw [sum_const, smul_eq_mul, ha0_c] at hsum_lt; omega
  -- Pick x ∈ a0; the 3 triples through x cover 3 + 2 + 2 = 7 vertices S7, and EVERY b ∈ K7 lies in S7!
  obtain ⟨x, hxa0⟩ := card_pos.mp (by omega : 0 < a0.card)
  let Kx := (K7.erase a0).filter fun b => x ∈ b
  have hKx_c : Kx.card = 2 := ha0_deg2 x hxa0
  obtain ⟨b1, b2, hb12, hKx_eq⟩ := card_eq_two.mp hKx_c
  have hb1_mem : b1 ∈ Kx := hKx_eq ▸ mem_insert_self b1 {b2}
  have hb2_mem : b2 ∈ Kx := hKx_eq ▸ mem_insert_of_mem (mem_singleton_self b2)
  have hb1K : b1 ∈ K7 := mem_of_mem_erase (mem_filter.mp hb1_mem).1
  have hb2K : b2 ∈ K7 := mem_of_mem_erase (mem_filter.mp hb2_mem).1
  have hb1_ne : b1 ≠ a0 := ne_of_mem_erase (mem_filter.mp hb1_mem).1
  have hb2_ne : b2 ≠ a0 := ne_of_mem_erase (mem_filter.mp hb2_mem).1
  have hxb1 : x ∈ b1 := (mem_filter.mp hb1_mem).2
  have hxb2 : x ∈ b2 := (mem_filter.mp hb2_mem).2
  let S7 := a0 ∪ b1 ∪ b2
  have hS7_le7 : S7.card ≤ 7 := by
    have h1 : (a0 ∪ b1).card ≤ 5 := by
      have hu := card_union_add_card_inter a0 b1
      have hi : 1 ≤ (a0 ∩ b1).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxa0, hxb1⟩⟩
      rw [ha0_c, ha_card3 b1 hb1K] at hu; omega
    have hu2 := card_union_add_card_inter (a0 ∪ b1) b2
    have hi2 : 1 ≤ ((a0 ∪ b1) ∩ b2).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_union_left _ hxa0, hxb2⟩⟩
    rw [ha_card3 b2 hb2K] at hu2; change (a0 ∪ b1 ∪ b2).card ≤ 7; omega
  have hVF_sub : VF ⊆ S7 := by
    intro w hw
    obtain ⟨c, hcK7, hwc⟩ := mem_biUnion.mp hw
    by_cases hca0 : c = a0
    · subst hca0; exact mem_union_left _ (mem_union_left _ hwc)
    · by_cases hcb1 : c = b1
      · subst hcb1; exact mem_union_left _ (mem_union_right _ hwc)
      · by_cases hcb2 : c = b2
        · subst hcb2; exact mem_union_right _ hwc
        · -- c ∉ {a0, b1, b2}, so x ∉ c! Hence c meets a0, b1, b2 in 3 distinct vertices, so c ⊆ S7!
          have hxnc : x ∉ c := by
            intro hxc
            have hcKx : c ∈ Kx := mem_filter.mpr ⟨mem_erase.mpr ⟨hca0, hcK7⟩, hxc⟩
            rw [hKx_eq] at hcKx; simp only [mem_insert, mem_singleton] at hcKx
            exact hcKx.elim hcb1 hcb2
          obtain ⟨u0, hu0⟩ := hK7_cliq c hcK7 a0 ha0
          obtain ⟨u1, hu1⟩ := hK7_cliq c hcK7 b1 hb1K
          obtain ⟨u2, hu2⟩ := hK7_cliq c hcK7 b2 hb2K
          have hu0_ne_u1 : u0 ≠ u1 := fun h => by
            subst h
            have hsub : ({x, u0} : Finset (Fin 13)) ⊆ a0 ∩ b1 :=
              insert_subset (mem_inter.mpr ⟨hxa0, hxb1⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hu0).2, (mem_inter.mp hu1).2⟩))
            have hxu0 : x ≠ u0 := fun hx => hxnc (hx ▸ (mem_inter.mp hu0).1)
            have hle := (card_le_card hsub).trans (hlin a0 (mem_filter.mp (hK7_sub ha0)).1
              b1 (mem_filter.mp (hK7_sub hb1K)).1 hb1_ne.symm)
            rw [card_pair hxu0] at hle; omega
          have hu0_ne_u2 : u0 ≠ u2 := fun h => by
            subst h
            have hsub : ({x, u0} : Finset (Fin 13)) ⊆ a0 ∩ b2 :=
              insert_subset (mem_inter.mpr ⟨hxa0, hxb2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hu0).2, (mem_inter.mp hu2).2⟩))
            have hxu0 : x ≠ u0 := fun hx => hxnc (hx ▸ (mem_inter.mp hu0).1)
            have hle := (card_le_card hsub).trans (hlin a0 (mem_filter.mp (hK7_sub ha0)).1
              b2 (mem_filter.mp (hK7_sub hb2K)).1 hb2_ne.symm)
            rw [card_pair hxu0] at hle; omega
          have hu1_ne_u2 : u1 ≠ u2 := fun h => by
            subst h
            have hsub : ({x, u1} : Finset (Fin 13)) ⊆ b1 ∩ b2 :=
              insert_subset (mem_inter.mpr ⟨hxb1, hxb2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hu1).2, (mem_inter.mp hu2).2⟩))
            have hxu1 : x ≠ u1 := fun hx => hxnc (hx ▸ (mem_inter.mp hu1).1)
            have hle := (card_le_card hsub).trans (hlin b1 (mem_filter.mp (hK7_sub hb1K)).1
              b2 (mem_filter.mp (hK7_sub hb2K)).1 hb12)
            rw [card_pair hxu1] at hle; omega
          have hc_eq : c = {u0, u1, u2} := (eq_of_subset_of_card_le
            (insert_subset (mem_inter.mp hu0).1 (insert_subset (mem_inter.mp hu1).1
              (singleton_subset_iff.mpr (mem_inter.mp hu2).1)))
            (by
            rw [ha_card3 c hcK7, card_insert_of_notMem (by
              intro h; rcases mem_insert.mp h with h1 | h2
              · exact hu0_ne_u1 h1
              · exact hu0_ne_u2 (mem_singleton.mp h2)), card_pair hu1_ne_u2])).symm
          rw [hc_eq] at hwc
          rcases mem_insert.mp hwc with rfl | hwc'
          · exact mem_union_left _ (mem_union_left _ (mem_inter.mp hu0).2)
          · rcases mem_insert.mp hwc' with rfl | hwc''
            · exact mem_union_left _ (mem_union_right _ (mem_inter.mp hu1).2)
            · exact (mem_singleton.mp hwc'') ▸ mem_union_right _ (mem_inter.mp hu2).2
  have hsum_VF : ∑ v ∈ VF, (K7.filter fun b => v ∈ b).card = 21 := by
    calc ∑ v ∈ VF, (K7.filter fun b => v ∈ b).card
        = ∑ v ∈ VF, ∑ b ∈ K7, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
      _ = ∑ b ∈ K7, ∑ v ∈ VF, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ K7, b.card := sum_congr rfl fun b hb => by
            rw [← card_filter]; congr 1; ext v
            simp only [mem_filter, and_iff_right_iff_imp]
            exact fun hvb => mem_biUnion.mpr ⟨b, hb, hvb⟩
      _ = ∑ _b ∈ K7, 3 := sum_congr rfl ha_card3
      _ = 21 := by rw [sum_const, smul_eq_mul, hK7_card]
  have hVF_le7 : VF.card ≤ 7 := (card_le_card hVF_sub).trans hS7_le7
  have hVF_ge7 : 7 ≤ VF.card := by
    have hle : ∑ v ∈ VF, (K7.filter fun b => v ∈ b).card ≤ ∑ _v ∈ VF, 3 :=
      sum_le_sum fun v _ => hd_le3 v
    rw [hsum_VF, sum_const, smul_eq_mul] at hle; omega
  have hVF_card : VF.card = 7 := by omega
  have hdeg3 : ∀ v ∈ VF, (K7.filter fun b => v ∈ b).card = 3 := by
    intro v hv
    by_contra hne
    have hlt : (K7.filter fun b => v ∈ b).card < 3 := by have := hd_le3 v; omega
    have hsum_lt : ∑ w ∈ VF, (K7.filter fun b => w ∈ b).card < ∑ _w ∈ VF, 3 :=
      sum_lt_sum (fun w _ => hd_le3 w) ⟨v, hv, hlt⟩
    rw [hsum_VF, sum_const, smul_eq_mul, hVF_card] at hsum_lt; omega
  refine ⟨hVF_card, hdeg3, fun u hu w hw huw => ?_⟩
  let Ku := K7.filter fun b => u ∈ b
  have hpw : (Ku : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase u) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun z hza hzb => ?_
    have hsub : ({u, z} : Finset (Fin 13)) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp (hK7_sub (mem_filter.mp ha).1)).1
      b (mem_filter.mp (hK7_sub (mem_filter.mp hb).1)).1 hne)
    rw [card_pair (mem_erase.mp hza).1.symm] at hle; omega
  have hbi_sub : Ku.biUnion (fun b => b.erase u) ⊆ VF.erase u := fun z hz => by
    obtain ⟨b, hb, hzb⟩ := mem_biUnion.mp hz
    exact mem_erase.mpr ⟨(mem_erase.mp hzb).1, mem_biUnion.mpr ⟨b, (mem_filter.mp hb).1, (mem_erase.mp hzb).2⟩⟩
  have hbi_card : (Ku.biUnion fun b => b.erase u).card = 6 := by
    rw [card_biUnion hpw]
    calc ∑ b ∈ Ku, (b.erase u).card
        = ∑ _b ∈ Ku, 2 := sum_congr rfl fun b hb => by
            rw [card_erase_of_mem (mem_filter.mp hb).2, ha_card3 b (mem_filter.mp hb).1]
      _ = 6 := by rw [sum_const, smul_eq_mul, hdeg3 u hu]
  have hbi_eq : Ku.biUnion (fun b => b.erase u) = VF.erase u :=
    eq_of_subset_of_card_le hbi_sub (by rw [card_erase_of_mem hu, hVF_card, hbi_card])
  have hw_bi : w ∈ Ku.biUnion fun b => b.erase u := hbi_eq ▸ mem_erase.mpr ⟨huw.symm, hw⟩
  obtain ⟨a, haKu, hwa⟩ := mem_biUnion.mp hw_bi
  exact ⟨a, (mem_filter.mp haKu).1, (mem_filter.mp haKu).2, (mem_erase.mp hwa).2⟩

/-- Every triple outside `K7` meets `VF` in at most 1 vertex, hence meets `univ \ VF` in at least 2. -/
lemma fano_out_inter_le1 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (K7 : Finset (Finset (Fin 13)))
    (hK7_sub : K7 ⊆ L.filter fun b => 3 ≤ b.card)
    (hpair_cov : ∀ u ∈ K7.biUnion id, ∀ w ∈ K7.biUnion id, u ≠ w → ∃ a ∈ K7, u ∈ a ∧ w ∈ a)
    (t : Finset (Fin 13)) (htL3 : t ∈ L.filter fun b => 3 ≤ b.card) (htnot : t ∉ K7) :
    (t ∩ K7.biUnion id).card ≤ 1 ∧ 2 ≤ (t ∩ (Finset.univ \ K7.biUnion id)).card := by
  let VF := K7.biUnion id
  have hle1 : (t ∩ VF).card ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ (t ∩ VF).card := by omega
    obtain ⟨u, hu, w, hw, huw⟩ := one_lt_card.mp (by omega : 1 < (t ∩ VF).card)
    obtain ⟨a, haK7, hua, hwa⟩ := hpair_cov u (mem_inter.mp hu).2 w (mem_inter.mp hw).2 huw
    have hne : t ≠ a := fun h => htnot (h ▸ haK7)
    have hsub : ({u, w} : Finset (Fin 13)) ⊆ t ∩ a :=
      insert_subset (mem_inter.mpr ⟨(mem_inter.mp hu).1, hua⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw).1, hwa⟩))
    have hle := (card_le_card hsub).trans (hlin t (mem_filter.mp htL3).1 a (mem_filter.mp (hK7_sub haK7)).1 hne)
    rw [card_pair huw] at hle; omega
  have ht3 : t.card = 3 := by
    have h1 := (mem_filter.mp htL3).2
    have h2 := hb3 t (mem_filter.mp htL3).1; omega
  have hsp : (t ∩ VF).card + (t ∩ (Finset.univ \ VF)).card = t.card := by
    have hdisj : Disjoint (t ∩ VF) (t ∩ (Finset.univ \ VF)) :=
      disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    rw [← card_union_of_disjoint hdisj]
    congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
    tauto
  exact ⟨hle1, by change 2 ≤ (t ∩ (Finset.univ \ VF)).card; omega⟩

/-- Hall-7 coloring of `L3` extending a Fano 7-clique `K7`: `|Out| ∈ {5, 6}`, every `t ∈ Out` gets a distinct
color in `Fin 7` disjoint from its Fano line, so every color class `S c` has size `3` (`⊆ VF`) or `6`. -/
lemma fano_hall7_coloring (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hge12 : 12 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hle13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hd5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
    (K7 : Finset (Finset (Fin 13)))
    (hK7_sub : K7 ⊆ L.filter fun b => 3 ≤ b.card)
    (hK7_card : K7.card = 7)
    (hK7_cliq : ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let VF := K7.biUnion id
    ∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧
      (∀ c : Fin 7, (S c).card = 3 ∨ (S c).card = 6) ∧
      (∀ c : Fin 7, (S c).card = 3 → S c ⊆ VF) ∧
      (∀ c : Fin 7, (S c).card = 6 → ∃ t ∈ L3 \ K7, S c \ VF = t \ VF ∧ (S c \ VF).card ≥ 2) ∧
      (Finset.univ.filter fun c : Fin 7 => (S c).card = 6).card = (L3 \ K7).card ∧
      (∀ v : Fin 13, v ∉ VF → (Finset.univ.filter fun c : Fin 7 => v ∈ S c).card =
        (L3.filter fun b => v ∈ b).card) := by
  intro L3 VF
  obtain ⟨hVF_c, hVF_deg3, hpair_cov⟩ :=
    fano_structure_of_clique7 L hsize hlin hb3 hd5 K7 hK7_sub hK7_card hK7_cliq
  have ha_card3 : ∀ a ∈ L3, a.card = 3 := fun a ha => by
    have h1 := (mem_filter.mp ha).2
    have h2 := hb3 a (mem_filter.mp ha).1; omega
  let Out := L3 \ K7
  have hOut_card : Out.card = L3.card - 7 := by
    rw [card_sdiff_of_subset hK7_sub, hK7_card]
  have hOut_ge5 : 5 ≤ Out.card := by change 12 ≤ L3.card at hge12; omega
  have hOut_le6 : Out.card ≤ 6 := by change L3.card ≤ 13 at hle13; omega
  -- Enumerate K7 by Fin 7
  have hK7_fintype : Fintype.card ↑K7 = 7 := by rw [Fintype.card_coe, hK7_card]
  let eF : Fin 7 ≃ ↑K7 := (Fintype.equivFinOfCardEq hK7_fintype).symm
  -- Available colors for t ∈ Out: those c : Fin 7 with Disjoint t (eF c).1
  let availF : Finset (Fin 13) → Finset (Fin 7) := fun t =>
    Finset.univ.filter fun c : Fin 7 => Disjoint t (eF c).1
  have havail_ge4 : ∀ t ∈ Out, 4 ≤ (availF t).card := by
    intro t ht
    obtain ⟨htL3, htnot⟩ := mem_sdiff.mp ht
    have hle1 := (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov t htL3 htnot).1
    -- At most 3 colors c have (t ∩ (eF c).1).Nonempty
    have hhit_le3 : (Finset.univ.filter fun c : Fin 7 => ¬ Disjoint t (eF c).1).card ≤ 3 := by
      by_cases hem : (t ∩ VF).Nonempty
      · obtain ⟨x, hx⟩ := hem
        have hteq : t ∩ VF = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by rw [card_singleton]; exact hle1)).symm
        have hsub : (Finset.univ.filter fun c : Fin 7 => ¬ Disjoint t (eF c).1) ⊆
            Finset.univ.filter fun c : Fin 7 => x ∈ (eF c).1 := by
          intro c hc
          obtain ⟨y, hy⟩ := not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hc).2
          have hyVF : y ∈ t ∩ VF := mem_inter.mpr ⟨(mem_inter.mp hy).1,
            mem_biUnion.mpr ⟨(eF c).1, (eF c).2, (mem_inter.mp hy).2⟩⟩
          rw [hteq, mem_singleton] at hyVF
          exact mem_filter.mpr ⟨mem_univ c, hyVF ▸ (mem_inter.mp hy).2⟩
        have hcard_x : (Finset.univ.filter fun c : Fin 7 => x ∈ (eF c).1).card = 3 := by
          calc (Finset.univ.filter fun c : Fin 7 => x ∈ (eF c).1).card
              = (K7.filter fun b => x ∈ b).card := by
                  refine card_bij (fun c _ => (eF c).1)
                    (fun c hc => mem_filter.mpr ⟨(eF c).2, (mem_filter.mp hc).2⟩)
                    (fun c₁ _ c₂ _ h => eF.injective (Subtype.ext h))
                    (fun b hb => ⟨eF.symm ⟨b, (mem_filter.mp hb).1⟩,
                      mem_filter.mpr ⟨mem_univ _, by simp [(mem_filter.mp hb).2]⟩, by simp⟩)
            _ = 3 := hVF_deg3 x (mem_inter.mp hx).2
        exact (card_le_card hsub).trans (le_of_eq hcard_x)
      · have h0 : (Finset.univ.filter fun c : Fin 7 => ¬ Disjoint t (eF c).1).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro c hc
          obtain ⟨y, hy⟩ := not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hc).2
          exact hem ⟨y, mem_inter.mpr ⟨(mem_inter.mp hy).1,
            mem_biUnion.mpr ⟨(eF c).1, (eF c).2, (mem_inter.mp hy).2⟩⟩⟩
        omega
    have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 7))) (p := fun c => Disjoint t (eF c).1)
    rw [card_univ, Fintype.card_fin] at hsp
    change (availF t).card + _ = 7 at hsp; omega
  -- Hall's condition on Out → Fin 7
  have hHall : ∀ U : Finset ↑Out, U.card ≤ (U.biUnion fun t => availF t.1).card := by
    intro U
    by_cases hU0 : U.card = 0
    · omega
    · by_cases hU4 : U.card ≤ 4
      · obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < U.card)
        have hsub : availF t0.1 ⊆ U.biUnion (fun t : ↑Out => availF t.1) := subset_biUnion_of_mem (fun t : ↑Out => availF t.1) ht0
        exact hU4.trans ((havail_ge4 t0.1 t0.2).trans (card_le_card hsub))
      · -- 5 <= U.card <= 6
        have hU5 : 5 ≤ U.card := by omega
        by_contra hlt
        have hbi_le5 : (U.biUnion fun t => availF t.1).card ≤ 5 := by
          have hU6 : U.card ≤ 6 := (card_le_card (subset_univ U)).trans (by rw [card_univ, Fintype.card_coe]; exact hOut_le6)
          omega
        let Miss := Finset.univ \ (U.biUnion fun t => availF t.1)
        have hMiss_ge2 : 2 ≤ Miss.card := by
          have hsd := card_sdiff_add_card_inter (Finset.univ : Finset (Fin 7)) (U.biUnion fun t => availF t.1)
          rw [univ_inter, card_univ, Fintype.card_fin] at hsd
          change 2 ≤ (Finset.univ \ U.biUnion fun t => availF t.1).card; omega
        obtain ⟨c1, hc1, c2, hc2, hc12⟩ := one_lt_card.mp (by omega : 1 < Miss.card)
        have hf12 : (eF c1).1 ≠ (eF c2).1 := fun h => hc12 (eF.injective (Subtype.ext h))
        obtain ⟨x, hx12⟩ := hK7_cliq (eF c1).1 (eF c1).2 (eF c2).1 (eF c2).2
        have h12_eq : (eF c1).1 ∩ (eF c2).1 = {x} := (eq_of_subset_of_card_le
          (singleton_subset_iff.mpr hx12)
          (by
            rw [card_singleton]
            exact hlin (eF c1).1 (mem_filter.mp (hK7_sub (eF c1).2)).1
              (eF c2).1 (mem_filter.mp (hK7_sub (eF c2).2)).1 hf12)).symm
        -- Every t ∈ U fails both c1 and c2, so t hits both eF c1 and eF c2, hence x ∈ t!
        have hx_all : ∀ t ∈ U, x ∈ t.1 := by
          intro t htU
          have hnc1 : c1 ∉ availF t.1 := fun h => (mem_sdiff.mp hc1).2 (mem_biUnion.mpr ⟨t, htU, h⟩)
          have hnc2 : c2 ∉ availF t.1 := fun h => (mem_sdiff.mp hc2).2 (mem_biUnion.mpr ⟨t, htU, h⟩)
          obtain ⟨y1, hy1⟩ := not_disjoint_iff_nonempty_inter.mp (fun h => hnc1 (mem_filter.mpr ⟨mem_univ c1, h⟩))
          obtain ⟨y2, hy2⟩ := not_disjoint_iff_nonempty_inter.mp (fun h => hnc2 (mem_filter.mpr ⟨mem_univ c2, h⟩))
          have hy1VF : y1 ∈ t.1 ∩ VF := mem_inter.mpr ⟨(mem_inter.mp hy1).1,
            mem_biUnion.mpr ⟨(eF c1).1, (eF c1).2, (mem_inter.mp hy1).2⟩⟩
          have hy2VF : y2 ∈ t.1 ∩ VF := mem_inter.mpr ⟨(mem_inter.mp hy2).1,
            mem_biUnion.mpr ⟨(eF c2).1, (eF c2).2, (mem_inter.mp hy2).2⟩⟩
          have hle1 := (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov t.1
            (mem_sdiff.mp t.2).1 (mem_sdiff.mp t.2).2).1
          have hy12 : y1 = y2 := by
            by_contra hne
            have h2 := card_le_card (insert_subset hy1VF (singleton_subset_iff.mpr hy2VF))
            rw [card_pair hne] at h2; change (t.1 ∩ VF).card ≤ 1 at hle1; omega
          have hy1_in : y1 ∈ (eF c1).1 ∩ (eF c2).1 :=
            mem_inter.mpr ⟨(mem_inter.mp hy1).2, hy12 ▸ (mem_inter.mp hy2).2⟩
          rw [h12_eq, mem_singleton] at hy1_in
          exact hy1_in ▸ (mem_inter.mp hy1).1
        -- So d_3(x) >= d_{K7}(x) + U.card >= 3 + 5 = 8 > 5!
        have hxVF : x ∈ VF := mem_biUnion.mpr ⟨(eF c1).1, (eF c1).2, (mem_inter.mp hx12).1⟩
        let Uval := U.image (fun t : ↑Out => t.1)
        have hUval_c : Uval.card = U.card := card_image_of_injective U Subtype.val_injective
        have hdisj : Disjoint (K7.filter fun b => x ∈ b) Uval := disjoint_left.mpr fun b hb1 hb2 => by
          obtain ⟨t, _, rfl⟩ := mem_image.mp hb2
          exact (mem_sdiff.mp t.2).2 (mem_filter.mp hb1).1
        have hsub : (K7.filter fun b => x ∈ b) ∪ Uval ⊆ L3.filter fun b => x ∈ b :=
          union_subset (filter_subset_filter _ hK7_sub) (fun b hb => by
            obtain ⟨t, htU, rfl⟩ := mem_image.mp hb
            exact mem_filter.mpr ⟨(mem_sdiff.mp t.2).1, hx_all t htU⟩)
        have hle := (card_le_card hsub).trans (hd5 x)
        rw [card_union_of_disjoint hdisj, hVF_deg3 x hxVF, hUval_c] at hle; omega
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun t : ↑Out => availF t.1)).mp hHall
  -- Build c3 and S
  let c3 : ↑L3 → Fin 7 := fun A =>
    if h : A.1 ∈ K7 then eF.symm ⟨A.1, h⟩ else g ⟨A.1, mem_sdiff.mpr ⟨A.2, h⟩⟩
  let S : Fin 7 → Finset (Fin 13) := fun c =>
    (eF c).1 ∪ if h : ∃ t : ↑Out, g t = c then h.choose.1 else ∅
  have hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro A B hAB hinter heq
    dsimp only [c3] at heq
    by_cases hA : A.1 ∈ K7 <;> by_cases hB : B.1 ∈ K7
    · rw [dif_pos hA, dif_pos hB] at heq
      exact hAB (Subtype.ext (congrArg (fun z : ↑K7 => z.1) (eF.symm.injective heq)))
    · rw [dif_pos hA, dif_neg hB] at heq
      have hdisj := (mem_filter.mp (hg_mem ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩)).2
      rw [← heq, Equiv.apply_symm_apply] at hdisj
      obtain ⟨x, hx⟩ := hinter
      exact disjoint_left.mp hdisj (mem_inter.mp hx).2 (mem_inter.mp hx).1
    · rw [dif_neg hA, dif_pos hB] at heq
      have hdisj := (mem_filter.mp (hg_mem ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩)).2
      rw [heq, Equiv.apply_symm_apply] at hdisj
      obtain ⟨x, hx⟩ := hinter
      exact disjoint_left.mp hdisj (mem_inter.mp hx).1 (mem_inter.mp hx).2
    · rw [dif_neg hA, dif_neg hB] at heq
      exact hAB (Subtype.ext (congrArg (fun z : ↑Out => z.1) (hg_inj heq)))
  have hS_cov : ∀ A : ↑L3, A.1 ⊆ S (c3 A) := by
    intro A
    dsimp only [c3, S]
    by_cases hA : A.1 ∈ K7
    · rw [dif_pos hA, Equiv.apply_symm_apply]; exact subset_union_left
    · rw [dif_neg hA]
      have hex : ∃ t : ↑Out, g t = g ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩ := ⟨⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩, rfl⟩
      rw [dif_pos hex]
      have hch : hex.choose = ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩ := hg_inj hex.choose_spec
      rw [hch]; exact subset_union_right
  have hS_card : ∀ c : Fin 7, (S c).card = 3 ∨ (S c).card = 6 := by
    intro c
    dsimp only [S]
    by_cases hex : ∃ t : ↑Out, g t = c
    · rw [dif_pos hex]
      have hdisj : Disjoint (eF c).1 hex.choose.1 := by
        have h := (mem_filter.mp (hg_mem hex.choose)).2
        rw [hex.choose_spec] at h; exact h.symm
      rw [card_union_of_disjoint hdisj, ha_card3 _ (hK7_sub (eF c).2), ha_card3 _ (mem_sdiff.mp hex.choose.2).1]
      exact Or.inr rfl
    · rw [dif_neg hex, union_empty, ha_card3 _ (hK7_sub (eF c).2)]
      exact Or.inl rfl
  have hS_3 : ∀ c : Fin 7, (S c).card = 3 → S c ⊆ VF := by
    intro c hc3_c
    dsimp only [S] at hc3_c ⊢
    by_cases hex : ∃ t : ↑Out, g t = c
    · rw [dif_pos hex] at hc3_c
      have hdisj : Disjoint (eF c).1 hex.choose.1 := by
        have h := (mem_filter.mp (hg_mem hex.choose)).2; rw [hex.choose_spec] at h; exact h.symm
      rw [card_union_of_disjoint hdisj, ha_card3 _ (hK7_sub (eF c).2),
          ha_card3 _ (mem_sdiff.mp hex.choose.2).1] at hc3_c; omega
    · rw [dif_neg hex, union_empty]
      exact fun x hx => mem_biUnion.mpr ⟨(eF c).1, (eF c).2, hx⟩
  have hS_6_iff : ∀ c : Fin 7, (S c).card = 6 ↔ ∃ t : ↑Out, g t = c := by
    intro c; constructor
    · intro h6; by_contra hno; dsimp only [S] at h6
      rw [dif_neg hno, union_empty, ha_card3 _ (hK7_sub (eF c).2)] at h6; omega
    · intro hex; dsimp only [S]; rw [dif_pos hex]
      have hdisj : Disjoint (eF c).1 hex.choose.1 := by
        have h := (mem_filter.mp (hg_mem hex.choose)).2; rw [hex.choose_spec] at h; exact h.symm
      rw [card_union_of_disjoint hdisj, ha_card3 _ (hK7_sub (eF c).2),
          ha_card3 _ (mem_sdiff.mp hex.choose.2).1]
  have hS_6 : ∀ c : Fin 7, (S c).card = 6 → ∃ t ∈ Out, S c \ VF = t \ VF ∧ (S c \ VF).card ≥ 2 := by
    intro c h6
    have hex := (hS_6_iff c).mp h6
    refine ⟨hex.choose.1, hex.choose.2, ?_, ?_⟩
    · ext x; dsimp only [S]; rw [dif_pos hex]; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h1 | h2, hnvf⟩
        · exact absurd (mem_biUnion.mpr ⟨(eF c).1, (eF c).2, h1⟩) hnvf
        · exact ⟨h2, hnvf⟩
      · rintro ⟨h2, hnvf⟩; exact ⟨Or.inr h2, hnvf⟩
    · have hge2 := (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov hex.choose.1
        (mem_sdiff.mp hex.choose.2).1 (mem_sdiff.mp hex.choose.2).2).2
      have heq : S c \ VF = hex.choose.1 ∩ (Finset.univ \ VF) := by
        ext x; dsimp only [S]; rw [dif_pos hex]; simp only [mem_sdiff, mem_union, mem_inter, mem_univ, true_and]
        constructor
        · rintro ⟨h1 | h2, hnvf⟩
          · exact absurd (mem_biUnion.mpr ⟨(eF c).1, (eF c).2, h1⟩) hnvf
          · exact ⟨h2, hnvf⟩
        · rintro ⟨h2, hnvf⟩; exact ⟨Or.inr h2, hnvf⟩
      rw [heq]; exact hge2
  have hs6_card : (Finset.univ.filter fun c : Fin 7 => (S c).card = 6).card = Out.card := by
    calc (Finset.univ.filter fun c : Fin 7 => (S c).card = 6).card
        = (Finset.univ.image g).card := by
            congr 1; ext c; simp only [mem_filter, mem_univ, true_and, mem_image, hS_6_iff]
      _ = (Finset.univ : Finset ↑Out).card := card_image_of_injective _ hg_inj
      _ = Out.card := by rw [card_univ, Fintype.card_coe]
  have hv_cnt : ∀ v : Fin 13, v ∉ VF → (Finset.univ.filter fun c : Fin 7 => v ∈ S c).card =
      (L3.filter fun b => v ∈ b).card := by
    intro v hnvf
    refine card_bij
      (fun c hc => ((hS_6_iff c).mp (by
        rcases hS_card c with h3 | h6
        · exact absurd (hS_3 c h3 (mem_filter.mp hc).2) hnvf
        · exact h6)).choose.1)
      (fun c hc => by
        have h6 : (S c).card = 6 := by
          rcases hS_card c with h3 | h6
          · exact absurd (hS_3 c h3 (mem_filter.mp hc).2) hnvf
          · exact h6
        have hex := (hS_6_iff c).mp h6
        have hvS := (mem_filter.mp hc).2
        dsimp only [S] at hvS; rw [dif_pos hex] at hvS
        rcases mem_union.mp hvS with h1 | h2
        · exact absurd (mem_biUnion.mpr ⟨(eF c).1, (eF c).2, h1⟩) hnvf
        · exact mem_filter.mpr ⟨(mem_sdiff.mp hex.choose.2).1, h2⟩)
      (fun c₁ h1 c₂ h2 heq => by
        have h61 : (S c₁).card = 6 := (hS_card c₁).resolve_left fun h3 => hnvf (hS_3 c₁ h3 (mem_filter.mp h1).2)
        have h62 : (S c₂).card = 6 := (hS_card c₂).resolve_left fun h3 => hnvf (hS_3 c₂ h3 (mem_filter.mp h2).2)
        have hsub : ((hS_6_iff c₁).mp h61).choose = ((hS_6_iff c₂).mp h62).choose := Subtype.ext heq
        rw [← ((hS_6_iff c₁).mp h61).choose_spec, ← ((hS_6_iff c₂).mp h62).choose_spec, hsub])
      (fun b hb => by
        obtain ⟨hbL3, hvb⟩ := mem_filter.mp hb
        have hbnotK : b ∉ K7 := fun hbK => hnvf (mem_biUnion.mpr ⟨b, hbK, hvb⟩)
        let t : ↑Out := ⟨b, mem_sdiff.mpr ⟨hbL3, hbnotK⟩⟩
        have h6 : (S (g t)).card = 6 := (hS_6_iff (g t)).mpr ⟨t, rfl⟩
        have hvS : v ∈ S (g t) := by
          dsimp only [S]; rw [dif_pos ⟨t, rfl⟩]
          have hch : (⟨t, rfl⟩ : ∃ t' : ↑Out, g t' = g t).choose = t :=
            hg_inj (⟨t, rfl⟩ : ∃ t' : ↑Out, g t' = g t).choose_spec
          exact mem_union_right _ (hch.symm ▸ hvb)
        refine ⟨g t, mem_filter.mpr ⟨mem_univ _, hvS⟩, ?_⟩
        exact congrArg Subtype.val (hg_inj ((hS_6_iff (g t)).mp h6).choose_spec))
  exact ⟨c3, S, hc3, hS_cov, hS_card, hS_3, hS_6, hs6_card, hv_cnt⟩



/-- Exact `avail` identity for `n_4 = 0`: for any `v ∉ Sc`,
`avail(v, Sc) + |Sc| = (12 - 2*d_3(v)) + |(N_3(v) ∩ Sc)|`. -/
lemma avail_exact_n4_zero (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (Sc : Finset (Fin 13)) (v : Fin 13) (hvSc : v ∉ Sc) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let d3v := (L3.filter fun b => v ∈ b).card
    let N3v := (L3.filter fun b => v ∈ b).biUnion fun b => b.erase v
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e Sc).card + Sc.card =
      (12 - 2 * d3v) + (N3v ∩ Sc).card := by
  intro L3 d3v N3v
  have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
  change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * d3v = 12 at h12
  let E2v := L.filter fun e => e.card = 2 ∧ v ∈ e
  let N2v := E2v.biUnion fun e => e.erase v
  have hpw : (E2v : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e.erase v) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v, x} : Finset (Fin 13)) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2.2, (mem_filter.mp hb).2.2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hN2_card : N2v.card = E2v.card := by
    rw [card_biUnion hpw]
    calc ∑ e ∈ E2v, (e.erase v).card
        = ∑ _e ∈ E2v, 1 := sum_congr rfl fun e he => by
            rw [card_erase_of_mem (mem_filter.mp he).2.2, (mem_filter.mp he).2.1]
      _ = E2v.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hdisj23 : Disjoint N2v N3v := disjoint_left.mpr fun x hx2 hx3 => by
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx2
    obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp hx3
    have hne : e ≠ b := fun h => by
      have h1 := (mem_filter.mp he).2.1
      have h2 := (mem_filter.mp (mem_filter.mp hb).1).2
      rw [h] at h1; omega
    have hsub : ({v, x} : Finset (Fin 13)) ⊆ e ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp he).2.2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxe).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans
      (hlin e (mem_filter.mp he).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
    rw [card_pair (mem_erase.mp hxe).1.symm] at hle; omega
  have hun23 : N2v ∪ N3v = Finset.univ.erase v := by
    ext x; simp only [mem_union, mem_erase, mem_univ, and_true]
    constructor
    · rintro (h2 | h3)
      · obtain ⟨_, _, hx⟩ := mem_biUnion.mp h2; exact (mem_erase.mp hx).1
      · obtain ⟨_, _, hx⟩ := mem_biUnion.mp h3; exact (mem_erase.mp hx).1
    · intro hxv
      obtain ⟨e, heL, hve, hxe⟩ := hcov v x hxv.symm
      have he2 := hsize e heL
      have he3 := hb3 e heL
      by_cases hc2 : e.card = 2
      · exact Or.inl (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨heL, hc2, hve⟩, mem_erase.mpr ⟨hxv, hxe⟩⟩)
      · exact Or.inr (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heL, by omega⟩, hve⟩,
          mem_erase.mpr ⟨hxv, hxe⟩⟩)
  have hbi_eq : (E2v.filter fun e => Disjoint e Sc).biUnion (fun e => e.erase v) = N2v \ Sc := by
    ext x; simp only [mem_biUnion, mem_filter, mem_sdiff, mem_erase]
    constructor
    · rintro ⟨e, ⟨he, hdisj⟩, hxv, hxe⟩
      exact ⟨mem_biUnion.mpr ⟨e, he, mem_erase.mpr ⟨hxv, hxe⟩⟩, disjoint_left.mp hdisj hxe⟩
    · rintro ⟨hxN2, hxnot⟩
      obtain ⟨e, he, hxe_er⟩ := mem_biUnion.mp hxN2
      obtain ⟨hxv, hxe⟩ := mem_erase.mp hxe_er
      refine ⟨e, ⟨he, disjoint_left.mpr fun y hye hySc => ?_⟩, hxv, hxe⟩
      have he_eq : e = {v, x} := (eq_of_subset_of_card_le
        (insert_subset (mem_filter.mp he).2.2 (singleton_subset_iff.mpr hxe))
        (by rw [card_pair hxv.symm, (mem_filter.mp he).2.1])).symm
      rw [he_eq] at hye
      rcases mem_insert.mp hye with rfl | hyx
      · exact hvSc hySc
      · exact hxnot (mem_singleton.mp hyx ▸ hySc)
  have hav_eq : (E2v.filter fun e => Disjoint e Sc).card = (N2v \ Sc).card := by
    have hpw' : ((E2v.filter fun e => Disjoint e Sc) : Set (Finset (Fin 13))).PairwiseDisjoint
        (fun e => e.erase v) := fun a ha b hb hne =>
      hpw (mem_filter.mp ha).1 (mem_filter.mp hb).1 hne
    rw [← hbi_eq, card_biUnion hpw']
    calc (E2v.filter fun e => Disjoint e Sc).card
        = ∑ _e ∈ E2v.filter fun e => Disjoint e Sc, 1 := by rw [sum_const, smul_eq_mul, mul_one]
      _ = ∑ e ∈ E2v.filter fun e => Disjoint e Sc, (e.erase v).card := sum_congr rfl fun e he => by
            rw [card_erase_of_mem (mem_filter.mp (mem_filter.mp he).1).2.2,
                (mem_filter.mp (mem_filter.mp he).1).2.1]
  have hSc_part : Sc.card = (N2v ∩ Sc).card + (N3v ∩ Sc).card := by
    have hdisj' : Disjoint (N2v ∩ Sc) (N3v ∩ Sc) := hdisj23.mono inter_subset_left inter_subset_left
    rw [← card_union_of_disjoint hdisj']
    congr 1; ext x; simp only [mem_union, mem_inter]
    constructor
    · intro hxSc
      have hxv : x ≠ v := fun h => hvSc (h ▸ hxSc)
      have hxun : x ∈ N2v ∪ N3v := hun23.symm ▸ mem_erase.mpr ⟨hxv, mem_univ x⟩
      rcases mem_union.mp hxun with h2 | h3
      · exact Or.inl ⟨h2, hxSc⟩
      · exact Or.inr ⟨h3, hxSc⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hsd := card_sdiff_add_card_inter N2v Sc
  change E2v.card + 2 * d3v = 12 at h12
  change (E2v.filter fun e => Disjoint e Sc).card + Sc.card = _
  rw [hav_eq, hSc_part]; omega

/-- Corollary: if `v ∉ Sc` and `w ∈ Sc` shares a triple with `v`, then `avail(v, Sc) + |Sc| ≥ 13 - 2*d_3(v)`. -/
lemma avail_ge_add_one_of_mem_N3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (Sc : Finset (Fin 13)) (v w : Fin 13) (hvSc : v ∉ Sc) (hwSc : w ∈ Sc)
    (b : Finset (Fin 13)) (hbL3 : b ∈ L.filter fun t => 3 ≤ t.card) (hvb : v ∈ b) (hwb : w ∈ b) :
    13 - 2 * ((L.filter fun t => 3 ≤ t.card).filter fun t => v ∈ t).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e Sc).card + Sc.card := by
  have hex := avail_exact_n4_zero L hsize hlin hcov hb3 Sc v hvSc
  dsimp only at hex
  have hvw : w ≠ v := fun h => hvSc (h ▸ hwSc)
  have hwN3 : w ∈ (((L.filter fun t => 3 ≤ t.card).filter fun t => v ∈ t).biUnion fun t => t.erase v) ∩ Sc :=
    mem_inter.mpr ⟨mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hbL3, hvb⟩, mem_erase.mpr ⟨hvw, hwb⟩⟩, hwSc⟩
  have hpos : 1 ≤ ((((L.filter fun t => 3 ≤ t.card).filter fun t => v ∈ t).biUnion fun t => t.erase v) ∩ Sc).card :=
    card_pos.mpr ⟨w, hwN3⟩
  have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
  omega

/-- Generic `hscore_cnt` helpers for explicit finite steps. -/
lemma score_cnt_of_ge (At : Finset (Fin 13)) (sc : Fin 13 → ℕ) (m : ℕ)
    (hcard : At.card ≤ m) (hge : ∀ v ∈ At, m ≤ sc v) :
    ∀ b : ℕ, (At.filter fun v => sc v ≤ b).card ≤ b := by
  intro b
  by_cases hbm : b < m
  · have h0 : (At.filter fun v => sc v ≤ b).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro v hv
      have := hge v (mem_filter.mp hv).1
      have := (mem_filter.mp hv).2; omega
    omega
  · exact (card_le_card (filter_subset _ _)).trans (by omega)

lemma score_cnt_of_ge_one_high (At : Finset (Fin 13)) (sc : Fin 13 → ℕ) (m : ℕ) (vhi : Fin 13)
    (hcard : At.card ≤ m + 1) (hvhi : vhi ∈ At) (hge : ∀ v ∈ At, m ≤ sc v) (hhi : m + 1 ≤ sc vhi) :
    ∀ b : ℕ, (At.filter fun v => sc v ≤ b).card ≤ b := by
  intro b
  by_cases hbm : b < m
  · have h0 : (At.filter fun v => sc v ≤ b).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro v hv; have := hge v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
    omega
  · by_cases hbe : b = m
    · rw [hbe]
      have hsub : At.filter (fun v => sc v ≤ m) ⊆ At.erase vhi := fun v hv =>
        mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvhi]; omega)
    · exact (card_le_card (filter_subset _ _)).trans (by omega)

/-- Fast helper: an explicit `Fin 7 → Fin 5 → Bool` table with an injection `v : Fin 5 → Fin 13`
and `cols : Fin 7 → Fin 7` immediately verifies `hneed_eq`, `hscore_le`, and `hscore_cnt` by `decide`! -/
lemma close_of_explicit_k7_table (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    (cols : Fin 7 → Fin 7) (hcols_inj : Function.Injective cols)
    (v : Fin 5 → Fin 13) (hv_inj : Function.Injective v)
    (hother_ge3 : ∀ x : Fin 13, (∀ i : Fin 5, x ≠ v i) →
      3 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card)
    (tab : Fin 7 → Fin 5 → Bool)
    (lb : Fin 7 → Fin 5 → ℕ)
    (hneed_tab : ∀ i : Fin 5,
      let d3i := ((L.filter fun b => 3 ≤ b.card).filter fun b => v i ∈ b).card
      (Finset.univ.filter fun t : Fin 7 => tab t i = true).card =
        if d3i ≤ 2 then 7 - 2 * d3i - (if i = 0 then 1 else 0) else 0)
    (hlb_ok : ∀ t : Fin 7, ∀ i : Fin 5, tab t i = true →
      lb t i ≤ ((L.filter fun e => e.card = 2 ∧ v i ∈ e).filter fun e => Disjoint e (S (cols t))).card)
    (htab_stair : ∀ t : Fin 7, ∀ b : ℕ, b < 5 →
      (Finset.univ.filter fun i : Fin 5 => tab t i = true ∧
        lb t i - (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ tab t' i = true).card ≤ b).card ≤ b)
    (htab_pos : ∀ t : Fin 7, ∀ i : Fin 5, tab t i = true →
      (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ tab t' i = true).card ≤ lb t i) :
    False := by
  let A : Fin 7 → Finset (Fin 13) := fun t => (Finset.univ.filter fun i : Fin 5 => tab t i = true).image v
  have hmemA : ∀ t : Fin 7, ∀ i : Fin 5, v i ∈ A t ↔ tab t i = true := fun t i => by
    simp only [A, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hji⟩ => hv_inj hji ▸ hj, fun h => ⟨i, h, rfl⟩⟩
  have hneed_eq : ∀ x : Fin 13,
      let d3x := ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card
      let needx := if d3x ≤ 2 then 7 - 2 * d3x - (if x = v 0 then 1 else 0) else 0
      (Finset.univ.filter fun t : Fin 7 => x ∈ A t).card = needx := by
    intro x
    by_cases hex : ∃ i : Fin 5, x = v i
    · obtain ⟨i, rfl⟩ := hex
      have hcnt : (Finset.univ.filter fun t : Fin 7 => v i ∈ A t) =
          Finset.univ.filter fun t : Fin 7 => tab t i = true := by
        ext t; simp only [mem_filter, mem_univ, true_and, hmemA]
      dsimp only
      have hi0 : (v i = v 0) ↔ (i = 0) := ⟨fun h => hv_inj h, fun h => h ▸ rfl⟩
      rw [hcnt, hneed_tab i]; simp only [hi0]
    · push Not at hex
      have h3 := hother_ge3 x hex
      dsimp only; rw [if_neg (by omega)]
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro t ht
      obtain ⟨i, _, hix⟩ := mem_image.mp (mem_filter.mp ht).2
      exact hex i hix.symm
  let score : Fin 7 → Fin 13 → ℕ := fun t x =>
    if h : ∃ i : Fin 5, x = v i then
      lb t h.choose - (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ tab t' h.choose = true).card
    else 0
  have hscore_vi : ∀ t : Fin 7, ∀ i : Fin 5,
      score t (v i) = lb t i - (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ tab t' i = true).card := by
    intro t i
    have hex : ∃ j : Fin 5, v i = v j := ⟨i, rfl⟩
    dsimp only [score]; rw [dif_pos hex]
    have hch : hex.choose = i := (hv_inj hex.choose_spec).symm
    rw [hch]
  have hpast_vi : ∀ t : Fin 7, ∀ i : Fin 5,
      (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v i ∈ A t').card =
        (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ tab t' i = true).card := fun t i => by
    congr 1; ext t'; simp only [mem_filter, mem_univ, true_and, hmemA]
  have hscore_le : ∀ t : Fin 7, ∀ x ∈ A t,
      score t x + (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ x ∈ A t').card ≤
        ((L.filter fun e => e.card = 2 ∧ x ∈ e).filter fun e => Disjoint e (S (cols t))).card := by
    intro t x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hti : tab t i = true := (mem_filter.mp hi).2
    rw [hscore_vi t i, hpast_vi t i]
    have h1 := hlb_ok t i hti
    have h2 := htab_pos t i hti
    omega
  have hscore_cnt : ∀ t : Fin 7, ∀ b : ℕ, ((A t).filter fun x => score t x ≤ b).card ≤ b := by
    intro t b
    by_cases hb5 : b < 5
    · have himg : ((A t).filter fun x => score t x ≤ b) =
          (Finset.univ.filter fun i : Fin 5 => tab t i = true ∧
            lb t i - (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ tab t' i = true).card ≤ b).image v := by
        ext x; simp only [A, mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨⟨i, hti, rfl⟩, hsc⟩
          exact ⟨i, ⟨hti, hscore_vi t i ▸ hsc⟩, rfl⟩
        · rintro ⟨i, ⟨hti, hsc⟩, rfl⟩
          exact ⟨⟨i, hti, rfl⟩, hscore_vi t i ▸ hsc⟩
      rw [himg, card_image_of_injective _ hv_inj]
      exact htab_stair t b hb5
    · have hle5 : (A t).card ≤ 5 := by
        dsimp only [A]
        exact card_image_le.trans ((card_le_card (filter_subset _ _)).trans (by rw [card_univ, Fintype.card_fin]))
      exact (card_le_card (filter_subset _ _)).trans (by omega)
  exact close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj
    (v 0) A hneed_eq score hscore_le hscore_cnt

/-- Fast injectivity check for a `Fin 5 → α` map constructed from 5 pairwise-distinct elements. -/
lemma fin5_inj_of_nodup {α : Type*} (f : Fin 5 → α)
    (h : ([f 0, f 1, f 2, f 3, f 4] : List α).Nodup) :
    Function.Injective f := by
  intro i j heq
  have hlen : ([f 0, f 1, f 2, f 3, f 4] : List α).length = 5 := rfl
  have hget : ∀ k : Fin 5, ([f 0, f 1, f 2, f 3, f 4] : List α)[k.1]'(by omega) = f k := by
    intro k; fin_cases k <;> rfl
  have h1 : ([f 0, f 1, f 2, f 3, f 4] : List α)[i.1]'(by omega) =
      ([f 0, f 1, f 2, f 3, f 4] : List α)[j.1]'(by omega) := by
    rw [hget i, hget j, heq]
  exact Fin.ext ((List.Nodup.getElem_inj_iff h).mp h1)

/-- Fast injectivity check for a `Fin 7 → α` map constructed from 7 pairwise-distinct elements. -/
lemma fin7_inj_of_nodup {α : Type*} (f : Fin 7 → α)
    (h : ([f 0, f 1, f 2, f 3, f 4, f 5, f 6] : List α).Nodup) :
    Function.Injective f := by
  intro i j heq
  have hlen : ([f 0, f 1, f 2, f 3, f 4, f 5, f 6] : List α).length = 7 := rfl
  have hget : ∀ k : Fin 7, ([f 0, f 1, f 2, f 3, f 4, f 5, f 6] : List α)[k.1]'(by omega) = f k := by
    intro k; fin_cases k <;> rfl
  have h1 : ([f 0, f 1, f 2, f 3, f 4, f 5, f 6] : List α)[i.1]'(by omega) =
      ([f 0, f 1, f 2, f 3, f 4, f 5, f 6] : List α)[j.1]'(by omega) := by
    rw [hget i, hget j, heq]
  exact Fin.ext ((List.Nodup.getElem_inj_iff h).mp h1)

set_option maxHeartbeats 800000 in
/-- Close Fano `K_7` when `∃ v* ∈ univ \ VF, d_3(v*) = 5` (handles all 3 explicit structures cleanly
via `close_of_explicit_k7_table`!). -/
lemma close_of_fano_deg5 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hge12 : 12 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hle13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hd5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
    (K7 : Finset (Finset (Fin 13)))
    (hK7_sub : K7 ⊆ L.filter fun b => 3 ≤ b.card)
    (hK7_card : K7.card = 7)
    (hK7_cliq : ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (vstar : Fin 13) (hvstar_out : vstar ∉ K7.biUnion id)
    (hvstar_deg : ((L.filter fun b => 3 ≤ b.card).filter fun b => vstar ∈ b).card = 5) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let VF := K7.biUnion id
  let Vout := Finset.univ \ VF
  let Out := L3 \ K7
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  obtain ⟨hVF_c, hVF_deg3, hpair_cov⟩ :=
    fano_structure_of_clique7 L hsize hlin hb3 hd5 K7 hK7_sub hK7_card hK7_cliq
  obtain ⟨c3, S, hc3, hS_cov, hS_card, hS_3, hS_6, hs6_card, _hv_cnt⟩ :=
    fano_hall7_coloring L hsize hlin hb3 hge12 hle13 hd5 K7 hK7_sub hK7_card hK7_cliq
  have hVout_c : Vout.card = 6 := by
    have hsd := card_sdiff_add_card_inter (Finset.univ : Finset (Fin 13)) VF
    rw [univ_inter, card_univ, Fintype.card_fin] at hsd
    change (Finset.univ \ VF).card = 6; change VF.card = 7 at hVF_c; omega
  have hvstar_Vout : vstar ∈ Vout := mem_sdiff.mpr ⟨mem_univ _, hvstar_out⟩
  have hV5_c : (Vout.erase vstar).card = 5 := by rw [card_erase_of_mem hvstar_Vout, hVout_c]
  have hOut_c : Out.card = L3.card - 7 := by rw [card_sdiff_of_subset hK7_sub, hK7_card]
  have hSv_sub : L3.filter (fun b => vstar ∈ b) ⊆ Out := fun b hb =>
    mem_sdiff.mpr ⟨(mem_filter.mp hb).1, fun hbK => hvstar_out (mem_biUnion.mpr ⟨b, hbK, (mem_filter.mp hb).2⟩)⟩
  let Sv := L3.filter fun b => vstar ∈ b
  have hSv_c : Sv.card = 5 := hvstar_deg
  have hpw_Sv : (Sv : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase vstar ∩ Vout) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({vstar, x} : Finset (Fin 13)) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp hxa).1).2,
          (mem_erase.mp (mem_inter.mp hxb).1).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp (mem_filter.mp ha).1).1
      b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
    rw [card_pair (mem_erase.mp (mem_inter.mp hxa).1).1.symm] at hle; omega
  have hge1_Sv : ∀ b ∈ Sv, 1 ≤ (b.erase vstar ∩ Vout).card := fun b hb => by
    have h2 := (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov b (mem_filter.mp hb).1
      (mem_sdiff.mp (hSv_sub hb)).2).2
    have hsp : b ∩ Vout = insert vstar (b.erase vstar ∩ Vout) := by
      ext x; simp only [mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨hxb, hxV⟩; by_cases h : x = vstar
        · exact Or.inl h
        · exact Or.inr ⟨⟨h, hxb⟩, hxV⟩
      · rintro (rfl | ⟨⟨_, hxb⟩, hxV⟩)
        · exact ⟨(mem_filter.mp hb).2, hvstar_Vout⟩
        · exact ⟨hxb, hxV⟩
    have hnot : vstar ∉ b.erase vstar ∩ Vout := by simp
    change 2 ≤ (b ∩ Vout).card at h2
    rw [hsp, card_insert_of_notMem hnot] at h2; omega
  have hbi_sub_V5 : Sv.biUnion (fun b => b.erase vstar ∩ Vout) ⊆ Vout.erase vstar := fun x hx => by
    obtain ⟨b, _, hxb⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hxb).1).1, (mem_inter.mp hxb).2⟩
  have hbi_ge5 : 5 ≤ (Sv.biUnion fun b => b.erase vstar ∩ Vout).card := by
    rw [card_biUnion hpw_Sv]
    calc 5 = ∑ _b ∈ Sv, 1 := by rw [sum_const, smul_eq_mul, mul_one, hSv_c]
      _ ≤ ∑ b ∈ Sv, (b.erase vstar ∩ Vout).card := sum_le_sum hge1_Sv
  have hbi_eq_V5 : Sv.biUnion (fun b => b.erase vstar ∩ Vout) = Vout.erase vstar :=
    eq_of_subset_of_card_le hbi_sub_V5 (by rw [hV5_c]; exact hbi_ge5)
  have heq1_Sv : ∀ b ∈ Sv, (b.erase vstar ∩ Vout).card = 1 := by
    intro b hb; by_contra hne
    have hgt : 1 < (b.erase vstar ∩ Vout).card := by have := hge1_Sv b hb; omega
    have hlt : ∑ _a ∈ Sv, 1 < ∑ a ∈ Sv, (a.erase vstar ∩ Vout).card :=
      sum_lt_sum hge1_Sv ⟨b, hb, hgt⟩
    rw [sum_const, smul_eq_mul, mul_one, hSv_c, ← card_biUnion hpw_Sv, hbi_eq_V5, hV5_c] at hlt; omega
  have hex_bv : ∀ v ∈ Vout.erase vstar, ∃ b ∈ Sv, v ∈ b := fun v hv => by
    obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp (hbi_eq_V5.symm ▸ hv)
    exact ⟨b, hb, (mem_erase.mp (mem_inter.mp hvb).1).2⟩
  let bv : Fin 13 → Finset (Fin 13) := fun v =>
    if h : v ∈ Vout.erase vstar then (hex_bv v h).choose else ∅
  have hbv_Sv : ∀ v ∈ Vout.erase vstar, bv v ∈ Sv := fun v hv => by
    dsimp only [bv]; rw [dif_pos hv]; exact (hex_bv v hv).choose_spec.1
  have hbv_mem : ∀ v ∈ Vout.erase vstar, v ∈ bv v := fun v hv => by
    dsimp only [bv]; rw [dif_pos hv]; exact (hex_bv v hv).choose_spec.2
  have hbv_vstar : ∀ v ∈ Vout.erase vstar, vstar ∈ bv v := fun v hv => (mem_filter.mp (hbv_Sv v hv)).2
  have hbv_inter_Vout : ∀ v ∈ Vout.erase vstar, bv v ∩ Vout = {vstar, v} := fun v hv => by
    have h1 := heq1_Sv (bv v) (hbv_Sv v hv)
    have hv_in : v ∈ (bv v).erase vstar ∩ Vout :=
      mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hv).1, hbv_mem v hv⟩, (mem_erase.mp hv).2⟩
    have her_eq : (bv v).erase vstar ∩ Vout = {v} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv_in) (by rw [card_singleton, h1])).symm
    ext x; simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hxb, hxV⟩
      by_cases hxv : x = vstar
      · exact Or.inl hxv
      · have hx_in : x ∈ (bv v).erase vstar ∩ Vout := mem_inter.mpr ⟨mem_erase.mpr ⟨hxv, hxb⟩, hxV⟩
        rw [her_eq, mem_singleton] at hx_in; exact Or.inr hx_in
    · rintro (h1 | h2)
      · rw [h1]; exact ⟨hbv_vstar v hv, hvstar_Vout⟩
      · rw [h2]; exact ⟨hbv_mem v hv, (mem_erase.mp hv).2⟩
  let cv : Fin 13 → Fin 7 := fun v =>
    if h : v ∈ Vout.erase vstar then c3 ⟨bv v, (mem_filter.mp (hbv_Sv v h)).1⟩ else 0
  have hcv_inj : Set.InjOn cv (Vout.erase vstar : Set (Fin 13)) := by
    intro u hu w hw heq
    have hu' : u ∈ Vout.erase vstar := hu
    have hw' : w ∈ Vout.erase vstar := hw
    dsimp only [cv] at heq; rw [dif_pos hu', dif_pos hw'] at heq
    have hbeq : bv u = bv w := by
      by_contra hne
      exact hc3 ⟨bv u, (mem_filter.mp (hbv_Sv u hu')).1⟩ ⟨bv w, (mem_filter.mp (hbv_Sv w hw')).1⟩
        (fun h => hne (congrArg Subtype.val h))
        ⟨vstar, mem_inter.mpr ⟨hbv_vstar u hu', hbv_vstar w hw'⟩⟩ heq
    have hu_in : u ∈ bv w ∩ Vout := hbeq ▸ mem_inter.mpr ⟨hbv_mem u hu', (mem_erase.mp hu').2⟩
    rw [hbv_inter_Vout w hw'] at hu_in
    rcases mem_insert.mp hu_in with h1 | h2
    · exact absurd h1 (mem_erase.mp hu').1
    · exact mem_singleton.mp h2
  have hScv_6 : ∀ w ∈ Vout.erase vstar, (S (cv w)).card = 6 := fun w hw => by
    have hv_in : vstar ∈ S (cv w) := by
      dsimp only [cv]; rw [dif_pos hw]
      exact hS_cov ⟨bv w, (mem_filter.mp (hbv_Sv w hw)).1⟩ (hbv_vstar w hw)
    exact (hS_card (cv w)).resolve_left fun h3 => hvstar_out (hS_3 (cv w) h3 hv_in)
  have hScv_Vout : ∀ w ∈ Vout.erase vstar, S (cv w) ∩ Vout = {vstar, w} := fun w hw => by
    obtain ⟨t, htOut, ht_eq, _⟩ := hS_6 (cv w) (hScv_6 w hw)
    have hbv_eq_t : bv w = t := by
      have hv_in : vstar ∈ S (cv w) \ VF := mem_sdiff.mpr ⟨by
        dsimp only [cv]; rw [dif_pos hw]
        exact hS_cov ⟨bv w, (mem_filter.mp (hbv_Sv w hw)).1⟩ (hbv_vstar w hw), hvstar_out⟩
      have hw_in : w ∈ S (cv w) \ VF := mem_sdiff.mpr ⟨by
        dsimp only [cv]; rw [dif_pos hw]
        exact hS_cov ⟨bv w, (mem_filter.mp (hbv_Sv w hw)).1⟩ (hbv_mem w hw),
        (mem_sdiff.mp (mem_erase.mp hw).2).2⟩
      rw [ht_eq] at hv_in hw_in
      by_contra hne
      have hsub : ({vstar, w} : Finset (Fin 13)) ⊆ bv w ∩ t :=
        insert_subset (mem_inter.mpr ⟨hbv_vstar w hw, (mem_sdiff.mp hv_in).1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbv_mem w hw, (mem_sdiff.mp hw_in).1⟩))
      have hle := (card_le_card hsub).trans (hlin (bv w) (mem_filter.mp (mem_filter.mp (hbv_Sv w hw)).1).1
        t (mem_filter.mp (mem_sdiff.mp htOut).1).1 hne)
      rw [card_pair (mem_erase.mp hw).1.symm] at hle; omega
    have h1 : S (cv w) ∩ Vout = S (cv w) \ VF := by
      ext x; simp only [Vout, mem_inter, mem_sdiff, mem_univ, true_and]
    rw [h1, ht_eq, ← hbv_eq_t]
    have h2 : bv w \ VF = bv w ∩ Vout := by ext x; simp only [Vout, mem_inter, mem_sdiff, mem_univ, true_and]
    rw [h2, hbv_inter_Vout w hw]
  have hav_cv : ∀ u ∈ Vout.erase vstar, ∀ w ∈ Vout.erase vstar, u ≠ w →
      7 - 2 * d3 u ≤ ((L.filter fun e => e.card = 2 ∧ u ∈ e).filter fun e => Disjoint e (S (cv w))).card := by
    intro u hu w hw huw
    have hunot : u ∉ S (cv w) := by
      intro hmem
      have huin : u ∈ S (cv w) ∩ Vout := mem_inter.mpr ⟨hmem, (mem_erase.mp hu).2⟩
      rw [hScv_Vout w hw] at huin
      rcases mem_insert.mp huin with h1 | h2
      · exact (mem_erase.mp hu).1 h1
      · exact huw (mem_singleton.mp h2)
    have hvstar_in : vstar ∈ S (cv w) := (mem_inter.mp (by rw [hScv_Vout w hw]; exact mem_insert_self _ _)).1
    have h := avail_ge_add_one_of_mem_N3 L hsize hlin hcov hb3 (S (cv w)) u vstar hunot hvstar_in
      (bv u) (mem_filter.mp (hbv_Sv u hu)).1 (hbv_mem u hu) (hbv_vstar u hu)
    rw [hScv_6 w hw] at h; change 13 - 2 * d3 u ≤ _ + 6 at h; omega
  have hav_s3 : ∀ u ∈ Vout, ∀ c : Fin 7, (S c).card = 3 →
      9 - 2 * d3 u ≤ ((L.filter fun e => e.card = 2 ∧ u ∈ e).filter fun e => Disjoint e (S c)).card := by
    intro u hu c hc3_c
    have hunot : u ∉ S c := fun h => (mem_sdiff.mp hu).2 (hS_3 c hc3_c h)
    have hex := avail_exact_n4_zero L hsize hlin hcov hb3 (S c) u hunot
    dsimp only at hex; rw [hc3_c] at hex; change _ + 3 = (12 - 2 * d3 u) + _ at hex; omega
  have hd_VF : ∀ v ∈ VF, 3 ≤ d3 v := fun v hv => by
    have h := hVF_deg3 v hv
    have hle := card_le_card (filter_subset_filter (fun b => v ∈ b) hK7_sub)
    change (K7.filter fun b => v ∈ b).card ≤ d3 v at hle; omega
  have hd_notV5 : ∀ x : Fin 13, x ∉ Vout.erase vstar → 3 ≤ d3 x := fun x hx => by
    by_cases hxVF : x ∈ VF
    · exact hd_VF x hxVF
    · have hxV : x ∈ Vout := mem_sdiff.mpr ⟨mem_univ _, hxVF⟩
      have hxv : x = vstar := by by_contra hne; exact hx (mem_erase.mpr ⟨hne, hxV⟩)
      subst hxv; change 3 ≤ Sv.card; omega
  have hOut_cases : Out.card = 5 ∨ Out.card = 6 := by
    change 12 ≤ L3.card at hge12; change L3.card ≤ 13 at hle13; omega
  rcases hOut_cases with hOut5 | hOut6
  · -- SUBCASE A1: |Out| = 5
    have hSv_eq_Out : Sv = Out := eq_of_subset_of_card_le hSv_sub (by rw [hOut5, hSv_c])
    have hd1_V5 : ∀ v ∈ Vout.erase vstar, d3 v = 1 := fun v hv => by
      have hfilt : L3.filter (fun b => v ∈ b) = {bv v} := by
        ext b; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hbL3, hvb⟩
          have hbOut : b ∈ Out := mem_sdiff.mpr ⟨hbL3, fun hbK =>
            (mem_sdiff.mp (mem_erase.mp hv).2).2 (mem_biUnion.mpr ⟨b, hbK, hvb⟩)⟩
          rw [← hSv_eq_Out] at hbOut
          have hvs : vstar ∈ b := (mem_filter.mp hbOut).2
          by_contra hne
          have hsub : ({vstar, v} : Finset (Fin 13)) ⊆ b ∩ bv v :=
            insert_subset (mem_inter.mpr ⟨hvs, hbv_vstar v hv⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvb, hbv_mem v hv⟩))
          have hle := (card_le_card hsub).trans (hlin b (mem_filter.mp hbL3).1
            (bv v) (mem_filter.mp (mem_filter.mp (hbv_Sv v hv)).1).1 hne)
          rw [card_pair (mem_erase.mp hv).1.symm] at hle; omega
        · rintro rfl; exact ⟨(mem_filter.mp (hbv_Sv v hv)).1, hbv_mem v hv⟩
      change (L3.filter fun b => v ∈ b).card = 1; rw [hfilt, card_singleton]
    have hV5_ft : Fintype.card ↑(Vout.erase vstar) = 5 := by rw [Fintype.card_coe, hV5_c]
    let eV : Fin 5 ≃ ↑(Vout.erase vstar) := (Fintype.equivFinOfCardEq hV5_ft).symm
    let v : Fin 5 → Fin 13 := fun i => (eV i).1
    have hv_mem : ∀ i : Fin 5, v i ∈ Vout.erase vstar := fun i => (eV i).2
    have hv_inj : Function.Injective v := fun i j h => eV.injective (Subtype.ext h)
    have hne_v : ∀ i j : Fin 5, i ≠ j → v i ≠ v j := fun i j h h' => h (hv_inj h')
    have hs3_c : (Finset.univ.filter fun c : Fin 7 => (S c).card = 3).card = 2 := by
      have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 7))) (p := fun c => (S c).card = 6)
      rw [card_univ, Fintype.card_fin, hs6_card, hOut5] at hsp
      have heq : (Finset.univ.filter fun c : Fin 7 => (S c).card = 3) =
          (Finset.univ.filter fun c : Fin 7 => ¬ (S c).card = 6) := by
        ext c; simp only [mem_filter, mem_univ, true_and]
        rcases hS_card c with h3 | h6 <;> omega
      rw [heq]; omega
    obtain ⟨ca, cb, hcab, hs3_eq⟩ := card_eq_two.mp hs3_c
    have hca_mem : ca ∈ Finset.univ.filter fun c : Fin 7 => (S c).card = 3 := by rw [hs3_eq]; exact mem_insert_self ca {cb}
    have hcb_mem : cb ∈ Finset.univ.filter fun c : Fin 7 => (S c).card = 3 := by rw [hs3_eq]; exact mem_insert_of_mem (mem_singleton_self cb)
    have hca3 : (S ca).card = 3 := (mem_filter.mp hca_mem).2
    have hcb3 : (S cb).card = 3 := (mem_filter.mp hcb_mem).2
    let cols : Fin 7 → Fin 7 := fun t => match t.1 with
      | 0 => cv (v 0) | 1 => cv (v 1) | 2 => cv (v 2) | 3 => cv (v 3) | 4 => cv (v 4) | 5 => ca | _ => cb
    have hne_cv_s3 : ∀ i : Fin 5, ∀ c : Fin 7, (S c).card = 3 → cv (v i) ≠ c := fun i c hc heq => by
      have := hScv_6 (v i) (hv_mem i); rw [heq] at this; omega
    have hne_cv : ∀ i j : Fin 5, i ≠ j → cv (v i) ≠ cv (v j) := fun i j h heq =>
      h (hv_inj (hcv_inj (hv_mem i) (hv_mem j) heq))
    have hcols_inj : Function.Injective cols := fin7_inj_of_nodup cols (by
      show ([cv (v 0), cv (v 1), cv (v 2), cv (v 3), cv (v 4), ca, cb] : List (Fin 7)).Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hne_cv 0 1 (by decide), hne_cv 0 2 (by decide), hne_cv 0 3 (by decide), hne_cv 0 4 (by decide), hne_cv_s3 0 ca hca3, hne_cv_s3 0 cb hcb3⟩,
        ⟨hne_cv 1 2 (by decide), hne_cv 1 3 (by decide), hne_cv 1 4 (by decide), hne_cv_s3 1 ca hca3, hne_cv_s3 1 cb hcb3⟩,
        ⟨hne_cv 2 3 (by decide), hne_cv 2 4 (by decide), hne_cv_s3 2 ca hca3, hne_cv_s3 2 cb hcb3⟩,
        ⟨hne_cv 3 4 (by decide), hne_cv_s3 3 ca hca3, hne_cv_s3 3 cb hcb3⟩,
        ⟨hne_cv_s3 4 ca hca3, hne_cv_s3 4 cb hcb3⟩, hcab⟩)
    let tab : Fin 7 → Fin 5 → Bool := fun t i => match t.1, i.1 with
      | 0, 1 | 0, 2 | 0, 3 | 0, 4 => true
      | 1, 0 | 1, 2 | 1, 3 => true
      | 2, 0 | 2, 1 | 2, 4 => true
      | 3, 1 | 3, 2 | 3, 4 => true
      | 4, 1 | 4, 2 | 4, 3 => true
      | 5, 0 | 5, 1 | 5, 3 | 5, 4 => true
      | 6, 0 | 6, 2 | 6, 3 | 6, 4 => true
      | _, _ => false
    let lb : Fin 7 → Fin 5 → ℕ := fun t _ => if t.1 < 5 then 5 else 7
    refine close_of_explicit_k7_table L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj
      v hv_inj (fun x hx => hd_notV5 x (fun hmem => by
        obtain ⟨i, hi⟩ := eV.surjective ⟨x, hmem⟩
        exact hx i (congrArg Subtype.val hi).symm))
      tab lb
      (fun i => by
        dsimp only; rw [show ((L.filter fun b => 3 ≤ b.card).filter fun b => v i ∈ b).card = 1 from hd1_V5 (v i) (hv_mem i)]
        fin_cases i <;> decide)
      (fun t i hti => by
        rcases t with ⟨t, ht⟩
        by_cases ht5 : t < 5
        · have hne_ti : i ≠ ⟨t, ht5⟩ := by
            intro heq; subst heq; interval_cases t <;> simp [tab] at hti
          have hcol_eq : cols ⟨t, ht⟩ = cv (v ⟨t, ht5⟩) := by
            interval_cases t <;> first | rfl | omega
          have hlb_eq : lb ⟨t, ht⟩ i = 5 := by dsimp only [lb]; rw [if_pos ht5]
          rw [hcol_eq, hlb_eq]
          have h1 := hav_cv (v i) (hv_mem i) (v ⟨t, ht5⟩) (hv_mem ⟨t, ht5⟩) (hne_v i ⟨t, ht5⟩ hne_ti)
          rw [hd1_V5 (v i) (hv_mem i)] at h1; omega
        · have hlb_eq : lb ⟨t, ht⟩ i = 7 := by dsimp only [lb]; rw [if_neg ht5]
          rw [hlb_eq]
          have hcol_s3 : (S (cols ⟨t, ht⟩)).card = 3 := by
            interval_cases t <;> first | omega | exact hca3 | exact hcb3
          have h1 := hav_s3 (v i) (mem_erase.mp (hv_mem i)).2 (cols ⟨t, ht⟩) hcol_s3
          rw [hd1_V5 (v i) (hv_mem i)] at h1; omega)
      (by decide)
      (by decide)
  · -- SUBCASE A2: |Out| = 6
    have hOut_sdiff_c : (Out \ Sv).card = 1 := by rw [card_sdiff_of_subset hSv_sub, hOut6, hSv_c]
    obtain ⟨t6, ht6_eq⟩ := card_eq_one.mp hOut_sdiff_c
    have ht6_mem : t6 ∈ Out \ Sv := ht6_eq ▸ mem_singleton_self t6
    have ht6_Out : t6 ∈ Out := (mem_sdiff.mp ht6_mem).1
    have ht6_L3 : t6 ∈ L3 := (mem_sdiff.mp ht6_Out).1
    have ht6_nvstar : vstar ∉ t6 := fun h => (mem_sdiff.mp ht6_mem).2 (mem_filter.mpr ⟨ht6_L3, h⟩)
    let c6 : Fin 7 := c3 ⟨t6, ht6_L3⟩
    have hc6_6 : (S c6).card = 6 := by
      have hge2 := (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov t6 ht6_L3 (mem_sdiff.mp ht6_Out).2).2
      change 2 ≤ (t6 ∩ Vout).card at hge2
      obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (t6 ∩ Vout).card)
      have hzS : z ∈ S c6 := hS_cov ⟨t6, ht6_L3⟩ (mem_inter.mp hz).1
      exact (hS_card c6).resolve_left fun h3 => (mem_sdiff.mp (mem_inter.mp hz).2).2 (hS_3 c6 h3 hzS)
    have ht_of_c6 : ∀ t ∈ Out, S c6 \ VF = t \ VF → t = t6 := fun t htOut ht_eq => by
      have hsub : t6 \ VF ⊆ t \ VF := by
        rw [← ht_eq]; exact fun x hx => mem_sdiff.mpr ⟨hS_cov ⟨t6, ht6_L3⟩ (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
      have hge2 := (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov t6 ht6_L3 (mem_sdiff.mp ht6_Out).2).2
      have h2 : 2 ≤ (t6 \ VF).card := by
        have : t6 \ VF = t6 ∩ Vout := by ext x; simp only [Vout, mem_inter, mem_sdiff, mem_univ, true_and]
        rw [this]; exact hge2
      by_contra hne
      have hle := (card_le_card (show t6 \ VF ⊆ t ∩ t6 from fun x hx =>
        mem_inter.mpr ⟨(mem_sdiff.mp (hsub hx)).1, (mem_sdiff.mp hx).1⟩)).trans
          (hlin t (mem_filter.mp (mem_sdiff.mp htOut).1).1 t6 (mem_filter.mp ht6_L3).1 hne)
      omega
    have hc6_ne_cv : ∀ w ∈ Vout.erase vstar, c6 ≠ cv w := fun w hw heq => by
      have hv_in : vstar ∈ S c6 := heq ▸ (mem_inter.mp (by rw [hScv_Vout w hw]; exact mem_insert_self _ _)).1
      obtain ⟨t, htOut, ht_eq, _⟩ := hS_6 c6 hc6_6
      have hvs_in : vstar ∈ t \ VF := ht_eq ▸ mem_sdiff.mpr ⟨hv_in, hvstar_out⟩
      exact ht6_nvstar (ht_of_c6 t htOut ht_eq ▸ (mem_sdiff.mp hvs_in).1)
    have hs3_c : (Finset.univ.filter fun c : Fin 7 => (S c).card = 3).card = 1 := by
      have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 7))) (p := fun c => (S c).card = 6)
      rw [card_univ, Fintype.card_fin, hs6_card, hOut6] at hsp
      have heq : (Finset.univ.filter fun c : Fin 7 => (S c).card = 3) =
          (Finset.univ.filter fun c : Fin 7 => ¬ (S c).card = 6) := by
        ext c; simp only [mem_filter, mem_univ, true_and]
        rcases hS_card c with h3 | h6 <;> omega
      rw [heq]; omega
    obtain ⟨clast, hclast_eq⟩ := card_eq_one.mp hs3_c
    have hclast_mem : clast ∈ Finset.univ.filter fun c : Fin 7 => (S c).card = 3 := by rw [hclast_eq]; exact mem_singleton_self clast
    have hclast3 : (S clast).card = 3 := (mem_filter.mp hclast_mem).2
    let T6 := t6 ∩ Vout.erase vstar
    have hT6_eq_Vout : T6 = t6 ∩ Vout := by
      ext x; simp only [T6, mem_inter, mem_erase]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => ht6_nvstar (h ▸ h1), h2⟩⟩
    have hSc6_Vout : S c6 ∩ Vout = T6 := by
      obtain ⟨t, htOut, ht_eq, _⟩ := hS_6 c6 hc6_6
      rw [hT6_eq_Vout]; ext x; simp only [mem_inter, Vout, mem_sdiff, mem_univ, true_and]
      have hmem : x ∈ S c6 \ VF ↔ x ∈ t6 \ VF := by rw [ht_eq, ht_of_c6 t htOut ht_eq]
      simpa only [mem_sdiff] using hmem
    have hd_V5 : ∀ v ∈ Vout.erase vstar, d3 v = if v ∈ T6 then 2 else 1 := fun v hv => by
      have hfilt : L3.filter (fun b => v ∈ b) = if v ∈ T6 then {bv v, t6} else {bv v} := by
        split_ifs with hvT
        · ext b; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hbL3, hvb⟩
            have hbOut : b ∈ Out := mem_sdiff.mpr ⟨hbL3, fun hbK =>
              (mem_sdiff.mp (mem_erase.mp hv).2).2 (mem_biUnion.mpr ⟨b, hbK, hvb⟩)⟩
            by_cases hbSv : b ∈ Sv
            · left
              have hvs : vstar ∈ b := (mem_filter.mp hbSv).2
              by_contra hne
              have hsub : ({vstar, v} : Finset (Fin 13)) ⊆ b ∩ bv v :=
                insert_subset (mem_inter.mpr ⟨hvs, hbv_vstar v hv⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvb, hbv_mem v hv⟩))
              have hle := (card_le_card hsub).trans (hlin b (mem_filter.mp hbL3).1
                (bv v) (mem_filter.mp (mem_filter.mp (hbv_Sv v hv)).1).1 hne)
              rw [card_pair (mem_erase.mp hv).1.symm] at hle; omega
            · right
              have hmem : b ∈ Out \ Sv := mem_sdiff.mpr ⟨hbOut, hbSv⟩
              rw [ht6_eq, mem_singleton] at hmem; exact hmem
          · rintro (rfl | rfl)
            · exact ⟨(mem_filter.mp (hbv_Sv v hv)).1, hbv_mem v hv⟩
            · exact ⟨ht6_L3, (mem_inter.mp hvT).1⟩
        · ext b; simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hbL3, hvb⟩
            have hbOut : b ∈ Out := mem_sdiff.mpr ⟨hbL3, fun hbK =>
              (mem_sdiff.mp (mem_erase.mp hv).2).2 (mem_biUnion.mpr ⟨b, hbK, hvb⟩)⟩
            have hbSv : b ∈ Sv := by
              by_contra hnot
              have hmem : b ∈ Out \ Sv := mem_sdiff.mpr ⟨hbOut, hnot⟩
              rw [ht6_eq, mem_singleton] at hmem
              exact hvT (mem_inter.mpr ⟨hmem ▸ hvb, hv⟩)
            have hvs : vstar ∈ b := (mem_filter.mp hbSv).2
            by_contra hne
            have hsub : ({vstar, v} : Finset (Fin 13)) ⊆ b ∩ bv v :=
              insert_subset (mem_inter.mpr ⟨hvs, hbv_vstar v hv⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvb, hbv_mem v hv⟩))
            have hle := (card_le_card hsub).trans (hlin b (mem_filter.mp hbL3).1
              (bv v) (mem_filter.mp (mem_filter.mp (hbv_Sv v hv)).1).1 hne)
            rw [card_pair (mem_erase.mp hv).1.symm] at hle; omega
          · rintro rfl; exact ⟨(mem_filter.mp (hbv_Sv v hv)).1, hbv_mem v hv⟩
      change (L3.filter fun b => v ∈ b).card = _; rw [hfilt]
      split_ifs with hvT
      · have hne : bv v ≠ t6 := fun h => ht6_nvstar (h ▸ hbv_vstar v hv)
        rw [card_pair hne]
      · rw [card_singleton]
    have hav_c6 : ∀ u ∈ Vout.erase vstar, u ∉ T6 →
        4 ≤ ((L.filter fun e => e.card = 2 ∧ u ∈ e).filter fun e => Disjoint e (S c6)).card := by
      intro u hu huT
      have hunot : u ∉ S c6 := fun h => huT (hSc6_Vout ▸ mem_inter.mpr ⟨h, (mem_erase.mp hu).2⟩)
      have hex := avail_exact_n4_zero L hsize hlin hcov hb3 (S c6) u hunot
      dsimp only at hex; rw [hc6_6] at hex
      have hd1 : d3 u = 1 := by rw [hd_V5 u hu, if_neg huT]
      change _ + 6 = (12 - 2 * d3 u) + _ at hex; omega
    have hT6_ge2 : 2 ≤ T6.card := by
      rw [hT6_eq_Vout]
      exact (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov t6 ht6_L3 (mem_sdiff.mp ht6_Out).2).2
    have hT6_le3 : T6.card ≤ 3 := (card_le_card inter_subset_left).trans (hb3 t6 (mem_filter.mp ht6_L3).1)
    let U6 := (Vout.erase vstar) \ T6
    have hU6_c : U6.card + T6.card = 5 := by
      have hsd := card_sdiff_add_card_inter (Vout.erase vstar) T6
      have hint : (Vout.erase vstar) ∩ T6 = T6 := inter_eq_right.mpr inter_subset_right
      rw [hint, hV5_c] at hsd; exact hsd
    have hne_c6_last : c6 ≠ clast := fun h => by rw [h] at hc6_6; omega
    have hne_cv_last : ∀ w ∈ Vout.erase vstar, cv w ≠ clast := fun w hw h => by
      have := hScv_6 w hw; rw [h] at this; omega
    rcases (show T6.card = 2 ∨ T6.card = 3 by omega) with hT6_2 | hT6_3
    · -- T6.card = 2, U6.card = 3
      obtain ⟨w0, w1, hw01, hT6_eq⟩ := card_eq_two.mp hT6_2
      obtain ⟨u0, u1, u2, hu01, hu02, hu12, hU6_eq⟩ := card_eq_three.mp (by omega : U6.card = 3)
      have hw0_T : w0 ∈ T6 := hT6_eq ▸ mem_insert_self _ _
      have hw1_T : w1 ∈ T6 := hT6_eq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hu0_U : u0 ∈ U6 := hU6_eq ▸ mem_insert_self _ _
      have hu1_U : u1 ∈ U6 := hU6_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
      have hu2_U : u2 ∈ U6 := hU6_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      have hw0_5 : w0 ∈ Vout.erase vstar := (mem_inter.mp hw0_T).2
      have hw1_5 : w1 ∈ Vout.erase vstar := (mem_inter.mp hw1_T).2
      have hu0_5 : u0 ∈ Vout.erase vstar := (mem_sdiff.mp hu0_U).1
      have hu1_5 : u1 ∈ Vout.erase vstar := (mem_sdiff.mp hu1_U).1
      have hu2_5 : u2 ∈ Vout.erase vstar := (mem_sdiff.mp hu2_U).1
      have hdu0 : d3 u0 = 1 := by rw [hd_V5 u0 hu0_5, if_neg (mem_sdiff.mp hu0_U).2]
      have hdu1 : d3 u1 = 1 := by rw [hd_V5 u1 hu1_5, if_neg (mem_sdiff.mp hu1_U).2]
      have hdu2 : d3 u2 = 1 := by rw [hd_V5 u2 hu2_5, if_neg (mem_sdiff.mp hu2_U).2]
      have hdw0 : d3 w0 = 2 := by rw [hd_V5 w0 hw0_5, if_pos hw0_T]
      have hdw1 : d3 w1 = 2 := by rw [hd_V5 w1 hw1_5, if_pos hw1_T]
      have hu0w0 : u0 ≠ w0 := fun h => (mem_sdiff.mp hu0_U).2 (h ▸ hw0_T)
      have hu0w1 : u0 ≠ w1 := fun h => (mem_sdiff.mp hu0_U).2 (h ▸ hw1_T)
      have hu1w0 : u1 ≠ w0 := fun h => (mem_sdiff.mp hu1_U).2 (h ▸ hw0_T)
      have hu1w1 : u1 ≠ w1 := fun h => (mem_sdiff.mp hu1_U).2 (h ▸ hw1_T)
      have hu2w0 : u2 ≠ w0 := fun h => (mem_sdiff.mp hu2_U).2 (h ▸ hw0_T)
      have hu2w1 : u2 ≠ w1 := fun h => (mem_sdiff.mp hu2_U).2 (h ▸ hw1_T)
      let v : Fin 5 → Fin 13 := fun i => match i.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => w0 | _ => w1
      have hv_inj : Function.Injective v := fin5_inj_of_nodup v (by
        show ([u0, u1, u2, w0, w1] : List (Fin 13)).Nodup
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hu01, hu02, hu0w0, hu0w1⟩, ⟨hu12, hu1w0, hu1w1⟩, ⟨hu2w0, hu2w1⟩, hw01⟩)
      let cols : Fin 7 → Fin 7 := fun t => match t.1 with
        | 0 => c6 | 1 => cv w1 | 2 => cv w0 | 3 => cv u1 | 4 => cv u2 | 5 => cv u0 | _ => clast
      have hcols_inj : Function.Injective cols := fin7_inj_of_nodup cols (by
        show ([c6, cv w1, cv w0, cv u1, cv u2, cv u0, clast] : List (Fin 7)).Nodup
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨hc6_ne_cv w1 hw1_5, hc6_ne_cv w0 hw0_5, hc6_ne_cv u1 hu1_5, hc6_ne_cv u2 hu2_5, hc6_ne_cv u0 hu0_5, hne_c6_last⟩,
          ⟨fun h => hw01 (hcv_inj hw1_5 hw0_5 h).symm, fun h => hu1w1 (hcv_inj hw1_5 hu1_5 h).symm,
           fun h => hu2w1 (hcv_inj hw1_5 hu2_5 h).symm, fun h => hu0w1 (hcv_inj hw1_5 hu0_5 h).symm, hne_cv_last w1 hw1_5⟩,
          ⟨fun h => hu1w0 (hcv_inj hw0_5 hu1_5 h).symm, fun h => hu2w0 (hcv_inj hw0_5 hu2_5 h).symm,
           fun h => hu0w0 (hcv_inj hw0_5 hu0_5 h).symm, hne_cv_last w0 hw0_5⟩,
          ⟨fun h => hu12 (hcv_inj hu1_5 hu2_5 h), fun h => hu01 (hcv_inj hu1_5 hu0_5 h).symm, hne_cv_last u1 hu1_5⟩,
          ⟨fun h => hu02 (hcv_inj hu2_5 hu0_5 h).symm, hne_cv_last u2 hu2_5⟩, hne_cv_last u0 hu0_5⟩)
      let tab : Fin 7 → Fin 5 → Bool := fun t i => match t.1, i.1 with
        | 0, 0 | 0, 1 | 0, 2 => true
        | 1, 1 | 1, 2 | 1, 3 => true
        | 2, 1 | 2, 2 | 2, 4 => true
        | 3, 0 | 3, 2 | 3, 4 => true
        | 4, 0 | 4, 3 => true
        | 5, 1 | 5, 4 => true
        | 6, 0 | 6, 1 | 6, 2 | 6, 3 => true
        | _, _ => false
      let lb : Fin 7 → Fin 5 → ℕ := fun t i =>
        if t.1 = 0 then 4 else if t.1 = 6 then (if i.1 < 3 then 7 else 5) else (if i.1 < 3 then 5 else 3)
      refine close_of_explicit_k7_table L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj
        v hv_inj (fun x hx => hd_notV5 x (fun hx5 => by
          by_cases hT : x ∈ T6
          · rw [hT6_eq] at hT; rcases mem_insert.mp hT with rfl | h1
            · exact hx 3 rfl
            · exact hx 4 (mem_singleton.mp h1)
          · have hU : x ∈ U6 := mem_sdiff.mpr ⟨hx5, hT⟩
            rw [hU6_eq] at hU; rcases mem_insert.mp hU with rfl | h1
            · exact hx 0 rfl
            · rcases mem_insert.mp h1 with rfl | h2
              · exact hx 1 rfl
              · exact hx 2 (mem_singleton.mp h2)))
        tab lb
        (fun i => by
          fin_cases i
          · change (Finset.univ.filter fun t : Fin 7 => tab t 0 = true).card = if d3 u0 ≤ 2 then 7 - 2 * d3 u0 - (if (0 : Fin 5) = 0 then 1 else 0) else 0; rw [hdu0]; decide
          · change (Finset.univ.filter fun t : Fin 7 => tab t 1 = true).card = if d3 u1 ≤ 2 then 7 - 2 * d3 u1 - (if (1 : Fin 5) = 0 then 1 else 0) else 0; rw [hdu1]; decide
          · change (Finset.univ.filter fun t : Fin 7 => tab t 2 = true).card = if d3 u2 ≤ 2 then 7 - 2 * d3 u2 - (if (2 : Fin 5) = 0 then 1 else 0) else 0; rw [hdu2]; decide
          · change (Finset.univ.filter fun t : Fin 7 => tab t 3 = true).card = if d3 w0 ≤ 2 then 7 - 2 * d3 w0 - (if (3 : Fin 5) = 0 then 1 else 0) else 0; rw [hdw0]; decide
          · change (Finset.univ.filter fun t : Fin 7 => tab t 4 = true).card = if d3 w1 ≤ 2 then 7 - 2 * d3 w1 - (if (4 : Fin 5) = 0 then 1 else 0) else 0; rw [hdw1]; decide)
        (fun t i hti => by
          rcases t with ⟨t, ht⟩; rcases i with ⟨i, hi⟩
          have hv_in5 : v ⟨i, hi⟩ ∈ Vout.erase vstar := by interval_cases i <;> assumption
          have hdi : d3 (v ⟨i, hi⟩) = if i < 3 then 1 else 2 := by
            interval_cases i <;> simp only [v, Nat.reduceLT, ↓reduceIte] <;> assumption
          by_cases ht0 : t = 0
          · subst ht0
            have hcol : cols ⟨0, ht⟩ = c6 := rfl
            have hlb_eq : lb ⟨0, ht⟩ ⟨i, hi⟩ = 4 := rfl
            rw [hcol, hlb_eq]
            have hi3 : i < 3 := by interval_cases i <;> first | omega | (simp [tab] at hti)
            have hnotT : v ⟨i, hi⟩ ∉ T6 := by
              interval_cases i <;> first | omega | exact (mem_sdiff.mp hu0_U).2 | exact (mem_sdiff.mp hu1_U).2 | exact (mem_sdiff.mp hu2_U).2
            exact hav_c6 (v ⟨i, hi⟩) hv_in5 hnotT
          · by_cases ht6 : t = 6
            · subst ht6
              have hcol : cols ⟨6, ht⟩ = clast := rfl
              have hlb_eq : lb ⟨6, ht⟩ ⟨i, hi⟩ = 9 - 2 * d3 (v ⟨i, hi⟩) := by
                change (if i < 3 then 7 else 5) = 9 - 2 * d3 (v ⟨i, hi⟩)
                rw [hdi]; split_ifs <;> omega
              rw [hcol, hlb_eq]
              exact hav_s3 (v ⟨i, hi⟩) (mem_erase.mp hv_in5).2 clast hclast3
            · have hlb_eq : lb ⟨t, ht⟩ ⟨i, hi⟩ = 7 - 2 * d3 (v ⟨i, hi⟩) := by
                dsimp only [lb]; rw [if_neg ht0, if_neg ht6, hdi]; split_ifs <;> omega
              rw [hlb_eq]
              interval_cases t
              · exact absurd rfl ht0
              · exact hav_cv (v ⟨i, hi⟩) hv_in5 w1 hw1_5 (fun h => by
                  have h4 : (⟨i, hi⟩ : Fin 5) = 4 := hv_inj h
                  have h4' : i = 4 := congrArg Fin.val h4; subst h4'; simp [tab] at hti)
              · exact hav_cv (v ⟨i, hi⟩) hv_in5 w0 hw0_5 (fun h => by
                  have h3 : (⟨i, hi⟩ : Fin 5) = 3 := hv_inj h
                  have h3' : i = 3 := congrArg Fin.val h3; subst h3'; simp [tab] at hti)
              · exact hav_cv (v ⟨i, hi⟩) hv_in5 u1 hu1_5 (fun h => by
                  have h1 : (⟨i, hi⟩ : Fin 5) = 1 := hv_inj h
                  have h1' : i = 1 := congrArg Fin.val h1; subst h1'; simp [tab] at hti)
              · exact hav_cv (v ⟨i, hi⟩) hv_in5 u2 hu2_5 (fun h => by
                  have h2 : (⟨i, hi⟩ : Fin 5) = 2 := hv_inj h
                  have h2' : i = 2 := congrArg Fin.val h2; subst h2'; simp [tab] at hti)
              · exact hav_cv (v ⟨i, hi⟩) hv_in5 u0 hu0_5 (fun h => by
                  have h0 : (⟨i, hi⟩ : Fin 5) = 0 := hv_inj h
                  have h0' : i = 0 := congrArg Fin.val h0; subst h0'; simp [tab] at hti)
              · exact absurd rfl ht6)
        (by decide)
        (by decide)
    · -- T6.card = 3, U6.card = 2
      obtain ⟨w0, w1, w2, hw01, hw02, hw12, hT6_eq⟩ := card_eq_three.mp hT6_3
      obtain ⟨u0, u1, hu01, hU6_eq⟩ := card_eq_two.mp (by omega : U6.card = 2)
      have hw0_T : w0 ∈ T6 := hT6_eq ▸ mem_insert_self _ _
      have hw1_T : w1 ∈ T6 := hT6_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
      have hw2_T : w2 ∈ T6 := hT6_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      have hu0_U : u0 ∈ U6 := hU6_eq ▸ mem_insert_self _ _
      have hu1_U : u1 ∈ U6 := hU6_eq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hw0_5 : w0 ∈ Vout.erase vstar := (mem_inter.mp hw0_T).2
      have hw1_5 : w1 ∈ Vout.erase vstar := (mem_inter.mp hw1_T).2
      have hw2_5 : w2 ∈ Vout.erase vstar := (mem_inter.mp hw2_T).2
      have hu0_5 : u0 ∈ Vout.erase vstar := (mem_sdiff.mp hu0_U).1
      have hu1_5 : u1 ∈ Vout.erase vstar := (mem_sdiff.mp hu1_U).1
      have hdu0 : d3 u0 = 1 := by rw [hd_V5 u0 hu0_5, if_neg (mem_sdiff.mp hu0_U).2]
      have hdu1 : d3 u1 = 1 := by rw [hd_V5 u1 hu1_5, if_neg (mem_sdiff.mp hu1_U).2]
      have hdw0 : d3 w0 = 2 := by rw [hd_V5 w0 hw0_5, if_pos hw0_T]
      have hdw1 : d3 w1 = 2 := by rw [hd_V5 w1 hw1_5, if_pos hw1_T]
      have hdw2 : d3 w2 = 2 := by rw [hd_V5 w2 hw2_5, if_pos hw2_T]
      have hu0w0 : u0 ≠ w0 := fun h => (mem_sdiff.mp hu0_U).2 (h ▸ hw0_T)
      have hu0w1 : u0 ≠ w1 := fun h => (mem_sdiff.mp hu0_U).2 (h ▸ hw1_T)
      have hu0w2 : u0 ≠ w2 := fun h => (mem_sdiff.mp hu0_U).2 (h ▸ hw2_T)
      have hu1w0 : u1 ≠ w0 := fun h => (mem_sdiff.mp hu1_U).2 (h ▸ hw0_T)
      have hu1w1 : u1 ≠ w1 := fun h => (mem_sdiff.mp hu1_U).2 (h ▸ hw1_T)
      have hu1w2 : u1 ≠ w2 := fun h => (mem_sdiff.mp hu1_U).2 (h ▸ hw2_T)
      let v : Fin 5 → Fin 13 := fun i => match i.1 with | 0 => u0 | 1 => u1 | 2 => w0 | 3 => w1 | _ => w2
      have hv_inj : Function.Injective v := fin5_inj_of_nodup v (by
        show ([u0, u1, w0, w1, w2] : List (Fin 13)).Nodup
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hu01, hu0w0, hu0w1, hu0w2⟩, ⟨hu1w0, hu1w1, hu1w2⟩, ⟨hw01, hw02⟩, hw12⟩)
      let cols : Fin 7 → Fin 7 := fun t => match t.1 with
        | 0 => c6 | 1 => cv w2 | 2 => cv w1 | 3 => cv w0 | 4 => cv u0 | 5 => cv u1 | _ => clast
      have hcols_inj : Function.Injective cols := fin7_inj_of_nodup cols (by
        show ([c6, cv w2, cv w1, cv w0, cv u0, cv u1, clast] : List (Fin 7)).Nodup
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨hc6_ne_cv w2 hw2_5, hc6_ne_cv w1 hw1_5, hc6_ne_cv w0 hw0_5, hc6_ne_cv u0 hu0_5, hc6_ne_cv u1 hu1_5, hne_c6_last⟩,
          ⟨fun h => hw12 (hcv_inj hw2_5 hw1_5 h).symm, fun h => hw02 (hcv_inj hw2_5 hw0_5 h).symm,
           fun h => hu0w2 (hcv_inj hw2_5 hu0_5 h).symm, fun h => hu1w2 (hcv_inj hw2_5 hu1_5 h).symm, hne_cv_last w2 hw2_5⟩,
          ⟨fun h => hw01 (hcv_inj hw1_5 hw0_5 h).symm, fun h => hu0w1 (hcv_inj hw1_5 hu0_5 h).symm,
           fun h => hu1w1 (hcv_inj hw1_5 hu1_5 h).symm, hne_cv_last w1 hw1_5⟩,
          ⟨fun h => hu0w0 (hcv_inj hw0_5 hu0_5 h).symm, fun h => hu1w0 (hcv_inj hw0_5 hu1_5 h).symm, hne_cv_last w0 hw0_5⟩,
          ⟨fun h => hu01 (hcv_inj hu0_5 hu1_5 h), hne_cv_last u0 hu0_5⟩, hne_cv_last u1 hu1_5⟩)
      let tab : Fin 7 → Fin 5 → Bool := fun t i => match t.1, i.1 with
        | 0, 0 | 0, 1 => true
        | 1, 0 | 1, 1 | 1, 2 => true
        | 2, 0 | 2, 1 | 2, 4 => true
        | 3, 1 | 3, 3 | 3, 4 => true
        | 4, 2 | 4, 3 => true
        | 5, 3 => true
        | 6, 0 | 6, 1 | 6, 2 | 6, 4 => true
        | _, _ => false
      let lb : Fin 7 → Fin 5 → ℕ := fun t i =>
        if t.1 = 0 then 4 else if t.1 = 6 then (if i.1 < 2 then 7 else 5) else (if i.1 < 2 then 5 else 3)
      refine close_of_explicit_k7_table L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj
        v hv_inj (fun x hx => hd_notV5 x (fun hx5 => by
          by_cases hT : x ∈ T6
          · rw [hT6_eq] at hT; rcases mem_insert.mp hT with rfl | h1
            · exact hx 2 rfl
            · rcases mem_insert.mp h1 with rfl | h2
              · exact hx 3 rfl
              · exact hx 4 (mem_singleton.mp h2)
          · have hU : x ∈ U6 := mem_sdiff.mpr ⟨hx5, hT⟩
            rw [hU6_eq] at hU; rcases mem_insert.mp hU with rfl | h1
            · exact hx 0 rfl
            · exact hx 1 (mem_singleton.mp h1)))
        tab lb
        (fun i => by
          fin_cases i
          · change (Finset.univ.filter fun t : Fin 7 => tab t 0 = true).card = if d3 u0 ≤ 2 then 7 - 2 * d3 u0 - (if (0 : Fin 5) = 0 then 1 else 0) else 0; rw [hdu0]; decide
          · change (Finset.univ.filter fun t : Fin 7 => tab t 1 = true).card = if d3 u1 ≤ 2 then 7 - 2 * d3 u1 - (if (1 : Fin 5) = 0 then 1 else 0) else 0; rw [hdu1]; decide
          · change (Finset.univ.filter fun t : Fin 7 => tab t 2 = true).card = if d3 w0 ≤ 2 then 7 - 2 * d3 w0 - (if (2 : Fin 5) = 0 then 1 else 0) else 0; rw [hdw0]; decide
          · change (Finset.univ.filter fun t : Fin 7 => tab t 3 = true).card = if d3 w1 ≤ 2 then 7 - 2 * d3 w1 - (if (3 : Fin 5) = 0 then 1 else 0) else 0; rw [hdw1]; decide
          · change (Finset.univ.filter fun t : Fin 7 => tab t 4 = true).card = if d3 w2 ≤ 2 then 7 - 2 * d3 w2 - (if (4 : Fin 5) = 0 then 1 else 0) else 0; rw [hdw2]; decide)
        (fun t i hti => by
          rcases t with ⟨t, ht⟩; rcases i with ⟨i, hi⟩
          have hv_in5 : v ⟨i, hi⟩ ∈ Vout.erase vstar := by interval_cases i <;> assumption
          have hdi : d3 (v ⟨i, hi⟩) = if i < 2 then 1 else 2 := by
            interval_cases i <;> simp only [v, Nat.reduceLT, ↓reduceIte] <;> assumption
          by_cases ht0 : t = 0
          · subst ht0
            have hcol : cols ⟨0, ht⟩ = c6 := rfl
            have hlb_eq : lb ⟨0, ht⟩ ⟨i, hi⟩ = 4 := rfl
            rw [hcol, hlb_eq]
            have hi2 : i < 2 := by interval_cases i <;> first | omega | (simp [tab] at hti)
            have hnotT : v ⟨i, hi⟩ ∉ T6 := by
              interval_cases i <;> first | omega | exact (mem_sdiff.mp hu0_U).2 | exact (mem_sdiff.mp hu1_U).2
            exact hav_c6 (v ⟨i, hi⟩) hv_in5 hnotT
          · by_cases ht6 : t = 6
            · subst ht6
              have hcol : cols ⟨6, ht⟩ = clast := rfl
              have hlb_eq : lb ⟨6, ht⟩ ⟨i, hi⟩ = 9 - 2 * d3 (v ⟨i, hi⟩) := by
                change (if i < 2 then 7 else 5) = 9 - 2 * d3 (v ⟨i, hi⟩)
                rw [hdi]; split_ifs <;> omega
              rw [hcol, hlb_eq]
              exact hav_s3 (v ⟨i, hi⟩) (mem_erase.mp hv_in5).2 clast hclast3
            · have hlb_eq : lb ⟨t, ht⟩ ⟨i, hi⟩ = 7 - 2 * d3 (v ⟨i, hi⟩) := by
                dsimp only [lb]; rw [if_neg ht0, if_neg ht6, hdi]; split_ifs <;> omega
              rw [hlb_eq]
              interval_cases t
              · exact absurd rfl ht0
              · exact hav_cv (v ⟨i, hi⟩) hv_in5 w2 hw2_5 (fun h => by
                  have h4 : (⟨i, hi⟩ : Fin 5) = 4 := hv_inj h
                  have h4' : i = 4 := congrArg Fin.val h4; subst h4'; simp [tab] at hti)
              · exact hav_cv (v ⟨i, hi⟩) hv_in5 w1 hw1_5 (fun h => by
                  have h3 : (⟨i, hi⟩ : Fin 5) = 3 := hv_inj h
                  have h3' : i = 3 := congrArg Fin.val h3; subst h3'; simp [tab] at hti)
              · exact hav_cv (v ⟨i, hi⟩) hv_in5 w0 hw0_5 (fun h => by
                  have h2 : (⟨i, hi⟩ : Fin 5) = 2 := hv_inj h
                  have h2' : i = 2 := congrArg Fin.val h2; subst h2'; simp [tab] at hti)
              · exact hav_cv (v ⟨i, hi⟩) hv_in5 u0 hu0_5 (fun h => by
                  have h0 : (⟨i, hi⟩ : Fin 5) = 0 := hv_inj h
                  have h0' : i = 0 := congrArg Fin.val h0; subst h0'; simp [tab] at hti)
              · exact hav_cv (v ⟨i, hi⟩) hv_in5 u1 hu1_5 (fun h => by
                  have h1 : (⟨i, hi⟩ : Fin 5) = 1 := hv_inj h
                  have h1' : i = 1 := congrArg Fin.val h1; subst h1'; simp [tab] at hti)
              · exact absurd rfl ht6)
        (by decide)
        (by decide)



set_option maxHeartbeats 800000 in
/-- Double-counting bound on any subset H of Vout: sum_{v in H} d3(v) <= |Out| + |H|*(|H|-1)/2. -/
lemma fano_sum_deg_subset_le (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (K7 : Finset (Finset (Fin 13)))
    (_hK7_sub : K7 ⊆ L.filter fun b => 3 ≤ b.card)
    (H : Finset (Fin 13)) (hH_sub : H ⊆ Finset.univ \ K7.biUnion id) :
    ∑ v ∈ H, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤
      ((L.filter fun b => 3 ≤ b.card) \ K7).card + H.card * (H.card - 1) / 2 := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Out := L3 \ K7
  have hd_eq : ∀ v ∈ H, (L3.filter fun b => v ∈ b).card = (Out.filter fun b => v ∈ b).card := by
    intro v hv
    congr 1; ext b; simp only [mem_filter, Out, mem_sdiff]
    constructor
    · rintro ⟨hbL3, hvb⟩
      refine ⟨⟨hbL3, fun hbK7 => (mem_sdiff.mp (hH_sub hv)).2 (mem_biUnion.mpr ⟨b, hbK7, hvb⟩)⟩, hvb⟩
    · rintro ⟨⟨hbL3, _⟩, hvb⟩; exact ⟨hbL3, hvb⟩
  have hsum_comm : ∑ v ∈ H, (Out.filter fun b => v ∈ b).card = ∑ t ∈ Out, (t ∩ H).card := by
    calc ∑ v ∈ H, (Out.filter fun b => v ∈ b).card
        = ∑ v ∈ H, ∑ t ∈ Out, if v ∈ t then 1 else 0 :=
          sum_congr rfl fun v _ => by rw [card_filter]
      _ = ∑ t ∈ Out, ∑ v ∈ H, if v ∈ t then 1 else 0 := sum_comm
      _ = ∑ t ∈ Out, (t ∩ H).card := sum_congr rfl fun t _ => by
          rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
  let P := H.powersetCard 2
  have hP_card : P.card = H.card * (H.card - 1) / 2 := by
    rw [card_powersetCard, Nat.choose_two_right]
  have hpw : (Out : Set (Finset (Fin 13))).PairwiseDisjoint fun t => (t ∩ H).powersetCard 2 := by
    intro t₁ ht₁ t₂ ht₂ hne
    change Disjoint ((t₁ ∩ H).powersetCard 2) ((t₂ ∩ H).powersetCard 2)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [mem_powersetCard] at hp₁ hp₂
    have hsub : p ⊆ t₁ ∩ t₂ := subset_inter (hp₁.1.trans inter_subset_left) (hp₂.1.trans inter_subset_left)
    have h1 := hlin t₁ (mem_filter.mp (mem_sdiff.mp ht₁).1).1 t₂ (mem_filter.mp (mem_sdiff.mp ht₂).1).1 hne
    have h2 : 2 ≤ (t₁ ∩ t₂).card := hp₁.2 ▸ card_le_card hsub
    omega
  have hbi_sub : Out.biUnion (fun t => (t ∩ H).powersetCard 2) ⊆ P := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨t, _, hpt⟩
    rw [mem_powersetCard] at hpt ⊢
    exact ⟨hpt.1.trans inter_subset_right, hpt.2⟩
  have hsum_pairs : ∑ t ∈ Out, ((t ∩ H).powersetCard 2).card ≤ P.card := by
    rw [← card_biUnion hpw]; exact card_le_card hbi_sub
  have hpt_le : ∀ t ∈ Out, (t ∩ H).card ≤ 1 + ((t ∩ H).powersetCard 2).card := by
    intro t ht
    rw [card_powersetCard, Nat.choose_two_right]
    have hle3 : (t ∩ H).card ≤ 3 :=
      (card_le_card inter_subset_left).trans (hb3 t (mem_filter.mp (mem_sdiff.mp ht).1).1)
    have hcases : (t ∩ H).card = 0 ∨ (t ∩ H).card = 1 ∨ (t ∩ H).card = 2 ∨ (t ∩ H).card = 3 := by omega
    rcases hcases with h | h | h | h <;> simp [h]
  have htot := Finset.sum_le_sum hpt_le
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at htot
  change ∑ v ∈ H, (L3.filter fun b => v ∈ b).card ≤ Out.card + H.card * (H.card - 1) / 2
  rw [sum_congr rfl hd_eq, hsum_comm]
  omega

/-- Sum of d3 over Vout is at least 2 * |Out|. -/
lemma fano_sum_deg_Vout_ge (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (K7 : Finset (Finset (Fin 13)))
    (hK7_sub : K7 ⊆ L.filter fun b => 3 ≤ b.card)
    (hpair_cov : ∀ u ∈ K7.biUnion id, ∀ w ∈ K7.biUnion id, u ≠ w → ∃ a ∈ K7, u ∈ a ∧ w ∈ a) :
    2 * ((L.filter fun b => 3 ≤ b.card) \ K7).card ≤
      ∑ v ∈ Finset.univ \ K7.biUnion id,
        ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let VF := K7.biUnion id
  let Vout := Finset.univ \ VF
  let Out := L3 \ K7
  have hd_eq : ∀ v ∈ Vout, (L3.filter fun b => v ∈ b).card = (Out.filter fun b => v ∈ b).card := by
    intro v hv
    congr 1; ext b; simp only [mem_filter, Out, mem_sdiff]
    constructor
    · rintro ⟨hbL3, hvb⟩
      exact ⟨⟨hbL3, fun hbK7 => (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨b, hbK7, hvb⟩)⟩, hvb⟩
    · rintro ⟨⟨hbL3, _⟩, hvb⟩; exact ⟨hbL3, hvb⟩
  have hsum_comm : ∑ v ∈ Vout, (Out.filter fun b => v ∈ b).card = ∑ t ∈ Out, (t ∩ Vout).card := by
    calc ∑ v ∈ Vout, (Out.filter fun b => v ∈ b).card
        = ∑ v ∈ Vout, ∑ t ∈ Out, if v ∈ t then 1 else 0 :=
          sum_congr rfl fun v _ => by rw [card_filter]
      _ = ∑ t ∈ Out, ∑ v ∈ Vout, if v ∈ t then 1 else 0 := sum_comm
      _ = ∑ t ∈ Out, (t ∩ Vout).card := sum_congr rfl fun t _ => by
          rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
  change 2 * Out.card ≤ ∑ v ∈ Vout, (L3.filter fun b => v ∈ b).card
  rw [sum_congr rfl hd_eq, hsum_comm]
  have hge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card := fun t ht =>
    (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2).2
  calc 2 * Out.card = ∑ _t ∈ Out, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ t ∈ Out, (t ∩ Vout).card := sum_le_sum hge2

/-- At most 2 vertices in Vout have d3 = 0 when |Out| >= 5. -/
lemma fano_n0_le2 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (K7 : Finset (Finset (Fin 13)))
    (hK7_sub : K7 ⊆ L.filter fun b => 3 ≤ b.card)
    (hVF_c : (K7.biUnion id).card = 7)
    (hpair_cov : ∀ u ∈ K7.biUnion id, ∀ w ∈ K7.biUnion id, u ≠ w → ∃ a ∈ K7, u ∈ a ∧ w ∈ a)
    (hOut5 : 5 ≤ ((L.filter fun b => 3 ≤ b.card) \ K7).card) :
    ((Finset.univ \ K7.biUnion id).filter fun v =>
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 0).card ≤ 2 := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Vout := Finset.univ \ K7.biUnion id
  let D0 := Vout.filter fun v => (L3.filter fun b => v ∈ b).card = 0
  let Pos := Vout \ D0
  have hVout_c : Vout.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hVF_c]
  have hD0_sub : D0 ⊆ Vout := filter_subset _ Vout
  have hPos_c : Pos.card + D0.card = 6 := by
    have := card_sdiff_add_card_eq_card hD0_sub
    change Pos.card + D0.card = Vout.card at this
    omega
  have hsum_eq : ∑ v ∈ Vout, (L3.filter fun b => v ∈ b).card =
      ∑ v ∈ Pos, (L3.filter fun b => v ∈ b).card := by
    have hsp := sum_sdiff hD0_sub (f := fun v => (L3.filter fun b => v ∈ b).card)
    have h0 : ∑ v ∈ D0, (L3.filter fun b => v ∈ b).card = 0 :=
      sum_eq_zero fun v hv => (mem_filter.mp hv).2
    change ∑ v ∈ Pos, (L3.filter fun b => v ∈ b).card + ∑ v ∈ D0, (L3.filter fun b => v ∈ b).card =
      ∑ v ∈ Vout, (L3.filter fun b => v ∈ b).card at hsp
    omega
  have hge : 2 * (L3 \ K7).card ≤ ∑ v ∈ Vout, (L3.filter fun b => v ∈ b).card :=
    fano_sum_deg_Vout_ge L hlin hb3 K7 hK7_sub hpair_cov
  have hle : ∑ v ∈ Pos, (L3.filter fun b => v ∈ b).card ≤ (L3 \ K7).card + Pos.card * (Pos.card - 1) / 2 :=
    fano_sum_deg_subset_le L hlin hb3 K7 hK7_sub Pos sdiff_subset
  rw [hsum_eq] at hge
  change D0.card ≤ 2
  by_contra hgt; push Not at hgt
  have hPos_le3 : Pos.card ≤ 3 := by omega
  have hch : Pos.card * (Pos.card - 1) / 2 ≤ 3 := by
    have : Pos.card = 0 ∨ Pos.card = 1 ∨ Pos.card = 2 ∨ Pos.card = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  change 5 ≤ (L3 \ K7).card at hOut5
  omega

/-- Vout-only lower bound on avail(v, c) for v in Vout and c in s6 (v not in S c). -/
lemma fano_avail_vout (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (Sc : Finset (Fin 13)) (hSc6 : Sc.card = 6)
    (v : Fin 13) (hv : v ∉ Sc)
    (hd3 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 3) :
    6 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
      ((Finset.univ.filter fun w : Fin 13 =>
        w ≠ v ∧ ∃ b ∈ L.filter fun b => 3 ≤ b.card, v ∈ b ∧ w ∈ b) ∩ Sc).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e Sc).card := by
  have hex := avail_exact_n4_zero L hsize hlin hcov hb3 Sc v hv
  have hN_eq : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion (fun b => b.erase v) =
      Finset.univ.filter fun w : Fin 13 =>
        w ≠ v ∧ ∃ b ∈ L.filter fun b => 3 ≤ b.card, v ∈ b ∧ w ∈ b := by
    ext w; simp only [mem_biUnion, mem_filter, mem_erase, mem_univ, true_and]
    constructor
    · rintro ⟨b, ⟨hb, hvb⟩, hwv, hwb⟩; exact ⟨hwv, b, hb, hvb, hwb⟩
    · rintro ⟨hwv, b, hb, hvb, hwb⟩; exact ⟨b, ⟨hb, hvb⟩, hwv, hwb⟩
  dsimp only at hex
  rw [hSc6, hN_eq] at hex; omega

set_option maxHeartbeats 800000 in
/-- Bijection between Out = L3 \ K7 and s6 = {c : |S c| = 6} under c3. -/
lemma fano_s6_bij_out (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (K7 : Finset (Finset (Fin 13)))
    (hK7_sub : K7 ⊆ L.filter fun b => 3 ≤ b.card)
    (hpair_cov : ∀ u ∈ K7.biUnion id, ∀ w ∈ K7.biUnion id, u ≠ w → ∃ a ∈ K7, u ∈ a ∧ w ∈ a)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (_hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    (hS_card : ∀ c : Fin 7, (S c).card = 3 ∨ (S c).card = 6)
    (hS_3 : ∀ c : Fin 7, (S c).card = 3 → S c ⊆ K7.biUnion id)
    (hS_6 : ∀ c : Fin 7, (S c).card = 6 →
      ∃ t ∈ (L.filter fun b => 3 ≤ b.card) \ K7,
        S c \ K7.biUnion id = t \ K7.biUnion id ∧ (S c \ K7.biUnion id).card ≥ 2)
    (hs6_card : (Finset.univ.filter fun c : Fin 7 => (S c).card = 6).card =
      ((L.filter fun b => 3 ≤ b.card) \ K7).card) :
    (∀ a : ↑(L.filter fun b => 3 ≤ b.card), a.1 ∈ (L.filter fun b => 3 ≤ b.card) \ K7 →
      (S (c3 a)).card = 6 ∧ S (c3 a) \ K7.biUnion id = a.1 \ K7.biUnion id) ∧
    (∀ c : Fin 7, (S c).card = 6 → ∀ t, ∀ ht : t ∈ (L.filter fun b => 3 ≤ b.card) \ K7,
      S c \ K7.biUnion id = t \ K7.biUnion id → c = c3 ⟨t, (mem_sdiff.mp ht).1⟩) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let VF := K7.biUnion id
  let Vout := Finset.univ \ VF
  let Out := L3 \ K7
  let s6 := Finset.univ.filter fun c : Fin 7 => (S c).card = 6
  have hge2_sdiff : ∀ t ∈ Out, 2 ≤ (t \ VF).card := by
    intro t ht
    have h1 := (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2).2
    have h2 : t \ VF = t ∩ Vout := by ext z; simp [Vout]
    rw [h2]; exact h1
  have hca6 : ∀ a : ↑L3, a.1 ∈ Out → (S (c3 a)).card = 6 := by
    intro a ha
    have h2 := hge2_sdiff a.1 ha
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (a.1 \ VF).card)
    exact (hS_card (c3 a)).resolve_left fun h3 =>
      (mem_sdiff.mp hz).2 (hS_3 (c3 a) h3 (hS_cov a (mem_sdiff.mp hz).1))
  have hpart1 : ∀ a : ↑L3, a.1 ∈ Out → (S (c3 a)).card = 6 ∧ S (c3 a) \ VF = a.1 \ VF := by
    intro a ha
    refine ⟨hca6 a ha, ?_⟩
    obtain ⟨t0, ht0Out, ht0_eq, _⟩ := hS_6 (c3 a) (hca6 a ha)
    have hsa : a.1 \ VF ⊆ t0 \ VF := by
      rw [← ht0_eq]; exact fun z hz => mem_sdiff.mpr ⟨hS_cov a (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩
    have ha_eq : a.1 = t0 := by
      by_contra hne
      have h1 := hlin a.1 (mem_filter.mp a.2).1 t0 (mem_filter.mp (mem_sdiff.mp ht0Out).1).1 hne
      have h2 : (a.1 \ VF).card ≤ (a.1 ∩ t0).card :=
        card_le_card fun z hz => mem_inter.mpr ⟨(mem_sdiff.mp hz).1, (mem_sdiff.mp (hsa hz)).1⟩
      have h3 := hge2_sdiff a.1 ha
      omega
    rw [ht0_eq, ha_eq]
  have hinj : Set.InjOn c3 {x : ↑L3 | x.1 ∈ Out} := by
    intro a ha b hb hab
    by_contra hne
    have h1 := (hpart1 a ha).2
    have h2 := (hpart1 b hb).2
    rw [hab] at h1
    have heq : a.1 \ VF = b.1 \ VF := h1.symm.trans h2
    have hlin' := hlin a.1 (mem_filter.mp a.2).1 b.1 (mem_filter.mp b.2).1 (fun h => hne (Subtype.ext h))
    have hsub : a.1 \ VF ⊆ a.1 ∩ b.1 := fun z hz =>
      mem_inter.mpr ⟨(mem_sdiff.mp hz).1, (mem_sdiff.mp (heq ▸ hz)).1⟩
    have hga := hge2_sdiff a.1 ha
    have hle := card_le_card hsub
    omega
  let OutSub : Finset ↑L3 := Finset.univ.filter fun x : ↑L3 => x.1 ∈ Out
  have hOutSub_c : OutSub.card = Out.card := by
    have hbij : OutSub.image Subtype.val = Out := by
      ext x; simp only [mem_image, mem_filter, mem_univ, true_and, OutSub]
      exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ ha, fun hx => ⟨⟨x, (mem_sdiff.mp hx).1⟩, hx, rfl⟩⟩
    rw [← hbij, card_image_of_injective _ Subtype.val_injective]
  have himg_sub : OutSub.image c3 ⊆ s6 := by
    intro c' hc'; rcases mem_image.mp hc' with ⟨a, ha, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, hca6 a (mem_filter.mp ha).2⟩
  have hinj_out : Set.InjOn c3 (OutSub : Set ↑L3) := fun a ha b hb hab =>
    hinj (mem_filter.mp ha).2 (mem_filter.mp hb).2 hab
  have himg_eq : OutSub.image c3 = s6 :=
    eq_of_subset_of_card_le himg_sub (by
      rw [card_image_of_injOn hinj_out, hOutSub_c]
      exact le_of_eq hs6_card)
  refine ⟨hpart1, ?_⟩
  intro c hc6 t htOut hteq
  have hc_s6 : c ∈ s6 := mem_filter.mpr ⟨mem_univ _, hc6⟩
  obtain ⟨a, ha, hac⟩ := mem_image.mp (himg_eq.symm ▸ hc_s6)
  have h1 := (hpart1 a (mem_filter.mp ha).2).2
  rw [hac, hteq] at h1
  have ha_eq : a.1 = t := by
    by_contra hne
    have hlin' := hlin a.1 (mem_filter.mp a.2).1 t (mem_filter.mp (mem_sdiff.mp htOut).1).1 hne
    have hsub : t \ VF ⊆ a.1 ∩ t := fun z hz =>
      mem_inter.mpr ⟨(mem_sdiff.mp (h1 ▸ hz)).1, (mem_sdiff.mp hz).1⟩
    have hgt := hge2_sdiff t htOut
    have hle := card_le_card hsub
    omega
  rw [← hac]; congr 1; exact Subtype.ext ha_eq

set_option maxHeartbeats 800000 in
/-- In Fano K7 with |Out| = 6, every v in Vout with d3(v) = 2 has at least 2 free s6 colors
    with avail(v, c) >= 3. -/
lemma fano_g2_ge2_of_out6 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (K7 : Finset (Finset (Fin 13)))
    (hK7_sub : K7 ⊆ L.filter fun b => 3 ≤ b.card)
    (hK7_card : K7.card = 7)
    (hVF_c : (K7.biUnion id).card = 7)
    (hVF_deg3 : ∀ v ∈ K7.biUnion id, (K7.filter fun b => v ∈ b).card = 3)
    (hpair_cov : ∀ u ∈ K7.biUnion id, ∀ w ∈ K7.biUnion id, u ≠ w → ∃ a ∈ K7, u ∈ a ∧ w ∈ a)
    (hOut6 : ((L.filter fun b => 3 ≤ b.card) \ K7).card = 6)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    (hS_card : ∀ c : Fin 7, (S c).card = 3 ∨ (S c).card = 6)
    (hS_3 : ∀ c : Fin 7, (S c).card = 3 → S c ⊆ K7.biUnion id)
    (hS_6 : ∀ c : Fin 7, (S c).card = 6 →
      ∃ t ∈ (L.filter fun b => 3 ≤ b.card) \ K7,
        S c \ K7.biUnion id = t \ K7.biUnion id ∧ (S c \ K7.biUnion id).card ≥ 2)
    (hs6_card : (Finset.univ.filter fun c : Fin 7 => (S c).card = 6).card = 6)
    (v : Fin 13) (hv_out : v ∈ Finset.univ \ K7.biUnion id)
    (hdv : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 2) :
    2 ≤ ((Finset.univ.filter fun c : Fin 7 => (S c).card = 6).filter fun c =>
      v ∉ S c ∧ 3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let VF := K7.biUnion id
  let Vout := Finset.univ \ VF
  let Out := L3 \ K7
  let s6 := Finset.univ.filter fun c : Fin 7 => (S c).card = 6
  let N3v := Finset.univ.filter fun w : Fin 13 => w ≠ v ∧ ∃ b ∈ L3, v ∈ b ∧ w ∈ b
  have hbij := fano_s6_bij_out L hlin hb3 K7 hK7_sub hpair_cov c3 hc3 S hS_cov hS_card hS_3 hS_6 (by rw [hs6_card, hOut6])
  have hVout_c : Vout.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hVF_c]
  have htv_sub : (L3.filter fun b => v ∈ b) ⊆ Out := fun b hb => by
    rw [mem_filter] at hb; exact mem_sdiff.mpr ⟨hb.1, fun hbK7 =>
      (mem_sdiff.mp hv_out).2 (mem_biUnion.mpr ⟨b, hbK7, hb.2⟩)⟩
  obtain ⟨t1, t2, ht12, htv_eq⟩ := card_eq_two.mp hdv
  have ht1_mem : t1 ∈ L3.filter fun b => v ∈ b := htv_eq ▸ mem_insert_self _ _
  have ht2_mem : t2 ∈ L3.filter fun b => v ∈ b := htv_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have ht1_Out : t1 ∈ Out := htv_sub ht1_mem
  have ht2_Out : t2 ∈ Out := htv_sub ht2_mem
  have ht1_L3 : t1 ∈ L3 := (mem_filter.mp ht1_mem).1
  have ht2_L3 : t2 ∈ L3 := (mem_filter.mp ht2_mem).1
  have hv_t1 : v ∈ t1 := (mem_filter.mp ht1_mem).2
  have hv_t2 : v ∈ t2 := (mem_filter.mp ht2_mem).2
  let c1 : Fin 7 := c3 ⟨t1, ht1_L3⟩
  let c2 : Fin 7 := c3 ⟨t2, ht2_L3⟩
  have hc12 : c1 ≠ c2 := hc3 ⟨t1, ht1_L3⟩ ⟨t2, ht2_L3⟩ (fun h => ht12 (congrArg Subtype.val h)) ⟨v, mem_inter.mpr ⟨hv_t1, hv_t2⟩⟩
  have hc1_s6 : c1 ∈ s6 := mem_filter.mpr ⟨mem_univ _, (hbij.1 ⟨t1, ht1_L3⟩ ht1_Out).1⟩
  have hc2_s6 : c2 ∈ s6 := mem_filter.mpr ⟨mem_univ _, (hbij.1 ⟨t2, ht2_L3⟩ ht2_Out).1⟩
  let Free := s6 \ {c1, c2}
  have hFree_mem : ∀ c, c ∈ Free ↔ c ∈ s6 ∧ v ∉ S c := by
    intro c; simp only [Free, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hc6, hne⟩
      refine ⟨hc6, fun hvc => ?_⟩
      obtain ⟨t, htOut, ht_eq, _⟩ := hS_6 c (mem_filter.mp hc6).2
      have hvt : v ∈ t := (mem_sdiff.mp (ht_eq ▸ mem_sdiff.mpr ⟨hvc, (mem_sdiff.mp hv_out).2⟩)).1
      have ht_in : t ∈ L3.filter fun b => v ∈ b := mem_filter.mpr ⟨(mem_sdiff.mp htOut).1, hvt⟩
      rw [htv_eq] at ht_in
      rcases mem_insert.mp ht_in with h1 | h2
      · subst h1; exact hne (Or.inl (hbij.2 c (mem_filter.mp hc6).2 t htOut ht_eq))
      · have h2' : t = t2 := mem_singleton.mp h2
        subst h2'; exact hne (Or.inr (hbij.2 c (mem_filter.mp hc6).2 t htOut ht_eq))
    · rintro ⟨hc6, hvnc⟩
      refine ⟨hc6, ?_⟩
      rintro (rfl | rfl)
      · exact hvnc (hS_cov ⟨t1, ht1_L3⟩ hv_t1)
      · exact hvnc (hS_cov ⟨t2, ht2_L3⟩ hv_t2)
  have hFree_c : Free.card = 4 := by
    have hsub : ({c1, c2} : Finset (Fin 7)) ⊆ s6 := by
      intro x hx; rcases mem_insert.mp hx with rfl | h2
      · exact hc1_s6
      · exact mem_singleton.mp h2 ▸ hc2_s6
    rw [card_sdiff_of_subset hsub, hs6_card, card_pair hc12]
  have hav_of_hit : ∀ c ∈ Free, (N3v ∩ S c).Nonempty →
      3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card := by
    intro c hc hne
    have hvnc : v ∉ S c := (hFree_mem c).mp hc |>.2
    have h1 := fano_avail_vout L hsize hlin hcov hb3 (S c) (mem_filter.mp (mem_sdiff.mp hc).1).2 v hvnc (by omega)
    rw [hdv] at h1
    have hpos : 1 ≤ (N3v ∩ S c).card := card_pos.mpr hne
    have hNeq : (Finset.univ.filter fun w : Fin 13 =>
        w ≠ v ∧ ∃ b ∈ L.filter fun b => 3 ≤ b.card, v ∈ b ∧ w ∈ b) = N3v := by
      ext w; simp [N3v, L3]
    rw [hNeq] at h1
    omega
  have ht1_c : t1.card = 3 := le_antisymm (hb3 t1 (mem_filter.mp ht1_L3).1) (mem_filter.mp ht1_L3).2
  have ht2_c : t2.card = 3 := le_antisymm (hb3 t2 (mem_filter.mp ht2_L3).1) (mem_filter.mp ht2_L3).2
  have ht1_vf_le1 : (t1 ∩ VF).card ≤ 1 :=
    (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov t1 ht1_L3 (mem_sdiff.mp ht1_Out).2).1
  have ht2_vf_le1 : (t2 ∩ VF).card ≤ 1 :=
    (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov t2 ht2_L3 (mem_sdiff.mp ht2_Out).2).1
  change 2 ≤ (s6.filter fun c =>
    v ∉ S c ∧ 3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card).card
  by_cases hbig : (t1 ∩ VF).card = 0 ∨ (t2 ∩ VF).card = 0
  · let Nout := N3v ∩ Vout
    have hdisj_t12 : Disjoint (t1.erase v ∩ Vout) (t2.erase v ∩ Vout) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have h1 := hlin t1 (mem_filter.mp ht1_L3).1 t2 (mem_filter.mp ht2_L3).1 ht12
      have hvw : v ≠ w := (mem_erase.mp (mem_inter.mp hw1).1).1.symm
      have hsub : ({v, w} : Finset (Fin 13)) ⊆ t1 ∩ t2 := by
        intro z hz; rcases mem_insert.mp hz with rfl | h2
        · exact mem_inter.mpr ⟨hv_t1, hv_t2⟩
        · rw [mem_singleton.mp h2]
          exact mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp hw1).1).2, (mem_erase.mp (mem_inter.mp hw2).1).2⟩
      have h2 := card_le_card hsub; rw [card_pair hvw] at h2; omega
    have hNout_sub : (t1.erase v ∩ Vout) ∪ (t2.erase v ∩ Vout) ⊆ Nout := by
      intro w hw; rcases mem_union.mp hw with h1 | h2
      · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_erase.mp (mem_inter.mp h1).1).1,
          ⟨t1, ht1_L3, hv_t1, (mem_erase.mp (mem_inter.mp h1).1).2⟩⟩, (mem_inter.mp h1).2⟩
      · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_erase.mp (mem_inter.mp h2).1).1,
          ⟨t2, ht2_L3, hv_t2, (mem_erase.mp (mem_inter.mp h2).1).2⟩⟩, (mem_inter.mp h2).2⟩
    have h1_c : (t1.erase v ∩ Vout).card = (t1 ∩ Vout).card - 1 := by
      have : t1.erase v ∩ Vout = (t1 ∩ Vout).erase v := by ext z; simp
      rw [this, card_erase_of_mem (mem_inter.mpr ⟨hv_t1, hv_out⟩)]
    have h2_c : (t2.erase v ∩ Vout).card = (t2 ∩ Vout).card - 1 := by
      have : t2.erase v ∩ Vout = (t2 ∩ Vout).erase v := by ext z; simp
      rw [this, card_erase_of_mem (mem_inter.mpr ⟨hv_t2, hv_out⟩)]
    have ht1_sp : (t1 ∩ Vout).card + (t1 ∩ VF).card = 3 := by
      have h := card_sdiff_add_card_inter t1 VF
      have h1 : t1 \ VF = t1 ∩ Vout := by ext z; simp [Vout]
      rw [h1, ht1_c] at h; exact h
    have ht2_sp : (t2 ∩ Vout).card + (t2 ∩ VF).card = 3 := by
      have h := card_sdiff_add_card_inter t2 VF
      have h1 : t2 \ VF = t2 ∩ Vout := by ext z; simp [Vout]
      rw [h1, ht2_c] at h; exact h
    have hNout_ge3 : 3 ≤ Nout.card := by
      have hu := card_le_card hNout_sub
      rw [card_union_of_disjoint hdisj_t12, h1_c, h2_c] at hu
      rcases hbig with h0 | h0 <;> omega
    let B := Vout \ insert v Nout
    have hvnN : v ∉ Nout := fun h => (mem_filter.mp (mem_inter.mp h).1).2.1 rfl
    have hB_le2 : B.card ≤ 2 := by
      have hsub : insert v Nout ⊆ Vout := insert_subset hv_out inter_subset_right
      have hsd := card_sdiff_of_subset hsub
      change B.card = Vout.card - (insert v Nout).card at hsd
      rw [hVout_c, card_insert_of_notMem hvnN] at hsd; omega
    let Bad := Free.filter fun c => ¬ (N3v ∩ S c).Nonempty
    have hBad_le1 : Bad.card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨ca, hca, cb, hcb, hcab⟩ := one_lt_card.mp hgt
      obtain ⟨ta, htaOut, hta_eq, hta_ge2⟩ := hS_6 ca (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hca).1).1).2
      obtain ⟨tb, htbOut, htb_eq, htb_ge2⟩ := hS_6 cb (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hcb).1).1).2
      have hta_B : ta \ VF ⊆ B := by
        intro z hz
        have hzS : z ∈ S ca := (mem_sdiff.mp (hta_eq.symm ▸ hz)).1
        have hzV : z ∈ Vout := mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩
        refine mem_sdiff.mpr ⟨hzV, fun hzI => ?_⟩
        rcases mem_insert.mp hzI with rfl | hzN
        · exact ((hFree_mem ca).mp (mem_filter.mp hca).1).2 hzS
        · exact (mem_filter.mp hca).2 ⟨z, mem_inter.mpr ⟨(mem_inter.mp hzN).1, hzS⟩⟩
      have htb_B : tb \ VF ⊆ B := by
        intro z hz
        have hzS : z ∈ S cb := (mem_sdiff.mp (htb_eq.symm ▸ hz)).1
        have hzV : z ∈ Vout := mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩
        refine mem_sdiff.mpr ⟨hzV, fun hzI => ?_⟩
        rcases mem_insert.mp hzI with rfl | hzN
        · exact ((hFree_mem cb).mp (mem_filter.mp hcb).1).2 hzS
        · exact (mem_filter.mp hcb).2 ⟨z, mem_inter.mpr ⟨(mem_inter.mp hzN).1, hzS⟩⟩
      have hta_eq_B : ta \ VF = B := eq_of_subset_of_card_le hta_B (by rw [← hta_eq]; omega)
      have htb_eq_B : tb \ VF = B := eq_of_subset_of_card_le htb_B (by rw [← htb_eq]; omega)
      have hta_eq_tb : ta = tb := by
        by_contra hne_t
        have h1 := hlin ta (mem_filter.mp (mem_sdiff.mp htaOut).1).1 tb (mem_filter.mp (mem_sdiff.mp htbOut).1).1 hne_t
        have h2 : B.card ≤ (ta ∩ tb).card := card_le_card fun z hz =>
          mem_inter.mpr ⟨(mem_sdiff.mp (hta_eq_B.symm ▸ hz)).1, (mem_sdiff.mp (htb_eq_B.symm ▸ hz)).1⟩
        rw [← hta_eq_B, ← hta_eq] at h2; omega
      subst hta_eq_tb
      have h1 := hbij.2 ca (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hca).1).1).2 ta htaOut hta_eq
      have h2 := hbij.2 cb (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hcb).1).1).2 ta htaOut htb_eq
      exact hcab (h1.trans h2.symm)
    have hgood_sub : Free \ Bad ⊆ s6.filter fun c =>
        v ∉ S c ∧ 3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card := by
      intro c hc
      have hcF : c ∈ Free := (mem_sdiff.mp hc).1
      have hhit : (N3v ∩ S c).Nonempty := by
        by_contra hno; exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨hcF, hno⟩)
      exact mem_filter.mpr ⟨(mem_sdiff.mp hcF).1, ((hFree_mem c).mp hcF).2, hav_of_hit c hcF hhit⟩
    have hBad_sub : Bad ⊆ Free := filter_subset _ Free
    have hsd := card_sdiff_of_subset hBad_sub
    have hle := card_le_card hgood_sub
    omega
  · push Not at hbig
    have ht1_vf1 : (t1 ∩ VF).card = 1 := by omega
    have ht2_vf1 : (t2 ∩ VF).card = 1 := by omega
    obtain ⟨p1, hp1_eq⟩ := card_eq_one.mp ht1_vf1
    obtain ⟨p2, hp2_eq⟩ := card_eq_one.mp ht2_vf1
    have hp1_mem : p1 ∈ t1 ∩ VF := hp1_eq ▸ mem_singleton_self p1
    have hp2_mem : p2 ∈ t2 ∩ VF := hp2_eq ▸ mem_singleton_self p2
    have hp1_VF : p1 ∈ VF := (mem_inter.mp hp1_mem).2
    have hp2_VF : p2 ∈ VF := (mem_inter.mp hp2_mem).2
    have hp1_N3 : p1 ∈ N3v := mem_filter.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp hv_out).2 (h ▸ hp1_VF),
      ⟨t1, ht1_L3, hv_t1, (mem_inter.mp hp1_mem).1⟩⟩
    have hp2_N3 : p2 ∈ N3v := mem_filter.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp hv_out).2 (h ▸ hp2_VF),
      ⟨t2, ht2_L3, hv_t2, (mem_inter.mp hp2_mem).1⟩⟩
    let K7Sub : Finset ↑L3 := Finset.univ.filter fun x : ↑L3 => x.1 ∈ K7
    have hc3_K7_inj : Set.InjOn c3 (K7Sub : Set ↑L3) := by
      intro a ha b hb hab
      by_contra hne
      have haK : a.1 ∈ K7 := (mem_filter.mp ha).2
      have hbK : b.1 ∈ K7 := (mem_filter.mp hb).2
      have hdisj : Disjoint a.1 b.1 := by
        rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne_i
        exact hc3 a b hne (nonempty_iff_ne_empty.mpr hne_i) hab
      have ha3 : a.1.card = 3 := le_antisymm (hb3 a.1 (mem_filter.mp a.2).1) (mem_filter.mp a.2).2
      have hb3' : b.1.card = 3 := le_antisymm (hb3 b.1 (mem_filter.mp b.2).1) (mem_filter.mp b.2).2
      let K5 := (K7.erase a.1).erase b.1
      have hK5_c : K5.card = 5 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), hbK⟩),
            card_erase_of_mem haK, hK7_card]
      have hle_sum : (a.1 ×ˢ b.1).card ≤ ∑ l ∈ K5, ((l ∩ a.1) ×ˢ (l ∩ b.1)).card := by
        have hsub : a.1 ×ˢ b.1 ⊆ K5.biUnion fun l => (l ∩ a.1) ×ˢ (l ∩ b.1) := by
          intro p hp; rcases mem_product.mp hp with ⟨hu, hw⟩
          have huw : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hdisj hu (h ▸ hw)
          obtain ⟨l, hlK, hul, hwl⟩ := hpair_cov p.1 (mem_biUnion.mpr ⟨a.1, haK, hu⟩) p.2 (mem_biUnion.mpr ⟨b.1, hbK, hw⟩) huw
          have hl5 : l ∈ K5 := mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj hu (h ▸ hul),
            mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj (h ▸ hwl) hw, hlK⟩⟩
          exact mem_biUnion.mpr ⟨l, hl5, mem_product.mpr ⟨mem_inter.mpr ⟨hul, hu⟩, mem_inter.mpr ⟨hwl, hw⟩⟩⟩
        exact (card_le_card hsub).trans card_biUnion_le
      have hterm : ∀ l ∈ K5, ((l ∩ a.1) ×ˢ (l ∩ b.1)).card ≤ 1 := by
        intro l hl
        have hlK : l ∈ K7 := (mem_erase.mp (mem_erase.mp hl).2).2
        have hne_la : l ≠ a.1 := (mem_erase.mp (mem_erase.mp hl).2).1
        have hne_lb : l ≠ b.1 := (mem_erase.mp hl).1
        have h1 := hlin l (mem_filter.mp (hK7_sub hlK)).1 a.1 (mem_filter.mp a.2).1 hne_la
        have h2 := hlin l (mem_filter.mp (hK7_sub hlK)).1 b.1 (mem_filter.mp b.2).1 hne_lb
        rw [card_product]; nlinarith
      have hsum_le : ∑ l ∈ K5, ((l ∩ a.1) ×ˢ (l ∩ b.1)).card ≤ 5 := by
        calc ∑ l ∈ K5, ((l ∩ a.1) ×ˢ (l ∩ b.1)).card ≤ ∑ _l ∈ K5, 1 := sum_le_sum hterm
          _ = 5 := by rw [sum_const, smul_eq_mul, mul_one, hK5_c]
      rw [card_product, ha3, hb3'] at hle_sum; omega
    by_cases hp12 : p1 = p2
    · let K_p1 := K7Sub.filter fun a => p1 ∈ a.1
      have hKp1_c : K_p1.card = 3 := by
        have hbij_p1 : K_p1.image Subtype.val = K7.filter fun b => p1 ∈ b := by
          ext b; simp only [mem_image, mem_filter, mem_univ, true_and, K_p1, K7Sub]
          exact ⟨fun ⟨a, ⟨haK, hp⟩, hab⟩ => hab ▸ ⟨haK, hp⟩,
                 fun ⟨hbK, hp⟩ => ⟨⟨b, hK7_sub hbK⟩, ⟨hbK, hp⟩, rfl⟩⟩
        rw [← hVF_deg3 p1 hp1_VF, ← hbij_p1, card_image_of_injective _ Subtype.val_injective]
      let C_p1 := K_p1.image c3
      have hCp1_c : C_p1.card = 3 := by
        rw [card_image_of_injOn (fun a ha b hb hab => hc3_K7_inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab), hKp1_c]
      have hCp1_nc1 : c1 ∉ C_p1 := by
        intro h; rcases mem_image.mp h with ⟨a, ha, hac⟩
        have hne : a ≠ ⟨t1, ht1_L3⟩ := fun h => by
          have ha1 : a.1 = t1 := congrArg Subtype.val h
          exact (mem_sdiff.mp ht1_Out).2 (ha1 ▸ (mem_filter.mp (mem_filter.mp ha).1).2)
        exact hc3 a ⟨t1, ht1_L3⟩ hne ⟨p1, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_inter.mp hp1_mem).1⟩⟩ hac
      have hCp1_nc2 : c2 ∉ C_p1 := by
        intro h; rcases mem_image.mp h with ⟨a, ha, hac⟩
        have hne : a ≠ ⟨t2, ht2_L3⟩ := fun h => by
          have ha2 : a.1 = t2 := congrArg Subtype.val h
          exact (mem_sdiff.mp ht2_Out).2 (ha2 ▸ (mem_filter.mp (mem_filter.mp ha).1).2)
        exact hc3 a ⟨t2, ht2_L3⟩ hne ⟨p1, mem_inter.mpr ⟨(mem_filter.mp ha).2, hp12 ▸ (mem_inter.mp hp2_mem).1⟩⟩ hac
      have hsub : C_p1 ∩ s6 ⊆ s6.filter fun c =>
          v ∉ S c ∧ 3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card := by
        intro c hc
        rcases mem_inter.mp hc with ⟨hcP, hc6⟩
        have hcF : c ∈ Free := mem_sdiff.mpr ⟨hc6, fun h => by
          rcases mem_insert.mp h with rfl | h2
          · exact hCp1_nc1 hcP
          · exact hCp1_nc2 (mem_singleton.mp h2 ▸ hcP)⟩
        rcases mem_image.mp hcP with ⟨a, ha, rfl⟩
        exact mem_filter.mpr ⟨hc6, ((hFree_mem (c3 a)).mp hcF).2,
          hav_of_hit (c3 a) hcF ⟨p1, mem_inter.mpr ⟨hp1_N3, hS_cov a (mem_filter.mp ha).2⟩⟩⟩
      have h_s3 : (Finset.univ \ s6).card = 1 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hs6_card]
      have hge2 : 2 ≤ (C_p1 ∩ s6).card := by
        have h1 := card_sdiff_add_card_inter C_p1 s6
        have h2 : (C_p1 \ s6).card ≤ (Finset.univ \ s6).card :=
          card_le_card fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
        omega
      exact hge2.trans (card_le_card hsub)
    · let K_12 := K7Sub.filter fun a => p1 ∈ a.1 ∨ p2 ∈ a.1
      let K_p1 := K7Sub.filter fun a => p1 ∈ a.1
      let K_p2 := K7Sub.filter fun a => p2 ∈ a.1
      have hKp1_c : K_p1.card = 3 := by
        have hbij_p1 : K_p1.image Subtype.val = K7.filter fun b => p1 ∈ b := by
          ext b; simp only [mem_image, mem_filter, mem_univ, true_and, K_p1, K7Sub]
          exact ⟨fun ⟨a, ⟨haK, hp⟩, hab⟩ => hab ▸ ⟨haK, hp⟩,
                 fun ⟨hbK, hp⟩ => ⟨⟨b, hK7_sub hbK⟩, ⟨hbK, hp⟩, rfl⟩⟩
        rw [← hVF_deg3 p1 hp1_VF, ← hbij_p1, card_image_of_injective _ Subtype.val_injective]
      have hKp2_c : K_p2.card = 3 := by
        have hbij_p2 : K_p2.image Subtype.val = K7.filter fun b => p2 ∈ b := by
          ext b; simp only [mem_image, mem_filter, mem_univ, true_and, K_p2, K7Sub]
          exact ⟨fun ⟨a, ⟨haK, hp⟩, hab⟩ => hab ▸ ⟨haK, hp⟩,
                 fun ⟨hbK, hp⟩ => ⟨⟨b, hK7_sub hbK⟩, ⟨hbK, hp⟩, rfl⟩⟩
        rw [← hVF_deg3 p2 hp2_VF, ← hbij_p2, card_image_of_injective _ Subtype.val_injective]
      have hK12_eq : K_12 = K_p1 ∪ K_p2 := by ext a; simp [K_12, K_p1, K_p2, and_or_left]
      have hinter_le1 : (K_p1 ∩ K_p2).card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hgt
        have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        have h1 := hlin a.1 (mem_filter.mp a.2).1 b.1 (mem_filter.mp b.2).1 hne
        have hsub : ({p1, p2} : Finset (Fin 13)) ⊆ a.1 ∩ b.1 := by
          intro z hz; rcases mem_insert.mp hz with rfl | h2
          · exact mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp ha).1).2, (mem_filter.mp (mem_inter.mp hb).1).2⟩
          · rw [mem_singleton.mp h2]
            exact mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp ha).2).2, (mem_filter.mp (mem_inter.mp hb).2).2⟩
        have h2 := card_le_card hsub; rw [card_pair hp12] at h2; omega
      have hK12_ge5 : 5 ≤ K_12.card := by
        have hu := card_union_add_card_inter K_p1 K_p2
        rw [← hK12_eq, hKp1_c, hKp2_c] at hu; omega
      let C_12 := K_12.image c3
      have hC12_ge5 : 5 ≤ C_12.card := by
        rw [card_image_of_injOn (fun a ha b hb hab => hc3_K7_inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab)]
        exact hK12_ge5
      have hsub : C_12 ∩ Free ⊆ s6.filter fun c =>
          v ∉ S c ∧ 3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card := by
        intro c hc
        rcases mem_inter.mp hc with ⟨hcP, hcF⟩
        rcases mem_image.mp hcP with ⟨a, ha, rfl⟩
        have hhit : (N3v ∩ S (c3 a)).Nonempty := by
          rcases (mem_filter.mp ha).2 with h1 | h2
          · exact ⟨p1, mem_inter.mpr ⟨hp1_N3, hS_cov a h1⟩⟩
          · exact ⟨p2, mem_inter.mpr ⟨hp2_N3, hS_cov a h2⟩⟩
        exact mem_filter.mpr ⟨(mem_sdiff.mp hcF).1, ((hFree_mem (c3 a)).mp hcF).2, hav_of_hit (c3 a) hcF hhit⟩
      have hge2 : 2 ≤ (C_12 ∩ Free).card := by
        have h1 := card_sdiff_add_card_inter C_12 Free
        have h2 : (C_12 \ Free).card ≤ (Finset.univ \ Free).card :=
          card_le_card fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
        have h3 : (Finset.univ \ Free).card = 3 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hFree_c]
        omega
      exact hge2.trans (card_le_card hsub)

set_option maxHeartbeats 800000 in
/-- Fast finite-table closer for 6-vertex schedules on Fin 7 colors (Fin 7 → Fin 6 → Bool). -/
lemma close_of_explicit_k7_table6 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    (cols : Fin 7 → Fin 7) (hcols_inj : Function.Injective cols)
    (v : Fin 6 → Fin 13) (hv_inj : Function.Injective v)
    (hother_d3 : ∀ x : Fin 13, (∀ i : Fin 6, x ≠ v i) →
      3 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card)
    (tab : Fin 7 → Fin 6 → Bool)
    (lb : Fin 7 → Fin 6 → ℕ)
    (hneed : ∀ i : Fin 6,
      (Finset.univ.filter fun t : Fin 7 => tab t i = true).card =
        (let d := ((L.filter fun b => 3 ≤ b.card).filter fun b => v i ∈ b).card
         if d ≤ 2 then 7 - 2 * d - (if i = 0 then 1 else 0) else 0))
    (hlb_ok : ∀ t : Fin 7, ∀ i : Fin 6, tab t i = true →
      lb t i ≤ ((L.filter fun e => e.card = 2 ∧ v i ∈ e).filter fun e => Disjoint e (S (cols t))).card)
    (hpast_le : ∀ t : Fin 7, ∀ i : Fin 6, tab t i = true →
      (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ tab t' i = true).card ≤ lb t i)
    (hcnt_ok : ∀ t : Fin 7, ∀ b : Fin 7,
      ((Finset.univ.filter fun i : Fin 6 => tab t i = true).filter fun i =>
        lb t i - (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ tab t' i = true).card ≤ b.1).card ≤ b.1) :
    False := by
  let A : Fin 7 → Finset (Fin 13) := fun t => (Finset.univ.filter fun i : Fin 6 => tab t i = true).image v
  let score : Fin 7 → Fin 13 → ℕ := fun t x =>
    if h : ∃ i : Fin 6, v i = x then
      lb t h.choose - (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ tab t' h.choose = true).card
    else 0
  have hmemA : ∀ t i, v i ∈ A t ↔ tab t i = true := by
    intro t i; simp only [A, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hji⟩ => (hv_inj hji) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  have hscore_v : ∀ t i, score t (v i) =
      lb t i - (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ tab t' i = true).card := by
    intro t i; simp only [score, show ∃ j : Fin 6, v j = v i from ⟨i, rfl⟩, dite_true]
    have hch : (Exists.choose (show ∃ j : Fin 6, v j = v i from ⟨i, rfl⟩)) = i :=
      hv_inj (Exists.choose_spec (show ∃ j : Fin 6, v j = v i from ⟨i, rfl⟩))
    rw [hch]
  refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj (v 0) A
    (fun x => ?_) score (fun t x hx => ?_) (fun t b => ?_)
  · by_cases hex : ∃ i : Fin 6, x = v i
    · rcases hex with ⟨i, rfl⟩
      have h1 : (Finset.univ.filter fun t : Fin 7 => v i ∈ A t) =
          Finset.univ.filter fun t : Fin 7 => tab t i = true := by
        ext t; simp only [mem_filter, mem_univ, true_and, hmemA]
      rw [h1, hneed i]
      have h0 : (v i = v 0) ↔ (i = 0) := ⟨fun h => hv_inj h, fun h => h ▸ rfl⟩
      simp only [h0]
    · push Not at hex
      have hnot : ∀ t, x ∉ A t := fun t hxA => by
        rcases mem_image.mp hxA with ⟨i, _, hi⟩; exact hex i hi.symm
      have hfilt : (Finset.univ.filter fun t : Fin 7 => x ∈ A t) = ∅ := by
        ext t; simp [hnot t]
      have hd3 : 3 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card := hother_d3 x hex
      rw [hfilt, card_empty]; dsimp only; rw [if_neg (by omega)]
  · rcases mem_image.mp hx with ⟨i, hi, rfl⟩
    have hti : tab t i = true := (mem_filter.mp hi).2
    rw [hscore_v]
    have hp_eq : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v i ∈ A t') =
        Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ tab t' i = true := by
      ext t'; simp only [mem_filter, mem_univ, true_and, hmemA]
    rw [hp_eq]
    have h1 := hlb_ok t i hti
    have h2 := hpast_le t i hti
    omega
  · by_cases hb7 : b < 7
    · have hbij : ((A t).filter fun x => score t x ≤ b) =
          ((Finset.univ.filter fun i : Fin 6 => tab t i = true).filter fun i =>
            lb t i - (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ tab t' i = true).card ≤ b).image v := by
        ext x; simp only [mem_filter, mem_image, A, mem_univ, true_and]
        constructor
        · rintro ⟨⟨i, hi, rfl⟩, hsc⟩
          rw [hscore_v] at hsc; exact ⟨i, ⟨hi, hsc⟩, rfl⟩
        · rintro ⟨i, ⟨hi, hsc⟩, rfl⟩
          exact ⟨⟨i, hi, rfl⟩, by rw [hscore_v]; exact hsc⟩
      rw [hbij, card_image_of_injective _ hv_inj]
      exact hcnt_ok t ⟨b, hb7⟩
    · have hle6 : ((A t).filter fun x => score t x ≤ b).card ≤ 6 :=
        (card_le_card (filter_subset _ _)).trans ((card_image_le).trans
          ((card_le_card (filter_subset _ _)).trans (by simp)))
      omega

lemma fin6_inj_of_nodup {α : Type*} (f : Fin 6 → α)
    (hnd : ([f 0, f 1, f 2, f 3, f 4, f 5] : List α).Nodup) : Function.Injective f := by
  intro i j hij
  have hget : ∀ k : Fin 6, ([f 0, f 1, f 2, f 3, f 4, f 5] : List α)[k.1]'(by simp) = f k := by
    intro k; fin_cases k <;> rfl
  have heq : ([f 0, f 1, f 2, f 3, f 4, f 5] : List α)[i.1]'(by simp) =
      ([f 0, f 1, f 2, f 3, f 4, f 5] : List α)[j.1]'(by simp) := by
    rw [hget i, hget j, hij]
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)

set_option maxHeartbeats 800000 in
/-- Close Fano K7 with |Out| = 6 when n0 = 2 (exactly 2 vertices in Vout have d3 = 0, others have d3 >= 3). -/
lemma close_of_fano_out6_n0_2 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (K7 : Finset (Finset (Fin 13)))
    (hK7_sub : K7 ⊆ L.filter fun b => 3 ≤ b.card)
    (hVF_c : (K7.biUnion id).card = 7)
    (hVF_deg3 : ∀ v ∈ K7.biUnion id, (K7.filter fun b => v ∈ b).card = 3)
    (hpair_cov : ∀ u ∈ K7.biUnion id, ∀ w ∈ K7.biUnion id, u ≠ w → ∃ a ∈ K7, u ∈ a ∧ w ∈ a)
    (hOut6 : ((L.filter fun b => 3 ≤ b.card) \ K7).card = 6)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    (hS_card : ∀ c : Fin 7, (S c).card = 3 ∨ (S c).card = 6)
    (hs6_card : (Finset.univ.filter fun c : Fin 7 => (S c).card = 6).card = 6)
    (hv_cnt : ∀ v ∉ K7.biUnion id, (Finset.univ.filter fun c : Fin 7 => v ∈ S c).card =
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card)
    (hn0 : ((Finset.univ \ K7.biUnion id).filter fun v =>
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 0).card = 2) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let VF := K7.biUnion id
  let Vout := Finset.univ \ VF
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let D0 := Vout.filter fun v => d3 v = 0
  let Pos := Vout \ D0
  have hVout_c : Vout.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hVF_c]
  have hD0_sub : D0 ⊆ Vout := filter_subset _ Vout
  have hPos_c : Pos.card = 4 := by
    have := card_sdiff_add_card_eq_card hD0_sub
    change Pos.card + D0.card = Vout.card at this
    change D0.card = 2 at hn0; omega
  -- Every vertex in Pos has d3 = 3! (sum over Pos >= 12 and sum <= 6 + C(4,2) = 12, and any 3 verts have sum <= 6+3=9!)
  have hPos_ge3 : ∀ v ∈ Pos, 3 ≤ d3 v := by
    intro v hv
    have hge : 12 ≤ ∑ x ∈ Vout, d3 x := by
      have h1 := fano_sum_deg_Vout_ge L hlin hb3 K7 hK7_sub hpair_cov
      change 2 * (L3 \ K7).card ≤ ∑ x ∈ Vout, d3 x at h1
      change (L3 \ K7).card = 6 at hOut6; omega
    have hsum_eq : ∑ x ∈ Vout, d3 x = ∑ x ∈ Pos, d3 x := by
      have hsp := sum_sdiff hD0_sub (f := d3)
      have h0 : ∑ x ∈ D0, d3 x = 0 := sum_eq_zero fun x hx => (mem_filter.mp hx).2
      change ∑ x ∈ Pos, d3 x + ∑ x ∈ D0, d3 x = ∑ x ∈ Vout, d3 x at hsp; omega
    have her_le : ∑ x ∈ Pos.erase v, d3 x ≤ 9 := by
      have h1 := fano_sum_deg_subset_le L hlin hb3 K7 hK7_sub (Pos.erase v)
        ((erase_subset v Pos).trans sdiff_subset)
      have h2 : (Pos.erase v).card = 3 := by rw [card_erase_of_mem hv, hPos_c]
      change ∑ x ∈ Pos.erase v, d3 x ≤ (L3 \ K7).card + (Pos.erase v).card * ((Pos.erase v).card - 1) / 2 at h1
      rw [h2] at h1; change (L3 \ K7).card = 6 at hOut6; omega
    have hsp2 := add_sum_erase Pos d3 hv
    omega
  obtain ⟨u0, u1, hu01, hD0_eq⟩ := card_eq_two.mp (show D0.card = 2 from hn0)
  have hu0_D0 : u0 ∈ D0 := hD0_eq ▸ mem_insert_self _ _
  have hu1_D0 : u1 ∈ D0 := hD0_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hdu0 : d3 u0 = 0 := (mem_filter.mp hu0_D0).2
  have hdu1 : d3 u1 = 0 := (mem_filter.mp hu1_D0).2
  have hu0_notS : ∀ c : Fin 7, u0 ∉ S c := fun c hc => by
    have h1 := hv_cnt u0 (mem_sdiff.mp (mem_filter.mp hu0_D0).1).2
    have hpos : 0 < (Finset.univ.filter fun c : Fin 7 => u0 ∈ S c).card :=
      card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
    change (Finset.univ.filter fun c : Fin 7 => u0 ∈ S c).card = d3 u0 at h1; omega
  have hu1_notS : ∀ c : Fin 7, u1 ∉ S c := fun c hc => by
    have h1 := hv_cnt u1 (mem_sdiff.mp (mem_filter.mp hu1_D0).1).2
    have hpos : 0 < (Finset.univ.filter fun c : Fin 7 => u1 ∈ S c).card :=
      card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
    change (Finset.univ.filter fun c : Fin 7 => u1 ∈ S c).card = d3 u1 at h1; omega
  -- Enumerate s6 (card 6) and clast (unique s3 color)
  let s6 := Finset.univ.filter fun c : Fin 7 => (S c).card = 6
  let s3 := Finset.univ.filter fun c : Fin 7 => (S c).card = 3
  have hs3_c : s3.card = 1 := by
    have hdisj : Disjoint s6 s3 := Finset.disjoint_left.mpr fun c hc6 hc3 => by
      have h1 := (mem_filter.mp hc6).2; have h2 := (mem_filter.mp hc3).2; omega
    have hu : s6 ∪ s3 = Finset.univ := by
      ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, s6, s3]
      exact (hS_card c).symm
    have h1 := card_union_of_disjoint hdisj
    rw [hu, card_univ, Fintype.card_fin] at h1
    change s6.card = 6 at hs6_card; omega
  obtain ⟨clast, hclast_eq⟩ := card_eq_one.mp hs3_c
  have hclast_mem : clast ∈ s3 := hclast_eq ▸ mem_singleton_self clast
  have hclast3 : (S clast).card = 3 := (mem_filter.mp hclast_mem).2
  have hs6_ft : Fintype.card s6 = 6 := by rw [Fintype.card_coe]; exact hs6_card
  let e6 : Fin 6 ≃ s6 := (Fintype.equivFinOfCardEq hs6_ft).symm
  let cols : Fin 7 → Fin 7 := fun t => if h : t.1 < 6 then (e6 ⟨t.1, h⟩).1 else clast
  have hcols_inj : Function.Injective cols := by
    intro t₁ t₂ h
    by_cases h1 : t₁.1 < 6 <;> by_cases h2 : t₂.1 < 6
    · dsimp only [cols] at h; rw [dif_pos h1, dif_pos h2] at h
      have hval : (⟨t₁.1, h1⟩ : Fin 6).1 = (⟨t₂.1, h2⟩ : Fin 6).1 :=
        congrArg Fin.val (e6.injective (Subtype.ext h))
      exact Fin.ext hval
    · dsimp only [cols] at h; rw [dif_pos h1, dif_neg h2] at h
      have h6 : (S (e6 ⟨t₁.1, h1⟩).1).card = 6 := (mem_filter.mp (e6 ⟨t₁.1, h1⟩).2).2
      rw [h, hclast3] at h6; omega
    · dsimp only [cols] at h; rw [dif_neg h1, dif_pos h2] at h
      have h6 : (S (e6 ⟨t₂.1, h2⟩).1).card = 6 := (mem_filter.mp (e6 ⟨t₂.1, h2⟩).2).2
      rw [← h, hclast3] at h6; omega
    · exact Fin.ext (by omega)
  let A : Fin 7 → Finset (Fin 13) := fun t => if t.1 = 5 then {u1} else {u0, u1}
  let score : Fin 7 → Fin 13 → ℕ := fun t v =>
    if t.1 = 6 then (if v = u0 then 4 else 3) else 6 - t.1
  refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj u0 A
    (fun v => ?_) score (fun t v hv => ?_) (fun t b => ?_)
  · by_cases hv0 : v = u0
    · rw [hv0]
      have h1 : (Finset.univ.filter fun t : Fin 7 => u0 ∈ A t) = Finset.univ.erase 5 := by
        ext t; simp only [mem_filter, mem_univ, true_and, mem_erase, A]
        split_ifs with ht5
        · constructor
          · intro h; exact absurd (mem_singleton.mp h) hu01
          · intro h; exact absurd (Fin.ext ht5) h.1
        · simp [Fin.ext_iff, ht5]
      rw [h1, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      dsimp only; change 6 = if d3 u0 ≤ 2 then 7 - 2 * d3 u0 - (if u0 = u0 then 1 else 0) else 0
      rw [hdu0, if_pos (by omega), if_pos rfl]
    · by_cases hv1 : v = u1
      · rw [hv1]
        have h1 : (Finset.univ.filter fun t : Fin 7 => u1 ∈ A t) = Finset.univ := by
          ext t; simp only [mem_filter, mem_univ, true_and, iff_true, A]
          split_ifs <;> simp
        rw [h1, card_univ, Fintype.card_fin]
        dsimp only; change 7 = if d3 u1 ≤ 2 then 7 - 2 * d3 u1 - (if u1 = u0 then 1 else 0) else 0
        rw [hdu1, if_pos (by omega), if_neg (Ne.symm hu01)]
      · have hnot : ∀ t, v ∉ A t := fun t ht => by
          dsimp only [A] at ht; split_ifs at ht
          · exact hv1 (mem_singleton.mp ht)
          · rcases mem_insert.mp ht with rfl | h2
            · exact hv0 rfl
            · exact hv1 (mem_singleton.mp h2)
        have hfilt : (Finset.univ.filter fun t : Fin 7 => v ∈ A t) = ∅ := by ext t; simp [hnot t]
        have hd3 : 3 ≤ d3 v := by
          by_cases hvF : v ∈ VF
          · have hsub : (K7.filter fun b => v ∈ b) ⊆ L3.filter fun b => v ∈ b :=
              fun b hb => mem_filter.mpr ⟨hK7_sub (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
            have h1 := hVF_deg3 v hvF; have h2 := card_le_card hsub; dsimp only [d3]; omega
          · have hvP : v ∈ Pos := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvF⟩, fun h => by
              rw [hD0_eq] at h; rcases mem_insert.mp h with rfl | h2
              · exact hv0 rfl
              · exact hv1 (mem_singleton.mp h2)⟩
            exact hPos_ge3 v hvP
        rw [hfilt, card_empty]; dsimp only; change 0 = if d3 v ≤ 2 then _ else 0; rw [if_neg (by omega)]
  · have hv01 : v = u0 ∨ v = u1 := by
      dsimp only [A] at hv; split_ifs at hv
      · exact Or.inr (mem_singleton.mp hv)
      · rcases mem_insert.mp hv with rfl | h2
        · exact Or.inl rfl
        · exact Or.inr (mem_singleton.mp h2)
    have hdv : d3 v = 0 := hv01.elim (fun h => h ▸ hdu0) (fun h => h ▸ hdu1)
    have hvnotS : v ∉ S (cols t) := hv01.elim (fun h => h ▸ hu0_notS (cols t)) (fun h => h ▸ hu1_notS (cols t))
    have hav := avail_exact_n4_zero L hsize hlin hcov hb3 (S (cols t)) v hvnotS
    dsimp only at hav
    change ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card +
      (S (cols t)).card = 12 - 2 * d3 v + _ at hav
    rw [hdv] at hav
    have hpast_le_t : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card ≤ t.1 := by
      have hsub : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').image Fin.val ⊆ Finset.range t.1 := by
        intro x hx; rcases mem_image.mp hx with ⟨t', ht', rfl⟩
        exact mem_range.mpr (mem_filter.mp ht').2.1
      rw [← card_image_of_injective _ Fin.val_injective]
      exact (card_le_card hsub).trans (by rw [card_range])
    by_cases ht6 : t.1 = 6
    · have hcol3 : (S (cols t)).card = 3 := by dsimp only [cols]; rw [dif_neg (by omega)]; exact hclast3
      rcases hv01 with hv0 | hv1
      · rw [hv0] at hpast_le_t ⊢
        have hp5 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ u0 ∈ A t').card ≤ 5 := by
          have hsub : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ u0 ∈ A t') ⊆
              (Finset.univ.erase (⟨5, by omega⟩ : Fin 7)).erase (⟨6, by omega⟩ : Fin 7) := by
            intro t' ht'
            have h1 := (mem_filter.mp ht').2
            refine mem_erase.mpr ⟨fun h => by rw [h] at h1; dsimp at h1; omega,
              mem_erase.mpr ⟨fun h => by rw [h] at h1; simp [A, hu01] at h1, mem_univ _⟩⟩
          have hle := card_le_card hsub
          rw [card_erase_of_mem (by simp), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hle
          exact hle
        rw [hv0] at hav
        dsimp only [score]; rw [if_pos ht6, if_pos rfl]; omega
      · rw [hv1] at hpast_le_t hav ⊢
        dsimp only [score]; rw [if_pos ht6, if_neg (Ne.symm hu01)]; omega
    · have hcol6 : (S (cols t)).card = 6 := by
        dsimp only [cols]; rw [dif_pos (by omega)]; exact (mem_filter.mp (e6 ⟨t.1, by omega⟩).2).2
      dsimp only [score]; rw [if_neg ht6]; omega
  · by_cases ht5 : t.1 = 5
    · have hA5 : A t = {u1} := by dsimp only [A]; rw [if_pos ht5]
      rw [hA5]
      by_cases hb0 : b = 0
      · subst hb0
        have hsc : score t u1 = 1 := by dsimp only [score]; rw [if_neg (by omega), ht5]
        simp [hsc]
      · exact (card_le_card (filter_subset _ _)).trans (by simp; omega)
    · by_cases ht6 : t.1 = 6
      · have hA6 : A t = {u0, u1} := by dsimp only [A]; rw [if_neg ht5]
        rw [hA6]
        have hsc0 : score t u0 = 4 := by dsimp only [score]; rw [if_pos ht6, if_pos rfl]
        have hsc1 : score t u1 = 3 := by dsimp only [score]; rw [if_pos ht6, if_neg (Ne.symm hu01)]
        by_cases hb2 : b ≤ 2
        · have hempty : ({u0, u1} : Finset (Fin 13)).filter (fun v => score t v ≤ b) = ∅ := by
            ext v; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) <;> omega
          rw [hempty, card_empty]; omega
        · exact (card_le_card (filter_subset _ _)).trans ((card_pair hu01).le.trans (by omega))
      · have hAt : A t = {u0, u1} := by dsimp only [A]; rw [if_neg ht5]
        rw [hAt]
        have hsc : ∀ v, score t v = 6 - t.1 := fun v => by dsimp only [score]; rw [if_neg ht6]
        by_cases hb1 : b ≤ 1
        · have hempty : ({u0, u1} : Finset (Fin 13)).filter (fun v => score t v ≤ b) = ∅ := by
            ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
            intro _; rw [hsc]; omega
          rw [hempty, card_empty]; omega
        · exact (card_le_card (filter_subset _ _)).trans ((card_pair hu01).le.trans (by omega))



set_option maxHeartbeats 1200000 in
/-- Close Fano K7 with |Out| = 6 when |H| = 0 (every v in Vout has d3(v) <= 2, hence = 2: C6 or K3+K3). -/
lemma close_of_fano_out6_H0 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (K7 : Finset (Finset (Fin 13)))
    (hK7_sub : K7 ⊆ L.filter fun b => 3 ≤ b.card)
    (hVF_c : (K7.biUnion id).card = 7)
    (hVF_deg3 : ∀ v ∈ K7.biUnion id, (K7.filter fun b => v ∈ b).card = 3)
    (hpair_cov : ∀ u ∈ K7.biUnion id, ∀ w ∈ K7.biUnion id, u ≠ w → ∃ a ∈ K7, u ∈ a ∧ w ∈ a)
    (hOut6 : ((L.filter fun b => 3 ≤ b.card) \ K7).card = 6)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    (hS_card : ∀ c : Fin 7, (S c).card = 3 ∨ (S c).card = 6)
    (hS_3 : ∀ c : Fin 7, (S c).card = 3 → S c ⊆ K7.biUnion id)
    (hS_6 : ∀ c : Fin 7, (S c).card = 6 →
      ∃ t ∈ (L.filter fun b => 3 ≤ b.card) \ K7,
        S c \ K7.biUnion id = t \ K7.biUnion id ∧ (S c \ K7.biUnion id).card ≥ 2)
    (hs6_card : (Finset.univ.filter fun c : Fin 7 => (S c).card = 6).card = 6)
    (hH0 : ∀ v ∈ Finset.univ \ K7.biUnion id,
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let VF := K7.biUnion id
  let Vout := Finset.univ \ VF
  let Out := L3 \ K7
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  have hbij := fano_s6_bij_out L hlin hb3 K7 hK7_sub hpair_cov c3 hc3 S hS_cov hS_card hS_3 hS_6 (by rw [hs6_card, hOut6])
  have hVout_c : Vout.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hVF_c]
  have hd_Out : ∀ v ∈ Vout, (Out.filter fun t => v ∈ t).card = d3 v := fun v hv => by
    congr 1; ext t; simp only [mem_filter, Out, mem_sdiff]
    exact ⟨fun ⟨⟨htL3, _⟩, hvt⟩ => ⟨htL3, hvt⟩,
           fun ⟨htL3, hvt⟩ => ⟨⟨htL3, fun htK => (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨t, htK, hvt⟩)⟩, hvt⟩⟩
  have hsum_ge12 : 12 ≤ ∑ v ∈ Vout, d3 v := by
    have h1 := fano_sum_deg_Vout_ge L hlin hb3 K7 hK7_sub hpair_cov
    change 2 * Out.card ≤ ∑ v ∈ Vout, d3 v at h1; change Out.card = 6 at hOut6; omega
  have hsum_le12 : ∑ v ∈ Vout, d3 v ≤ 12 := by
    calc ∑ v ∈ Vout, d3 v ≤ ∑ _v ∈ Vout, 2 := sum_le_sum fun v hv => hH0 v hv
      _ = 12 := by rw [sum_const, smul_eq_mul, hVout_c]
  have hd2_all : ∀ v ∈ Vout, d3 v = 2 := by
    intro v hv; by_contra hne
    have hlt : d3 v ≤ 1 := by have : d3 v ≤ 2 := hH0 v hv; omega
    have hsp := add_sum_erase Vout d3 hv
    have hrest : ∑ w ∈ Vout.erase v, d3 w ≤ 10 := by
      calc ∑ w ∈ Vout.erase v, d3 w ≤ ∑ _w ∈ Vout.erase v, 2 := sum_le_sum fun w hw => hH0 w (mem_of_mem_erase hw)
        _ = 10 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hVout_c]
    omega
  have hsum_Out : ∑ t ∈ Out, (t ∩ Vout).card = 12 := by
    calc ∑ t ∈ Out, (t ∩ Vout).card
        = ∑ t ∈ Out, ∑ v ∈ Vout, if v ∈ t then 1 else 0 := sum_congr rfl fun t _ => by
          rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
      _ = ∑ v ∈ Vout, ∑ t ∈ Out, if v ∈ t then 1 else 0 := sum_comm
      _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out v hv]
      _ = 12 := by omega
  have ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card := fun t ht =>
    (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2).2
  have ht_eq2 : ∀ t ∈ Out, (t ∩ Vout).card = 2 := by
    intro t ht; by_contra hne
    have hge3 : 3 ≤ (t ∩ Vout).card := by have := ht_ge2 t ht; omega
    have hsp := add_sum_erase Out (fun x => (x ∩ Vout).card) ht
    have hrest : 10 ≤ ∑ x ∈ Out.erase t, (x ∩ Vout).card := by
      calc 10 = ∑ _x ∈ Out.erase t, 2 := by
            rw [sum_const, smul_eq_mul, card_erase_of_mem ht]; change Out.card = 6 at hOut6; omega
        _ ≤ ∑ x ∈ Out.erase t, (x ∩ Vout).card := sum_le_sum fun x hx => ht_ge2 x (mem_of_mem_erase hx)
    omega
  -- Helper: unique triple for an unordered pair in Vout; distinct triples have distinct Vout-pairs
  have hpair_uniq : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, ∀ u w : Fin 13, u ≠ w →
      u ∈ t₁ → w ∈ t₁ → u ∈ t₂ → w ∈ t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ u w huw hu1 hw1 hu2 hw2
    by_contra hne
    have h1 := hlin t₁ (mem_filter.mp (mem_sdiff.mp ht₁).1).1 t₂ (mem_filter.mp (mem_sdiff.mp ht₂).1).1 hne
    have hsub : ({u, w} : Finset (Fin 13)) ⊆ t₁ ∩ t₂ := by
      intro z hz; rcases mem_insert.mp hz with rfl | h2
      · exact mem_inter.mpr ⟨hu1, hu2⟩
      · exact mem_singleton.mp h2 ▸ mem_inter.mpr ⟨hw1, hw2⟩
    have h2 := card_le_card hsub; rw [card_pair huw] at h2; omega
  have hother_of_mem : ∀ t ∈ Out, ∀ u ∈ t ∩ Vout, ∃ w ∈ Vout, w ≠ u ∧ t ∩ Vout = {u, w} := by
    intro t ht u hu
    have h2 := ht_eq2 t ht
    have h1 : ((t ∩ Vout).erase u).card = 1 := by rw [card_erase_of_mem hu, h2]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp h1
    have hw_er : w ∈ (t ∩ Vout).erase u := hw_eq ▸ mem_singleton_self w
    refine ⟨w, (mem_inter.mp (mem_erase.mp hw_er).2).2, (mem_erase.mp hw_er).1, ?_⟩
    rw [← insert_erase hu, hw_eq]
  -- Color helper: cOf t = c3 ⟨t, _⟩, unique s3 color clast
  let s6 := Finset.univ.filter fun c : Fin 7 => (S c).card = 6
  let s3 := Finset.univ.filter fun c : Fin 7 => (S c).card = 3
  have hs3_c : s3.card = 1 := by
    have hdisj : Disjoint s6 s3 := Finset.disjoint_left.mpr fun c hc6 hc3 => by
      have h1 := (mem_filter.mp hc6).2; have h2 := (mem_filter.mp hc3).2; omega
    have hu : s6 ∪ s3 = Finset.univ := by
      ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, s6, s3]; exact (hS_card c).symm
    have h1 := card_union_of_disjoint hdisj
    rw [hu, card_univ, Fintype.card_fin] at h1; change s6.card = 6 at hs6_card; omega
  obtain ⟨clast, hclast_eq⟩ := card_eq_one.mp hs3_c
  have hclast_mem : clast ∈ s3 := hclast_eq ▸ mem_singleton_self clast
  have hclast3 : (S clast).card = 3 := (mem_filter.mp hclast_mem).2
  let cOf : ∀ t, t ∈ Out → Fin 7 := fun t ht => c3 ⟨t, (mem_sdiff.mp ht).1⟩
  have hcOf_6 : ∀ t (ht : t ∈ Out), (S (cOf t ht)).card = 6 := fun t ht => (hbij.1 ⟨t, (mem_sdiff.mp ht).1⟩ ht).1
  have hcOf_Vout : ∀ t (ht : t ∈ Out), S (cOf t ht) ∩ Vout = t ∩ Vout := fun t ht => by
    have h1 := (hbij.1 ⟨t, (mem_sdiff.mp ht).1⟩ ht).2
    ext z; simp only [mem_inter, Vout, mem_sdiff, mem_univ, true_and]
    have h2 : z ∈ S (cOf t ht) \ VF ↔ z ∈ t \ VF := by rw [h1]
    simp only [mem_sdiff] at h2; exact h2
  have hcOf_inj : ∀ {t₁} {ht₁ : t₁ ∈ Out} {t₂} {ht₂ : t₂ ∈ Out}, cOf t₁ ht₁ = cOf t₂ ht₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ h
    have h1 := hcOf_Vout t₁ ht₁; rw [h, hcOf_Vout t₂ ht₂] at h1
    obtain ⟨u, hu⟩ := card_pos.mp (by rw [ht_eq2 t₁ ht₁]; omega)
    obtain ⟨w, _, hwu, huw⟩ := hother_of_mem t₁ ht₁ u hu
    have h1' : {u, w} = t₂ ∩ Vout := huw.symm.trans h1.symm
    exact hpair_uniq t₁ ht₁ t₂ ht₂ u w hwu.symm (mem_inter.mp hu).1
      (mem_inter.mp (huw.symm ▸ mem_insert_of_mem (mem_singleton_self w))).1
      (mem_inter.mp (h1' ▸ mem_insert_self u {w})).1
      (mem_inter.mp (h1' ▸ mem_insert_of_mem (mem_singleton_self w))).1
  have hcOf_ne : ∀ t₁ (ht₁ : t₁ ∈ Out) t₂ (ht₂ : t₂ ∈ Out), t₁ ≠ t₂ → cOf t₁ ht₁ ≠ cOf t₂ ht₂ :=
    fun t₁ ht₁ t₂ ht₂ hne h => hne (@hcOf_inj t₁ ht₁ t₂ ht₂ h)
  have hcOf_ne_last : ∀ t (ht : t ∈ Out), cOf t ht ≠ clast := fun t ht h => by
    have h6 := hcOf_6 t ht; rw [h, hclast3] at h6; omega
  -- Availability helpers for v ∈ Vout (all d3 = 2):
  have hav_s3 : ∀ u ∈ Vout, 5 ≤ ((L.filter fun e => e.card = 2 ∧ u ∈ e).filter fun e => Disjoint e (S clast)).card := by
    intro u hu
    have hu_nS : u ∉ S clast := fun h => (mem_sdiff.mp hu).2 (hS_3 clast hclast3 h)
    have h1 := avail_exact_n4_zero L hsize hlin hcov hb3 (S clast) u hu_nS
    dsimp only at h1; rw [hclast3] at h1; change _ + 3 = 12 - 2 * d3 u + _ at h1; rw [hd2_all u hu] at h1; omega
  have hav_cOf_ge2 : ∀ u ∈ Vout, ∀ t (ht : t ∈ Out), u ∉ t →
      2 ≤ ((L.filter fun e => e.card = 2 ∧ u ∈ e).filter fun e => Disjoint e (S (cOf t ht))).card := by
    intro u hu t ht hunt
    have hunS : u ∉ S (cOf t ht) := fun h => hunt (mem_inter.mp ((hcOf_Vout t ht) ▸ mem_inter.mpr ⟨h, hu⟩)).1
    have h1 := fano_avail_vout L hsize hlin hcov hb3 (S (cOf t ht)) (hcOf_6 t ht) u hunS (by change d3 u ≤ 3; rw [hd2_all u hu]; omega)
    change 6 - 2 * d3 u + _ ≤ _ at h1; rw [hd2_all u hu] at h1; omega
  have hav_cOf_ge3 : ∀ u ∈ Vout, ∀ t (ht : t ∈ Out), u ∉ t →
      ∀ w, w ≠ u → w ∈ t → (∃ b ∈ Out, u ∈ b ∧ w ∈ b) →
      3 ≤ ((L.filter fun e => e.card = 2 ∧ u ∈ e).filter fun e => Disjoint e (S (cOf t ht))).card := by
    intro u hu t ht hunt w hwu hwt ⟨b, hbOut, hub, hwb⟩
    have hunS : u ∉ S (cOf t ht) := fun h => hunt (mem_inter.mp ((hcOf_Vout t ht) ▸ mem_inter.mpr ⟨h, hu⟩)).1
    have hex := avail_exact_n4_zero L hsize hlin hcov hb3 (S (cOf t ht)) u hunS
    dsimp only at hex
    rw [hcOf_6 t ht] at hex
    have hdu2 : ((L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b).card = 2 := hd2_all u hu
    rw [hdu2] at hex
    have hwN : w ∈ (((L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b).biUnion fun b => b.erase u) ∩ S (cOf t ht) :=
      mem_inter.mpr ⟨mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨(mem_sdiff.mp hbOut).1, hub⟩, mem_erase.mpr ⟨hwu, hwb⟩⟩,
        hS_cov ⟨t, (mem_sdiff.mp ht).1⟩ hwt⟩
    have hpos : 1 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b).biUnion fun b => b.erase u) ∩ S (cOf t ht)).card :=
      card_pos.mpr ⟨w, hwN⟩
    omega
  have hav_cOf_ge4 : ∀ u ∈ Vout, ∀ t (ht : t ∈ Out), u ∉ t →
      ∀ w₁ w₂, w₁ ≠ w₂ → w₁ ≠ u → w₂ ≠ u → w₁ ∈ t → w₂ ∈ t →
      (∃ b₁ ∈ Out, u ∈ b₁ ∧ w₁ ∈ b₁) → (∃ b₂ ∈ Out, u ∈ b₂ ∧ w₂ ∈ b₂) →
      4 ≤ ((L.filter fun e => e.card = 2 ∧ u ∈ e).filter fun e => Disjoint e (S (cOf t ht))).card := by
    intro u hu t ht hunt w₁ w₂ hw12 hw1u hw2u hw1t hw2t ⟨b₁, hb1, hu1, hw1b⟩ ⟨b₂, hb2, hu2, hw2b⟩
    have hunS : u ∉ S (cOf t ht) := fun h => hunt (mem_inter.mp ((hcOf_Vout t ht) ▸ mem_inter.mpr ⟨h, hu⟩)).1
    have hex := avail_exact_n4_zero L hsize hlin hcov hb3 (S (cOf t ht)) u hunS
    dsimp only at hex
    rw [hcOf_6 t ht] at hex
    have hdu2 : ((L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b).card = 2 := hd2_all u hu
    rw [hdu2] at hex
    have hsub : ({w₁, w₂} : Finset (Fin 13)) ⊆
        (((L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b).biUnion fun b => b.erase u) ∩ S (cOf t ht) := by
      intro z hz; rcases mem_insert.mp hz with rfl | h2
      · exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨b₁, mem_filter.mpr ⟨(mem_sdiff.mp hb1).1, hu1⟩, mem_erase.mpr ⟨hw1u, hw1b⟩⟩,
          hS_cov ⟨t, (mem_sdiff.mp ht).1⟩ hw1t⟩
      · rw [mem_singleton.mp h2]
        exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨b₂, mem_filter.mpr ⟨(mem_sdiff.mp hb2).1, hu2⟩, mem_erase.mpr ⟨hw2u, hw2b⟩⟩,
          hS_cov ⟨t, (mem_sdiff.mp ht).1⟩ hw2t⟩
    have hge2 : 2 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b).biUnion fun b => b.erase u) ∩ S (cOf t ht)).card := by
      have := card_le_card hsub; rw [card_pair hw12] at this; exact this
    omega
  have hd_VF : ∀ x ∉ Vout, 3 ≤ d3 x := fun x hx => by
    have hxF : x ∈ VF := by by_contra h; exact hx (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    have hsub : (K7.filter fun b => x ∈ b) ⊆ L3.filter fun b => x ∈ b :=
      fun b hb => mem_filter.mpr ⟨hK7_sub (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
    have h1 := hVF_deg3 x hxF; have h2 := card_le_card hsub; dsimp only [d3]; omega
  -- Pick v0 ∈ Vout and its 2 triples e01, e05 ∈ Out
  obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < Vout.card)
  have hv0_d2 : (Out.filter fun t => v0 ∈ t).card = 2 := by rw [hd_Out v0 hv0, hd2_all v0 hv0]
  obtain ⟨e01, e05, he01_05, hv0_eq⟩ := card_eq_two.mp hv0_d2
  have he01_m : e01 ∈ Out.filter fun t => v0 ∈ t := hv0_eq ▸ mem_insert_self _ _
  have he05_m : e05 ∈ Out.filter fun t => v0 ∈ t := hv0_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have he01_Out : e01 ∈ Out := (mem_filter.mp he01_m).1
  have he05_Out : e05 ∈ Out := (mem_filter.mp he05_m).1
  have hv0_e01 : v0 ∈ e01 := (mem_filter.mp he01_m).2
  have hv0_e05 : v0 ∈ e05 := (mem_filter.mp he05_m).2
  obtain ⟨v1, hv1, hv10, he01_V⟩ := hother_of_mem e01 he01_Out v0 (mem_inter.mpr ⟨hv0_e01, hv0⟩)
  obtain ⟨v5, hv5, hv50, he05_V⟩ := hother_of_mem e05 he05_Out v0 (mem_inter.mpr ⟨hv0_e05, hv0⟩)
  have hv15 : v1 ≠ v5 := fun h => he01_05 (hpair_uniq e01 he01_Out e05 he05_Out v0 v1 hv10.symm hv0_e01
    (mem_inter.mp (he01_V.symm ▸ mem_insert_of_mem (mem_singleton_self v1))).1 hv0_e05
    (h ▸ (mem_inter.mp (he05_V.symm ▸ mem_insert_of_mem (mem_singleton_self v5))).1))
  have hv1_e01 : v1 ∈ e01 := (mem_inter.mp (he01_V.symm ▸ mem_insert_of_mem (mem_singleton_self v1))).1
  have hv5_e05 : v5 ∈ e05 := (mem_inter.mp (he05_V.symm ▸ mem_insert_of_mem (mem_singleton_self v5))).1
  -- Split: is there an edge {v1, v5} (K3 + K3) or not (C6)?
  by_cases htri : ∃ e15 ∈ Out, v1 ∈ e15 ∧ v5 ∈ e15
  · -- CASE 1: K3 + K3!
    rcases htri with ⟨e15, he15_Out, hv1_e15, hv5_e15⟩
    have he15_V : e15 ∩ Vout = {v1, v5} :=
      (eq_of_subset_of_card_le (by
        intro z hz; rcases mem_insert.mp hz with rfl | h2
        · exact mem_inter.mpr ⟨hv1_e15, hv1⟩
        · exact mem_singleton.mp h2 ▸ mem_inter.mpr ⟨hv5_e15, hv5⟩)
        (by rw [ht_eq2 e15 he15_Out, card_pair hv15])).symm
    have he01_15 : e01 ≠ e15 := fun h => by
      have h0 : v0 ∈ e15 ∩ Vout := h ▸ mem_inter.mpr ⟨hv0_e01, hv0⟩
      rw [he15_V] at h0; rcases mem_insert.mp h0 with h1 | h2
      · exact hv10 h1.symm
      · exact hv50 (mem_singleton.mp h2).symm
    have he05_15 : e05 ≠ e15 := fun h => by
      have h0 : v0 ∈ e15 ∩ Vout := h ▸ mem_inter.mpr ⟨hv0_e05, hv0⟩
      rw [he15_V] at h0; rcases mem_insert.mp h0 with h1 | h2
      · exact hv10 h1.symm
      · exact hv50 (mem_singleton.mp h2).symm
    let T1 : Finset (Fin 13) := {v0, v1, v5}
    let T2 : Finset (Fin 13) := Vout \ T1
    have hT1_sub : T1 ⊆ Vout := by
      intro z hz; simp only [T1, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hT1_c : T1.card = 3 := by
      rw [card_insert_of_notMem (by simp [hv10.symm, hv50.symm]), card_pair hv15]
    have hT2_c : T2.card = 3 := by rw [card_sdiff_of_subset hT1_sub, hVout_c, hT1_c]
    obtain ⟨v2, v3, v4, hv23, hv24, hv34, hT2_eq⟩ := card_eq_three.mp hT2_c
    have hv2_T2 : v2 ∈ T2 := hT2_eq ▸ mem_insert_self _ _
    have hv3_T2 : v3 ∈ T2 := hT2_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hv4_T2 : v4 ∈ T2 := hT2_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hv2 : v2 ∈ Vout := (mem_sdiff.mp hv2_T2).1
    have hv3 : v3 ∈ Vout := (mem_sdiff.mp hv3_T2).1
    have hv4 : v4 ∈ Vout := (mem_sdiff.mp hv4_T2).1
    -- Every triple in Out2 = Out \ {e01, e05, e15} is disjoint from T1, so lies in T2!
    let Out1 : Finset (Finset (Fin 13)) := {e01, e05, e15}
    let Out2 : Finset (Finset (Fin 13)) := Out \ Out1
    have hOut1_sub : Out1 ⊆ Out := by
      intro t ht; simp only [Out1, mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption
    have hOut1_c : Out1.card = 3 := by
      rw [card_insert_of_notMem (by simp [he01_05, he01_15]), card_pair he05_15]
    have hOut2_c : Out2.card = 3 := by
      rw [card_sdiff_of_subset hOut1_sub]; change Out.card - Out1.card = 3; rw [hOut1_c]; change Out.card = 6 at hOut6; omega
    have hOut2_in_T2 : ∀ t ∈ Out2, t ∩ Vout ⊆ T2 := by
      intro t ht z hz
      have htOut : t ∈ Out := (mem_sdiff.mp ht).1
      have htnot1 : t ∉ Out1 := (mem_sdiff.mp ht).2
      refine mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun hz1 => ?_⟩
      simp only [T1, mem_insert, mem_singleton] at hz1
      rcases hz1 with hz0 | hz1' | hz5
      · rw [hz0] at hz
        have hmem : t ∈ Out.filter fun b => v0 ∈ b := mem_filter.mpr ⟨htOut, (mem_inter.mp hz).1⟩
        rw [hv0_eq] at hmem; rcases mem_insert.mp hmem with rfl | h2
        · exact htnot1 (mem_insert_self _ _)
        · exact htnot1 (mem_singleton.mp h2 ▸ mem_insert_of_mem (mem_insert_self _ _))
      · rw [hz1'] at hz
        have h1 : ({e01, e15} : Finset (Finset (Fin 13))) = Out.filter fun b => v1 ∈ b :=
          eq_of_subset_of_card_le (by
            intro b hb; rcases mem_insert.mp hb with rfl | h2
            · exact mem_filter.mpr ⟨he01_Out, hv1_e01⟩
            · exact mem_singleton.mp h2 ▸ mem_filter.mpr ⟨he15_Out, hv1_e15⟩)
            (by rw [hd_Out v1 hv1, hd2_all v1 hv1, card_pair he01_15])
        have hmem : t ∈ ({e01, e15} : Finset _) := h1.symm ▸ mem_filter.mpr ⟨htOut, (mem_inter.mp hz).1⟩
        rcases mem_insert.mp hmem with rfl | h2
        · exact htnot1 (mem_insert_self _ _)
        · exact htnot1 (mem_singleton.mp h2 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      · rw [hz5] at hz
        have h1 : ({e05, e15} : Finset (Finset (Fin 13))) = Out.filter fun b => v5 ∈ b :=
          eq_of_subset_of_card_le (by
            intro b hb; rcases mem_insert.mp hb with rfl | h2
            · exact mem_filter.mpr ⟨he05_Out, hv5_e05⟩
            · exact mem_singleton.mp h2 ▸ mem_filter.mpr ⟨he15_Out, hv5_e15⟩)
            (by rw [hd_Out v5 hv5, hd2_all v5 hv5, card_pair he05_15])
        have hmem : t ∈ ({e05, e15} : Finset _) := h1.symm ▸ mem_filter.mpr ⟨htOut, (mem_inter.mp hz).1⟩
        rcases mem_insert.mp hmem with rfl | h2
        · exact htnot1 (mem_insert_of_mem (mem_insert_self _ _))
        · exact htnot1 (mem_singleton.mp h2 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    -- Map t ∈ Out2 ↦ t ∩ Vout ∈ T2.powersetCard 2 is injective and both have card 3 -> surjective!
    have himg_eq : Out2.image (fun t => t ∩ Vout) = T2.powersetCard 2 :=
      eq_of_subset_of_card_le (by
        intro p hp; rcases mem_image.mp hp with ⟨t, ht, rfl⟩
        exact mem_powersetCard.mpr ⟨hOut2_in_T2 t ht, ht_eq2 t (mem_sdiff.mp ht).1⟩)
        (by
          have hinj : Set.InjOn (fun t => t ∩ Vout) (Out2 : Set (Finset (Fin 13))) := by
            intro t₁ ht₁ t₂ ht₂ heq
            have h1 := (mem_sdiff.mp ht₁).1; have h2 := (mem_sdiff.mp ht₂).1
            obtain ⟨u, hu⟩ := card_pos.mp (by rw [ht_eq2 t₁ h1]; omega)
            obtain ⟨w, _, hwu, huw⟩ := hother_of_mem t₁ h1 u hu
            have h2' : {u, w} = t₂ ∩ Vout := huw.symm.trans heq
            exact hpair_uniq t₁ h1 t₂ h2 u w hwu.symm (mem_inter.mp hu).1
              (mem_inter.mp (huw.symm ▸ mem_insert_of_mem (mem_singleton_self w))).1
              (mem_inter.mp (h2' ▸ mem_insert_self u {w})).1
              (mem_inter.mp (h2' ▸ mem_insert_of_mem (mem_singleton_self w))).1
          rw [card_image_of_injOn hinj, hOut2_c, card_powersetCard, hT2_c]; decide)
    have hmem_p2 : ∀ u w, u ∈ T2 → w ∈ T2 → u ≠ w → ({u, w} : Finset (Fin 13)) ∈ T2.powersetCard 2 :=
      fun u w hu hw hne => mem_powersetCard.mpr ⟨by intro z hz; rcases mem_insert.mp hz with rfl | h2; exact hu; exact mem_singleton.mp h2 ▸ hw, card_pair hne⟩
    obtain ⟨e34, he34_2, he34_V⟩ := mem_image.mp (himg_eq.symm ▸ hmem_p2 v3 v4 hv3_T2 hv4_T2 hv34)
    obtain ⟨e24, he24_2, he24_V⟩ := mem_image.mp (himg_eq.symm ▸ hmem_p2 v2 v4 hv2_T2 hv4_T2 hv24)
    obtain ⟨e23, he23_2, he23_V⟩ := mem_image.mp (himg_eq.symm ▸ hmem_p2 v2 v3 hv2_T2 hv3_T2 hv23)
    have he34_Out : e34 ∈ Out := (mem_sdiff.mp he34_2).1
    have he24_Out : e24 ∈ Out := (mem_sdiff.mp he24_2).1
    have he23_Out : e23 ∈ Out := (mem_sdiff.mp he23_2).1
    -- All 6 vertices distinct, all 6 edges distinct -> K3 + K3 explicit table!
    have hdisj_T12 : ∀ a ∈ T1, ∀ b ∈ T2, a ≠ b := fun a ha b hb h => (mem_sdiff.mp hb).2 (h ▸ ha)
    have hv0_T1 : v0 ∈ T1 := mem_insert_self _ _
    have hv1_T1 : v1 ∈ T1 := mem_insert_of_mem (mem_insert_self _ _)
    have hv5_T1 : v5 ∈ T1 := mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    let v : Fin 6 → Fin 13 := fun i => match i.1 with | 0 => v0 | 1 => v1 | 2 => v5 | 3 => v2 | 4 => v3 | _ => v4
    have hv_inj : Function.Injective v := fin6_inj_of_nodup v (by
      show ([v0, v1, v5, v2, v3, v4] : List (Fin 13)).Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hv10.symm, hv50.symm, hdisj_T12 v0 hv0_T1 v2 hv2_T2, hdisj_T12 v0 hv0_T1 v3 hv3_T2, hdisj_T12 v0 hv0_T1 v4 hv4_T2⟩,
        ⟨hv15, hdisj_T12 v1 hv1_T1 v2 hv2_T2, hdisj_T12 v1 hv1_T1 v3 hv3_T2, hdisj_T12 v1 hv1_T1 v4 hv4_T2⟩,
        ⟨hdisj_T12 v5 hv5_T1 v2 hv2_T2, hdisj_T12 v5 hv5_T1 v3 hv3_T2, hdisj_T12 v5 hv5_T1 v4 hv4_T2⟩,
        ⟨hv23, hv24⟩, hv34⟩)
    let cols : Fin 7 → Fin 7 := fun t => match t.1 with
      | 0 => cOf e15 he15_Out | 1 => cOf e05 he05_Out | 2 => cOf e01 he01_Out
      | 3 => cOf e34 he34_Out | 4 => cOf e24 he24_Out | 5 => cOf e23 he23_Out | _ => clast
    have hne_Out12 : ∀ a ∈ Out1, ∀ b ∈ Out2, a ≠ b := fun a ha b hb h => (mem_sdiff.mp hb).2 (h ▸ ha)
    have he34_24 : e34 ≠ e24 := fun h => by
      have h1 : v3 ∈ ({v2, v4} : Finset (Fin 13)) := he24_V ▸ (h ▸ (he34_V.symm ▸ mem_insert_self v3 {v4}))
      rcases mem_insert.mp h1 with h2 | h2; exact hv23 h2.symm; exact hv34 (mem_singleton.mp h2)
    have he34_23 : e34 ≠ e23 := fun h => by
      have h1 : v4 ∈ ({v2, v3} : Finset (Fin 13)) := he23_V ▸ (h ▸ (he34_V.symm ▸ mem_insert_of_mem (mem_singleton_self v4)))
      rcases mem_insert.mp h1 with h2 | h2; exact hv24 h2.symm; exact hv34 (mem_singleton.mp h2).symm
    have he24_23 : e24 ≠ e23 := fun h => by
      have h1 : v4 ∈ ({v2, v3} : Finset (Fin 13)) := he23_V ▸ (h ▸ (he24_V.symm ▸ mem_insert_of_mem (mem_singleton_self v4)))
      rcases mem_insert.mp h1 with h2 | h2; exact hv24 h2.symm; exact hv34 (mem_singleton.mp h2).symm
    have hcols_inj : Function.Injective cols := fin7_inj_of_nodup cols (by
      show ([cOf e15 he15_Out, cOf e05 he05_Out, cOf e01 he01_Out,
             cOf e34 he34_Out, cOf e24 he24_Out, cOf e23 he23_Out, clast] : List (Fin 7)).Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      have h15_1 : e15 ∈ Out1 := mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      have h05_1 : e05 ∈ Out1 := mem_insert_of_mem (mem_insert_self _ _)
      have h01_1 : e01 ∈ Out1 := mem_insert_self _ _
      exact ⟨⟨hcOf_ne e15 he15_Out e05 he05_Out he05_15.symm, hcOf_ne e15 he15_Out e01 he01_Out he01_15.symm,
               hcOf_ne e15 he15_Out e34 he34_Out (hne_Out12 _ h15_1 _ he34_2),
               hcOf_ne e15 he15_Out e24 he24_Out (hne_Out12 _ h15_1 _ he24_2),
               hcOf_ne e15 he15_Out e23 he23_Out (hne_Out12 _ h15_1 _ he23_2), hcOf_ne_last e15 he15_Out⟩,
        ⟨hcOf_ne e05 he05_Out e01 he01_Out he01_05.symm,
         hcOf_ne e05 he05_Out e34 he34_Out (hne_Out12 _ h05_1 _ he34_2),
         hcOf_ne e05 he05_Out e24 he24_Out (hne_Out12 _ h05_1 _ he24_2),
         hcOf_ne e05 he05_Out e23 he23_Out (hne_Out12 _ h05_1 _ he23_2), hcOf_ne_last e05 he05_Out⟩,
        ⟨hcOf_ne e01 he01_Out e34 he34_Out (hne_Out12 _ h01_1 _ he34_2),
         hcOf_ne e01 he01_Out e24 he24_Out (hne_Out12 _ h01_1 _ he24_2),
         hcOf_ne e01 he01_Out e23 he23_Out (hne_Out12 _ h01_1 _ he23_2), hcOf_ne_last e01 he01_Out⟩,
        ⟨hcOf_ne e34 he34_Out e24 he24_Out he34_24, hcOf_ne e34 he34_Out e23 he23_Out he34_23, hcOf_ne_last e34 he34_Out⟩,
        ⟨hcOf_ne e24 he24_Out e23 he23_Out he24_23, hcOf_ne_last e24 he24_Out⟩, hcOf_ne_last e23 he23_Out⟩)
    -- K3+K3 table: [[0, 3, 4], [1, 4, 5], [2, 5], [1, 3], [2, 4], [5], [0, 1, 2, 3]]
    let tab : Fin 7 → Fin 6 → Bool := fun t i => match t.1, i.1 with
      | 0, 0 | 0, 3 | 0, 4 => true
      | 1, 1 | 1, 4 | 1, 5 => true
      | 2, 2 | 2, 5 => true
      | 3, 1 | 3, 3 => true
      | 4, 2 | 4, 4 => true
      | 5, 5 => true
      | 6, 0 | 6, 1 | 6, 2 | 6, 3 => true
      | _, _ => false
    let lb : Fin 7 → Fin 6 → ℕ := fun t i => if t.1 = 6 then 5 else if t.1 = i.1 then 4 else 2
    have hVout_eq : ∀ x ∈ Vout, ∃ i : Fin 6, x = v i := by
      intro x hx; by_cases h1 : x ∈ T1
      · simp only [T1, mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · have h2 : x ∈ T2 := mem_sdiff.mpr ⟨hx, h1⟩
        rw [hT2_eq] at h2; simp only [mem_insert, mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
    have hv_Vout : ∀ i : Fin 6, v i ∈ Vout := by intro i; fin_cases i <;> assumption
    have hv2_e23 : v2 ∈ e23 := (mem_inter.mp (he23_V.symm ▸ mem_insert_self _ _)).1
    have hv3_e23 : v3 ∈ e23 := (mem_inter.mp (he23_V.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
    have hv2_e24 : v2 ∈ e24 := (mem_inter.mp (he24_V.symm ▸ mem_insert_self _ _)).1
    have hv4_e24 : v4 ∈ e24 := (mem_inter.mp (he24_V.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
    have hv3_e34 : v3 ∈ e34 := (mem_inter.mp (he34_V.symm ▸ mem_insert_self _ _)).1
    have hv4_e34 : v4 ∈ e34 := (mem_inter.mp (he34_V.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
    refine close_of_explicit_k7_table6 L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj
      v hv_inj (fun x hx => hd_VF x fun hxV => by obtain ⟨i, hi⟩ := hVout_eq x hxV; exact hx i hi)
      tab lb
      (fun i => by
        dsimp only; change _ = if d3 (v i) ≤ 2 then 7 - 2 * d3 (v i) - (if i = 0 then 1 else 0) else 0
        rw [hd2_all (v i) (hv_Vout i)]; fin_cases i <;> decide)
      (fun t i hti => by
        rcases t with ⟨t, ht⟩; rcases i with ⟨i, hi⟩
        interval_cases t
        · -- t = 0: cols 0 = cOf e15, tab true for i in {0, 3, 4}
          interval_cases i <;> try (simp [tab] at hti)
          · exact hav_cOf_ge4 v0 hv0 e15 he15_Out (fun h => by
              have h0 : v0 ∈ ({v1, v5} : Finset _) := he15_V ▸ mem_inter.mpr ⟨h, hv0⟩
              rcases mem_insert.mp h0 with h1 | h2; exact hv10 h1.symm; exact hv50 (mem_singleton.mp h2).symm)
              v1 v5 hv15 hv10 hv50 hv1_e15 hv5_e15 ⟨e01, he01_Out, hv0_e01, hv1_e01⟩ ⟨e05, he05_Out, hv0_e05, hv5_e05⟩
          · exact hav_cOf_ge2 v2 hv2 e15 he15_Out (fun h => by
              have h0 : v2 ∈ ({v1, v5} : Finset _) := he15_V ▸ mem_inter.mpr ⟨h, hv2⟩
              rcases mem_insert.mp h0 with h1 | h2
              · exact hdisj_T12 v1 hv1_T1 v2 hv2_T2 h1.symm
              · exact hdisj_T12 v5 hv5_T1 v2 hv2_T2 (mem_singleton.mp h2).symm)
          · exact hav_cOf_ge2 v3 hv3 e15 he15_Out (fun h => by
              have h0 : v3 ∈ ({v1, v5} : Finset _) := he15_V ▸ mem_inter.mpr ⟨h, hv3⟩
              rcases mem_insert.mp h0 with h1 | h2
              · exact hdisj_T12 v1 hv1_T1 v3 hv3_T2 h1.symm
              · exact hdisj_T12 v5 hv5_T1 v3 hv3_T2 (mem_singleton.mp h2).symm)
        · -- t = 1: cols 1 = cOf e05, tab true for i in {1, 4, 5}
          interval_cases i <;> try (simp [tab] at hti)
          · exact hav_cOf_ge4 v1 hv1 e05 he05_Out (fun h => by
              have h0 : v1 ∈ ({v0, v5} : Finset _) := he05_V ▸ mem_inter.mpr ⟨h, hv1⟩
              rcases mem_insert.mp h0 with h1 | h2; exact hv10 h1; exact hv15 (mem_singleton.mp h2))
              v0 v5 hv50.symm hv10.symm hv15.symm hv0_e05 hv5_e05 ⟨e01, he01_Out, hv1_e01, hv0_e01⟩ ⟨e15, he15_Out, hv1_e15, hv5_e15⟩
          · exact hav_cOf_ge2 v3 hv3 e05 he05_Out (fun h => by
              have h0 : v3 ∈ ({v0, v5} : Finset _) := he05_V ▸ mem_inter.mpr ⟨h, hv3⟩
              rcases mem_insert.mp h0 with h1 | h2
              · exact hdisj_T12 v0 hv0_T1 v3 hv3_T2 h1.symm
              · exact hdisj_T12 v5 hv5_T1 v3 hv3_T2 (mem_singleton.mp h2).symm)
          · exact hav_cOf_ge2 v4 hv4 e05 he05_Out (fun h => by
              have h0 : v4 ∈ ({v0, v5} : Finset _) := he05_V ▸ mem_inter.mpr ⟨h, hv4⟩
              rcases mem_insert.mp h0 with h1 | h2
              · exact hdisj_T12 v0 hv0_T1 v4 hv4_T2 h1.symm
              · exact hdisj_T12 v5 hv5_T1 v4 hv4_T2 (mem_singleton.mp h2).symm)
        · -- t = 2: cols 2 = cOf e01, tab true for i in {2, 5}
          interval_cases i <;> try (simp [tab] at hti)
          · exact hav_cOf_ge4 v5 hv5 e01 he01_Out (fun h => by
              have h0 : v5 ∈ ({v0, v1} : Finset _) := he01_V ▸ mem_inter.mpr ⟨h, hv5⟩
              rcases mem_insert.mp h0 with h1 | h2; exact hv50 h1; exact hv15 (mem_singleton.mp h2).symm)
              v0 v1 hv10.symm hv50.symm hv15 hv0_e01 hv1_e01 ⟨e05, he05_Out, hv5_e05, hv0_e05⟩ ⟨e15, he15_Out, hv5_e15, hv1_e15⟩
          · exact hav_cOf_ge2 v4 hv4 e01 he01_Out (fun h => by
              have h0 : v4 ∈ ({v0, v1} : Finset _) := he01_V ▸ mem_inter.mpr ⟨h, hv4⟩
              rcases mem_insert.mp h0 with h1 | h2
              · exact hdisj_T12 v0 hv0_T1 v4 hv4_T2 h1.symm
              · exact hdisj_T12 v1 hv1_T1 v4 hv4_T2 (mem_singleton.mp h2).symm)
        · -- t = 3: cols 3 = cOf e34, tab true for i in {1, 3}
          interval_cases i <;> try (simp [tab] at hti)
          · exact hav_cOf_ge2 v1 hv1 e34 he34_Out (fun h => by
              have h0 : v1 ∈ ({v3, v4} : Finset _) := he34_V ▸ mem_inter.mpr ⟨h, hv1⟩
              rcases mem_insert.mp h0 with h1 | h2
              · exact hdisj_T12 v1 hv1_T1 v3 hv3_T2 h1
              · exact hdisj_T12 v1 hv1_T1 v4 hv4_T2 (mem_singleton.mp h2))
          · exact hav_cOf_ge4 v2 hv2 e34 he34_Out (fun h => by
              have h0 : v2 ∈ ({v3, v4} : Finset _) := he34_V ▸ mem_inter.mpr ⟨h, hv2⟩
              rcases mem_insert.mp h0 with h1 | h2; exact hv23 h1; exact hv24 (mem_singleton.mp h2))
              v3 v4 hv34 hv23.symm hv24.symm hv3_e34 hv4_e34 ⟨e23, he23_Out, hv2_e23, hv3_e23⟩ ⟨e24, he24_Out, hv2_e24, hv4_e24⟩
        · -- t = 4: cols 4 = cOf e24, tab true for i in {2, 4}
          interval_cases i <;> try (simp [tab] at hti)
          · exact hav_cOf_ge2 v5 hv5 e24 he24_Out (fun h => by
              have h0 : v5 ∈ ({v2, v4} : Finset _) := he24_V ▸ mem_inter.mpr ⟨h, hv5⟩
              rcases mem_insert.mp h0 with h1 | h2
              · exact hdisj_T12 v5 hv5_T1 v2 hv2_T2 h1
              · exact hdisj_T12 v5 hv5_T1 v4 hv4_T2 (mem_singleton.mp h2))
          · exact hav_cOf_ge4 v3 hv3 e24 he24_Out (fun h => by
              have h0 : v3 ∈ ({v2, v4} : Finset _) := he24_V ▸ mem_inter.mpr ⟨h, hv3⟩
              rcases mem_insert.mp h0 with h1 | h2; exact hv23 h1.symm; exact hv34 (mem_singleton.mp h2))
              v2 v4 hv24 hv23 hv34.symm hv2_e24 hv4_e24 ⟨e23, he23_Out, hv3_e23, hv2_e23⟩ ⟨e34, he34_Out, hv3_e34, hv4_e34⟩
        · -- t = 5: cols 5 = cOf e23, tab true for i = 5
          interval_cases i <;> try (simp [tab] at hti)
          exact hav_cOf_ge4 v4 hv4 e23 he23_Out (fun h => by
            have h0 : v4 ∈ ({v2, v3} : Finset _) := he23_V ▸ mem_inter.mpr ⟨h, hv4⟩
            rcases mem_insert.mp h0 with h1 | h2; exact hv24 h1.symm; exact hv34 (mem_singleton.mp h2).symm)
            v2 v3 hv23 hv24 hv34 hv2_e23 hv3_e23 ⟨e24, he24_Out, hv4_e24, hv2_e24⟩ ⟨e34, he34_Out, hv4_e34, hv3_e34⟩
        · -- t = 6: clast
          exact hav_s3 (v ⟨i, hi⟩) (hv_Vout ⟨i, hi⟩))
      (by decide)
      (by decide)
  · -- CASE 2: C6!
    -- v1 has a 2nd edge e12 ≠ e01 -> v2 ∉ {v0, v1, v5}; v5 has a 2nd edge e45 ≠ e05 -> v4 ∉ {v0, v1, v5}
    have hv1_d2 : (Out.filter fun t => v1 ∈ t).card = 2 := by rw [hd_Out v1 hv1, hd2_all v1 hv1]
    have hv1_er : ((Out.filter fun t => v1 ∈ t).erase e01).card = 1 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨he01_Out, hv1_e01⟩), hv1_d2]
    obtain ⟨e12, he12_eq⟩ := card_eq_one.mp hv1_er
    have he12_er : e12 ∈ (Out.filter fun t => v1 ∈ t).erase e01 := he12_eq ▸ mem_singleton_self e12
    have he12_ne01 : e12 ≠ e01 := (mem_erase.mp he12_er).1
    have he12_Out : e12 ∈ Out := (mem_filter.mp (mem_erase.mp he12_er).2).1
    have hv1_e12 : v1 ∈ e12 := (mem_filter.mp (mem_erase.mp he12_er).2).2
    obtain ⟨v2, hv2, hv21, he12_V⟩ := hother_of_mem e12 he12_Out v1 (mem_inter.mpr ⟨hv1_e12, hv1⟩)
    have hv2_e12 : v2 ∈ e12 := (mem_inter.mp (he12_V.symm ▸ mem_insert_of_mem (mem_singleton_self v2))).1
    have hv20 : v2 ≠ v0 := fun h => he12_ne01 (hpair_uniq e12 he12_Out e01 he01_Out v0 v1 hv10.symm (h ▸ hv2_e12) hv1_e12 hv0_e01 hv1_e01)
    have hv25 : v2 ≠ v5 := fun h => htri ⟨e12, he12_Out, hv1_e12, h ▸ hv2_e12⟩
    have hv5_d2 : (Out.filter fun t => v5 ∈ t).card = 2 := by rw [hd_Out v5 hv5, hd2_all v5 hv5]
    have hv5_er : ((Out.filter fun t => v5 ∈ t).erase e05).card = 1 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨he05_Out, hv5_e05⟩), hv5_d2]
    obtain ⟨e45, he45_eq⟩ := card_eq_one.mp hv5_er
    have he45_er : e45 ∈ (Out.filter fun t => v5 ∈ t).erase e05 := he45_eq ▸ mem_singleton_self e45
    have he45_ne05 : e45 ≠ e05 := (mem_erase.mp he45_er).1
    have he45_Out : e45 ∈ Out := (mem_filter.mp (mem_erase.mp he45_er).2).1
    have hv5_e45 : v5 ∈ e45 := (mem_filter.mp (mem_erase.mp he45_er).2).2
    obtain ⟨v4, hv4, hv45, he45_V⟩ := hother_of_mem e45 he45_Out v5 (mem_inter.mpr ⟨hv5_e45, hv5⟩)
    have hv4_e45 : v4 ∈ e45 := (mem_inter.mp (he45_V.symm ▸ mem_insert_of_mem (mem_singleton_self v4))).1
    have hv40 : v4 ≠ v0 := fun h => he45_ne05 (hpair_uniq e45 he45_Out e05 he05_Out v0 v5 hv50.symm (h ▸ hv4_e45) hv5_e45 hv0_e05 hv5_e05)
    have hv41 : v4 ≠ v1 := fun h => htri ⟨e45, he45_Out, h ▸ hv4_e45, hv5_e45⟩
    have he12_05 : e12 ≠ e05 := fun h => by
      have h1 : v1 ∈ ({v0, v5} : Finset _) := he05_V ▸ (h ▸ mem_inter.mpr ⟨hv1_e12, hv1⟩)
      rcases mem_insert.mp h1 with h2 | h2; exact hv10 h2; exact hv15 (mem_singleton.mp h2)
    have he45_01 : e45 ≠ e01 := fun h => by
      have h1 : v5 ∈ ({v0, v1} : Finset _) := he01_V ▸ (h ▸ mem_inter.mpr ⟨hv5_e45, hv5⟩)
      rcases mem_insert.mp h1 with h2 | h2; exact hv50 h2; exact hv15 (mem_singleton.mp h2).symm
    have he12_45 : e12 ≠ e45 := fun h => htri ⟨e12, he12_Out, hv1_e12, h ▸ hv5_e45⟩
    -- Prove v2 ≠ v4 (otherwise {v0, v1, v2, v5} uses 4 edges leaving 2 edges inside a 2-element set!)
    have hv24 : v2 ≠ v4 := by
      intro heq; subst heq
      let C4 : Finset (Fin 13) := {v0, v1, v2, v5}
      let R2 : Finset (Fin 13) := Vout \ C4
      have hC4_sub : C4 ⊆ Vout := by
        intro z hz; simp only [C4, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hC4_c : C4.card = 4 := by
        rw [card_insert_of_notMem (by simp [hv10.symm, hv20.symm, hv50.symm]),
            card_insert_of_notMem (by simp [hv21.symm, hv15]), card_pair hv25]
      have hR2_c : R2.card = 2 := by rw [card_sdiff_of_subset hC4_sub, hVout_c, hC4_c]
      let E4 : Finset (Finset (Fin 13)) := {e01, e05, e12, e45}
      have hE4_sub : E4 ⊆ Out := by
        intro t ht; simp only [E4, mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption
      have hE4_c : E4.card = 4 := by
        rw [card_insert_of_notMem (by simp [he01_05, he12_ne01.symm, he45_01.symm]),
            card_insert_of_notMem (by simp [he12_05.symm, he45_ne05.symm]), card_pair he12_45]
      have hRem_c : (Out \ E4).card = 2 := by
        rw [card_sdiff_of_subset hE4_sub]; change Out.card - E4.card = 2; rw [hE4_c]; change Out.card = 6 at hOut6; omega
      obtain ⟨ta, tb, htab, hRem_eq⟩ := card_eq_two.mp hRem_c
      have hta_m : ta ∈ Out \ E4 := hRem_eq ▸ mem_insert_self _ _
      have htb_m : tb ∈ Out \ E4 := hRem_eq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hnotC4 : ∀ t ∈ Out \ E4, t ∩ Vout ⊆ R2 := by
        intro t ht z hz; refine mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun hz4 => ?_⟩
        have htOut := (mem_sdiff.mp ht).1; have htnE4 := (mem_sdiff.mp ht).2
        simp only [C4, mem_insert, mem_singleton] at hz4
        rcases hz4 with hz0 | hz1' | hz2 | hz5
        · rw [hz0] at hz
          have hm : t ∈ ({e01, e05} : Finset _) := hv0_eq ▸ mem_filter.mpr ⟨htOut, (mem_inter.mp hz).1⟩
          rcases mem_insert.mp hm with rfl | h2; exact htnE4 (mem_insert_self _ _)
          exact htnE4 (mem_singleton.mp h2 ▸ mem_insert_of_mem (mem_insert_self _ _))
        · rw [hz1'] at hz
          have h1 : ({e01, e12} : Finset _) = Out.filter fun b => v1 ∈ b :=
            eq_of_subset_of_card_le (by intro b hb; rcases mem_insert.mp hb with rfl | h2; exact mem_filter.mpr ⟨he01_Out, hv1_e01⟩; exact mem_singleton.mp h2 ▸ mem_filter.mpr ⟨he12_Out, hv1_e12⟩)
              (by rw [hv1_d2, card_pair he12_ne01.symm])
          have hm : t ∈ ({e01, e12} : Finset _) := h1.symm ▸ mem_filter.mpr ⟨htOut, (mem_inter.mp hz).1⟩
          rcases mem_insert.mp hm with rfl | h2; exact htnE4 (mem_insert_self _ _)
          exact htnE4 (mem_singleton.mp h2 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
        · rw [hz2] at hz
          have h1 : ({e12, e45} : Finset _) = Out.filter fun b => v2 ∈ b :=
            eq_of_subset_of_card_le (by intro b hb; rcases mem_insert.mp hb with rfl | h2; exact mem_filter.mpr ⟨he12_Out, hv2_e12⟩; exact mem_singleton.mp h2 ▸ mem_filter.mpr ⟨he45_Out, hv4_e45⟩)
              (by rw [hd_Out v2 hv2, hd2_all v2 hv2, card_pair he12_45])
          have hm : t ∈ ({e12, e45} : Finset _) := h1.symm ▸ mem_filter.mpr ⟨htOut, (mem_inter.mp hz).1⟩
          rcases mem_insert.mp hm with rfl | h2; exact htnE4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
          exact htnE4 (mem_singleton.mp h2 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
        · rw [hz5] at hz
          have h1 : ({e05, e45} : Finset _) = Out.filter fun b => v5 ∈ b :=
            eq_of_subset_of_card_le (by intro b hb; rcases mem_insert.mp hb with rfl | h2; exact mem_filter.mpr ⟨he05_Out, hv5_e05⟩; exact mem_singleton.mp h2 ▸ mem_filter.mpr ⟨he45_Out, hv5_e45⟩)
              (by rw [hv5_d2, card_pair he45_ne05.symm])
          have hm : t ∈ ({e05, e45} : Finset _) := h1.symm ▸ mem_filter.mpr ⟨htOut, (mem_inter.mp hz).1⟩
          rcases mem_insert.mp hm with rfl | h2; exact htnE4 (mem_insert_of_mem (mem_insert_self _ _))
          exact htnE4 (mem_singleton.mp h2 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
      have ha_eq : ta ∩ Vout = R2 := eq_of_subset_of_card_le (hnotC4 ta hta_m) (by rw [hR2_c, ht_eq2 ta (mem_sdiff.mp hta_m).1])
      have hb_eq : tb ∩ Vout = R2 := eq_of_subset_of_card_le (hnotC4 tb htb_m) (by rw [hR2_c, ht_eq2 tb (mem_sdiff.mp htb_m).1])
      have h1 := hlin ta (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hta_m).1).1).1
        tb (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp htb_m).1).1).1 htab
      have h2 : R2.card ≤ (ta ∩ tb).card := card_le_card fun z hz =>
        mem_inter.mpr ⟨(mem_inter.mp (ha_eq.symm ▸ hz)).1, (mem_inter.mp (hb_eq.symm ▸ hz)).1⟩
      omega
    -- Unique 6th vertex v3 ∈ Vout \ {v0, v1, v2, v4, v5}
    let V5 : Finset (Fin 13) := {v0, v1, v2, v4, v5}
    have hV5_sub : V5 ⊆ Vout := by
      intro z hz; simp only [V5, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hV5_c : V5.card = 5 := by
      rw [card_insert_of_notMem (by simp [hv10.symm, hv20.symm, hv40.symm, hv50.symm]),
          card_insert_of_notMem (by simp [hv21.symm, hv41.symm, hv15]),
          card_insert_of_notMem (by simp [hv24, hv25]), card_pair hv45]
    have hrem1 : (Vout \ V5).card = 1 := by rw [card_sdiff_of_subset hV5_sub, hVout_c, hV5_c]
    obtain ⟨v3, hv3_eq⟩ := card_eq_one.mp hrem1
    have hv3_sd : v3 ∈ Vout \ V5 := hv3_eq ▸ mem_singleton_self v3
    have hv3 : v3 ∈ Vout := (mem_sdiff.mp hv3_sd).1
    have hv3_nV5 : v3 ∉ V5 := (mem_sdiff.mp hv3_sd).2
    have hv30 : v3 ≠ v0 := fun h => hv3_nV5 (h ▸ mem_insert_self _ _)
    have hv31 : v3 ≠ v1 := fun h => hv3_nV5 (h ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hv32 : v3 ≠ v2 := fun h => hv3_nV5 (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
    have hv34 : v3 ≠ v4 := fun h => hv3_nV5 (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
    have hv35 : v3 ≠ v5 := fun h => hv3_nV5 (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
    -- v3 has 2 edges in Out; neither can touch {v0, v1, v5} (already d3 = 2!), so their other vertices are {v2, v4}!
    have hv3_d2 : (Out.filter fun t => v3 ∈ t).card = 2 := by rw [hd_Out v3 hv3, hd2_all v3 hv3]
    obtain ⟨ea, eb, heab, hv3_edges⟩ := card_eq_two.mp hv3_d2
    have hea_m : ea ∈ Out.filter fun t => v3 ∈ t := hv3_edges ▸ mem_insert_self _ _
    have heb_m : eb ∈ Out.filter fun t => v3 ∈ t := hv3_edges ▸ mem_insert_of_mem (mem_singleton_self _)
    have hea_Out : ea ∈ Out := (mem_filter.mp hea_m).1
    have heb_Out : eb ∈ Out := (mem_filter.mp heb_m).1
    have hv3_ea : v3 ∈ ea := (mem_filter.mp hea_m).2
    have hv3_eb : v3 ∈ eb := (mem_filter.mp heb_m).2
    obtain ⟨wa, hwa_V, hwa3, hea_V⟩ := hother_of_mem ea hea_Out v3 (mem_inter.mpr ⟨hv3_ea, hv3⟩)
    obtain ⟨wb, hwb_V, hwb3, heb_V⟩ := hother_of_mem eb heb_Out v3 (mem_inter.mpr ⟨hv3_eb, hv3⟩)
    have hwa_ea : wa ∈ ea := (mem_inter.mp (hea_V.symm ▸ mem_insert_of_mem (mem_singleton_self wa))).1
    have hwb_eb : wb ∈ eb := (mem_inter.mp (heb_V.symm ▸ mem_insert_of_mem (mem_singleton_self wb))).1
    have hwab : wa ≠ wb := fun h => heab (hpair_uniq ea hea_Out eb heb_Out v3 wa hwa3.symm hv3_ea hwa_ea hv3_eb (h ▸ hwb_eb))
    have hw_in_24 : ∀ t ∈ Out, v3 ∈ t → ∀ w ∈ Vout, w ≠ v3 → w ∈ t → w = v2 ∨ w = v4 := by
      intro t ht hv3t w hwV hw3 hwt
      have ht_n01 : t ≠ e01 := fun h => by
        have h1 : v3 ∈ ({v0, v1} : Finset _) := he01_V ▸ (h ▸ mem_inter.mpr ⟨hv3t, hv3⟩)
        rcases mem_insert.mp h1 with h2 | h2; exact hv30 h2; exact hv31 (mem_singleton.mp h2)
      have ht_n05 : t ≠ e05 := fun h => by
        have h1 : v3 ∈ ({v0, v5} : Finset _) := he05_V ▸ (h ▸ mem_inter.mpr ⟨hv3t, hv3⟩)
        rcases mem_insert.mp h1 with h2 | h2; exact hv30 h2; exact hv35 (mem_singleton.mp h2)
      have ht_n12 : t ≠ e12 := fun h => by
        have h1 : v3 ∈ ({v1, v2} : Finset _) := he12_V ▸ (h ▸ mem_inter.mpr ⟨hv3t, hv3⟩)
        rcases mem_insert.mp h1 with h2 | h2; exact hv31 h2; exact hv32 (mem_singleton.mp h2)
      have ht_n45 : t ≠ e45 := fun h => by
        have h1 : v3 ∈ ({v5, v4} : Finset _) := he45_V ▸ (h ▸ mem_inter.mpr ⟨hv3t, hv3⟩)
        rcases mem_insert.mp h1 with h2 | h2; exact hv35 h2; exact hv34 (mem_singleton.mp h2)
      have hw_V5 : w ∈ V5 := by
        by_contra hnot
        have h1 : w ∈ ({v3} : Finset _) := hv3_eq ▸ mem_sdiff.mpr ⟨hwV, hnot⟩
        exact hw3 (mem_singleton.mp h1)
      simp only [V5, mem_insert, mem_singleton] at hw_V5
      rcases hw_V5 with hw0 | hw1 | hw2 | hw4 | hw5
      · rw [hw0] at hwt
        have hm : t ∈ ({e01, e05} : Finset _) := hv0_eq ▸ mem_filter.mpr ⟨ht, hwt⟩
        rcases mem_insert.mp hm with rfl | h2; exact absurd rfl ht_n01; exact absurd (mem_singleton.mp h2) ht_n05
      · rw [hw1] at hwt
        have h1 : ({e01, e12} : Finset _) = Out.filter fun b => v1 ∈ b :=
          eq_of_subset_of_card_le (by intro b hb; rcases mem_insert.mp hb with rfl | h2; exact mem_filter.mpr ⟨he01_Out, hv1_e01⟩; exact mem_singleton.mp h2 ▸ mem_filter.mpr ⟨he12_Out, hv1_e12⟩)
            (by rw [hv1_d2, card_pair he12_ne01.symm])
        have hm : t ∈ ({e01, e12} : Finset _) := h1.symm ▸ mem_filter.mpr ⟨ht, hwt⟩
        rcases mem_insert.mp hm with rfl | h2; exact absurd rfl ht_n01; exact absurd (mem_singleton.mp h2) ht_n12
      · exact Or.inl hw2
      · exact Or.inr hw4
      · rw [hw5] at hwt
        have h1 : ({e05, e45} : Finset _) = Out.filter fun b => v5 ∈ b :=
          eq_of_subset_of_card_le (by intro b hb; rcases mem_insert.mp hb with rfl | h2; exact mem_filter.mpr ⟨he05_Out, hv5_e05⟩; exact mem_singleton.mp h2 ▸ mem_filter.mpr ⟨he45_Out, hv5_e45⟩)
            (by rw [hv5_d2, card_pair he45_ne05.symm])
        have hm : t ∈ ({e05, e45} : Finset _) := h1.symm ▸ mem_filter.mpr ⟨ht, hwt⟩
        rcases mem_insert.mp hm with rfl | h2; exact absurd rfl ht_n05; exact absurd (mem_singleton.mp h2) ht_n45
    have hwa_24 := hw_in_24 ea hea_Out hv3_ea wa hwa_V hwa3 hwa_ea
    have hwb_24 := hw_in_24 eb heb_Out hv3_eb wb hwb_V hwb3 hwb_eb
    have hex_23_34 : ∃ e23 e34 : Finset (Fin 13), e23 ∈ Out ∧ e34 ∈ Out ∧ e23 ∩ Vout = {v3, v2} ∧ e34 ∩ Vout = {v3, v4} := by
      rcases hwa_24 with rfl | rfl <;> rcases hwb_24 with rfl | rfl
      · exact absurd rfl hwab
      · exact ⟨ea, eb, hea_Out, heb_Out, hea_V, heb_V⟩
      · exact ⟨eb, ea, heb_Out, hea_Out, heb_V, hea_V⟩
      · exact absurd rfl hwab
    obtain ⟨e23, e34, he23_Out, he34_Out, he23_V, he34_V⟩ := hex_23_34
    have hv3_e23 : v3 ∈ e23 := (mem_inter.mp (he23_V.symm ▸ mem_insert_self _ _)).1
    have hv2_e23 : v2 ∈ e23 := (mem_inter.mp (he23_V.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
    have hv3_e34 : v3 ∈ e34 := (mem_inter.mp (he34_V.symm ▸ mem_insert_self _ _)).1
    have hv4_e34 : v4 ∈ e34 := (mem_inter.mp (he34_V.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
    -- All 6 vertices distinct, all 6 edges distinct -> C6 explicit table!
    let v : Fin 6 → Fin 13 := fun i => match i.1 with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | _ => v5
    have hv_inj : Function.Injective v := fin6_inj_of_nodup v (by
      show ([v0, v1, v2, v3, v4, v5] : List (Fin 13)).Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hv10.symm, hv20.symm, hv30.symm, hv40.symm, hv50.symm⟩,
        ⟨hv21.symm, hv31.symm, hv41.symm, hv15⟩,
        ⟨hv32.symm, hv24, hv25⟩, ⟨hv34, hv35⟩, hv45⟩)
    let cols : Fin 7 → Fin 7 := fun t => match t.1 with
      | 0 => cOf e01 he01_Out | 1 => cOf e12 he12_Out | 2 => cOf e23 he23_Out
      | 3 => cOf e34 he34_Out | 4 => cOf e45 he45_Out | 5 => cOf e05 he05_Out | _ => clast
    -- Pairwise distinctness of the 6 cycle edges via their Vout-pairs
    have hne_e : ∀ t₁ t₂ : Finset (Fin 13), ∀ a b c d : Fin 13,
        t₁ ∩ Vout = {a, b} → t₂ ∩ Vout = {c, d} → a ≠ c → a ≠ d → t₁ ≠ t₂ := by
      intro t₁ t₂ a b c d h1 h2 hac had heq
      have ha : a ∈ ({c, d} : Finset _) := h2 ▸ (heq ▸ (h1.symm ▸ mem_insert_self a {b}))
      rcases mem_insert.mp ha with h | h; exact hac h; exact had (mem_singleton.mp h)
    have hcols_inj : Function.Injective cols := fin7_inj_of_nodup cols (by
      show ([cOf e01 he01_Out, cOf e12 he12_Out, cOf e23 he23_Out,
             cOf e34 he34_Out, cOf e45 he45_Out, cOf e05 he05_Out, clast] : List (Fin 7)).Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hcOf_ne e01 he01_Out e12 he12_Out he12_ne01.symm,
               hcOf_ne e01 he01_Out e23 he23_Out (hne_e e01 e23 v0 v1 v3 v2 he01_V he23_V hv30.symm hv20.symm),
               hcOf_ne e01 he01_Out e34 he34_Out (hne_e e01 e34 v0 v1 v3 v4 he01_V he34_V hv30.symm hv40.symm),
               hcOf_ne e01 he01_Out e45 he45_Out he45_01.symm,
               hcOf_ne e01 he01_Out e05 he05_Out he01_05, hcOf_ne_last e01 he01_Out⟩,
        ⟨hcOf_ne e12 he12_Out e23 he23_Out (hne_e e12 e23 v1 v2 v3 v2 he12_V he23_V hv31.symm hv21.symm),
         hcOf_ne e12 he12_Out e34 he34_Out (hne_e e12 e34 v1 v2 v3 v4 he12_V he34_V hv31.symm hv41.symm),
         hcOf_ne e12 he12_Out e45 he45_Out he12_45,
         hcOf_ne e12 he12_Out e05 he05_Out he12_05, hcOf_ne_last e12 he12_Out⟩,
        ⟨hcOf_ne e23 he23_Out e34 he34_Out (hne_e e23 e34 v2 v3 v3 v4 (by rw [he23_V, pair_comm]) he34_V hv32.symm hv24),
         hcOf_ne e23 he23_Out e45 he45_Out (hne_e e23 e45 v3 v2 v5 v4 he23_V he45_V hv35 hv34),
         hcOf_ne e23 he23_Out e05 he05_Out (hne_e e23 e05 v3 v2 v0 v5 he23_V he05_V hv30 hv35), hcOf_ne_last e23 he23_Out⟩,
        ⟨hcOf_ne e34 he34_Out e45 he45_Out (hne_e e34 e45 v3 v4 v5 v4 he34_V he45_V hv35 hv34),
         hcOf_ne e34 he34_Out e05 he05_Out (hne_e e34 e05 v3 v4 v0 v5 he34_V he05_V hv30 hv35), hcOf_ne_last e34 he34_Out⟩,
        ⟨hcOf_ne e45 he45_Out e05 he05_Out he45_ne05, hcOf_ne_last e45 he45_Out⟩, hcOf_ne_last e05 he05_Out⟩)
    -- C6 table: [[2, 3, 4], [0, 3, 5], [1, 4, 5], [2, 5], [1], [4], [0, 1, 2, 3]]
    let tab : Fin 7 → Fin 6 → Bool := fun t i => match t.1, i.1 with
      | 0, 2 | 0, 3 | 0, 4 => true
      | 1, 0 | 1, 3 | 1, 5 => true
      | 2, 1 | 2, 4 | 2, 5 => true
      | 3, 2 | 3, 5 => true
      | 4, 1 => true
      | 5, 4 => true
      | 6, 0 | 6, 1 | 6, 2 | 6, 3 => true
      | _, _ => false
    let lb : Fin 7 → Fin 6 → ℕ := fun t i =>
      if t.1 = 6 then 5 else if (t.1 + 6 - i.1) % 6 = 1 ∨ (t.1 + 6 - i.1) % 6 = 4 then 3 else 2
    have hVout_eq : ∀ x ∈ Vout, ∃ i : Fin 6, x = v i := by
      intro x hx; by_cases h5 : x ∈ V5
      · simp only [V5, mem_insert, mem_singleton] at h5
        rcases h5 with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
      · have h3 : x = v3 := mem_singleton.mp (hv3_eq ▸ mem_sdiff.mpr ⟨hx, h5⟩)
        exact ⟨3, h3⟩
    have hv_Vout : ∀ i : Fin 6, v i ∈ Vout := by intro i; fin_cases i <;> assumption
    have hnot_in : ∀ u ∈ Vout, ∀ t a b, t ∩ Vout = {a, b} → u ≠ a → u ≠ b → u ∉ t := by
      intro u hu t a b ht hua hub hut
      have h1 : u ∈ ({a, b} : Finset _) := ht ▸ mem_inter.mpr ⟨hut, hu⟩
      rcases mem_insert.mp h1 with h | h; exact hua h; exact hub (mem_singleton.mp h)
    refine close_of_explicit_k7_table6 L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj
      v hv_inj (fun x hx => hd_VF x fun hxV => by obtain ⟨i, hi⟩ := hVout_eq x hxV; exact hx i hi)
      tab lb
      (fun i => by
        dsimp only; change _ = if d3 (v i) ≤ 2 then 7 - 2 * d3 (v i) - (if i = 0 then 1 else 0) else 0
        rw [hd2_all (v i) (hv_Vout i)]; fin_cases i <;> decide)
      (fun t i hti => by
        rcases t with ⟨t, ht⟩; rcases i with ⟨i, hi⟩
        interval_cases t
        · -- t = 0: e01 = {v0, v1}
          interval_cases i <;> try (simp [tab] at hti)
          · rw [show lb ⟨0, ht⟩ ⟨2, hi⟩ = 3 by simp [lb]]; exact hav_cOf_ge3 v2 hv2 e01 he01_Out (hnot_in v2 hv2 e01 v0 v1 he01_V hv20 hv21) v1 hv21.symm hv1_e01 ⟨e12, he12_Out, hv2_e12, hv1_e12⟩
          · rw [show lb ⟨0, ht⟩ ⟨3, hi⟩ = 2 by simp [lb]]; exact hav_cOf_ge2 v3 hv3 e01 he01_Out (hnot_in v3 hv3 e01 v0 v1 he01_V hv30 hv31)
          · rw [show lb ⟨0, ht⟩ ⟨4, hi⟩ = 2 by simp [lb]]; exact hav_cOf_ge2 v4 hv4 e01 he01_Out (hnot_in v4 hv4 e01 v0 v1 he01_V hv40 hv41)
        · -- t = 1: e12 = {v1, v2}; tab true for i in {0, 3, 5}; lb=3 for i=0,3, lb=2 for i=5
          interval_cases i <;> try (simp [tab] at hti)
          · rw [show lb ⟨1, ht⟩ ⟨0, hi⟩ = 3 by simp [lb]]; exact hav_cOf_ge3 v0 hv0 e12 he12_Out (hnot_in v0 hv0 e12 v1 v2 he12_V hv10.symm hv20.symm) v1 hv10 hv1_e12 ⟨e01, he01_Out, hv0_e01, hv1_e01⟩
          · rw [show lb ⟨1, ht⟩ ⟨3, hi⟩ = 3 by simp [lb]]; exact hav_cOf_ge3 v3 hv3 e12 he12_Out (hnot_in v3 hv3 e12 v1 v2 he12_V hv31 hv32) v2 hv32.symm hv2_e12 ⟨e23, he23_Out, hv3_e23, hv2_e23⟩
          · rw [show lb ⟨1, ht⟩ ⟨5, hi⟩ = 2 by simp [lb]]; exact hav_cOf_ge2 v5 hv5 e12 he12_Out (hnot_in v5 hv5 e12 v1 v2 he12_V hv15.symm hv25.symm)
        · -- t = 2: e23 = {v3, v2}; tab true for i in {1, 4, 5}; lb=3 for i=1,4, lb=2 for i=5
          interval_cases i <;> try (simp [tab] at hti)
          · rw [show lb ⟨2, ht⟩ ⟨1, hi⟩ = 3 by simp [lb]]; exact hav_cOf_ge3 v1 hv1 e23 he23_Out (hnot_in v1 hv1 e23 v3 v2 he23_V hv31.symm hv21.symm) v2 hv21 hv2_e23 ⟨e12, he12_Out, hv1_e12, hv2_e12⟩
          · rw [show lb ⟨2, ht⟩ ⟨4, hi⟩ = 3 by simp [lb]]; exact hav_cOf_ge3 v4 hv4 e23 he23_Out (hnot_in v4 hv4 e23 v3 v2 he23_V hv34.symm hv24.symm) v3 hv34 hv3_e23 ⟨e34, he34_Out, hv4_e34, hv3_e34⟩
          · rw [show lb ⟨2, ht⟩ ⟨5, hi⟩ = 2 by simp [lb]]; exact hav_cOf_ge2 v5 hv5 e23 he23_Out (hnot_in v5 hv5 e23 v3 v2 he23_V hv35.symm hv25.symm)
        · -- t = 3: e34 = {v3, v4}; tab true for i in {2, 5}; lb=3 for i=2,5
          interval_cases i <;> try (simp [tab] at hti)
          · rw [show lb ⟨3, ht⟩ ⟨2, hi⟩ = 3 by simp [lb]]; exact hav_cOf_ge3 v2 hv2 e34 he34_Out (hnot_in v2 hv2 e34 v3 v4 he34_V hv32.symm hv24) v3 hv32 hv3_e34 ⟨e23, he23_Out, hv2_e23, hv3_e23⟩
          · rw [show lb ⟨3, ht⟩ ⟨5, hi⟩ = 3 by simp [lb]]; exact hav_cOf_ge3 v5 hv5 e34 he34_Out (hnot_in v5 hv5 e34 v3 v4 he34_V hv35.symm hv45.symm) v4 hv45 hv4_e34 ⟨e45, he45_Out, hv5_e45, hv4_e45⟩
        · -- t = 4: e45 = {v5, v4}; tab true for i=1; lb=2
          interval_cases i <;> try (simp [tab] at hti)
          rw [show lb ⟨4, ht⟩ ⟨1, hi⟩ = 2 by simp [lb]]; exact hav_cOf_ge2 v1 hv1 e45 he45_Out (hnot_in v1 hv1 e45 v5 v4 he45_V hv15 hv41.symm)
        · -- t = 5: e05 = {v0, v5}; tab true for i=4; lb=3
          interval_cases i <;> try (simp [tab] at hti)
          rw [show lb ⟨5, ht⟩ ⟨4, hi⟩ = 3 by simp [lb]]; exact hav_cOf_ge3 v4 hv4 e05 he05_Out (hnot_in v4 hv4 e05 v0 v5 he05_V hv40 hv45) v5 hv45.symm hv5_e05 ⟨e45, he45_Out, hv4_e45, hv5_e45⟩
        · -- t = 6: clast
          exact hav_s3 (v ⟨i, hi⟩) (hv_Vout ⟨i, hi⟩))
      (by decide)
      (by decide)



set_option maxHeartbeats 800000 in
/-- Structural properties of any U2 vertex (d3 v = 2 and |g2 v| = 2) when |Out| = 6. -/
lemma fano_out6_u2_props (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (K7 : Finset (Finset (Fin 13)))
    (hK7_sub : K7 ⊆ L.filter fun b => 3 ≤ b.card)
    (hVF_c : (K7.biUnion id).card = 7)
    (hpair_cov : ∀ u ∈ K7.biUnion id, ∀ w ∈ K7.biUnion id, u ≠ w → ∃ a ∈ K7, u ∈ a ∧ w ∈ a)
    (hOut6 : ((L.filter fun b => 3 ≤ b.card) \ K7).card = 6)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    (hS_card : ∀ c : Fin 7, (S c).card = 3 ∨ (S c).card = 6)
    (hS_3 : ∀ c : Fin 7, (S c).card = 3 → S c ⊆ K7.biUnion id)
    (hS_6 : ∀ c : Fin 7, (S c).card = 6 →
      ∃ t ∈ (L.filter fun b => 3 ≤ b.card) \ K7,
        S c \ K7.biUnion id = t \ K7.biUnion id ∧ (S c \ K7.biUnion id).card ≥ 2)
    (hs6_card : (Finset.univ.filter fun c : Fin 7 => (S c).card = 6).card = 6)
    (v : Fin 13) (hv : v ∈ Finset.univ \ K7.biUnion id)
    (hdv : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 2)
    (hg2 : ((Finset.univ.filter fun c : Fin 7 => (S c).card = 6).filter fun c =>
      v ∉ S c ∧ 3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card).card = 2) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let Vout := Finset.univ \ K7.biUnion id
    let Out := L3 \ K7
    (∀ t ∈ Out, v ∈ t → (t ∩ Vout).card = 2) ∧
    (Out.filter fun t => v ∉ t ∧ ∃ w ∈ Vout, w ≠ v ∧ w ∈ t ∧ ∃ b ∈ Out, v ∈ b ∧ w ∈ b).card ≤ 2 ∧
    (∀ h ∈ Vout, (∃ b ∈ Out, v ∈ b ∧ h ∈ b) → (Out.filter fun t => h ∈ t).card ≤ 3) ∧
    (∀ h ∈ Vout, (∃ b ∈ Out, v ∈ b ∧ h ∈ b) → (Out.filter fun t => h ∈ t).card = 3 →
      ∀ z ∈ Vout, z ≠ v → z ≠ h → (∃ b ∈ Out, v ∈ b ∧ z ∈ b) →
        ∀ t ∈ Out, z ∈ t → v ∉ t → h ∈ t) := by
  intro L3 Vout Out
  let VF := K7.biUnion id
  let s6 := Finset.univ.filter fun c : Fin 7 => (S c).card = 6
  let g2v := s6.filter fun c => v ∉ S c ∧
    3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card
  have hbij := fano_s6_bij_out L hlin hb3 K7 hK7_sub hpair_cov c3 hc3 S hS_cov hS_card hS_3 hS_6 (by rw [hs6_card, hOut6])
  have hVout_c : Vout.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hVF_c]
  have ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card := fun t ht =>
    (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2).2
  have hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = (L3.filter fun b => u ∈ b).card := fun u hu => by
    congr 1; ext t; simp only [mem_filter, Out, mem_sdiff]
    exact ⟨fun ⟨⟨htL3, _⟩, hut⟩ => ⟨htL3, hut⟩,
           fun ⟨htL3, hut⟩ => ⟨⟨htL3, fun htK => (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨t, htK, hut⟩)⟩, hut⟩⟩
  let cOf : Finset (Fin 13) → Fin 7 := fun t => if h : t ∈ Out then c3 ⟨t, (mem_sdiff.mp h).1⟩ else 0
  have hcOf_6 : ∀ t ∈ Out, (S (cOf t)).card = 6 := fun t ht => by
    simp only [cOf, dif_pos ht]; exact (hbij.1 ⟨t, (mem_sdiff.mp ht).1⟩ ht).1
  have hcOf_Vout : ∀ t ∈ Out, S (cOf t) ∩ Vout = t ∩ Vout := fun t ht => by
    simp only [cOf, dif_pos ht]
    have h1 := (hbij.1 ⟨t, (mem_sdiff.mp ht).1⟩ ht).2
    ext z; simp only [mem_inter, Vout, mem_sdiff, mem_univ, true_and]
    have h2 : z ∈ S (c3 ⟨t, (mem_sdiff.mp ht).1⟩) \ VF ↔ z ∈ t \ VF := by rw [h1]
    simp only [mem_sdiff] at h2; exact h2
  have hcOf_inj : Set.InjOn cOf (Out : Set (Finset (Fin 13))) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := hcOf_Vout t₁ ht₁; rw [heq, hcOf_Vout t₂ ht₂] at h1
    by_contra hne
    have hlin' := hlin t₁ (mem_filter.mp (mem_sdiff.mp ht₁).1).1 t₂ (mem_filter.mp (mem_sdiff.mp ht₂).1).1 hne
    have hsub : t₁ ∩ Vout ⊆ t₁ ∩ t₂ := fun z hz =>
      mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp (h1 ▸ hz)).1⟩
    have h2 := card_le_card hsub; have h3 := ht_ge2 t₁ ht₁; omega
  -- Every t ∈ Out with v ∉ t and hitting a Vout-neighbor of v maps via cOf into g2v!
  let Hit := Out.filter fun t => v ∉ t ∧ ∃ w ∈ Vout, w ≠ v ∧ w ∈ t ∧ ∃ b ∈ Out, v ∈ b ∧ w ∈ b
  have hHit_img : Hit.image cOf ⊆ g2v := by
    intro c hc
    obtain ⟨t, htH, rfl⟩ := mem_image.mp hc
    rcases mem_filter.mp htH with ⟨htOut, hvnt, w, hwV, hwv, hwt, b, hbOut, hvb, hwb⟩
    have hc6 : (S (cOf t)).card = 6 := hcOf_6 t htOut
    have hvnS : v ∉ S (cOf t) := fun h => hvnt (mem_inter.mp (hcOf_Vout t htOut ▸ mem_inter.mpr ⟨h, hv⟩)).1
    have h1 := avail_exact_n4_zero L hsize hlin hcov hb3 (S (cOf t)) v hvnS
    dsimp only at h1; rw [hc6, hdv] at h1
    change _ + 6 = 12 - 2 * 2 + (((L3.filter fun x => v ∈ x).biUnion fun x => x.erase v) ∩ S (cOf t)).card at h1
    have hw_in : w ∈ ((L3.filter fun x => v ∈ x).biUnion fun x => x.erase v) ∩ S (cOf t) := by
      refine mem_inter.mpr ⟨mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨(mem_sdiff.mp hbOut).1, hvb⟩, mem_erase.mpr ⟨hwv, hwb⟩⟩, ?_⟩
      exact (mem_inter.mp ((hcOf_Vout t htOut).symm ▸ mem_inter.mpr ⟨hwt, hwV⟩)).1
    have hpos : 1 ≤ (((L3.filter fun x => v ∈ x).biUnion fun x => x.erase v) ∩ S (cOf t)).card :=
      Finset.card_pos.mpr ⟨w, hw_in⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hc6⟩, hvnS, by omega⟩
  have hHit_le2 : Hit.card ≤ 2 := by
    have hinj : Set.InjOn cOf (Hit : Set (Finset (Fin 13))) :=
      hcOf_inj.mono (filter_subset _ Out)
    calc Hit.card = (Hit.image cOf).card := (card_image_of_injOn hinj).symm
      _ ≤ g2v.card := card_le_card hHit_img
      _ = 2 := hg2
  -- Part 1: every t ∈ Out with v ∈ t has (t ∩ Vout).card = 2
  have hpart1 : ∀ t ∈ Out, v ∈ t → (t ∩ Vout).card = 2 := by
    intro t htOut hvt
    by_contra hne
    have hge3 : 3 ≤ (t ∩ Vout).card := by have := ht_ge2 t htOut; omega
    -- Out \ Out_v has card 4; at least 2 of them are outside Hit!
    let Out_nv := Out.filter fun x => v ∉ x
    have hOut_v_c : (Out.filter fun x => v ∈ x).card = 2 := by rw [hd_Out_eq v hv]; exact hdv
    have hOut_nv_c : Out_nv.card = 4 := by
      have h1 := card_filter_add_card_filter_not (s := Out) (p := fun x => v ∈ x)
      change (Out.filter fun x => v ∈ x).card + Out_nv.card = Out.card at h1
      change Out.card = 6 at hOut6; omega
    let Miss := Out_nv \ Hit
    have hHit_sub : Hit ⊆ Out_nv := fun x hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
    have hMiss_ge2 : 2 ≤ Miss.card := by
      have h1 := card_sdiff_add_card_eq_card hHit_sub
      change Miss.card + Hit.card = Out_nv.card at h1; omega
    obtain ⟨ta, htaM, tb, htbM, htab⟩ := one_lt_card.mp (by omega : 1 < Miss.card)
    have htaOut : ta ∈ Out := (mem_filter.mp (mem_sdiff.mp htaM).1).1
    have htbOut : tb ∈ Out := (mem_filter.mp (mem_sdiff.mp htbM).1).1
    have hvnta : v ∉ ta := (mem_filter.mp (mem_sdiff.mp htaM).1).2
    have hvntb : v ∉ tb := (mem_filter.mp (mem_sdiff.mp htbM).1).2
    -- Every neighbor w of v in Vout is disjoint from ta and tb!
    -- Also v has a SECOND triple t2 ∈ Out with v ∈ t2, giving another neighbor w' ∉ t ∩ Vout!
    have ht2_ex : ∃ t2 ∈ Out, t2 ≠ t ∧ v ∈ t2 := by
      have h1 : ((Out.filter fun x => v ∈ x).erase t).card = 1 := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨htOut, hvt⟩), hOut_v_c]
      obtain ⟨t2, ht2⟩ := card_pos.mp (by omega : 0 < ((Out.filter fun x => v ∈ x).erase t).card)
      exact ⟨t2, (mem_filter.mp (mem_erase.mp ht2).2).1, (mem_erase.mp ht2).1, (mem_filter.mp (mem_erase.mp ht2).2).2⟩
    obtain ⟨t2, ht2Out, ht2ne, hvt2⟩ := ht2_ex
    have ht2_other : ∃ w' ∈ t2 ∩ Vout, w' ≠ v := by
      have hvV : v ∈ Vout := hv
      have h1 : 1 ≤ ((t2 ∩ Vout).erase v).card := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨hvt2, hvV⟩)]; have := ht_ge2 t2 ht2Out; omega
      obtain ⟨w', hw'⟩ := card_pos.mp (by omega : 0 < ((t2 ∩ Vout).erase v).card)
      exact ⟨w', (mem_erase.mp hw').2, (mem_erase.mp hw').1⟩
    obtain ⟨w', hw't2V, hw'v⟩ := ht2_other
    have hw'_nt : w' ∉ t ∩ Vout := by
      intro hmem
      have hlin' := hlin t (mem_filter.mp (mem_sdiff.mp htOut).1).1 t2 (mem_filter.mp (mem_sdiff.mp ht2Out).1).1 ht2ne.symm
      have hsub : ({v, w'} : Finset (Fin 13)) ⊆ t ∩ t2 :=
        insert_subset (mem_inter.mpr ⟨hvt, hvt2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hmem).1, (mem_inter.mp hw't2V).1⟩))
      have h2 := card_le_card hsub; rw [card_pair hw'v.symm] at h2; omega
    let Forb := insert w' (t ∩ Vout)
    have hForb_sub : Forb ⊆ Vout := insert_subset (mem_inter.mp hw't2V).2 inter_subset_right
    have hForb_ge4 : 4 ≤ Forb.card := by rw [card_insert_of_notMem hw'_nt]; omega
    have hRest_le2 : (Vout \ Forb).card ≤ 2 := by
      rw [card_sdiff_of_subset hForb_sub, hVout_c]; omega
    have hdisj_Forb : ∀ x ∈ Miss, Disjoint (x ∩ Vout) Forb := by
      intro x hxM
      rw [Finset.disjoint_left]
      intro z hzx hzF
      have hxOut : x ∈ Out := (mem_filter.mp (mem_sdiff.mp hxM).1).1
      have hvnx : v ∉ x := (mem_filter.mp (mem_sdiff.mp hxM).1).2
      have hzv : z ≠ v := fun h => hvnx (h ▸ (mem_inter.mp hzx).1)
      rcases mem_insert.mp hzF with rfl | hzt
      · exact (mem_sdiff.mp hxM).2 (mem_filter.mpr ⟨hxOut, hvnx, z, (mem_inter.mp hzx).2, hzv, (mem_inter.mp hzx).1, t2, ht2Out, hvt2, (mem_inter.mp hw't2V).1⟩)
      · exact (mem_sdiff.mp hxM).2 (mem_filter.mpr ⟨hxOut, hvnx, z, (mem_inter.mp hzx).2, hzv, (mem_inter.mp hzx).1, t, htOut, hvt, (mem_inter.mp hzt).1⟩)
    have hta_sub : ta ∩ Vout ⊆ Vout \ Forb := fun z hz =>
      mem_sdiff.mpr ⟨(mem_inter.mp hz).2, Finset.disjoint_left.mp (hdisj_Forb ta htaM) hz⟩
    have htb_sub : tb ∩ Vout ⊆ Vout \ Forb := fun z hz =>
      mem_sdiff.mpr ⟨(mem_inter.mp hz).2, Finset.disjoint_left.mp (hdisj_Forb tb htbM) hz⟩
    have hta_eq : ta ∩ Vout = Vout \ Forb := eq_of_subset_of_card_le hta_sub ((hRest_le2).trans (ht_ge2 ta htaOut))
    have htb_eq : tb ∩ Vout = Vout \ Forb := eq_of_subset_of_card_le htb_sub ((hRest_le2).trans (ht_ge2 tb htbOut))
    have hlin' := hlin ta (mem_filter.mp (mem_sdiff.mp htaOut).1).1 tb (mem_filter.mp (mem_sdiff.mp htbOut).1).1 htab
    have hsub : ta ∩ Vout ⊆ ta ∩ tb := fun z hz =>
      mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp ((hta_eq.trans htb_eq.symm) ▸ hz)).1⟩
    have h2 := card_le_card hsub; have h3 := ht_ge2 ta htaOut; omega
  -- Part 3: any neighbor h of v in Vout has d_Out(h) <= 3
  have hpart3 : ∀ h ∈ Vout, (∃ b ∈ Out, v ∈ b ∧ h ∈ b) → (Out.filter fun t => h ∈ t).card ≤ 3 := by
    intro h hhV ⟨b, hbOut, hvb, hhb⟩
    by_cases hhv : h = v
    · rw [hhv, hd_Out_eq v hv, hdv]; omega
    have hsub : ((Out.filter fun t => h ∈ t).erase b) ⊆ Hit := by
      intro t ht
      rcases mem_erase.mp ht with ⟨htb, htmem⟩
      rcases mem_filter.mp htmem with ⟨htOut, hht⟩
      have hvnt : v ∉ t := by
        intro hvt
        have hlin' := hlin t (mem_filter.mp (mem_sdiff.mp htOut).1).1 b (mem_filter.mp (mem_sdiff.mp hbOut).1).1 htb
        have h2 : ({v, h} : Finset (Fin 13)) ⊆ t ∩ b :=
          insert_subset (mem_inter.mpr ⟨hvt, hvb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hht, hhb⟩))
        have h3 := card_le_card h2; rw [card_pair (Ne.symm hhv)] at h3; omega
      exact mem_filter.mpr ⟨htOut, hvnt, h, hhV, hhv, hht, b, hbOut, hvb, hhb⟩
    have h1 := card_le_card hsub
    rw [card_erase_of_mem (mem_filter.mpr ⟨hbOut, hhb⟩)] at h1
    omega
  -- Part 4: if d_Out(h) = 3 and v adjacent to h and z (z != v, z != h), any t ∈ Out with z ∈ t, v ∉ t has h ∈ t
  have hpart4 : ∀ h ∈ Vout, (∃ b ∈ Out, v ∈ b ∧ h ∈ b) → (Out.filter fun t => h ∈ t).card = 3 →
      ∀ z ∈ Vout, z ≠ v → z ≠ h → (∃ b ∈ Out, v ∈ b ∧ z ∈ b) →
        ∀ t ∈ Out, z ∈ t → v ∉ t → h ∈ t := by
    intro h hhV ⟨bh, hbhOut, hvbh, hhbh⟩ hdh3 z hzV hzv hzh ⟨bz, hbzOut, hvbz, hzbz⟩ t htOut hzt hvnt
    by_contra hhnt
    have hhv : h ≠ v := fun heq => by
      rw [heq, hd_Out_eq v hv, hdv] at hdh3; omega
    have hsub : ((Out.filter fun x => h ∈ x).erase bh) ⊆ Hit := by
      intro x hx
      rcases mem_erase.mp hx with ⟨hxb, hxmem⟩
      rcases mem_filter.mp hxmem with ⟨hxOut, hhx⟩
      have hvnx : v ∉ x := by
        intro hvx
        have hlin' := hlin x (mem_filter.mp (mem_sdiff.mp hxOut).1).1 bh (mem_filter.mp (mem_sdiff.mp hbhOut).1).1 hxb
        have h2 : ({v, h} : Finset (Fin 13)) ⊆ x ∩ bh :=
          insert_subset (mem_inter.mpr ⟨hvx, hvbh⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hhx, hhbh⟩))
        have h3 := card_le_card h2; rw [card_pair (Ne.symm hhv)] at h3; omega
      exact mem_filter.mpr ⟨hxOut, hvnx, h, hhV, hhv, hhx, bh, hbhOut, hvbh, hhbh⟩
    have ht_in_Hit : t ∈ Hit := mem_filter.mpr ⟨htOut, hvnt, z, hzV, hzv, hzt, bz, hbzOut, hvbz, hzbz⟩
    have ht_not_sub : t ∉ (Out.filter fun x => h ∈ x).erase bh := fun hm =>
      hhnt (mem_filter.mp (mem_erase.mp hm).2).2
    have hsub2 : insert t ((Out.filter fun x => h ∈ x).erase bh) ⊆ Hit :=
      insert_subset ht_in_Hit hsub
    have h1 := card_le_card hsub2
    rw [card_insert_of_notMem ht_not_sub, card_erase_of_mem (mem_filter.mpr ⟨hbhOut, hhbh⟩), hdh3] at h1
    omega
  exact ⟨hpart1, hHit_le2, hpart3, hpart4⟩

set_option maxHeartbeats 800000 in
/-- When |Out| = 6, |H| >= 1, and d3 <= 4 on Vout, at most 4 vertices of Vout lie in D01 U U2. -/
lemma fano_sz6_urgent_le4 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (K7 : Finset (Finset (Fin 13)))
    (hK7_sub : K7 ⊆ L.filter fun b => 3 ≤ b.card)
    (hVF_c : (K7.biUnion id).card = 7)
    (hpair_cov : ∀ u ∈ K7.biUnion id, ∀ w ∈ K7.biUnion id, u ≠ w → ∃ a ∈ K7, u ∈ a ∧ w ∈ a)
    (hOut6 : ((L.filter fun b => 3 ≤ b.card) \ K7).card = 6)
    (hd4 : ∀ v ∈ Finset.univ \ K7.biUnion id, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    (hS_card : ∀ c : Fin 7, (S c).card = 3 ∨ (S c).card = 6)
    (hS_3 : ∀ c : Fin 7, (S c).card = 3 → S c ⊆ K7.biUnion id)
    (hS_6 : ∀ c : Fin 7, (S c).card = 6 →
      ∃ t ∈ (L.filter fun b => 3 ≤ b.card) \ K7,
        S c \ K7.biUnion id = t \ K7.biUnion id ∧ (S c \ K7.biUnion id).card ≥ 2)
    (hs6_card : (Finset.univ.filter fun c : Fin 7 => (S c).card = 6).card = 6)
    (hH_pos : ((Finset.univ \ K7.biUnion id).filter fun v =>
      3 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card).Nonempty) :
    ((Finset.univ \ K7.biUnion id).filter fun v =>
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 1 ∨
      (((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 2 ∧
        ((Finset.univ.filter fun c : Fin 7 => (S c).card = 6).filter fun c =>
          v ∉ S c ∧ 3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card).card = 2)).card ≤ 4 := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let VF := K7.biUnion id
  let Vout := Finset.univ \ VF
  let Out := L3 \ K7
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let H := Vout.filter fun v => 3 ≤ d3 v
  let act := Vout \ H
  let D01 := Vout.filter fun v => d3 v ≤ 1
  let D2 := Vout.filter fun v => d3 v = 2
  let Urg := Vout.filter fun v => d3 v ≤ 1 ∨ (d3 v = 2 ∧
    ((Finset.univ.filter fun c : Fin 7 => (S c).card = 6).filter fun c =>
      v ∉ S c ∧ 3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card).card = 2)
  have hVout_c : Vout.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hVF_c]
  have hUrg_sub : Urg ⊆ act := fun v hv => by
    rcases mem_filter.mp hv with ⟨hvV, hd | ⟨hd, _⟩⟩ <;>
    exact mem_sdiff.mpr ⟨hvV, fun hh => by have := (mem_filter.mp hh).2; omega⟩
  have hH_sub : H ⊆ Vout := filter_subset _ Vout
  have hact_c : act.card + H.card = 6 := by
    have := card_sdiff_add_card_eq_card hH_sub
    change act.card + H.card = Vout.card at this; omega
  by_cases hH2 : 2 ≤ H.card
  · exact (card_le_card hUrg_sub).trans (by omega)
  have hH1 : H.card = 1 := by have := card_pos.mpr hH_pos; change 0 < H.card at this; omega
  obtain ⟨h, hh_eq⟩ := card_eq_one.mp hH1
  have hhH : h ∈ H := hh_eq ▸ mem_singleton_self h
  have hhV : h ∈ Vout := (mem_filter.mp hhH).1
  have hdh_ge3 : 3 ≤ d3 h := (mem_filter.mp hhH).2
  have hdh_le4 : d3 h ≤ 4 := hd4 h hhV
  have hact5 : act.card = 5 := by omega
  by_contra hgt; push Not at hgt
  have hUrg_eq : Urg = act := eq_of_subset_of_card_le hUrg_sub (by change 4 < Urg.card at hgt; omega)
  -- Every v ∈ D2 is in U2!
  have hD2_u2 : ∀ v ∈ D2,
      (∀ t ∈ Out, v ∈ t → (t ∩ Vout).card = 2) ∧
      (∀ x ∈ Vout, (∃ b ∈ Out, v ∈ b ∧ x ∈ b) → (Out.filter fun t => x ∈ t).card ≤ 3) ∧
      (∀ x ∈ Vout, (∃ b ∈ Out, v ∈ b ∧ x ∈ b) → (Out.filter fun t => x ∈ t).card = 3 →
        ∀ z ∈ Vout, z ≠ v → z ≠ x → (∃ b ∈ Out, v ∈ b ∧ z ∈ b) →
          ∀ t ∈ Out, z ∈ t → v ∉ t → x ∈ t) := by
    intro v hv
    have hvV : v ∈ Vout := (mem_filter.mp hv).1
    have hdv2 : d3 v = 2 := (mem_filter.mp hv).2
    have hvUrg : v ∈ Urg := hUrg_eq ▸ mem_sdiff.mpr ⟨hvV, fun hh => by have := (mem_filter.mp hh).2; omega⟩
    have hg2 : ((Finset.univ.filter fun c : Fin 7 => (S c).card = 6).filter fun c =>
        v ∉ S c ∧ 3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card).card = 2 := by
      rcases (mem_filter.mp hvUrg).2 with h1 | ⟨_, h2⟩
      · omega
      · exact h2
    have hp := fano_out6_u2_props L hsize hlin hcov hb3 K7 hK7_sub hVF_c hpair_cov hOut6 c3 hc3 S hS_cov hS_card hS_3 hS_6 hs6_card v hvV hdv2 hg2
    exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩
  have hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u := fun u hu => by
    congr 1; ext t; simp only [mem_filter, Out, mem_sdiff]
    exact ⟨fun ⟨⟨htL3, _⟩, hut⟩ => ⟨htL3, hut⟩,
           fun ⟨htL3, hut⟩ => ⟨⟨htL3, fun htK => (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨t, htK, hut⟩)⟩, hut⟩⟩
  have ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card := fun t ht =>
    (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2).2
  have hsum_Vout : 12 ≤ ∑ v ∈ Vout, d3 v := by
    have := fano_sum_deg_Vout_ge L hlin hb3 K7 hK7_sub hpair_cov
    change 2 * Out.card ≤ ∑ v ∈ Vout, d3 v at this; change Out.card = 6 at hOut6; omega
  have hact_part : D01 ∪ D2 = act ∧ Disjoint D01 D2 := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega⟩
    ext v; simp only [mem_union, mem_filter, D01, D2, act, H, mem_sdiff]; constructor
    · rintro (⟨hv, hd⟩ | ⟨hv, hd⟩) <;> exact ⟨hv, fun ⟨_, hh⟩ => by omega⟩
    · rintro ⟨hv, hnh⟩; by_cases hd : d3 v ≤ 1
      · exact Or.inl ⟨hv, hd⟩
      · exact Or.inr ⟨hv, by have : ¬ 3 ≤ d3 v := fun h3 => hnh ⟨hv, h3⟩; omega⟩
  have hact_sum_c : D01.card + D2.card = 5 := by
    have := card_union_of_disjoint hact_part.2; rw [hact_part.1, hact5] at this; omega
  have hsum_act_le : ∑ v ∈ act, d3 v ≤ D01.card + 2 * D2.card := by
    rw [← hact_part.1, sum_union hact_part.2]
    have h1 : ∑ v ∈ D01, d3 v ≤ D01.card := by
      calc ∑ v ∈ D01, d3 v ≤ ∑ _v ∈ D01, 1 := sum_le_sum fun v hv => (mem_filter.mp hv).2
        _ = D01.card := by rw [sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ v ∈ D2, d3 v = 2 * D2.card := by
      calc ∑ v ∈ D2, d3 v = ∑ _v ∈ D2, 2 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = 2 * D2.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hsum_split : ∑ v ∈ Vout, d3 v = d3 h + ∑ v ∈ act, d3 v := by
    have hsp := sum_sdiff hH_sub (f := d3)
    change ∑ v ∈ act, d3 v + ∑ v ∈ H, d3 v = ∑ v ∈ Vout, d3 v at hsp
    rw [hh_eq, sum_singleton] at hsp; omega
  -- Split on d3 h = 4 vs d3 h = 3!
  have hdh_cases : d3 h = 4 ∨ d3 h = 3 := by omega
  rcases hdh_cases with hdh4 | hdh3
  · -- d3 h = 4: no v ∈ D2 can be adjacent to h!
    -- Every t ∈ Out with h ∈ t meets act in >= 1 vertex, which must be in D01!
    let Oh := Out.filter fun t => h ∈ t
    have hOh4 : Oh.card = 4 := by rw [hd_Out_eq h hhV, hdh4]
    have hex_d01 : ∀ t ∈ Oh, ∃ x ∈ D01, x ∈ t := by
      intro t ht
      have htOut : t ∈ Out := (mem_filter.mp ht).1
      have hht : h ∈ t := (mem_filter.mp ht).2
      have h1 : ((t ∩ Vout).erase h).card ≥ 1 := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨hht, hhV⟩)]; have := ht_ge2 t htOut; omega
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < ((t ∩ Vout).erase h).card)
      have hxh : x ≠ h := (mem_erase.mp hx).1
      have hxt : x ∈ t := (mem_inter.mp (mem_erase.mp hx).2).1
      have hxV : x ∈ Vout := (mem_inter.mp (mem_erase.mp hx).2).2
      have hxact : x ∈ act := mem_sdiff.mpr ⟨hxV, fun hmem => hxh (mem_singleton.mp (hh_eq ▸ hmem))⟩
      have hx_nD2 : x ∉ D2 := fun hxD2 => by
        have hle3 := (hD2_u2 x hxD2).2.1 h hhV ⟨t, htOut, hxt, hht⟩
        rw [hd_Out_eq h hhV, hdh4] at hle3; omega
      have hxD01 : x ∈ D01 := by
        have hm := hact_part.1.symm ▸ hxact
        exact (mem_union.mp hm).resolve_right hx_nD2
      exact ⟨x, hxD01, hxt⟩
    have hD01_ge4 : 4 ≤ D01.card := by
      let f : Finset (Fin 13) → Fin 13 := fun t => if ht : t ∈ Oh then (hex_d01 t ht).choose else h
      have hsub : Oh.image f ⊆ D01 := by
        intro x hx; obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
        simp only [f, dif_pos ht]; exact (hex_d01 t ht).choose_spec.1
      have hinj : Set.InjOn f (Oh : Set (Finset (Fin 13))) := by
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : t₁ ∈ Oh := ht₁; have h2 : t₂ ∈ Oh := ht₂
        simp only [f, dif_pos h1, dif_pos h2] at heq
        set x := (hex_d01 t₁ h1).choose
        have hxD01 : x ∈ D01 := (hex_d01 t₁ h1).choose_spec.1
        have hxt1 : x ∈ t₁ := (hex_d01 t₁ h1).choose_spec.2
        have hxt2 : x ∈ t₂ := heq ▸ (hex_d01 t₂ h2).choose_spec.2
        by_contra hne
        have hsub2 : ({t₁, t₂} : Finset _) ⊆ Out.filter fun b => x ∈ b :=
          insert_subset (mem_filter.mpr ⟨(mem_filter.mp h1).1, hxt1⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp h2).1, hxt2⟩))
        have hc := card_le_card hsub2
        rw [card_pair hne, hd_Out_eq x (mem_filter.mp hxD01).1] at hc
        have hle1 : d3 x ≤ 1 := (mem_filter.mp hxD01).2
        omega
      calc 4 = Oh.card := hOh4.symm
        _ = (Oh.image f).card := (card_image_of_injOn hinj).symm
        _ ≤ D01.card := card_le_card hsub
    omega
  · -- d3 h = 3: sum_act >= 9 -> D2.card >= 4, D01.card <= 1!
    have hD2_ge4 : 4 ≤ D2.card := by omega
    have hD01_le1 : D01.card ≤ 1 := by omega
    -- Every t ∈ Out has (t ∩ Vout).card = 2 (if >= 3 then t hits D2, contradicting hD2_u2!)
    have ht_eq2 : ∀ t ∈ Out, (t ∩ Vout).card = 2 := by
      intro t htOut
      by_contra hne
      have hge3 : 3 ≤ (t ∩ Vout).card := by have := ht_ge2 t htOut; omega
      have hhitD2 : (t ∩ D2).Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
        have hsub : t ∩ Vout ⊆ Vout \ D2 := fun z hz =>
          mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun hz2 =>
            notMem_empty z (hemp ▸ mem_inter.mpr ⟨(mem_inter.mp hz).1, hz2⟩)⟩
        have hD2_sub : D2 ⊆ Vout := filter_subset _ Vout
        have h1 := card_le_card hsub
        rw [card_sdiff_of_subset hD2_sub, hVout_c] at h1; omega
      obtain ⟨v, hv⟩ := hhitD2
      have h2 := (hD2_u2 v (mem_inter.mp hv).2).1 t htOut (mem_inter.mp hv).1
      omega
    -- Sum of d3 over Vout = 12, so D2.card = 4, D01.card = 1 (with unique vertex c of d3 c = 1)
    have hsum12 : ∑ v ∈ Vout, d3 v = 12 := by
      calc ∑ v ∈ Vout, d3 v
          = ∑ v ∈ Vout, (Out.filter fun t => v ∈ t).card := sum_congr rfl fun v hv => (hd_Out_eq v hv).symm
        _ = ∑ v ∈ Vout, ∑ t ∈ Out, if v ∈ t then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
        _ = ∑ t ∈ Out, ∑ v ∈ Vout, if v ∈ t then 1 else 0 := sum_comm
        _ = ∑ t ∈ Out, (t ∩ Vout).card := sum_congr rfl fun t _ => by
              rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
        _ = ∑ _t ∈ Out, 2 := sum_congr rfl ht_eq2
        _ = 12 := by rw [sum_const, smul_eq_mul]; change Out.card = 6 at hOut6; omega
    have hD2_4 : D2.card = 4 := by
      have hle : ∑ v ∈ act, d3 v ≤ 9 := by omega
      have hge : 2 * D2.card ≤ ∑ v ∈ act, d3 v := by
        rw [← hact_part.1, sum_union hact_part.2]
        have h2 : ∑ v ∈ D2, d3 v = 2 * D2.card := by
          calc ∑ v ∈ D2, d3 v = ∑ _v ∈ D2, 2 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
            _ = 2 * D2.card := by rw [sum_const, smul_eq_mul, mul_comm]
        omega
      omega
    have hD01_1 : D01.card = 1 := by omega
    obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hD01_1
    have hc0_D01 : c0 ∈ D01 := hc0_eq ▸ mem_singleton_self c0
    have hc0_V : c0 ∈ Vout := (mem_filter.mp hc0_D01).1
    have hdc0 : d3 c0 = 1 := by
      have h1 : ∑ v ∈ act, d3 v = d3 c0 + 8 := by
        rw [← hact_part.1, sum_union hact_part.2, hc0_eq, sum_singleton]
        have h2 : ∑ v ∈ D2, d3 v = 8 := by
          calc ∑ v ∈ D2, d3 v = ∑ _v ∈ D2, 2 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
            _ = 8 := by rw [sum_const, smul_eq_mul, hD2_4]
        omega
      omega
    -- Define N_h = {w ∈ act : ∃ t ∈ Out, h ∈ t ∧ w ∈ t}; show N_h.card = 3
    let Nh := act.filter fun w => ∃ t ∈ Out, h ∈ t ∧ w ∈ t
    have hNh_c : Nh.card = 3 := by
      let Oh := Out.filter fun t => h ∈ t
      have hOh3 : Oh.card = 3 := by rw [hd_Out_eq h hhV, hdh3]
      have hother : ∀ t ∈ Oh, ∃ w ∈ act, t ∩ Vout = {h, w} := by
        intro t ht
        have htOut := (mem_filter.mp ht).1; have hht := (mem_filter.mp ht).2
        have h1 : ((t ∩ Vout).erase h).card = 1 := by rw [card_erase_of_mem (mem_inter.mpr ⟨hht, hhV⟩), ht_eq2 t htOut]
        obtain ⟨w, hw⟩ := card_eq_one.mp h1
        have hwer : w ∈ (t ∩ Vout).erase h := hw ▸ mem_singleton_self w
        have hwh : w ≠ h := (mem_erase.mp hwer).1
        have hwV : w ∈ Vout := (mem_inter.mp (mem_erase.mp hwer).2).2
        refine ⟨w, mem_sdiff.mpr ⟨hwV, fun hm => hwh (mem_singleton.mp (hh_eq ▸ hm))⟩, ?_⟩
        rw [← insert_erase (mem_inter.mpr ⟨hht, hhV⟩), hw]
      let f : Finset (Fin 13) → Fin 13 := fun t => if ht : t ∈ Oh then (hother t ht).choose else h
      have himg_eq : Oh.image f = Nh := by
        ext w; simp only [mem_image, mem_filter, Nh]
        constructor
        · rintro ⟨t, ht, rfl⟩
          simp only [f, dif_pos ht]
          have hspec := (hother t ht).choose_spec
          exact ⟨hspec.1, t, (mem_filter.mp ht).1, (mem_filter.mp ht).2,
            (mem_inter.mp (hspec.2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
        · rintro ⟨hwact, t, htOut, hht, hwt⟩
          have htOh : t ∈ Oh := mem_filter.mpr ⟨htOut, hht⟩
          refine ⟨t, htOh, ?_⟩
          simp only [f, dif_pos htOh]
          have hspec := (hother t htOh).choose_spec
          have hwh : w ≠ h := fun heq => (mem_sdiff.mp hwact).2 (heq ▸ hhH)
          have hw_in : w ∈ ({h, (hother t htOh).choose} : Finset _) :=
            hspec.2 ▸ mem_inter.mpr ⟨hwt, (mem_sdiff.mp hwact).1⟩
          rcases mem_insert.mp hw_in with h1 | h1
          · exact absurd h1 hwh
          · exact (mem_singleton.mp h1).symm
      have hinj : Set.InjOn f (Oh : Set (Finset (Fin 13))) := by
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : t₁ ∈ Oh := ht₁; have h2 : t₂ ∈ Oh := ht₂
        simp only [f, dif_pos h1, dif_pos h2] at heq
        set w := (hother t₁ h1).choose
        have hwact : w ∈ act := (hother t₁ h1).choose_spec.1
        have hwh : w ≠ h := fun h' => (mem_sdiff.mp hwact).2 (h' ▸ hhH)
        have hwt1 : w ∈ t₁ := (mem_inter.mp ((hother t₁ h1).choose_spec.2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
        have hwt2 : w ∈ t₂ := (mem_inter.mp ((heq ▸ (hother t₂ h2).choose_spec.2).symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
        by_contra hne
        have hlin' := hlin t₁ (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1
          t₂ (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).1 hne
        have hsub : ({h, w} : Finset _) ⊆ t₁ ∩ t₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwt1, hwt2⟩))
        have hc := card_le_card hsub; rw [card_pair hwh.symm] at hc; omega
      rw [← himg_eq, card_image_of_injOn hinj, hOh3]
    -- Pick e ∈ D2 \ Nh (since D2.card = 4 and (D2 ∩ Nh).card <= Nh.card = 3)!
    have he_ex : (D2 \ Nh).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have hsub : D2 ⊆ Nh := sdiff_eq_empty_iff_subset.mp hemp
      have := card_le_card hsub; omega
    obtain ⟨e, he_sd⟩ := he_ex
    have heD2 : e ∈ D2 := (mem_sdiff.mp he_sd).1
    have he_nNh : e ∉ Nh := (mem_sdiff.mp he_sd).2
    have heV : e ∈ Vout := (mem_filter.mp heD2).1
    have he_act : e ∈ act := hact_part.1 ▸ mem_union_right _ heD2
    have he_nh : e ≠ h := fun heq => (mem_sdiff.mp he_act).2 (heq ▸ hhH)
    -- e has 2 distinct neighbors in Vout \ {h, e} (in fact in act \ {e})!
    have he_d2 : (Out.filter fun t => e ∈ t).card = 2 := by rw [hd_Out_eq e heV]; exact (mem_filter.mp heD2).2
    obtain ⟨te1, te2, hte12, hte_eq⟩ := card_eq_two.mp he_d2
    have hte1_m := hte_eq ▸ mem_insert_self te1 {te2}
    have hte2_m := hte_eq ▸ mem_insert_of_mem (mem_singleton_self te2)
    have hte1Out : te1 ∈ Out := (mem_filter.mp hte1_m).1
    have hte2Out : te2 ∈ Out := (mem_filter.mp hte2_m).1
    have he_te1 : e ∈ te1 := (mem_filter.mp hte1_m).2
    have he_te2 : e ∈ te2 := (mem_filter.mp hte2_m).2
    have hother_e : ∀ t ∈ Out, e ∈ t → ∃ w ∈ act, w ≠ e ∧ w ∈ t := by
      intro t htOut het
      have h1 : ((t ∩ Vout).erase e).card = 1 := by rw [card_erase_of_mem (mem_inter.mpr ⟨het, heV⟩), ht_eq2 t htOut]
      obtain ⟨w, hw⟩ := card_eq_one.mp h1
      have hwer : w ∈ (t ∩ Vout).erase e := hw ▸ mem_singleton_self w
      have hwe : w ≠ e := (mem_erase.mp hwer).1
      have hwt : w ∈ t := (mem_inter.mp (mem_erase.mp hwer).2).1
      have hwV : w ∈ Vout := (mem_inter.mp (mem_erase.mp hwer).2).2
      have hwh : w ≠ h := fun heq => he_nNh (mem_filter.mpr ⟨he_act, t, htOut, heq ▸ hwt, het⟩)
      exact ⟨w, mem_sdiff.mpr ⟨hwV, fun hm => hwh (mem_singleton.mp (hh_eq ▸ hm))⟩, hwe, hwt⟩
    obtain ⟨w1, hw1act, hw1e, hw1_te1⟩ := hother_e te1 hte1Out he_te1
    obtain ⟨w2, hw2act, hw2e, hw2_te2⟩ := hother_e te2 hte2Out he_te2
    have hw12 : w1 ≠ w2 := by
      intro heq
      have hlin' := hlin te1 (mem_filter.mp (mem_sdiff.mp hte1Out).1).1 te2 (mem_filter.mp (mem_sdiff.mp hte2Out).1).1 hte12
      have hsub : ({e, w1} : Finset _) ⊆ te1 ∩ te2 :=
        insert_subset (mem_inter.mpr ⟨he_te1, he_te2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw1_te1, heq ▸ hw2_te2⟩))
      have hc := card_le_card hsub; rw [card_pair hw1e.symm] at hc; omega
    -- Show neither w1 nor w2 can lie in Nh!
    have hnot_Nh : ∀ w ∈ act, w ≠ e → (∃ t ∈ Out, e ∈ t ∧ w ∈ t) → w ∉ Nh := by
      intro w hwact hwe ⟨tw, htwOut, hetw, hwtw⟩ hwNh
      have hwV : w ∈ Vout := (mem_sdiff.mp hwact).1
      have hwh : w ≠ h := fun heq => (mem_sdiff.mp hwact).2 (heq ▸ hhH)
      obtain ⟨th, hthOut, hhth, hwth⟩ := (mem_filter.mp hwNh).2
      have htw_ne_th : tw ≠ th := fun heq => he_nNh (mem_filter.mpr ⟨he_act, th, hthOut, hhth, heq ▸ hetw⟩)
      by_cases hwD2 : w ∈ D2
      · -- By hD2_u2 part 4 for w: any t ∈ Out with e ∈ t and w ∉ t must have h ∈ t!
        -- Wait: e has TWO triples te1, te2, and at most ONE of them contains w (namely tw)!
        -- The OTHER triple of e does NOT contain w, so by hD2_u2 part 4 it MUST contain h, contradicting he_nNh!
        have hex_other : ∃ t' ∈ Out, e ∈ t' ∧ w ∉ t' := by
          by_cases h1 : tw = te1
          · refine ⟨te2, hte2Out, he_te2, fun hw2 => ?_⟩
            have hlin' := hlin te1 (mem_filter.mp (mem_sdiff.mp hte1Out).1).1 te2 (mem_filter.mp (mem_sdiff.mp hte2Out).1).1 hte12
            have hsub : ({e, w} : Finset _) ⊆ te1 ∩ te2 :=
              insert_subset (mem_inter.mpr ⟨he_te1, he_te2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h1 ▸ hwtw, hw2⟩))
            have hc := card_le_card hsub; rw [card_pair hwe.symm] at hc; omega
          · refine ⟨te1, hte1Out, he_te1, fun hw1 => ?_⟩
            have hlin' := hlin tw (mem_filter.mp (mem_sdiff.mp htwOut).1).1 te1 (mem_filter.mp (mem_sdiff.mp hte1Out).1).1 h1
            have hsub : ({e, w} : Finset _) ⊆ tw ∩ te1 :=
              insert_subset (mem_inter.mpr ⟨hetw, he_te1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwtw, hw1⟩))
            have hc := card_le_card hsub; rw [card_pair hwe.symm] at hc; omega
        obtain ⟨t', ht'Out, het', hwnt'⟩ := hex_other
        have hht' := (hD2_u2 w hwD2).2.2 h hhV ⟨th, hthOut, hwth, hhth⟩ (by rw [hd_Out_eq h hhV]; exact hdh3)
          e heV hwe.symm he_nh ⟨tw, htwOut, hwtw, hetw⟩ t' ht'Out het' hwnt'
        exact he_nNh (mem_filter.mpr ⟨he_act, t', ht'Out, hht', het'⟩)
      · -- w ∉ D2 -> w ∈ D01 -> w = c0 -> d3 w = 1, contradicting tw != th both containing w!
        have hwD01 : w ∈ D01 := (mem_union.mp (hact_part.1.symm ▸ hwact)).resolve_right hwD2
        have hwc0 : w = c0 := mem_singleton.mp (hc0_eq ▸ hwD01)
        have hsub : ({tw, th} : Finset _) ⊆ Out.filter fun x => w ∈ x :=
          insert_subset (mem_filter.mpr ⟨htwOut, hwtw⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hthOut, hwth⟩))
        have hc := card_le_card hsub
        rw [card_pair htw_ne_th, hd_Out_eq w hwV, hwc0, hdc0] at hc; omega
    have hw1_nNh : w1 ∉ Nh := hnot_Nh w1 hw1act hw1e ⟨te1, hte1Out, he_te1, hw1_te1⟩
    have hw2_nNh : w2 ∉ Nh := hnot_Nh w2 hw2act hw2e ⟨te2, hte2Out, he_te2, hw2_te2⟩
    -- Now {e, w1, w2} ⊆ act \ Nh, so 3 <= (act \ Nh).card = 5 - 3 = 2, contradiction!
    have hsub3 : ({e, w1, w2} : Finset (Fin 13)) ⊆ act \ Nh :=
      insert_subset (mem_sdiff.mpr ⟨he_act, he_nNh⟩)
        (insert_subset (mem_sdiff.mpr ⟨hw1act, hw1_nNh⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hw2act, hw2_nNh⟩)))
    have hNh_sub : Nh ⊆ act := filter_subset _ act
    have hcard_sd : (act \ Nh).card = 2 := by rw [card_sdiff_of_subset hNh_sub, hact5, hNh_c]
    have hcard3 : ({e, w1, w2} : Finset (Fin 13)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hw1e.symm, hw2e.symm]), card_pair hw12]
    have hc := card_le_card hsub3; omega



end E19H23Fano

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset E19BatchAEngine E19H1Infra E19H1Closers1 E19H23Fano
open scoped Classical

/-- H1: Fano K7 with |Out| = 5 and d3 <= 4 on Vout. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  12 ≤ L3.card → L3.card ≤ 13 →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  ∀ (K7 : Finset (Finset (Fin 13))),
  K7 ⊆ L3 → K7.card = 7 → (∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty) →
  (L3 \ K7).card = 5 →
  (∀ v ∈ Finset.univ \ K7.biUnion id, (L3.filter fun b => v ∈ b).card ≤ 4) →
  False

/-- H2: Fano K7 with |Out| = 6, d3 <= 4 on Vout, H.Nonempty, and |D0| <= 1. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  12 ≤ L3.card → L3.card ≤ 13 →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  ∀ (K7 : Finset (Finset (Fin 13))),
  K7 ⊆ L3 → K7.card = 7 → (∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty) →
  (L3 \ K7).card = 6 →
  (∀ v ∈ Finset.univ \ K7.biUnion id, (L3.filter fun b => v ∈ b).card ≤ 4) →
  ((Finset.univ \ K7.biUnion id).filter fun v => 3 ≤ (L3.filter fun b => v ∈ b).card).Nonempty →
  ((Finset.univ \ K7.biUnion id).filter fun v => (L3.filter fun b => v ∈ b).card = 0).card ≤ 1 →
  False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 L L3 hsize hlin hcov hb3 hMcore hge12 hle13 hd5 ⟨K7, hK7_sub, hK7_card, hK7_cliq⟩
  let VF := K7.biUnion id
  let Vout := Finset.univ \ VF
  let Out := L3 \ K7
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  by_cases hdeg5 : ∃ vstar : Fin 13, vstar ∉ VF ∧ d3 vstar = 5
  · obtain ⟨vstar, hvstar_out, hvstar_deg⟩ := hdeg5
    exact close_of_fano_deg5 L hsize hlin hcov hb3 hMcore hge12 hle13 hd5 K7 hK7_sub hK7_card hK7_cliq vstar hvstar_out hvstar_deg
  · push Not at hdeg5
    have hd4 : ∀ v ∈ Vout, d3 v ≤ 4 := fun v hv => by
      have h5 := hd5 v
      have hne := hdeg5 v (mem_sdiff.mp hv).2
      change d3 v ≤ 5 at h5
      omega
    have hOut_c : Out.card = L3.card - 7 := by
      dsimp only [Out]; rw [card_sdiff_of_subset hK7_sub, hK7_card]
    by_cases hOut5 : Out.card = 5
    · exact h1 L hsize hlin hcov hb3 hMcore hge12 hle13 hd5 K7 hK7_sub hK7_card hK7_cliq hOut5 hd4
    · have hOut6 : Out.card = 6 := by
        change 12 ≤ L3.card at hge12; change L3.card ≤ 13 at hle13; omega
      obtain ⟨hVF_c, hVF_deg3, hpair_cov⟩ :=
        fano_structure_of_clique7 L hsize hlin hb3 hd5 K7 hK7_sub hK7_card hK7_cliq
      obtain ⟨c3, S, hc3, hS_cov, hS_card, hS_3, hS_6, hs6_card, hv_cnt⟩ :=
        fano_hall7_coloring L hsize hlin hb3 hge12 hle13 hd5 K7 hK7_sub hK7_card hK7_cliq
      have hs6_6 : (Finset.univ.filter fun c : Fin 7 => (S c).card = 6).card = 6 := by
        rw [hs6_card]; exact hOut6
      have hn0_le2 := fano_n0_le2 L hlin hb3 K7 hK7_sub hVF_c hpair_cov (by change 5 ≤ Out.card; omega)
      by_cases hn0_2 : (Vout.filter fun v => d3 v = 0).card = 2
      · exact close_of_fano_out6_n0_2 L hsize hlin hcov hb3 hMcore K7 hK7_sub hVF_c hVF_deg3 hpair_cov
          hOut6 c3 hc3 S hS_cov hS_card hs6_6 hv_cnt hn0_2
      · have hn0_le1 : (Vout.filter fun v => d3 v = 0).card ≤ 1 := by
          change (Vout.filter fun v => d3 v = 0).card ≤ 2 at hn0_le2; omega
        by_cases hH : (Vout.filter fun v => 3 ≤ d3 v).Nonempty
        · exact h2 L hsize hlin hcov hb3 hMcore hge12 hle13 hd5 K7 hK7_sub hK7_card hK7_cliq hOut6 hd4 hH hn0_le1
        · have hH0 : ∀ v ∈ Vout, d3 v ≤ 2 := fun v hv => by
            by_contra hgt
            exact hH ⟨v, mem_filter.mpr ⟨hv, by omega⟩⟩
          exact close_of_fano_out6_H0 L hsize hlin hcov hb3 hMcore K7 hK7_sub hVF_c hVF_deg3 hpair_cov
            hOut6 c3 hc3 S hS_cov hS_card hS_3 hS_6 hs6_6 hH0

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
