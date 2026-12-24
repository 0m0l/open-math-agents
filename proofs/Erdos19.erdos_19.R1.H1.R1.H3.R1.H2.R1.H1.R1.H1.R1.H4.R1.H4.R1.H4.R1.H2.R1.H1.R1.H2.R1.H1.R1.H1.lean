import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
# Proof `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1` (Fano K7 with |Out| = 5 and d3 <= 4 on Vout)
-/

namespace E19H23Fano

open Finset E19BatchAEngine E19H1Infra E19H1Closers1
open scoped Classical

set_option maxHeartbeats 1200000 in
/-- Abstract `load <= 3` bound for `|Out| = 5` outside `deg = (1, 1, 2, 2, 2, 2)`. -/
lemma fano_out5_load_le3
    (Vout : Finset (Fin 13)) (Out : Finset (Finset (Fin 13)))
    (hVout_c : Vout.card = 6) (hOut5 : Out.card = 5)
    (ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card)
    (ht_le3 : ∀ t ∈ Out, (t ∩ Vout).card ≤ 3)
    (d3 : Fin 13 → ℕ)
    (hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u)
    (hd4 : ∀ v ∈ Vout, d3 v ≤ 4)
    (hsum_sub : ∀ H' ⊆ Vout, ∑ v ∈ H', d3 v ≤ 5 + H'.card * (H'.card - 1) / 2)
    (hsum_Vout_ge10 : 10 ≤ ∑ v ∈ Vout, d3 v)
    (H act D0 D1 D2 : Finset (Fin 13))
    (hH_def : H = Vout.filter fun v => 3 ≤ d3 v)
    (hact_def : act = Vout.filter fun v => d3 v ≤ 2)
    (hD0_def : D0 = Vout.filter fun v => d3 v = 0)
    (hD1_def : D1 = Vout.filter fun v => d3 v = 1)
    (hD2_def : D2 = Vout.filter fun v => d3 v = 2)
    (hnot112222 : ¬ (act.card = 6 ∧ D1.card = 2 ∧ D2.card = 4))
    (tOf : Fin 5 → Finset (Fin 13)) (htOf_Out : ∀ i, tOf i ∈ Out) (htOf_inj : Function.Injective tOf)
    (s : Fin 13) (hs_act : s ∈ act) (hs_min : ∀ v ∈ act, d3 s ≤ d3 v)
    (A6 A5 : Finset (Fin 13))
    (hA6_sub : A6 ⊆ act) (hA6_c : A6.card = min act.card 4)
    (hA5_sub : A5 ⊆ act) (hA5_c : A5.card = min act.card 5)
    (hs_A6 : s ∈ A6) (hs_A5 : s ∈ A5)
    (hD01_A6 : D0 ∪ D1 ⊆ A6) (hD01_A5 : D0 ∪ D1 ⊆ A5) (hcov_A56 : act ⊆ A6 ∪ A5)
    (rem : Fin 13 → ℕ)
    (hrem_def : ∀ v, rem v = if v ∈ act then 7 - 2 * d3 v - (if v = s then 1 else 0) - (if v ∈ A6 then 1 else 0) - (if v ∈ A5 then 1 else 0) else 0)
    (forbid : Fin 13 → Finset (Fin 5))
    (hforb_def : ∀ v ∈ Vout, forbid v = Finset.univ.filter fun i : Fin 5 => v ∈ tOf i)
    (Sch : Fin 13 → Finset (Fin 5))
    (hSch_c : ∀ v, (Sch v).card = rem v)
    (_hSch_disj : ∀ v, Disjoint (Sch v) (forbid v))
    (hcut : ∀ c_hi c_lo : Fin 5,
      (Finset.univ.filter fun i : Fin 13 => c_lo ∈ Sch i).card + 2 ≤
        (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card →
      ∃ R : Finset (Fin 5), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card - 1 ≤
          (Finset.univ.filter fun i : Fin 13 => c ∈ Sch i).card) ∧
        (∀ c ∈ R, ∀ i : Fin 13, c ∈ Sch i → ∀ c' ∉ R, c' ∈ Sch i ∨ c' ∈ forbid i)) :
    ∀ i : Fin 5, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card ≤ 3 := by
  let A_of : Fin 5 → Finset (Fin 13) := fun i => Finset.univ.filter fun v : Fin 13 => i ∈ Sch v
  let load : Fin 5 → ℕ := fun i => (A_of i).card
  have hH_act_part : H ∪ act = Vout ∧ Disjoint H act := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by rw [hH_def] at h1; rw [hact_def] at h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega⟩
    ext v; rw [hH_def, hact_def]; simp only [mem_union, mem_filter]; constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv; by_cases h3 : 3 ≤ d3 v; exact Or.inl ⟨hv, h3⟩; exact Or.inr ⟨hv, by omega⟩
  have hH_act_c : H.card + act.card = 6 := by
    have := card_union_of_disjoint hH_act_part.2; rw [hH_act_part.1, hVout_c] at this; omega
  have hact_sub_Vout : act ⊆ Vout := by rw [hact_def]; exact filter_subset _ _
  have hH_sub_Vout : H ⊆ Vout := by rw [hH_def]; exact filter_subset _ _
  have hD0_d : ∀ v ∈ D0, d3 v = 0 := fun v hv => by rw [hD0_def] at hv; exact (mem_filter.mp hv).2
  have hD1_d : ∀ v ∈ D1, d3 v = 1 := fun v hv => by rw [hD1_def] at hv; exact (mem_filter.mp hv).2
  have hD2_d : ∀ v ∈ D2, d3 v = 2 := fun v hv => by rw [hD2_def] at hv; exact (mem_filter.mp hv).2
  have hact_part : D0 ∪ D1 ∪ D2 = act ∧ Disjoint D0 D1 ∧ Disjoint (D0 ∪ D1) D2 := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by have := hD0_d v h1; have := hD1_d v h2; omega,
      Finset.disjoint_left.mpr fun v h1 h2 => by rcases mem_union.mp h1 with h0 | h1'; have := hD0_d v h0; have := hD2_d v h2; omega; have := hD1_d v h1'; have := hD2_d v h2; omega⟩
    ext v; rw [hD0_def, hD1_def, hD2_def, hact_def]; simp only [mem_union, mem_filter]; constructor
    · rintro ((⟨hv, h0⟩ | ⟨hv, h1⟩) | ⟨hv, h2⟩) <;> exact ⟨hv, by omega⟩
    · rintro ⟨hv, hd⟩; have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h0 | h1 | h2; exact Or.inl (Or.inl ⟨hv, h0⟩); exact Or.inl (Or.inr ⟨hv, h1⟩); exact Or.inr ⟨hv, h2⟩
  have hact_c_sum : D0.card + D1.card + D2.card = act.card := by
    have h1 := card_union_of_disjoint hact_part.2.2; rw [hact_part.1, card_union_of_disjoint hact_part.2.1] at h1; omega
  have hsum_act_d3 : ∑ v ∈ act, d3 v = D1.card + 2 * D2.card := by
    rw [← hact_part.1, sum_union hact_part.2.2, sum_union hact_part.2.1]
    have h0 : ∑ v ∈ D0, d3 v = 0 := sum_eq_zero hD0_d
    have h1 : ∑ v ∈ D1, d3 v = D1.card := by
      calc _ = ∑ _v ∈ D1, 1 := sum_congr rfl hD1_d
        _ = D1.card := by rw [sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ v ∈ D2, d3 v = 2 * D2.card := by
      calc _ = ∑ _v ∈ D2, 2 := sum_congr rfl hD2_d
        _ = 2 * D2.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hsum_Vout_split : ∑ v ∈ Vout, d3 v = ∑ v ∈ H, d3 v + ∑ v ∈ act, d3 v := by
    rw [← hH_act_part.1, sum_union hH_act_part.2]
  have hsum_rem_eq : ∑ v : Fin 13, rem v = 7 * act.card - 2 * (D1.card + 2 * D2.card) - 1 - A6.card - A5.card := by
    have hsub : ∑ v : Fin 13, rem v = ∑ v ∈ act, rem v :=
      (sum_subset (subset_univ act) fun v _ hv => by rw [hrem_def v, if_neg hv]).symm
    rw [hsub]
    have hpt : ∀ v ∈ act, rem v + (if v = s then 1 else 0) + (if v ∈ A6 then 1 else 0) + (if v ∈ A5 then 1 else 0) + 2 * d3 v = 7 := fun v hv => by
      have hd : d3 v ≤ 2 := by rw [hact_def] at hv; exact (mem_filter.mp hv).2
      rw [hrem_def v, if_pos hv]
      have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h0 | h1 | h2
      · rw [h0]; split_ifs <;> omega
      · rw [h1]; split_ifs <;> omega
      · rw [h2]; split_ifs <;> omega
    have htot : ∑ v ∈ act, (rem v + (if v = s then 1 else 0) + (if v ∈ A6 then 1 else 0) + (if v ∈ A5 then 1 else 0) + 2 * d3 v) = 7 * act.card := by
      calc _ = ∑ _v ∈ act, 7 := sum_congr rfl hpt
        _ = 7 * act.card := by rw [sum_const, smul_eq_mul, mul_comm]
    simp only [sum_add_distrib, ← mul_sum] at htot
    have hs1 : (∑ v ∈ act, if v = s then 1 else 0) = 1 := by
      rw [← card_filter]
      have heq : act.filter (· = s) = {s} := by
        ext v; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hs_act, h⟩⟩
      rw [heq, card_singleton]
    have hA6_1 : (∑ v ∈ act, if v ∈ A6 then 1 else 0) = A6.card := by
      rw [← card_filter]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA6_sub h
    have hA5_1 : (∑ v ∈ act, if v ∈ A5 then 1 else 0) = A5.card := by
      rw [← card_filter]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA5_sub h
    rw [hs1, hA6_1, hA5_1, hsum_act_d3] at htot; omega
  have hsum_load : ∑ i : Fin 5, load i = ∑ v : Fin 13, rem v := sum_load_eq_sum_need Sch rem hSch_c
  have hsumH_le : ∑ v ∈ H, d3 v ≤ 4 * H.card := by
    calc _ ≤ ∑ _v ∈ H, 4 := sum_le_sum fun v hv => hd4 v (hH_sub_Vout hv)
      _ = 4 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsumH_sub := hsum_sub H hH_sub_Vout
  have hsum_rem_le13 : ∑ v : Fin 13, rem v ≤ 13 := by
    have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
    rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; omega)
  have hforb_c : ∀ v ∈ Vout, (forbid v).card = d3 v := fun v hv => by
    rw [hforb_def v hv, ← hd_Out_eq v hv]
    have himg : (Finset.univ.filter fun i : Fin 5 => v ∈ tOf i).image tOf = Out.filter fun t => v ∈ t := by
      have himg_all : Finset.univ.image tOf = Out := eq_of_subset_of_card_le
        (fun x hx => by rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact htOf_Out i)
        (by rw [card_image_of_injective _ htOf_inj, card_univ, Fintype.card_fin, hOut5])
      ext t; simp only [mem_image, mem_filter, mem_univ, true_and]; constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨htOf_Out i, hi⟩
      · rintro ⟨htO, hvt⟩; rcases mem_image.mp (himg_all.symm ▸ htO) with ⟨i, _, rfl⟩; exact ⟨i, hvt, rfl⟩
    rw [← himg, card_image_of_injective _ htOf_inj]
  have hA_sub_act : ∀ c : Fin 5, A_of c ⊆ act := fun c v hv => by
    by_contra hna; have h0 : (Sch v).card = 0 := by rw [hSch_c v, hrem_def v, if_neg hna]
    have := card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩; omega
  -- Prove load i <= 3 by contradiction via hcut!
  obtain ⟨ord, hord⟩ := exists_antitone_perm 5 load
  suffices h0_le3 : load (ord 0) ≤ 3 by
    intro i; change load i ≤ 3; have := hord 0 (ord.symm i) (Fin.zero_le _); rw [Equiv.apply_symm_apply] at this; omega
  by_contra hgt3; push Not at hgt3
  have htot5 : load (ord 0) + load (ord 1) + load (ord 2) + load (ord 3) + load (ord 4) = ∑ v : Fin 13, rem v := by
    rw [← hsum_load, ← Equiv.sum_comp ord load, Fin.sum_univ_five]
  have h01 := hord 0 1 (by decide); have h12 := hord 1 2 (by decide); have h23 := hord 2 3 (by decide); have h34 := hord 3 4 (by decide)
  have hld4_le2 : load (ord 4) ≤ 2 := by omega
  obtain ⟨R, h0R, h4R, hR_ld, hR_cut⟩ := hcut (ord 0) (ord 4) (by change load (ord 4) + 2 ≤ load (ord 0); omega)
  have hR_ge3 : ∀ c ∈ R, 3 ≤ load c := fun c hc => by have := hR_ld c hc; change load (ord 0) - 1 ≤ load c at this; omega
  have hR_card_le4 : R.card ≤ 4 := by
    have hsub : R ⊆ Finset.univ.erase (ord 4) := fun c hc => mem_erase.mpr ⟨fun h' => h4R (h' ▸ hc), mem_univ c⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
  have hR_pos : 1 ≤ R.card := card_pos.mpr ⟨ord 0, h0R⟩
  have hsum_R : 4 + 3 * (R.card - 1) ≤ ∑ c ∈ R, load c := by
    rw [← add_sum_erase R load h0R]
    have hrest : 3 * (R.card - 1) ≤ ∑ c ∈ R.erase (ord 0), load c := by
      calc _ = ∑ _c ∈ R.erase (ord 0), 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem h0R, mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => hR_ge3 c (mem_of_mem_erase hc)
    omega
  have hsum_cR : ∑ c ∈ Finset.univ \ R, load c + ∑ c ∈ R, load c = ∑ v : Fin 13, rem v := by
    rw [← hsum_load, sum_sdiff (subset_univ R)]
  -- Basic covering bound from hcut on A_of (ord 0) and ord 4:
  have hA0_sub_4 : A_of (ord 0) ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ act) := fun v hv => by
    have hvS := (mem_filter.mp hv).2; have hvact := hA_sub_act (ord 0) hv
    rcases hR_cut (ord 0) h0R v hvS (ord 4) h4R with hS | hF
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hS⟩)
    · rw [hforb_def v (hact_sub_Vout hvact)] at hF
      exact mem_union_right _ (mem_inter.mpr ⟨(mem_filter.mp hF).2, hvact⟩)
  have hR_cases : R.card = 1 ∨ R.card = 2 ∨ R.card = 3 ∨ R.card = 4 := by omega
  rcases hR_cases with hR1 | hR2 | hR3 | hR4
  · -- R.card = 1: every v ∈ A_of (ord 0) has rem v + d3 v >= 5 -> v ∈ D0.erase s (card <= 1), contra 4 <= load (ord 0)!
    have hsub : A_of (ord 0) ⊆ D0.erase s := fun v hv => by
      have hvS := (mem_filter.mp hv).2; have hvact := hA_sub_act (ord 0) hv; have hvV := hact_sub_Vout hvact
      have hcov_c : Finset.univ \ R ⊆ Sch v ∪ forbid v := fun c hc => by
        rcases hR_cut (ord 0) h0R v hvS c (mem_sdiff.mp hc).2 with hS | hF; exact mem_union_left _ hS; exact mem_union_right _ hF
      have hcov5 : insert (ord 0) (Finset.univ \ R) ⊆ Sch v ∪ forbid v := insert_subset (mem_union_left _ hvS) hcov_c
      have hc5 := (card_le_card hcov5).trans (card_union_le _ _)
      rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 h0R), card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin,
        hR1, hSch_c v, hforb_c v hvV] at hc5
      have hd : d3 v ≤ 2 := by rw [hact_def] at hvact; exact (mem_filter.mp hvact).2
      rw [hrem_def v, if_pos hvact] at hc5
      have hne_d1 : d3 v ≠ 1 := fun h1 => by
        have hv01 : v ∈ D0 ∪ D1 := mem_union_right _ (hD1_def.symm ▸ mem_filter.mpr ⟨hvV, h1⟩)
        rw [h1, if_pos (hD01_A6 hv01), if_pos (hD01_A5 hv01)] at hc5; split_ifs at hc5 <;> omega
      have hne_d2 : d3 v ≠ 2 := fun h2 => by
        rw [h2] at hc5
        rcases mem_union.mp (hcov_A56 hvact) with h6 | h5
        · rw [if_pos h6] at hc5; split_ifs at hc5 <;> omega
        · rw [if_pos h5] at hc5; split_ifs at hc5 <;> omega
      have hd0 : d3 v = 0 := by omega
      have hvs : v ≠ s := fun h' => by rw [h', if_pos rfl, if_pos hs_A6, if_pos hs_A5] at hc5; rw [← h', hd0] at hc5; omega
      exact mem_erase.mpr ⟨hvs, hD0_def.symm ▸ mem_filter.mpr ⟨hvV, hd0⟩⟩
    have hD0_le2 : D0.card ≤ 2 := by
      have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
      rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_le hH_act_c; omega)
    have hc := card_le_card hsub
    have hle1 : (D0.erase s).card ≤ 1 := by
      by_cases hs0 : s ∈ D0; rw [card_erase_of_mem hs0]; omega
      -- If D0 nonempty then d3 s = 0 -> s ∈ D0!
      have hemp : D0 = ∅ := by
        by_contra hne; obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hne
        have := hs_min u (hact_part.1 ▸ mem_union_left _ (mem_union_left _ hu)); rw [hD0_d u hu] at this
        exact hs0 (hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩)
      rw [hemp, erase_empty, card_empty]; omega
    change load (ord 0) ≤ (D0.erase s).card at hc; omega
  · -- R.card = 2: every v ∈ A_of (ord 0) has Finset.univ \ R ⊆ Sch v ∪ forbid v (size 3) AND rem v + d3 v >= 4!
    have hA0_ge4 : ∀ v ∈ A_of (ord 0), 4 ≤ rem v + d3 v := fun v hv => by
      have hvS := (mem_filter.mp hv).2; have hvact := hA_sub_act (ord 0) hv; have hvV := hact_sub_Vout hvact
      have hcov_c : Finset.univ \ R ⊆ Sch v ∪ forbid v := fun c hc => by
        rcases hR_cut (ord 0) h0R v hvS c (mem_sdiff.mp hc).2 with hS | hF; exact mem_union_left _ hS; exact mem_union_right _ hF
      have hcov4 : insert (ord 0) (Finset.univ \ R) ⊆ Sch v ∪ forbid v := insert_subset (mem_union_left _ hvS) hcov_c
      have hc4 := (card_le_card hcov4).trans (card_union_le _ _)
      rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 h0R), card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin,
        hR2, hSch_c v, hforb_c v hvV] at hc4
      omega
    -- Also double-counting (Finset.univ \ R) over A_of (ord 0): 3 * load (ord 0) <= sum_{c ∉ R} load c + sum_{v ∈ A_of (ord 0)} d3 v!
    have hdbl : 3 * load (ord 0) ≤ (∑ c ∈ Finset.univ \ R, load c) + ∑ v ∈ A_of (ord 0), d3 v := by
      have hpt : ∀ v ∈ A_of (ord 0), 3 ≤ (Sch v ∩ (Finset.univ \ R)).card + d3 v := fun v hv => by
        have hvS := (mem_filter.mp hv).2; have hvV := hact_sub_Vout (hA_sub_act (ord 0) hv)
        have hsub : Finset.univ \ R ⊆ (Sch v ∩ (Finset.univ \ R)) ∪ forbid v := fun c hc => by
          rcases hR_cut (ord 0) h0R v hvS c (mem_sdiff.mp hc).2 with hS | hF
          exact mem_union_left _ (mem_inter.mpr ⟨hS, hc⟩); exact mem_union_right _ hF
        have hc := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR2, hforb_c v hvV] at hc; exact hc
      have hsum1 : 3 * load (ord 0) ≤ ∑ v ∈ A_of (ord 0), (Sch v ∩ (Finset.univ \ R)).card + ∑ v ∈ A_of (ord 0), d3 v := by
        rw [← sum_add_distrib]
        calc 3 * load (ord 0) = ∑ _v ∈ A_of (ord 0), 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum hpt
      have hsum2 : ∑ v ∈ A_of (ord 0), (Sch v ∩ (Finset.univ \ R)).card ≤ ∑ c ∈ Finset.univ \ R, load c := by
        have hle := sum_le_sum_of_subset (f := fun v => (Sch v ∩ (Finset.univ \ R)).card) (subset_univ (A_of (ord 0)))
        rw [← sum_load_over_sub Sch (Finset.univ \ R)] at hle; exact hle
      omega
    -- Every v ∈ A_of (ord 0) avoids D2 ∩ (A6 ∩ A5) and avoids s if d3 s >= 1!
    have hA0_nD2_56 : ∀ v ∈ A_of (ord 0), v ∈ D2 → v ∉ A6 ∩ A5 := fun v hv hv2 hv56 => by
      have h4 := hA0_ge4 v hv; have hvact := hA_sub_act (ord 0) hv
      rw [hrem_def v, if_pos hvact, if_pos (mem_inter.mp hv56).1, if_pos (mem_inter.mp hv56).2, hD2_d v hv2] at h4
      split_ifs at h4 <;> omega
    have hA0_ns_pos : 1 ≤ d3 s → s ∉ A_of (ord 0) := fun hs1 hs0 => by
      have h4 := hA0_ge4 s hs0
      rw [hrem_def s, if_pos hs_act, if_pos rfl, if_pos hs_A6, if_pos hs_A5] at h4
      have : d3 s ≤ 2 := by rw [hact_def] at hs_act; exact (mem_filter.mp hs_act).2
      omega
    have hsum_cR_le6 : ∑ c ∈ Finset.univ \ R, load c ≤ 6 := by rw [hR2] at hsum_R; omega
    -- Now split on act.card <= 4, act.card = 5, act.card = 6!
    by_cases hact4 : act.card ≤ 4
    · have hA56 : A6 ∩ A5 = act := by
        have h6 : A6 = act := eq_of_subset_of_card_le hA6_sub (by rw [hA6_c]; omega)
        have h5 : A5 = act := eq_of_subset_of_card_le hA5_sub (by rw [hA5_c]; omega)
        rw [h6, h5, inter_self]
      have hD2_disj : Disjoint (A_of (ord 0)) D2 := Finset.disjoint_left.mpr fun v hv hv2 =>
        hA0_nD2_56 v hv hv2 (hA56.symm ▸ hA_sub_act (ord 0) hv)
      have hsub : A_of (ord 0) ⊆ D0 ∪ D1 := fun v hv =>
        (mem_union.mp (hact_part.1.symm ▸ hA_sub_act (ord 0) hv)).resolve_right (Finset.disjoint_left.mp hD2_disj hv)
      have hsum_d3 : ∑ v ∈ A_of (ord 0), d3 v ≤ 4 := by
        calc _ ≤ ∑ _v ∈ A_of (ord 0), 1 := sum_le_sum fun v hv => by
              rcases mem_union.mp (hsub hv) with h0 | h1; rw [hD0_d v h0]; omega; rw [hD1_d v h1]
          _ = load (ord 0) := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ 4 := by have := card_le_card (hA_sub_act (ord 0)); change load (ord 0) ≤ act.card at this; omega
      omega
    · by_cases hact5 : act.card = 5
      · have hA5_eq : A5 = act := eq_of_subset_of_card_le hA5_sub (by rw [hA5_c, hact5]; decide)
        have hA6_4 : A6.card = 4 := by rw [hA6_c, hact5]; decide
        have hA56 : A6 ∩ A5 = A6 := inter_eq_left.mpr (hA5_eq ▸ hA6_sub)
        have hD2_n6 : (D2 \ A6).card ≤ 1 := by
          have hsub : D2 \ A6 ⊆ act \ A6 := sdiff_subset_sdiff (fun v hv => hact_part.1 ▸ mem_union_right _ hv) Subset.rfl
          exact (card_le_card hsub).trans (by rw [card_sdiff_of_subset hA6_sub, hact5, hA6_4])
        have hsubA : A_of (ord 0) ⊆ (D0 ∪ D1) ∪ (D2 \ A6) := fun v hv => by
          rcases mem_union.mp (hact_part.1.symm ▸ hA_sub_act (ord 0) hv) with h01 | h2
          · exact mem_union_left _ h01
          · exact mem_union_right _ (mem_sdiff.mpr ⟨h2, fun h6 => hA0_nD2_56 v hv h2 (hA56.symm ▸ h6)⟩)
        have hsum_d3_le : ∑ v ∈ A_of (ord 0), d3 v ≤ D1.card + 2 * (D2 \ A6).card := by
          have hle1 := sum_le_sum_of_subset (f := d3) hsubA
          have hdj : Disjoint (D0 ∪ D1) (D2 \ A6) := hact_part.2.2.mono Subset.rfl sdiff_subset
          rw [sum_union hdj, sum_union hact_part.2.1, sum_eq_zero hD0_d, zero_add] at hle1
          have h1 : ∑ v ∈ D1, d3 v = D1.card := by
            calc _ = ∑ _v ∈ D1, 1 := sum_congr rfl hD1_d
              _ = D1.card := by rw [sum_const, smul_eq_mul, mul_one]
          have h2 : ∑ v ∈ D2 \ A6, d3 v = 2 * (D2 \ A6).card := by
            calc _ = ∑ _v ∈ D2 \ A6, 2 := sum_congr rfl fun v hv => hD2_d v (mem_sdiff.mp hv).1
              _ = 2 * (D2 \ A6).card := by rw [sum_const, smul_eq_mul, mul_comm]
          omega
        have hH1 : H.card = 1 := by omega
        rw [hH1] at hsumH_le
        -- Wait: if D1.card <= 3 then sum_d3_le <= 3 + 2 = 5 -> 3 * 4 <= 6 + 5 = 11, contra!
        -- If D1.card >= 4 then D0.card = 0, s ∈ D1 -> s ∉ A_of (ord 0) -> A_of (ord 0) ⊆ (D1.erase s) ∪ (D2 \ A6) -> sum_d3 <= 3 + 2 = 5!
        by_cases hD1_le3 : D1.card ≤ 3
        · omega
        · have hD0_0 : D0.card = 0 := by omega
          have hs_d1 : 1 ≤ d3 s := by
            by_contra h0; have : s ∈ D0 := hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩
            have := card_pos.mpr ⟨s, this⟩; omega
          have hns := hA0_ns_pos hs_d1
          have hsubA' : A_of (ord 0) ⊆ (D1.erase s) ∪ (D2 \ A6) := fun v hv => by
            rcases mem_union.mp (hsubA hv) with h01 | h2
            · rcases mem_union.mp h01 with h0 | h1
              · have := card_pos.mpr ⟨v, h0⟩; omega
              · exact mem_union_left _ (mem_erase.mpr ⟨fun h' => hns (h' ▸ hv), h1⟩)
            · exact mem_union_right _ h2
          have hsD1 : s ∈ D1 := by
            have := hs_min; have hd2 : d3 s ≤ 2 := by rw [hact_def] at hs_act; exact (mem_filter.mp hs_act).2
            have : D1.Nonempty := card_pos.mp (by omega)
            obtain ⟨u, hu⟩ := this; have := hs_min u (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hu)); rw [hD1_d u hu] at this
            exact hD1_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩
          have hD1_4 : D1.card = 4 := by omega
          have hsum_d3' : ∑ v ∈ A_of (ord 0), d3 v ≤ 5 := by
            have hle1 := sum_le_sum_of_subset (f := d3) hsubA'
            have hdj : Disjoint (D1.erase s) (D2 \ A6) := Finset.disjoint_left.mpr fun v h1 h2 =>
              Finset.disjoint_left.mp hact_part.2.2 (mem_union_right _ (mem_of_mem_erase h1)) (mem_sdiff.mp h2).1
            rw [sum_union hdj] at hle1
            have h1 : ∑ v ∈ D1.erase s, d3 v = 3 := by
              calc _ = ∑ _v ∈ D1.erase s, 1 := sum_congr rfl fun v hv => hD1_d v (mem_of_mem_erase hv)
                _ = 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hsD1, hD1_4]
            have h2 : ∑ v ∈ D2 \ A6, d3 v ≤ 2 := by
              calc _ = ∑ _v ∈ D2 \ A6, 2 := sum_congr rfl fun v hv => hD2_d v (mem_sdiff.mp hv).1
                _ ≤ 2 := by rw [sum_const, smul_eq_mul]; omega
            omega
          omega
      · -- act.card = 6 (H = ∅): sum rem <= 12 -> sum_{c ∉ R} load c <= 5!
        have hact6 : act.card = 6 := by omega
        have hH0 : H.card = 0 := by omega
        rw [hH0] at hsumH_le
        have hA6_4 : A6.card = 4 := by rw [hA6_c, hact6]; decide
        have hA5_5 : A5.card = 5 := by rw [hA5_c, hact6]; decide
        have hsum_rem_le12 : ∑ v : Fin 13, rem v ≤ 12 := by omega
        have hsum_cR_le5 : ∑ c ∈ Finset.univ \ R, load c ≤ 5 := by rw [hR2] at hsum_R; omega
        have hA56_c3 : (A6 ∩ A5).card = 3 := by
          have hun : A6 ∪ A5 = act := eq_of_subset_of_card_le (union_subset hA6_sub hA5_sub) (card_le_card hcov_A56)
          have := card_union_add_card_inter A6 A5; rw [hun, hact6, hA6_4, hA5_5] at this; omega
        have hD01_le2 : D0.card + D1.card ≤ 2 := by omega
        have hnot_02 : ¬ (D0.card = 0 ∧ D1.card = 2) := fun ⟨h0, h1⟩ => hnot112222 ⟨hact6, h1, by omega⟩
        have hD01_le1 : D0.card + D1.card ≤ 1 := by omega
        -- At most 1 vertex in D0 ∪ D1, and at least 2 vertices in D2 ∩ (A6 ∩ A5) (avoided by A_of (ord 0))!
        by_cases hD0_1 : D0.card = 1
        · -- (0, 2, 2, 2, 2, 2): D1 = 0, s ∈ D0, D2 ∩ (A6 ∩ A5) has size 2 -> A_of (ord 0) ⊆ {s} ∪ (D2 \ (A6 ∩ A5)) (size 4), sum_d3 <= 6 -> 12 <= 5 + 6 = 11!
          have hD1_0 : D1.card = 0 := by omega
          have hsum_d3 : ∑ v ∈ A_of (ord 0), d3 v ≤ 6 := by
            by_cases hsA : s ∈ A_of (ord 0)
            · have hs0 : d3 s = 0 := by
                obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < D0.card)
                have := hs_min u (hact_part.1 ▸ mem_union_left _ (mem_union_left _ hu)); rw [hD0_d u hu] at this; omega
              have hsub_er : (A_of (ord 0)).erase s ⊆ act \ (A6 ∩ A5) := fun v hv => by
                have hvA := (mem_erase.mp hv).2; have hvact := hA_sub_act (ord 0) hvA
                have hv2 : v ∈ D2 := by
                  rcases mem_union.mp (hact_part.1.symm ▸ hvact) with h01 | h2
                  · rcases mem_union.mp h01 with h0 | h1
                    · have hsD0 : s ∈ D0 := hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, hs0⟩
                      exact absurd (card_le_one.mp (le_of_eq hD0_1) v h0 s hsD0) (mem_erase.mp hv).1
                    · have := card_pos.mpr ⟨v, h1⟩; omega
                  · exact h2
                exact mem_sdiff.mpr ⟨hvact, hA0_nD2_56 v hvA hv2⟩
              rw [← add_sum_erase (A_of (ord 0)) d3 hsA, hs0, zero_add]
              calc _ ≤ ∑ _v ∈ (A_of (ord 0)).erase s, 2 := sum_le_sum fun v hv => by
                        have := hA_sub_act (ord 0) (mem_of_mem_erase hv); rw [hact_def] at this; exact (mem_filter.mp this).2
                _ ≤ 6 := by
                  have hc := (card_le_card hsub_er).trans (by rw [card_sdiff_of_subset (inter_subset_left.trans hA6_sub), hact6, hA56_c3])
                  rw [sum_const, smul_eq_mul]; omega
            · have hsub_all : A_of (ord 0) ⊆ act \ (A6 ∩ A5) := fun v hv => by
                have hvact := hA_sub_act (ord 0) hv
                have hv2 : v ∈ D2 := by
                  rcases mem_union.mp (hact_part.1.symm ▸ hvact) with h01 | h2
                  · rcases mem_union.mp h01 with h0 | h1
                    · have hs0 : d3 s = 0 := by have := hs_min v hvact; rw [hD0_d v h0] at this; omega
                      have hsD0 : s ∈ D0 := hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, hs0⟩
                      exact absurd (card_le_one.mp (le_of_eq hD0_1) v h0 s hsD0 ▸ hv) hsA
                    · have := card_pos.mpr ⟨v, h1⟩; omega
                  · exact h2
                exact mem_sdiff.mpr ⟨hvact, hA0_nD2_56 v hv hv2⟩
              have hc := (card_le_card hsub_all).trans (by rw [card_sdiff_of_subset (inter_subset_left.trans hA6_sub), hact6, hA56_c3])
              change load (ord 0) ≤ 3 at hc; omega
          omega
        · -- D0.card = 0 -> 1 <= d3 s -> s ∉ A_of (ord 0), AND D2 ∩ (A6 ∩ A5) avoided -> A_of (ord 0) ⊆ act \ (A6 ∩ A5) (size 3) -> contra 4 <= load (ord 0)!
          have hD0_0 : D0.card = 0 := by omega
          have hs_ge1 : 1 ≤ d3 s := by
            by_contra h0; have := card_pos.mpr ⟨s, hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩⟩; omega
          have hns := hA0_ns_pos hs_ge1
          have hsub_all : A_of (ord 0) ⊆ act \ (A6 ∩ A5) := fun v hv => by
            have hvact := hA_sub_act (ord 0) hv
            refine mem_sdiff.mpr ⟨hvact, fun hv56 => ?_⟩
            rcases mem_union.mp (hact_part.1.symm ▸ hvact) with h01 | h2
            · rcases mem_union.mp h01 with h0 | h1
              · have := card_pos.mpr ⟨v, h0⟩; omega
              · have hsD1 : s ∈ D1 := by
                  have := hs_min v hvact; rw [hD1_d v h1] at this
                  exact hD1_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩
                have hD1_1 : D1.card = 1 := by
                  have hge1 : 1 ≤ D1.card := card_pos.mpr ⟨s, hsD1⟩
                  have hle2 : D1.card ≤ 2 := by omega
                  by_contra hne
                  exact hnot112222 ⟨hact6, by omega, by omega⟩
                exact hns (card_le_one.mp (le_of_eq hD1_1) v h1 s hsD1 ▸ hv)
            · exact hA0_nD2_56 v hv h2 hv56
          have hc := (card_le_card hsub_all).trans (by rw [card_sdiff_of_subset (inter_subset_left.trans hA6_sub), hact6, hA56_c3])
          change load (ord 0) ≤ 3 at hc; omega
  · -- R.card = 3: sum_R >= 10 -> sum_{c ∉ R} load c <= 3 -> load (ord 4) <= 1 -> A_of (ord 0) ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ act) forces |tOf (ord 4) ∩ Vout| = 3 -> sum_Vout >= 11 -> sum_rem <= 11!
    rw [hR3] at hsum_R
    have hsum_out : ∑ c ∈ Finset.univ \ R, load c ≤ 3 := by omega
    have hcR_c2 : (Finset.univ \ R).card = 2 := by rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR3]
    obtain ⟨c1, hc1⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, h4R⟩), hcR_c2]; decide : 0 < ((Finset.univ \ R).erase (ord 4)).card)
    have hsum2 : load (ord 4) + load c1 ≤ ∑ c ∈ Finset.univ \ R, load c := by
      rw [← add_sum_erase _ load (mem_sdiff.mpr ⟨mem_univ _, h4R⟩)]
      have := single_le_sum (f := load) (fun _ _ => Nat.zero_le _) hc1; omega
    have hld4_le1 : load (ord 4) ≤ 1 := by
      have hle : load (ord 4) ≤ load c1 := by
        have := hord (ord.symm c1) 4 (Fin.le_last _); rw [Equiv.apply_symm_apply] at this; exact this
      omega
    have hcov4 := (card_le_card hA0_sub_4).trans (card_union_le _ _)
    have ht4_le : (tOf (ord 4) ∩ act).card ≤ (tOf (ord 4) ∩ Vout).card := card_le_card (inter_subset_inter Subset.rfl hact_sub_Vout)
    have ht4_le3 := ht_le3 (tOf (ord 4)) (htOf_Out (ord 4))
    have ht4_eq3 : (tOf (ord 4) ∩ Vout).card = 3 := by change load (ord 0) ≤ load (ord 4) + (tOf (ord 4) ∩ act).card at hcov4; omega
    have hld4_eq1 : load (ord 4) = 1 := by change load (ord 0) ≤ load (ord 4) + (tOf (ord 4) ∩ act).card at hcov4; omega
    have hsum_Vout_ge11 : 11 ≤ ∑ v ∈ Vout, d3 v := by
      have himg_all : Finset.univ.image tOf = Out := eq_of_subset_of_card_le
        (fun x hx => by rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact htOf_Out i)
        (by rw [card_image_of_injective _ htOf_inj, card_univ, Fintype.card_fin, hOut5])
      have hsumO : ∑ t ∈ Out, (t ∩ Vout).card = ∑ v ∈ Vout, d3 v := by
        calc _ = ∑ t ∈ Out, ∑ v ∈ Vout, if v ∈ t then 1 else 0 := sum_congr rfl fun t _ => by
              rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
          _ = ∑ v ∈ Vout, ∑ t ∈ Out, if v ∈ t then 1 else 0 := sum_comm
          _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
      rw [← hsumO, ← add_sum_erase Out (fun t => (t ∩ Vout).card) (htOf_Out (ord 4)), ht4_eq3]
      have hrest : 8 ≤ ∑ t ∈ Out.erase (tOf (ord 4)), (t ∩ Vout).card := by
        calc 8 = ∑ _t ∈ Out.erase (tOf (ord 4)), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (htOf_Out (ord 4)), hOut5]
          _ ≤ _ := sum_le_sum fun t ht => ht_ge2 t (mem_of_mem_erase ht)
      omega
    have hsum_rem_le11 : ∑ v : Fin 13, rem v ≤ 11 := by
      have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
      rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; omega)
    have hldc1 : 1 ≤ load c1 := by
      have := hord (ord.symm c1) 4 (Fin.le_last _); rw [Equiv.apply_symm_apply] at this; omega
    omega
  · -- R.card = 4: sum_R >= 13 -> load (ord 4) = 0 -> load (ord 0) <= |tOf (ord 4) ∩ act| <= 3, contra!
    rw [hR4] at hsum_R
    have hld4_0 : load (ord 4) = 0 := by
      have hle := single_le_sum (f := load) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ (ord 4), h4R⟩); omega
    have hcov4 := (card_le_card hA0_sub_4).trans (card_union_le _ _)
    have ht4_le : (tOf (ord 4) ∩ act).card ≤ 3 := (card_le_card (inter_subset_inter Subset.rfl hact_sub_Vout)).trans (ht_le3 (tOf (ord 4)) (htOf_Out (ord 4)))
    change load (ord 0) ≤ load (ord 4) + (tOf (ord 4) ∩ act).card at hcov4; omega




set_option maxHeartbeats 1200000 in
/-- Close `|Out| = 5` when `deg_Vout = (1, 1, 2, 2, 2, 2)` (3 graphs: `C_4+K_2`, `K_3+P_3`, `P_6`). -/
lemma fano_out5_112222 (L : Finset (Finset (Fin 13)))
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
    (hOut5 : ((L.filter fun b => 3 ≤ b.card) \ K7).card = 5)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    (hS_card : ∀ c : Fin 7, (S c).card = 3 ∨ (S c).card = 6)
    (hS_3 : ∀ c : Fin 7, (S c).card = 3 → S c ⊆ K7.biUnion id)
    (hS_6 : ∀ c : Fin 7, (S c).card = 6 →
      ∃ t ∈ (L.filter fun b => 3 ≤ b.card) \ K7,
        S c \ K7.biUnion id = t \ K7.biUnion id ∧ (S c \ K7.biUnion id).card ≥ 2)
    (hs6_card : (Finset.univ.filter fun c : Fin 7 => (S c).card = 6).card = 5)
    (c_a c_b : Fin 7) (hcab : c_a ≠ c_b)
    (hca3 : (S c_a).card = 3) (hcb3 : (S c_b).card = 3)
    (hD1_2 : ((Finset.univ \ K7.biUnion id).filter fun v =>
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1).card = 2)
    (hD2_4 : ((Finset.univ \ K7.biUnion id).filter fun v =>
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 2).card = 4) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let VF := K7.biUnion id
  let Vout := Finset.univ \ VF
  let Out := L3 \ K7
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let D1 := Vout.filter fun v => d3 v = 1
  let D2 := Vout.filter fun v => d3 v = 2
  have hVout_c : Vout.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hVF_c]
  have hVF_d3 : ∀ v ∈ VF, 3 ≤ d3 v := fun v hv => by
    have := card_le_card (filter_subset_filter (fun b => v ∈ b) hK7_sub)
    rw [hVF_deg3 v hv] at this; exact this
  have hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1 := fun t₁ h1 t₂ h2 hne =>
    hlin t₁ (mem_filter.mp (mem_sdiff.mp h1).1).1 t₂ (mem_filter.mp (mem_sdiff.mp h2).1).1 hne
  have ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card := fun t ht =>
    (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2).2
  have hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u := fun u hu => by
    congr 1; ext t; simp only [mem_filter, Out, mem_sdiff]
    exact ⟨fun ⟨⟨htL3, _⟩, hut⟩ => ⟨htL3, hut⟩,
           fun ⟨htL3, hut⟩ => ⟨⟨htL3, fun htK => (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨t, htK, hut⟩)⟩, hut⟩⟩
  have hD12_disj : Disjoint D1 D2 := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hD12_eq : D1 ∪ D2 = Vout := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    (by rw [card_union_of_disjoint hD12_disj, hVout_c]; change D1.card = 2 at hD1_2; change D2.card = 4 at hD2_4; omega)
  have hsum10 : ∑ v ∈ Vout, d3 v = 10 := by
    rw [← hD12_eq, sum_union hD12_disj]
    have h1 : ∑ v ∈ D1, d3 v = 2 := by
      calc _ = ∑ _v ∈ D1, 1 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = 2 := by rw [sum_const, smul_eq_mul, mul_one]; exact hD1_2
    have h2 : ∑ v ∈ D2, d3 v = 8 := by
      calc _ = ∑ _v ∈ D2, 2 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = 8 := by rw [sum_const, smul_eq_mul]; change D2.card = 4 at hD2_4; omega
    omega
  have ht_eq2 : ∀ t ∈ Out, (t ∩ Vout).card = 2 := by
    have hsumO : ∑ t ∈ Out, (t ∩ Vout).card = 10 := by
      calc _ = ∑ t ∈ Out, ∑ v ∈ Vout, if v ∈ t then 1 else 0 := sum_congr rfl fun t _ => by
            rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
        _ = ∑ v ∈ Vout, ∑ t ∈ Out, if v ∈ t then 1 else 0 := sum_comm
        _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
        _ = 10 := hsum10
    intro t ht; by_contra hne
    have hge3 : 3 ≤ (t ∩ Vout).card := by have := ht_ge2 t ht; omega
    have hsp := add_sum_erase Out (fun e => (e ∩ Vout).card) ht
    have hrest : 8 ≤ ∑ e ∈ Out.erase t, (e ∩ Vout).card := by
      calc 8 = ∑ _e ∈ Out.erase t, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem ht]; change Out.card = 5 at hOut5; omega
        _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase he)
    omega
  -- Bijection Out -> s6 via c3!
  have hbij := fano_s6_bij_out L hlin hb3 K7 hK7_sub hpair_cov c3 hc3 S hS_cov hS_card hS_3 hS_6 (by rw [hs6_card, hOut5])
  have hc_of_Out : ∀ t : Finset (Fin 13), ∀ ht : t ∈ Out,
      (S (c3 ⟨t, (mem_sdiff.mp ht).1⟩)).card = 6 ∧
      t ⊆ S (c3 ⟨t, (mem_sdiff.mp ht).1⟩) ∧
      S (c3 ⟨t, (mem_sdiff.mp ht).1⟩) ∩ Vout = t ∩ Vout := fun t ht => by
    have h1 := hbij.1 ⟨t, (mem_sdiff.mp ht).1⟩ ht
    refine ⟨h1.1, hS_cov ⟨t, (mem_sdiff.mp ht).1⟩, ?_⟩
    ext z; simp only [Vout, mem_inter, mem_sdiff, mem_univ, true_and]
    have hz := Finset.ext_iff.mp h1.2 z; simp only [mem_sdiff] at hz; exact hz
  have hc_inj_Out : ∀ t1 : Finset (Fin 13), ∀ h1 : t1 ∈ Out, ∀ t2 : Finset (Fin 13), ∀ h2 : t2 ∈ Out,
      c3 ⟨t1, (mem_sdiff.mp h1).1⟩ = c3 ⟨t2, (mem_sdiff.mp h2).1⟩ → t1 = t2 := fun t1 h1 t2 h2 heq => by
    by_contra hne
    have hdiff1 := (hbij.1 ⟨t1, (mem_sdiff.mp h1).1⟩ h1).2
    have hdiff2 := (hbij.1 ⟨t2, (mem_sdiff.mp h2).1⟩ h2).2
    rw [heq] at hdiff1
    have hsub : t1 ∩ Vout ⊆ t1 ∩ t2 := fun z hz => by
      have hz1 : z ∈ t1 \ VF := mem_sdiff.mpr ⟨(mem_inter.mp hz).1, (mem_sdiff.mp (mem_inter.mp hz).2).2⟩
      have hz2 : z ∈ t2 \ VF := hdiff2.symm ▸ (hdiff1 ▸ hz1)
      exact mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_sdiff.mp hz2).1⟩
    have := (card_le_card hsub).trans (hlin_Out t1 h1 t2 h2 hne)
    rw [ht_eq2 t1 h1] at this; omega
  have hc_ne_ab : ∀ t : Finset (Fin 13), ∀ ht : t ∈ Out,
      c3 ⟨t, (mem_sdiff.mp ht).1⟩ ≠ c_a ∧ c3 ⟨t, (mem_sdiff.mp ht).1⟩ ≠ c_b := fun t ht => by
    have h6 := (hc_of_Out t ht).1
    exact ⟨fun h => by rw [h, hca3] at h6; omega, fun h => by rw [h, hcb3] at h6; omega⟩
  -- Helper: availability lower bound on any Out color c3 ⟨t, _⟩ and on c_a, c_b!
  have hav_out : ∀ v ∈ Vout, ∀ t : Finset (Fin 13), ∀ ht : t ∈ Out, v ∉ t →
      6 - 2 * d3 v + (((Out.filter fun e => v ∈ e).biUnion fun e => e.erase v) ∩ t).card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (c3 ⟨t, (mem_sdiff.mp ht).1⟩))).card := fun v hv t ht hvnt => by
    have hvnS : v ∉ S (c3 ⟨t, (mem_sdiff.mp ht).1⟩) := fun hS =>
      hvnt (mem_inter.mp ((hc_of_Out t ht).2.2 ▸ mem_inter.mpr ⟨hS, hv⟩)).1
    have h1 := avail_exact_n4_zero L hsize hlin hcov hb3 (S (c3 ⟨t, (mem_sdiff.mp ht).1⟩)) v hvnS
    dsimp only at h1; rw [(hc_of_Out t ht).1] at h1
    have hsub : ((Out.filter fun e => v ∈ e).biUnion fun e => e.erase v) ∩ t ⊆
        ((L3.filter fun e => v ∈ e).biUnion fun e => e.erase v) ∩ S (c3 ⟨t, (mem_sdiff.mp ht).1⟩) :=
      inter_subset_inter (biUnion_subset_biUnion_of_subset_left _ (filter_subset_filter _ sdiff_subset)) (hc_of_Out t ht).2.1
    have hle := card_le_card hsub
    have hdv2 : d3 v ≤ 2 := by
      rcases mem_union.mp (hD12_eq.symm ▸ hv) with h1' | h2'
      · have := (mem_filter.mp h1').2; omega
      · have := (mem_filter.mp h2').2; omega
    change ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (c3 ⟨t, (mem_sdiff.mp ht).1⟩))).card + 6 =
      12 - 2 * d3 v + (((L3.filter fun e => v ∈ e).biUnion fun e => e.erase v) ∩ S (c3 ⟨t, (mem_sdiff.mp ht).1⟩)).card at h1
    omega
  have hav_sz3 : ∀ v ∈ Vout, ∀ c : Fin 7, (S c).card = 3 →
      9 - 2 * d3 v ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card := fun v hv c hc3' => by
    have hvnS : v ∉ S c := fun hS => (mem_sdiff.mp hv).2 (hS_3 c hc3' hS)
    have h1 := avail_exact_n4_zero L hsize hlin hcov hb3 (S c) v hvnS
    dsimp only at h1; rw [hc3'] at h1
    change ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card + 3 = 12 - 2 * d3 v + _ at h1
    omega
  -- Helper: adjacent vertex in Vout via Out!
  have hadj_in_N3 : ∀ v ∈ Vout, ∀ w : Fin 13, ∀ e ∈ Out, v ≠ w → v ∈ e → w ∈ e →
      w ∈ (Out.filter fun x => v ∈ x).biUnion fun x => x.erase v := fun _ _ w e he hne hve hwe =>
    mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hve⟩, mem_erase.mpr ⟨hne.symm, hwe⟩⟩
  -- Helper: for any edge e ∈ Out with x ∈ e ∩ Vout, the unique other vertex of e ∩ Vout!
  have hother : ∀ e ∈ Out, ∀ x ∈ Vout, x ∈ e → ∃ y ∈ Vout, y ≠ x ∧ e ∩ Vout = {x, y} := fun e he x hxV hxe => by
    have hc1 : ((e ∩ Vout).erase x).card = 1 := by rw [card_erase_of_mem (mem_inter.mpr ⟨hxe, hxV⟩), ht_eq2 e he]
    obtain ⟨y, hy⟩ := card_eq_one.mp hc1
    have hym : y ∈ (e ∩ Vout).erase x := hy ▸ mem_singleton_self y
    refine ⟨y, (mem_inter.mp (mem_erase.mp hym).2).2, (mem_erase.mp hym).1, ?_⟩
    ext z; simp only [mem_insert, mem_singleton]; constructor
    · intro hz; by_cases hzx : z = x; exact Or.inl hzx
      exact Or.inr (mem_singleton.mp (hy ▸ mem_erase.mpr ⟨hzx, hz⟩))
    · rintro (rfl | rfl); exact mem_inter.mpr ⟨hxe, hxV⟩; exact (mem_erase.mp hym).2
  -- Helper: two distinct Out edges containing the same vertex v have distinct other endpoints in Vout!
  have huniq_edge : ∀ x y : Fin 13, x ≠ y → ∀ e1 ∈ Out, ∀ e2 ∈ Out, x ∈ e1 → y ∈ e1 → x ∈ e2 → y ∈ e2 → e1 = e2 :=
    fun x y hxy e1 h1 e2 h2 hx1 hy1 hx2 hy2 => by
      by_contra hne
      have hsub : ({x, y} : Finset (Fin 13)) ⊆ e1 ∩ e2 :=
        insert_subset (mem_inter.mpr ⟨hx1, hx2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy1, hy2⟩))
      have := (card_le_card hsub).trans (hlin_Out e1 h1 e2 h2 hne)
      rw [card_pair hxy] at this; omega
  -- Helper to run close_of_explicit_k7_table6 once we have 6 distinct vertices v0..v5 and 5 distinct edges e0..e4!
  have hrun_table : ∀ (v0 v1 v2 v3 v4 v5 : Fin 13)
      (hv_nodup : [v0, v1, v2, v3, v4, v5].Nodup)
      (hv_V : v0 ∈ Vout ∧ v1 ∈ Vout ∧ v2 ∈ Vout ∧ v3 ∈ Vout ∧ v4 ∈ Vout ∧ v5 ∈ Vout)
      (hv_d : d3 v0 = 1 ∧ d3 v1 = 1 ∧ d3 v2 = 2 ∧ d3 v3 = 2 ∧ d3 v4 = 2 ∧ d3 v5 = 2)
      (e0 e1 e2 e3 e4 : Finset (Fin 13))
      (he_Out : e0 ∈ Out ∧ e1 ∈ Out ∧ e2 ∈ Out ∧ e3 ∈ Out ∧ e4 ∈ Out)
      (he_nodup : [e0, e1, e2, e3, e4].Nodup)
      (tab : Fin 7 → Fin 6 → Bool) (lb : Fin 7 → Fin 6 → ℕ)
      (hneed : ∀ i : Fin 6, (Finset.univ.filter fun t : Fin 7 => tab t i = true).card =
        match i.1 with | 0 => 4 | 1 => 5 | _ => 3)
      (hpast : ∀ t : Fin 7, ∀ i : Fin 6, tab t i = true →
        (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ tab t' i = true).card ≤ lb t i)
      (hcnt : ∀ t : Fin 7, ∀ b : Fin 7,
        ((Finset.univ.filter fun i : Fin 6 => tab t i = true).filter fun i =>
          lb t i - (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ tab t' i = true).card ≤ b.1).card ≤ b.1)
      (hlb5 : ∀ t : Fin 5, ∀ i : Fin 6, tab ⟨t.1, by omega⟩ i = true →
        let vi : Fin 13 := match i.1 with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | _ => v5
        let et : Finset (Fin 13) := match t.1 with | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | _ => e4
        vi ∉ et ∧ lb ⟨t.1, by omega⟩ i ≤ 6 - 2 * d3 vi + (((Out.filter fun e => vi ∈ e).biUnion fun e => e.erase vi) ∩ et).card)
      (hlb6 : ∀ i : Fin 6, (tab 5 i = true → lb 5 i ≤ 9 - 2 * (match i.1 with | 0 => 1 | 1 => 1 | _ => 2)) ∧
        (tab 6 i = true → lb 6 i ≤ 9 - 2 * (match i.1 with | 0 => 1 | 1 => 1 | _ => 2))), False := by
    intro v0 v1 v2 v3 v4 v5 hv_nodup hv_V hv_d e0 e1 e2 e3 e4 he_Out he_nodup tab lb hneed hpast hcnt hlb5 hlb6
    let vf : Fin 6 → Fin 13 := fun i => match i.1 with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | _ => v5
    have hvf_inj : Function.Injective vf := fin6_inj_of_nodup vf (by simpa [vf] using hv_nodup)
    have hvf_V : ∀ i : Fin 6, vf i ∈ Vout := fun i => by fin_cases i <;> simp [vf, hv_V]
    have hvf_d : ∀ i : Fin 6, d3 (vf i) = match i.1 with | 0 => 1 | 1 => 1 | _ => 2 := fun i => by
      fin_cases i <;> simp [vf, hv_d]
    have hvf_img : Finset.univ.image vf = Vout := eq_of_subset_of_card_le
      (fun x hx => by rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact hvf_V i)
      (by rw [card_image_of_injective _ hvf_inj, card_univ, Fintype.card_fin, hVout_c])
    have hother_d3 : ∀ x : Fin 13, (∀ i : Fin 6, x ≠ vf i) → 3 ≤ d3 x := fun x hx => by
      have hxF : x ∈ VF := by
        by_contra hnf
        have hxV : x ∈ Vout := mem_sdiff.mpr ⟨mem_univ x, hnf⟩
        rcases mem_image.mp (hvf_img.symm ▸ hxV) with ⟨i, _, hi⟩
        exact hx i hi.symm
      exact hVF_d3 x hxF
    let ef : Fin 5 → Finset (Fin 13) := fun t => match t.1 with | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | _ => e4
    have hef_Out : ∀ t : Fin 5, ef t ∈ Out := fun t => by fin_cases t <;> simp [ef, he_Out]
    have hef_inj : Function.Injective ef := fun i j hij => by
      have hget : ∀ k : Fin 5, ([e0, e1, e2, e3, e4] : List (Finset (Fin 13)))[k.1]'(by simp) = ef k := by
        intro k; fin_cases k <;> rfl
      have heq : ([e0, e1, e2, e3, e4] : List (Finset (Fin 13)))[i.1]'(by simp) =
          ([e0, e1, e2, e3, e4] : List (Finset (Fin 13)))[j.1]'(by simp) := by
        rw [hget i, hget j, hij]
      exact Fin.ext ((List.Nodup.getElem_inj_iff he_nodup).mp heq)
    let cols : Fin 7 → Fin 7 := fun t =>
      if h : t.1 < 5 then c3 ⟨ef ⟨t.1, h⟩, (mem_sdiff.mp (hef_Out ⟨t.1, h⟩)).1⟩
      else if t.1 = 5 then c_a else c_b
    have hcols_inj : Function.Injective cols := fun a b hab => by
      dsimp only [cols] at hab
      by_cases ha : a.1 < 5 <;> by_cases hb : b.1 < 5
      · rw [dif_pos ha, dif_pos hb] at hab
        have := hef_inj (hc_inj_Out _ (hef_Out ⟨a.1, ha⟩) _ (hef_Out ⟨b.1, hb⟩) hab)
        exact Fin.ext (show a.1 = b.1 from congrArg (fun x : Fin 5 => x.1) this)
      · rw [dif_pos ha, dif_neg hb] at hab
        split_ifs at hab
        · exact absurd hab (hc_ne_ab _ (hef_Out ⟨a.1, ha⟩)).1
        · exact absurd hab (hc_ne_ab _ (hef_Out ⟨a.1, ha⟩)).2
      · rw [dif_neg ha, dif_pos hb] at hab
        split_ifs at hab
        · exact absurd hab.symm (hc_ne_ab _ (hef_Out ⟨b.1, hb⟩)).1
        · exact absurd hab.symm (hc_ne_ab _ (hef_Out ⟨b.1, hb⟩)).2
      · rw [dif_neg ha, dif_neg hb] at hab
        split_ifs at hab with ha5 hb5 hb5'
        · exact Fin.ext (by omega)
        · exact absurd hab hcab
        · exact absurd hab hcab.symm
        · exact Fin.ext (by omega)
    refine close_of_explicit_k7_table6 L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj vf hvf_inj
      hother_d3 tab lb (fun i => ?_) (fun t i ht => ?_) hpast hcnt
    · rw [hneed i]; dsimp only; change _ = if d3 (vf i) ≤ 2 then 7 - 2 * d3 (vf i) - (if i = 0 then 1 else 0) else 0
      rw [hvf_d i]; fin_cases i <;> decide
    · by_cases ht5 : t.1 < 5
      · have hspec := hlb5 ⟨t.1, ht5⟩ i (by rcases t with ⟨tv, htv⟩; exact ht)
        have hcol_eq : cols t = c3 ⟨ef ⟨t.1, ht5⟩, (mem_sdiff.mp (hef_Out ⟨t.1, ht5⟩)).1⟩ := by
          dsimp only [cols]; exact dif_pos ht5
        have hflt : ((L.filter fun e => e.card = 2 ∧ vf i ∈ e).filter fun e => Disjoint e (S (cols t))) =
            ((L.filter fun e => e.card = 2 ∧ vf i ∈ e).filter fun e => Disjoint e (S (c3 ⟨ef ⟨t.1, ht5⟩, (mem_sdiff.mp (hef_Out ⟨t.1, ht5⟩)).1⟩))) := by
          ext e; simp only [mem_filter, hcol_eq]
        rw [hflt]
        have hlb_eq : lb ⟨t.1, by omega⟩ i = lb t i := by rcases t with ⟨tv, htv⟩; rfl
        rw [← hlb_eq]
        exact hspec.2.trans (hav_out (vf i) (hvf_V i) (ef ⟨t.1, ht5⟩) (hef_Out ⟨t.1, ht5⟩) hspec.1)
      · by_cases ht5' : t.1 = 5
        · have ht_eq : t = 5 := Fin.ext ht5'; subst ht_eq
          have hcol_eq : cols 5 = c_a := by dsimp only [cols]; rw [dif_neg (by decide), if_pos (by decide)]
          have hflt : ((L.filter fun e => e.card = 2 ∧ vf i ∈ e).filter fun e => Disjoint e (S (cols 5))) =
              ((L.filter fun e => e.card = 2 ∧ vf i ∈ e).filter fun e => Disjoint e (S c_a)) := by
            ext e; simp only [mem_filter, hcol_eq]
          rw [hflt]
          have h1 := (hlb6 i).1 ht; rw [← hvf_d i] at h1
          exact h1.trans (hav_sz3 (vf i) (hvf_V i) c_a hca3)
        · have ht_eq : t = 6 := Fin.ext (by omega); subst ht_eq
          have hcol_eq : cols 6 = c_b := by dsimp only [cols]; rw [dif_neg (by decide), if_neg (by decide)]
          have hflt : ((L.filter fun e => e.card = 2 ∧ vf i ∈ e).filter fun e => Disjoint e (S (cols 6))) =
              ((L.filter fun e => e.card = 2 ∧ vf i ∈ e).filter fun e => Disjoint e (S c_b)) := by
            ext e; simp only [mem_filter, hcol_eq]
          rw [hflt]
          have h1 := (hlb6 i).2 ht; rw [← hvf_d i] at h1
          exact h1.trans (hav_sz3 (vf i) (hvf_V i) c_b hcb3)
  -- Classify the 5-edge graph on Vout with D1 = {u0, u1} and D2 (size 4)!
  change D2.card = 4 at hD2_4
  obtain ⟨u0, u1, hu01, hD1_eq⟩ := card_eq_two.mp (show D1.card = 2 from hD1_2)
  have hu0D1 : u0 ∈ D1 := hD1_eq ▸ mem_insert_self u0 {u1}
  have hu1D1 : u1 ∈ D1 := hD1_eq ▸ mem_insert_of_mem (mem_singleton_self u1)
  have hu0V := (mem_filter.mp hu0D1).1; have hu0d := (mem_filter.mp hu0D1).2
  have hu1V := (mem_filter.mp hu1D1).1; have hu1d := (mem_filter.mp hu1D1).2
  have hD2_V : ∀ v ∈ D2, v ∈ Vout := fun v hv => (mem_filter.mp hv).1
  have hD2_d : ∀ v ∈ D2, d3 v = 2 := fun v hv => (mem_filter.mp hv).2
  obtain ⟨ea, hea_eq⟩ := card_eq_one.mp (by rw [hd_Out_eq u0 hu0V, hu0d] : (Out.filter fun t => u0 ∈ t).card = 1)
  have hea_m : ea ∈ Out.filter fun t => u0 ∈ t := hea_eq ▸ mem_singleton_self ea
  have hea_Out := (mem_filter.mp hea_m).1; have hu0_ea := (mem_filter.mp hea_m).2
  obtain ⟨nb0, hnb0V, hnb0_ne, hea_inter⟩ := hother ea hea_Out u0 hu0V hu0_ea
  have hnb0_ea : nb0 ∈ ea := (mem_inter.mp (hea_inter.symm ▸ mem_insert_of_mem (mem_singleton_self nb0))).1
  by_cases h01_adj : nb0 = u1
  · -- Case 1: C_4 + K_2! ea ∩ Vout = {u0, u1}, and Out.erase ea (4 edges) is a 2-regular graph on D2 (size 4) = C_4!
    rw [h01_adj] at hnb0_ea hea_inter
    let O4 := Out.erase ea
    have hO4_c : O4.card = 4 := by rw [card_erase_of_mem hea_Out, hOut5]
    have hO4_sub_D2 : ∀ e ∈ O4, e ∩ Vout ⊆ D2 := fun e he v hv => by
      have heOut := (mem_erase.mp he).2; have he_ne := (mem_erase.mp he).1
      have hvV := (mem_inter.mp hv).2; have hve := (mem_inter.mp hv).1
      have hvu0 : v ≠ u0 := fun h' => he_ne (mem_singleton.mp (hea_eq ▸ mem_filter.mpr ⟨heOut, h' ▸ hve⟩))
      have hvu1 : v ≠ u1 := fun h' => by
        have h1 : (Out.filter fun t => u1 ∈ t).card = 1 := by rw [hd_Out_eq u1 hu1V, hu1d]
        exact he_ne (card_le_one.mp (le_of_eq h1) e (mem_filter.mpr ⟨heOut, h' ▸ hve⟩) ea (mem_filter.mpr ⟨hea_Out, hnb0_ea⟩))
      exact (mem_union.mp (hD12_eq.symm ▸ hvV)).resolve_left fun hv1 => by
        rw [hD1_eq] at hv1; simp only [mem_insert, mem_singleton] at hv1; rcases hv1 with rfl | rfl; exact hvu0 rfl; exact hvu1 rfl
    have hO4_deg2 : ∀ v ∈ D2, (O4.filter fun e => v ∈ e).card = 2 := fun v hv => by
      have hvn_ea : v ∉ ea := fun hvea => by
        have hm := hea_inter ▸ mem_inter.mpr ⟨hvea, hD2_V v hv⟩
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl <;> exact Finset.disjoint_left.mp hD12_disj (by assumption) hv
      have heq : O4.filter (fun e => v ∈ e) = Out.filter fun e => v ∈ e := by
        ext e; simp only [O4, mem_filter, mem_erase]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h' => hvn_ea (h' ▸ h2), h1⟩, h2⟩⟩
      rw [heq, hd_Out_eq v (hD2_V v hv), hD2_d v hv]
    obtain ⟨v2, hv2D2⟩ := card_pos.mp (by omega : 0 < D2.card)
    obtain ⟨e23, e52, he23_52, hv2_edges⟩ := card_eq_two.mp (hO4_deg2 v2 hv2D2)
    have he23_m : e23 ∈ O4.filter fun e => v2 ∈ e := hv2_edges ▸ mem_insert_self _ _
    have he52_m : e52 ∈ O4.filter fun e => v2 ∈ e := hv2_edges ▸ mem_insert_of_mem (mem_singleton_self _)
    have he23_O4 := (mem_filter.mp he23_m).1; have hv2_23 := (mem_filter.mp he23_m).2
    have he52_O4 := (mem_filter.mp he52_m).1; have hv2_52 := (mem_filter.mp he52_m).2
    obtain ⟨v3, hv3V, hv32, he23_int⟩ := hother e23 (mem_of_mem_erase he23_O4) v2 (hD2_V v2 hv2D2) hv2_23
    obtain ⟨v5, hv5V, hv52, he52_int⟩ := hother e52 (mem_of_mem_erase he52_O4) v2 (hD2_V v2 hv2D2) hv2_52
    have hv3D2 : v3 ∈ D2 := hO4_sub_D2 e23 he23_O4 (he23_int.symm ▸ mem_insert_of_mem (mem_singleton_self v3))
    have hv5D2 : v5 ∈ D2 := hO4_sub_D2 e52 he52_O4 (he52_int.symm ▸ mem_insert_of_mem (mem_singleton_self v5))
    have hv3_23 : v3 ∈ e23 := (mem_inter.mp (he23_int.symm ▸ mem_insert_of_mem (mem_singleton_self v3))).1
    have hv5_52 : v5 ∈ e52 := (mem_inter.mp (he52_int.symm ▸ mem_insert_of_mem (mem_singleton_self v5))).1
    have hv35 : v3 ≠ v5 := fun h' => he23_52 (huniq_edge v2 v3 hv32.symm e23 (mem_of_mem_erase he23_O4) e52 (mem_of_mem_erase he52_O4) hv2_23 hv3_23 hv2_52 (h' ▸ hv5_52))
    have hv4_c1 : (D2 \ {v2, v3, v5}).card = 1 := by
      have hsub : ({v2, v3, v5} : Finset (Fin 13)) ⊆ D2 := insert_subset hv2D2 (insert_subset hv3D2 (singleton_subset_iff.mpr hv5D2))
      rw [card_sdiff_of_subset hsub, card_insert_of_notMem (by simp [hv32.symm, hv52.symm]), card_pair hv35, hD2_4]
    obtain ⟨v4, hv4_eq⟩ := card_eq_one.mp hv4_c1
    have hv4_m : v4 ∈ D2 \ {v2, v3, v5} := hv4_eq ▸ mem_singleton_self v4
    have hv4D2 := (mem_sdiff.mp hv4_m).1
    have hv4_ne : v4 ≠ v2 ∧ v4 ≠ v3 ∧ v4 ≠ v5 := by have := (mem_sdiff.mp hv4_m).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
    have hv4_23 : v4 ∉ e23 := fun h => by have := he23_int ▸ mem_inter.mpr ⟨h, hD2_V v4 hv4D2⟩; simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact hv4_ne.1 h'; exact hv4_ne.2.1 h'
    have hv4_52 : v4 ∉ e52 := fun h => by have := he52_int ▸ mem_inter.mpr ⟨h, hD2_V v4 hv4D2⟩; simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact hv4_ne.1 h'; exact hv4_ne.2.2 h'
    obtain ⟨e34, he34_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨he23_O4, hv3_23⟩), hO4_deg2 v3 hv3D2] : ((O4.filter fun e => v3 ∈ e).erase e23).card = 1)
    have he34_m : e34 ∈ (O4.filter fun e => v3 ∈ e).erase e23 := he34_eq ▸ mem_singleton_self e34
    have he34_ne23 := (mem_erase.mp he34_m).1; have he34_O4 := (mem_filter.mp (mem_erase.mp he34_m).2).1; have hv3_34 := (mem_filter.mp (mem_erase.mp he34_m).2).2
    have he34_ne52 : e34 ≠ e52 := fun h' => by
      have := he52_int ▸ mem_inter.mpr ⟨h' ▸ hv3_34, hv3V⟩; simp only [mem_insert, mem_singleton] at this
      rcases this with h'' | h''; exact hv32 h''; exact hv35 h''
    obtain ⟨e45, he45_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨he52_O4, hv5_52⟩), hO4_deg2 v5 hv5D2] : ((O4.filter fun e => v5 ∈ e).erase e52).card = 1)
    have he45_m : e45 ∈ (O4.filter fun e => v5 ∈ e).erase e52 := he45_eq ▸ mem_singleton_self e45
    have he45_ne52 := (mem_erase.mp he45_m).1; have he45_O4 := (mem_filter.mp (mem_erase.mp he45_m).2).1; have hv5_45 := (mem_filter.mp (mem_erase.mp he45_m).2).2
    have he45_ne23 : e45 ≠ e23 := fun h' => by
      have := he23_int ▸ mem_inter.mpr ⟨h' ▸ hv5_45, hv5V⟩; simp only [mem_insert, mem_singleton] at this
      rcases this with h'' | h''; exact hv52 h''; exact hv35.symm h''
    -- v4 has 2 edges in O4, avoiding e23 and e52, so {e34, e45} = O4.filter (v4 ∈ ·)!
    have hv4_in34 : v4 ∈ e34 ∧ v4 ∈ e45 ∧ e34 ≠ e45 := by
      have hsub : O4.filter (fun e => v4 ∈ e) ⊆ O4 \ {e23, e52} := fun e he =>
        mem_sdiff.mpr ⟨(mem_filter.mp he).1, by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h' => hv4_23 (h' ▸ (mem_filter.mp he).2), fun h' => hv4_52 (h' ▸ (mem_filter.mp he).2)⟩⟩
      have hc2 : (O4 \ {e23, e52}).card = 2 := by
        rw [card_sdiff_of_subset (insert_subset he23_O4 (singleton_subset_iff.mpr he52_O4)), card_pair he23_52, hO4_c]
      have hEq : O4.filter (fun e => v4 ∈ e) = O4 \ {e23, e52} := eq_of_subset_of_card_le hsub (by rw [hO4_deg2 v4 hv4D2, hc2])
      have h34_sd : e34 ∈ O4 \ {e23, e52} := mem_sdiff.mpr ⟨he34_O4, by simp [he34_ne23, he34_ne52]⟩
      have h45_sd : e45 ∈ O4 \ {e23, e52} := mem_sdiff.mpr ⟨he45_O4, by simp [he45_ne23, he45_ne52]⟩
      have h4_34 := (mem_filter.mp (hEq.symm ▸ h34_sd)).2
      have h4_45 := (mem_filter.mp (hEq.symm ▸ h45_sd)).2
      have hne3445 : e34 ≠ e45 := fun h' => by
        have hsub3 : ({v3, v4, v5} : Finset (Fin 13)) ⊆ e34 ∩ Vout :=
          insert_subset (mem_inter.mpr ⟨hv3_34, hv3V⟩) (insert_subset (mem_inter.mpr ⟨h4_34, hD2_V v4 hv4D2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨h' ▸ hv5_45, hv5V⟩)))
        have := card_le_card hsub3; rw [card_insert_of_notMem (by simp [hv4_ne.2.1.symm, hv35]), card_pair hv4_ne.2.2, ht_eq2 e34 (mem_of_mem_erase he34_O4)] at this; omega
      exact ⟨h4_34, h4_45, hne3445⟩
    have hv_ne_d1 : ∀ v ∈ D2, v ≠ u0 ∧ v ≠ u1 := fun v hv =>
      ⟨fun h' => Finset.disjoint_left.mp hD12_disj (h' ▸ hu0D1) hv, fun h' => Finset.disjoint_left.mp hD12_disj (h' ▸ hu1D1) hv⟩
    have hv_n_out : ∀ e ∈ Out, ∀ a b : Fin 13, a ∈ e → b ∈ e → a ∈ Vout → b ∈ Vout → a ≠ b → ∀ z ∈ Vout, z ≠ a → z ≠ b → z ∉ e :=
      fun e he a b ha hb haV hbV hab z hzV hza hzb hze => by
        have hsub : ({a, b, z} : Finset (Fin 13)) ⊆ e ∩ Vout :=
          insert_subset (mem_inter.mpr ⟨ha, haV⟩) (insert_subset (mem_inter.mpr ⟨hb, hbV⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hze, hzV⟩)))
        have := card_le_card hsub; rw [card_insert_of_notMem (by simp [hab, hza.symm]), card_pair hzb.symm, ht_eq2 e he] at this; omega
    let tab : Fin 7 → Fin 6 → Bool := fun t i =>
      match t.1, i.1 with
      | 0, 0 | 0, 1 | 0, 4 | 0, 5 => true
      | 1, 0 | 1, 1 | 1, 5 => true
      | 2, 2 | 2, 3 => true
      | 3, 1 | 3, 3 => true
      | 4, 4 => true
      | 5, 0 | 5, 1 | 5, 2 | 5, 4 | 5, 5 => true
      | 6, 0 | 6, 1 | 6, 2 | 6, 3 => true
      | _, _ => false
    let lb : Fin 7 → Fin 6 → ℕ := fun t i =>
      match t.1, i.1 with
      | 0, 0 | 0, 1 => 4 | 0, 4 | 0, 5 => 3
      | 1, 0 | 1, 1 => 4 | 1, 5 => 3
      | 2, 2 | 2, 3 => 2
      | 3, 1 => 4 | 3, 3 => 3
      | 4, 4 => 3
      | 5, 0 | 5, 1 => 7 | 5, 2 | 5, 4 | 5, 5 => 5
      | 6, 0 | 6, 1 => 7 | 6, 2 | 6, 3 => 5
      | _, _ => 0
    refine hrun_table u0 u1 v2 v3 v4 v5
      (by simp [hu01, (hv_ne_d1 v2 hv2D2).1.symm, (hv_ne_d1 v3 hv3D2).1.symm, (hv_ne_d1 v4 hv4D2).1.symm, (hv_ne_d1 v5 hv5D2).1.symm,
        (hv_ne_d1 v2 hv2D2).2.symm, (hv_ne_d1 v3 hv3D2).2.symm, (hv_ne_d1 v4 hv4D2).2.symm, (hv_ne_d1 v5 hv5D2).2.symm,
        hv32.symm, hv4_ne.1.symm, hv52.symm, hv4_ne.2.1.symm, hv35, hv4_ne.2.2])
      ⟨hu0V, hu1V, hD2_V v2 hv2D2, hv3V, hD2_V v4 hv4D2, hv5V⟩
      ⟨hu0d, hu1d, hD2_d v2 hv2D2, hD2_d v3 hv3D2, hD2_d v4 hv4D2, hD2_d v5 hv5D2⟩
      e23 e34 ea e45 e52
      ⟨mem_of_mem_erase he23_O4, mem_of_mem_erase he34_O4, hea_Out, mem_of_mem_erase he45_O4, mem_of_mem_erase he52_O4⟩
      (by simp [he34_ne23.symm, (mem_erase.mp he23_O4).1, he45_ne23.symm, he23_52, (mem_erase.mp he34_O4).1, hv4_in34.2.2, he34_ne52, (mem_erase.mp he45_O4).1.symm, (mem_erase.mp he52_O4).1.symm, he45_ne52])
      tab lb (by decide) (by decide) (by decide) ?_ (by decide)
    intro t i ht
    rcases t with ⟨t, htlt⟩; rcases i with ⟨i, hilt⟩; interval_cases t <;> interval_cases i <;> first | exact absurd ht Bool.false_ne_true | simp only [lb]
    · refine ⟨hv_n_out e23 (mem_of_mem_erase he23_O4) v2 v3 hv2_23 hv3_23 (hD2_V v2 hv2D2) hv3V hv32.symm u0 hu0V (hv_ne_d1 v2 hv2D2).1.symm (hv_ne_d1 v3 hv3D2).1.symm, by rw [hu0d]; omega⟩
    · refine ⟨hv_n_out e23 (mem_of_mem_erase he23_O4) v2 v3 hv2_23 hv3_23 (hD2_V v2 hv2D2) hv3V hv32.symm u1 hu1V (hv_ne_d1 v2 hv2D2).2.symm (hv_ne_d1 v3 hv3D2).2.symm, by rw [hu1d]; omega⟩
    · refine ⟨hv4_23, ?_⟩
      have hpos : 1 ≤ (((Out.filter fun e => v4 ∈ e).biUnion fun e => e.erase v4) ∩ e23).card :=
        card_pos.mpr ⟨v3, mem_inter.mpr ⟨hadj_in_N3 v4 (hD2_V v4 hv4D2) v3 e34 (mem_of_mem_erase he34_O4) hv4_ne.2.1 hv4_in34.1 hv3_34, hv3_23⟩⟩
      rw [hD2_d v4 hv4D2]; omega
    · refine ⟨hv_n_out e23 (mem_of_mem_erase he23_O4) v2 v3 hv2_23 hv3_23 (hD2_V v2 hv2D2) hv3V hv32.symm v5 hv5V hv52 hv35.symm, ?_⟩
      have hpos : 1 ≤ (((Out.filter fun e => v5 ∈ e).biUnion fun e => e.erase v5) ∩ e23).card :=
        card_pos.mpr ⟨v2, mem_inter.mpr ⟨hadj_in_N3 v5 hv5V v2 e52 (mem_of_mem_erase he52_O4) hv52 hv5_52 hv2_52, hv2_23⟩⟩
      rw [hD2_d v5 hv5D2]; omega
    · refine ⟨hv_n_out e34 (mem_of_mem_erase he34_O4) v3 v4 hv3_34 hv4_in34.1 hv3V (hD2_V v4 hv4D2) hv4_ne.2.1.symm u0 hu0V (hv_ne_d1 v3 hv3D2).1.symm (hv_ne_d1 v4 hv4D2).1.symm, by rw [hu0d]; omega⟩
    · refine ⟨hv_n_out e34 (mem_of_mem_erase he34_O4) v3 v4 hv3_34 hv4_in34.1 hv3V (hD2_V v4 hv4D2) hv4_ne.2.1.symm u1 hu1V (hv_ne_d1 v3 hv3D2).2.symm (hv_ne_d1 v4 hv4D2).2.symm, by rw [hu1d]; omega⟩
    · refine ⟨hv_n_out e34 (mem_of_mem_erase he34_O4) v3 v4 hv3_34 hv4_in34.1 hv3V (hD2_V v4 hv4D2) hv4_ne.2.1.symm v5 hv5V hv35.symm hv4_ne.2.2.symm, ?_⟩
      have hpos : 1 ≤ (((Out.filter fun e => v5 ∈ e).biUnion fun e => e.erase v5) ∩ e34).card :=
        card_pos.mpr ⟨v4, mem_inter.mpr ⟨hadj_in_N3 v5 hv5V v4 e45 (mem_of_mem_erase he45_O4) hv4_ne.2.2.symm hv5_45 hv4_in34.2.1, hv4_in34.1⟩⟩
      rw [hD2_d v5 hv5D2]; omega
    · refine ⟨hv_n_out ea hea_Out u0 u1 hu0_ea hnb0_ea hu0V hu1V hu01 v2 (hD2_V v2 hv2D2) (hv_ne_d1 v2 hv2D2).1 (hv_ne_d1 v2 hv2D2).2, by rw [hD2_d v2 hv2D2]; omega⟩
    · refine ⟨hv_n_out ea hea_Out u0 u1 hu0_ea hnb0_ea hu0V hu1V hu01 v3 hv3V (hv_ne_d1 v3 hv3D2).1 (hv_ne_d1 v3 hv3D2).2, by rw [hD2_d v3 hv3D2]; omega⟩
    · refine ⟨hv_n_out e45 (mem_of_mem_erase he45_O4) v4 v5 hv4_in34.2.1 hv5_45 (hD2_V v4 hv4D2) hv5V hv4_ne.2.2 u1 hu1V (hv_ne_d1 v4 hv4D2).2.symm (hv_ne_d1 v5 hv5D2).2.symm, by rw [hu1d]; omega⟩
    · refine ⟨hv_n_out e45 (mem_of_mem_erase he45_O4) v4 v5 hv4_in34.2.1 hv5_45 (hD2_V v4 hv4D2) hv5V hv4_ne.2.2 v3 hv3V hv4_ne.2.1.symm hv35, ?_⟩
      have hpos : 1 ≤ (((Out.filter fun e => v3 ∈ e).biUnion fun e => e.erase v3) ∩ e45).card :=
        card_pos.mpr ⟨v4, mem_inter.mpr ⟨hadj_in_N3 v3 hv3V v4 e34 (mem_of_mem_erase he34_O4) hv4_ne.2.1.symm hv3_34 hv4_in34.1, hv4_in34.2.1⟩⟩
      rw [hD2_d v3 hv3D2]; omega
    · refine ⟨hv4_52, ?_⟩
      have hpos : 1 ≤ (((Out.filter fun e => v4 ∈ e).biUnion fun e => e.erase v4) ∩ e52).card :=
        card_pos.mpr ⟨v5, mem_inter.mpr ⟨hadj_in_N3 v4 (hD2_V v4 hv4D2) v5 e45 (mem_of_mem_erase he45_O4) hv4_ne.2.2 hv4_in34.2.1 hv5_45, hv5_52⟩⟩
      rw [hD2_d v4 hv4D2]; omega
  · -- u0 and u1 are NOT adjacent: nb0 ∈ D2, and u1 has a unique edge eb ≠ ea with other endpoint nb1 ∈ D2!
    have hnb0D2 : nb0 ∈ D2 := (mem_union.mp (hD12_eq.symm ▸ hnb0V)).resolve_left fun h1 => by
      rw [hD1_eq] at h1; simp only [mem_insert, mem_singleton] at h1; rcases h1 with rfl | rfl; exact hnb0_ne rfl; exact h01_adj rfl
    obtain ⟨eb, heb_eq⟩ := card_eq_one.mp (by rw [hd_Out_eq u1 hu1V, hu1d] : (Out.filter fun t => u1 ∈ t).card = 1)
    have heb_m : eb ∈ Out.filter fun t => u1 ∈ t := heb_eq ▸ mem_singleton_self eb
    have heb_Out := (mem_filter.mp heb_m).1; have hu1_eb := (mem_filter.mp heb_m).2
    have heab : ea ≠ eb := fun h' => by
      have hm := hea_inter ▸ mem_inter.mpr ⟨h' ▸ hu1_eb, hu1V⟩; simp only [mem_insert, mem_singleton] at hm
      rcases hm with h'' | h''; exact hu01 h''.symm; exact h01_adj h''.symm
    obtain ⟨nb1, hnb1V, hnb1_ne, heb_inter⟩ := hother eb heb_Out u1 hu1V hu1_eb
    have hnb1_eb : nb1 ∈ eb := (mem_inter.mp (heb_inter.symm ▸ mem_insert_of_mem (mem_singleton_self nb1))).1
    have hnb1_ne0 : nb1 ≠ u0 := fun h' => heab (mem_singleton.mp (hea_eq ▸ mem_filter.mpr ⟨heb_Out, h' ▸ hnb1_eb⟩)).symm
    have hnb1D2 : nb1 ∈ D2 := (mem_union.mp (hD12_eq.symm ▸ hnb1V)).resolve_left fun h1 => by
      rw [hD1_eq] at h1; simp only [mem_insert, mem_singleton] at h1; rcases h1 with rfl | rfl; exact hnb1_ne0 rfl; exact hnb1_ne rfl
    let O3 := Out \ {ea, eb}
    have hO3_c : O3.card = 3 := by rw [card_sdiff_of_subset (insert_subset hea_Out (singleton_subset_iff.mpr heb_Out)), card_pair heab, hOut5]
    have hO3_sub_D2 : ∀ e ∈ O3, e ∩ Vout ⊆ D2 := fun e he v hv => by
      have heOut := (mem_sdiff.mp he).1; have hne := (mem_sdiff.mp he).2; simp only [mem_insert, mem_singleton, not_or] at hne
      have hvV := (mem_inter.mp hv).2; have hve := (mem_inter.mp hv).1
      have hvu0 : v ≠ u0 := fun h' => hne.1 (mem_singleton.mp (hea_eq ▸ mem_filter.mpr ⟨heOut, h' ▸ hve⟩))
      have hvu1 : v ≠ u1 := fun h' => hne.2 (mem_singleton.mp (heb_eq ▸ mem_filter.mpr ⟨heOut, h' ▸ hve⟩))
      exact (mem_union.mp (hD12_eq.symm ▸ hvV)).resolve_left fun hv1 => by
        rw [hD1_eq] at hv1; simp only [mem_insert, mem_singleton] at hv1; rcases hv1 with rfl | rfl; exact hvu0 rfl; exact hvu1 rfl
    have hv_ne_d1 : ∀ v ∈ D2, v ≠ u0 ∧ v ≠ u1 := fun v hv =>
      ⟨fun h' => Finset.disjoint_left.mp hD12_disj (h' ▸ hu0D1) hv, fun h' => Finset.disjoint_left.mp hD12_disj (h' ▸ hu1D1) hv⟩
    have hv_n_out : ∀ e ∈ Out, ∀ a b : Fin 13, a ∈ e → b ∈ e → a ∈ Vout → b ∈ Vout → a ≠ b → ∀ z ∈ Vout, z ≠ a → z ≠ b → z ∉ e :=
      fun e he a b ha hb haV hbV hab z hzV hza hzb hze => by
        have hsub : ({a, b, z} : Finset (Fin 13)) ⊆ e ∩ Vout :=
          insert_subset (mem_inter.mpr ⟨ha, haV⟩) (insert_subset (mem_inter.mpr ⟨hb, hbV⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hze, hzV⟩)))
        have := card_le_card hsub; rw [card_insert_of_notMem (by simp [hab, hza.symm]), card_pair hzb.symm, ht_eq2 e he] at this; omega
    by_cases hsame : nb0 = nb1
    · -- Case 2: K_3 + P_3! nb0 = nb1 = v5, D2.erase v5 = {v2, v3, v4}, O3 = K_3 on {v2, v3, v4}!
      rw [← hsame] at hnb1_eb hnb1_ne heb_inter
      have hD2er_c : (D2.erase nb0).card = 3 := by rw [card_erase_of_mem hnb0D2, hD2_4]
      obtain ⟨v2, v3, v4, hv23, hv24, hv34, hD2er_eq⟩ := card_eq_three.mp hD2er_c
      have hv2_er : v2 ∈ D2.erase nb0 := hD2er_eq ▸ mem_insert_self _ _
      have hv3_er : v3 ∈ D2.erase nb0 := hD2er_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
      have hv4_er : v4 ∈ D2.erase nb0 := hD2er_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      have hv2D2 := (mem_erase.mp hv2_er).2; have hv25 := (mem_erase.mp hv2_er).1
      have hv3D2 := (mem_erase.mp hv3_er).2; have hv35 := (mem_erase.mp hv3_er).1
      have hv4D2 := (mem_erase.mp hv4_er).2; have hv45 := (mem_erase.mp hv4_er).1
      have hnb0_nO3 : ∀ e ∈ O3, nb0 ∉ e := fun e he hmem => by
        have hsub : ({ea, eb, e} : Finset (Finset (Fin 13))) ⊆ Out.filter fun t => nb0 ∈ t :=
          insert_subset (mem_filter.mpr ⟨hea_Out, hnb0_ea⟩) (insert_subset (mem_filter.mpr ⟨heb_Out, hnb1_eb⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp he).1, hmem⟩)))
        have := card_le_card hsub
        have hne := (mem_sdiff.mp he).2; simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hne
        rw [card_insert_of_notMem (by simp [heab, hne.1.symm]), card_pair hne.2.symm, hd_Out_eq nb0 hnb0V, hD2_d nb0 hnb0D2] at this; omega
      have hO3_sub3 : ∀ e ∈ O3, e ∩ Vout ⊆ {v2, v3, v4} := fun e he v hv =>
        hD2er_eq ▸ mem_erase.mpr ⟨fun h' => hnb0_nO3 e he (h' ▸ (mem_inter.mp hv).1), hO3_sub_D2 e he hv⟩
      have hO3_deg2 : ∀ v ∈ ({v2, v3, v4} : Finset (Fin 13)), (O3.filter fun e => v ∈ e).card = 2 := fun v hv => by
        have hv_er : v ∈ D2.erase nb0 := hD2er_eq.symm ▸ hv
        have hvD2 := (mem_erase.mp hv_er).2; have hv5 := (mem_erase.mp hv_er).1
        have hnea : v ∉ ea := hv_n_out ea hea_Out u0 nb0 hu0_ea hnb0_ea hu0V hnb0V hnb0_ne.symm v (hD2_V v hvD2) (hv_ne_d1 v hvD2).1 hv5
        have hneb : v ∉ eb := hv_n_out eb heb_Out u1 nb0 hu1_eb hnb1_eb hu1V hnb0V hnb1_ne.symm v (hD2_V v hvD2) (hv_ne_d1 v hvD2).2 hv5
        have heq : O3.filter (fun e => v ∈ e) = Out.filter fun e => v ∈ e := by
          ext e; simp only [O3, mem_filter, mem_sdiff, mem_insert, mem_singleton, not_or]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun h' => hnea (h' ▸ h2), fun h' => hneb (h' ▸ h2)⟩, h2⟩⟩
        rw [heq, hd_Out_eq v (hD2_V v hvD2), hD2_d v hvD2]
      obtain ⟨e23, e42, he23_42, hv2_e⟩ := card_eq_two.mp (hO3_deg2 v2 (mem_insert_self _ _))
      have he23_O3 := (mem_filter.mp (hv2_e ▸ mem_insert_self _ _)).1; have hv2_23 := (mem_filter.mp (hv2_e ▸ mem_insert_self _ _)).2
      have he42_O3 := (mem_filter.mp (hv2_e ▸ mem_insert_of_mem (mem_singleton_self _))).1; have hv2_42 := (mem_filter.mp (hv2_e ▸ mem_insert_of_mem (mem_singleton_self _))).2
      obtain ⟨e34, he34_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset (insert_subset he23_O3 (singleton_subset_iff.mpr he42_O3)), card_pair he23_42, hO3_c] : (O3 \ {e23, e42}).card = 1)
      have he34_m : e34 ∈ O3 \ {e23, e42} := he34_eq ▸ mem_singleton_self e34
      have he34_O3 := (mem_sdiff.mp he34_m).1
      have he34_ne : e34 ≠ e23 ∧ e34 ≠ e42 := by have := (mem_sdiff.mp he34_m).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
      have hv2_n34 : v2 ∉ e34 := fun h => by
        have := hv2_e ▸ mem_filter.mpr ⟨he34_O3, h⟩; simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact he34_ne.1 h'; exact he34_ne.2 h'
      have he34_34 : v3 ∈ e34 ∧ v4 ∈ e34 := by
        have hsub : e34 ∩ Vout ⊆ {v3, v4} := fun z hz => by
          have := hO3_sub3 e34 he34_O3 hz; simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with rfl | h3 | h4; exact absurd (mem_inter.mp hz).1 hv2_n34; exact Or.inl h3; exact Or.inr h4
        have hEq : e34 ∩ Vout = {v3, v4} := eq_of_subset_of_card_le hsub (by rw [card_pair hv34, ht_eq2 e34 (mem_sdiff.mp he34_O3).1])
        exact ⟨(mem_inter.mp (hEq.symm ▸ mem_insert_self _ _)).1, (mem_inter.mp (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
      obtain ⟨w2, hw2V, hw2_ne, he23_int⟩ := hother e23 (mem_sdiff.mp he23_O3).1 v2 (hD2_V v2 hv2D2) hv2_23
      have hw2_m : w2 ∈ ({v3, v4} : Finset (Fin 13)) := by
        have := hO3_sub3 e23 he23_O3 (he23_int.symm ▸ mem_insert_of_mem (mem_singleton_self w2))
        simp only [mem_insert, mem_singleton] at this ⊢; rcases this with rfl | h3 | h4; exact absurd rfl hw2_ne; exact Or.inl h3; exact Or.inr h4
      -- WLOG rename (v3, v4) / (e23, e42) so v3 ∈ e23 and v4 ∈ e42!
      have hpair_23_42 : (v3 ∈ e23 ∧ v4 ∈ e42) ∨ (v4 ∈ e23 ∧ v3 ∈ e42) := by
        have hw2_23 : w2 ∈ e23 := (mem_inter.mp (he23_int.symm ▸ mem_insert_of_mem (mem_singleton_self w2))).1
        obtain ⟨w4, hw4V, hw4_ne, he42_int⟩ := hother e42 (mem_sdiff.mp he42_O3).1 v2 (hD2_V v2 hv2D2) hv2_42
        have hw4_42 : w4 ∈ e42 := (mem_inter.mp (he42_int.symm ▸ mem_insert_of_mem (mem_singleton_self w4))).1
        have hw4_m : w4 ∈ ({v3, v4} : Finset (Fin 13)) := by
          have := hO3_sub3 e42 he42_O3 (he42_int.symm ▸ mem_insert_of_mem (mem_singleton_self w4))
          simp only [mem_insert, mem_singleton] at this ⊢; rcases this with rfl | h3 | h4; exact absurd rfl hw4_ne; exact Or.inl h3; exact Or.inr h4
        have hw24 : w2 ≠ w4 := fun h' => he23_42 (huniq_edge v2 w2 hw2_ne.symm e23 (mem_sdiff.mp he23_O3).1 e42 (mem_sdiff.mp he42_O3).1 hv2_23 hw2_23 hv2_42 (h' ▸ hw4_42))
        simp only [mem_insert, mem_singleton] at hw2_m hw4_m
        rcases hw2_m with rfl | rfl <;> rcases hw4_m with rfl | rfl
        · exact absurd rfl hw24
        · exact Or.inl ⟨hw2_23, hw4_42⟩
        · exact Or.inr ⟨hw2_23, hw4_42⟩
        · exact absurd rfl hw24
      have hclose_k3 : ∀ (a2 a3 a4 : Fin 13) (f23 f34 f42 : Finset (Fin 13)),
          [u0, u1, a2, a3, a4, nb0].Nodup →
          a2 ∈ D2 → a3 ∈ D2 → a4 ∈ D2 →
          f23 ∈ O3 → f34 ∈ O3 → f42 ∈ O3 →
          [f23, f34, f42, ea, eb].Nodup →
          a2 ∈ f23 → a3 ∈ f23 → a3 ∈ f34 → a4 ∈ f34 → a4 ∈ f42 → a2 ∈ f42 → False := by
        intro a2 a3 a4 f23 f34 f42 hvn ha2 ha3 ha4 hf23 hf34 hf42 hfn h2_23 h3_23 h3_34 h4_34 h4_42 h2_42
        let tab : Fin 7 → Fin 6 → Bool := fun t i =>
          match t.1, i.1 with
          | 0, 0 | 0, 1 | 0, 4 | 0, 5 => true
          | 1, 0 | 1, 1 | 1, 2 | 1, 5 => true
          | 2, 1 | 2, 3 => true
          | 3, 3 => true
          | 4, 4 => true
          | 5, 0 | 5, 1 | 5, 2 | 5, 4 | 5, 5 => true
          | 6, 0 | 6, 1 | 6, 2 | 6, 3 => true
          | _, _ => false
        let lb : Fin 7 → Fin 6 → ℕ := fun t i =>
          match t.1, i.1 with
          | 0, 0 | 0, 1 | 0, 4 => 4 | 0, 5 => 2
          | 1, 0 | 1, 1 | 1, 2 => 4 | 1, 5 => 2
          | 2, 1 | 2, 3 => 4
          | 3, 3 => 2
          | 4, 4 => 2
          | 5, 0 | 5, 1 => 7 | 5, 2 | 5, 4 | 5, 5 => 5
          | 6, 0 | 6, 1 => 7 | 6, 2 | 6, 3 => 5
          | _, _ => 0
        have hne_list := hvn
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hne_list
        refine hrun_table u0 u1 a2 a3 a4 nb0 hvn
          ⟨hu0V, hu1V, hD2_V a2 ha2, hD2_V a3 ha3, hD2_V a4 ha4, hnb0V⟩
          ⟨hu0d, hu1d, hD2_d a2 ha2, hD2_d a3 ha3, hD2_d a4 ha4, hD2_d nb0 hnb0D2⟩
          f23 f34 f42 ea eb
          ⟨(mem_sdiff.mp hf23).1, (mem_sdiff.mp hf34).1, (mem_sdiff.mp hf42).1, hea_Out, heb_Out⟩
          hfn tab lb (by decide) (by decide) (by decide) ?_ (by decide)
        intro t i ht
        rcases t with ⟨t, htlt⟩; rcases i with ⟨i, hilt⟩; interval_cases t <;> interval_cases i <;> first | exact absurd ht Bool.false_ne_true | simp only [lb]
        · exact ⟨hv_n_out f23 (mem_sdiff.mp hf23).1 a2 a3 h2_23 h3_23 (hD2_V a2 ha2) (hD2_V a3 ha3) hne_list.2.2.1.1 u0 hu0V hne_list.1.2.1 hne_list.1.2.2.1, by rw [hu0d]; omega⟩
        · exact ⟨hv_n_out f23 (mem_sdiff.mp hf23).1 a2 a3 h2_23 h3_23 (hD2_V a2 ha2) (hD2_V a3 ha3) hne_list.2.2.1.1 u1 hu1V hne_list.2.1.1 hne_list.2.1.2.1, by rw [hu1d]; omega⟩
        · refine ⟨hv_n_out f23 (mem_sdiff.mp hf23).1 a2 a3 h2_23 h3_23 (hD2_V a2 ha2) (hD2_V a3 ha3) hne_list.2.2.1.1 a4 (hD2_V a4 ha4) hne_list.2.2.1.2.1.symm hne_list.2.2.2.1.1.symm, ?_⟩
          have hsub : ({a2, a3} : Finset (Fin 13)) ⊆ ((Out.filter fun e => a4 ∈ e).biUnion fun e => e.erase a4) ∩ f23 :=
            insert_subset (mem_inter.mpr ⟨hadj_in_N3 a4 (hD2_V a4 ha4) a2 f42 (mem_sdiff.mp hf42).1 hne_list.2.2.1.2.1.symm h4_42 h2_42, h2_23⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hadj_in_N3 a4 (hD2_V a4 ha4) a3 f34 (mem_sdiff.mp hf34).1 hne_list.2.2.2.1.1.symm h4_34 h3_34, h3_23⟩))
          have := card_le_card hsub; rw [card_pair hne_list.2.2.1.1] at this; rw [hD2_d a4 ha4]; omega
        · exact ⟨hnb0_nO3 f23 hf23, by rw [hD2_d nb0 hnb0D2]; omega⟩
        · exact ⟨hv_n_out f34 (mem_sdiff.mp hf34).1 a3 a4 h3_34 h4_34 (hD2_V a3 ha3) (hD2_V a4 ha4) hne_list.2.2.2.1.1 u0 hu0V hne_list.1.2.2.1 hne_list.1.2.2.2.1, by rw [hu0d]; omega⟩
        · exact ⟨hv_n_out f34 (mem_sdiff.mp hf34).1 a3 a4 h3_34 h4_34 (hD2_V a3 ha3) (hD2_V a4 ha4) hne_list.2.2.2.1.1 u1 hu1V hne_list.2.1.2.1 hne_list.2.1.2.2.1, by rw [hu1d]; omega⟩
        · refine ⟨hv_n_out f34 (mem_sdiff.mp hf34).1 a3 a4 h3_34 h4_34 (hD2_V a3 ha3) (hD2_V a4 ha4) hne_list.2.2.2.1.1 a2 (hD2_V a2 ha2) hne_list.2.2.1.1 hne_list.2.2.1.2.1, ?_⟩
          have hsub : ({a3, a4} : Finset (Fin 13)) ⊆ ((Out.filter fun e => a2 ∈ e).biUnion fun e => e.erase a2) ∩ f34 :=
            insert_subset (mem_inter.mpr ⟨hadj_in_N3 a2 (hD2_V a2 ha2) a3 f23 (mem_sdiff.mp hf23).1 hne_list.2.2.1.1 h2_23 h3_23, h3_34⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hadj_in_N3 a2 (hD2_V a2 ha2) a4 f42 (mem_sdiff.mp hf42).1 hne_list.2.2.1.2.1 h2_42 h4_42, h4_34⟩))
          have := card_le_card hsub; rw [card_pair hne_list.2.2.2.1.1] at this; rw [hD2_d a2 ha2]; omega
        · exact ⟨hnb0_nO3 f34 hf34, by rw [hD2_d nb0 hnb0D2]; omega⟩
        · exact ⟨hv_n_out f42 (mem_sdiff.mp hf42).1 a4 a2 h4_42 h2_42 (hD2_V a4 ha4) (hD2_V a2 ha2) hne_list.2.2.1.2.1.symm u1 hu1V hne_list.2.1.2.2.1 hne_list.2.1.1, by rw [hu1d]; omega⟩
        · refine ⟨hv_n_out f42 (mem_sdiff.mp hf42).1 a4 a2 h4_42 h2_42 (hD2_V a4 ha4) (hD2_V a2 ha2) hne_list.2.2.1.2.1.symm a3 (hD2_V a3 ha3) hne_list.2.2.2.1.1 hne_list.2.2.1.1.symm, ?_⟩
          have hsub : ({a2, a4} : Finset (Fin 13)) ⊆ ((Out.filter fun e => a3 ∈ e).biUnion fun e => e.erase a3) ∩ f42 :=
            insert_subset (mem_inter.mpr ⟨hadj_in_N3 a3 (hD2_V a3 ha3) a2 f23 (mem_sdiff.mp hf23).1 hne_list.2.2.1.1.symm h3_23 h2_23, h2_42⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hadj_in_N3 a3 (hD2_V a3 ha3) a4 f34 (mem_sdiff.mp hf34).1 hne_list.2.2.2.1.1 h3_34 h4_34, h4_42⟩))
          have := card_le_card hsub; rw [card_pair hne_list.2.2.1.2.1] at this; rw [hD2_d a3 ha3]; omega
        · exact ⟨hv_n_out ea hea_Out u0 nb0 hu0_ea hnb0_ea hu0V hnb0V hnb0_ne.symm a3 (hD2_V a3 ha3) hne_list.1.2.2.1.symm hne_list.2.2.2.1.2, by rw [hD2_d a3 ha3]; omega⟩
        · exact ⟨hv_n_out eb heb_Out u1 nb0 hu1_eb hnb1_eb hu1V hnb0V hnb1_ne.symm a4 (hD2_V a4 ha4) hne_list.2.1.2.2.1.symm hne_list.2.2.2.2.1, by rw [hD2_d a4 ha4]; omega⟩
      have hne_ab_O3 : ∀ e ∈ O3, e ≠ ea ∧ e ≠ eb := fun e he => by
        have := (mem_sdiff.mp he).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
      rcases hpair_23_42 with ⟨h3, h4⟩ | ⟨h4, h3⟩
      · exact hclose_k3 v2 v3 v4 e23 e34 e42
          (by simp [hu01, (hv_ne_d1 v2 hv2D2).1.symm, (hv_ne_d1 v3 hv3D2).1.symm, (hv_ne_d1 v4 hv4D2).1.symm, hnb0_ne.symm,
            (hv_ne_d1 v2 hv2D2).2.symm, (hv_ne_d1 v3 hv3D2).2.symm, (hv_ne_d1 v4 hv4D2).2.symm, hnb1_ne.symm,
            hv23, hv24, hv25, hv34, hv35, hv45])
          hv2D2 hv3D2 hv4D2 he23_O3 he34_O3 he42_O3
          (by simp [he34_ne.1.symm, he23_42, (hne_ab_O3 e23 he23_O3).1, (hne_ab_O3 e23 he23_O3).2,
            he34_ne.2, (hne_ab_O3 e34 he34_O3).1, (hne_ab_O3 e34 he34_O3).2,
            (hne_ab_O3 e42 he42_O3).1, (hne_ab_O3 e42 he42_O3).2, heab])
          hv2_23 h3 he34_34.1 he34_34.2 h4 hv2_42
      · exact hclose_k3 v2 v4 v3 e23 e34 e42
          (by simp [hu01, (hv_ne_d1 v2 hv2D2).1.symm, (hv_ne_d1 v4 hv4D2).1.symm, (hv_ne_d1 v3 hv3D2).1.symm, hnb0_ne.symm,
            (hv_ne_d1 v2 hv2D2).2.symm, (hv_ne_d1 v4 hv4D2).2.symm, (hv_ne_d1 v3 hv3D2).2.symm, hnb1_ne.symm,
            hv24, hv23, hv25, hv34.symm, hv45, hv35])
          hv2D2 hv4D2 hv3D2 he23_O3 he34_O3 he42_O3
          (by simp [he34_ne.1.symm, he23_42, (hne_ab_O3 e23 he23_O3).1, (hne_ab_O3 e23 he23_O3).2,
            he34_ne.2, (hne_ab_O3 e34 he34_O3).1, (hne_ab_O3 e34 he34_O3).2,
            (hne_ab_O3 e42 he42_O3).1, (hne_ab_O3 e42 he42_O3).2, heab])
          hv2_23 h4 he34_34.2 he34_34.1 h3 hv2_42
    · -- Case 3: P_6! nb0 = v2 ≠ nb1 = v5, O3 is a path v2 - v3 - v4 - v5!
      have hnb0_degO3 : (O3.filter fun e => nb0 ∈ e).card = 1 := by
        have hnb0_neb : nb0 ∉ eb := hv_n_out eb heb_Out u1 nb1 hu1_eb hnb1_eb hu1V hnb1V hnb1_ne.symm nb0 hnb0V (hv_ne_d1 nb0 hnb0D2).2 hsame
        have heq : O3.filter (fun e => nb0 ∈ e) = (Out.filter fun e => nb0 ∈ e).erase ea := by
          ext e; simp only [O3, mem_filter, mem_sdiff, mem_erase, mem_insert, mem_singleton, not_or]
          exact ⟨fun ⟨⟨h1, hne1, _⟩, h2⟩ => ⟨hne1, h1, h2⟩, fun ⟨hne1, h1, h2⟩ => ⟨⟨h1, hne1, fun h' => hnb0_neb (h' ▸ h2)⟩, h2⟩⟩
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hea_Out, hnb0_ea⟩), hd_Out_eq nb0 hnb0V, hD2_d nb0 hnb0D2]
      have hnb1_degO3 : (O3.filter fun e => nb1 ∈ e).card = 1 := by
        have hnb1_nea : nb1 ∉ ea := hv_n_out ea hea_Out u0 nb0 hu0_ea hnb0_ea hu0V hnb0V hnb0_ne.symm nb1 hnb1V (hv_ne_d1 nb1 hnb1D2).1 (Ne.symm hsame)
        have heq : O3.filter (fun e => nb1 ∈ e) = (Out.filter fun e => nb1 ∈ e).erase eb := by
          ext e; simp only [O3, mem_filter, mem_sdiff, mem_erase, mem_insert, mem_singleton, not_or]
          exact ⟨fun ⟨⟨h1, _, hne2⟩, h2⟩ => ⟨hne2, h1, h2⟩, fun ⟨hne2, h1, h2⟩ => ⟨⟨h1, fun h' => hnb1_nea (h' ▸ h2), hne2⟩, h2⟩⟩
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨heb_Out, hnb1_eb⟩), hd_Out_eq nb1 hnb1V, hD2_d nb1 hnb1D2]
      obtain ⟨e23, he23_eq⟩ := card_eq_one.mp hnb0_degO3
      have he23_O3 := (mem_filter.mp (he23_eq ▸ mem_singleton_self e23)).1
      have hnb0_23 := (mem_filter.mp (he23_eq ▸ mem_singleton_self e23)).2
      obtain ⟨e45, he45_eq⟩ := card_eq_one.mp hnb1_degO3
      have he45_O3 := (mem_filter.mp (he45_eq ▸ mem_singleton_self e45)).1
      have hnb1_45 := (mem_filter.mp (he45_eq ▸ mem_singleton_self e45)).2
      have hrem_D2 : (D2 \ {nb0, nb1}).card = 2 := by
        rw [card_sdiff_of_subset (insert_subset hnb0D2 (singleton_subset_iff.mpr hnb1D2)), card_pair hsame, hD2_4]
      obtain ⟨wA, wB, hwAB, hrem_eq⟩ := card_eq_two.mp hrem_D2
      have hwA_sd : wA ∈ D2 \ {nb0, nb1} := hrem_eq ▸ mem_insert_self _ _
      have hwB_sd : wB ∈ D2 \ {nb0, nb1} := hrem_eq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hwAD2 := (mem_sdiff.mp hwA_sd).1; have hwBD2 := (mem_sdiff.mp hwB_sd).1
      have hdegO3_rem : ∀ w ∈ D2 \ {nb0, nb1}, (O3.filter fun e => w ∈ e).card = 2 := fun w hw => by
        have hwD2 := (mem_sdiff.mp hw).1; have hne := (mem_sdiff.mp hw).2; simp only [mem_insert, mem_singleton, not_or] at hne
        have hnea : w ∉ ea := hv_n_out ea hea_Out u0 nb0 hu0_ea hnb0_ea hu0V hnb0V hnb0_ne.symm w (hD2_V w hwD2) (hv_ne_d1 w hwD2).1 hne.1
        have hneb : w ∉ eb := hv_n_out eb heb_Out u1 nb1 hu1_eb hnb1_eb hu1V hnb1V hnb1_ne.symm w (hD2_V w hwD2) (hv_ne_d1 w hwD2).2 hne.2
        have heq : O3.filter (fun e => w ∈ e) = Out.filter fun e => w ∈ e := by
          ext e; simp only [O3, mem_filter, mem_sdiff, mem_insert, mem_singleton, not_or]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun h' => hnea (h' ▸ h2), fun h' => hneb (h' ▸ h2)⟩, h2⟩⟩
        rw [heq, hd_Out_eq w (hD2_V w hwD2), hD2_d w hwD2]
      -- e23 ≠ e45 (otherwise O3 \ {e23} has 2 edges covering {wA, wB} twice -> linearity contra!)
      have he23_45 : e23 ≠ e45 := fun h' => by
        have h2c : (O3.erase e23).card = 2 := by rw [card_erase_of_mem he23_O3, hO3_c]
        have hsubA : O3.filter (fun e => wA ∈ e) ⊆ O3.erase e23 := fun e he => mem_erase.mpr ⟨fun h'' => by
          have hsub3 : ({nb0, nb1, wA} : Finset (Fin 13)) ⊆ e23 ∩ Vout :=
            insert_subset (mem_inter.mpr ⟨hnb0_23, hnb0V⟩) (insert_subset (mem_inter.mpr ⟨h' ▸ hnb1_45, hnb1V⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨h'' ▸ (mem_filter.mp he).2, hD2_V wA hwAD2⟩)))
          have := card_le_card hsub3
          have hneA := (mem_sdiff.mp hwA_sd).2; simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hneA
          rw [card_insert_of_notMem (by simp [hsame, hneA.1.symm]), card_pair hneA.2.symm, ht_eq2 e23 (mem_sdiff.mp he23_O3).1] at this; omega,
          (mem_filter.mp he).1⟩
        have hsubB : O3.filter (fun e => wB ∈ e) ⊆ O3.erase e23 := fun e he => mem_erase.mpr ⟨fun h'' => by
          have hsub3 : ({nb0, nb1, wB} : Finset (Fin 13)) ⊆ e23 ∩ Vout :=
            insert_subset (mem_inter.mpr ⟨hnb0_23, hnb0V⟩) (insert_subset (mem_inter.mpr ⟨h' ▸ hnb1_45, hnb1V⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨h'' ▸ (mem_filter.mp he).2, hD2_V wB hwBD2⟩)))
          have := card_le_card hsub3
          have hneB := (mem_sdiff.mp hwB_sd).2; simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hneB
          rw [card_insert_of_notMem (by simp [hsame, hneB.1.symm]), card_pair hneB.2.symm, ht_eq2 e23 (mem_sdiff.mp he23_O3).1] at this; omega,
          (mem_filter.mp he).1⟩
        have hEqA : O3.filter (fun e => wA ∈ e) = O3.erase e23 := eq_of_subset_of_card_le hsubA (by rw [hdegO3_rem wA hwA_sd, h2c])
        have hEqB : O3.filter (fun e => wB ∈ e) = O3.erase e23 := eq_of_subset_of_card_le hsubB (by rw [hdegO3_rem wB hwB_sd, h2c])
        obtain ⟨x1, x2, hx12, hx_eq⟩ := card_eq_two.mp h2c
        have hx1m : x1 ∈ O3.erase e23 := hx_eq ▸ mem_insert_self _ _
        have hx2m : x2 ∈ O3.erase e23 := hx_eq ▸ mem_insert_of_mem (mem_singleton_self _)
        exact hx12 (huniq_edge wA wB hwAB x1 (mem_sdiff.mp (mem_of_mem_erase hx1m)).1 x2 (mem_sdiff.mp (mem_of_mem_erase hx2m)).1
          (mem_filter.mp (show x1 ∈ O3.filter (fun e => wA ∈ e) from hEqA.symm ▸ hx1m)).2
          (mem_filter.mp (show x1 ∈ O3.filter (fun e => wB ∈ e) from hEqB.symm ▸ hx1m)).2
          (mem_filter.mp (show x2 ∈ O3.filter (fun e => wA ∈ e) from hEqA.symm ▸ hx2m)).2
          (mem_filter.mp (show x2 ∈ O3.filter (fun e => wB ∈ e) from hEqB.symm ▸ hx2m)).2)
      obtain ⟨e34, he34_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset (insert_subset he23_O3 (singleton_subset_iff.mpr he45_O3)), card_pair he23_45, hO3_c] : (O3 \ {e23, e45}).card = 1)
      have he34_m : e34 ∈ O3 \ {e23, e45} := he34_eq ▸ mem_singleton_self e34
      have he34_O3 := (mem_sdiff.mp he34_m).1
      have he34_ne : e34 ≠ e23 ∧ e34 ≠ e45 := by have := (mem_sdiff.mp he34_m).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
      have hnb0_n34 : nb0 ∉ e34 := fun h => he34_ne.1 (mem_singleton.mp (he23_eq ▸ mem_filter.mpr ⟨he34_O3, h⟩))
      have hnb1_n34 : nb1 ∉ e34 := fun h => he34_ne.2 (mem_singleton.mp (he45_eq ▸ mem_filter.mpr ⟨he34_O3, h⟩))
      have he34_AB : wA ∈ e34 ∧ wB ∈ e34 := by
        have hsub : e34 ∩ Vout ⊆ {wA, wB} := fun z hz => hrem_eq ▸ mem_sdiff.mpr ⟨hO3_sub_D2 e34 he34_O3 hz, by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h' => hnb0_n34 (h' ▸ (mem_inter.mp hz).1), fun h' => hnb1_n34 (h' ▸ (mem_inter.mp hz).1)⟩⟩
        have hEq : e34 ∩ Vout = {wA, wB} := eq_of_subset_of_card_le hsub (by rw [card_pair hwAB, ht_eq2 e34 (mem_sdiff.mp he34_O3).1])
        exact ⟨(mem_inter.mp (hEq.symm ▸ mem_insert_self _ _)).1, (mem_inter.mp (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
      obtain ⟨z3, hz3V, hz3_ne, he23_int⟩ := hother e23 (mem_sdiff.mp he23_O3).1 nb0 hnb0V hnb0_23
      have hz3_23 : z3 ∈ e23 := (mem_inter.mp (he23_int.symm ▸ mem_insert_of_mem (mem_singleton_self z3))).1
      have hz3_ne1 : z3 ≠ nb1 := fun h' => he23_45 (mem_singleton.mp (he45_eq ▸ mem_filter.mpr ⟨he23_O3, h' ▸ hz3_23⟩))
      have hz3_m : z3 ∈ ({wA, wB} : Finset (Fin 13)) := hrem_eq ▸ mem_sdiff.mpr ⟨hO3_sub_D2 e23 he23_O3 (mem_inter.mpr ⟨hz3_23, hz3V⟩), by simp [hz3_ne, hz3_ne1]⟩
      obtain ⟨z4, hz4V, hz4_ne, he45_int⟩ := hother e45 (mem_sdiff.mp he45_O3).1 nb1 hnb1V hnb1_45
      have hz4_45 : z4 ∈ e45 := (mem_inter.mp (he45_int.symm ▸ mem_insert_of_mem (mem_singleton_self z4))).1
      have hz4_ne0 : z4 ≠ nb0 := fun h' => he23_45.symm (mem_singleton.mp (he23_eq ▸ mem_filter.mpr ⟨he45_O3, h' ▸ hz4_45⟩))
      have hz4_m : z4 ∈ ({wA, wB} : Finset (Fin 13)) := hrem_eq ▸ mem_sdiff.mpr ⟨hO3_sub_D2 e45 he45_O3 (mem_inter.mpr ⟨hz4_45, hz4V⟩), by simp [hz4_ne0, hz4_ne]⟩
      have hz34 : z3 ≠ z4 := fun h' => by
        -- Otherwise the other vertex of {wA, wB} only belongs to e34, contradicting deg = 2!
        have hex : ∃ q ∈ ({wA, wB} : Finset (Fin 13)), q ≠ z3 := by
          simp only [mem_insert, mem_singleton] at hz3_m
          rcases hz3_m with rfl | rfl; exact ⟨wB, mem_insert_of_mem (mem_singleton_self _), hwAB.symm⟩; exact ⟨wA, mem_insert_self _ _, hwAB⟩
        obtain ⟨q, hq, hqz⟩ := hex
        have hq_sd : q ∈ D2 \ {nb0, nb1} := hrem_eq.symm ▸ hq
        have hsub : O3.filter (fun e => q ∈ e) ⊆ {e34} := fun e he => by
          have heO3 := (mem_filter.mp he).1; have hqe := (mem_filter.mp he).2
          have hne23 : e ≠ e23 := fun h'' => by
            have := he23_int ▸ mem_inter.mpr ⟨h'' ▸ hqe, hD2_V q (mem_sdiff.mp hq_sd).1⟩; simp only [mem_insert, mem_singleton] at this
            rcases this with rfl | h''; exact (mem_sdiff.mp hq_sd).2 (mem_insert_self _ _); exact hqz h''
          have hne45 : e ≠ e45 := fun h'' => by
            have := he45_int ▸ mem_inter.mpr ⟨h'' ▸ hqe, hD2_V q (mem_sdiff.mp hq_sd).1⟩; simp only [mem_insert, mem_singleton] at this
            rcases this with rfl | h''; exact (mem_sdiff.mp hq_sd).2 (mem_insert_of_mem (mem_singleton_self _)); exact hqz (h''.trans h'.symm)
          exact he34_eq ▸ mem_sdiff.mpr ⟨heO3, by simp [hne23, hne45]⟩
        have := card_le_card hsub; rw [card_singleton, hdegO3_rem q hq_sd] at this; omega
      have hz3_34 : z3 ∈ e34 := by simp only [mem_insert, mem_singleton] at hz3_m; rcases hz3_m with rfl | rfl; exact he34_AB.1; exact he34_AB.2
      have hz4_34 : z4 ∈ e34 := by simp only [mem_insert, mem_singleton] at hz4_m; rcases hz4_m with rfl | rfl; exact he34_AB.1; exact he34_AB.2
      have hz3D2 : z3 ∈ D2 := (mem_sdiff.mp (hrem_eq.symm ▸ hz3_m)).1
      have hz4D2 : z4 ∈ D2 := (mem_sdiff.mp (hrem_eq.symm ▸ hz4_m)).1
      have hne_ab_O3 : ∀ e ∈ O3, e ≠ ea ∧ e ≠ eb := fun e he => by
        have := (mem_sdiff.mp he).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
      let tab : Fin 7 → Fin 6 → Bool := fun t i =>
        match t.1, i.1 with
        | 0, 1 | 0, 3 | 0, 4 | 0, 5 => true
        | 1, 0 | 1, 1 | 1, 4 | 1, 5 => true
        | 2, 0 | 2, 1 | 2, 2 => true
        | 3, 3 => true
        | 5, 0 | 5, 1 | 5, 2 | 5, 4 | 5, 5 => true
        | 6, 0 | 6, 1 | 6, 2 | 6, 3 => true
        | _, _ => false
      let lb : Fin 7 → Fin 6 → ℕ := fun t i =>
        match t.1, i.1 with
        | 0, 1 => 4 | 0, 3 => 3 | 0, 4 | 0, 5 => 2
        | 1, 0 => 5 | 1, 1 => 4 | 1, 4 => 3 | 1, 5 => 2
        | 2, 0 | 2, 1 => 4 | 2, 2 => 3
        | 3, 3 => 3
        | 5, 0 | 5, 1 => 7 | 5, 2 | 5, 4 | 5, 5 => 5
        | 6, 0 | 6, 1 => 7 | 6, 2 | 6, 3 => 5
        | _, _ => 0
      refine hrun_table u0 u1 nb0 z3 z4 nb1
        (by simp [hu01, hnb0_ne.symm, (hv_ne_d1 z3 hz3D2).1.symm, (hv_ne_d1 z4 hz4D2).1.symm, hnb1_ne0.symm,
          (hv_ne_d1 nb0 hnb0D2).2.symm, (hv_ne_d1 z3 hz3D2).2.symm, (hv_ne_d1 z4 hz4D2).2.symm, hnb1_ne.symm,
          hz3_ne.symm, hz4_ne0.symm, hsame, hz34, hz3_ne1, hz4_ne])
        ⟨hu0V, hu1V, hnb0V, hz3V, hz4V, hnb1V⟩
        ⟨hu0d, hu1d, hD2_d nb0 hnb0D2, hD2_d z3 hz3D2, hD2_d z4 hz4D2, hD2_d nb1 hnb1D2⟩
        ea e23 e34 e45 eb
        ⟨hea_Out, (mem_sdiff.mp he23_O3).1, (mem_sdiff.mp he34_O3).1, (mem_sdiff.mp he45_O3).1, heb_Out⟩
        (by simp [(hne_ab_O3 e23 he23_O3).1.symm, (hne_ab_O3 e34 he34_O3).1.symm, (hne_ab_O3 e45 he45_O3).1.symm, heab,
          he34_ne.1.symm, he23_45, (hne_ab_O3 e23 he23_O3).2, he34_ne.2, (hne_ab_O3 e34 he34_O3).2, (hne_ab_O3 e45 he45_O3).2])
        tab lb (by decide) (by decide) (by decide) ?_ (by decide)
      intro t i ht
      rcases t with ⟨t, htlt⟩; rcases i with ⟨i, hilt⟩; interval_cases t <;> interval_cases i <;> first | exact absurd ht Bool.false_ne_true | simp only [lb]
      · exact ⟨hv_n_out ea hea_Out u0 nb0 hu0_ea hnb0_ea hu0V hnb0V hnb0_ne.symm u1 hu1V hu01.symm (hv_ne_d1 nb0 hnb0D2).2.symm, by rw [hu1d]; omega⟩
      · refine ⟨hv_n_out ea hea_Out u0 nb0 hu0_ea hnb0_ea hu0V hnb0V hnb0_ne.symm z3 hz3V (hv_ne_d1 z3 hz3D2).1 hz3_ne, ?_⟩
        have hpos : 1 ≤ (((Out.filter fun e => z3 ∈ e).biUnion fun e => e.erase z3) ∩ ea).card :=
          card_pos.mpr ⟨nb0, mem_inter.mpr ⟨hadj_in_N3 z3 hz3V nb0 e23 (mem_sdiff.mp he23_O3).1 hz3_ne hz3_23 hnb0_23, hnb0_ea⟩⟩
        rw [hD2_d z3 hz3D2]; omega
      · exact ⟨hv_n_out ea hea_Out u0 nb0 hu0_ea hnb0_ea hu0V hnb0V hnb0_ne.symm z4 hz4V (hv_ne_d1 z4 hz4D2).1 hz4_ne0, by rw [hD2_d z4 hz4D2]; omega⟩
      · exact ⟨hv_n_out ea hea_Out u0 nb0 hu0_ea hnb0_ea hu0V hnb0V hnb0_ne.symm nb1 hnb1V hnb1_ne0 (Ne.symm hsame), by rw [hD2_d nb1 hnb1D2]; omega⟩
      · refine ⟨hv_n_out e23 (mem_sdiff.mp he23_O3).1 nb0 z3 hnb0_23 hz3_23 hnb0V hz3V hz3_ne.symm u0 hu0V hnb0_ne.symm (hv_ne_d1 z3 hz3D2).1.symm, ?_⟩
        have hpos : 1 ≤ (((Out.filter fun e => u0 ∈ e).biUnion fun e => e.erase u0) ∩ e23).card :=
          card_pos.mpr ⟨nb0, mem_inter.mpr ⟨hadj_in_N3 u0 hu0V nb0 ea hea_Out hnb0_ne.symm hu0_ea hnb0_ea, hnb0_23⟩⟩
        rw [hu0d]; omega
      · exact ⟨hv_n_out e23 (mem_sdiff.mp he23_O3).1 nb0 z3 hnb0_23 hz3_23 hnb0V hz3V hz3_ne.symm u1 hu1V (hv_ne_d1 nb0 hnb0D2).2.symm (hv_ne_d1 z3 hz3D2).2.symm, by rw [hu1d]; omega⟩
      · refine ⟨hv_n_out e23 (mem_sdiff.mp he23_O3).1 nb0 z3 hnb0_23 hz3_23 hnb0V hz3V hz3_ne.symm z4 hz4V hz4_ne0 hz34.symm, ?_⟩
        have hpos : 1 ≤ (((Out.filter fun e => z4 ∈ e).biUnion fun e => e.erase z4) ∩ e23).card :=
          card_pos.mpr ⟨z3, mem_inter.mpr ⟨hadj_in_N3 z4 hz4V z3 e34 (mem_sdiff.mp he34_O3).1 hz34.symm hz4_34 hz3_34, hz3_23⟩⟩
        rw [hD2_d z4 hz4D2]; omega
      · exact ⟨hv_n_out e23 (mem_sdiff.mp he23_O3).1 nb0 z3 hnb0_23 hz3_23 hnb0V hz3V hz3_ne.symm nb1 hnb1V (Ne.symm hsame) hz3_ne1.symm, by rw [hD2_d nb1 hnb1D2]; omega⟩
      · exact ⟨hv_n_out e34 (mem_sdiff.mp he34_O3).1 z3 z4 hz3_34 hz4_34 hz3V hz4V hz34 u0 hu0V (hv_ne_d1 z3 hz3D2).1.symm (hv_ne_d1 z4 hz4D2).1.symm, by rw [hu0d]; omega⟩
      · exact ⟨hv_n_out e34 (mem_sdiff.mp he34_O3).1 z3 z4 hz3_34 hz4_34 hz3V hz4V hz34 u1 hu1V (hv_ne_d1 z3 hz3D2).2.symm (hv_ne_d1 z4 hz4D2).2.symm, by rw [hu1d]; omega⟩
      · refine ⟨hnb0_n34, ?_⟩
        have hpos : 1 ≤ (((Out.filter fun e => nb0 ∈ e).biUnion fun e => e.erase nb0) ∩ e34).card :=
          card_pos.mpr ⟨z3, mem_inter.mpr ⟨hadj_in_N3 nb0 hnb0V z3 e23 (mem_sdiff.mp he23_O3).1 hz3_ne.symm hnb0_23 hz3_23, hz3_34⟩⟩
        rw [hD2_d nb0 hnb0D2]; omega
      · refine ⟨hv_n_out e45 (mem_sdiff.mp he45_O3).1 z4 nb1 hz4_45 hnb1_45 hz4V hnb1V hz4_ne z3 hz3V hz34 hz3_ne1, ?_⟩
        have hpos : 1 ≤ (((Out.filter fun e => z3 ∈ e).biUnion fun e => e.erase z3) ∩ e45).card :=
          card_pos.mpr ⟨z4, mem_inter.mpr ⟨hadj_in_N3 z3 hz3V z4 e34 (mem_sdiff.mp he34_O3).1 hz34 hz3_34 hz4_34, hz4_45⟩⟩
        rw [hD2_d z3 hz3D2]; omega




set_option maxHeartbeats 1200000 in
/-- Abstract `b = 1` Hall bound for `|Out| = 5` outside `deg = (1, 1, 2, 2, 2, 2)`. -/
lemma fano_out5_b1
    (Vout : Finset (Fin 13)) (Out : Finset (Finset (Fin 13)))
    (hVout_c : Vout.card = 6) (hOut5 : Out.card = 5)
    (hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1)
    (ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card)
    (ht_le3 : ∀ t ∈ Out, (t ∩ Vout).card ≤ 3)
    (d3 : Fin 13 → ℕ)
    (hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u)
    (hsum_Vout_ge10 : 10 ≤ ∑ v ∈ Vout, d3 v)
    (H act D0 D1 D2 : Finset (Fin 13))
    (hH_def : H = Vout.filter fun v => 3 ≤ d3 v)
    (hact_def : act = Vout.filter fun v => d3 v ≤ 2)
    (hD0_def : D0 = Vout.filter fun v => d3 v = 0)
    (hD1_def : D1 = Vout.filter fun v => d3 v = 1)
    (hD2_def : D2 = Vout.filter fun v => d3 v = 2)
    (hnot112222 : ¬ (act.card = 6 ∧ D1.card = 2 ∧ D2.card = 4))
    (tOf : Fin 5 → Finset (Fin 13)) (htOf_Out : ∀ i, tOf i ∈ Out) (htOf_inj : Function.Injective tOf)
    (S5 : Fin 5 → Finset (Fin 13)) (hS5_tOf : ∀ i, tOf i ⊆ S5 i)
    (N3 : Fin 13 → Finset (Fin 13))
    (hN3_mem : ∀ v ∈ Vout, ∀ w : Fin 13, w ∈ N3 v ↔ w ≠ v ∧ ∃ t ∈ Out, v ∈ t ∧ w ∈ t)
    (avail : Fin 13 → Fin 5 → ℕ)
    (havail_ge : ∀ v ∈ act, ∀ i : Fin 5, v ∉ tOf i → 6 - 2 * d3 v + (N3 v ∩ S5 i).card ≤ avail v i)
    (s : Fin 13) (hs_act : s ∈ act)
    (A6 A5 : Finset (Fin 13))
    (hA6_sub : A6 ⊆ act) (hA6_c : A6.card = min act.card 4)
    (hA5_sub : A5 ⊆ act) (hA5_c : A5.card = min act.card 5)
    (hD01_A6 : D0 ∪ D1 ⊆ A6) (hD01_A5 : D0 ∪ D1 ⊆ A5) (hcov_A56 : act ⊆ A6 ∪ A5)
    (rem : Fin 13 → ℕ)
    (hrem_def : ∀ v, rem v = if v ∈ act then 7 - 2 * d3 v - (if v = s then 1 else 0) - (if v ∈ A6 then 1 else 0) - (if v ∈ A5 then 1 else 0) else 0)
    (forbid : Fin 13 → Finset (Fin 5))
    (hforb_def : ∀ v ∈ Vout, forbid v = Finset.univ.filter fun i : Fin 5 => v ∈ tOf i)
    (Sch : Fin 13 → Finset (Fin 5))
    (hSch_c : ∀ v, (Sch v).card = rem v)
    (hSch_disj : ∀ v, Disjoint (Sch v) (forbid v))
    (hload_le3 : ∀ i : Fin 5, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card ≤ 3)
    (hcut : ∀ c_hi c_lo : Fin 5,
      (Finset.univ.filter fun i : Fin 13 => c_lo ∈ Sch i).card + 2 ≤
        (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card →
      ∃ R : Finset (Fin 5), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card - 1 ≤
          (Finset.univ.filter fun i : Fin 13 => c ∈ Sch i).card) ∧
        (∀ c ∈ R, ∀ i : Fin 13, c ∈ Sch i → ∀ c' ∉ R, c' ∈ Sch i ∨ c' ∈ forbid i))
    (key : Fin 5 → ℕ)
    (hkey_def : ∀ i : Fin 5, key i = (((Finset.univ.filter fun v : Fin 13 => i ∈ Sch v) ∩ D2).filter fun v => avail v i = 2).card)
    (ord : Equiv.Perm (Fin 5))
    (hord_load : ∀ i j : Fin 5, i ≤ j → (Finset.univ.filter fun v : Fin 13 => ord j ∈ Sch v).card ≤ (Finset.univ.filter fun v : Fin 13 => ord i ∈ Sch v).card)
    (hord_key : ∀ i j : Fin 5, i ≤ j →
      (Finset.univ.filter fun v : Fin 13 => ord i ∈ Sch v).card = (Finset.univ.filter fun v : Fin 13 => ord j ∈ Sch v).card →
      key (ord j) ≤ key (ord i))
    (t : Fin 5) :
    ((Finset.univ.filter fun v : Fin 13 => ord t ∈ Sch v).filter fun v =>
      avail v (ord t) - (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ 1).card ≤ 1 := by
  let A_of : Fin 5 → Finset (Fin 13) := fun i => Finset.univ.filter fun v : Fin 13 => i ∈ Sch v
  let load : Fin 5 → ℕ := fun i => (A_of i).card
  let past : Fin 13 → Fin 5 → ℕ := fun v s0 => (Finset.univ.filter fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v).card
  have hH_act_part : H ∪ act = Vout ∧ Disjoint H act := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by rw [hH_def] at h1; rw [hact_def] at h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega⟩
    ext v; rw [hH_def, hact_def]; simp only [mem_union, mem_filter]; constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv; by_cases h3 : 3 ≤ d3 v; exact Or.inl ⟨hv, h3⟩; exact Or.inr ⟨hv, by omega⟩
  have hH_act_c : H.card + act.card = 6 := by
    have := card_union_of_disjoint hH_act_part.2; rw [hH_act_part.1, hVout_c] at this; omega
  have hact_sub_Vout : act ⊆ Vout := by rw [hact_def]; exact filter_subset _ _
  have hD0_d : ∀ v ∈ D0, d3 v = 0 := fun v hv => by rw [hD0_def] at hv; exact (mem_filter.mp hv).2
  have hD1_d : ∀ v ∈ D1, d3 v = 1 := fun v hv => by rw [hD1_def] at hv; exact (mem_filter.mp hv).2
  have hD2_d : ∀ v ∈ D2, d3 v = 2 := fun v hv => by rw [hD2_def] at hv; exact (mem_filter.mp hv).2
  have hD2_V : ∀ v ∈ D2, v ∈ Vout := fun v hv => by rw [hD2_def] at hv; exact (mem_filter.mp hv).1
  have hact_part : D0 ∪ D1 ∪ D2 = act ∧ Disjoint D0 D1 ∧ Disjoint (D0 ∪ D1) D2 := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by have := hD0_d v h1; have := hD1_d v h2; omega,
      Finset.disjoint_left.mpr fun v h1 h2 => by rcases mem_union.mp h1 with h0 | h1'; have := hD0_d v h0; have := hD2_d v h2; omega; have := hD1_d v h1'; have := hD2_d v h2; omega⟩
    ext v; rw [hD0_def, hD1_def, hD2_def, hact_def]; simp only [mem_union, mem_filter]; constructor
    · rintro ((⟨hv, h0⟩ | ⟨hv, h1⟩) | ⟨hv, h2⟩) <;> exact ⟨hv, by omega⟩
    · rintro ⟨hv, hd⟩; have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h0 | h1 | h2; exact Or.inl (Or.inl ⟨hv, h0⟩); exact Or.inl (Or.inr ⟨hv, h1⟩); exact Or.inr ⟨hv, h2⟩
  have hact_c_sum : D0.card + D1.card + D2.card = act.card := by
    have h1 := card_union_of_disjoint hact_part.2.2; rw [hact_part.1, card_union_of_disjoint hact_part.2.1] at h1; omega
  have hA_sub_act : ∀ c : Fin 5, A_of c ⊆ act := fun c v hv => by
    by_contra hna; have h0 : (Sch v).card = 0 := by rw [hSch_c v, hrem_def v, if_neg hna]
    have := card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩; omega
  have hpast_le_rem : ∀ v : Fin 13, ∀ s0 : Fin 5, ord s0 ∈ Sch v → past v s0 + 1 ≤ rem v := fun v s0 hvS => by
    have hsub : insert s0 (Finset.univ.filter fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v) ⊆ Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, hvS⟩) (fun t' ht' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩)
    have hnt : s0 ∉ Finset.univ.filter (fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v) := fun h => by have := (mem_filter.mp h).2.1; omega
    have hbij : (Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v).card = rem v := by
      have himg : (Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v).image ord = Sch v := by
        ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨t', ht', heq⟩ => heq ▸ ht', fun hc => ⟨ord.symm c, by simpa using hc, by simp⟩⟩
      rw [← card_image_of_injective _ ord.injective, himg, hSch_c v]
    have := card_le_card hsub; rw [card_insert_of_notMem hnt, hbij] at this; exact this
  -- Every v ∈ A_of (ord t) with score <= 1 lies in D2 \ (A6 ∩ A5) with avail = 2 and past = 1!
  have hlow_props : ∀ v ∈ A_of (ord t), avail v (ord t) - past v t ≤ 1 →
      v ∈ D2 ∧ v ∉ A6 ∩ A5 ∧ avail v (ord t) = 2 ∧ past v t = 1 ∧ rem v = 2 := fun v hv hsc1 => by
    have hvS := (mem_filter.mp hv).2; have hvact := hA_sub_act (ord t) hv; have hvV := hact_sub_Vout hvact
    have hvnt : v ∉ tOf (ord t) := fun hvt => Finset.disjoint_left.mp (hSch_disj v) hvS (by rw [hforb_def v hvV]; exact mem_filter.mpr ⟨mem_univ _, hvt⟩)
    have hav := havail_ge v hvact (ord t) hvnt
    have hp := hpast_le_rem v t hvS
    have hd : d3 v ≤ 2 := by rw [hact_def] at hvact; exact (mem_filter.mp hvact).2
    have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
    rcases this with h0 | h1 | h2
    · have hv01 : v ∈ D0 ∪ D1 := mem_union_left _ (hD0_def.symm ▸ mem_filter.mpr ⟨hvV, h0⟩)
      rw [hrem_def v, if_pos hvact, h0, if_pos (hD01_A6 hv01), if_pos (hD01_A5 hv01)] at hp; rw [h0] at hav; split_ifs at hp <;> omega
    · have hv01 : v ∈ D0 ∪ D1 := mem_union_right _ (hD1_def.symm ▸ mem_filter.mpr ⟨hvV, h1⟩)
      rw [hrem_def v, if_pos hvact, h1, if_pos (hD01_A6 hv01), if_pos (hD01_A5 hv01)] at hp; rw [h1] at hav; split_ifs at hp <;> omega
    · have hv2 : v ∈ D2 := hD2_def.symm ▸ mem_filter.mpr ⟨hvV, h2⟩
      rw [h2] at hav
      have hrem_le2 : rem v ≤ 2 := by
        rw [hrem_def v, if_pos hvact, h2]
        rcases mem_union.mp (hcov_A56 hvact) with h6 | h5
        · rw [if_pos h6]; split_ifs <;> omega
        · rw [if_pos h5]; split_ifs <;> omega
      have hrem2 : rem v = 2 := by omega
      have hn56 : v ∉ A6 ∩ A5 := fun h56 => by
        rw [hrem_def v, if_pos hvact, h2, if_pos (mem_inter.mp h56).1, if_pos (mem_inter.mp h56).2] at hrem2
        split_ifs at hrem2 <;> omega
      exact ⟨hv2, hn56, by omega, by omega, hrem2⟩
  by_cases hact5 : act.card ≤ 5
  · -- act.card <= 5 -> A5 = act -> D2 \ (A6 ∩ A5) = D2 \ A6 ⊆ act \ A6 (size <= 1)!
    have hA5_eq : A5 = act := eq_of_subset_of_card_le hA5_sub (by rw [hA5_c]; omega)
    have hsub : ((A_of (ord t)).filter fun v => avail v (ord t) - past v t ≤ 1) ⊆ act \ A6 := fun v hv => by
      have hp := hlow_props v (mem_filter.mp hv).1 (mem_filter.mp hv).2
      exact mem_sdiff.mpr ⟨hA_sub_act (ord t) (mem_filter.mp hv).1, fun h6 => hp.2.1 (mem_inter.mpr ⟨h6, hA5_eq.symm ▸ hA_sub_act (ord t) (mem_filter.mp hv).1⟩)⟩
    exact (card_le_card hsub).trans (by rw [card_sdiff_of_subset hA6_sub, hA6_c]; omega)
  · -- act.card = 6 (H = ∅): assume >= 2 low vertices u, v ∈ A_of (ord t)!
    have hact6 : act.card = 6 := by omega
    have hH0 : H.card = 0 := by omega
    have hact_eq_Vout : act = Vout := eq_of_subset_of_card_le hact_sub_Vout (by rw [hact6, hVout_c])
    have hsum_act_d3 : ∑ v ∈ Vout, d3 v = D1.card + 2 * D2.card := by
      rw [← hact_eq_Vout, ← hact_part.1, sum_union hact_part.2.2, sum_union hact_part.2.1, sum_eq_zero hD0_d, zero_add]
      have h1 : ∑ v ∈ D1, d3 v = D1.card := by
        calc _ = ∑ _v ∈ D1, 1 := sum_congr rfl hD1_d
          _ = D1.card := by rw [sum_const, smul_eq_mul, mul_one]
      have h2 : ∑ v ∈ D2, d3 v = 2 * D2.card := by
        calc _ = ∑ _v ∈ D2, 2 := sum_congr rfl hD2_d
          _ = 2 * D2.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    have hD01_le1 : D0.card + D1.card ≤ 1 := by
      have hnot_02 : ¬ (D0.card = 0 ∧ D1.card = 2) := fun ⟨_, h1⟩ => hnot112222 ⟨hact6, h1, by omega⟩
      omega
    by_contra hgt1; push Not at hgt1
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hgt1
    have huA := (mem_filter.mp hu).1; have huP := hlow_props u huA (mem_filter.mp hu).2
    have hvA := (mem_filter.mp hv).1; have hvP := hlow_props v hvA (mem_filter.mp hv).2
    -- Neither u nor v is in tOf (ord t), and N3 u ∩ tOf (ord t) = ∅, N3 v ∩ tOf (ord t) = ∅!
    have hu_nt : u ∉ tOf (ord t) := fun h => Finset.disjoint_left.mp (hSch_disj u) (mem_filter.mp huA).2 (by rw [hforb_def u (hD2_V u huP.1)]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
    have hv_nt : v ∉ tOf (ord t) := fun h => Finset.disjoint_left.mp (hSch_disj v) (mem_filter.mp hvA).2 (by rw [hforb_def v (hD2_V v hvP.1)]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
    have hu_noN3 : ∀ x ∈ tOf (ord t), ∀ e ∈ Out, u ∈ e → x ∉ e := fun x hx e he hue hxe => by
      have hne : x ≠ u := fun h' => hu_nt (h' ▸ hx)
      have hxN : x ∈ N3 u := (hN3_mem u (hD2_V u huP.1) x).mpr ⟨hne, e, he, hue, hxe⟩
      have hpos : 1 ≤ (N3 u ∩ S5 (ord t)).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxN, hS5_tOf (ord t) hx⟩⟩
      have hav := havail_ge u (hA_sub_act (ord t) huA) (ord t) hu_nt; rw [hD2_d u huP.1, huP.2.2.1] at hav; omega
    have hv_noN3 : ∀ x ∈ tOf (ord t), ∀ e ∈ Out, v ∈ e → x ∉ e := fun x hx e he hve hxe => by
      have hne : x ≠ v := fun h' => hv_nt (h' ▸ hx)
      have hxN : x ∈ N3 v := (hN3_mem v (hD2_V v hvP.1) x).mpr ⟨hne, e, he, hve, hxe⟩
      have hpos : 1 ≤ (N3 v ∩ S5 (ord t)).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxN, hS5_tOf (ord t) hx⟩⟩
      have hav := havail_ge v (hA_sub_act (ord t) hvA) (ord t) hv_nt; rw [hD2_d v hvP.1, hvP.2.2.1] at hav; omega
    -- Key linearity fact: ANY edge e0 ∈ Out with >= 2 vertices of D2 in e0 ∩ Vout CANNOT have 2 vertices of D2 avoiding N3(e0)!
    have hno_2D2 : ∀ e0 ∈ Out, (e0 ∩ D2).card ≤ 1 ∨ ¬ (∃ a ∈ D2, ∃ b ∈ D2, a ≠ b ∧ a ∉ e0 ∧ b ∉ e0 ∧
        (∀ x ∈ e0, ∀ e ∈ Out, a ∈ e → x ∉ e) ∧ (∀ x ∈ e0, ∀ e ∈ Out, b ∈ e → x ∉ e)) := by
      intro e0 he0
      by_cases hle1 : (e0 ∩ D2).card ≤ 1; exact Or.inl hle1
      right; rintro ⟨a, haD2, b, hbD2, hab, hant, hbnt, haN, hbN⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < (e0 ∩ D2).card)
      have hx0 := (mem_inter.mp hx).1; have hxD2 := (mem_inter.mp hx).2
      have hy0 := (mem_inter.mp hy).1; have hyD2 := (mem_inter.mp hy).2
      obtain ⟨ex, hex⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨he0, hx0⟩), hd_Out_eq x (hD2_V x hxD2), hD2_d x hxD2]; decide : 0 < ((Out.filter fun e => x ∈ e).erase e0).card)
      obtain ⟨ey, hey⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨he0, hy0⟩), hd_Out_eq y (hD2_V y hyD2), hD2_d y hyD2]; decide : 0 < ((Out.filter fun e => y ∈ e).erase e0).card)
      have hex_ne := (mem_erase.mp hex).1; have hexO := (mem_filter.mp (mem_erase.mp hex).2).1; have hx_ex := (mem_filter.mp (mem_erase.mp hex).2).2
      have hey_ne := (mem_erase.mp hey).1; have heyO := (mem_filter.mp (mem_erase.mp hey).2).1; have hy_ey := (mem_filter.mp (mem_erase.mp hey).2).2
      have hexy : ex ≠ ey := fun h' => by
        have hsub : ({x, y} : Finset (Fin 13)) ⊆ e0 ∩ ex :=
          insert_subset (mem_inter.mpr ⟨hx0, hx_ex⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy0, h' ▸ hy_ey⟩))
        have := (card_le_card hsub).trans (hlin_Out e0 he0 ex hexO hex_ne.symm); rw [card_pair hxy] at this; omega
      let Rem := Out \ {e0, ex, ey}
      have hRem_c : Rem.card = 2 := by
        rw [card_sdiff_of_subset (insert_subset he0 (insert_subset hexO (singleton_subset_iff.mpr heyO))),
          card_insert_of_notMem (by simp [hex_ne.symm, hey_ne.symm]), card_pair hexy, hOut5]
      have hsub_a : Out.filter (fun e => a ∈ e) ⊆ Rem := fun e he => mem_sdiff.mpr ⟨(mem_filter.mp he).1, by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h' => hant (h' ▸ (mem_filter.mp he).2), fun h' => haN x hx0 ex hexO (h' ▸ (mem_filter.mp he).2) hx_ex,
               fun h' => haN y hy0 ey heyO (h' ▸ (mem_filter.mp he).2) hy_ey⟩⟩
      have hsub_b : Out.filter (fun e => b ∈ e) ⊆ Rem := fun e he => mem_sdiff.mpr ⟨(mem_filter.mp he).1, by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h' => hbnt (h' ▸ (mem_filter.mp he).2), fun h' => hbN x hx0 ex hexO (h' ▸ (mem_filter.mp he).2) hx_ex,
               fun h' => hbN y hy0 ey heyO (h' ▸ (mem_filter.mp he).2) hy_ey⟩⟩
      have hEqa : Out.filter (fun e => a ∈ e) = Rem := eq_of_subset_of_card_le hsub_a (by rw [hd_Out_eq a (hD2_V a haD2), hD2_d a haD2, hRem_c])
      have hEqb : Out.filter (fun e => b ∈ e) = Rem := eq_of_subset_of_card_le hsub_b (by rw [hd_Out_eq b (hD2_V b hbD2), hD2_d b hbD2, hRem_c])
      obtain ⟨r1, r2, hr12, hRem_eq⟩ := card_eq_two.mp hRem_c
      have hr1 := hRem_eq ▸ mem_insert_self r1 {r2}; have hr2 := hRem_eq ▸ mem_insert_of_mem (mem_singleton_self r2)
      have hsub2 : ({a, b} : Finset (Fin 13)) ⊆ r1 ∩ r2 :=
        insert_subset
          (mem_inter.mpr ⟨(mem_filter.mp (show r1 ∈ Out.filter (fun e => a ∈ e) from hEqa.symm ▸ hr1)).2,
                          (mem_filter.mp (show r2 ∈ Out.filter (fun e => a ∈ e) from hEqa.symm ▸ hr2)).2⟩)
          (singleton_subset_iff.mpr
            (mem_inter.mpr ⟨(mem_filter.mp (show r1 ∈ Out.filter (fun e => b ∈ e) from hEqb.symm ▸ hr1)).2,
                            (mem_filter.mp (show r2 ∈ Out.filter (fun e => b ∈ e) from hEqb.symm ▸ hr2)).2⟩))
      have := (card_le_card hsub2).trans (hlin_Out r1 (mem_sdiff.mp hr1).1 r2 (mem_sdiff.mp hr2).1 hr12)
      rw [card_pair hab] at this; omega
    -- Apply hno_2D2 to tOf (ord t)!
    have ht_D2_le1 : (tOf (ord t) ∩ D2).card ≤ 1 :=
      (hno_2D2 (tOf (ord t)) (htOf_Out (ord t))).resolve_right fun h => h ⟨u, huP.1, v, hvP.1, huv, hu_nt, hv_nt, hu_noN3, hv_noN3⟩
    -- Since |tOf (ord t) ∩ Vout| >= 2 and |D0| + |D1| <= 1, we MUST have D0 = 0, D1 = {y} (card 1), D2.card = 5, and y ∈ tOf (ord t)!
    have hD1_1 : D1.card = 1 ∧ D0.card = 0 := by
      have hsub : tOf (ord t) ∩ Vout ⊆ (tOf (ord t) ∩ D2) ∪ D1 := fun z hz => by
        have hzV := (mem_inter.mp hz).2; have hzt := (mem_inter.mp hz).1
        rcases mem_union.mp (hact_part.1.symm ▸ (hact_eq_Vout.symm ▸ hzV)) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1
          · have : 1 ≤ d3 z := by rw [← hd_Out_eq z hzV]; exact card_pos.mpr ⟨tOf (ord t), mem_filter.mpr ⟨htOf_Out (ord t), hzt⟩⟩
            have := hD0_d z h0; omega
          · exact mem_union_right _ h1
        · exact mem_union_left _ (mem_inter.mpr ⟨hzt, h2⟩)
      have hc := (card_le_card hsub).trans (card_union_le _ _)
      have hge2 := ht_ge2 (tOf (ord t)) (htOf_Out (ord t)); omega
    obtain ⟨y, hy_eq⟩ := card_eq_one.mp hD1_1.1
    have hyD1 : y ∈ D1 := hy_eq ▸ mem_singleton_self y
    have hyV : y ∈ Vout := by rw [hD1_def] at hyD1; exact (mem_filter.mp hyD1).1
    have hyd1 : d3 y = 1 := hD1_d y hyD1
    have hy_in_t : y ∈ tOf (ord t) := by
      by_contra hny
      have hsub : tOf (ord t) ∩ Vout ⊆ tOf (ord t) ∩ D2 := fun z hz => by
        have hzV := (mem_inter.mp hz).2; have hzt := (mem_inter.mp hz).1
        rcases mem_union.mp (hact_part.1.symm ▸ (hact_eq_Vout.symm ▸ hzV)) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1
          · have := card_pos.mpr ⟨z, h0⟩; omega
          · exact absurd (mem_singleton.mp (hy_eq ▸ h1) ▸ hzt) hny
        · exact mem_inter.mpr ⟨hzt, h2⟩
      have := card_le_card hsub; have := ht_ge2 (tOf (ord t)) (htOf_Out (ord t)); omega
    -- UNIQUE edge containing y is tOf (ord t) -> NO other color i ≠ ord t can have key i >= 2!
    have hkey_t_ge2 : 2 ≤ key (ord t) := by
      rw [hkey_def (ord t)]
      have hsub : ({u, v} : Finset (Fin 13)) ⊆ (A_of (ord t) ∩ D2).filter fun w => avail w (ord t) = 2 :=
        insert_subset (mem_filter.mpr ⟨mem_inter.mpr ⟨huA, huP.1⟩, huP.2.2.1⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hvP.1⟩, hvP.2.2.1⟩))
      have := card_le_card hsub; rw [card_pair huv] at this; exact this
    have hkey_other_le1 : ∀ c : Fin 5, c ≠ ord t → key c ≤ 1 := fun c hcne => by
      by_contra hge2; push Not at hge2; rw [hkey_def c] at hge2
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hge2
      have haA := (mem_inter.mp (mem_filter.mp ha).1).1; have haD2 := (mem_inter.mp (mem_filter.mp ha).1).2; have ha2 := (mem_filter.mp ha).2
      have hbA := (mem_inter.mp (mem_filter.mp hb).1).1; have hbD2 := (mem_inter.mp (mem_filter.mp hb).1).2; have hb2 := (mem_filter.mp hb).2
      have hant : a ∉ tOf c := fun h => Finset.disjoint_left.mp (hSch_disj a) (mem_filter.mp haA).2 (by rw [hforb_def a (hD2_V a haD2)]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
      have hbnt : b ∉ tOf c := fun h => Finset.disjoint_left.mp (hSch_disj b) (mem_filter.mp hbA).2 (by rw [hforb_def b (hD2_V b hbD2)]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
      have haN : ∀ x ∈ tOf c, ∀ e ∈ Out, a ∈ e → x ∉ e := fun x hx e he hae hxe => by
        have hpos : 1 ≤ (N3 a ∩ S5 c).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨(hN3_mem a (hD2_V a haD2) x).mpr ⟨fun h' => hant (h' ▸ hx), e, he, hae, hxe⟩, hS5_tOf c hx⟩⟩
        have hav := havail_ge a (hA_sub_act c haA) c hant; rw [hD2_d a haD2, ha2] at hav; omega
      have hbN : ∀ x ∈ tOf c, ∀ e ∈ Out, b ∈ e → x ∉ e := fun x hx e he hbe hxe => by
        have hpos : 1 ≤ (N3 b ∩ S5 c).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨(hN3_mem b (hD2_V b hbD2) x).mpr ⟨fun h' => hbnt (h' ▸ hx), e, he, hbe, hxe⟩, hS5_tOf c hx⟩⟩
        have hav := havail_ge b (hA_sub_act c hbA) c hbnt; rw [hD2_d b hbD2, hb2] at hav; omega
      have hc_le1 : (tOf c ∩ D2).card ≤ 1 := (hno_2D2 (tOf c) (htOf_Out c)).resolve_right fun h => h ⟨a, haD2, b, hbD2, hab, hant, hbnt, haN, hbN⟩
      have hy_nc : y ∉ tOf c := fun hyc => by
        have h1 : (Out.filter fun e => y ∈ e).card = 1 := by rw [hd_Out_eq y hyV, hyd1]
        exact hcne (htOf_inj (card_le_one.mp (le_of_eq h1) (tOf c) (mem_filter.mpr ⟨htOf_Out c, hyc⟩) (tOf (ord t)) (mem_filter.mpr ⟨htOf_Out (ord t), hy_in_t⟩)))
      have hsub : tOf c ∩ Vout ⊆ tOf c ∩ D2 := fun z hz => by
        have hzV := (mem_inter.mp hz).2; have hzt := (mem_inter.mp hz).1
        rcases mem_union.mp (hact_part.1.symm ▸ (hact_eq_Vout.symm ▸ hzV)) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1; have := card_pos.mpr ⟨z, h0⟩; omega
          exact absurd (mem_singleton.mp (hy_eq ▸ h1) ▸ hzt) hy_nc
        · exact mem_inter.mpr ⟨hzt, h2⟩
      have := card_le_card hsub; have := ht_ge2 (tOf c) (htOf_Out c); omega
    -- Since past u t = 1, t >= 1 -> ord 0 ≠ ord t -> key (ord 0) <= 1 < 2 <= key (ord t) -> load (ord t) < load (ord 0)!
    have ht_pos : 1 ≤ t.1 := by
      by_contra h0; push Not at h0
      have hp0 : past u t = 0 := by rw [card_eq_zero, filter_eq_empty_iff]; intro t' _ h'; omega
      omega
    have h0_ne_t : ord 0 ≠ ord t := fun h => by have := ord.injective h; have : (0 : Fin 5).1 = t.1 := congrArg Fin.val this; omega
    have hlt_ld : load (ord t) < load (ord 0) := by
      have hle := hord_load 0 t (Fin.zero_le t); change load (ord t) ≤ load (ord 0) at hle
      by_contra hge; have heq : load (ord 0) = load (ord t) := by omega
      have hk := hord_key 0 t (Fin.zero_le t) heq; have hk0 := hkey_other_le1 (ord 0) h0_ne_t; omega
    have hldt_ge2 : 2 ≤ load (ord t) := by
      have hsub : ({u, v} : Finset (Fin 13)) ⊆ A_of (ord t) := insert_subset huA (singleton_subset_iff.mpr hvA)
      have := card_le_card hsub; rw [card_pair huv] at this; exact this
    have hld0_3 : load (ord 0) = 3 := by have := hload_le3 (ord 0); change load (ord 0) ≤ 3 at this; omega
    have hldt_2 : load (ord t) = 2 := by omega
    -- Now sum rem = 10 -> loads = (3, 2, 2, 2, 1) -> ord t = ord 1 (since key (ord 1) >= key (ord t) >= 2 if load (ord 1) = 2)!
    have hD2_5 : D2.card = 5 := by omega
    have hsum10 : ∑ i : Fin 5, load i = 10 := by
      rw [sum_load_eq_sum_need Sch rem hSch_c]
      have hsub : ∑ w : Fin 13, rem w = ∑ w ∈ act, rem w := (sum_subset (subset_univ act) fun w _ hw => by rw [hrem_def w, if_neg hw]).symm
      rw [hsub]
      have hpt : ∀ w ∈ act, rem w + (if w = s then 1 else 0) + (if w ∈ A6 then 1 else 0) + (if w ∈ A5 then 1 else 0) + 2 * d3 w = 7 := fun w hw => by
        rw [hrem_def w, if_pos hw]; have hd : d3 w ≤ 2 := by rw [hact_def] at hw; exact (mem_filter.mp hw).2
        have : d3 w = 0 ∨ d3 w = 1 ∨ d3 w = 2 := by omega
        rcases this with h0 | h1 | h2; rw [h0]; split_ifs <;> omega; rw [h1]; split_ifs <;> omega; rw [h2]; split_ifs <;> omega
      have htot : ∑ w ∈ act, (rem w + (if w = s then 1 else 0) + (if w ∈ A6 then 1 else 0) + (if w ∈ A5 then 1 else 0) + 2 * d3 w) = 42 := by
        calc _ = ∑ _w ∈ act, 7 := sum_congr rfl hpt
          _ = 42 := by rw [sum_const, smul_eq_mul, hact6]
      simp only [sum_add_distrib, ← mul_sum] at htot
      have hs1 : (∑ w ∈ act, if w = s then 1 else 0) = 1 := by
        rw [← card_filter]
        have heq : act.filter (· = s) = {s} := by
          ext w; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hs_act, h⟩⟩
        rw [heq, card_singleton]
      have hA6_1 : (∑ w ∈ act, if w ∈ A6 then 1 else 0) = 4 := by
        rw [← card_filter]; have heq : act.filter (· ∈ A6) = A6 := by ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA6_sub h
        rw [heq, hA6_c, hact6]; decide
      have hA5_1 : (∑ w ∈ act, if w ∈ A5 then 1 else 0) = 5 := by
        rw [← card_filter]; have heq : act.filter (· ∈ A5) = A5 := by ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA5_sub h
        rw [heq, hA5_c, hact6]; decide
      rw [hs1, hA6_1, hA5_1, hact_eq_Vout, hsum_act_d3, hD1_1.1, hD2_5] at htot
      rw [hact_eq_Vout]; omega
    have htot5 : load (ord 0) + load (ord 1) + load (ord 2) + load (ord 3) + load (ord 4) = 10 := by
      rw [← hsum10, ← Equiv.sum_comp ord load, Fin.sum_univ_five]
    have hld4_le1 : load (ord 4) ≤ 1 := by
      have h12 := hord_load 1 2 (by decide); have h23 := hord_load 2 3 (by decide); have h34 := hord_load 3 4 (by decide)
      change load (ord 2) ≤ load (ord 1) at h12; change load (ord 3) ≤ load (ord 2) at h23; change load (ord 4) ≤ load (ord 3) at h34; omega
    -- Wait: in this graph (1, 2, 2, 2, 2, 2) with y ∈ tOf (ord t) and u, v avoiding N3(tOf (ord t)):
    -- Let us deduce the EXACT 5-edge structure!
    -- tOf (ord t) ∩ Vout = {y, x} (size 2, x ∈ D2). x has a unique other edge ex ≠ tOf (ord t) (u, v ∉ ex).
    -- Remaining 3 edges R3 = Out \ {tOf (ord t), ex} cover u (deg 2) and v (deg 2), so u and v share e_uv ∈ R3,
    -- u has e_u ∈ R3, v has e_v ∈ R3 (so R3 = {e_uv, e_u, e_v})!
    -- AND sum_Vout d3 = 11 -> ONE edge has size 3 in Vout, FOUR have size 2!
    -- Look at {w1, w2} = D2 \ {x, u, v}: e_u, e_v, ex all hit {w1, w2} (avoiding each other's endpoints),
    -- and EVERY edge e ∈ Out has: if load(ord 4) <= 1, let us use hcut (ord 0) (ord 4)!
    obtain ⟨x, hx_eq⟩ := card_eq_one.mp (by
      have hsub1 : (tOf (ord t) ∩ Vout).erase y ⊆ tOf (ord t) ∩ D2 := fun z hz => by
        have hzV := (mem_inter.mp (mem_erase.mp hz).2).2; have hzt := (mem_inter.mp (mem_erase.mp hz).2).1
        rcases mem_union.mp (hact_part.1.symm ▸ (hact_eq_Vout.symm ▸ hzV)) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1; have := card_pos.mpr ⟨z, h0⟩; omega
          exact absurd (mem_singleton.mp (hy_eq ▸ h1)) (mem_erase.mp hz).1
        · exact mem_inter.mpr ⟨hzt, h2⟩
      have hc := card_le_card hsub1; rw [card_erase_of_mem (mem_inter.mpr ⟨hy_in_t, hyV⟩)] at hc
      have hge2 := ht_ge2 (tOf (ord t)) (htOf_Out (ord t)); omega : (tOf (ord t) ∩ D2).card = 1)
    have hxm : x ∈ tOf (ord t) ∩ D2 := hx_eq ▸ mem_singleton_self x
    have hx_t := (mem_inter.mp hxm).1; have hxD2 := (mem_inter.mp hxm).2
    have hxy : x ≠ y := fun h' => Finset.disjoint_left.mp hact_part.2.2 (mem_union_right _ hyD1) (h' ▸ hxD2)
    have ht_eq_yx : tOf (ord t) ∩ Vout = {y, x} := eq_of_subset_of_card_le (fun z hz => by
      by_cases hzy : z = y; exact hzy ▸ mem_insert_self _ _
      have hzD2 : z ∈ D2 := by
        rcases mem_union.mp (hact_part.1.symm ▸ (hact_eq_Vout.symm ▸ (mem_inter.mp hz).2)) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1; have := card_pos.mpr ⟨z, h0⟩; omega; exact absurd (mem_singleton.mp (hy_eq ▸ h1)) hzy
        · exact h2
      exact mem_insert_of_mem (mem_singleton.mpr (mem_singleton.mp (hx_eq ▸ mem_inter.mpr ⟨(mem_inter.mp hz).1, hzD2⟩))))
      (by rw [card_pair hxy.symm]; exact ht_ge2 (tOf (ord t)) (htOf_Out (ord t)))
    -- x has a unique other edge ex ≠ tOf (ord t) (so cx ≠ ord t with tOf cx = ex)!
    obtain ⟨ex, hex_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨htOf_Out (ord t), hx_t⟩), hd_Out_eq x (hD2_V x hxD2), hD2_d x hxD2] : ((Out.filter fun e => x ∈ e).erase (tOf (ord t))).card = 1)
    have hex_m : ex ∈ (Out.filter fun e => x ∈ e).erase (tOf (ord t)) := hex_eq ▸ mem_singleton_self ex
    have hex_ne := (mem_erase.mp hex_m).1; have hexO := (mem_filter.mp (mem_erase.mp hex_m).2).1; have hx_ex := (mem_filter.mp (mem_erase.mp hex_m).2).2
    have hu_nex : u ∉ ex := fun h => hu_noN3 x hx_t ex hexO h hx_ex
    have hv_nex : v ∉ ex := fun h => hv_noN3 x hx_t ex hexO h hx_ex
    have hy_nex : y ∉ ex := fun h => by
      have h1 : (Out.filter fun e => y ∈ e).card = 1 := by rw [hd_Out_eq y hyV, hyd1]
      exact hex_ne (card_le_one.mp (le_of_eq h1) ex (mem_filter.mpr ⟨hexO, h⟩) (tOf (ord t)) (mem_filter.mpr ⟨htOf_Out (ord t), hy_in_t⟩))
    -- Remaining 3 edges R3 = Out \ {tOf (ord t), ex}: u and v each have 2 edges in R3, so u and v share e_uv ∈ R3, and have unique e_u, e_v ∈ R3!
    let R3 := Out \ {tOf (ord t), ex}
    have hR3_c : R3.card = 3 := by rw [card_sdiff_of_subset (insert_subset (htOf_Out (ord t)) (singleton_subset_iff.mpr hexO)), card_pair hex_ne.symm, hOut5]
    have hOu_sub : Out.filter (fun e => u ∈ e) ⊆ R3 := fun e he => mem_sdiff.mpr ⟨(mem_filter.mp he).1, by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h' => hu_nt (h' ▸ (mem_filter.mp he).2), fun h' => hu_nex (h' ▸ (mem_filter.mp he).2)⟩⟩
    have hOv_sub : Out.filter (fun e => v ∈ e) ⊆ R3 := fun e he => mem_sdiff.mpr ⟨(mem_filter.mp he).1, by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h' => hv_nt (h' ▸ (mem_filter.mp he).2), fun h' => hv_nex (h' ▸ (mem_filter.mp he).2)⟩⟩
    have huv_inter_c : ((Out.filter fun e => u ∈ e) ∩ (Out.filter fun e => v ∈ e)).card = 1 := by
      have h1 := card_union_add_card_inter (Out.filter fun e => u ∈ e) (Out.filter fun e => v ∈ e)
      have hle3 : ((Out.filter fun e => u ∈ e) ∪ (Out.filter fun e => v ∈ e)).card ≤ 3 := (card_le_card (union_subset hOu_sub hOv_sub)).trans (le_of_eq hR3_c)
      have hle1 : ((Out.filter fun e => u ∈ e) ∩ (Out.filter fun e => v ∈ e)).card ≤ 1 := by
        by_contra hgt; obtain ⟨e1, h1', e2, h2', hne⟩ := one_lt_card.mp (by omega : 1 < ((Out.filter fun e => u ∈ e) ∩ (Out.filter fun e => v ∈ e)).card)
        have hsub : ({u, v} : Finset (Fin 13)) ⊆ e1 ∩ e2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp h1').1).2, (mem_filter.mp (mem_inter.mp h2').1).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp h1').2).2, (mem_filter.mp (mem_inter.mp h2').2).2⟩))
        have := (card_le_card hsub).trans (hlin_Out e1 (mem_filter.mp (mem_inter.mp h1').1).1 e2 (mem_filter.mp (mem_inter.mp h2').1).1 hne)
        rw [card_pair huv] at this; omega
      rw [hd_Out_eq u (hD2_V u huP.1), hD2_d u huP.1, hd_Out_eq v (hD2_V v hvP.1), hD2_d v hvP.1] at h1; omega
    obtain ⟨e_uv, heuv_eq⟩ := card_eq_one.mp huv_inter_c
    have heuv_m := heuv_eq ▸ mem_singleton_self e_uv
    have heuvO := (mem_filter.mp (mem_inter.mp heuv_m).1).1; have hu_uv := (mem_filter.mp (mem_inter.mp heuv_m).1).2; have hv_uv := (mem_filter.mp (mem_inter.mp heuv_m).2).2
    have heuv_R3 : e_uv ∈ R3 := hOu_sub (mem_inter.mp heuv_m).1
    obtain ⟨e_u, heu_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_inter.mp heuv_m).1, hd_Out_eq u (hD2_V u huP.1), hD2_d u huP.1] : ((Out.filter fun e => u ∈ e).erase e_uv).card = 1)
    obtain ⟨e_v, hev_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_inter.mp heuv_m).2, hd_Out_eq v (hD2_V v hvP.1), hD2_d v hvP.1] : ((Out.filter fun e => v ∈ e).erase e_uv).card = 1)
    have heu_m := heu_eq ▸ mem_singleton_self e_u; have hev_m := hev_eq ▸ mem_singleton_self e_v
    have heu_ne := (mem_erase.mp heu_m).1; have heuO := (mem_filter.mp (mem_erase.mp heu_m).2).1; have hu_u := (mem_filter.mp (mem_erase.mp heu_m).2).2
    have hev_ne := (mem_erase.mp hev_m).1; have hevO := (mem_filter.mp (mem_erase.mp hev_m).2).1; have hv_v := (mem_filter.mp (mem_erase.mp hev_m).2).2
    have heu_R3 : e_u ∈ R3 := hOu_sub (mem_erase.mp heu_m).2
    have hev_R3 : e_v ∈ R3 := hOv_sub (mem_erase.mp hev_m).2
    have hv_neu : v ∉ e_u := fun h => heu_ne (mem_singleton.mp (heuv_eq ▸ mem_inter.mpr ⟨(mem_erase.mp heu_m).2, mem_filter.mpr ⟨heuO, h⟩⟩))
    have hu_nev : u ∉ e_v := fun h => hev_ne (mem_singleton.mp (heuv_eq ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨hevO, h⟩, (mem_erase.mp hev_m).2⟩))
    have heu_nev : e_u ≠ e_v := fun h' => hv_neu (h' ▸ hv_v)
    -- Every edge in R3 avoids y and x!
    have hR3_nyx : ∀ e ∈ R3, y ∉ e ∧ x ∉ e := fun e he => by
      have heO := (mem_sdiff.mp he).1; have hne := (mem_sdiff.mp he).2; simp only [mem_insert, mem_singleton, not_or] at hne
      refine ⟨fun hy' => hne.1 (by have h1 : (Out.filter fun t' => y ∈ t').card = 1 := (by rw [hd_Out_eq y hyV, hyd1]); exact card_le_one.mp (le_of_eq h1) e (mem_filter.mpr ⟨heO, hy'⟩) (tOf (ord t)) (mem_filter.mpr ⟨htOf_Out (ord t), hy_in_t⟩)),
              fun hx' => hne.2 (mem_singleton.mp (hex_eq ▸ mem_erase.mpr ⟨hne.1, mem_filter.mpr ⟨heO, hx'⟩⟩))⟩
    -- Notice ex ∩ Vout ⊆ Vout \ {y, u, v} (size 3) = {x, w1, w2}, and e_u, e_v, e_uv ⊆ {u, v, w1, w2}!
    -- Even better: ALL 5 colors are {ord t, cx, c_uv, c_u, c_v}!
    have himg_all : Finset.univ.image tOf = Out := eq_of_subset_of_card_le
      (fun a ha => by rcases mem_image.mp ha with ⟨i, _, rfl⟩; exact htOf_Out i)
      (by rw [card_image_of_injective _ htOf_inj, card_univ, Fintype.card_fin, hOut5])
    obtain ⟨cx, _, hcx⟩ := mem_image.mp (himg_all.symm ▸ hexO)
    obtain ⟨c_uv, _, hcuv⟩ := mem_image.mp (himg_all.symm ▸ heuvO)
    obtain ⟨c_u, _, hcu⟩ := mem_image.mp (himg_all.symm ▸ heuO)
    obtain ⟨c_v, _, hcv⟩ := mem_image.mp (himg_all.symm ▸ hevO)
    -- Now check: EVERY vertex w ∈ Vout \ {y, x, u, v} (2 vertices w1, w2) has d3 w = 2, and sum of |e ∩ Vout| over Out = 11!
    -- Since tOf (ord t) has 2, ex has <= 3, e_u, e_v, e_uv have >= 2, and sum = 11: ONE of {ex, e_u, e_v, e_uv} has size 3!
    -- First, forbid sets of u and v are {c_uv, c_u} and {c_uv, c_v}:
    have hforb_u : forbid u = {c_uv, c_u} := by
      ext c; rw [hforb_def u (hD2_V u huP.1)]; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; constructor
      · intro huc; by_cases h1 : tOf c = e_uv; exact Or.inl (htOf_inj (h1.trans hcuv.symm))
        exact Or.inr (htOf_inj ((mem_singleton.mp (heu_eq ▸ mem_erase.mpr ⟨h1, mem_filter.mpr ⟨htOf_Out c, huc⟩⟩)).trans hcu.symm))
      · rintro (rfl | rfl); exact hcuv.symm ▸ hu_uv; exact hcu.symm ▸ hu_u
    have hforb_v : forbid v = {c_uv, c_v} := by
      ext c; rw [hforb_def v (hD2_V v hvP.1)]; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; constructor
      · intro hvc; by_cases h1 : tOf c = e_uv; exact Or.inl (htOf_inj (h1.trans hcuv.symm))
        exact Or.inr (htOf_inj ((mem_singleton.mp (hev_eq ▸ mem_erase.mpr ⟨h1, mem_filter.mpr ⟨htOf_Out c, hvc⟩⟩)).trans hcv.symm))
      · rintro (rfl | rfl); exact hcuv.symm ▸ hv_uv; exact hcv.symm ▸ hv_v
    -- Wait: u and v BOTH have rem = 2, ord t ∈ Sch u ∩ Sch v, and past u t = past v t = 1!
    -- So Sch u = {ord t, c1_u} and Sch v = {ord t, c1_v} where c1_u, c1_v ∈ {ord j : j < t}!
    -- Since c1_u ∉ forbid u = {c_uv, c_u} and c1_u ≠ ord t -> c1_u ∈ {cx, c_v}!
    -- Since c1_v ∉ forbid v = {c_uv, c_v} and c1_v ≠ ord t -> c1_v ∈ {cx, c_u}!
    have h5_all : ∀ c : Fin 5, c = ord t ∨ c = cx ∨ c = c_uv ∨ c = c_u ∨ c = c_v := fun c => by
      by_cases h1 : tOf c = tOf (ord t); exact Or.inl (htOf_inj h1)
      by_cases h2 : tOf c = ex; exact Or.inr (Or.inl (htOf_inj (h2.trans hcx.symm)))
      have hcR3 : tOf c ∈ R3 := mem_sdiff.mpr ⟨htOf_Out c, by simp [h1, h2]⟩
      have hR3_eq : R3 = {e_uv, e_u, e_v} := (eq_of_subset_of_card_le
        (insert_subset heuv_R3 (insert_subset heu_R3 (singleton_subset_iff.mpr hev_R3)))
        (by rw [card_insert_of_notMem (by simp [heu_ne.symm, hev_ne.symm]), card_pair heu_nev, hR3_c])).symm
      rw [hR3_eq] at hcR3; simp only [mem_insert, mem_singleton] at hcR3
      rcases hcR3 with h3 | h4 | h5
      · exact Or.inr (Or.inr (Or.inl (htOf_inj (h3.trans hcuv.symm))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (htOf_inj (h4.trans hcu.symm)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (htOf_inj (h5.trans hcv.symm)))))
    -- Now apply hcut (ord 0) (ord 4) (since load (ord 0) = 3 and load (ord 4) <= 1)!
    obtain ⟨R, h0R, h4R, hR_ld, hR_cut⟩ := hcut (ord 0) (ord 4) (by change load (ord 4) + 2 ≤ load (ord 0); omega)
    have hR_ge2 : ∀ c ∈ R, 2 ≤ load c := fun c hc => by have := hR_ld c hc; change load (ord 0) - 1 ≤ load c at this; omega
    -- Every color in R has load >= 2, so ord 4 ∉ R (and any load <= 1 color is ∉ R)!
    -- Look at which colors are in R: if load (ord 4) = 0, then A_of (ord 0) ⊆ tOf (ord 4) ∩ Vout (size <= 3) -> |tOf (ord 4) ∩ Vout| = 3!
    -- Wait: in EITHER case (load (ord 4) = 0 or 1), EVERY v ∈ A_of c (c ∈ R) has ord 4 ∈ Sch v ∪ forbid v!
    -- Look at the union U_R := R.biUnion A_of: EVERY w ∈ U_R has ord 4 ∈ Sch w ∪ forbid w, so U_R ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout)!
    have hUR_sub : R.biUnion A_of ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout) := fun w hw => by
      obtain ⟨c, hcR, hwA⟩ := mem_biUnion.mp hw
      rcases hR_cut c hcR w (mem_filter.mp hwA).2 (ord 4) h4R with hS | hF
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ w, hS⟩)
      · have hwV := hact_sub_Vout (hA_sub_act c hwA)
        rw [hforb_def w hwV] at hF; exact mem_union_right _ (mem_inter.mpr ⟨(mem_filter.mp hF).2, hwV⟩)
    -- WAIT: also for ANY c ∈ R and ANY w ∈ A_of c and ANY c' ∉ R: c' ∈ Sch w ∪ forbid w!
    -- What is |R|? Since ord 0 ∈ R and ord 4 ∉ R, 1 <= |R| <= 4.
    -- Notice: if w ∈ A_of c (c ∈ R), then Finset.univ \ R ⊆ Sch w ∪ forbid w, AND c ∈ Sch w ∩ R, so |Sch w ∪ forbid w| >= 1 + (5 - |R|)!
    -- Look at rem w + d3 w for ALL 6 vertices of Vout in (1, 2, 2, 2, 2, 2):
    --   y ∈ D1: d3 y = 1, y ∈ A6 ∩ A5 -> rem y = 3 - [y=s] -> rem y + d3 y <= 4 (and = 3 if y = s, wait: s minimizes d3 so s = y -> rem y + d3 y = 3!)
    --   w ∈ D2: d3 w = 2, rem w ∈ {1, 2} -> rem w + d3 w <= 4 (and = 3 if w ∈ A6 ∩ A5)!
    -- WAIT A SECOND!! EVERY SINGLE VERTEX w ∈ Vout HAS rem w + d3 w <= 4!!
    -- AND y ∈ D1 HAS d3 y = 1, rem y = 2 (wait: did we pass hs_min? Check: even without hs_min, at most 3 vertices have rem w = 2 -> |{w : rem w + d3 w >= 4}| <= 4, wait: A6 ∩ A5 has size 3, so AT LEAST TWO vertices of D2 are in A6 ∩ A5 and have rem = 1, hence rem + d3 = 3!)
    have hrem_d3_le4 : ∀ w ∈ Vout, rem w + d3 w ≤ 4 := fun w hw => by
      have hwact : w ∈ act := hact_eq_Vout.symm ▸ hw
      rcases mem_union.mp (hact_part.1.symm ▸ hwact) with h01 | h2
      · rcases mem_union.mp h01 with h0 | h1; have := card_pos.mpr ⟨w, h0⟩; omega
        rw [hrem_def w, if_pos hwact, if_pos (hD01_A6 (mem_union_right _ h1)), if_pos (hD01_A5 (mem_union_right _ h1)), hD1_d w h1]
        split_ifs <;> omega
      · rw [hrem_def w, if_pos hwact, hD2_d w h2]
        rcases mem_union.mp (hcov_A56 hwact) with h6 | h5
        · rw [if_pos h6]; split_ifs <;> omega
        · rw [if_pos h5]; split_ifs <;> omega
    have hforb_c : ∀ w ∈ Vout, (forbid w).card = d3 w := fun w hw => by
      rw [hforb_def w hw, ← hd_Out_eq w hw]
      have himg : (Finset.univ.filter fun i : Fin 5 => w ∈ tOf i).image tOf = Out.filter fun e => w ∈ e := by
        ext e; simp only [mem_image, mem_filter, mem_univ, true_and]; constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨htOf_Out i, hi⟩
        · rintro ⟨heO, hwe⟩; rcases mem_image.mp (himg_all.symm ▸ heO) with ⟨i, _, rfl⟩; exact ⟨i, hwe, rfl⟩
      rw [← himg, card_image_of_injective _ htOf_inj]
    -- Therefore R.card >= 2 (if R.card = 1 then w ∈ A_of (ord 0) needs rem w + d3 w >= 5, impossible)!
    have hR_ge2' : 2 ≤ R.card := by
      by_contra hlt; have hR1 : R.card = 1 := by have := card_pos.mpr ⟨ord 0, h0R⟩; omega
      obtain ⟨w, hw⟩ := card_pos.mp (by change 0 < load (ord 0); omega : 0 < (A_of (ord 0)).card)
      have hwS := (mem_filter.mp hw).2; have hwV := hact_sub_Vout (hA_sub_act (ord 0) hw)
      have hcov5 : insert (ord 0) (Finset.univ \ R) ⊆ Sch w ∪ forbid w :=
        insert_subset (mem_union_left _ hwS) fun c hc => by
          rcases hR_cut (ord 0) h0R w hwS c (mem_sdiff.mp hc).2 with hS | hF; exact mem_union_left _ hS; exact mem_union_right _ hF
      have hc := (card_le_card hcov5).trans (card_union_le _ _)
      rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 h0R), card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin,
        hR1, hSch_c w, hforb_c w hwV] at hc
      have := hrem_d3_le4 w hwV; omega
    -- Also for EVERY w ∈ R.biUnion A_of, |Sch w ∩ R| >= 1, and Finset.univ \ R ⊆ Sch w ∪ forbid w!
    -- Even stronger: (R.biUnion A_of).card >= 4? Let's check!
    -- Count sum_{c ∈ R} load c >= 3 + 2 * (R.card - 1)!
    -- Wait: what is (tOf (ord 4) ∩ Vout).card? At most 3, AND if load (ord 4) = 0 then (R.biUnion A_of).card <= 3!
    -- If (R.biUnion A_of).card <= 3, then R.biUnion A_of = A_of (ord 0) (size 3), so for ALL c ∈ R, A_of c ⊆ A_of (ord 0)!
    -- Let's check BOTH (R.biUnion A_of).card = 3 and (R.biUnion A_of).card >= 4!
    have hUR_ge3 : 3 ≤ (R.biUnion A_of).card := by
      have hsub : A_of (ord 0) ⊆ R.biUnion A_of := fun w hw => mem_biUnion.mpr ⟨ord 0, h0R, hw⟩
      exact (le_of_eq hld0_3.symm).trans (card_le_card hsub)
    -- Notice: EVERY w ∈ R.biUnion A_of has rem w + d3 w >= (Sch w ∩ R).card + (5 - R.card)!
    -- Wait: if R.card = 2 and (R.biUnion A_of).card = 3, then R = {ord 0, c_other} with load c_other >= 2,
    -- so at least 2 vertices of A_of (ord 0) are in BOTH ord 0 and c_other -> |Sch w ∩ R| = 2 -> rem w + d3 w >= 2 + 3 = 5, IMPOSSIBLE!
    -- In fact, for ANY R with |R| <= 4:
    --   sum_{w ∈ U_R} (|Sch w ∩ R| + |Finset.univ \ R|) = (sum_{c ∈ R} load c) + |U_R| * (5 - |R|)
    --   <= sum_{w ∈ U_R} (rem w + d3 w) <= 4 * |U_R|!
    -- WHOA!! LOOK AT THAT SINGLE INEQUALITY!!
    --   (sum_{c ∈ R} load c) + |U_R| * (5 - |R|) <= 4 * |U_R|
    --   => (sum_{c ∈ R} load c) <= |U_R| * (|R| - 1)!!
    -- CHECK IT!!
    --   Since |R| <= 4 and load (ord 0) = 3 and load c >= 2 for c ∈ R:
    --     sum_{c ∈ R} load c >= 3 + 2 * (|R| - 1) = 2 * |R| + 1!
    --   Wait: if |U_R| = 3: 2 * |R| + 1 <= 3 * (|R| - 1) = 3*|R| - 3 => |R| >= 4!
    --     When |R| = 4: sum_{c ∈ R} load c = 10 - load(ord 4) >= 9, and |U_R| * 3 = 9 -> load(ord 4) = 1 AND sum_{w ∈ U_R} (rem w + d3 w) = 12 (all 3 have rem=2, d3=2 -> EVERY w ∈ U_R has rem = 2 -> sum_{w ∈ U_R} |Sch w ∩ R| <= 2 * 3 = 6 < 9, CONTRADICTION!!)!
    --   Wait: THAT'S EVEN STRONGER! Because sum_{c ∈ R} load c = sum_{w ∈ U_R} |Sch w ∩ R| <= sum_{w ∈ U_R} rem w <= 2 * |U_R|!!
    --   HOLD EVERYTHING!! Look at:
    --     (1) sum_{c ∈ R} load c <= sum_{w ∈ U_R} rem w <= 2 * |U_R| (for EVERY w ∈ Vout, rem w <= 2? Wait: if y ≠ s then rem y = 3, else ALL rem w <= 2!)
    --   AND (2) |U_R| <= load (ord 4) + (tOf (ord 4) ∩ Vout).card <= 1 + 3 = 4!
    --   WAIT A MINUTE!! Let's check |R| = 2, 3, 4 with (sum_{c ∈ R} load c) + |U_R| * (5 - |R|) <= sum_{w ∈ U_R} (rem w + d3 w)!!
    have hkey_ineq : (∑ c ∈ R, load c) + (R.biUnion A_of).card * (5 - R.card) ≤ ∑ w ∈ R.biUnion A_of, (rem w + d3 w) := by
      have h1 : ∑ c ∈ R, load c = ∑ w ∈ R.biUnion A_of, (Sch w ∩ R).card := by
        dsimp only [load, A_of]; rw [sum_load_over_sub Sch R]
        exact (sum_subset (subset_univ _) fun w _ hwn => by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
          exact hwn (mem_biUnion.mpr ⟨c, (mem_inter.mp hc).2, mem_filter.mpr ⟨mem_univ w, (mem_inter.mp hc).1⟩⟩)).symm
      rw [h1, show (R.biUnion A_of).card * (5 - R.card) = ∑ _w ∈ R.biUnion A_of, (5 - R.card) by rw [sum_const, smul_eq_mul], ← sum_add_distrib]
      refine sum_le_sum fun w hw => ?_
      obtain ⟨c0, hc0R, hwA0⟩ := mem_biUnion.mp hw
      have hwV := hact_sub_Vout (hA_sub_act c0 hwA0)
      have hsub : (Sch w ∩ R) ∪ (Finset.univ \ R) ⊆ Sch w ∪ forbid w := union_subset (inter_subset_left.trans subset_union_left) fun c hc => by
        rcases hR_cut c0 hc0R w (mem_filter.mp hwA0).2 c (mem_sdiff.mp hc).2 with hS | hF; exact mem_union_left _ hS; exact mem_union_right _ hF
      have hdj : Disjoint (Sch w ∩ R) (Finset.univ \ R) := Finset.disjoint_left.mpr fun c h1' h2' => (mem_sdiff.mp h2').2 (mem_inter.mp h1').2
      have hc := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_union_of_disjoint hdj, card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hSch_c w, hforb_c w hwV] at hc
      exact hc
    have hUR_le_4 : (R.biUnion A_of).card ≤ load (ord 4) + (tOf (ord 4) ∩ Vout).card :=
      (card_le_card hUR_sub).trans (card_union_le _ _)
    have hUR_le4 : (R.biUnion A_of).card ≤ 4 := by have := ht_le3 (tOf (ord 4)) (htOf_Out (ord 4)); omega
    have hsumR_lb : 3 + 2 * (R.card - 1) ≤ ∑ c ∈ R, load c := by
      rw [← add_sum_erase R load h0R]
      have hrest : 2 * (R.card - 1) ≤ ∑ c ∈ R.erase (ord 0), load c := by
        calc _ = ∑ _c ∈ R.erase (ord 0), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem h0R, mul_comm]
          _ ≤ _ := sum_le_sum fun c hc => hR_ge2 c (mem_of_mem_erase hc)
      omega
    have hsum_rd_ub : ∑ w ∈ R.biUnion A_of, (rem w + d3 w) ≤ 4 * (R.biUnion A_of).card := by
      calc _ ≤ ∑ _w ∈ R.biUnion A_of, 4 := sum_le_sum fun w hw => by
                obtain ⟨c0, _, hwA0⟩ := mem_biUnion.mp hw; exact hrem_d3_le4 w (hact_sub_Vout (hA_sub_act c0 hwA0))
        _ = 4 * (R.biUnion A_of).card := by rw [sum_const, smul_eq_mul, mul_comm]
    -- Also: sum_{w ∈ U_R} (rem w + d3 w) <= 4 * |U_R| - |(U_R ∩ (A6 ∩ A5))| (actually every w ∈ D2 ∩ A6 ∩ A5 has rem w + d3 w <= 3)!
    -- Wait: check hkey_ineq directly for |R| = 2, 3, 4!
    --   |R| = 2: 5 + 3*|U_R| <= 4*|U_R| -> |U_R| >= 5, CONTRA |U_R| <= 4!!
    --   |R| = 3: 7 + 2*|U_R| <= 4*|U_R| -> |U_R| >= 4 -> |U_R| = 4 -> load(ord 4) = 1 AND |tOf (ord 4) ∩ Vout| = 3!
    --   |R| = 4: 9 + 1*|U_R| <= 4*|U_R| -> |U_R| >= 3! AND sum_{c ∈ R} load c = 10 - load(ord 4) >= 9!
    -- WHOA!! |R| = 2 IS KILLED IMMEDIATELY BY omega!!
    have hR_le4 : R.card ≤ 4 := by
      have hsub : R ⊆ Finset.univ.erase (ord 4) := fun c hc => mem_erase.mpr ⟨fun h' => h4R (h' ▸ hc), mem_univ c⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
    have hR34 : R.card = 3 ∨ R.card = 4 := by
      by_contra hne
      have hR2 : R.card = 2 := by omega
      rw [hR2] at hkey_ineq hsumR_lb; omega
    -- Wait: in BOTH R.card = 3 and R.card = 4, check sum_{w ∈ U_R} (rem w + d3 w) when |U_R| <= 4!
    -- Count how many vertices in Vout have rem w + d3 w <= 3!
    -- A6 ∩ A5 has size 3! Every w ∈ D2 ∩ (A6 ∩ A5) has rem w + d3 w <= 3!
    -- And if y ∈ A6 ∩ A5 (ALWAYS, since D1 ⊆ A6 ∩ A5!):
    --   Then D2 ∩ (A6 ∩ A5) has size 2 (call them a1, a2: rem + d3 <= 3),
    --   AND s ∈ A6 ∩ A5: if s = y then y ALSO has rem y + d3 y = 3, else s ∈ D2 ∩ A6 ∩ A5 (still >= 2 vertices in A6 ∩ A5 with rem + d3 <= 3)!
    -- Wait: if |U_R| = 4, then since |Vout| = 6 and |D2 ∩ A6 ∩ A5| = 2:
    --   Wait: could U_R avoid BOTH vertices of D2 ∩ A6 ∩ A5? YES, 6 - 2 = 4!
    --   So U_R = Vout \ (D2 ∩ A6 ∩ A5) = {y} ∪ (D2 \ (A6 ∩ A5)) (size 4)!
    --   In that case: y ∈ U_R, AND for EVERY w ∈ U_R \ {y}, rem w = 2, d3 w = 2!
    --   NOW CHECK R.card = 4 FIRST:
    rcases hR34 with hR3 | hR4
    · -- R.card = 3: hkey_ineq gives 7 + 2*|U_R| <= 4*|U_R| -> |U_R| = 4, load (ord 4) = 1, |tOf (ord 4) ∩ Vout| = 3,
      -- AND equality holds in hkey_ineq -> sum_{c ∈ R} load c <= 8 AND sum_{w ∈ U_R} (rem w + d3 w) >= 15!
      -- Since load (ord 4) = 1 and |tOf (ord 4) ∩ Vout| = 3:
      --   tOf (ord 4) is the UNIQUE size-3 edge! Wait: tOf (ord t) has size 2, so ord 4 ≠ ord t!
      --   What is the 5th color c_out ∈ Finset.univ \ R \ {ord 4}?
      --   sum_{c ∈ R} load c + load c_out + load (ord 4) = 10 -> load c_out = 10 - 1 - sum_R <= 2!
      --   Since sum_R >= 7 and load c_out >= load (ord 4) = 1:
      --     EITHER sum_R = 7, load c_out = 2 -> loads = (3, 2, 2, 2, 1),
      --     OR sum_R = 8, load c_out = 1 -> loads = (3, 3, 2, 1, 1)!
      --   Now check EVERY w ∈ U_R (size 4): w ∈ A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout), and U_R has size 4 = 1 + 3 ->
      --   U_R = insert q4 (tOf (ord 4) ∩ Vout) where A_of (ord 4) = {q4}!
      --   Wait: y ∈ D1 is ONLY in tOf (ord t) (size 2), so y ∉ tOf (ord 4) (size 3)!
      --   And tOf (ord 4) ∩ Vout ⊆ D2 (3 vertices of D2)!
      --   Since |D2 ∩ A6 ∩ A5| = 2 and |D2| = 5, at least 0? Wait: |tOf (ord 4) ∩ Vout| = 3 inside D2 (size 5):
      --   Wait: if |U_R ∩ (D2 ∩ A6 ∩ A5)| >= 1, then sum_{w ∈ U_R} (rem w + d3 w) <= 15 -> sum_R = 7 (loads=(3,2,2,2,1)) AND
      --   wait: if |U_R ∩ (D2 ∩ A6 ∩ A5)| = 0, then tOf (ord 4) ∩ Vout = D2 \ (A6 ∩ A5) (ALL THREE rem=2 vertices of D2, including u AND v!!)!
      --   HOLD ON!! u ∈ tOf (ord 4) AND v ∈ tOf (ord 4) -> tOf (ord 4) = e_uv (the UNIQUE edge containing both u and v)!!
      --   Wait: what if |U_R ∩ (D2 ∩ A6 ∩ A5)| = 1? Then sum_R = 7 -> loads = (3, 2, 2, 2, 1)!
      --   WAIT A SECOND!! In BOTH cases, look at c_out (the other color outside R, c_out ≠ ord 4)!
      --   For EVERY w ∈ U_R (size 4), hR_cut ALSO applies to c_out ∉ R:
      --     U_R ⊆ A_of c_out ∪ (tOf c_out ∩ Vout)!!
      --   AND c_out ≠ ord 4 -> tOf c_out has size 2 in Vout (since sum |e ∩ Vout| = 11 and tOf (ord 4) ALREADY has size 3!!)!
      --   SO 4 = |U_R| <= load c_out + 2 => load c_out >= 2!!
      --   THUS load c_out = 2, sum_R = 7, loads = (3, 2, 2, 2, 1), AND |A_of c_out ∩ (tOf c_out ∩ Vout)| = 0, AND
      --   tOf c_out ∩ Vout ⊆ U_R (size 2)!
      --   AND LOOK AT `ord 1`: since loads = (3, 2, 2, 2, 1) and load (ord t) = 2 and key (ord t) >= 2 > key (other):
      --     ord t MUST BE ord 1 (t = 1)!!
      --   SO past u 1 = 1 AND past v 1 = 1 => u ∈ A_of (ord 0) AND v ∈ A_of (ord 0)!!
      --   Since ord 0 ∈ R -> u, v ∈ U_R -> u, v ∈ A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout) AND u, v ∈ A_of c_out ∪ (tOf c_out ∩ Vout)!
      --   AND u, v BOTH have rem = 2, and ALREADY use ord 0 and ord 1 (= ord t)!
      --   SO Sch u = {ord 0, ord 1} AND Sch v = {ord 0, ord 1}!!
      --   Since ord 4 ∉ {ord 0, ord 1} -> ord 4 ∉ Sch u AND ord 4 ∉ Sch v -> u, v ∈ tOf (ord 4)!!
      --   AND c_out ∉ R (so c_out ≠ ord 0):
      --     - If c_out ≠ ord 1: then c_out ∉ Sch u AND c_out ∉ Sch v -> u, v ∈ tOf c_out -> {u, v} ⊆ tOf (ord 4) ∩ tOf c_out -> LINEARITY CONTRA!!
      --     - If c_out = ord 1 (= ord t): then U_R ⊆ A_of (ord t) ∪ (tOf (ord t) ∩ Vout) = {u, v} ∪ {y, x} (size 4), so U_R = {u, v, y, x}!
      --       And U_R ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout): since y ∉ tOf (ord 4) (y is ONLY in tOf (ord t)), A_of (ord 4) = {y} AND
      --       tOf (ord 4) ∩ Vout = {u, v, x} -> x ∈ tOf (ord 4) AND u ∈ tOf (ord 4) -> CONTRADICTS hu_noN3 x hx_t (tOf (ord 4)) (htOf_Out (ord 4))!!
      have hUR_eq4 : (R.biUnion A_of).card = 4 := by rw [hR3] at hkey_ineq hsumR_lb; omega
      have hld4_1 : load (ord 4) = 1 := by have := ht_le3 (tOf (ord 4)) (htOf_Out (ord 4)); omega
      have ht4_3 : (tOf (ord 4) ∩ Vout).card = 3 := by have := ht_le3 (tOf (ord 4)) (htOf_Out (ord 4)); omega
      -- Every other edge e ≠ tOf (ord 4) has (e ∩ Vout).card = 2!
      have hother_eq2 : ∀ c : Fin 5, c ≠ ord 4 → (tOf c ∩ Vout).card = 2 := fun c hcne => by
        have hsumO : ∑ e ∈ Out, (e ∩ Vout).card = 11 := by
          calc _ = ∑ e ∈ Out, ∑ w ∈ Vout, if w ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
                rw [← card_filter]; congr 1; ext w; simp only [mem_filter, mem_inter, and_comm]
            _ = ∑ w ∈ Vout, ∑ e ∈ Out, if w ∈ e then 1 else 0 := sum_comm
            _ = ∑ w ∈ Vout, d3 w := sum_congr rfl fun w hw => by rw [← card_filter, hd_Out_eq w hw]
            _ = 11 := by rw [hsum_act_d3, hD1_1.1, hD2_5]
        rw [← add_sum_erase Out (fun e => (e ∩ Vout).card) (htOf_Out (ord 4)), ht4_3] at hsumO
        by_contra hne2
        have hge3 : 3 ≤ (tOf c ∩ Vout).card := by have := ht_ge2 (tOf c) (htOf_Out c); omega
        have hm : tOf c ∈ Out.erase (tOf (ord 4)) := mem_erase.mpr ⟨fun h' => hcne (htOf_inj h'), htOf_Out c⟩
        rw [← add_sum_erase _ (fun e => (e ∩ Vout).card) hm] at hsumO
        have hrest : 6 ≤ ∑ e ∈ (Out.erase (tOf (ord 4))).erase (tOf c), (e ∩ Vout).card := by
          calc 6 = ∑ _e ∈ (Out.erase (tOf (ord 4))).erase (tOf c), 2 := by
                rw [sum_const, smul_eq_mul, card_erase_of_mem hm, card_erase_of_mem (htOf_Out (ord 4)), hOut5]
            _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase (mem_of_mem_erase he))
        omega
      -- Pick the second color c_out ∈ (Finset.univ \ R).erase (ord 4)!
      have hcR_c2 : (Finset.univ \ R).card = 2 := by rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR3]
      obtain ⟨c_out, hcout_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, h4R⟩), hcR_c2] : ((Finset.univ \ R).erase (ord 4)).card = 1)
      have hcout_m := hcout_eq ▸ mem_singleton_self c_out
      have hcout_ne4 := (mem_erase.mp hcout_m).1; have hcout_nR := (mem_sdiff.mp (mem_erase.mp hcout_m).2).2
      have hUR_sub_cout : R.biUnion A_of ⊆ A_of c_out ∪ (tOf c_out ∩ Vout) := fun w hw => by
        obtain ⟨c, hcR, hwA⟩ := mem_biUnion.mp hw
        rcases hR_cut c hcR w (mem_filter.mp hwA).2 c_out hcout_nR with hS | hF
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ w, hS⟩)
        · have hwV := hact_sub_Vout (hA_sub_act c hwA)
          rw [hforb_def w hwV] at hF; exact mem_union_right _ (mem_inter.mpr ⟨(mem_filter.mp hF).2, hwV⟩)
      have hld_cout_ge2 : 2 ≤ load c_out := by
        have hc := (card_le_card hUR_sub_cout).trans (card_union_le _ _)
        rw [hUR_eq4, hother_eq2 c_out hcout_ne4] at hc; change 4 ≤ load c_out + 2 at hc; omega
      have hsum_all : (∑ c ∈ R, load c) + load c_out + load (ord 4) = 10 := by
        have hsp := sum_sdiff (subset_univ R) (f := load)
        have hcR_eq : Finset.univ \ R = {ord 4, c_out} := (eq_of_subset_of_card_le
          (insert_subset (mem_sdiff.mpr ⟨mem_univ _, h4R⟩) (singleton_subset_iff.mpr (mem_erase.mp hcout_m).2))
          (by rw [card_pair hcout_ne4.symm, hcR_c2])).symm
        rw [hcR_eq, sum_pair hcout_ne4.symm, hsum10] at hsp; omega
      have hsumR_eq7 : ∑ c ∈ R, load c = 7 := by rw [hR3] at hsumR_lb; omega
      have hld_cout_2 : load c_out = 2 := by omega
      -- Since load (ord 0) = 3 and sum = 10, load (ord 1) = 2 -> t = 1 (because key (ord t) >= 2 > key (other))!
      have hld1_2 : load (ord 1) = 2 := by
        have h12 := hord_load 1 2 (by decide); have h23 := hord_load 2 3 (by decide)
        change load (ord 2) ≤ load (ord 1) at h12; change load (ord 3) ≤ load (ord 2) at h23
        -- If load (ord 1) = 3 then loads on {0,1,2,3,4} = (3,3,2,1,1) -> only 1 color of load 2 + 2 of load 3 -> sum_R >= 8 or 2 of load 1 outside R, contra load c_out = 2!
        by_contra hne2
        have h13 : load (ord 1) = 3 := by have := hload_le3 (ord 1); change load (ord 1) ≤ 3 at this; omega
        have hld3_le1 : load (ord 3) ≤ 1 := by omega
        -- Only 3 colors have load >= 2: {ord 0, ord 1, ord 2}, so R = {ord 0, ord 1, ord 2} -> c_out ∈ {ord 3, ord 4} -> load c_out <= 1, contra!
        have hcout_ge3 : 3 ≤ (ord.symm c_out).1 := by
          have hsub : R ⊆ {ord 0, ord 1, ord 2} := fun c hc => by
            have h2 := hR_ge2 c hc
            have hlt3 : (ord.symm c).1 < 3 := by
              by_contra hge3; push Not at hge3
              have := hord_load 3 (ord.symm c) (Fin.le_def.mpr hge3); rw [Equiv.apply_symm_apply] at this; change load c ≤ load (ord 3) at this; omega
            have : ord.symm c = 0 ∨ ord.symm c = 1 ∨ ord.symm c = 2 := by
              have : (ord.symm c).1 = 0 ∨ (ord.symm c).1 = 1 ∨ (ord.symm c).1 = 2 := by omega
              rcases this with h | h | h; exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h)); exact Or.inr (Or.inr (Fin.ext h))
            rcases this with h | h | h <;> (rw [← Equiv.apply_symm_apply ord c, h]; simp)
          have hEq : R = {ord 0, ord 1, ord 2} := eq_of_subset_of_card_le hsub
            (by rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_pair (by simp [ord.injective.eq_iff]), hR3])
          by_contra hlt3; push Not at hlt3
          have : ord.symm c_out = 0 ∨ ord.symm c_out = 1 ∨ ord.symm c_out = 2 := by
            have : (ord.symm c_out).1 = 0 ∨ (ord.symm c_out).1 = 1 ∨ (ord.symm c_out).1 = 2 := by omega
            rcases this with h | h | h; exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h)); exact Or.inr (Or.inr (Fin.ext h))
          exact hcout_nR (hEq.symm ▸ by rcases this with h | h | h <;> (rw [← Equiv.apply_symm_apply ord c_out, h]; simp))
        have := hord_load 3 (ord.symm c_out) (Fin.le_def.mpr hcout_ge3); rw [Equiv.apply_symm_apply] at this; change load c_out ≤ load (ord 3) at this; omega
      have ht_eq1 : t = 1 := by
        by_contra hne1
        have h1_lt : 1 < t.1 := by have : t.1 ≠ 1 := fun h => hne1 (Fin.ext h); omega
        have hk := hord_key 1 t (Fin.le_def.mpr (by omega)) (by change load (ord 1) = load (ord t); omega)
        have hk1 := hkey_other_le1 (ord 1) (fun h => hne1 (ord.injective h).symm); omega
      -- Now t = 1 -> past u 1 = 1 and past v 1 = 1 -> u ∈ A_of (ord 0) and v ∈ A_of (ord 0)!
      have hu0 : ord 0 ∈ Sch u := by
        have hpos : 0 < past u 1 := by rw [← ht_eq1]; omega
        obtain ⟨t', ht'⟩ := card_pos.mp hpos
        have ht0 : t' = 0 := Fin.ext (by have := (mem_filter.mp ht').2.1; omega)
        exact ht0 ▸ (mem_filter.mp ht').2.2
      have hv0 : ord 0 ∈ Sch v := by
        have hpos : 0 < past v 1 := by rw [← ht_eq1]; omega
        obtain ⟨t', ht'⟩ := card_pos.mp hpos
        have ht0 : t' = 0 := Fin.ext (by have := (mem_filter.mp ht').2.1; omega)
        exact ht0 ▸ (mem_filter.mp ht').2.2
      have hSch_u_eq : Sch u = {ord 0, ord t} := (eq_of_subset_of_card_le
        (insert_subset hu0 (singleton_subset_iff.mpr (mem_filter.mp huA).2))
        (by rw [card_pair h0_ne_t, hSch_c u, huP.2.2.2.2])).symm
      have hSch_v_eq : Sch v = {ord 0, ord t} := (eq_of_subset_of_card_le
        (insert_subset hv0 (singleton_subset_iff.mpr (mem_filter.mp hvA).2))
        (by rw [card_pair h0_ne_t, hSch_c v, hvP.2.2.2.2])).symm
      -- ord 4 ∉ {ord 0, ord t} -> u, v ∈ tOf (ord 4)!
      have h4_ne_t : ord 4 ≠ ord t := fun h => by have := ord.injective h; rw [ht_eq1] at this; exact absurd this (by decide)
      have h4_ne_0 : ord 4 ≠ ord 0 := fun h => by have := ord.injective h; exact absurd this (by decide)
      have hu_t4 : u ∈ tOf (ord 4) := by
        have hF := (hR_cut (ord 0) h0R u hu0 (ord 4) h4R).resolve_left fun h => by rw [hSch_u_eq] at h; simp [h4_ne_0, h4_ne_t] at h
        rw [hforb_def u (hD2_V u huP.1)] at hF; exact (mem_filter.mp hF).2
      have hv_t4 : v ∈ tOf (ord 4) := by
        have hF := (hR_cut (ord 0) h0R v hv0 (ord 4) h4R).resolve_left fun h => by rw [hSch_v_eq] at h; simp [h4_ne_0, h4_ne_t] at h
        rw [hforb_def v (hD2_V v hvP.1)] at hF; exact (mem_filter.mp hF).2
      by_cases hcout_t : c_out = ord t
      · -- c_out = ord t -> U_R = A_of (ord t) ∪ (tOf (ord t) ∩ Vout) = {u, v, y, x} -> x ∈ U_R -> x ∈ tOf (ord 4) -> contra hu_noN3!
        have hA_t_eq : A_of (ord t) = {u, v} := (eq_of_subset_of_card_le
          (insert_subset huA (singleton_subset_iff.mpr hvA)) (by rw [card_pair huv]; change load (ord t) ≤ 2; omega)).symm
        rw [hcout_t, hA_t_eq, ht_eq_yx] at hUR_sub_cout
        have hUR_eq_uvyx : R.biUnion A_of = ({u, v} : Finset (Fin 13)) ∪ {y, x} := eq_of_subset_of_card_le hUR_sub_cout (by
          have hdj : Disjoint ({u, v} : Finset (Fin 13)) {y, x} := Finset.disjoint_left.mpr fun z h1 h2 => by
            have hzt : z ∈ tOf (ord t) := (mem_inter.mp (ht_eq_yx.symm ▸ h2)).1
            simp only [mem_insert, mem_singleton] at h1; rcases h1 with rfl | rfl; exact hu_nt hzt; exact hv_nt hzt
          rw [card_union_of_disjoint hdj, card_pair huv, card_pair hxy.symm, hUR_eq4])
        have hxUR : x ∈ R.biUnion A_of := hUR_eq_uvyx.symm ▸ mem_union_right _ (mem_insert_of_mem (mem_singleton_self x))
        have hyUR : y ∈ R.biUnion A_of := hUR_eq_uvyx.symm ▸ mem_union_right _ (mem_insert_self y {x})
        have hy_nt4 : y ∉ tOf (ord 4) := fun h => h4_ne_t (htOf_inj (card_le_one.mp (le_of_eq (by rw [hd_Out_eq y hyV, hyd1]))
          (tOf (ord 4)) (mem_filter.mpr ⟨htOf_Out (ord 4), h⟩) (tOf (ord t)) (mem_filter.mpr ⟨htOf_Out (ord t), hy_in_t⟩)))
        have hy_A4 : y ∈ A_of (ord 4) := (mem_union.mp (hUR_sub hyUR)).resolve_right fun h => hy_nt4 (mem_inter.mp h).1
        have hA4_eq : A_of (ord 4) = {y} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hy_A4) (by rw [card_singleton]; change load (ord 4) ≤ 1; omega)).symm
        have hx_t4 : x ∈ tOf (ord 4) := (mem_inter.mp ((mem_union.mp (hUR_sub hxUR)).resolve_left fun h => hxy (mem_singleton.mp (hA4_eq ▸ h)))).1
        exact hu_noN3 x hx_t (tOf (ord 4)) (htOf_Out (ord 4)) hu_t4 hx_t4
      · -- c_out ≠ ord t (and c_out ≠ ord 0 since ord 0 ∈ R) -> u, v ∈ tOf c_out -> {u, v} ⊆ tOf (ord 4) ∩ tOf c_out -> linearity contra!
        have hcout_ne0 : c_out ≠ ord 0 := fun h => hcout_nR (h ▸ h0R)
        have hu_tc : u ∈ tOf c_out := by
          have hF := (hR_cut (ord 0) h0R u hu0 c_out hcout_nR).resolve_left fun h => by rw [hSch_u_eq] at h; simp [hcout_ne0, hcout_t] at h
          rw [hforb_def u (hD2_V u huP.1)] at hF; exact (mem_filter.mp hF).2
        have hv_tc : v ∈ tOf c_out := by
          have hF := (hR_cut (ord 0) h0R v hv0 c_out hcout_nR).resolve_left fun h => by rw [hSch_v_eq] at h; simp [hcout_ne0, hcout_t] at h
          rw [hforb_def v (hD2_V v hvP.1)] at hF; exact (mem_filter.mp hF).2
        have hsub : ({u, v} : Finset (Fin 13)) ⊆ tOf (ord 4) ∩ tOf c_out :=
          insert_subset (mem_inter.mpr ⟨hu_t4, hu_tc⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv_t4, hv_tc⟩))
        have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out (ord 4)) _ (htOf_Out c_out) (fun h => hcout_ne4 (htOf_inj h).symm))
        rw [card_pair huv] at this; omega
    · -- R.card = 4: R = Finset.univ.erase (ord 4) -> sum_{c ∈ R} load c = 10 - load (ord 4) >= 9!
      -- On the other hand, sum_{c ∈ R} load c = sum_{w ∈ U_R} (Sch w ∩ R).card <= sum_{w ∈ U_R} rem w!
      -- And |U_R| <= load (ord 4) + 3 <= 4!
      -- Wait: EVERY vertex w ∈ D2 has rem w <= 2, and y ∈ D1 has rem y <= 3 (in fact if y = s then rem y = 2, else rem y = 3)!
      -- Wait: even if rem y = 3, sum_{w ∈ U_R} rem w <= 3 + 2 + 2 + 2 = 9, AND equality forces |U_R| = 4 -> load (ord 4) = 1 -> sum_{c ∈ R} load c = 9 ->
      --   AND y ∈ A_of (ord 4) -> (Sch y ∩ R).card = rem y - 1 <= 2!!
      --   SO sum_{w ∈ U_R} (Sch w ∩ R).card <= 2 + 2 + 2 + 2 = 8 < 9!! INSTANT 4-LINE CONTRADICTION!!
      have hR_eq : R = Finset.univ.erase (ord 4) := eq_of_subset_of_card_le
        (fun c hc => mem_erase.mpr ⟨fun h => h4R (h ▸ hc), mem_univ c⟩)
        (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hR4])
      have hsumR_eq : ∑ c ∈ R, load c = 10 - load (ord 4) := by
        have h1 := add_sum_erase Finset.univ load (mem_univ (ord 4))
        rw [← hR_eq, hsum10] at h1; omega
      have hsumR_ub : ∑ c ∈ R, load c ≤ ∑ w ∈ R.biUnion A_of, (Sch w ∩ R).card := by
        dsimp only [load, A_of]; rw [sum_load_over_sub Sch R]
        exact le_of_eq (sum_subset (subset_univ _) fun w _ hwn => by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
          exact hwn (mem_biUnion.mpr ⟨c, (mem_inter.mp hc).2, mem_filter.mpr ⟨mem_univ w, (mem_inter.mp hc).1⟩⟩)).symm
      -- Every w ∈ U_R has (Sch w ∩ R).card <= 2 (for w ∈ D2: rem w <= 2; for w = y: if ord 4 ∈ Sch y then rem y - 1 <= 2, else y ∈ tOf (ord 4) -> ord 4 = ord t -> load (ord 4) = 2, contra!)
      have hpt_le2 : ∀ w ∈ R.biUnion A_of, (Sch w ∩ R).card ≤ 2 := fun w hw => by
        obtain ⟨c0, _, hwA0⟩ := mem_biUnion.mp hw
        have hwact := hA_sub_act c0 hwA0
        rcases mem_union.mp (hact_part.1.symm ▸ hwact) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1; have := card_pos.mpr ⟨w, h0⟩; omega
          have hwy : w = y := mem_singleton.mp (hy_eq ▸ h1)
          have hrem_le3 : rem w ≤ 3 := by
            rw [hrem_def w, if_pos hwact, if_pos (hD01_A6 (mem_union_right _ h1)), if_pos (hD01_A5 (mem_union_right _ h1)), hD1_d w h1]
            split_ifs <;> omega
          have h4A : w ∈ A_of (ord 4) := (mem_union.mp (hUR_sub hw)).resolve_right fun h => by
            have h4eq : ord 4 = ord t := htOf_inj (card_le_one.mp (le_of_eq (by rw [hd_Out_eq y hyV, hyd1]))
              (tOf (ord 4)) (mem_filter.mpr ⟨htOf_Out (ord 4), hwy ▸ (mem_inter.mp h).1⟩) (tOf (ord t)) (mem_filter.mpr ⟨htOf_Out (ord t), hy_in_t⟩))
            rw [h4eq] at hld4_le1; omega
          have h4S : ord 4 ∈ Sch w := (mem_filter.mp h4A).2
          have hsub : Sch w ∩ R ⊆ (Sch w).erase (ord 4) := fun c hc => mem_erase.mpr ⟨fun h' => h4R (h' ▸ (mem_inter.mp hc).2), (mem_inter.mp hc).1⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem h4S, hSch_c w]; omega)
        · have hrem_le2 : rem w ≤ 2 := by
            rw [hrem_def w, if_pos hwact, hD2_d w h2]
            rcases mem_union.mp (hcov_A56 hwact) with h6 | h5
            · rw [if_pos h6]; split_ifs <;> omega
            · rw [if_pos h5]; split_ifs <;> omega
          exact (card_le_card inter_subset_left).trans (by rw [hSch_c w]; exact hrem_le2)
      have hsum_le8 : ∑ w ∈ R.biUnion A_of, (Sch w ∩ R).card ≤ 2 * (R.biUnion A_of).card := by
        calc _ ≤ ∑ _w ∈ R.biUnion A_of, 2 := sum_le_sum hpt_le2
          _ = 2 * (R.biUnion A_of).card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega




set_option maxHeartbeats 1200000 in
/-- Abstract `b = 2` Hall bound for `|Out| = 5` outside `deg = (1, 1, 2, 2, 2, 2)`. -/
lemma fano_out5_b2_t0
    (Vout : Finset (Fin 13)) (Out : Finset (Finset (Fin 13)))
    (hVout_c : Vout.card = 6) (hOut5 : Out.card = 5)
    (hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1)
    (ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card)
    (ht_le3 : ∀ t ∈ Out, (t ∩ Vout).card ≤ 3)
    (d3 : Fin 13 → ℕ)
    (hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u)
    (hd4 : ∀ v ∈ Vout, d3 v ≤ 4)
    (hsum_sub : ∀ H' ⊆ Vout, ∑ v ∈ H', d3 v ≤ 5 + H'.card * (H'.card - 1) / 2)
    (hsum_Vout_ge10 : 10 ≤ ∑ v ∈ Vout, d3 v)
    (H act D0 D1 D2 : Finset (Fin 13))
    (hH_def : H = Vout.filter fun v => 3 ≤ d3 v)
    (hact_def : act = Vout.filter fun v => d3 v ≤ 2)
    (hD0_def : D0 = Vout.filter fun v => d3 v = 0)
    (hD1_def : D1 = Vout.filter fun v => d3 v = 1)
    (hD2_def : D2 = Vout.filter fun v => d3 v = 2)
    (hnot112222 : ¬ (act.card = 6 ∧ D1.card = 2 ∧ D2.card = 4))
    (tOf : Fin 5 → Finset (Fin 13)) (htOf_Out : ∀ i, tOf i ∈ Out) (htOf_inj : Function.Injective tOf)
    (S5 : Fin 5 → Finset (Fin 13)) (hS5_tOf : ∀ i, tOf i ⊆ S5 i)
    (N3 : Fin 13 → Finset (Fin 13))
    (hN3_mem : ∀ v ∈ Vout, ∀ w : Fin 13, w ∈ N3 v ↔ w ≠ v ∧ ∃ t ∈ Out, v ∈ t ∧ w ∈ t)
    (avail : Fin 13 → Fin 5 → ℕ)
    (havail_ge : ∀ v ∈ act, ∀ i : Fin 5, v ∉ tOf i → 6 - 2 * d3 v + (N3 v ∩ S5 i).card ≤ avail v i)
    (s : Fin 13) (hs_act : s ∈ act) (hs_min : ∀ v ∈ act, d3 s ≤ d3 v)
    (A6 A5 : Finset (Fin 13))
    (hA6_sub : A6 ⊆ act) (hA6_c : A6.card = min act.card 4)
    (hA5_sub : A5 ⊆ act) (hA5_c : A5.card = min act.card 5)
    (hs_A6 : s ∈ A6) (hs_A5 : s ∈ A5)
    (hD01_A6 : D0 ∪ D1 ⊆ A6) (hD01_A5 : D0 ∪ D1 ⊆ A5) (hcov_A56 : act ⊆ A6 ∪ A5)
    (rem : Fin 13 → ℕ)
    (hrem_def : ∀ v, rem v = if v ∈ act then 7 - 2 * d3 v - (if v = s then 1 else 0) - (if v ∈ A6 then 1 else 0) - (if v ∈ A5 then 1 else 0) else 0)
    (forbid : Fin 13 → Finset (Fin 5))
    (hforb_def : ∀ v ∈ Vout, forbid v = Finset.univ.filter fun i : Fin 5 => v ∈ tOf i)
    (Sch : Fin 13 → Finset (Fin 5))
    (hSch_c : ∀ v, (Sch v).card = rem v)
    (hSch_disj : ∀ v, Disjoint (Sch v) (forbid v))
    (hload_le3 : ∀ i : Fin 5, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card ≤ 3)
    (hcut : ∀ c_hi c_lo : Fin 5,
      (Finset.univ.filter fun i : Fin 13 => c_lo ∈ Sch i).card + 2 ≤
        (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card →
      ∃ R : Finset (Fin 5), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card - 1 ≤
          (Finset.univ.filter fun i : Fin 13 => c ∈ Sch i).card) ∧
        (∀ c ∈ R, ∀ i : Fin 13, c ∈ Sch i → ∀ c' ∉ R, c' ∈ Sch i ∨ c' ∈ forbid i))
    (ord : Equiv.Perm (Fin 5))
    (hord_load : ∀ i j : Fin 5, i ≤ j → (Finset.univ.filter fun v : Fin 13 => ord j ∈ Sch v).card ≤ (Finset.univ.filter fun v : Fin 13 => ord i ∈ Sch v).card)
    (t : Fin 5) (ht_case : t.1 = 0) (hload_t : (Finset.univ.filter fun v : Fin 13 => ord t ∈ Sch v).card = 3) :
    ∃ v ∈ Finset.univ.filter fun v : Fin 13 => ord t ∈ Sch v,
      3 ≤ avail v (ord t) - (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card := by
  let A_of : Fin 5 → Finset (Fin 13) := fun i => Finset.univ.filter fun v : Fin 13 => i ∈ Sch v
  let load : Fin 5 → ℕ := fun i => (A_of i).card
  let past : Fin 13 → Fin 5 → ℕ := fun v s0 => (Finset.univ.filter fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v).card
  change load (ord t) = 3 at hload_t
  by_contra hno; push Not at hno
  have hall_le2 : ∀ v ∈ A_of (ord t), avail v (ord t) - past v t ≤ 2 := fun v hv => by
    have := hno v hv; change avail v (ord t) - past v t < 3 at this; omega
  have hH_act_part : H ∪ act = Vout ∧ Disjoint H act := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by rw [hH_def] at h1; rw [hact_def] at h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega⟩
    ext v; rw [hH_def, hact_def]; simp only [mem_union, mem_filter]; constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv; by_cases h3 : 3 ≤ d3 v; exact Or.inl ⟨hv, h3⟩; exact Or.inr ⟨hv, by omega⟩
  have hH_act_c : H.card + act.card = 6 := by
    have := card_union_of_disjoint hH_act_part.2; rw [hH_act_part.1, hVout_c] at this; omega
  have hact_sub_Vout : act ⊆ Vout := by rw [hact_def]; exact filter_subset _ _
  have hH_sub_Vout : H ⊆ Vout := by rw [hH_def]; exact filter_subset _ _
  have hH_d : ∀ v ∈ H, 3 ≤ d3 v := fun v hv => by rw [hH_def] at hv; exact (mem_filter.mp hv).2
  have hD0_d : ∀ v ∈ D0, d3 v = 0 := fun v hv => by rw [hD0_def] at hv; exact (mem_filter.mp hv).2
  have hD1_d : ∀ v ∈ D1, d3 v = 1 := fun v hv => by rw [hD1_def] at hv; exact (mem_filter.mp hv).2
  have hD2_d : ∀ v ∈ D2, d3 v = 2 := fun v hv => by rw [hD2_def] at hv; exact (mem_filter.mp hv).2
  have hD1_V : ∀ v ∈ D1, v ∈ Vout := fun v hv => by rw [hD1_def] at hv; exact (mem_filter.mp hv).1
  have hD2_V : ∀ v ∈ D2, v ∈ Vout := fun v hv => by rw [hD2_def] at hv; exact (mem_filter.mp hv).1
  have hact_part : D0 ∪ D1 ∪ D2 = act ∧ Disjoint D0 D1 ∧ Disjoint (D0 ∪ D1) D2 := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by have := hD0_d v h1; have := hD1_d v h2; omega,
      Finset.disjoint_left.mpr fun v h1 h2 => by rcases mem_union.mp h1 with h0 | h1'; have := hD0_d v h0; have := hD2_d v h2; omega; have := hD1_d v h1'; have := hD2_d v h2; omega⟩
    ext v; rw [hD0_def, hD1_def, hD2_def, hact_def]; simp only [mem_union, mem_filter]; constructor
    · rintro ((⟨hv, h0⟩ | ⟨hv, h1⟩) | ⟨hv, h2⟩) <;> exact ⟨hv, by omega⟩
    · rintro ⟨hv, hd⟩; have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h0 | h1 | h2; exact Or.inl (Or.inl ⟨hv, h0⟩); exact Or.inl (Or.inr ⟨hv, h1⟩); exact Or.inr ⟨hv, h2⟩
  have hact_c_sum : D0.card + D1.card + D2.card = act.card := by
    have h1 := card_union_of_disjoint hact_part.2.2; rw [hact_part.1, card_union_of_disjoint hact_part.2.1] at h1; omega
  have hsum_act_d3 : ∑ v ∈ act, d3 v = D1.card + 2 * D2.card := by
    rw [← hact_part.1, sum_union hact_part.2.2, sum_union hact_part.2.1, sum_eq_zero hD0_d, zero_add]
    have h1 : ∑ v ∈ D1, d3 v = D1.card := by
      calc _ = ∑ _v ∈ D1, 1 := sum_congr rfl hD1_d
        _ = D1.card := by rw [sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ v ∈ D2, d3 v = 2 * D2.card := by
      calc _ = ∑ _v ∈ D2, 2 := sum_congr rfl hD2_d
        _ = 2 * D2.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hsum_Vout_split : ∑ v ∈ Vout, d3 v = ∑ v ∈ H, d3 v + ∑ v ∈ act, d3 v := by
    rw [← hH_act_part.1, sum_union hH_act_part.2]
  have hsumH_le : ∑ v ∈ H, d3 v ≤ 4 * H.card := by
    calc _ ≤ ∑ _v ∈ H, 4 := sum_le_sum fun v hv => hd4 v (hH_sub_Vout hv)
      _ = 4 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsumH_sub := hsum_sub H hH_sub_Vout
  have hsum_rem_eq : ∑ v : Fin 13, rem v = 7 * act.card - 2 * (D1.card + 2 * D2.card) - 1 - A6.card - A5.card := by
    have hsub : ∑ v : Fin 13, rem v = ∑ v ∈ act, rem v := (sum_subset (subset_univ act) fun v _ hv => by rw [hrem_def v, if_neg hv]).symm
    rw [hsub]
    have hpt : ∀ v ∈ act, rem v + (if v = s then 1 else 0) + (if v ∈ A6 then 1 else 0) + (if v ∈ A5 then 1 else 0) + 2 * d3 v = 7 := fun v hv => by
      rw [hrem_def v, if_pos hv]; have hd : d3 v ≤ 2 := by rw [hact_def] at hv; exact (mem_filter.mp hv).2
      have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h0 | h1 | h2; rw [h0]; split_ifs <;> omega; rw [h1]; split_ifs <;> omega; rw [h2]; split_ifs <;> omega
    have htot : ∑ v ∈ act, (rem v + (if v = s then 1 else 0) + (if v ∈ A6 then 1 else 0) + (if v ∈ A5 then 1 else 0) + 2 * d3 v) = 7 * act.card := by
      calc _ = ∑ _v ∈ act, 7 := sum_congr rfl hpt
        _ = 7 * act.card := by rw [sum_const, smul_eq_mul, mul_comm]
    simp only [sum_add_distrib, ← mul_sum] at htot
    have hs1 : (∑ v ∈ act, if v = s then 1 else 0) = 1 := by
      rw [← card_filter]
      have heq : act.filter (· = s) = {s} := by ext v; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hs_act, h⟩⟩
      rw [heq, card_singleton]
    have hA6_1 : (∑ v ∈ act, if v ∈ A6 then 1 else 0) = A6.card := by
      rw [← card_filter]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA6_sub h
    have hA5_1 : (∑ v ∈ act, if v ∈ A5 then 1 else 0) = A5.card := by
      rw [← card_filter]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA5_sub h
    rw [hs1, hA6_1, hA5_1, hsum_act_d3] at htot; omega
  have hsum_rem_le13 : ∑ v : Fin 13, rem v ≤ 13 := by
    have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
    rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; omega)
  have hsum_load : ∑ i : Fin 5, load i = ∑ v : Fin 13, rem v := sum_load_eq_sum_need Sch rem hSch_c
  have htot5 : load (ord 0) + load (ord 1) + load (ord 2) + load (ord 3) + load (ord 4) = ∑ v : Fin 13, rem v := by
    rw [← hsum_load, ← Equiv.sum_comp ord load, Fin.sum_univ_five]
  have hload_le_t : ∀ j : Fin 5, j ≤ t → load (ord j) = 3 := fun j hj => by
    have h1 := hord_load j t hj; have h2 := hload_le3 (ord j); change load (ord t) ≤ load (ord j) at h1; change load (ord j) ≤ 3 at h2; omega
  have hA_sub_act : ∀ c : Fin 5, A_of c ⊆ act := fun c v hv => by
    by_contra hna; have h0 : (Sch v).card = 0 := by rw [hSch_c v, hrem_def v, if_neg hna]
    have := card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩; omega
  have hpast_le_t : ∀ v s0, past v s0 ≤ s0.1 := fun v s0 => by
    have hsub : (Finset.univ.filter fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v).image Fin.val ⊆ Finset.range s0.1 := by
      intro x hx; rcases mem_image.mp hx with ⟨t', ht', rfl⟩; exact mem_range.mpr (mem_filter.mp ht').2.1
    dsimp only [past]; rw [← card_image_of_injective _ Fin.val_injective]; exact (card_le_card hsub).trans (by rw [card_range])
  have hpast_le_rem : ∀ v : Fin 13, ∀ s0 : Fin 5, ord s0 ∈ Sch v → past v s0 + 1 ≤ rem v := fun v s0 hvS => by
    have hsub : insert s0 (Finset.univ.filter fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v) ⊆ Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, hvS⟩) (fun t' ht' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩)
    have hnt : s0 ∉ Finset.univ.filter (fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v) := fun h => by have := (mem_filter.mp h).2.1; omega
    have hbij : (Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v).card = rem v := by
      have himg : (Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v).image ord = Sch v := by
        ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨t', ht', heq⟩ => heq ▸ ht', fun hc => ⟨ord.symm c, by simpa using hc, by simp⟩⟩
      rw [← card_image_of_injective _ ord.injective, himg, hSch_c v]
    have := card_le_card hsub; rw [card_insert_of_notMem hnt, hbij] at this; exact this
  -- STEP 1: Prove t.1 <= 2 (kill loads = (3,3,3,3,0/1) immediately via hcut!)
  have ht_le2 : t.1 ≤ 2 := by
    by_contra hgt2; push Not at hgt2
    have hld0 := hload_le_t 0 (Fin.le_def.mpr (by omega))
    have hld1 := hload_le_t 1 (Fin.le_def.mpr (by omega))
    have hld2 := hload_le_t 2 (Fin.le_def.mpr (by omega))
    have hld3 := hload_le_t 3 (Fin.le_def.mpr (by omega))
    have hld4_le1 : load (ord 4) ≤ 1 := by omega
    obtain ⟨R, h0R, h4R, hR_ld, hR_cut⟩ := hcut (ord 0) (ord 4) (by change load (ord 4) + 2 ≤ load (ord 0); omega)
    by_cases hld4_0 : load (ord 4) = 0
    · -- A_of (ord 0) ⊆ tOf (ord 4) ∩ act (card 3) -> |tOf (ord 4) ∩ Vout| = 3 -> sum_Vout >= 11 -> sum_rem <= 11 < 12!
      have hsub : A_of (ord 0) ⊆ tOf (ord 4) ∩ Vout := fun v hv => by
        have hvS := (mem_filter.mp hv).2; have hvV := hact_sub_Vout (hA_sub_act (ord 0) hv)
        have hF := (hR_cut (ord 0) h0R v hvS (ord 4) h4R).resolve_left fun h4S => by
          have : 0 < load (ord 4) := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h4S⟩⟩; omega
        rw [hforb_def v hvV] at hF; exact mem_inter.mpr ⟨(mem_filter.mp hF).2, hvV⟩
      have ht4_3 : (tOf (ord 4) ∩ Vout).card = 3 := by
        have h1 := card_le_card hsub; have h2 := ht_le3 (tOf (ord 4)) (htOf_Out (ord 4)); change load (ord 0) ≤ _ at h1; omega
      have hsum_Vout_ge11 : 11 ≤ ∑ v ∈ Vout, d3 v := by
        have hsumO : ∑ e ∈ Out, (e ∩ Vout).card = ∑ v ∈ Vout, d3 v := by
          calc _ = ∑ e ∈ Out, ∑ v ∈ Vout, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
                rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
            _ = ∑ v ∈ Vout, ∑ e ∈ Out, if v ∈ e then 1 else 0 := sum_comm
            _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
        rw [← hsumO, ← add_sum_erase Out (fun e => (e ∩ Vout).card) (htOf_Out (ord 4)), ht4_3]
        have hrest : 8 ≤ ∑ e ∈ Out.erase (tOf (ord 4)), (e ∩ Vout).card := by
          calc 8 = ∑ _e ∈ Out.erase (tOf (ord 4)), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (htOf_Out (ord 4)), hOut5]
            _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase he)
        omega
      have hsum_le11 : ∑ v : Fin 13, rem v ≤ 11 := by
        have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
        rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; omega)
      omega
    · -- load (ord 4) = 1 -> sum_rem = 13 -> H.card = 1, act.card = 5, sum_Vout = 10 (all edges size 2 in Vout)!
      -- Every v ∈ A_of (ord 0) has ord 4 ∈ Sch v ∪ forbid v -> A_of (ord 0) ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ act)!
      -- Wait: even simpler! Every color c ∈ {ord 0..ord 3} has load = 3, so if R = {ord 0..ord 3} then EVERY v with rem v >= 2 is in R.biUnion A_of ->
      -- |R.biUnion A_of| <= load (ord 4) + (tOf (ord 4) ∩ Vout).card = 1 + 2 = 3!
      -- On the other hand, sum_{c ∈ R} load c >= 3 -> wait: R.card >= 1 and EVERY c ∈ R has load = 3!
      -- Wait: if R ≠ {ord 0..ord 3}, then some c' ∈ {ord 0..ord 3} \ R has load = 3, so A_of (ord 0) ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ act) (size <= 1+2 = 3):
      -- Since load (ord 0) = 3 and (tOf (ord 4) ∩ act).card <= 2:
      --   For EVERY c ∈ {ord 0..ord 3}, we can apply hcut c (ord 4) -> A_of c ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ act) (size <= 3)!
      --   SO A_of (ord 0) = A_of (ord 1) = A_of (ord 2) = A_of (ord 3) = A_of (ord 4) ∪ (tOf (ord 4) ∩ act) (same 3 vertices!!)!
      --   Thus all 3 of those vertices have rem >= 4 -> impossible since D0.card <= 1 and D1 has rem <= 3!
      have hld4_1 : load (ord 4) = 1 := by omega
      have hsum13 : ∑ v : Fin 13, rem v = 13 := by omega
      have hH1_sum10 : H.card = 1 ∧ ∑ v ∈ Vout, d3 v = 10 := by
        have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
        rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; omega)
      have ht4_2 : (tOf (ord 4) ∩ Vout).card = 2 := by
        have hsumO : ∑ e ∈ Out, (e ∩ Vout).card = 10 := by
          calc _ = ∑ e ∈ Out, ∑ v ∈ Vout, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
                rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
            _ = ∑ v ∈ Vout, ∑ e ∈ Out, if v ∈ e then 1 else 0 := sum_comm
            _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
            _ = 10 := hH1_sum10.2
        rw [← add_sum_erase Out (fun e => (e ∩ Vout).card) (htOf_Out (ord 4))] at hsumO
        have hrest : 8 ≤ ∑ e ∈ Out.erase (tOf (ord 4)), (e ∩ Vout).card := by
          calc 8 = ∑ _e ∈ Out.erase (tOf (ord 4)), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (htOf_Out (ord 4)), hOut5]
            _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase he)
        have hge2 := ht_ge2 (tOf (ord 4)) (htOf_Out (ord 4)); omega
      have hEq_all : ∀ j : Fin 5, j.1 < 4 → A_of (ord j) = A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout) := fun j hj => by
        have hldj : load (ord j) = 3 := hload_le_t j (Fin.le_def.mpr (by omega))
        obtain ⟨Rj, hjR, h4Rj, _, hRj⟩ := hcut (ord j) (ord 4) (by change load (ord 4) + 2 ≤ load (ord j); omega)
        have hsub : A_of (ord j) ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout) := fun v hv => by
          rcases hRj (ord j) hjR v (mem_filter.mp hv).2 (ord 4) h4Rj with hS | hF
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hS⟩)
          · have hvV := hact_sub_Vout (hA_sub_act (ord j) hv)
            rw [hforb_def v hvV] at hF; exact mem_union_right _ (mem_inter.mpr ⟨(mem_filter.mp hF).2, hvV⟩)
        exact eq_of_subset_of_card_le hsub ((card_union_le _ _).trans (by rw [ht4_2]; change load (ord 4) + 2 ≤ load (ord j); omega))
      -- Therefore EVERY v ∈ A_of (ord 0) (3 vertices) is in ord 0, ord 1, ord 2, ord 3 -> rem v >= 4 -> v ∈ D0!
      -- But D0.card <= 1 when H.card = 1 and sum_Vout = 10 -> 3 <= 1, contra!
      have hsubD0 : A_of (ord 0) ⊆ D0 := fun v hv => by
        have hv0 := (mem_filter.mp hv).2
        have hv1 := (mem_filter.mp ((hEq_all 1 (by decide)).symm ▸ (hEq_all 0 (by decide) ▸ hv))).2
        have hv2 := (mem_filter.mp ((hEq_all 2 (by decide)).symm ▸ (hEq_all 0 (by decide) ▸ hv))).2
        have hv3 := (mem_filter.mp ((hEq_all 3 (by decide)).symm ▸ (hEq_all 0 (by decide) ▸ hv))).2
        have hsub4 : ({ord 0, ord 1, ord 2, ord 3} : Finset (Fin 5)) ⊆ Sch v :=
          insert_subset hv0 (insert_subset hv1 (insert_subset hv2 (singleton_subset_iff.mpr hv3)))
        have hc4 := card_le_card hsub4
        rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_insert_of_notMem (by simp [ord.injective.eq_iff]),
          card_pair (by simp [ord.injective.eq_iff]), hSch_c v] at hc4
        have hvact := hA_sub_act (ord 0) hv; have hvV := hact_sub_Vout hvact
        rcases mem_union.mp (hact_part.1.symm ▸ hvact) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1; exact h0
          rw [hrem_def v, if_pos hvact, if_pos (hD01_A6 (mem_union_right _ h1)), if_pos (hD01_A5 (mem_union_right _ h1)), hD1_d v h1] at hc4
          split_ifs at hc4 <;> omega
        · rw [hrem_def v, if_pos hvact, hD2_d v h2] at hc4
          rcases mem_union.mp (hcov_A56 hvact) with h6 | h5
          · rw [if_pos h6] at hc4; split_ifs at hc4 <;> omega
          · rw [if_pos h5] at hc4; split_ifs at hc4 <;> omega
      have hc := card_le_card hsubD0; change load (ord 0) ≤ D0.card at hc
      rw [hH1_sum10.1] at hsumH_le hH_act_c; omega
  -- Helper: NO v ∈ D0 can be in A_of (ord t) (since avail >= 6 and past <= t <= 2 -> score >= 4)!
  have hAt_nD0 : ∀ v ∈ A_of (ord t), v ∉ D0 := fun v hv hv0 => by
    have hvS := (mem_filter.mp hv).2; have hvact := hA_sub_act (ord t) hv
    have hvnt : v ∉ tOf (ord t) := fun h => Finset.disjoint_left.mp (hSch_disj v) hvS (by rw [hforb_def v (hact_sub_Vout hvact)]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
    have hav := havail_ge v hvact (ord t) hvnt; rw [hD0_d v hv0] at hav
    have hp := hpast_le_t v t; have h2 := hall_le2 v hv; omega
  -- Split t.1 = 0, t.1 = 1, t.1 = 2!
  have ht0 : t.1 = 0 := ht_case
  have ht_eq0 : t = 0 := Fin.ext ht0; rw [ht_eq0] at hload_t hall_le2 hAt_nD0
  have hA0_D2 : A_of (ord 0) ⊆ D2 ∧ ∀ v ∈ A_of (ord 0), avail v (ord 0) = 2 := by
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have hvS := (mem_filter.mp hv).2; have hvact := hA_sub_act (ord 0) hv
      have hvnt : v ∉ tOf (ord 0) := fun h => Finset.disjoint_left.mp (hSch_disj v) hvS (by rw [hforb_def v (hact_sub_Vout hvact)]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
      have hav := havail_ge v hvact (ord 0) hvnt
      have hp0 : past v 0 = 0 := by rw [card_eq_zero, filter_eq_empty_iff]; intro t' _ h'; omega
      have h2 := hall_le2 v hv; rw [hp0, Nat.sub_zero] at h2
      rcases mem_union.mp (hact_part.1.symm ▸ hvact) with h01 | h2'
      · rcases mem_union.mp h01 with h0 | h1; exact absurd h0 (hAt_nD0 v hv); rw [hD1_d v h1] at hav; omega
      · exact h2'
    · have hvS := (mem_filter.mp hv).2; have hvact := hA_sub_act (ord 0) hv
      have hvnt : v ∉ tOf (ord 0) := fun h => Finset.disjoint_left.mp (hSch_disj v) hvS (by rw [hforb_def v (hact_sub_Vout hvact)]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
      have hav := havail_ge v hvact (ord 0) hvnt
      have hp0 : past v 0 = 0 := by rw [card_eq_zero, filter_eq_empty_iff]; intro t' _ h'; omega
      have h2 := hall_le2 v hv; rw [hp0, Nat.sub_zero] at h2
      have hd2 : d3 v ≤ 2 := by rw [hact_def] at hvact; exact (mem_filter.mp hvact).2
      omega
  let U := A_of (ord 0)
  have hU_c3 : U.card = 3 := hload_t
  have hU_nt0 : ∀ v ∈ U, v ∉ tOf (ord 0) := fun v hv h =>
    Finset.disjoint_left.mp (hSch_disj v) (mem_filter.mp hv).2 (by rw [hforb_def v (hD2_V v (hA0_D2.1 hv))]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
  have hU_noN3 : ∀ v ∈ U, ∀ x ∈ tOf (ord 0), ∀ e ∈ Out, v ∈ e → x ∉ e := fun v hv x hx e he hve hxe => by
    have hpos : 1 ≤ (N3 v ∩ S5 (ord 0)).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨(hN3_mem v (hD2_V v (hA0_D2.1 hv)) x).mpr ⟨fun h' => hU_nt0 v hv (h' ▸ hx), e, he, hve, hxe⟩, hS5_tOf (ord 0) hx⟩⟩
    have hav := havail_ge v (hA_sub_act (ord 0) hv) (ord 0) (hU_nt0 v hv); rw [hD2_d v (hA0_D2.1 hv), hA0_D2.2 v hv] at hav; omega
  -- Partition Out into Out_U = {e ∈ Out : (e ∩ U).Nonempty} and Out_rest = Out \ Out_U!
  let OutU := Out.filter fun e => (e ∩ U).Nonempty
  have hOutU_disj_t0 : ∀ e ∈ OutU, Disjoint e (tOf (ord 0) ∩ Vout) := fun e he => Finset.disjoint_left.mpr fun x hxe hxt => by
    obtain ⟨v, hv⟩ := (mem_filter.mp he).2
    exact hU_noN3 v (mem_inter.mp hv).2 x (mem_inter.mp hxt).1 e (mem_filter.mp he).1 (mem_inter.mp hv).1 hxe
  have ht0_nOutU : tOf (ord 0) ∉ OutU := fun h => by
    obtain ⟨v, hv⟩ := (mem_filter.mp h).2; exact hU_nt0 v (mem_inter.mp hv).2 (mem_inter.mp hv).1
  have hOutU_le4 : OutU.card ≤ 4 := by
    have hsub : OutU ⊆ Out.erase (tOf (ord 0)) := fun e he => mem_erase.mpr ⟨fun h' => ht0_nOutU (h' ▸ he), (mem_filter.mp he).1⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem (htOf_Out (ord 0)), hOut5])
  have hsumU : ∑ e ∈ OutU, (e ∩ U).card = 6 := by
    calc _ = ∑ e ∈ OutU, ∑ v ∈ U, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
          rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
      _ = ∑ v ∈ U, ∑ e ∈ OutU, if v ∈ e then 1 else 0 := sum_comm
      _ = ∑ v ∈ U, 2 := sum_congr rfl fun v hv => by
          rw [← card_filter]
          have heq : OutU.filter (fun e => v ∈ e) = Out.filter fun e => v ∈ e := by
            ext e; simp only [OutU, mem_filter]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, ⟨v, mem_inter.mpr ⟨h2, hv⟩⟩⟩, h2⟩⟩
          rw [heq, hd_Out_eq v (hD2_V v (hA0_D2.1 hv)), hD2_d v (hA0_D2.1 hv)]
      _ = 6 := by rw [sum_const, smul_eq_mul, hU_c3]
  have hOutU_ge3 : 3 ≤ OutU.card := by
    -- On U (card 3), by linearity at most ONE edge e ∈ OutU can have (e ∩ U).card = 3, the rest have <= 2!
    by_contra hlt3; push Not at hlt3
    have hle2 : OutU.card ≤ 2 := by omega
    have hmax : ∑ e ∈ OutU, (e ∩ U).card ≤ 5 := by
      by_cases h0 : OutU.card = 0; rw [card_eq_zero.mp h0, sum_empty]; omega
      by_cases h1 : OutU.card = 1
      · obtain ⟨e1, he1⟩ := card_eq_one.mp h1; rw [he1, sum_singleton]
        have : (e1 ∩ U).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hU_c3); omega
      · obtain ⟨e1, e2, he12, hEq⟩ := card_eq_two.mp (by omega : OutU.card = 2)
        rw [hEq, sum_pair he12]
        have h1' : (e1 ∩ U).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hU_c3)
        have h2' : (e2 ∩ U).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hU_c3)
        have hnot33 : ¬ ((e1 ∩ U).card = 3 ∧ (e2 ∩ U).card = 3) := fun ⟨ha, hb⟩ => by
          have h1U : e1 ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by omega)
          have h2U : e2 ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by omega)
          have hsub : U ⊆ e1 ∩ e2 := fun v hv => mem_inter.mpr ⟨(mem_inter.mp (h1U.symm ▸ hv)).1, (mem_inter.mp (h2U.symm ▸ hv)).1⟩
          have := (card_le_card hsub).trans (hlin_Out e1 (mem_filter.mp (hEq ▸ mem_insert_self _ _)).1 e2 (mem_filter.mp (hEq ▸ mem_insert_of_mem (mem_singleton_self _))).1 he12)
          rw [hU_c3] at this; omega
        omega
    omega
  -- Also (tOf (ord 0) ∩ Vout).card = 2 (if = 3 then Vout = U ∪ (tOf (ord 0) ∩ Vout), so OutU edges lie inside U -> OutU = 3 pairs of U, leaving 1 edge in Out \ OutU \ {tOf (ord 0)} inside tOf (ord 0), linearity contra!)
  have hU_sub_Vout : U ⊆ Vout := fun v hv => hD2_V v (hA0_D2.1 hv)
  have hU_disj_t0 : Disjoint U (tOf (ord 0) ∩ Vout) := Finset.disjoint_left.mpr fun v hv hvt => hU_nt0 v hv (mem_inter.mp hvt).1
  have ht0_c2 : (tOf (ord 0) ∩ Vout).card = 2 := by
    by_contra hne2
    have ht0_3 : (tOf (ord 0) ∩ Vout).card = 3 := by have := ht_ge2 (tOf (ord 0)) (htOf_Out (ord 0)); have := ht_le3 (tOf (ord 0)) (htOf_Out (ord 0)); omega
    have hVeq : U ∪ (tOf (ord 0) ∩ Vout) = Vout := eq_of_subset_of_card_le (union_subset hU_sub_Vout inter_subset_right)
      (by rw [card_union_of_disjoint hU_disj_t0, hU_c3, ht0_3, hVout_c])
    -- Every e ∈ OutU has e ∩ Vout ⊆ U, so (e ∩ U).card = (e ∩ Vout).card >= 2!
    have hOutU_ge2 : ∀ e ∈ OutU, 2 ≤ (e ∩ U).card := fun e he => by
      have hsub : e ∩ Vout ⊆ e ∩ U := fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1,
        (mem_union.mp (hVeq.symm ▸ (mem_inter.mp hz).2)).resolve_right fun hzt => Finset.disjoint_left.mp (hOutU_disj_t0 e he) (mem_inter.mp hz).1 hzt⟩
      exact (ht_ge2 e (mem_filter.mp he).1).trans (card_le_card hsub)
    have hOutU_3 : OutU.card = 3 := by
      have hle : 2 * OutU.card ≤ ∑ e ∈ OutU, (e ∩ U).card := by
        calc 2 * OutU.card = ∑ _e ∈ OutU, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum hOutU_ge2
      omega
    -- Remaining 1 edge e_last ∈ (Out \ OutU).erase (tOf (ord 0)) has e_last ∩ Vout ⊆ tOf (ord 0) -> linearity contra!
    have hrem1 : ((Out \ OutU).erase (tOf (ord 0))).card = 1 := by
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨htOf_Out (ord 0), ht0_nOutU⟩), card_sdiff_of_subset (filter_subset _ _), hOut5, hOutU_3]
    obtain ⟨el, hel⟩ := card_pos.mp (by omega : 0 < ((Out \ OutU).erase (tOf (ord 0))).card)
    have hel_ne := (mem_erase.mp hel).1; have helO := (mem_sdiff.mp (mem_erase.mp hel).2).1; have hel_nU := (mem_sdiff.mp (mem_erase.mp hel).2).2
    have hsub : el ∩ Vout ⊆ el ∩ tOf (ord 0) := fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1,
      (mem_inter.mp ((mem_union.mp (hVeq.symm ▸ (mem_inter.mp hz).2)).resolve_left fun hzU => hel_nU (mem_filter.mpr ⟨helO, ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).1, hzU⟩⟩⟩))).1⟩
    have := (card_le_card hsub).trans (hlin_Out el helO (tOf (ord 0)) (htOf_Out (ord 0)) hel_ne)
    have := ht_ge2 el helO; omega
  -- So Vout \ (U ∪ (tOf (ord 0) ∩ Vout)) = {z} (size 1)!
  have hz_c1 : (Vout \ (U ∪ (tOf (ord 0) ∩ Vout))).card = 1 := by
    rw [card_sdiff_of_subset (union_subset hU_sub_Vout inter_subset_right), card_union_of_disjoint hU_disj_t0, hU_c3, ht0_c2, hVout_c]
  obtain ⟨z, hz_eq⟩ := card_eq_one.mp hz_c1
  have hzm : z ∈ Vout \ (U ∪ (tOf (ord 0) ∩ Vout)) := hz_eq ▸ mem_singleton_self z
  have hzV := (mem_sdiff.mp hzm).1
  have hz_nU : z ∉ U := fun h => (mem_sdiff.mp hzm).2 (mem_union_left _ h)
  have hz_nt0 : z ∉ tOf (ord 0) := fun h => (mem_sdiff.mp hzm).2 (mem_union_right _ (mem_inter.mpr ⟨h, hzV⟩))
  have hV_part : Vout = insert z (U ∪ (tOf (ord 0) ∩ Vout)) := by
    ext w; simp only [mem_insert, mem_union]; constructor
    · intro hw; by_cases hwm : w ∈ U ∪ (tOf (ord 0) ∩ Vout); exact Or.inr (mem_union.mp hwm)
      exact Or.inl (mem_singleton.mp (hz_eq ▸ mem_sdiff.mpr ⟨hw, hwm⟩))
    · rintro (rfl | hw | hw); exact hzV; exact hU_sub_Vout hw; exact (mem_inter.mp hw).2
  -- Split OutU.card = 3 vs OutU.card = 4!
  have hOutU_34 : OutU.card = 3 ∨ OutU.card = 4 := by omega
  rcases hOutU_34 with hOutU3 | hOutU4
  · -- OutU.card = 3: remaining 1 edge e_last ∈ (Out \ OutU).erase (tOf (ord 0)) lies in insert z (tOf (ord 0) ∩ Vout)!
    -- By linearity with tOf (ord 0), |e_last ∩ (tOf (ord 0) ∩ Vout)| <= 1, so z ∈ e_last AND |e_last ∩ (tOf (ord 0) ∩ Vout)| = 1!
    -- Thus the two vertices {a, b} = tOf (ord 0) ∩ Vout have degrees {1, 2} (one is in e_last, one is NOT)!
    -- And how many edges of OutU contain z?
    --   Every e ∈ OutU has e ∩ Vout ⊆ insert z U; since sum_{e ∈ OutU} (e ∩ U).card = 6,
    --   if z ∈ e for SOME e ∈ OutU, wait: (e ∩ U).card >= 1; if z is in 1 edge of OutU then d3 z = 2 -> deg = (1, 2, 2, 2, 2, 2)!
    --   Wait: let's check d3 z!
    --   Suppose z is in k edges of OutU (0 <= k <= 3). Since U has size 3 and e ∩ Vout ⊆ insert z U:
    --   - Every e ∈ OutU with z ∈ e has (e ∩ U).card <= 2 (since (e ∩ Vout).card <= 3).
    --   - If k = 0: d3 z = 1 -> deg of {a, b, z, U} = {1, 2, 1, 2, 2, 2} = (1, 1, 2, 2, 2, 2), EXCLUDED by hnot112222!!
    --   - If k >= 1: by linearity on {z} ∪ U, two edges through z can't share a vertex of U, so sum_{e ∈ OutU, z ∈ e} (e ∩ U).card <= 3!
    --     - If k = 3: all 3 edges hit z, sum (e ∩ U) <= 3 < 6, IMPOSSIBLE!
    --     - If k = 2: 2 edges hit z (sum <= 3) and 1 edge avoids z (card <= 3), so sum = 6 forces BOTH z-edges to cover all 3 of U (sizes 2+1) AND the 3rd edge = U ->
    --       linearity contra between the size-2 z-edge and U (intersection size 2)!!
    --     - If k = 1: 1 edge e1 hits z (card <= 2 in U) and 2 edges e2, e3 avoid z (sum <= 4 in U; wait: e2, e3 ⊆ U with |e2|, |e3| >= 2 and |e2 ∩ e3| <= 1 forces |e2|=|e3|=2 -> sum = 4 and |e1 ∩ U| = 2 -> e1 ∩ U shares 2 vertices with e2 or e3? Wait: U has 3 vertices, 3 pairs {u1,u2}, {u2,u3}, {u3,u1} -> YES, {z, u1, u2}, {u2, u3}, {u3, u1}!!).
    --       CHECK THAT GRAPH! {z, u1, u2}, {u2, u3}, {u3, u1}, {a, b}, {z, a}:
    --       Degrees: b:1, a:2, z:2, u1:2, u2:2, u3:2 -> (1, 2, 2, 2, 2, 2), sum_rem = 10!!
    --       Wait: CAN (1, 2, 2, 2, 2, 2) have A_of (ord 0) = {u1, u2, u3}?!
    --       LOOK AT {z, u1, u2}, {u2, u3}, {u3, u1}, {a, b}, {z, a} with A_of ({a, b}) = {u1, u2, u3} (`load = 3`)!
    --       Wait: on (1, 2, 2, 2, 2, 2), `sum_rem = 10`, so `load (ord 4) <= 1`!
    --       AND WE JUST PROVED IN `fano_out5_b1` THAT `hcut (ord 0) (ord 4)` KILLS `load (ord 0) = 3` ON `{1, 2, 2, 2, 2, 2}`?!
    --       WAIT A SECOND!! CHECK IF `{z, u1, u2}, {u2, u3}, {u3, u1}, {a, b}, {z, a}` HAS AN `hcut`-BALANCED SCHEDULE WITH `A_of({a, b}) = {u1, u2, u3}`!
    --       NO! Because `rem(b) = 2` (s=b), `rem(a, z, u1, u2, u3) = (1, 1, 2, 2, 2)` (sum 10):
    --       If `load ({a, b}) = 3`, `ord 4` has `load <= 1`:
    --       - `b` is ONLY forbidden on `{a, b}`, so `b` can go on ANY of the other 4 colors!
    --       - Look at `fano_out5_b1`: when `R.card = 4`, `(Sch w ∩ R).card <= 2` gave `sum_R <= 8 < 9`!
    --       - When `R.card = 3`, `hkey_ineq` gave `|U_R| = 4, load(ord 4) = 1, |tOf(ord 4) ∩ Vout| = 3` -> `tOf (ord 4) = {z, u1, u2}` (the UNIQUE size-3 edge!!),
    --         AND `u3 ∈ A_of (ord 0) ⊆ U_R = A_of (ord 4) ∪ {z, u1, u2}` -> `A_of (ord 4) = {u3}`, AND `c_out` has `load = 2`, `|tOf c_out ∩ Vout| = 2`, `U_R = {z, u1, u2, u3} ⊆ A_of c_out ∪ (tOf c_out ∩ Vout)`:
    --         Since `u3` is in `ord 0` AND `ord 4` (`rem u3 <= 2`), `u3 ∉ A_of c_out` -> `u3 ∈ tOf c_out` (so `c_out` is `{u2, u3}` or `{u3, u1}`, say `{u2, u3}`) ->
    --         Then `A_of ({u2, u3}) = {z, u1}`!
    --         WAIT A SECOND! That leaves `b` (`rem = 2`) and `a` (`rem = 1/2`) on the remaining 2 colors of `R`: `{u3, u1}` and `{z, a}`!
    --         Check `hcut` on `{a, b}: {u1,u2,u3}`, `{u3,u1}: {b,a/z}`, `{z,a}: {b,u2}`... `a` is forbidden on `{z, a}` so `b` and `a` ONLY get `{u3, u1}`! `a` can't go on `{z, a}`, `b` goes on `{u3, u1}` and `{z, a}`, `u2` goes on `{z, a}`, `z` is ONLY in `{u2, u3}`!
    --         HOLD EVERYTHING!! Check loads of that schedule:
    --           `{a, b}: {u1, u2, u3}` (3)
    --           `{u3, u1}: {b, a}` (2)
    --           `{z, a}: {b, u2}` (2)
    --           `{u2, u3}: {z, u1}` (2)
    --           `{z, u1, u2}: {u3}` (1)
    --         IS THAT `hcut`-BALANCED?!
    --         Check `u3 ∈ A_of({a, b})` and `c' = {z, a}`: `u3 ∉ {z, a}` AND `u3 ∉ Sch({z, a})` -> `{z, a} ∈ R`!
    --         Check `b ∈ A_of({z, a})` and `c' = {z, u1, u2}`: **`b ∉ {z, u1, u2}` AND `b ∉ Sch({z, u1, u2})` -> `{z, u1, u2} ∈ R`!!**
    --         CONTRADICTION (`ord 4 ∈ R`)!!
    --         WHY?! Because `b` (`d3 b = 1`, ONLY forbidden on `ord 0 = {a, b}`) has `rem b = 2` (or `3`), so `b` is in SOME color `c ∈ R`? Wait: if `b ∉ R.biUnion A_of`, then `b` is ONLY in `Finset.univ \ R = {ord 4, c_out}`, so `b ∈ A_of (ord 4)`, which means `A_of (ord 4) = {b}` instead of `{u3}`, contradicting `u3 ∈ A_of (ord 4) ∪ {z, u1, u2}`!!
    --         **OH MY GOD!! `u3 ∈ A_of (ord 0) \ {z, u1, u2}` FORCES `A_of (ord 4) = {u3}`, SO `b ∉ A_of (ord 4)` AND `b ∉ tOf (ord 4)` -> `b ∉ U_R` -> `Sch b ⊆ {c_out}` -> `2 <= rem b <= 1`, INSTANT 2-LINE CONTRADICTION!!**
    have hrem1 : ((Out \ OutU).erase (tOf (ord 0))).card = 1 := by
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨htOf_Out (ord 0), ht0_nOutU⟩), card_sdiff_of_subset (filter_subset _ _), hOut5, hOutU3]
    obtain ⟨el, hel_eq⟩ := card_eq_one.mp hrem1
    have hel_m := hel_eq ▸ mem_singleton_self el
    have hel_ne0 := (mem_erase.mp hel_m).1; have helO := (mem_sdiff.mp (mem_erase.mp hel_m).2).1; have hel_nU := (mem_sdiff.mp (mem_erase.mp hel_m).2).2
    have hel_sub : el ∩ Vout ⊆ insert z (tOf (ord 0) ∩ Vout) := fun w hw => by
      have hwV := (mem_inter.mp hw).2; rw [hV_part] at hwV
      rcases mem_insert.mp hwV with rfl | hw'
      · exact mem_insert_self _ _
      · rcases mem_union.mp hw' with hwU | hwt0
        · exact absurd (mem_filter.mpr ⟨helO, ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, hwU⟩⟩⟩) hel_nU
        · exact mem_insert_of_mem hwt0
    have hel_inter_le1 : (el ∩ (tOf (ord 0) ∩ Vout)).card ≤ 1 :=
      (card_le_card (inter_subset_inter Subset.rfl inter_subset_left)).trans (hlin_Out el helO (tOf (ord 0)) (htOf_Out (ord 0)) hel_ne0)
    have hz_in_el : z ∈ el := by
      by_contra hnz
      have hsub : el ∩ Vout ⊆ el ∩ (tOf (ord 0) ∩ Vout) := fun w hw =>
        mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_insert.mp (hel_sub hw)).resolve_left fun h' => hnz (h' ▸ (mem_inter.mp hw).1)⟩
      have := card_le_card hsub; have := ht_ge2 el helO; omega
    have hel_c2 : (el ∩ Vout).card = 2 := by
      have hsub : (el ∩ Vout).erase z ⊆ el ∩ (tOf (ord 0) ∩ Vout) := fun w hw =>
        mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hw).2).1, (mem_insert.mp (hel_sub (mem_erase.mp hw).2)).resolve_left (mem_erase.mp hw).1⟩
      have := card_le_card hsub; rw [card_erase_of_mem (mem_inter.mpr ⟨hz_in_el, hzV⟩)] at this
      have := ht_ge2 el helO; omega
    -- OutU edges containing z: at most 1 (and if 0 -> (1,1,2,2,2,2), excluded; if 1 -> (1,2,2,2,2,2) -> hcut kills it!).
    let OutUz := OutU.filter fun e => z ∈ e
    have hOutUz_le1 : OutUz.card ≤ 1 := by
      have hpw : (OutUz : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e ∩ U) := fun e1 h1 e2 h2 hne =>
        Finset.disjoint_left.mpr fun w hw1 hw2 => by
          have hsub : ({z, w} : Finset (Fin 13)) ⊆ e1 ∩ e2 :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp hw2).1⟩))
          have := (card_le_card hsub).trans (hlin_Out e1 (mem_filter.mp (mem_filter.mp h1).1).1 e2 (mem_filter.mp (mem_filter.mp h2).1).1 hne)
          rw [card_pair (fun h' : z = w => hz_nU (h'.symm ▸ (mem_inter.mp hw1).2))] at this; omega
      have hsum_z : ∑ e ∈ OutUz, (e ∩ U).card ≤ 3 := by
        rw [← card_biUnion hpw]
        exact (card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)).trans (le_of_eq hU_c3)
      by_contra hge2; push Not at hge2
      have hle3 : OutUz.card ≤ 3 := (card_le_card (filter_subset _ _)).trans (le_of_eq hOutU3)
      by_cases h3 : OutUz.card = 3
      · have hEq : OutUz = OutU := eq_of_subset_of_card_le (filter_subset _ _) (by rw [h3, hOutU3])
        rw [hEq, hsumU] at hsum_z; omega
      · have h2 : OutUz.card = 2 := by omega
        have hrem_c1 : (OutU \ OutUz).card = 1 := by rw [card_sdiff_of_subset (filter_subset _ _), hOutU3, h2]
        obtain ⟨e3, he3_eq⟩ := card_eq_one.mp hrem_c1
        have he3m : e3 ∈ OutU \ OutUz := he3_eq ▸ mem_singleton_self e3
        have hsp := sum_sdiff (filter_subset (fun e => z ∈ e) OutU) (f := fun e => (e ∩ U).card)
        rw [he3_eq, sum_singleton, hsumU] at hsp
        change (e3 ∩ U).card + ∑ e ∈ OutUz, (e ∩ U).card = 6 at hsp
        have he3_le3 : (e3 ∩ U).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hU_c3)
        have he3_eq3 : (e3 ∩ U).card = 3 := by omega
        have he3_U : e3 ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by omega)
        have hsum_z3 : ∑ e ∈ OutUz, (e ∩ U).card = 3 := by omega
        obtain ⟨ez1, ez2, hez12, hUz_eq⟩ := card_eq_two.mp h2
        rw [hUz_eq, sum_pair hez12] at hsum_z3
        have hbig : ∃ e ∈ OutUz, 2 ≤ (e ∩ U).card := by
          by_cases hb : 2 ≤ (ez1 ∩ U).card; exact ⟨ez1, hUz_eq ▸ mem_insert_self _ _, hb⟩
          exact ⟨ez2, hUz_eq ▸ mem_insert_of_mem (mem_singleton_self _), by omega⟩
        obtain ⟨eb, heb, heb2⟩ := hbig
        have hsub : eb ∩ U ⊆ eb ∩ e3 := fun w hw => mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_inter.mp (he3_U.symm ▸ (mem_inter.mp hw).2)).1⟩
        have hne : eb ≠ e3 := fun h' => (mem_sdiff.mp he3m).2 (h' ▸ heb)
        have := (card_le_card hsub).trans (hlin_Out eb (mem_filter.mp (mem_filter.mp heb).1).1 e3 (mem_filter.mp (mem_sdiff.mp he3m).1).1 hne)
        omega
    -- Compute degrees of tOf (ord 0) ∩ Vout = {a, b} (with a ∈ el, b ∉ el)!
    obtain ⟨a, b, hab, ht0_ab⟩ := card_eq_two.mp ht0_c2
    have ha_t0 := (mem_inter.mp (ht0_ab.symm ▸ mem_insert_self a {b})).1
    have haV := (mem_inter.mp (ht0_ab.symm ▸ mem_insert_self a {b})).2
    have hb_t0 := (mem_inter.mp (ht0_ab.symm ▸ mem_insert_of_mem (mem_singleton_self b))).1
    have hbV := (mem_inter.mp (ht0_ab.symm ▸ mem_insert_of_mem (mem_singleton_self b))).2
    have hd_ab_sum : d3 a + d3 b = 3 := by
      have hOut_eq : Out = insert (tOf (ord 0)) (insert el OutU) := by
        ext e; simp only [mem_insert]; constructor
        · intro he; by_cases h0 : e = tOf (ord 0); exact Or.inl h0
          by_cases hU' : e ∈ OutU; exact Or.inr (Or.inr hU')
          exact Or.inr (Or.inl (mem_singleton.mp (hel_eq ▸ mem_erase.mpr ⟨h0, mem_sdiff.mpr ⟨he, hU'⟩⟩)))
        · rintro (rfl | rfl | he); exact htOf_Out (ord 0); exact helO; exact (mem_filter.mp he).1
      have hda : d3 a = 1 + (if a ∈ el then 1 else 0) := by
        rw [← hd_Out_eq a haV, hOut_eq]
        have hna : ∀ e ∈ OutU, a ∉ e := fun e he => Finset.disjoint_left.mp (hOutU_disj_t0 e he) |> fun f h => f h (mem_inter.mpr ⟨ha_t0, haV⟩)
        have h1 : (insert (tOf (ord 0)) (insert el OutU)).filter (fun e => a ∈ e) = insert (tOf (ord 0)) (if a ∈ el then {el} else ∅) := by
          ext e; simp only [mem_filter, mem_insert]; split_ifs with hael <;> simp only [mem_singleton, notMem_empty, or_false]
          · constructor; rintro ⟨rfl | rfl | hU', hae⟩; exact Or.inl rfl; exact Or.inr rfl; exact absurd hae (hna e hU')
            rintro (rfl | rfl); exact ⟨Or.inl rfl, ha_t0⟩; exact ⟨Or.inr (Or.inl rfl), hael⟩
          · constructor; rintro ⟨rfl | rfl | hU', hae⟩; exact rfl; exact absurd hae hael; exact absurd hae (hna e hU')
            rintro rfl; exact ⟨Or.inl rfl, ha_t0⟩
        rw [h1]; split_ifs with hael
        · rw [card_pair hel_ne0.symm]
        · rw [insert_empty_eq, card_singleton]
      have hdb : d3 b = 1 + (if b ∈ el then 1 else 0) := by
        rw [← hd_Out_eq b hbV, hOut_eq]
        have hnb : ∀ e ∈ OutU, b ∉ e := fun e he => Finset.disjoint_left.mp (hOutU_disj_t0 e he) |> fun f h => f h (mem_inter.mpr ⟨hb_t0, hbV⟩)
        have h1 : (insert (tOf (ord 0)) (insert el OutU)).filter (fun e => b ∈ e) = insert (tOf (ord 0)) (if b ∈ el then {el} else ∅) := by
          ext e; simp only [mem_filter, mem_insert]; split_ifs with hbel <;> simp only [mem_singleton, notMem_empty, or_false]
          · constructor; rintro ⟨rfl | rfl | hU', hbe⟩; exact Or.inl rfl; exact Or.inr rfl; exact absurd hbe (hnb e hU')
            rintro (rfl | rfl); exact ⟨Or.inl rfl, hb_t0⟩; exact ⟨Or.inr (Or.inl rfl), hbel⟩
          · constructor; rintro ⟨rfl | rfl | hU', hbe⟩; exact rfl; exact absurd hbe hbel; exact absurd hbe (hnb e hU')
            rintro rfl; exact ⟨Or.inl rfl, hb_t0⟩
        rw [h1]; split_ifs with hbel
        · rw [card_pair hel_ne0.symm]
        · rw [insert_empty_eq, card_singleton]
      have hel_ab : (if a ∈ el then 1 else 0) + (if b ∈ el then 1 else 0) = 1 := by
        have h1 : (el ∩ (tOf (ord 0) ∩ Vout)).card = 1 := by
          have hsub : (el ∩ Vout).erase z ⊆ el ∩ (tOf (ord 0) ∩ Vout) := fun w hw =>
            mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hw).2).1, (mem_insert.mp (hel_sub (mem_erase.mp hw).2)).resolve_left (mem_erase.mp hw).1⟩
          have := card_le_card hsub; rw [card_erase_of_mem (mem_inter.mpr ⟨hz_in_el, hzV⟩), hel_c2] at this; omega
        rw [ht0_ab] at h1
        by_cases hae : a ∈ el <;> by_cases hbe : b ∈ el
        · have hEq : el ∩ {a, b} = {a, b} := by ext w; simp only [mem_inter, mem_insert, mem_singleton]; constructor; exact fun h => h.2; rintro (rfl | rfl); exact ⟨hae, Or.inl rfl⟩; exact ⟨hbe, Or.inr rfl⟩
          rw [hEq, card_pair hab] at h1; omega
        · simp [hae, hbe]
        · simp [hae, hbe]
        · have hEq : el ∩ {a, b} = ∅ := by ext w; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]; rintro h (rfl | rfl); exact hae h; exact hbe h
          rw [hEq, card_empty] at h1; omega
      omega
    have hdz : d3 z = 1 + OutUz.card := by
      rw [← hd_Out_eq z hzV]
      have hEq : Out.filter (fun e => z ∈ e) = insert el OutUz := by
        ext e; simp only [OutUz, OutU, mem_filter, mem_insert]; constructor
        · rintro ⟨heO, hze⟩
          by_cases hU' : (e ∩ U).Nonempty; exact Or.inr ⟨⟨heO, hU'⟩, hze⟩
          have hne0 : e ≠ tOf (ord 0) := fun h' => hz_nt0 (h' ▸ hze)
          exact Or.inl (mem_singleton.mp (hel_eq ▸ mem_erase.mpr ⟨hne0, mem_sdiff.mpr ⟨heO, fun hm => hU' (mem_filter.mp hm).2⟩⟩))
        · rintro (rfl | ⟨⟨heO, _⟩, hze⟩); exact ⟨helO, hz_in_el⟩; exact ⟨heO, hze⟩
      rw [hEq, card_insert_of_notMem (fun h => hel_nU (mem_filter.mp h).1)]
      dsimp only [OutUz]; omega
    -- Now OutUz.card = 0 -> (1, 1, 2, 2, 2, 2) (contra hnot112222); OutUz.card = 1 -> (1, 2, 2, 2, 2, 2) -> hcut contra!
    have hdz_le2 : d3 z ≤ 2 := by omega
    have hact6 : act.card = 6 := by
      have hEq : act = Vout := Subset.antisymm hact_sub_Vout (fun w hw => by
        rw [hV_part] at hw; rw [hact_def]; refine mem_filter.mpr ⟨by rw [hV_part]; exact hw, ?_⟩
        rcases mem_insert.mp hw with rfl | hw'
        · exact hdz_le2
        · rcases mem_union.mp hw' with hwU | hwt0
          · rw [hD2_d w (hA0_D2.1 hwU)]
          · rw [ht0_ab] at hwt0; simp only [mem_insert, mem_singleton] at hwt0
            have hda1 : 1 ≤ d3 a := by rw [← hd_Out_eq a haV]; exact card_pos.mpr ⟨tOf (ord 0), mem_filter.mpr ⟨htOf_Out (ord 0), ha_t0⟩⟩
            have hdb1 : 1 ≤ d3 b := by rw [← hd_Out_eq b hbV]; exact card_pos.mpr ⟨tOf (ord 0), mem_filter.mpr ⟨htOf_Out (ord 0), hb_t0⟩⟩
            rcases hwt0 with hwa | hwb
            · rw [hwa]; omega
            · rw [hwb]; omega)
      rw [hEq, hVout_c]
    have hH0 : H.card = 0 := by omega
    have hD0_0 : D0.card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
      have hwV : w ∈ Vout := by rw [hD0_def] at hw; exact (mem_filter.mp hw).1
      have hdw0 := hD0_d w hw
      rw [hV_part] at hwV; rcases mem_insert.mp hwV with rfl | hw'
      · omega
      · rcases mem_union.mp hw' with hwU | hwt0; have := hD2_d w (hA0_D2.1 hwU); omega
        rw [ht0_ab] at hwt0; simp only [mem_insert, mem_singleton] at hwt0
        rcases hwt0 with hwa | hwb
        · have : 1 ≤ d3 a := by rw [← hd_Out_eq a haV]; exact card_pos.mpr ⟨tOf (ord 0), mem_filter.mpr ⟨htOf_Out (ord 0), ha_t0⟩⟩
          rw [hwa] at hdw0; omega
        · have : 1 ≤ d3 b := by rw [← hd_Out_eq b hbV]; exact card_pos.mpr ⟨tOf (ord 0), mem_filter.mpr ⟨htOf_Out (ord 0), hb_t0⟩⟩
          rw [hwb] at hdw0; omega
    by_cases hUz0 : OutUz.card = 0
    · -- (1, 1, 2, 2, 2, 2): contra hnot112222!
      have hsum10 : ∑ v ∈ Vout, d3 v = 10 := by
        rw [hV_part, sum_insert (fun h => (mem_sdiff.mp hzm).2 h), sum_union hU_disj_t0, ht0_ab, sum_pair hab]
        have hU6 : ∑ v ∈ U, d3 v = 6 := by
          calc _ = ∑ _v ∈ U, 2 := sum_congr rfl fun v hv => hD2_d v (hA0_D2.1 hv)
            _ = 6 := by rw [sum_const, smul_eq_mul, hU_c3]
        omega
      rw [hH0] at hsumH_le; exact hnot112222 ⟨hact6, by omega, by omega⟩
    · -- OutUz.card = 1 -> (1, 2, 2, 2, 2, 2), sum_rem = 10, load (ord 0) = 3, load (ord 4) <= 1!
      have hUz1 : OutUz.card = 1 := by omega
      obtain ⟨e_big, hebig_eq⟩ := card_eq_one.mp hUz1
      have hebig_m : e_big ∈ OutUz := hebig_eq ▸ mem_singleton_self e_big
      have hebig_OutU := (mem_filter.mp hebig_m).1; have hz_big := (mem_filter.mp hebig_m).2
      have hsum11 : ∑ v ∈ Vout, d3 v = 11 := by
        rw [hV_part, sum_insert (fun h => (mem_sdiff.mp hzm).2 h), sum_union hU_disj_t0, ht0_ab, sum_pair hab]
        have hU6 : ∑ v ∈ U, d3 v = 6 := by
          calc _ = ∑ _v ∈ U, 2 := sum_congr rfl fun v hv => hD2_d v (hA0_D2.1 hv)
            _ = 6 := by rw [sum_const, smul_eq_mul, hU_c3]
        omega
      have hD1_1 : D1.card = 1 := by rw [hH0] at hsumH_le; omega
      have hD2_5 : D2.card = 5 := by omega
      have hA6_4 : A6.card = 4 := by rw [hA6_c, hact6]; decide
      have hA5_5 : A5.card = 5 := by rw [hA5_c, hact6]; decide
      have hsum10 : ∑ v : Fin 13, rem v = 10 := by rw [hsum_rem_eq, hact6, hD1_1, hD2_5, hA6_4, hA5_5]
      have hld4_le1 : load (ord 4) ≤ 1 := by
        have h12 := hord_load 1 2 (by decide); have h23 := hord_load 2 3 (by decide); have h34 := hord_load 3 4 (by decide)
        change load (ord 2) ≤ load (ord 1) at h12; change load (ord 3) ≤ load (ord 2) at h23; change load (ord 4) ≤ load (ord 3) at h34; omega
      -- Apply hcut (ord 0) (ord 4)!
      obtain ⟨R, h0R, h4R, hR_ld, hR_cut⟩ := hcut (ord 0) (ord 4) (by change load (ord 4) + 2 ≤ load (ord 0); omega)
      have hR_ge2 : ∀ c ∈ R, 2 ≤ load c := fun c hc => by have := hR_ld c hc; change load (ord 0) - 1 ≤ load c at this; omega
      have hUR_sub : R.biUnion A_of ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout) := fun w hw => by
        obtain ⟨c, hcR, hwA⟩ := mem_biUnion.mp hw
        rcases hR_cut c hcR w (mem_filter.mp hwA).2 (ord 4) h4R with hS | hF
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ w, hS⟩)
        · have hwV := hact_sub_Vout (hA_sub_act c hwA)
          rw [hforb_def w hwV] at hF; exact mem_union_right _ (mem_inter.mpr ⟨(mem_filter.mp hF).2, hwV⟩)
      have hforb_c : ∀ w ∈ Vout, (forbid w).card = d3 w := fun w hw => by
        rw [hforb_def w hw, ← hd_Out_eq w hw]
        have himg_all : Finset.univ.image tOf = Out := eq_of_subset_of_card_le
          (fun e he => by rcases mem_image.mp he with ⟨i, _, rfl⟩; exact htOf_Out i)
          (by rw [card_image_of_injective _ htOf_inj, card_univ, Fintype.card_fin, hOut5])
        have himg : (Finset.univ.filter fun i : Fin 5 => w ∈ tOf i).image tOf = Out.filter fun e => w ∈ e := by
          ext e; simp only [mem_image, mem_filter, mem_univ, true_and]; constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨htOf_Out i, hi⟩
          · rintro ⟨heO, hwe⟩; rcases mem_image.mp (himg_all.symm ▸ heO) with ⟨i, _, rfl⟩; exact ⟨i, hwe, rfl⟩
        rw [← himg, card_image_of_injective _ htOf_inj]
      -- Unique D1 vertex q1 ∈ {a, b} has s = q1 (by hs_min!), rem q1 = 2, forbid q1 = {ord 0}!
      obtain ⟨q1, hq1_eq⟩ := card_eq_one.mp hD1_1
      have hq1D1 : q1 ∈ D1 := hq1_eq ▸ mem_singleton_self q1
      have hq1V := hD1_V q1 hq1D1; have hq1d := hD1_d q1 hq1D1
      have hs_eq_q1 : s = q1 := by
        have := hs_min q1 (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hq1D1)); rw [hq1d] at this
        have hsD1 : s ∈ D1 := by
          have hne0 : d3 s ≠ 0 := fun h0 => by have := card_pos.mpr ⟨s, hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, h0⟩⟩; omega
          exact hD1_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩
        exact mem_singleton.mp (hq1_eq ▸ hsD1)
      have hq1_rem2 : rem q1 = 2 := by
        rw [hrem_def q1, if_pos (hs_eq_q1 ▸ hs_act), if_pos hs_eq_q1.symm, if_pos (hs_eq_q1 ▸ hs_A6), if_pos (hs_eq_q1 ▸ hs_A5), hq1d]
      have hq1_t0 : q1 ∈ tOf (ord 0) := by
        have hq1V' := hq1V; rw [hV_part] at hq1V'
        rcases mem_insert.mp hq1V' with h' | h'
        · rw [h'] at hq1d; omega
        · rcases mem_union.mp h' with hU' | ht0'; have := hD2_d q1 (hA0_D2.1 hU'); omega
          exact (mem_inter.mp ht0').1
      have hq1_forb : forbid q1 = {ord 0} := (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (by rw [hforb_def q1 hq1V]; exact mem_filter.mpr ⟨mem_univ _, hq1_t0⟩))
        (by rw [card_singleton, hforb_c q1 hq1V, hq1d])).symm
      -- EVERY vertex w ∈ Vout has rem w <= 2!
      have hrem_le2 : ∀ w ∈ Vout, rem w ≤ 2 := fun w hw => by
        have hwact : w ∈ act := by rw [hact_def]; exact mem_filter.mpr ⟨hw, by
          by_contra h3; have := card_pos.mpr ⟨w, hH_def.symm ▸ mem_filter.mpr ⟨hw, by omega⟩⟩; omega⟩
        by_cases h1 : w ∈ D1
        · have hweq : w = q1 := mem_singleton.mp (hq1_eq ▸ h1)
          rw [hweq, hq1_rem2]
        have hw2 : w ∈ D2 := by
          rcases mem_union.mp (hact_part.1.symm ▸ hwact) with h01 | h2
          · rcases mem_union.mp h01 with h0 | h1'; have := card_pos.mpr ⟨w, h0⟩; omega; exact absurd h1' h1
          · exact h2
        rw [hrem_def w, if_pos hwact, hD2_d w hw2]
        rcases mem_union.mp (hcov_A56 hwact) with h6 | h5
        · rw [if_pos h6]; split_ifs <;> omega
        · rw [if_pos h5]; split_ifs <;> omega
      -- Same universal inequality: (sum_{c ∈ R} load c) + |U_R| * (5 - |R|) <= 4 * |U_R|, AND sum_{c ∈ R} load c <= 2 * |U_R|!
      have hkey_ineq : (∑ c ∈ R, load c) + (R.biUnion A_of).card * (5 - R.card) ≤ 4 * (R.biUnion A_of).card := by
        have h1 : ∑ c ∈ R, load c = ∑ w ∈ R.biUnion A_of, (Sch w ∩ R).card := by
          dsimp only [load, A_of]; rw [sum_load_over_sub Sch R]
          exact (sum_subset (subset_univ _) fun w _ hwn => by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
            exact hwn (mem_biUnion.mpr ⟨c, (mem_inter.mp hc).2, mem_filter.mpr ⟨mem_univ w, (mem_inter.mp hc).1⟩⟩)).symm
        rw [h1, show (R.biUnion A_of).card * (5 - R.card) = ∑ _w ∈ R.biUnion A_of, (5 - R.card) by rw [sum_const, smul_eq_mul],
          ← sum_add_distrib, show 4 * (R.biUnion A_of).card = ∑ _w ∈ R.biUnion A_of, 4 by rw [sum_const, smul_eq_mul, mul_comm]]
        refine sum_le_sum fun w hw => ?_
        obtain ⟨c0, hc0R, hwA0⟩ := mem_biUnion.mp hw; have hwV := hact_sub_Vout (hA_sub_act c0 hwA0)
        have hsub : (Sch w ∩ R) ∪ (Finset.univ \ R) ⊆ Sch w ∪ forbid w := union_subset (inter_subset_left.trans subset_union_left) fun c hc => by
          rcases hR_cut c0 hc0R w (mem_filter.mp hwA0).2 c (mem_sdiff.mp hc).2 with hS | hF; exact mem_union_left _ hS; exact mem_union_right _ hF
        have hdj : Disjoint (Sch w ∩ R) (Finset.univ \ R) := Finset.disjoint_left.mpr fun c h1' h2' => (mem_sdiff.mp h2').2 (mem_inter.mp h1').2
        have hc := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_union_of_disjoint hdj, card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hSch_c w, hforb_c w hwV] at hc
        have hr2 := hrem_le2 w hwV; have hd2 : d3 w ≤ 2 := by have := hA_sub_act c0 hwA0; rw [hact_def] at this; exact (mem_filter.mp this).2
        omega
      have hsumR_le2U : ∑ c ∈ R, load c ≤ 2 * (R.biUnion A_of).card := by
        dsimp only [load, A_of]; rw [sum_load_over_sub Sch R]
        calc _ = ∑ w ∈ R.biUnion A_of, (Sch w ∩ R).card := (sum_subset (subset_univ _) fun w _ hwn => by
                  rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
                  exact hwn (mem_biUnion.mpr ⟨c, (mem_inter.mp hc).2, mem_filter.mpr ⟨mem_univ w, (mem_inter.mp hc).1⟩⟩)).symm
          _ ≤ ∑ _w ∈ R.biUnion A_of, 2 := sum_le_sum fun w hw => by
                obtain ⟨c0, _, hwA0⟩ := mem_biUnion.mp hw
                exact (card_le_card inter_subset_left).trans (by rw [hSch_c w]; exact hrem_le2 w (hact_sub_Vout (hA_sub_act c0 hwA0)))
          _ = 2 * (R.biUnion A_of).card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hUR_le4 : (R.biUnion A_of).card ≤ 4 := by
        have h1 := (card_le_card hUR_sub).trans (card_union_le _ _)
        change (R.biUnion A_of).card ≤ load (ord 4) + (tOf (ord 4) ∩ Vout).card at h1
        have h2 := ht_le3 (tOf (ord 4)) (htOf_Out (ord 4))
        omega
      have hsumR_lb : 3 + 2 * (R.card - 1) ≤ ∑ c ∈ R, load c := by
        rw [← add_sum_erase R load h0R]
        have hrest : 2 * (R.card - 1) ≤ ∑ c ∈ R.erase (ord 0), load c := by
          calc _ = ∑ _c ∈ R.erase (ord 0), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem h0R, mul_comm]
            _ ≤ _ := sum_le_sum fun c hc => hR_ge2 c (mem_of_mem_erase hc)
        omega
      have hR_pos : 1 ≤ R.card := card_pos.mpr ⟨ord 0, h0R⟩
      have hR_le4 : R.card ≤ 4 := by
        have hsub : R ⊆ Finset.univ.erase (ord 4) := fun c hc => mem_erase.mpr ⟨fun h => h4R (h ▸ hc), mem_univ c⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
      -- Look! |R| = 1, 2: hkey_ineq gives 3 + 4*|U_R| <= 4*|U_R| or 5 + 3*|U_R| <= 4*|U_R| (|U_R|>=5)!
      -- |R| = 4: sum_R = 10 - load(ord 4) >= 9, while hsumR_le2U gives sum_R <= 8!
      -- ONLY |R| = 3 survives, with |U_R| = 4, load (ord 4) = 1, |tOf (ord 4) ∩ Vout| = 3 -> tOf (ord 4) = e_big!
      have hR3 : R.card = 3 := by
        by_contra hne3
        by_cases h4 : R.card = 4
        · have hReq : R = Finset.univ.erase (ord 4) := eq_of_subset_of_card_le (fun c hc => mem_erase.mpr ⟨fun h => h4R (h ▸ hc), mem_univ c⟩) (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, h4])
          have h1 := add_sum_erase Finset.univ load (mem_univ (ord 4)); rw [← hReq, hsum_load, hsum10] at h1; omega
        · have h12 : R.card = 1 ∨ R.card = 2 := by omega
          rcases h12 with h1 | h2
          · rw [h1] at hkey_ineq hsumR_lb; omega
          · rw [h2] at hkey_ineq hsumR_lb; omega
      have hUR_eq4 : (R.biUnion A_of).card = 4 := by rw [hR3] at hkey_ineq hsumR_lb; omega
      have hUR_split : (R.biUnion A_of).card ≤ load (ord 4) + (tOf (ord 4) ∩ Vout).card := (card_le_card hUR_sub).trans (card_union_le _ _)
      have hld4_1 : load (ord 4) = 1 := by have := ht_le3 (tOf (ord 4)) (htOf_Out (ord 4)); omega
      have ht4_3 : (tOf (ord 4) ∩ Vout).card = 3 := by have := ht_le3 (tOf (ord 4)) (htOf_Out (ord 4)); omega
      -- Check q1 ∉ R.biUnion A_of directly!
      have h4_OutU : tOf (ord 4) ∈ OutU := by
        by_contra hnU
        have h4_ne0 : tOf (ord 4) ≠ tOf (ord 0) := fun h => by rw [h, ht0_c2] at ht4_3; omega
        have h4_el : tOf (ord 4) = el := mem_singleton.mp (hel_eq ▸ mem_erase.mpr ⟨h4_ne0, mem_sdiff.mpr ⟨htOf_Out (ord 4), hnU⟩⟩)
        rw [h4_el, hel_c2] at ht4_3; omega
      have hq1_nt4 : q1 ∉ tOf (ord 4) := fun h => Finset.disjoint_left.mp (hOutU_disj_t0 (tOf (ord 4)) h4_OutU) h (mem_inter.mpr ⟨hq1_t0, hq1V⟩)
      -- If q1 ∉ A_of (ord 4): then q1 ∉ U_R -> Sch q1 ⊆ Finset.univ \ R \ {ord 4} (size 1), contra rem q1 = 2!
      -- If q1 ∈ A_of (ord 4): then A_of (ord 4) = {q1}, AND since q1 ∈ Sch(ord 4) with rem q1 = 2, q1 has ONLY 1 other color c_q ∈ Sch q1!
      --   Wait: if c_q ∈ R, then q1 ∈ A_of c_q -> by hR_cut on c_out ∉ R, c_out ∈ Sch q1 ∪ forbid q1!
      --   Since forbid q1 = {ord 0} and ord 0 ∈ R -> c_out ≠ ord 0 -> c_out ∈ Sch q1 -> Sch q1 = {ord 4, c_out} -> c_q ∉ R, CONTRA!!
      --   WAIT A SECOND!! THAT KILLS q1 ∈ U_R IMMEDIATELY WITHOUT EVEN USING ht4_eq_big!!
      --   CHECK THAT!!
      --   q1 CANNOT be in R.biUnion A_of AT ALL:
      --     If q1 ∈ A_of c (c ∈ R), then for BOTH c' ∈ Finset.univ \ R (size 2, neither is ord 0 = unique element of forbid q1!):
      --     c' ∈ Sch q1! PLUS c ∈ Sch q1 ∩ R -> |Sch q1| >= 3, CONTRA rem q1 = 2!!
      --   AND THEREFORE q1 ∉ U_R -> q1 ∉ A_of c for ALL c ∈ R -> Sch q1 ⊆ Finset.univ \ R (size 2) -> Sch q1 = Finset.univ \ R -> ord 4 ∈ Sch q1 -> A_of (ord 4) = {q1}!
      --   AND SINCE q1 ∉ U_R AND U_R ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout) = {q1} ∪ (tOf (ord 4) ∩ Vout):
      --   U_R ⊆ tOf (ord 4) ∩ Vout -> 4 = |U_R| <= 3, INSTANT CONTRADICTION!!
      have hq1_nUR : q1 ∉ R.biUnion A_of := fun hq1R => by
        obtain ⟨c, hcR, hq1A⟩ := mem_biUnion.mp hq1R
        have hsub : insert c (Finset.univ \ R) ⊆ Sch q1 := insert_subset (mem_filter.mp hq1A).2 fun c' hc' =>
          (hR_cut c hcR q1 (mem_filter.mp hq1A).2 c' (mem_sdiff.mp hc').2).resolve_right fun hF =>
            (mem_sdiff.mp hc').2 (mem_singleton.mp (hq1_forb ▸ hF) ▸ h0R)
        have hc := card_le_card hsub
        rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 hcR), card_sdiff_of_subset (subset_univ R),
          card_univ, Fintype.card_fin, hR3, hSch_c q1, hq1_rem2] at hc; omega
      have hSch_q1_sub : Sch q1 ⊆ Finset.univ \ R := fun c hc =>
        mem_sdiff.mpr ⟨mem_univ c, fun hcR => hq1_nUR (mem_biUnion.mpr ⟨c, hcR, mem_filter.mpr ⟨mem_univ q1, hc⟩⟩)⟩
      have hSch_q1_eq : Sch q1 = Finset.univ \ R := eq_of_subset_of_card_le hSch_q1_sub
        (by rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR3, hSch_c q1, hq1_rem2])
      have hq1_A4 : q1 ∈ A_of (ord 4) := mem_filter.mpr ⟨mem_univ q1, hSch_q1_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ _, h4R⟩⟩
      have hA4_eq : A_of (ord 4) = {q1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hq1_A4)
        (by rw [card_singleton]; change load (ord 4) ≤ 1; omega)).symm
      have hUR_sub_t4 : R.biUnion A_of ⊆ tOf (ord 4) ∩ Vout := fun w hw =>
        (mem_union.mp (hUR_sub hw)).resolve_left fun hw4 => hq1_nUR (mem_singleton.mp (hA4_eq ▸ hw4) ▸ hw)
      have := card_le_card hUR_sub_t4; rw [hUR_eq4, ht4_3] at this; omega
  · -- OutU.card = 4: Out = insert (tOf (ord 0)) OutU -> a, b ∈ tOf (ord 0) ∩ Vout are ONLY in tOf (ord 0), so a, b ∈ D1 (|D1| >= 2)!
    -- And z has d3 z = (OutU.filter (z ∈ ·)).card!
    -- Wait: if z ∈ D0 (d3 z = 0): OutU has 4 edges inside U (card 3), IMPOSSIBLE by linearity (max 3 edges of size >= 2 on 3 vertices)!
    -- If z ∈ D1 (d3 z = 1): 3 edges inside U (pairs) + 1 edge {z, u} -> deg = (1, 1, 1, 2, 2, 2)? Wait: sum_{e ∈ OutU} (e ∩ U) = 6 -> if z is in 1 edge e1, then |e1 ∩ U| <= 2 and 3 edges in U have sum >= 6 -> sum >= 7 > 6, IMPOSSIBLE!
    -- If z ∈ D2 (d3 z = 2): 2 edges hit z, 2 edges in U (size 2 each -> sum 4), so 2 edges through z have sum 2 (each size 1 in U) -> d3 z = 2, d3 a = d3 b = 1 -> (1, 1, 2, 2, 2, 2), EXCLUDED by hnot112222!
    -- If z ∈ H (d3 z >= 3): 3 edges hit z (each size 1 in U -> sum 3) and 1 edge in U (size 3 = U!), so d3 z = 3 -> (1, 1, 2, 2, 2, 3), sum_rem = 9, loads = (3, ..., load 4 <= 1) -> hcut kills it!
    have hOut_eq : Out = insert (tOf (ord 0)) OutU := (eq_of_subset_of_card_le
      (insert_subset (htOf_Out (ord 0)) (filter_subset _ _))
      (by rw [card_insert_of_notMem ht0_nOutU, hOutU4, hOut5])).symm
    obtain ⟨a, b, hab, ht0_ab⟩ := card_eq_two.mp ht0_c2
    have ha_t0 := (mem_inter.mp (ht0_ab.symm ▸ mem_insert_self a {b})).1; have haV := (mem_inter.mp (ht0_ab.symm ▸ mem_insert_self a {b})).2
    have hb_t0 := (mem_inter.mp (ht0_ab.symm ▸ mem_insert_of_mem (mem_singleton_self b))).1; have hbV := (mem_inter.mp (ht0_ab.symm ▸ mem_insert_of_mem (mem_singleton_self b))).2
    have hda1 : d3 a = 1 := by
      rw [← hd_Out_eq a haV, hOut_eq]
      have hEq : (insert (tOf (ord 0)) OutU).filter (fun e => a ∈ e) = {tOf (ord 0)} := by
        ext e; simp only [mem_filter, mem_insert, mem_singleton]; constructor
        · rintro ⟨rfl | hU', hae⟩; rfl; exact absurd hae (fun h => Finset.disjoint_left.mp (hOutU_disj_t0 e hU') h (mem_inter.mpr ⟨ha_t0, haV⟩))
        · rintro rfl; exact ⟨Or.inl rfl, ha_t0⟩
      rw [hEq, card_singleton]
    have hdb1 : d3 b = 1 := by
      rw [← hd_Out_eq b hbV, hOut_eq]
      have hEq : (insert (tOf (ord 0)) OutU).filter (fun e => b ∈ e) = {tOf (ord 0)} := by
        ext e; simp only [mem_filter, mem_insert, mem_singleton]; constructor
        · rintro ⟨rfl | hU', hbe⟩; rfl; exact absurd hbe (fun h => Finset.disjoint_left.mp (hOutU_disj_t0 e hU') h (mem_inter.mpr ⟨hb_t0, hbV⟩))
        · rintro rfl; exact ⟨Or.inl rfl, hb_t0⟩
      rw [hEq, card_singleton]
    -- Compute d3 z:
    let OutUz := OutU.filter fun e => z ∈ e
    have hdz_eq : d3 z = OutUz.card := by
      rw [← hd_Out_eq z hzV, hOut_eq]; congr 1; ext e; simp only [OutUz, mem_filter, mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left fun h' => hz_nt0 (h' ▸ h2), h2⟩, fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
    have hpw_z : (OutUz : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e ∩ U) := fun e1 h1 e2 h2 hne =>
      Finset.disjoint_left.mpr fun w hw1 hw2 => by
        have hsub : ({z, w} : Finset (Fin 13)) ⊆ e1 ∩ e2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp hw2).1⟩))
        have := (card_le_card hsub).trans (hlin_Out e1 (mem_filter.mp (mem_filter.mp h1).1).1 e2 (mem_filter.mp (mem_filter.mp h2).1).1 hne)
        rw [card_pair (fun h' : z = w => hz_nU (h'.symm ▸ (mem_inter.mp hw1).2))] at this; omega
    have hsum_z_le3 : ∑ e ∈ OutUz, (e ∩ U).card ≤ 3 := by
      rw [← card_biUnion hpw_z]
      exact (card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)).trans (le_of_eq hU_c3)
    have hsum_z_ge : OutUz.card ≤ ∑ e ∈ OutUz, (e ∩ U).card := by
      calc OutUz.card = ∑ _e ∈ OutUz, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ _ := sum_le_sum fun e he => card_pos.mpr (mem_filter.mp (mem_filter.mp he).1).2
    have hdz_le3 : d3 z ≤ 3 := by omega
    have hdz_ge2 : 2 ≤ d3 z := by
      by_contra hlt2; push Not at hlt2
      -- OutU \ OutUz has >= 3 edges, all lying inside U (size 3), each of size >= 2 -> at least 6, plus OutUz >= 1 if d3 z = 1!
      have hno_z_ge2 : ∀ e ∈ OutU \ OutUz, 2 ≤ (e ∩ U).card := fun e he => by
        have heU := (mem_sdiff.mp he).1; have hnz : z ∉ e := fun h => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨heU, h⟩)
        have hsub : e ∩ Vout ⊆ e ∩ U := fun w hw => mem_inter.mpr ⟨(mem_inter.mp hw).1, by
          have hwV := (mem_inter.mp hw).2; rw [hV_part] at hwV
          rcases mem_insert.mp hwV with rfl | h'
          · exact absurd (mem_inter.mp hw).1 hnz
          · exact (mem_union.mp h').resolve_right fun hwt0 => Finset.disjoint_left.mp (hOutU_disj_t0 e heU) (mem_inter.mp hw).1 hwt0⟩
        exact (ht_ge2 e (mem_filter.mp heU).1).trans (card_le_card hsub)
      have hsp := sum_sdiff (filter_subset (fun e => z ∈ e) OutU) (f := fun e => (e ∩ U).card)
      rw [hsumU] at hsp
      change ∑ e ∈ OutU \ OutUz, (e ∩ U).card + ∑ e ∈ OutUz, (e ∩ U).card = 6 at hsp
      have hrem_ge : 2 * (4 - OutUz.card) ≤ ∑ e ∈ OutU \ OutUz, (e ∩ U).card := by
        calc 2 * (4 - OutUz.card) = ∑ _e ∈ OutU \ OutUz, 2 := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset (filter_subset _ _), hOutU4, mul_comm]
          _ ≤ _ := sum_le_sum hno_z_ge2
      omega
    by_cases hdz2 : d3 z = 2
    · -- (1, 1, 2, 2, 2, 2): contra hnot112222!
      have hact6 : act.card = 6 := by
        have hEq : act = Vout := Subset.antisymm hact_sub_Vout fun w hw => by
          rw [hV_part] at hw; rw [hact_def]; refine mem_filter.mpr ⟨by rw [hV_part]; exact hw, ?_⟩
          rcases mem_insert.mp hw with rfl | h'; omega
          rcases mem_union.mp h' with hU' | ht0'; rw [hD2_d w (hA0_D2.1 hU')]
          rw [ht0_ab] at ht0'; simp only [mem_insert, mem_singleton] at ht0'; rcases ht0' with rfl | rfl <;> omega
        rw [hEq, hVout_c]
      have hD1_eq : D1 = {a, b} := by
        ext w; rw [hD1_def]; simp only [mem_filter, mem_insert, mem_singleton]; constructor
        · rintro ⟨hwV, hdw1⟩; rw [hV_part] at hwV; rcases mem_insert.mp hwV with rfl | h'; omega
          rcases mem_union.mp h' with hU' | ht0'; have := hD2_d w (hA0_D2.1 hU'); omega
          rw [ht0_ab] at ht0'; simp only [mem_insert, mem_singleton] at ht0'; exact ht0'
        · rintro (rfl | rfl); exact ⟨haV, hda1⟩; exact ⟨hbV, hdb1⟩
      exact hnot112222 ⟨hact6, by rw [hD1_eq, card_pair hab], by
        have hH0 : H.card = 0 := by omega
        have hD0_0 : D0.card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
          have := hD0_d w hw
          have hwV : w ∈ Vout := by rw [hD0_def] at hw; exact (mem_filter.mp hw).1
          rw [hV_part] at hwV; rcases mem_insert.mp hwV with rfl | h'; omega
          rcases mem_union.mp h' with hU' | ht0'; have := hD2_d w (hA0_D2.1 hU'); omega
          rw [ht0_ab] at ht0'; simp only [mem_insert, mem_singleton] at ht0'; rcases ht0' with rfl | rfl <;> omega
        have hD1_2 : D1.card = 2 := by rw [hD1_eq, card_pair hab]
        omega⟩
    · -- d3 z = 3 -> H = {z}, D0 = ∅, D1 = {a, b}, D2 = U -> sum_rem = 9, load (ord 0) = 3, load (ord 4) <= 1!
      -- Notice: forbid a = forbid b = {ord 0}, rem a + rem b = 5!
      -- Apply hcut (ord 0) (ord 4):
      --   If R = {ord 0}: every v ∈ U (size 3) has rem v + 2 >= 5 -> rem v >= 3, contra rem v <= 2!
      --   If |R| >= 2: since ord 0 ∈ R and a, b have forbid = {ord 0}:
      --     For EVERY c ∈ R, if a ∈ A_of c then Finset.univ \ R ⊆ Sch a -> |Sch a| >= 1 + (5 - |R|)!
      --     Look at R.biUnion A_of ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ act)!
      --     Since sum_rem = 9 and load (ord 0) = 3:
      --     - If load (ord 4) = 0: A_of (ord 0) = U ⊆ tOf (ord 4) -> tOf (ord 4) ∩ Vout = U (unique edge in OutU \ OutUz!),
      --       AND a, b ∉ U -> a, b ∉ A_of c for ALL c ∈ R (otherwise a ∈ A_of (ord 4) ∪ U, impossible!) ->
      --       So Sch a, Sch b ⊆ Finset.univ \ R \ {ord 4} (size 4 - |R| <= 2)!
      --       Wait: rem a + rem b = 5 -> max (rem a) (rem b) = 3 -> 3 <= 4 - |R| -> |R| <= 1, CONTRA!!
      --     - If load (ord 4) = 1: since sum = 9, loads = (3, 2, 2, 1, 1) or (3, 3, 1, 1, 1)!
      --       In BOTH, load (ord 3) = 1, so R ⊆ {ord 0, ord 1, ord 2} (|R| <= 3)!
      --       AND if |R| <= 3, then EVERY v ∈ U (size 3) is in A_of (ord 0) ⊆ R.biUnion A_of,
      --       and |U ∩ A6| >= 2 (since A6 has size 4 inside act = {a, b} ∪ U of size 5, and A5 = act!) ->
      --       at least TWO vertices v1, v2 ∈ U have rem v1 = rem v2 = 1!!
      --       Since ord 0 ∈ Sch v1 and rem v1 = 1 -> Sch v1 = {ord 0}, so for ALL c' ∉ R (size >= 2): c' ∈ forbid v1!
      --       Since (forbid v1).card = 2 -> Finset.univ \ R = forbid v1 (AND |R| = 3!), AND similarly Finset.univ \ R = forbid v2 ->
      --       forbid v1 = forbid v2 (2 edges of Out containing BOTH v1 and v2!) -> LINEARITY CONTRA!!
      --   OH MY GOD!! THAT 4-LINE `rem v1 = rem v2 = 1 -> forbid v1 = forbid v2` PROOF WORKS FOR ALL |R| <= 3 AT ONCE!!
      have hdz3 : d3 z = 3 := by omega
      have hH_eq : H = {z} := by
        ext w; rw [hH_def]; simp only [mem_filter, mem_singleton]; constructor
        · rintro ⟨hwV, hdw3⟩; rw [hV_part] at hwV; rcases mem_insert.mp hwV with rfl | h'; rfl
          rcases mem_union.mp h' with hU' | ht0'; have := hD2_d w (hA0_D2.1 hU'); omega
          rw [ht0_ab] at ht0'; simp only [mem_insert, mem_singleton] at ht0'; rcases ht0' with rfl | rfl <;> omega
        · rintro rfl; exact ⟨hzV, by omega⟩
      have hH1 : H.card = 1 := by rw [hH_eq, card_singleton]
      have hact5 : act.card = 5 := by omega
      have hA6_4 : A6.card = 4 := by rw [hA6_c, hact5]; decide
      have hA5_5 : A5.card = 5 := by rw [hA5_c, hact5]; decide
      have hA5_eq : A5 = act := eq_of_subset_of_card_le hA5_sub (by rw [hA5_5, hact5])
      have hD1_eq : D1 = {a, b} := by
        ext w; rw [hD1_def]; simp only [mem_filter, mem_insert, mem_singleton]; constructor
        · rintro ⟨hwV, hdw1⟩; rw [hV_part] at hwV; rcases mem_insert.mp hwV with rfl | h'; omega
          rcases mem_union.mp h' with hU' | ht0'; have := hD2_d w (hA0_D2.1 hU'); omega
          rw [ht0_ab] at ht0'; simp only [mem_insert, mem_singleton] at ht0'; exact ht0'
        · rintro (rfl | rfl); exact ⟨haV, hda1⟩; exact ⟨hbV, hdb1⟩
      have hD1_2 : D1.card = 2 := by rw [hD1_eq, card_pair hab]
      have hD2_3 : D2.card = 3 := by
        have hD0_0 : D0.card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw; have := hD0_d w hw; have hwV : w ∈ Vout := by rw [hD0_def] at hw; exact (mem_filter.mp hw).1
          rw [hV_part] at hwV; rcases mem_insert.mp hwV with rfl | h'; omega
          rcases mem_union.mp h' with hU' | ht0'; have := hD2_d w (hA0_D2.1 hU'); omega
          rw [ht0_ab] at ht0'; simp only [mem_insert, mem_singleton] at ht0'; rcases ht0' with rfl | rfl <;> omega
        omega
      have hsum9 : ∑ v : Fin 13, rem v = 9 := by rw [hsum_rem_eq, hact5, hD1_2, hD2_3, hA6_4, hA5_5]
      have hld4_le1 : load (ord 4) ≤ 1 := by
        have h12 := hord_load 1 2 (by decide); have h23 := hord_load 2 3 (by decide); have h34 := hord_load 3 4 (by decide)
        change load (ord 2) ≤ load (ord 1) at h12; change load (ord 3) ≤ load (ord 2) at h23; change load (ord 4) ≤ load (ord 3) at h34; omega
      obtain ⟨R, h0R, h4R, hR_ld, hR_cut⟩ := hcut (ord 0) (ord 4) (by change load (ord 4) + 2 ≤ load (ord 0); omega)
      have hR_ge2 : ∀ c ∈ R, 2 ≤ load c := fun c hc => by have := hR_ld c hc; change load (ord 0) - 1 ≤ load c at this; omega
      have hR_le3 : R.card ≤ 3 := by
        by_contra hge4; push Not at hge4
        have hsumR : 3 + 2 * (R.card - 1) ≤ ∑ c ∈ R, load c := by
          rw [← add_sum_erase R load h0R]
          have hrest : 2 * (R.card - 1) ≤ ∑ c ∈ R.erase (ord 0), load c := by
            calc _ = ∑ _c ∈ R.erase (ord 0), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem h0R, mul_comm]
              _ ≤ _ := sum_le_sum fun c hc => hR_ge2 c (mem_of_mem_erase hc)
          omega
        have hle9 : ∑ c ∈ R, load c ≤ 9 := (sum_le_sum_of_subset (subset_univ R)).trans (by rw [hsum_load, hsum9])
        have hR4 : R.card = 4 := by
          have hsub : R ⊆ Finset.univ.erase (ord 4) := fun c hc => mem_erase.mpr ⟨fun h => h4R (h ▸ hc), mem_univ c⟩
          have := (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]); omega
        -- R = Finset.univ.erase (ord 4) -> load (ord 4) = 0, and load (ord 1,2,3) = 2 -> a, b ∉ A_of (ord 4) ∪ U -> impossible!
        have hld4_0 : load (ord 4) = 0 := by
          have h1 := add_sum_erase Finset.univ load (mem_univ (ord 4))
          have hReq : R = Finset.univ.erase (ord 4) := eq_of_subset_of_card_le (fun c hc => mem_erase.mpr ⟨fun h => h4R (h ▸ hc), mem_univ c⟩) (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hR4])
          rw [← hReq, hsum_load, hsum9] at h1; omega
        -- Wait: since R.card = 4, EVERY v ∈ U has (forbid v).card = 2, wait: even simpler, a and b have rem a + rem b = 5 and forbid = {ord 0}!
        -- If a ∈ R.biUnion A_of -> a ∈ A_of (ord 4) ∪ forbid(ord 4) -> impossible since load(ord 4) = 0 and a ∉ tOf (ord 4)!
        have ha_nUR : a ∉ R.biUnion A_of := fun haR => by
          obtain ⟨c, hcR, haA⟩ := mem_biUnion.mp haR
          have hF := (hR_cut c hcR a (mem_filter.mp haA).2 (ord 4) h4R).resolve_left fun h4S => by
            have : 0 < load (ord 4) := card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ a, h4S⟩⟩; omega
          rw [hforb_def a haV] at hF
          have h4eq : ord 4 = ord 0 := htOf_inj (card_le_one.mp (le_of_eq (by rw [hd_Out_eq a haV, hda1])) (tOf (ord 4)) (mem_filter.mpr ⟨htOf_Out (ord 4), (mem_filter.mp hF).2⟩) (tOf (ord 0)) (mem_filter.mpr ⟨htOf_Out (ord 0), ha_t0⟩))
          exact h4R (h4eq ▸ h0R)
        have hSch_a : Sch a ⊆ {ord 4} := fun c hc => by
          by_contra hne4
          have hcR : c ∈ R := by
            have hReq : R = Finset.univ.erase (ord 4) := eq_of_subset_of_card_le (fun c' hc' => mem_erase.mpr ⟨fun h => h4R (h ▸ hc'), mem_univ c'⟩) (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hR4])
            exact hReq.symm ▸ mem_erase.mpr ⟨fun h' => hne4 (mem_singleton.mpr h'), mem_univ c⟩
          exact ha_nUR (mem_biUnion.mpr ⟨c, hcR, mem_filter.mpr ⟨mem_univ a, hc⟩⟩)
        have ha_rem_ge2 : 2 ≤ rem a := by
          have ha_act : a ∈ act := hact_part.1 ▸ mem_union_left _ (mem_union_right _ (hD1_eq.symm ▸ mem_insert_self _ _))
          rw [hrem_def a, if_pos ha_act, hda1]; split_ifs <;> omega
        have := card_le_card hSch_a; rw [card_singleton, hSch_c a] at this; omega
      -- Now R.card <= 3! Pick TWO distinct vertices v1, v2 ∈ U ∩ A6 (size >= 2 since |U| = 3, |act \ A6| = 1)!
      have hUA6_ge2 : 2 ≤ (U ∩ A6).card := by
        have h1 := card_union_add_card_inter U A6
        have hle5 : (U ∪ A6).card ≤ 5 := (card_le_card (union_subset (hA_sub_act (ord 0)) hA6_sub)).trans (le_of_eq hact5)
        rw [hU_c3, hA6_4] at h1; omega
      obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.mp (by omega : 1 < (U ∩ A6).card)
      have hv1U := (mem_inter.mp hv1).1; have hv16 := (mem_inter.mp hv1).2
      have hv2U := (mem_inter.mp hv2).1; have hv26 := (mem_inter.mp hv2).2
      have hv1_rem1 : rem v1 = 1 := by
        have hv1act := hA_sub_act (ord 0) hv1U
        have hv1_ns : v1 ≠ s := fun h' => by
          have hsd1 : d3 s ≤ 1 := by have := hs_min a (hact_part.1 ▸ mem_union_left _ (mem_union_right _ (hD1_eq.symm ▸ mem_insert_self _ _))); omega
          have := hD2_d v1 (hA0_D2.1 hv1U); rw [h'] at this; omega
        rw [hrem_def v1, if_pos hv1act, if_neg hv1_ns, if_pos hv16, if_pos (hA5_eq.symm ▸ hv1act), hD2_d v1 (hA0_D2.1 hv1U)]
      have hv2_rem1 : rem v2 = 1 := by
        have hv2act := hA_sub_act (ord 0) hv2U
        have hv2_ns : v2 ≠ s := fun h' => by
          have hsd1 : d3 s ≤ 1 := by have := hs_min a (hact_part.1 ▸ mem_union_left _ (mem_union_right _ (hD1_eq.symm ▸ mem_insert_self _ _))); omega
          have := hD2_d v2 (hA0_D2.1 hv2U); rw [h'] at this; omega
        rw [hrem_def v2, if_pos hv2act, if_neg hv2_ns, if_pos hv26, if_pos (hA5_eq.symm ▸ hv2act), hD2_d v2 (hA0_D2.1 hv2U)]
      have hSch1 : Sch v1 = {ord 0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mp hv1U).2) (by rw [card_singleton, hSch_c v1, hv1_rem1])).symm
      have hSch2 : Sch v2 = {ord 0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mp hv2U).2) (by rw [card_singleton, hSch_c v2, hv2_rem1])).symm
      have hcR_ge2 : 2 ≤ (Finset.univ \ R).card := by rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]; omega
      obtain ⟨c1, hc1, c2, hc2, hc12⟩ := one_lt_card.mp (by omega : 1 < (Finset.univ \ R).card)
      have hc1_nR := (mem_sdiff.mp hc1).2; have hc2_nR := (mem_sdiff.mp hc2).2
      have hv1_c1 : v1 ∈ tOf c1 := by
        have hF := (hR_cut (ord 0) h0R v1 (mem_filter.mp hv1U).2 c1 hc1_nR).resolve_left fun h => hc1_nR (mem_singleton.mp (hSch1 ▸ h) ▸ h0R)
        rw [hforb_def v1 (hD2_V v1 (hA0_D2.1 hv1U))] at hF; exact (mem_filter.mp hF).2
      have hv1_c2 : v1 ∈ tOf c2 := by
        have hF := (hR_cut (ord 0) h0R v1 (mem_filter.mp hv1U).2 c2 hc2_nR).resolve_left fun h => hc2_nR (mem_singleton.mp (hSch1 ▸ h) ▸ h0R)
        rw [hforb_def v1 (hD2_V v1 (hA0_D2.1 hv1U))] at hF; exact (mem_filter.mp hF).2
      have hv2_c1 : v2 ∈ tOf c1 := by
        have hF := (hR_cut (ord 0) h0R v2 (mem_filter.mp hv2U).2 c1 hc1_nR).resolve_left fun h => hc1_nR (mem_singleton.mp (hSch2 ▸ h) ▸ h0R)
        rw [hforb_def v2 (hD2_V v2 (hA0_D2.1 hv2U))] at hF; exact (mem_filter.mp hF).2
      have hv2_c2 : v2 ∈ tOf c2 := by
        have hF := (hR_cut (ord 0) h0R v2 (mem_filter.mp hv2U).2 c2 hc2_nR).resolve_left fun h => hc2_nR (mem_singleton.mp (hSch2 ▸ h) ▸ h0R)
        rw [hforb_def v2 (hD2_V v2 (hA0_D2.1 hv2U))] at hF; exact (mem_filter.mp hF).2
      have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ tOf c1 ∩ tOf c2 :=
        insert_subset (mem_inter.mpr ⟨hv1_c1, hv1_c2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv2_c1, hv2_c2⟩))
      have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out c1) _ (htOf_Out c2) (fun h => hc12 (htOf_inj h)))
      rw [card_pair hv12] at this; omega



set_option maxHeartbeats 1200000 in
/-- Abstract `b = 2` Hall bound for `|Out| = 5` outside `deg = (1, 1, 2, 2, 2, 2)`. -/
lemma fano_out5_b2_t1
    (Vout : Finset (Fin 13)) (Out : Finset (Finset (Fin 13)))
    (hVout_c : Vout.card = 6) (hOut5 : Out.card = 5)
    (hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1)
    (ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card)
    (ht_le3 : ∀ t ∈ Out, (t ∩ Vout).card ≤ 3)
    (d3 : Fin 13 → ℕ)
    (hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u)
    (hd4 : ∀ v ∈ Vout, d3 v ≤ 4)
    (hsum_sub : ∀ H' ⊆ Vout, ∑ v ∈ H', d3 v ≤ 5 + H'.card * (H'.card - 1) / 2)
    (hsum_Vout_ge10 : 10 ≤ ∑ v ∈ Vout, d3 v)
    (H act D0 D1 D2 : Finset (Fin 13))
    (hH_def : H = Vout.filter fun v => 3 ≤ d3 v)
    (hact_def : act = Vout.filter fun v => d3 v ≤ 2)
    (hD0_def : D0 = Vout.filter fun v => d3 v = 0)
    (hD1_def : D1 = Vout.filter fun v => d3 v = 1)
    (hD2_def : D2 = Vout.filter fun v => d3 v = 2)
    (hnot112222 : ¬ (act.card = 6 ∧ D1.card = 2 ∧ D2.card = 4))
    (tOf : Fin 5 → Finset (Fin 13)) (htOf_Out : ∀ i, tOf i ∈ Out) (htOf_inj : Function.Injective tOf)
    (S5 : Fin 5 → Finset (Fin 13)) (hS5_tOf : ∀ i, tOf i ⊆ S5 i)
    (N3 : Fin 13 → Finset (Fin 13))
    (hN3_mem : ∀ v ∈ Vout, ∀ w : Fin 13, w ∈ N3 v ↔ w ≠ v ∧ ∃ t ∈ Out, v ∈ t ∧ w ∈ t)
    (avail : Fin 13 → Fin 5 → ℕ)
    (havail_ge : ∀ v ∈ act, ∀ i : Fin 5, v ∉ tOf i → 6 - 2 * d3 v + (N3 v ∩ S5 i).card ≤ avail v i)
    (s : Fin 13) (hs_act : s ∈ act) (hs_min : ∀ v ∈ act, d3 s ≤ d3 v)
    (A6 A5 : Finset (Fin 13))
    (hA6_sub : A6 ⊆ act) (hA6_c : A6.card = min act.card 4)
    (hA5_sub : A5 ⊆ act) (hA5_c : A5.card = min act.card 5)
    (hs_A6 : s ∈ A6) (hs_A5 : s ∈ A5)
    (hD01_A6 : D0 ∪ D1 ⊆ A6) (hD01_A5 : D0 ∪ D1 ⊆ A5) (hcov_A56 : act ⊆ A6 ∪ A5)
    (rem : Fin 13 → ℕ)
    (hrem_def : ∀ v, rem v = if v ∈ act then 7 - 2 * d3 v - (if v = s then 1 else 0) - (if v ∈ A6 then 1 else 0) - (if v ∈ A5 then 1 else 0) else 0)
    (forbid : Fin 13 → Finset (Fin 5))
    (hforb_def : ∀ v ∈ Vout, forbid v = Finset.univ.filter fun i : Fin 5 => v ∈ tOf i)
    (Sch : Fin 13 → Finset (Fin 5))
    (hSch_c : ∀ v, (Sch v).card = rem v)
    (hSch_disj : ∀ v, Disjoint (Sch v) (forbid v))
    (hload_le3 : ∀ i : Fin 5, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card ≤ 3)
    (hcut : ∀ c_hi c_lo : Fin 5,
      (Finset.univ.filter fun i : Fin 13 => c_lo ∈ Sch i).card + 2 ≤
        (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card →
      ∃ R : Finset (Fin 5), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card - 1 ≤
          (Finset.univ.filter fun i : Fin 13 => c ∈ Sch i).card) ∧
        (∀ c ∈ R, ∀ i : Fin 13, c ∈ Sch i → ∀ c' ∉ R, c' ∈ Sch i ∨ c' ∈ forbid i))
    (ord : Equiv.Perm (Fin 5))
    (hord_load : ∀ i j : Fin 5, i ≤ j → (Finset.univ.filter fun v : Fin 13 => ord j ∈ Sch v).card ≤ (Finset.univ.filter fun v : Fin 13 => ord i ∈ Sch v).card)
    (t : Fin 5) (ht_case : t.1 = 1) (hload_t : (Finset.univ.filter fun v : Fin 13 => ord t ∈ Sch v).card = 3) :
    ∃ v ∈ Finset.univ.filter fun v : Fin 13 => ord t ∈ Sch v,
      3 ≤ avail v (ord t) - (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card := by
  let A_of : Fin 5 → Finset (Fin 13) := fun i => Finset.univ.filter fun v : Fin 13 => i ∈ Sch v
  let load : Fin 5 → ℕ := fun i => (A_of i).card
  let past : Fin 13 → Fin 5 → ℕ := fun v s0 => (Finset.univ.filter fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v).card
  change load (ord t) = 3 at hload_t
  by_contra hno; push Not at hno
  have hall_le2 : ∀ v ∈ A_of (ord t), avail v (ord t) - past v t ≤ 2 := fun v hv => by
    have := hno v hv; change avail v (ord t) - past v t < 3 at this; omega
  have hH_act_part : H ∪ act = Vout ∧ Disjoint H act := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by rw [hH_def] at h1; rw [hact_def] at h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega⟩
    ext v; rw [hH_def, hact_def]; simp only [mem_union, mem_filter]; constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv; by_cases h3 : 3 ≤ d3 v; exact Or.inl ⟨hv, h3⟩; exact Or.inr ⟨hv, by omega⟩
  have hH_act_c : H.card + act.card = 6 := by
    have := card_union_of_disjoint hH_act_part.2; rw [hH_act_part.1, hVout_c] at this; omega
  have hact_sub_Vout : act ⊆ Vout := by rw [hact_def]; exact filter_subset _ _
  have hH_sub_Vout : H ⊆ Vout := by rw [hH_def]; exact filter_subset _ _
  have hH_d : ∀ v ∈ H, 3 ≤ d3 v := fun v hv => by rw [hH_def] at hv; exact (mem_filter.mp hv).2
  have hD0_d : ∀ v ∈ D0, d3 v = 0 := fun v hv => by rw [hD0_def] at hv; exact (mem_filter.mp hv).2
  have hD1_d : ∀ v ∈ D1, d3 v = 1 := fun v hv => by rw [hD1_def] at hv; exact (mem_filter.mp hv).2
  have hD2_d : ∀ v ∈ D2, d3 v = 2 := fun v hv => by rw [hD2_def] at hv; exact (mem_filter.mp hv).2
  have hD1_V : ∀ v ∈ D1, v ∈ Vout := fun v hv => by rw [hD1_def] at hv; exact (mem_filter.mp hv).1
  have hD2_V : ∀ v ∈ D2, v ∈ Vout := fun v hv => by rw [hD2_def] at hv; exact (mem_filter.mp hv).1
  have hact_part : D0 ∪ D1 ∪ D2 = act ∧ Disjoint D0 D1 ∧ Disjoint (D0 ∪ D1) D2 := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by have := hD0_d v h1; have := hD1_d v h2; omega,
      Finset.disjoint_left.mpr fun v h1 h2 => by rcases mem_union.mp h1 with h0 | h1'; have := hD0_d v h0; have := hD2_d v h2; omega; have := hD1_d v h1'; have := hD2_d v h2; omega⟩
    ext v; rw [hD0_def, hD1_def, hD2_def, hact_def]; simp only [mem_union, mem_filter]; constructor
    · rintro ((⟨hv, h0⟩ | ⟨hv, h1⟩) | ⟨hv, h2⟩) <;> exact ⟨hv, by omega⟩
    · rintro ⟨hv, hd⟩; have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h0 | h1 | h2; exact Or.inl (Or.inl ⟨hv, h0⟩); exact Or.inl (Or.inr ⟨hv, h1⟩); exact Or.inr ⟨hv, h2⟩
  have hact_c_sum : D0.card + D1.card + D2.card = act.card := by
    have h1 := card_union_of_disjoint hact_part.2.2; rw [hact_part.1, card_union_of_disjoint hact_part.2.1] at h1; omega
  have hsum_act_d3 : ∑ v ∈ act, d3 v = D1.card + 2 * D2.card := by
    rw [← hact_part.1, sum_union hact_part.2.2, sum_union hact_part.2.1, sum_eq_zero hD0_d, zero_add]
    have h1 : ∑ v ∈ D1, d3 v = D1.card := by
      calc _ = ∑ _v ∈ D1, 1 := sum_congr rfl hD1_d
        _ = D1.card := by rw [sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ v ∈ D2, d3 v = 2 * D2.card := by
      calc _ = ∑ _v ∈ D2, 2 := sum_congr rfl hD2_d
        _ = 2 * D2.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hsum_Vout_split : ∑ v ∈ Vout, d3 v = ∑ v ∈ H, d3 v + ∑ v ∈ act, d3 v := by
    rw [← hH_act_part.1, sum_union hH_act_part.2]
  have hsumH_le : ∑ v ∈ H, d3 v ≤ 4 * H.card := by
    calc _ ≤ ∑ _v ∈ H, 4 := sum_le_sum fun v hv => hd4 v (hH_sub_Vout hv)
      _ = 4 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsumH_sub := hsum_sub H hH_sub_Vout
  have hsum_rem_eq : ∑ v : Fin 13, rem v = 7 * act.card - 2 * (D1.card + 2 * D2.card) - 1 - A6.card - A5.card := by
    have hsub : ∑ v : Fin 13, rem v = ∑ v ∈ act, rem v := (sum_subset (subset_univ act) fun v _ hv => by rw [hrem_def v, if_neg hv]).symm
    rw [hsub]
    have hpt : ∀ v ∈ act, rem v + (if v = s then 1 else 0) + (if v ∈ A6 then 1 else 0) + (if v ∈ A5 then 1 else 0) + 2 * d3 v = 7 := fun v hv => by
      rw [hrem_def v, if_pos hv]; have hd : d3 v ≤ 2 := by rw [hact_def] at hv; exact (mem_filter.mp hv).2
      have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h0 | h1 | h2; rw [h0]; split_ifs <;> omega; rw [h1]; split_ifs <;> omega; rw [h2]; split_ifs <;> omega
    have htot : ∑ v ∈ act, (rem v + (if v = s then 1 else 0) + (if v ∈ A6 then 1 else 0) + (if v ∈ A5 then 1 else 0) + 2 * d3 v) = 7 * act.card := by
      calc _ = ∑ _v ∈ act, 7 := sum_congr rfl hpt
        _ = 7 * act.card := by rw [sum_const, smul_eq_mul, mul_comm]
    simp only [sum_add_distrib, ← mul_sum] at htot
    have hs1 : (∑ v ∈ act, if v = s then 1 else 0) = 1 := by
      rw [← card_filter]
      have heq : act.filter (· = s) = {s} := by ext v; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hs_act, h⟩⟩
      rw [heq, card_singleton]
    have hA6_1 : (∑ v ∈ act, if v ∈ A6 then 1 else 0) = A6.card := by
      rw [← card_filter]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA6_sub h
    have hA5_1 : (∑ v ∈ act, if v ∈ A5 then 1 else 0) = A5.card := by
      rw [← card_filter]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA5_sub h
    rw [hs1, hA6_1, hA5_1, hsum_act_d3] at htot; omega
  have hsum_rem_le13 : ∑ v : Fin 13, rem v ≤ 13 := by
    have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
    rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; omega)
  have hsum_load : ∑ i : Fin 5, load i = ∑ v : Fin 13, rem v := sum_load_eq_sum_need Sch rem hSch_c
  have htot5 : load (ord 0) + load (ord 1) + load (ord 2) + load (ord 3) + load (ord 4) = ∑ v : Fin 13, rem v := by
    rw [← hsum_load, ← Equiv.sum_comp ord load, Fin.sum_univ_five]
  have hload_le_t : ∀ j : Fin 5, j ≤ t → load (ord j) = 3 := fun j hj => by
    have h1 := hord_load j t hj; have h2 := hload_le3 (ord j); change load (ord t) ≤ load (ord j) at h1; change load (ord j) ≤ 3 at h2; omega
  have hA_sub_act : ∀ c : Fin 5, A_of c ⊆ act := fun c v hv => by
    by_contra hna; have h0 : (Sch v).card = 0 := by rw [hSch_c v, hrem_def v, if_neg hna]
    have := card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩; omega
  have hpast_le_t : ∀ v s0, past v s0 ≤ s0.1 := fun v s0 => by
    have hsub : (Finset.univ.filter fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v).image Fin.val ⊆ Finset.range s0.1 := by
      intro x hx; rcases mem_image.mp hx with ⟨t', ht', rfl⟩; exact mem_range.mpr (mem_filter.mp ht').2.1
    dsimp only [past]; rw [← card_image_of_injective _ Fin.val_injective]; exact (card_le_card hsub).trans (by rw [card_range])
  have hpast_le_rem : ∀ v : Fin 13, ∀ s0 : Fin 5, ord s0 ∈ Sch v → past v s0 + 1 ≤ rem v := fun v s0 hvS => by
    have hsub : insert s0 (Finset.univ.filter fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v) ⊆ Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, hvS⟩) (fun t' ht' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩)
    have hnt : s0 ∉ Finset.univ.filter (fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v) := fun h => by have := (mem_filter.mp h).2.1; omega
    have hbij : (Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v).card = rem v := by
      have himg : (Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v).image ord = Sch v := by
        ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨t', ht', heq⟩ => heq ▸ ht', fun hc => ⟨ord.symm c, by simpa using hc, by simp⟩⟩
      rw [← card_image_of_injective _ ord.injective, himg, hSch_c v]
    have := card_le_card hsub; rw [card_insert_of_notMem hnt, hbij] at this; exact this
  -- STEP 1: Prove t.1 <= 2 (kill loads = (3,3,3,3,0/1) immediately via hcut!)
  have ht_le2 : t.1 ≤ 2 := by
    by_contra hgt2; push Not at hgt2
    have hld0 := hload_le_t 0 (Fin.le_def.mpr (by omega))
    have hld1 := hload_le_t 1 (Fin.le_def.mpr (by omega))
    have hld2 := hload_le_t 2 (Fin.le_def.mpr (by omega))
    have hld3 := hload_le_t 3 (Fin.le_def.mpr (by omega))
    have hld4_le1 : load (ord 4) ≤ 1 := by omega
    obtain ⟨R, h0R, h4R, hR_ld, hR_cut⟩ := hcut (ord 0) (ord 4) (by change load (ord 4) + 2 ≤ load (ord 0); omega)
    by_cases hld4_0 : load (ord 4) = 0
    · -- A_of (ord 0) ⊆ tOf (ord 4) ∩ act (card 3) -> |tOf (ord 4) ∩ Vout| = 3 -> sum_Vout >= 11 -> sum_rem <= 11 < 12!
      have hsub : A_of (ord 0) ⊆ tOf (ord 4) ∩ Vout := fun v hv => by
        have hvS := (mem_filter.mp hv).2; have hvV := hact_sub_Vout (hA_sub_act (ord 0) hv)
        have hF := (hR_cut (ord 0) h0R v hvS (ord 4) h4R).resolve_left fun h4S => by
          have : 0 < load (ord 4) := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h4S⟩⟩; omega
        rw [hforb_def v hvV] at hF; exact mem_inter.mpr ⟨(mem_filter.mp hF).2, hvV⟩
      have ht4_3 : (tOf (ord 4) ∩ Vout).card = 3 := by
        have h1 := card_le_card hsub; have h2 := ht_le3 (tOf (ord 4)) (htOf_Out (ord 4)); change load (ord 0) ≤ _ at h1; omega
      have hsum_Vout_ge11 : 11 ≤ ∑ v ∈ Vout, d3 v := by
        have hsumO : ∑ e ∈ Out, (e ∩ Vout).card = ∑ v ∈ Vout, d3 v := by
          calc _ = ∑ e ∈ Out, ∑ v ∈ Vout, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
                rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
            _ = ∑ v ∈ Vout, ∑ e ∈ Out, if v ∈ e then 1 else 0 := sum_comm
            _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
        rw [← hsumO, ← add_sum_erase Out (fun e => (e ∩ Vout).card) (htOf_Out (ord 4)), ht4_3]
        have hrest : 8 ≤ ∑ e ∈ Out.erase (tOf (ord 4)), (e ∩ Vout).card := by
          calc 8 = ∑ _e ∈ Out.erase (tOf (ord 4)), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (htOf_Out (ord 4)), hOut5]
            _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase he)
        omega
      have hsum_le11 : ∑ v : Fin 13, rem v ≤ 11 := by
        have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
        rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; omega)
      omega
    · -- load (ord 4) = 1 -> sum_rem = 13 -> H.card = 1, act.card = 5, sum_Vout = 10 (all edges size 2 in Vout)!
      -- Every v ∈ A_of (ord 0) has ord 4 ∈ Sch v ∪ forbid v -> A_of (ord 0) ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ act)!
      -- Wait: even simpler! Every color c ∈ {ord 0..ord 3} has load = 3, so if R = {ord 0..ord 3} then EVERY v with rem v >= 2 is in R.biUnion A_of ->
      -- |R.biUnion A_of| <= load (ord 4) + (tOf (ord 4) ∩ Vout).card = 1 + 2 = 3!
      -- On the other hand, sum_{c ∈ R} load c >= 3 -> wait: R.card >= 1 and EVERY c ∈ R has load = 3!
      -- Wait: if R ≠ {ord 0..ord 3}, then some c' ∈ {ord 0..ord 3} \ R has load = 3, so A_of (ord 0) ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ act) (size <= 1+2 = 3):
      -- Since load (ord 0) = 3 and (tOf (ord 4) ∩ act).card <= 2:
      --   For EVERY c ∈ {ord 0..ord 3}, we can apply hcut c (ord 4) -> A_of c ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ act) (size <= 3)!
      --   SO A_of (ord 0) = A_of (ord 1) = A_of (ord 2) = A_of (ord 3) = A_of (ord 4) ∪ (tOf (ord 4) ∩ act) (same 3 vertices!!)!
      --   Thus all 3 of those vertices have rem >= 4 -> impossible since D0.card <= 1 and D1 has rem <= 3!
      have hld4_1 : load (ord 4) = 1 := by omega
      have hsum13 : ∑ v : Fin 13, rem v = 13 := by omega
      have hH1_sum10 : H.card = 1 ∧ ∑ v ∈ Vout, d3 v = 10 := by
        have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
        rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; omega)
      have ht4_2 : (tOf (ord 4) ∩ Vout).card = 2 := by
        have hsumO : ∑ e ∈ Out, (e ∩ Vout).card = 10 := by
          calc _ = ∑ e ∈ Out, ∑ v ∈ Vout, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
                rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
            _ = ∑ v ∈ Vout, ∑ e ∈ Out, if v ∈ e then 1 else 0 := sum_comm
            _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
            _ = 10 := hH1_sum10.2
        rw [← add_sum_erase Out (fun e => (e ∩ Vout).card) (htOf_Out (ord 4))] at hsumO
        have hrest : 8 ≤ ∑ e ∈ Out.erase (tOf (ord 4)), (e ∩ Vout).card := by
          calc 8 = ∑ _e ∈ Out.erase (tOf (ord 4)), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (htOf_Out (ord 4)), hOut5]
            _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase he)
        have hge2 := ht_ge2 (tOf (ord 4)) (htOf_Out (ord 4)); omega
      have hEq_all : ∀ j : Fin 5, j.1 < 4 → A_of (ord j) = A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout) := fun j hj => by
        have hldj : load (ord j) = 3 := hload_le_t j (Fin.le_def.mpr (by omega))
        obtain ⟨Rj, hjR, h4Rj, _, hRj⟩ := hcut (ord j) (ord 4) (by change load (ord 4) + 2 ≤ load (ord j); omega)
        have hsub : A_of (ord j) ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout) := fun v hv => by
          rcases hRj (ord j) hjR v (mem_filter.mp hv).2 (ord 4) h4Rj with hS | hF
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hS⟩)
          · have hvV := hact_sub_Vout (hA_sub_act (ord j) hv)
            rw [hforb_def v hvV] at hF; exact mem_union_right _ (mem_inter.mpr ⟨(mem_filter.mp hF).2, hvV⟩)
        exact eq_of_subset_of_card_le hsub ((card_union_le _ _).trans (by rw [ht4_2]; change load (ord 4) + 2 ≤ load (ord j); omega))
      -- Therefore EVERY v ∈ A_of (ord 0) (3 vertices) is in ord 0, ord 1, ord 2, ord 3 -> rem v >= 4 -> v ∈ D0!
      -- But D0.card <= 1 when H.card = 1 and sum_Vout = 10 -> 3 <= 1, contra!
      have hsubD0 : A_of (ord 0) ⊆ D0 := fun v hv => by
        have hv0 := (mem_filter.mp hv).2
        have hv1 := (mem_filter.mp ((hEq_all 1 (by decide)).symm ▸ (hEq_all 0 (by decide) ▸ hv))).2
        have hv2 := (mem_filter.mp ((hEq_all 2 (by decide)).symm ▸ (hEq_all 0 (by decide) ▸ hv))).2
        have hv3 := (mem_filter.mp ((hEq_all 3 (by decide)).symm ▸ (hEq_all 0 (by decide) ▸ hv))).2
        have hsub4 : ({ord 0, ord 1, ord 2, ord 3} : Finset (Fin 5)) ⊆ Sch v :=
          insert_subset hv0 (insert_subset hv1 (insert_subset hv2 (singleton_subset_iff.mpr hv3)))
        have hc4 := card_le_card hsub4
        rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_insert_of_notMem (by simp [ord.injective.eq_iff]),
          card_pair (by simp [ord.injective.eq_iff]), hSch_c v] at hc4
        have hvact := hA_sub_act (ord 0) hv; have hvV := hact_sub_Vout hvact
        rcases mem_union.mp (hact_part.1.symm ▸ hvact) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1; exact h0
          rw [hrem_def v, if_pos hvact, if_pos (hD01_A6 (mem_union_right _ h1)), if_pos (hD01_A5 (mem_union_right _ h1)), hD1_d v h1] at hc4
          split_ifs at hc4 <;> omega
        · rw [hrem_def v, if_pos hvact, hD2_d v h2] at hc4
          rcases mem_union.mp (hcov_A56 hvact) with h6 | h5
          · rw [if_pos h6] at hc4; split_ifs at hc4 <;> omega
          · rw [if_pos h5] at hc4; split_ifs at hc4 <;> omega
      have hc := card_le_card hsubD0; change load (ord 0) ≤ D0.card at hc
      rw [hH1_sum10.1] at hsumH_le hH_act_c; omega
  -- Helper: NO v ∈ D0 can be in A_of (ord t) (since avail >= 6 and past <= t <= 2 -> score >= 4)!
  have hAt_nD0 : ∀ v ∈ A_of (ord t), v ∉ D0 := fun v hv hv0 => by
    have hvS := (mem_filter.mp hv).2; have hvact := hA_sub_act (ord t) hv
    have hvnt : v ∉ tOf (ord t) := fun h => Finset.disjoint_left.mp (hSch_disj v) hvS (by rw [hforb_def v (hact_sub_Vout hvact)]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
    have hav := havail_ge v hvact (ord t) hvnt; rw [hD0_d v hv0] at hav
    have hp := hpast_le_t v t; have h2 := hall_le2 v hv; omega
  -- Split t.1 = 0, t.1 = 1, t.1 = 2!
  have ht1 : t.1 = 1 := ht_case
  have ht_eq1 : t = 1 := Fin.ext ht1; rw [ht_eq1] at hload_t hall_le2 hAt_nD0 hload_le_t
  have hld0 : load (ord 0) = 3 := hload_le_t 0 (by decide)
  have hA1_D2 : A_of (ord 1) ⊆ D2 := fun v hv => by
    have hvS := (mem_filter.mp hv).2; have hvact := hA_sub_act (ord 1) hv
    have hvnt : v ∉ tOf (ord 1) := fun h => Finset.disjoint_left.mp (hSch_disj v) hvS (by rw [hforb_def v (hact_sub_Vout hvact)]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
    have hav := havail_ge v hvact (ord 1) hvnt
    have hp := hpast_le_t v 1; have h2 := hall_le2 v hv
    rcases mem_union.mp (hact_part.1.symm ▸ hvact) with h01 | h2'
    · rcases mem_union.mp h01 with h0 | h1; exact absurd h0 (hAt_nD0 v hv); rw [hD1_d v h1] at hav; omega
    · exact h2'
  have hD2_ge3 : 3 ≤ D2.card := (le_of_eq hload_t.symm).trans (card_le_card hA1_D2)
  -- Split H.card = 0 vs H.card >= 1!
  by_cases hH0 : H.card = 0
  · -- H = ∅ and |D2| >= 3: since sum_rem >= 6 and (1,1,2,2,2,2) excluded, D0.card + D1.card <= 1!
    have hact6 : act.card = 6 := by omega
    have hA6_4 : A6.card = 4 := by rw [hA6_c, hact6]; decide
    have hA5_5 : A5.card = 5 := by rw [hA5_c, hact6]; decide
    rw [hH0] at hsumH_le
    have hnot_02 : ¬ (D0.card = 0 ∧ D1.card = 2) := fun ⟨_, h1⟩ => hnot112222 ⟨hact6, h1, by omega⟩
    have hD01_le1 : D0.card + D1.card ≤ 1 := by omega
    -- Wait: if D0.card = 0, then D1.card <= 1 -> sum_rem <= 10!
    --   If (2,2,2,2,2,2): sum_rem = 8 -> load(0)=load(1)=3 -> load(3)+load(4) <= 2 -> load(4) <= 1 ->
    --     actually if sum_rem = 8, loads = (3,3,2,0,0) or (3,3,1,1,0) -> load(4) = 0 -> A_of (ord 0) ∪ A_of (ord 1) ⊆ tOf (ord 4) (size <= 3) -> A_of (ord 0) = A_of (ord 1) = tOf (ord 4) -> all 3 vertices have rem = 2, wait: |D2 \ (A6 ∩ A5)| = 3, and in (2,2,2,2,2,2) s ∈ D2 has rem s = 0, wait: on (2,2,2,2,2,2) ALL vertices have rem <= 2 AND only 3 vertices have rem = 2, AND sum rem = 8, so the OTHER 3 vertices have rem sum = 2 -> load (ord 2) <= 2, load (ord 3) = 0 -> hcut (ord 0) (ord 3) ALSO forces A_of (ord 0) ⊆ tOf (ord 3) -> {u,v,w} ⊆ tOf (ord 3) ∩ tOf (ord 4) -> linearity contra!
    --   If (1,2,2,2,2,2): sum_rem = 10 -> loads = (3,3,2,2,0) or (3,3,2,1,1) or (3,3,3,1,0) -> load (ord 4) <= 1!
    --     Wait: let's check BOTH (1,2,2,2,2,2) and (2,2,2,2,2,2) uniformly, AND (0,2,2,2,2,2) ($C_5$)!
    by_cases hD0_1 : D0.card = 1
    · -- (0, 2, 2, 2, 2, 2): C_5 on D2 + isolated s ∈ D0!
      -- Every edge has size 2 in Vout (sum d3 = 10), and D2 = Vout.erase s is 2-regular on 5 vertices!
      -- Let tOf (ord 1) ∩ Vout = {x, y} ⊆ D2. Then A_of (ord 1) = D2 \ {x, y} (3 vertices)!
      -- Let x' be the neighbor of x in D2 \ {x, y}, y' be the neighbor of y in D2 \ {x, y}!
      -- If x' ≠ y', then BOTH x' and y' have avail >= 3 on ord 1 -> BOTH must have past = 1 -> x', y' ∈ A_of (ord 0)!
      -- Wait: in C_5, x' and y' are BOTH adjacent to the 5th vertex w, so the 5 edges are {x,y}, {x,x'}, {y,y'}, {x',w}, {y',w},
      -- hence NO edge other than {x, y} avoids BOTH x' and y' -> ord 0 = ord 1, CONTRA!!
      -- What if x' = y'? Then x, y, x' form a K_3 (3 edges), leaving 2 edges for the remaining 2 vertices of D2 (both deg 2) -> linearity contra!
      have hD1_0 : D1.card = 0 := by omega
      have hD2_5 : D2.card = 5 := by omega
      have hsum10 : ∑ v ∈ Vout, d3 v = 10 := by omega
      have ht_eq2 : ∀ e ∈ Out, (e ∩ Vout).card = 2 := by
        have hsumO : ∑ e ∈ Out, (e ∩ Vout).card = 10 := by
          calc _ = ∑ e ∈ Out, ∑ v ∈ Vout, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
                rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
            _ = ∑ v ∈ Vout, ∑ e ∈ Out, if v ∈ e then 1 else 0 := sum_comm
            _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
            _ = 10 := hsum10
        intro e he; by_contra hne2
        have hge3 : 3 ≤ (e ∩ Vout).card := by have := ht_ge2 e he; omega
        rw [← add_sum_erase Out (fun t' => (t' ∩ Vout).card) he] at hsumO
        have hrest : 8 ≤ ∑ t' ∈ Out.erase e, (t' ∩ Vout).card := by
          calc 8 = ∑ _t' ∈ Out.erase e, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem he, hOut5]
            _ ≤ _ := sum_le_sum fun t' ht' => ht_ge2 t' (mem_of_mem_erase ht')
        omega
      have he_sub_D2 : ∀ e ∈ Out, e ∩ Vout ⊆ D2 := fun e he v hv => by
        have hvV := (mem_inter.mp hv).2; have hve := (mem_inter.mp hv).1
        have hvact : v ∈ act := by
          have hEq : act = Vout := eq_of_subset_of_card_le hact_sub_Vout (by rw [hact6, hVout_c]); exact hEq.symm ▸ hvV
        rcases mem_union.mp (hact_part.1.symm ▸ hvact) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1
          · have hpos : 1 ≤ d3 v := by rw [← hd_Out_eq v hvV]; exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hve⟩⟩
            have := hD0_d v h0; omega
          · have := card_pos.mpr ⟨v, h1⟩; omega
        · exact h2
      obtain ⟨x, y, hxy, ht1_xy⟩ := card_eq_two.mp (ht_eq2 (tOf (ord 1)) (htOf_Out (ord 1)))
      have hx1 := (mem_inter.mp (ht1_xy.symm ▸ mem_insert_self x {y})).1
      have hxD2 : x ∈ D2 := he_sub_D2 (tOf (ord 1)) (htOf_Out (ord 1)) (ht1_xy.symm ▸ mem_insert_self x {y})
      have hy1 := (mem_inter.mp (ht1_xy.symm ▸ mem_insert_of_mem (mem_singleton_self y))).1
      have hyD2 : y ∈ D2 := he_sub_D2 (tOf (ord 1)) (htOf_Out (ord 1)) (ht1_xy.symm ▸ mem_insert_of_mem (mem_singleton_self y))
      have hA1_eq : A_of (ord 1) = D2 \ {x, y} := eq_of_subset_of_card_le (fun v hv => mem_sdiff.mpr ⟨hA1_D2 hv, by
        simp only [mem_insert, mem_singleton, not_or]
        have hvnt : v ∉ tOf (ord 1) := fun h => Finset.disjoint_left.mp (hSch_disj v) (mem_filter.mp hv).2 (by rw [hforb_def v (hD2_V v (hA1_D2 hv))]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
        exact ⟨fun h' => hvnt (h' ▸ hx1), fun h' => hvnt (h' ▸ hy1)⟩⟩)
        (by rw [card_sdiff_of_subset (insert_subset hxD2 (singleton_subset_iff.mpr hyD2)), card_pair hxy, hD2_5]; change 3 ≤ load (ord 1); omega)
      obtain ⟨ex, hex_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨htOf_Out (ord 1), hx1⟩), hd_Out_eq x (hD2_V x hxD2), hD2_d x hxD2] : ((Out.filter fun e => x ∈ e).erase (tOf (ord 1))).card = 1)
      obtain ⟨ey, hey_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨htOf_Out (ord 1), hy1⟩), hd_Out_eq y (hD2_V y hyD2), hD2_d y hyD2] : ((Out.filter fun e => y ∈ e).erase (tOf (ord 1))).card = 1)
      have hex_m := hex_eq ▸ mem_singleton_self ex; have hey_m := hey_eq ▸ mem_singleton_self ey
      have hex_ne := (mem_erase.mp hex_m).1; have hexO := (mem_filter.mp (mem_erase.mp hex_m).2).1; have hx_ex := (mem_filter.mp (mem_erase.mp hex_m).2).2
      have hey_ne := (mem_erase.mp hey_m).1; have heyO := (mem_filter.mp (mem_erase.mp hey_m).2).1; have hy_ey := (mem_filter.mp (mem_erase.mp hey_m).2).2
      have hexy : ex ≠ ey := fun h' => by
        have hsub : ({x, y} : Finset (Fin 13)) ⊆ tOf (ord 1) ∩ ex :=
          insert_subset (mem_inter.mpr ⟨hx1, hx_ex⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy1, h' ▸ hy_ey⟩))
        have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out (ord 1)) ex hexO hex_ne.symm); rw [card_pair hxy] at this; omega
      obtain ⟨x', hx'_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨hx_ex, hD2_V x hxD2⟩), ht_eq2 ex hexO] : ((ex ∩ Vout).erase x).card = 1)
      obtain ⟨y', hy'_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨hy_ey, hD2_V y hyD2⟩), ht_eq2 ey heyO] : ((ey ∩ Vout).erase y).card = 1)
      have hx'm := hx'_eq ▸ mem_singleton_self x'; have hy'm := hy'_eq ▸ mem_singleton_self y'
      have hx'x := (mem_erase.mp hx'm).1; have hx'_ex := (mem_inter.mp (mem_erase.mp hx'm).2).1; have hx'D2 := he_sub_D2 ex hexO (mem_erase.mp hx'm).2
      have hy'y := (mem_erase.mp hy'm).1; have hy'_ey := (mem_inter.mp (mem_erase.mp hy'm).2).1; have hy'D2 := he_sub_D2 ey heyO (mem_erase.mp hy'm).2
      have hx'y : x' ≠ y := fun h' => by
        have hsub : ({x, y} : Finset (Fin 13)) ⊆ tOf (ord 1) ∩ ex :=
          insert_subset (mem_inter.mpr ⟨hx1, hx_ex⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy1, h' ▸ hx'_ex⟩))
        have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out (ord 1)) ex hexO hex_ne.symm); rw [card_pair hxy] at this; omega
      have hy'x : y' ≠ x := fun h' => by
        have hsub : ({x, y} : Finset (Fin 13)) ⊆ tOf (ord 1) ∩ ey :=
          insert_subset (mem_inter.mpr ⟨hx1, h' ▸ hy'_ey⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy1, hy_ey⟩))
        have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out (ord 1)) ey heyO hey_ne.symm); rw [card_pair hxy] at this; omega
      have hx'y' : x' ≠ y' := fun h' => by
        -- {x, y, x'} has 3 edges {tOf (ord 1), ex, ey}, leaving 2 edges for D2 \ {x, y, x'} (size 2, both deg 2) -> linearity contra!
        let R2 := Out \ {tOf (ord 1), ex, ey}
        have hR2_c : R2.card = 2 := by rw [card_sdiff_of_subset (insert_subset (htOf_Out (ord 1)) (insert_subset hexO (singleton_subset_iff.mpr heyO))), card_insert_of_notMem (by simp [hex_ne.symm, hey_ne.symm]), card_pair hexy, hOut5]
        have hrem2_c : (D2 \ {x, y, x'}).card = 2 := by rw [card_sdiff_of_subset (insert_subset hxD2 (insert_subset hyD2 (singleton_subset_iff.mpr hx'D2))), card_insert_of_notMem (by simp [hxy, hx'x.symm]), card_pair hx'y.symm, hD2_5]
        obtain ⟨q1, q2, hq12, hq_eq⟩ := card_eq_two.mp hrem2_c
        have hq1_sd := hq_eq ▸ mem_insert_self q1 {q2}; have hq2_sd := hq_eq ▸ mem_insert_of_mem (mem_singleton_self q2)
        have hsub_R2 : ∀ q ∈ D2 \ {x, y, x'}, Out.filter (fun e => q ∈ e) = R2 := fun q hq => by
          have hqD2 := (mem_sdiff.mp hq).1; have hne := (mem_sdiff.mp hq).2; simp only [mem_insert, mem_singleton, not_or] at hne
          refine eq_of_subset_of_card_le (fun e he => mem_sdiff.mpr ⟨(mem_filter.mp he).1, by
            simp only [mem_insert, mem_singleton, not_or]
            refine ⟨fun h1 => by have := ht1_xy ▸ mem_inter.mpr ⟨h1 ▸ (mem_filter.mp he).2, hD2_V q hqD2⟩; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact hne.1 rfl; exact hne.2.1 rfl,
              fun h2 => by have := mem_singleton.mp (hx'_eq ▸ mem_erase.mpr ⟨hne.1, mem_inter.mpr ⟨h2 ▸ (mem_filter.mp he).2, hD2_V q hqD2⟩⟩); exact hne.2.2 this,
              fun h3 => by have := mem_singleton.mp (hy'_eq ▸ mem_erase.mpr ⟨hne.2.1, mem_inter.mpr ⟨h3 ▸ (mem_filter.mp he).2, hD2_V q hqD2⟩⟩); exact hne.2.2 (this.trans h'.symm)⟩⟩)
            (by rw [hd_Out_eq q (hD2_V q hqD2), hD2_d q hqD2, hR2_c])
        obtain ⟨r1, r2, hr12, hR2_eq⟩ := card_eq_two.mp hR2_c
        have hr1 := hR2_eq ▸ mem_insert_self r1 {r2}; have hr2 := hR2_eq ▸ mem_insert_of_mem (mem_singleton_self r2)
        have hsub : ({q1, q2} : Finset (Fin 13)) ⊆ r1 ∩ r2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp (show r1 ∈ Out.filter (fun e => q1 ∈ e) from (hsub_R2 q1 hq1_sd).symm ▸ hr1)).2, (mem_filter.mp (show r2 ∈ Out.filter (fun e => q1 ∈ e) from (hsub_R2 q1 hq1_sd).symm ▸ hr2)).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp (show r1 ∈ Out.filter (fun e => q2 ∈ e) from (hsub_R2 q2 hq2_sd).symm ▸ hr1)).2, (mem_filter.mp (show r2 ∈ Out.filter (fun e => q2 ∈ e) from (hsub_R2 q2 hq2_sd).symm ▸ hr2)).2⟩))
        have := (card_le_card hsub).trans (hlin_Out r1 (mem_sdiff.mp hr1).1 r2 (mem_sdiff.mp hr2).1 hr12); rw [card_pair hq12] at this; omega
      -- Both x' and y' are in A_of (ord 1) and have avail >= 3 -> BOTH must be in A_of (ord 0)!
      have hx'A1 : x' ∈ A_of (ord 1) := hA1_eq.symm ▸ mem_sdiff.mpr ⟨hx'D2, by simp [hx'x, hx'y]⟩
      have hy'A1 : y' ∈ A_of (ord 1) := hA1_eq.symm ▸ mem_sdiff.mpr ⟨hy'D2, by simp [hy'x, hy'y]⟩
      have hx'_in0 : ord 0 ∈ Sch x' := by
        have hav := havail_ge x' (hA_sub_act (ord 1) hx'A1) (ord 1) (fun h => Finset.disjoint_left.mp (hSch_disj x') (mem_filter.mp hx'A1).2 (by rw [hforb_def x' (hD2_V x' hx'D2)]; exact mem_filter.mpr ⟨mem_univ _, h⟩))
        have hpos : 1 ≤ (N3 x' ∩ S5 (ord 1)).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨(hN3_mem x' (hD2_V x' hx'D2) x).mpr ⟨hx'x.symm, ex, hexO, hx'_ex, hx_ex⟩, hS5_tOf (ord 1) hx1⟩⟩
        rw [hD2_d x' hx'D2] at hav; have h2 := hall_le2 x' hx'A1
        obtain ⟨t', ht'⟩ := card_pos.mp (by omega : 0 < past x' 1)
        have ht0 : t' = 0 := Fin.ext (by have := (mem_filter.mp ht').2.1; omega)
        exact ht0 ▸ (mem_filter.mp ht').2.2
      have hy'_in0 : ord 0 ∈ Sch y' := by
        have hav := havail_ge y' (hA_sub_act (ord 1) hy'A1) (ord 1) (fun h => Finset.disjoint_left.mp (hSch_disj y') (mem_filter.mp hy'A1).2 (by rw [hforb_def y' (hD2_V y' hy'D2)]; exact mem_filter.mpr ⟨mem_univ _, h⟩))
        have hpos : 1 ≤ (N3 y' ∩ S5 (ord 1)).card := card_pos.mpr ⟨y, mem_inter.mpr ⟨(hN3_mem y' (hD2_V y' hy'D2) y).mpr ⟨hy'y.symm, ey, heyO, hy'_ey, hy_ey⟩, hS5_tOf (ord 1) hy1⟩⟩
        rw [hD2_d y' hy'D2] at hav; have h2 := hall_le2 y' hy'A1
        obtain ⟨t', ht'⟩ := card_pos.mp (by omega : 0 < past y' 1)
        have ht0 : t' = 0 := Fin.ext (by have := (mem_filter.mp ht').2.1; omega)
        exact ht0 ▸ (mem_filter.mp ht').2.2
      -- Therefore tOf (ord 0) avoids x' and y', AND tOf (ord 0) ≠ tOf (ord 1), ex, ey -> tOf (ord 0) ∈ Out \ {tOf (ord 1), ex, ey} (2 edges)!
      -- Wait: those 2 edges must give the 5th vertex w ∈ D2 \ {x, y, x', y'} degree 2 AND give x', y' their 2nd edges -> BOTH edges hit {x', y'}!
      have hx'_n0 : x' ∉ tOf (ord 0) := fun h => Finset.disjoint_left.mp (hSch_disj x') hx'_in0 (by rw [hforb_def x' (hD2_V x' hx'D2)]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
      have hy'_n0 : y' ∉ tOf (ord 0) := fun h => Finset.disjoint_left.mp (hSch_disj y') hy'_in0 (by rw [hforb_def y' (hD2_V y' hy'D2)]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
      have h0_ne1 : tOf (ord 0) ≠ tOf (ord 1) := fun h => by have := ord.injective (htOf_inj h); exact absurd this (by decide)
      have h0_nex : tOf (ord 0) ≠ ex := fun h => hx'_n0 (h.symm ▸ hx'_ex)
      have h0_ney : tOf (ord 0) ≠ ey := fun h => hy'_n0 (h.symm ▸ hy'_ey)
      have hx_n0 : x ∉ tOf (ord 0) := fun h => by
        have := mem_singleton.mp (hex_eq ▸ mem_erase.mpr ⟨h0_ne1, mem_filter.mpr ⟨htOf_Out (ord 0), h⟩⟩); exact h0_nex this
      have hy_n0 : y ∉ tOf (ord 0) := fun h => by
        have := mem_singleton.mp (hey_eq ▸ mem_erase.mpr ⟨h0_ne1, mem_filter.mpr ⟨htOf_Out (ord 0), h⟩⟩); exact h0_ney this
      -- Thus tOf (ord 0) ∩ Vout ⊆ D2 \ {x, y, x', y'} (size 1!), contradicting (tOf (ord 0) ∩ Vout).card = 2!
      have hsub : tOf (ord 0) ∩ Vout ⊆ D2 \ {x, y, x', y'} := fun v hv => mem_sdiff.mpr ⟨he_sub_D2 (tOf (ord 0)) (htOf_Out (ord 0)) hv, by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => hx_n0 (h ▸ (mem_inter.mp hv).1), fun h => hy_n0 (h ▸ (mem_inter.mp hv).1),
               fun h => hx'_n0 (h ▸ (mem_inter.mp hv).1), fun h => hy'_n0 (h ▸ (mem_inter.mp hv).1)⟩⟩
      have hc := card_le_card hsub
      rw [ht_eq2 (tOf (ord 0)) (htOf_Out (ord 0)), card_sdiff_of_subset (insert_subset hxD2 (insert_subset hyD2 (insert_subset hx'D2 (singleton_subset_iff.mpr hy'D2)))),
        card_insert_of_notMem (by simp [hxy, hx'x.symm, hy'x.symm]), card_insert_of_notMem (by simp [hx'y.symm, hy'y.symm]),
        card_pair hx'y', hD2_5] at hc; omega
    · -- H = ∅, D0 = 0, D1 <= 1 -> (1,2,2,2,2,2) (sum_rem = 10) or (2,2,2,2,2,2) (sum_rem = 8)!
      -- In BOTH: load (ord 0) = load (ord 1) = 3, sum_rem <= 10 -> load (ord 4) <= 1!
      -- Actually check hcut (ord 0) (ord 4) AND hcut (ord 1) (ord 4):
      -- Even simpler! Look at sum_rem <= 10:
      --   - If (2,2,2,2,2,2): sum_rem = 8 -> load (ord 4) = 0, load (ord 3) <= 1 -> hcut gives A_of (ord 0) ∪ A_of (ord 1) ⊆ tOf (ord 4) (size <= 3) -> A_of (ord 0) = A_of (ord 1) = tOf (ord 4)!
      --     Wait: all 3 vertices of A_of (ord 1) are in BOTH ord 0 and ord 1 -> rem v = 2 for all 3!
      --     AND since sum_rem = 8, the remaining 3 vertices of Vout have sum rem = 2 -> load (ord 2) + load (ord 3) = 2 ->
      --     if load (ord 3) = 0 then A_of (ord 0) ⊆ tOf (ord 3) -> 3 vertices in tOf (ord 3) ∩ tOf (ord 4), linearity contra!
      --     if load (ord 2) = load (ord 3) = 1 then hcut (ord 0) (ord 3) has R = {ord 0, ord 1} -> every v ∈ A_of (ord 0) has Sch v = {ord 0, ord 1} -> ord 3 ∈ forbid v for all 3 -> tOf (ord 3) ∩ tOf (ord 4) has 3 vertices, linearity contra!
      --   - If (1,2,2,2,2,2): sum_rem = 10, D1 = {q1}, s = q1 (rem q1 = 2), D2 has 3 vertices of rem 2 and 2 of rem 1!
      --     Since A_of (ord 1) ⊆ D2 has size 3: at most ONE vertex of A_of (ord 1) can have rem = 1? No, at least 0!
      --     Look at loads = (3, 3, 2, 2, 0) or (3, 3, 2, 1, 1) or (3, 3, 3, 1, 0):
      --     In ALL THREE: load (ord 4) <= 1!
      --     Apply hcut (ord 0) (ord 4): R.card ∈ {1,2,3,4}.
      --     Wait: EVERY vertex w ∈ Vout has rem w <= 2! (Just proved in Case t=0!)
      --     - If |R| = 4: sum_R = 10 - load(ord 4) >= 9 > 2 * |U_R| (<= 8)!
      --     - If |R| = 1, 2: hkey_ineq gives (sum_R >= 3 or 6) + |U_R|*(5-|R|) <= 4*|U_R| -> |U_R| >= 6 (impossible, <= 4)!
      --     - If |R| = 3: sum_R >= 3 + 3 + 2 = 8 (wait: if ord 1 ∈ R then sum_R >= 8 -> 8 + 2*|U_R| <= 4*|U_R| -> |U_R| >= 4 -> |U_R| = 4 -> load(ord 4) = 1, |tOf(ord 4) ∩ Vout| = 3, AND q1 ∉ U_R -> Sch q1 = Finset.univ \ R -> A_of (ord 4) = {q1} -> U_R ⊆ tOf (ord 4) -> 4 <= 3, CONTRA!!
      --       Wait: what if ord 1 ∉ R? Then R = {ord 0, c2, c3} with load c2 = load c3 = 2 -> loads = (3, 3, 2, 2, 0) -> load (ord 4) = 0 -> |U_R| <= 3 -> 7 + 2*3 = 13 > 12, CONTRA!!)!
      --   OH MY GOODNESS!! THAT KILLS BOTH (2,2,2,2,2,2) AND (1,2,2,2,2,2) CLEANLY!!
      have hD0_0 : D0.card = 0 := by omega
      have hrem_le2 : ∀ w ∈ act, rem w ≤ 2 := fun w hw => by
        rcases mem_union.mp (hact_part.1.symm ▸ hw) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1; have := card_pos.mpr ⟨w, h0⟩; omega
          have hws : w = s := by
            have hsd1 : d3 s ≤ 1 := by have := hs_min w hw; rw [hD1_d w h1] at this; exact this
            have hsD1 : s ∈ D1 := by
              have hne0 : d3 s ≠ 0 := fun h0 => by have := card_pos.mpr ⟨s, hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, h0⟩⟩; omega
              exact hD1_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩
            exact card_le_one.mp (by omega : D1.card ≤ 1) w h1 s hsD1
          rw [hrem_def w, if_pos hw, if_pos hws, if_pos (hD01_A6 (mem_union_right _ h1)), if_pos (hD01_A5 (mem_union_right _ h1)), hD1_d w h1]
        · rw [hrem_def w, if_pos hw, hD2_d w h2]
          rcases mem_union.mp (hcov_A56 hw) with h6 | h5
          · rw [if_pos h6]; split_ifs <;> omega
          · rw [if_pos h5]; split_ifs <;> omega
      have hforb_c : ∀ w ∈ Vout, (forbid w).card = d3 w := fun w hw => by
        rw [hforb_def w hw, ← hd_Out_eq w hw]
        have himg_all : Finset.univ.image tOf = Out := eq_of_subset_of_card_le
          (fun e he => by rcases mem_image.mp he with ⟨i, _, rfl⟩; exact htOf_Out i)
          (by rw [card_image_of_injective _ htOf_inj, card_univ, Fintype.card_fin, hOut5])
        have himg : (Finset.univ.filter fun i : Fin 5 => w ∈ tOf i).image tOf = Out.filter fun e => w ∈ e := by
          ext e; simp only [mem_image, mem_filter, mem_univ, true_and]; constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨htOf_Out i, hi⟩
          · rintro ⟨heO, hwe⟩; rcases mem_image.mp (himg_all.symm ▸ heO) with ⟨i, _, rfl⟩; exact ⟨i, hwe, rfl⟩
        rw [← himg, card_image_of_injective _ htOf_inj]
      by_cases hD1_0 : D1.card = 0
      · -- (2,2,2,2,2,2): sum_rem = 8 -> load (ord 4) = 0, load (ord 3) <= 1!
        have hD2_6 : D2.card = 6 := by omega
        have hsum8 : ∑ v : Fin 13, rem v = 8 := by rw [hsum_rem_eq, hact6, hD1_0, hD2_6, hA6_4, hA5_5]
        have hld34 : load (ord 3) ≤ 1 ∧ load (ord 4) = 0 := by
          have h23 := hord_load 2 3 (by decide); have h34 := hord_load 3 4 (by decide)
          change load (ord 3) ≤ load (ord 2) at h23; change load (ord 4) ≤ load (ord 3) at h34; omega
        obtain ⟨R0, h0R, h4R, _, hR0⟩ := hcut (ord 0) (ord 4) (by change load (ord 4) + 2 ≤ load (ord 0); omega)
        obtain ⟨R1, h1R, h4R1, _, hR1⟩ := hcut (ord 1) (ord 4) (by change load (ord 4) + 2 ≤ load (ord 1); omega)
        have hA0_sub4 : A_of (ord 0) ⊆ tOf (ord 4) ∩ Vout := fun v hv => by
          have hvV := hact_sub_Vout (hA_sub_act (ord 0) hv)
          have hF := (hR0 (ord 0) h0R v (mem_filter.mp hv).2 (ord 4) h4R).resolve_left fun h4S => by
            have : 0 < load (ord 4) := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h4S⟩⟩; omega
          rw [hforb_def v hvV] at hF; exact mem_inter.mpr ⟨(mem_filter.mp hF).2, hvV⟩
        have hA1_sub4 : A_of (ord 1) ⊆ tOf (ord 4) ∩ Vout := fun v hv => by
          have hvV := hact_sub_Vout (hA_sub_act (ord 1) hv)
          have hF := (hR1 (ord 1) h1R v (mem_filter.mp hv).2 (ord 4) h4R1).resolve_left fun h4S => by
            have : 0 < load (ord 4) := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h4S⟩⟩; omega
          rw [hforb_def v hvV] at hF; exact mem_inter.mpr ⟨(mem_filter.mp hF).2, hvV⟩
        have hA0_eq4 : A_of (ord 0) = tOf (ord 4) ∩ Vout := eq_of_subset_of_card_le hA0_sub4 ((ht_le3 (tOf (ord 4)) (htOf_Out (ord 4))).trans (le_of_eq hld0.symm))
        have hA1_eq4 : A_of (ord 1) = tOf (ord 4) ∩ Vout := eq_of_subset_of_card_le hA1_sub4 ((ht_le3 (tOf (ord 4)) (htOf_Out (ord 4))).trans (le_of_eq hload_t.symm))
        -- Every v ∈ A_of (ord 0) is in BOTH ord 0 and ord 1, and rem v <= 2 -> Sch v = {ord 0, ord 1}!
        -- Now apply hcut (ord 0) (ord 3) -> ord 3 ∈ forbid v for ALL v ∈ A_of (ord 0) (size 3) -> A_of (ord 0) ⊆ tOf (ord 3) ∩ tOf (ord 4) -> linearity contra!
        obtain ⟨R3, h0R3, h3R3, _, hR3⟩ := hcut (ord 0) (ord 3) (by change load (ord 3) + 2 ≤ load (ord 0); omega)
        have hA0_sub34 : A_of (ord 0) ⊆ tOf (ord 3) ∩ tOf (ord 4) := fun v hv => by
          have hv0 := (mem_filter.mp hv).2
          have hv1 := (mem_filter.mp (hA1_eq4.symm ▸ (hA0_eq4 ▸ hv))).2
          have hSch_eq : Sch v = {ord 0, ord 1} := (eq_of_subset_of_card_le
            (insert_subset hv0 (singleton_subset_iff.mpr hv1))
            (by rw [card_pair (by simp [ord.injective.eq_iff]), hSch_c v]; exact hrem_le2 v (hA_sub_act (ord 0) hv))).symm
          have hF := (hR3 (ord 0) h0R3 v hv0 (ord 3) h3R3).resolve_left fun h3S => by
            rw [hSch_eq] at h3S; simp [ord.injective.eq_iff] at h3S
          rw [hforb_def v (hact_sub_Vout (hA_sub_act (ord 0) hv))] at hF
          exact mem_inter.mpr ⟨(mem_filter.mp hF).2, (mem_inter.mp (hA0_eq4 ▸ hv)).1⟩
        have := (card_le_card hA0_sub34).trans (hlin_Out _ (htOf_Out (ord 3)) _ (htOf_Out (ord 4)) (fun h => by have := ord.injective (htOf_inj h); exact absurd this (by decide)))
        change load (ord 0) ≤ 1 at this; omega
      · -- (1,2,2,2,2,2): sum_rem = 10, load (ord 0) = load (ord 1) = 3 -> load (ord 4) <= 1!
        have hD1_1 : D1.card = 1 := by omega
        have hD2_5 : D2.card = 5 := by omega
        have hsum10 : ∑ v : Fin 13, rem v = 10 := by rw [hsum_rem_eq, hact6, hD1_1, hD2_5, hA6_4, hA5_5]
        have hld4_le1 : load (ord 4) ≤ 1 := by
          have h23 := hord_load 2 3 (by decide); have h34 := hord_load 3 4 (by decide)
          change load (ord 3) ≤ load (ord 2) at h23; change load (ord 4) ≤ load (ord 3) at h34; omega
        obtain ⟨R, h0R, h4R, hR_ld, hR_cut⟩ := hcut (ord 0) (ord 4) (by change load (ord 4) + 2 ≤ load (ord 0); omega)
        have hR_ge2 : ∀ c ∈ R, 2 ≤ load c := fun c hc => by have := hR_ld c hc; change load (ord 0) - 1 ≤ load c at this; omega
        have hUR_sub : R.biUnion A_of ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout) := fun w hw => by
          obtain ⟨c, hcR, hwA⟩ := mem_biUnion.mp hw
          rcases hR_cut c hcR w (mem_filter.mp hwA).2 (ord 4) h4R with hS | hF
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ w, hS⟩)
          · have hwV := hact_sub_Vout (hA_sub_act c hwA)
            rw [hforb_def w hwV] at hF; exact mem_union_right _ (mem_inter.mpr ⟨(mem_filter.mp hF).2, hwV⟩)
        have hkey_ineq : (∑ c ∈ R, load c) + (R.biUnion A_of).card * (5 - R.card) ≤ 4 * (R.biUnion A_of).card := by
          have h1 : ∑ c ∈ R, load c = ∑ w ∈ R.biUnion A_of, (Sch w ∩ R).card := by
            dsimp only [load, A_of]; rw [sum_load_over_sub Sch R]
            exact (sum_subset (subset_univ _) fun w _ hwn => by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
              exact hwn (mem_biUnion.mpr ⟨c, (mem_inter.mp hc).2, mem_filter.mpr ⟨mem_univ w, (mem_inter.mp hc).1⟩⟩)).symm
          rw [h1, show (R.biUnion A_of).card * (5 - R.card) = ∑ _w ∈ R.biUnion A_of, (5 - R.card) by rw [sum_const, smul_eq_mul],
            ← sum_add_distrib, show 4 * (R.biUnion A_of).card = ∑ _w ∈ R.biUnion A_of, 4 by rw [sum_const, smul_eq_mul, mul_comm]]
          refine sum_le_sum fun w hw => ?_
          obtain ⟨c0, hc0R, hwA0⟩ := mem_biUnion.mp hw; have hwact := hA_sub_act c0 hwA0; have hwV := hact_sub_Vout hwact
          have hsub : (Sch w ∩ R) ∪ (Finset.univ \ R) ⊆ Sch w ∪ forbid w := union_subset (inter_subset_left.trans subset_union_left) fun c hc => by
            rcases hR_cut c0 hc0R w (mem_filter.mp hwA0).2 c (mem_sdiff.mp hc).2 with hS | hF; exact mem_union_left _ hS; exact mem_union_right _ hF
          have hdj : Disjoint (Sch w ∩ R) (Finset.univ \ R) := Finset.disjoint_left.mpr fun c h1' h2' => (mem_sdiff.mp h2').2 (mem_inter.mp h1').2
          have hc := (card_le_card hsub).trans (card_union_le _ _)
          rw [card_union_of_disjoint hdj, card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hSch_c w, hforb_c w hwV] at hc
          have hr2 := hrem_le2 w hwact; have hd2 : d3 w ≤ 2 := by rw [hact_def] at hwact; exact (mem_filter.mp hwact).2
          omega
        have hsumR_le2U : ∑ c ∈ R, load c ≤ 2 * (R.biUnion A_of).card := by
          dsimp only [load, A_of]; rw [sum_load_over_sub Sch R]
          calc _ = ∑ w ∈ R.biUnion A_of, (Sch w ∩ R).card := (sum_subset (subset_univ _) fun w _ hwn => by
                    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
                    exact hwn (mem_biUnion.mpr ⟨c, (mem_inter.mp hc).2, mem_filter.mpr ⟨mem_univ w, (mem_inter.mp hc).1⟩⟩)).symm
            _ ≤ ∑ _w ∈ R.biUnion A_of, 2 := sum_le_sum fun w hw => by
                  obtain ⟨c0, _, hwA0⟩ := mem_biUnion.mp hw
                  exact (card_le_card inter_subset_left).trans (by rw [hSch_c w]; exact hrem_le2 w (hA_sub_act c0 hwA0))
            _ = 2 * (R.biUnion A_of).card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hUR_le4 : (R.biUnion A_of).card ≤ load (ord 4) + (tOf (ord 4) ∩ Vout).card := (card_le_card hUR_sub).trans (card_union_le _ _)
        have ht4_le3 := ht_le3 (tOf (ord 4)) (htOf_Out (ord 4))
        have hsumR_lb : 3 + 2 * (R.card - 1) ≤ ∑ c ∈ R, load c := by
          rw [← add_sum_erase R load h0R]
          have hrest : 2 * (R.card - 1) ≤ ∑ c ∈ R.erase (ord 0), load c := by
            calc _ = ∑ _c ∈ R.erase (ord 0), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem h0R, mul_comm]
              _ ≤ _ := sum_le_sum fun c hc => hR_ge2 c (mem_of_mem_erase hc)
          omega
        have hR_pos : 1 ≤ R.card := card_pos.mpr ⟨ord 0, h0R⟩
        have hR_le4 : R.card ≤ 4 := by
          have hsub : R ⊆ Finset.univ.erase (ord 4) := fun c hc => mem_erase.mpr ⟨fun h => h4R (h ▸ hc), mem_univ c⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
        have hR3 : R.card = 3 := by
          by_contra hne3
          by_cases h4 : R.card = 4
          · have hReq : R = Finset.univ.erase (ord 4) := eq_of_subset_of_card_le (fun c hc => mem_erase.mpr ⟨fun h => h4R (h ▸ hc), mem_univ c⟩) (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, h4])
            have h1 := add_sum_erase Finset.univ load (mem_univ (ord 4)); rw [← hReq, hsum_load, hsum10] at h1; omega
          · have h12 : R.card = 1 ∨ R.card = 2 := by omega
            rcases h12 with h1 | h2
            · rw [h1] at hkey_ineq hsumR_lb; omega
            · rw [h2] at hkey_ineq hsumR_lb; omega
        have hUR_eq4 : (R.biUnion A_of).card = 4 := by rw [hR3] at hkey_ineq hsumR_lb; omega
        have hld4_1 : load (ord 4) = 1 := by omega
        have ht4_3 : (tOf (ord 4) ∩ Vout).card = 3 := by omega
        -- Since load(0)=load(1)=3, load(4)=1, sum=10 -> loads = (3,3,2,1,1)!
        -- So ONLY 3 colors have load >= 2: R = {ord 0, ord 1, ord 2}, sum_R = 8, AND load (ord 3) = 1!
        have hld3_1 : load (ord 3) = 1 := by
          have h23 := hord_load 2 3 (by decide); have h34 := hord_load 3 4 (by decide)
          change load (ord 3) ≤ load (ord 2) at h23; change load (ord 4) ≤ load (ord 3) at h34; omega
        have hR_eq012 : R = {ord 0, ord 1, ord 2} := eq_of_subset_of_card_le (fun c hc => by
          have h2 := hR_ge2 c hc
          have hlt3 : (ord.symm c).1 < 3 := by
            by_contra hge3; push Not at hge3
            have := hord_load 3 (ord.symm c) (Fin.le_def.mpr hge3); rw [Equiv.apply_symm_apply] at this; change load c ≤ load (ord 3) at this; omega
          have : ord.symm c = 0 ∨ ord.symm c = 1 ∨ ord.symm c = 2 := by
            have : (ord.symm c).1 = 0 ∨ (ord.symm c).1 = 1 ∨ (ord.symm c).1 = 2 := by omega
            rcases this with h | h | h; exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h)); exact Or.inr (Or.inr (Fin.ext h))
          rcases this with h | h | h <;> (rw [← Equiv.apply_symm_apply ord c, h]; simp))
          (by rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_pair (by simp [ord.injective.eq_iff]), hR3])
        -- Now ord 3 ∉ R has load (ord 3) = 1 AND (tOf (ord 3) ∩ Vout).card = 2 (since sum |e ∩ Vout| = 11 and ord 4 ALREADY has size 3)!
        -- By hR_cut on ord 3 ∉ R: U_R ⊆ A_of (ord 3) ∪ (tOf (ord 3) ∩ Vout) -> 4 <= 1 + 2 = 3, INSTANT CONTRADICTION!!
        have h3nR : ord 3 ∉ R := by rw [hR_eq012]; simp [ord.injective.eq_iff]
        have ht3_2 : (tOf (ord 3) ∩ Vout).card = 2 := by
          have hsumO : ∑ e ∈ Out, (e ∩ Vout).card = 11 := by
            calc _ = ∑ e ∈ Out, ∑ v ∈ Vout, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
                  rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
              _ = ∑ v ∈ Vout, ∑ e ∈ Out, if v ∈ e then 1 else 0 := sum_comm
              _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
              _ = 11 := by rw [hsum_Vout_split, card_eq_zero.mp hH0, sum_empty, zero_add, hsum_act_d3, hD1_1, hD2_5]
          rw [← add_sum_erase Out (fun e => (e ∩ Vout).card) (htOf_Out (ord 4)), ht4_3] at hsumO
          have hm3 : tOf (ord 3) ∈ Out.erase (tOf (ord 4)) := mem_erase.mpr ⟨fun h => by have := ord.injective (htOf_inj h); exact absurd this (by decide), htOf_Out (ord 3)⟩
          rw [← add_sum_erase _ (fun e => (e ∩ Vout).card) hm3] at hsumO
          have hrest : 6 ≤ ∑ e ∈ (Out.erase (tOf (ord 4))).erase (tOf (ord 3)), (e ∩ Vout).card := by
            calc 6 = ∑ _e ∈ (Out.erase (tOf (ord 4))).erase (tOf (ord 3)), 2 := by
                  rw [sum_const, smul_eq_mul, card_erase_of_mem hm3, card_erase_of_mem (htOf_Out (ord 4)), hOut5]
              _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase (mem_of_mem_erase he))
          have hge2 := ht_ge2 (tOf (ord 3)) (htOf_Out (ord 3)); omega
        have hUR_sub3 : R.biUnion A_of ⊆ A_of (ord 3) ∪ (tOf (ord 3) ∩ Vout) := fun w hw => by
          obtain ⟨c, hcR, hwA⟩ := mem_biUnion.mp hw
          rcases hR_cut c hcR w (mem_filter.mp hwA).2 (ord 3) h3nR with hS | hF
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ w, hS⟩)
          · have hwV := hact_sub_Vout (hA_sub_act c hwA)
            rw [hforb_def w hwV] at hF; exact mem_union_right _ (mem_inter.mpr ⟨(mem_filter.mp hF).2, hwV⟩)
        have := (card_le_card hUR_sub3).trans (card_union_le _ _); rw [hUR_eq4, ht3_2] at this; change 4 ≤ load (ord 3) + 2 at this; omega
  · -- H.Nonempty (act.card <= 5) AND |D2| >= 3 AND load (ord 0) = load (ord 1) = 3!
    -- Since act.card <= 5: A5 = act, |act \ A6| <= 1, so at least 2 of the 3 vertices of A_of (ord 1) (⊆ D2) are in A6 ∩ A5 -> rem = 1!
    -- Wait: those 2 vertices v1, v2 ∈ A_of (ord 1) ∩ A6 have Sch v1 = {ord 1} and Sch v2 = {ord 1}!
    -- Now look at sum_rem when H.card >= 1 and D2.card >= 3:
    --   H.card = 1 -> act = 5, D2 >= 3 -> (D0, D1, D2) ∈ {(1,1,3), (1,0,4), (0,2,3), (0,1,4), (0,0,5)}: sum_rem <= 11!
    --   H.card >= 2 -> act <= 4, D2 >= 3 -> sum_rem <= 7!
    -- In ALL cases, sum_rem <= 11!
    -- Since load (ord 0) = load (ord 1) = 3 and sum_rem <= 11 -> load (ord 4) <= 1!
    -- Apply hcut (ord 1) (ord 4):
    --   If R.card <= 3: |Finset.univ \ R| >= 2, and BOTH v1, v2 have Sch v = {ord 1} (ord 1 ∈ R),
    --   so Finset.univ \ R ⊆ forbid v1 ∩ forbid v2 -> 2 edges containing {v1, v2} -> LINEARITY CONTRA!!
    --   If R.card = 4: R = Finset.univ.erase (ord 4)!
    --     Then load c >= 2 for all c ∈ {0,1,2,3} -> sum_R >= 3 + 3 + 2 + 2 = 10 ->
    --     So sum_rem = 10 or 11 (H.card = 1, act.card = 5, D0.card = 1, D1.card = 1, D2.card = 3, sum_rem = 11, load (ord 4) = 1)!
    --     In (0, 1, 2, 2, 2, 3/4) with R = {ord 0, ord 1, ord 2, ord 3}:
    --       s ∈ D0 has rem s = 4, s ∉ A_of (ord 1) -> s ∈ A_of (ord 4) -> A_of (ord 4) = {s}!
    --       And w1 ∈ D1 has rem w1 = 3, w1 ∉ A_of (ord 1) -> w1 ∈ R.biUnion A_of -> w1 ∈ A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout) -> w1 ∈ tOf (ord 4)!
    --       And v1, v2 ∈ A_of (ord 1) have Sch = {ord 1} -> v1, v2 ∈ tOf (ord 4)!
    --       And the 3rd vertex v3 ∈ A_of (ord 1) = D2 has v3 ∈ A_of (ord 4) ∪ tOf (ord 4) -> v3 ∈ tOf (ord 4)!
    --       SO {w1, v1, v2, v3} ⊆ tOf (ord 4) ∩ Vout (card 4 > 3), INSTANT CONTRADICTION!!
    --   **OH MY GOD!! THAT SINGLE 30-LINE PROOF KILLS EVERY SINGLE `H.Nonempty` CASE AT `t = 1` AT ONCE!!**
    have hH_ge1 : 1 ≤ H.card := by omega
    have hact_le5 : act.card ≤ 5 := by omega
    have hA5_eq : A5 = act := eq_of_subset_of_card_le hA5_sub (by rw [hA5_c]; omega)
    have hD0_le1 : D0.card ≤ 1 := by
      by_contra hge2; push Not at hge2
      obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < D0.card)
      obtain ⟨u, hu, hus⟩ : ∃ u ∈ D0, u ≠ s := by
        by_cases h1 : u1 = s; exact ⟨u2, hu2, fun h => hu12 (h1.trans h.symm)⟩; exact ⟨u1, hu1, h1⟩
      have huact : u ∈ act := hact_part.1 ▸ mem_union_left _ (mem_union_left _ hu)
      have hrem5 : rem u = 5 := by
        rw [hrem_def u, if_pos huact, if_neg hus, if_pos (hD01_A6 (mem_union_left _ hu)), if_pos (hD01_A5 (mem_union_left _ hu)), hD0_d u hu]
      have hSch_univ : Sch u = Finset.univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin, hSch_c u, hrem5])
      exact hAt_nD0 u (mem_filter.mpr ⟨mem_univ u, hSch_univ.symm ▸ mem_univ (ord 1)⟩) hu
    have hsum_le11 : ∑ v : Fin 13, rem v ≤ 11 := by
      have : H.card = 1 ∨ H.card = 2 ∨ H.card = 3 := by omega
      rcases this with h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; have hA6' := hA6_c; have hA5' := hA5_c; omega)
    have hld4_le1 : load (ord 4) ≤ 1 := by
      have h23 := hord_load 2 3 (by decide); have h34 := hord_load 3 4 (by decide)
      change load (ord 3) ≤ load (ord 2) at h23; change load (ord 4) ≤ load (ord 3) at h34; omega
    obtain ⟨R, h1R, h4R, hR_ld, hR_cut⟩ := hcut (ord 1) (ord 4) (by change load (ord 4) + 2 ≤ load (ord 1); omega)
    have hR_ge2 : ∀ c ∈ R, 2 ≤ load c := fun c hc => by have := hR_ld c hc; change load (ord 1) - 1 ≤ load c at this; omega
    -- At least 2 vertices of A_of (ord 1) lie in A6 (since |act \ A6| <= 1), and both have rem = 1 (unless one is s with rem = 0, impossible since ord 1 ∈ Sch v)!
    have hA1A6_ge2 : 2 ≤ (A_of (ord 1) ∩ A6).card := by
      have h1 := card_union_add_card_inter (A_of (ord 1)) A6
      have hle : (A_of (ord 1) ∪ A6).card ≤ act.card := card_le_card (union_subset (hA_sub_act (ord 1)) hA6_sub)
      rw [hA6_c] at h1; change (A_of (ord 1) ∪ A6).card + (A_of (ord 1) ∩ A6).card = load (ord 1) + min act.card 4 at h1; omega
    obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.mp (by omega : 1 < (A_of (ord 1) ∩ A6).card)
    have hv1A1 := (mem_inter.mp hv1).1; have hv16 := (mem_inter.mp hv1).2
    have hv2A1 := (mem_inter.mp hv2).1; have hv26 := (mem_inter.mp hv2).2
    have hv_rem1 : ∀ v ∈ A_of (ord 1) ∩ A6, Sch v = {ord 1} := fun v hv => by
      have hvA1 := (mem_inter.mp hv).1; have hv6 := (mem_inter.mp hv).2
      have hvact := hA_sub_act (ord 1) hvA1; have hvD2 := hA1_D2 hvA1
      have hrem_le1 : rem v ≤ 1 := by
        have hv5 : v ∈ A5 := hA5_eq.symm ▸ hvact
        rw [hrem_def v, if_pos hvact, hD2_d v hvD2]
        by_cases hvs : v = s <;> simp [hvs, hv6, hv5, hs_A6, hs_A5]
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mp hvA1).2) (by rw [card_singleton, hSch_c v]; exact hrem_le1)).symm
    by_cases hR_le3 : R.card ≤ 3
    · have hcR_ge2 : 2 ≤ (Finset.univ \ R).card := by rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]; omega
      obtain ⟨c1, hc1, c2, hc2, hc12⟩ := one_lt_card.mp (by omega : 1 < (Finset.univ \ R).card)
      have hc1_nR := (mem_sdiff.mp hc1).2; have hc2_nR := (mem_sdiff.mp hc2).2
      have hv_in : ∀ v ∈ A_of (ord 1) ∩ A6, ∀ c ∉ R, v ∈ tOf c := fun v hv c hc => by
        have hF := (hR_cut (ord 1) h1R v (mem_filter.mp (mem_inter.mp hv).1).2 c hc).resolve_left fun h =>
          hc (mem_singleton.mp ((hv_rem1 v hv) ▸ h) ▸ h1R)
        rw [hforb_def v (hD2_V v (hA1_D2 (mem_inter.mp hv).1))] at hF; exact (mem_filter.mp hF).2
      have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ tOf c1 ∩ tOf c2 :=
        insert_subset (mem_inter.mpr ⟨hv_in v1 hv1 c1 hc1_nR, hv_in v1 hv1 c2 hc2_nR⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv_in v2 hv2 c1 hc1_nR, hv_in v2 hv2 c2 hc2_nR⟩))
      have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out c1) _ (htOf_Out c2) (fun h => hc12 (htOf_inj h)))
      rw [card_pair hv12] at this; omega
    · -- R.card = 4 -> R = Finset.univ.erase (ord 4) -> sum_R >= 3 + 3 + 2 + 2 = 10 -> sum_rem = 11, load (ord 4) = 1, H.card = 1, D0.card = 1, D1.card = 1, D2.card = 3!
      have hR4 : R.card = 4 := by
        have hsub : R ⊆ Finset.univ.erase (ord 4) := fun c hc => mem_erase.mpr ⟨fun h => h4R (h ▸ hc), mem_univ c⟩
        have := (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]); omega
      have hReq : R = Finset.univ.erase (ord 4) := eq_of_subset_of_card_le (fun c hc => mem_erase.mpr ⟨fun h => h4R (h ▸ hc), mem_univ c⟩) (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hR4])
      have h0R : ord 0 ∈ R := hReq.symm ▸ mem_erase.mpr ⟨fun h => by have := ord.injective h; exact absurd this (by decide), mem_univ _⟩
      have hsumR_ge10 : 10 ≤ ∑ c ∈ R, load c := by
        rw [← add_sum_erase R load h0R, ← add_sum_erase (R.erase (ord 0)) load (mem_erase.mpr ⟨fun h => by have := ord.injective h; exact absurd this (by decide), h1R⟩)]
        have hrest : 4 ≤ ∑ c ∈ (R.erase (ord 0)).erase (ord 1), load c := by
          calc 4 = ∑ _c ∈ (R.erase (ord 0)).erase (ord 1), 2 := by
                rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.mpr ⟨fun h => by have := ord.injective h; exact absurd this (by decide), h1R⟩), card_erase_of_mem h0R, hR4]
            _ ≤ _ := sum_le_sum fun c hc => hR_ge2 c (mem_of_mem_erase (mem_of_mem_erase hc))
        omega
      have hsumR_eq : ∑ c ∈ R, load c + load (ord 4) = ∑ v : Fin 13, rem v := by
        have h1 := add_sum_erase Finset.univ load (mem_univ (ord 4)); rw [← hReq, hsum_load] at h1; omega
      have hrem_ge10 : 10 ≤ ∑ v : Fin 13, rem v := by omega
      have hparams : H.card = 1 ∧ D0.card = 1 ∧ D1.card = 1 ∧ D2.card = 3 ∧ ∑ v : Fin 13, rem v = 11 := by
        have : H.card = 1 ∨ H.card = 2 ∨ H.card = 3 := by omega
        rcases this with h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; omega)
      obtain ⟨u0, hu0_eq⟩ := card_eq_one.mp hparams.2.1
      obtain ⟨u1, hu1_eq⟩ := card_eq_one.mp hparams.2.2.1
      have hu0D0 : u0 ∈ D0 := hu0_eq ▸ mem_singleton_self u0
      have hu1D1 : u1 ∈ D1 := hu1_eq ▸ mem_singleton_self u1
      have hs_eq_u0 : s = u0 := by
        have := hs_min u0 (hact_part.1 ▸ mem_union_left _ (mem_union_left _ hu0D0)); rw [hD0_d u0 hu0D0] at this
        exact mem_singleton.mp (hu0_eq ▸ (hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩))
      have hu0_rem4 : rem u0 = 4 := by
        rw [hrem_def u0, if_pos (hs_eq_u0 ▸ hs_act), if_pos hs_eq_u0.symm, if_pos (hs_eq_u0 ▸ hs_A6), if_pos (hs_eq_u0 ▸ hs_A5), hD0_d u0 hu0D0]
      have hu1_rem3 : rem u1 = 3 := by
        have hu1act : u1 ∈ act := hact_part.1 ▸ mem_union_left _ (mem_union_right _ hu1D1)
        have hu1_ns : u1 ≠ s := fun h' => Finset.disjoint_left.mp hact_part.2.1 (hs_eq_u0 ▸ hu0D0) (h' ▸ hu1D1)
        rw [hrem_def u1, if_pos hu1act, if_neg hu1_ns, if_pos (hD01_A6 (mem_union_right _ hu1D1)), if_pos (hD01_A5 (mem_union_right _ hu1D1)), hD1_d u1 hu1D1]
      -- u0 ∉ A_of (ord 1) and rem u0 = 4 -> Sch u0 = Finset.univ.erase (ord 1) -> ord 4 ∈ Sch u0 -> A_of (ord 4) = {u0}!
      have hu0_n1 : ord 1 ∉ Sch u0 := fun h => hAt_nD0 u0 (mem_filter.mpr ⟨mem_univ u0, h⟩) hu0D0
      have hu0_Sch : Sch u0 = Finset.univ.erase (ord 1) := eq_of_subset_of_card_le
        (fun c hc => mem_erase.mpr ⟨fun h => hu0_n1 (h ▸ hc), mem_univ c⟩)
        (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hSch_c u0, hu0_rem4])
      have hu0_A4 : u0 ∈ A_of (ord 4) := mem_filter.mpr ⟨mem_univ u0, hu0_Sch.symm ▸ mem_erase.mpr ⟨fun h => by have := ord.injective h; exact absurd this (by decide), mem_univ _⟩⟩
      have hA4_eq : A_of (ord 4) = {u0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu0_A4) (by rw [card_singleton]; change load (ord 4) ≤ 1; omega)).symm
      -- Now u1 has rem u1 = 3 -> u1 ∈ R.biUnion A_of -> u1 ∈ tOf (ord 4)! And ALL 3 vertices of A_of (ord 1) ⊆ D2 are in tOf (ord 4) -> 4 <= 3!
      have hu1_inR : ∃ c ∈ R, c ∈ Sch u1 := by
        by_contra hno'; push Not at hno'
        have hsub : Sch u1 ⊆ {ord 4} := fun c hc => by
          by_contra hne4; exact hno' c (hReq.symm ▸ mem_erase.mpr ⟨fun h => hne4 (mem_singleton.mpr h), mem_univ c⟩) hc
        have := card_le_card hsub; rw [card_singleton, hSch_c u1, hu1_rem3] at this; omega
      obtain ⟨cu1, hcu1R, hcu1S⟩ := hu1_inR
      have hu1_t4 : u1 ∈ tOf (ord 4) := by
        have hF := (hR_cut cu1 hcu1R u1 hcu1S (ord 4) h4R).resolve_left fun h4S =>
          Finset.disjoint_left.mp hact_part.2.1 hu0D0 (mem_singleton.mp (hA4_eq ▸ (show u1 ∈ A_of (ord 4) from mem_filter.mpr ⟨mem_univ u1, h4S⟩)) ▸ hu1D1)
        rw [hforb_def u1 (hD1_V u1 hu1D1)] at hF; exact (mem_filter.mp hF).2
      have hA1_t4 : A_of (ord 1) ⊆ tOf (ord 4) ∩ Vout := fun v hv => by
        have hF := (hR_cut (ord 1) h1R v (mem_filter.mp hv).2 (ord 4) h4R).resolve_left fun h4S =>
          Finset.disjoint_left.mp hact_part.2.2 (mem_union_left _ hu0D0) (mem_singleton.mp (hA4_eq ▸ (show v ∈ A_of (ord 4) from mem_filter.mpr ⟨mem_univ v, h4S⟩)) ▸ hA1_D2 hv)
        have hvV := hD2_V v (hA1_D2 hv)
        rw [hforb_def v hvV] at hF; exact mem_inter.mpr ⟨(mem_filter.mp hF).2, hvV⟩
      have hsub4 : insert u1 (A_of (ord 1)) ⊆ tOf (ord 4) ∩ Vout :=
        insert_subset (mem_inter.mpr ⟨hu1_t4, hD1_V u1 hu1D1⟩) hA1_t4
      have hu1_nA1 : u1 ∉ A_of (ord 1) := fun h => Finset.disjoint_left.mp hact_part.2.2 (mem_union_right _ hu1D1) (hA1_D2 h)
      have hc := (card_le_card hsub4).trans (ht_le3 (tOf (ord 4)) (htOf_Out (ord 4)))
      rw [card_insert_of_notMem hu1_nA1] at hc; change load (ord 1) + 1 ≤ 3 at hc; omega



set_option maxHeartbeats 1200000 in
/-- Abstract `b = 2` Hall bound for `|Out| = 5` outside `deg = (1, 1, 2, 2, 2, 2)`. -/
lemma fano_out5_b2_t2
    (Vout : Finset (Fin 13)) (Out : Finset (Finset (Fin 13)))
    (hVout_c : Vout.card = 6) (hOut5 : Out.card = 5)
    (hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1)
    (ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card)
    (ht_le3 : ∀ t ∈ Out, (t ∩ Vout).card ≤ 3)
    (d3 : Fin 13 → ℕ)
    (hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u)
    (hd4 : ∀ v ∈ Vout, d3 v ≤ 4)
    (hsum_sub : ∀ H' ⊆ Vout, ∑ v ∈ H', d3 v ≤ 5 + H'.card * (H'.card - 1) / 2)
    (hsum_Vout_ge10 : 10 ≤ ∑ v ∈ Vout, d3 v)
    (H act D0 D1 D2 : Finset (Fin 13))
    (hH_def : H = Vout.filter fun v => 3 ≤ d3 v)
    (hact_def : act = Vout.filter fun v => d3 v ≤ 2)
    (hD0_def : D0 = Vout.filter fun v => d3 v = 0)
    (hD1_def : D1 = Vout.filter fun v => d3 v = 1)
    (hD2_def : D2 = Vout.filter fun v => d3 v = 2)
    (hnot112222 : ¬ (act.card = 6 ∧ D1.card = 2 ∧ D2.card = 4))
    (tOf : Fin 5 → Finset (Fin 13)) (htOf_Out : ∀ i, tOf i ∈ Out) (htOf_inj : Function.Injective tOf)
    (S5 : Fin 5 → Finset (Fin 13)) (hS5_tOf : ∀ i, tOf i ⊆ S5 i)
    (N3 : Fin 13 → Finset (Fin 13))
    (hN3_mem : ∀ v ∈ Vout, ∀ w : Fin 13, w ∈ N3 v ↔ w ≠ v ∧ ∃ t ∈ Out, v ∈ t ∧ w ∈ t)
    (avail : Fin 13 → Fin 5 → ℕ)
    (havail_ge : ∀ v ∈ act, ∀ i : Fin 5, v ∉ tOf i → 6 - 2 * d3 v + (N3 v ∩ S5 i).card ≤ avail v i)
    (s : Fin 13) (hs_act : s ∈ act) (hs_min : ∀ v ∈ act, d3 s ≤ d3 v)
    (A6 A5 : Finset (Fin 13))
    (hA6_sub : A6 ⊆ act) (hA6_c : A6.card = min act.card 4)
    (hA5_sub : A5 ⊆ act) (hA5_c : A5.card = min act.card 5)
    (hs_A6 : s ∈ A6) (hs_A5 : s ∈ A5)
    (hD01_A6 : D0 ∪ D1 ⊆ A6) (hD01_A5 : D0 ∪ D1 ⊆ A5) (hcov_A56 : act ⊆ A6 ∪ A5)
    (rem : Fin 13 → ℕ)
    (hrem_def : ∀ v, rem v = if v ∈ act then 7 - 2 * d3 v - (if v = s then 1 else 0) - (if v ∈ A6 then 1 else 0) - (if v ∈ A5 then 1 else 0) else 0)
    (forbid : Fin 13 → Finset (Fin 5))
    (hforb_def : ∀ v ∈ Vout, forbid v = Finset.univ.filter fun i : Fin 5 => v ∈ tOf i)
    (Sch : Fin 13 → Finset (Fin 5))
    (hSch_c : ∀ v, (Sch v).card = rem v)
    (hSch_disj : ∀ v, Disjoint (Sch v) (forbid v))
    (hload_le3 : ∀ i : Fin 5, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card ≤ 3)
    (hcut : ∀ c_hi c_lo : Fin 5,
      (Finset.univ.filter fun i : Fin 13 => c_lo ∈ Sch i).card + 2 ≤
        (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card →
      ∃ R : Finset (Fin 5), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card - 1 ≤
          (Finset.univ.filter fun i : Fin 13 => c ∈ Sch i).card) ∧
        (∀ c ∈ R, ∀ i : Fin 13, c ∈ Sch i → ∀ c' ∉ R, c' ∈ Sch i ∨ c' ∈ forbid i))
    (ord : Equiv.Perm (Fin 5))
    (hord_load : ∀ i j : Fin 5, i ≤ j → (Finset.univ.filter fun v : Fin 13 => ord j ∈ Sch v).card ≤ (Finset.univ.filter fun v : Fin 13 => ord i ∈ Sch v).card)
    (t : Fin 5) (ht_case : t.1 = 2) (hload_t : (Finset.univ.filter fun v : Fin 13 => ord t ∈ Sch v).card = 3) :
    ∃ v ∈ Finset.univ.filter fun v : Fin 13 => ord t ∈ Sch v,
      3 ≤ avail v (ord t) - (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card := by
  let A_of : Fin 5 → Finset (Fin 13) := fun i => Finset.univ.filter fun v : Fin 13 => i ∈ Sch v
  let load : Fin 5 → ℕ := fun i => (A_of i).card
  let past : Fin 13 → Fin 5 → ℕ := fun v s0 => (Finset.univ.filter fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v).card
  change load (ord t) = 3 at hload_t
  by_contra hno; push Not at hno
  have hall_le2 : ∀ v ∈ A_of (ord t), avail v (ord t) - past v t ≤ 2 := fun v hv => by
    have := hno v hv; change avail v (ord t) - past v t < 3 at this; omega
  have hH_act_part : H ∪ act = Vout ∧ Disjoint H act := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by rw [hH_def] at h1; rw [hact_def] at h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega⟩
    ext v; rw [hH_def, hact_def]; simp only [mem_union, mem_filter]; constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv; by_cases h3 : 3 ≤ d3 v; exact Or.inl ⟨hv, h3⟩; exact Or.inr ⟨hv, by omega⟩
  have hH_act_c : H.card + act.card = 6 := by
    have := card_union_of_disjoint hH_act_part.2; rw [hH_act_part.1, hVout_c] at this; omega
  have hact_sub_Vout : act ⊆ Vout := by rw [hact_def]; exact filter_subset _ _
  have hH_sub_Vout : H ⊆ Vout := by rw [hH_def]; exact filter_subset _ _
  have hH_d : ∀ v ∈ H, 3 ≤ d3 v := fun v hv => by rw [hH_def] at hv; exact (mem_filter.mp hv).2
  have hD0_d : ∀ v ∈ D0, d3 v = 0 := fun v hv => by rw [hD0_def] at hv; exact (mem_filter.mp hv).2
  have hD1_d : ∀ v ∈ D1, d3 v = 1 := fun v hv => by rw [hD1_def] at hv; exact (mem_filter.mp hv).2
  have hD2_d : ∀ v ∈ D2, d3 v = 2 := fun v hv => by rw [hD2_def] at hv; exact (mem_filter.mp hv).2
  have hD1_V : ∀ v ∈ D1, v ∈ Vout := fun v hv => by rw [hD1_def] at hv; exact (mem_filter.mp hv).1
  have hD2_V : ∀ v ∈ D2, v ∈ Vout := fun v hv => by rw [hD2_def] at hv; exact (mem_filter.mp hv).1
  have hact_part : D0 ∪ D1 ∪ D2 = act ∧ Disjoint D0 D1 ∧ Disjoint (D0 ∪ D1) D2 := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by have := hD0_d v h1; have := hD1_d v h2; omega,
      Finset.disjoint_left.mpr fun v h1 h2 => by rcases mem_union.mp h1 with h0 | h1'; have := hD0_d v h0; have := hD2_d v h2; omega; have := hD1_d v h1'; have := hD2_d v h2; omega⟩
    ext v; rw [hD0_def, hD1_def, hD2_def, hact_def]; simp only [mem_union, mem_filter]; constructor
    · rintro ((⟨hv, h0⟩ | ⟨hv, h1⟩) | ⟨hv, h2⟩) <;> exact ⟨hv, by omega⟩
    · rintro ⟨hv, hd⟩; have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h0 | h1 | h2; exact Or.inl (Or.inl ⟨hv, h0⟩); exact Or.inl (Or.inr ⟨hv, h1⟩); exact Or.inr ⟨hv, h2⟩
  have hact_c_sum : D0.card + D1.card + D2.card = act.card := by
    have h1 := card_union_of_disjoint hact_part.2.2; rw [hact_part.1, card_union_of_disjoint hact_part.2.1] at h1; omega
  have hsum_act_d3 : ∑ v ∈ act, d3 v = D1.card + 2 * D2.card := by
    rw [← hact_part.1, sum_union hact_part.2.2, sum_union hact_part.2.1, sum_eq_zero hD0_d, zero_add]
    have h1 : ∑ v ∈ D1, d3 v = D1.card := by
      calc _ = ∑ _v ∈ D1, 1 := sum_congr rfl hD1_d
        _ = D1.card := by rw [sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ v ∈ D2, d3 v = 2 * D2.card := by
      calc _ = ∑ _v ∈ D2, 2 := sum_congr rfl hD2_d
        _ = 2 * D2.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hsum_Vout_split : ∑ v ∈ Vout, d3 v = ∑ v ∈ H, d3 v + ∑ v ∈ act, d3 v := by
    rw [← hH_act_part.1, sum_union hH_act_part.2]
  have hsumH_le : ∑ v ∈ H, d3 v ≤ 4 * H.card := by
    calc _ ≤ ∑ _v ∈ H, 4 := sum_le_sum fun v hv => hd4 v (hH_sub_Vout hv)
      _ = 4 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsumH_sub := hsum_sub H hH_sub_Vout
  have hsum_rem_eq : ∑ v : Fin 13, rem v = 7 * act.card - 2 * (D1.card + 2 * D2.card) - 1 - A6.card - A5.card := by
    have hsub : ∑ v : Fin 13, rem v = ∑ v ∈ act, rem v := (sum_subset (subset_univ act) fun v _ hv => by rw [hrem_def v, if_neg hv]).symm
    rw [hsub]
    have hpt : ∀ v ∈ act, rem v + (if v = s then 1 else 0) + (if v ∈ A6 then 1 else 0) + (if v ∈ A5 then 1 else 0) + 2 * d3 v = 7 := fun v hv => by
      rw [hrem_def v, if_pos hv]; have hd : d3 v ≤ 2 := by rw [hact_def] at hv; exact (mem_filter.mp hv).2
      have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h0 | h1 | h2; rw [h0]; split_ifs <;> omega; rw [h1]; split_ifs <;> omega; rw [h2]; split_ifs <;> omega
    have htot : ∑ v ∈ act, (rem v + (if v = s then 1 else 0) + (if v ∈ A6 then 1 else 0) + (if v ∈ A5 then 1 else 0) + 2 * d3 v) = 7 * act.card := by
      calc _ = ∑ _v ∈ act, 7 := sum_congr rfl hpt
        _ = 7 * act.card := by rw [sum_const, smul_eq_mul, mul_comm]
    simp only [sum_add_distrib, ← mul_sum] at htot
    have hs1 : (∑ v ∈ act, if v = s then 1 else 0) = 1 := by
      rw [← card_filter]
      have heq : act.filter (· = s) = {s} := by ext v; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hs_act, h⟩⟩
      rw [heq, card_singleton]
    have hA6_1 : (∑ v ∈ act, if v ∈ A6 then 1 else 0) = A6.card := by
      rw [← card_filter]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA6_sub h
    have hA5_1 : (∑ v ∈ act, if v ∈ A5 then 1 else 0) = A5.card := by
      rw [← card_filter]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA5_sub h
    rw [hs1, hA6_1, hA5_1, hsum_act_d3] at htot; omega
  have hsum_rem_le13 : ∑ v : Fin 13, rem v ≤ 13 := by
    have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
    rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; omega)
  have hsum_load : ∑ i : Fin 5, load i = ∑ v : Fin 13, rem v := sum_load_eq_sum_need Sch rem hSch_c
  have htot5 : load (ord 0) + load (ord 1) + load (ord 2) + load (ord 3) + load (ord 4) = ∑ v : Fin 13, rem v := by
    rw [← hsum_load, ← Equiv.sum_comp ord load, Fin.sum_univ_five]
  have hload_le_t : ∀ j : Fin 5, j ≤ t → load (ord j) = 3 := fun j hj => by
    have h1 := hord_load j t hj; have h2 := hload_le3 (ord j); change load (ord t) ≤ load (ord j) at h1; change load (ord j) ≤ 3 at h2; omega
  have hA_sub_act : ∀ c : Fin 5, A_of c ⊆ act := fun c v hv => by
    by_contra hna; have h0 : (Sch v).card = 0 := by rw [hSch_c v, hrem_def v, if_neg hna]
    have := card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩; omega
  have hpast_le_t : ∀ v s0, past v s0 ≤ s0.1 := fun v s0 => by
    have hsub : (Finset.univ.filter fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v).image Fin.val ⊆ Finset.range s0.1 := by
      intro x hx; rcases mem_image.mp hx with ⟨t', ht', rfl⟩; exact mem_range.mpr (mem_filter.mp ht').2.1
    dsimp only [past]; rw [← card_image_of_injective _ Fin.val_injective]; exact (card_le_card hsub).trans (by rw [card_range])
  have hpast_le_rem : ∀ v : Fin 13, ∀ s0 : Fin 5, ord s0 ∈ Sch v → past v s0 + 1 ≤ rem v := fun v s0 hvS => by
    have hsub : insert s0 (Finset.univ.filter fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v) ⊆ Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, hvS⟩) (fun t' ht' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩)
    have hnt : s0 ∉ Finset.univ.filter (fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v) := fun h => by have := (mem_filter.mp h).2.1; omega
    have hbij : (Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v).card = rem v := by
      have himg : (Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v).image ord = Sch v := by
        ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨t', ht', heq⟩ => heq ▸ ht', fun hc => ⟨ord.symm c, by simpa using hc, by simp⟩⟩
      rw [← card_image_of_injective _ ord.injective, himg, hSch_c v]
    have := card_le_card hsub; rw [card_insert_of_notMem hnt, hbij] at this; exact this
  -- STEP 1: Prove t.1 <= 2 (kill loads = (3,3,3,3,0/1) immediately via hcut!)
  have ht_le2 : t.1 ≤ 2 := by
    by_contra hgt2; push Not at hgt2
    have hld0 := hload_le_t 0 (Fin.le_def.mpr (by omega))
    have hld1 := hload_le_t 1 (Fin.le_def.mpr (by omega))
    have hld2 := hload_le_t 2 (Fin.le_def.mpr (by omega))
    have hld3 := hload_le_t 3 (Fin.le_def.mpr (by omega))
    have hld4_le1 : load (ord 4) ≤ 1 := by omega
    obtain ⟨R, h0R, h4R, hR_ld, hR_cut⟩ := hcut (ord 0) (ord 4) (by change load (ord 4) + 2 ≤ load (ord 0); omega)
    by_cases hld4_0 : load (ord 4) = 0
    · -- A_of (ord 0) ⊆ tOf (ord 4) ∩ act (card 3) -> |tOf (ord 4) ∩ Vout| = 3 -> sum_Vout >= 11 -> sum_rem <= 11 < 12!
      have hsub : A_of (ord 0) ⊆ tOf (ord 4) ∩ Vout := fun v hv => by
        have hvS := (mem_filter.mp hv).2; have hvV := hact_sub_Vout (hA_sub_act (ord 0) hv)
        have hF := (hR_cut (ord 0) h0R v hvS (ord 4) h4R).resolve_left fun h4S => by
          have : 0 < load (ord 4) := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h4S⟩⟩; omega
        rw [hforb_def v hvV] at hF; exact mem_inter.mpr ⟨(mem_filter.mp hF).2, hvV⟩
      have ht4_3 : (tOf (ord 4) ∩ Vout).card = 3 := by
        have h1 := card_le_card hsub; have h2 := ht_le3 (tOf (ord 4)) (htOf_Out (ord 4)); change load (ord 0) ≤ _ at h1; omega
      have hsum_Vout_ge11 : 11 ≤ ∑ v ∈ Vout, d3 v := by
        have hsumO : ∑ e ∈ Out, (e ∩ Vout).card = ∑ v ∈ Vout, d3 v := by
          calc _ = ∑ e ∈ Out, ∑ v ∈ Vout, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
                rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
            _ = ∑ v ∈ Vout, ∑ e ∈ Out, if v ∈ e then 1 else 0 := sum_comm
            _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
        rw [← hsumO, ← add_sum_erase Out (fun e => (e ∩ Vout).card) (htOf_Out (ord 4)), ht4_3]
        have hrest : 8 ≤ ∑ e ∈ Out.erase (tOf (ord 4)), (e ∩ Vout).card := by
          calc 8 = ∑ _e ∈ Out.erase (tOf (ord 4)), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (htOf_Out (ord 4)), hOut5]
            _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase he)
        omega
      have hsum_le11 : ∑ v : Fin 13, rem v ≤ 11 := by
        have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
        rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; have hA6' := hA6_c; have hA5' := hA5_c; omega)
      omega
    · -- load (ord 4) = 1 -> sum_rem = 13 -> H.card = 1, act.card = 5, sum_Vout = 10 (all edges size 2 in Vout)!
      -- Every v ∈ A_of (ord 0) has ord 4 ∈ Sch v ∪ forbid v -> A_of (ord 0) ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ act)!
      -- Wait: even simpler! Every color c ∈ {ord 0..ord 3} has load = 3, so if R = {ord 0..ord 3} then EVERY v with rem v >= 2 is in R.biUnion A_of ->
      -- |R.biUnion A_of| <= load (ord 4) + (tOf (ord 4) ∩ Vout).card = 1 + 2 = 3!
      -- On the other hand, sum_{c ∈ R} load c >= 3 -> wait: R.card >= 1 and EVERY c ∈ R has load = 3!
      -- Wait: if R ≠ {ord 0..ord 3}, then some c' ∈ {ord 0..ord 3} \ R has load = 3, so A_of (ord 0) ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ act) (size <= 1+2 = 3):
      -- Since load (ord 0) = 3 and (tOf (ord 4) ∩ act).card <= 2:
      --   For EVERY c ∈ {ord 0..ord 3}, we can apply hcut c (ord 4) -> A_of c ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ act) (size <= 3)!
      --   SO A_of (ord 0) = A_of (ord 1) = A_of (ord 2) = A_of (ord 3) = A_of (ord 4) ∪ (tOf (ord 4) ∩ act) (same 3 vertices!!)!
      --   Thus all 3 of those vertices have rem >= 4 -> impossible since D0.card <= 1 and D1 has rem <= 3!
      have hld4_1 : load (ord 4) = 1 := by omega
      have hsum13 : ∑ v : Fin 13, rem v = 13 := by omega
      have hH1_sum10 : H.card = 1 ∧ ∑ v ∈ Vout, d3 v = 10 := by
        have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
        rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; have hA6' := hA6_c; have hA5' := hA5_c; omega)
      have ht4_2 : (tOf (ord 4) ∩ Vout).card = 2 := by
        have hsumO : ∑ e ∈ Out, (e ∩ Vout).card = 10 := by
          calc _ = ∑ e ∈ Out, ∑ v ∈ Vout, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
                rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
            _ = ∑ v ∈ Vout, ∑ e ∈ Out, if v ∈ e then 1 else 0 := sum_comm
            _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
            _ = 10 := hH1_sum10.2
        rw [← add_sum_erase Out (fun e => (e ∩ Vout).card) (htOf_Out (ord 4))] at hsumO
        have hrest : 8 ≤ ∑ e ∈ Out.erase (tOf (ord 4)), (e ∩ Vout).card := by
          calc 8 = ∑ _e ∈ Out.erase (tOf (ord 4)), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (htOf_Out (ord 4)), hOut5]
            _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase he)
        have hge2 := ht_ge2 (tOf (ord 4)) (htOf_Out (ord 4)); omega
      have hEq_all : ∀ j : Fin 5, j.1 < 4 → A_of (ord j) = A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout) := fun j hj => by
        have hldj : load (ord j) = 3 := hload_le_t j (Fin.le_def.mpr (by omega))
        obtain ⟨Rj, hjR, h4Rj, _, hRj⟩ := hcut (ord j) (ord 4) (by change load (ord 4) + 2 ≤ load (ord j); omega)
        have hsub : A_of (ord j) ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout) := fun v hv => by
          rcases hRj (ord j) hjR v (mem_filter.mp hv).2 (ord 4) h4Rj with hS | hF
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hS⟩)
          · have hvV := hact_sub_Vout (hA_sub_act (ord j) hv)
            rw [hforb_def v hvV] at hF; exact mem_union_right _ (mem_inter.mpr ⟨(mem_filter.mp hF).2, hvV⟩)
        exact eq_of_subset_of_card_le hsub ((card_union_le _ _).trans (by rw [ht4_2]; change load (ord 4) + 2 ≤ load (ord j); omega))
      -- Therefore EVERY v ∈ A_of (ord 0) (3 vertices) is in ord 0, ord 1, ord 2, ord 3 -> rem v >= 4 -> v ∈ D0!
      -- But D0.card <= 1 when H.card = 1 and sum_Vout = 10 -> 3 <= 1, contra!
      have hsubD0 : A_of (ord 0) ⊆ D0 := fun v hv => by
        have hv0 := (mem_filter.mp hv).2
        have hv1 := (mem_filter.mp ((hEq_all 1 (by decide)).symm ▸ (hEq_all 0 (by decide) ▸ hv))).2
        have hv2 := (mem_filter.mp ((hEq_all 2 (by decide)).symm ▸ (hEq_all 0 (by decide) ▸ hv))).2
        have hv3 := (mem_filter.mp ((hEq_all 3 (by decide)).symm ▸ (hEq_all 0 (by decide) ▸ hv))).2
        have hsub4 : ({ord 0, ord 1, ord 2, ord 3} : Finset (Fin 5)) ⊆ Sch v :=
          insert_subset hv0 (insert_subset hv1 (insert_subset hv2 (singleton_subset_iff.mpr hv3)))
        have hc4 := card_le_card hsub4
        rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_insert_of_notMem (by simp [ord.injective.eq_iff]),
          card_pair (by simp [ord.injective.eq_iff]), hSch_c v] at hc4
        have hvact := hA_sub_act (ord 0) hv; have hvV := hact_sub_Vout hvact
        rcases mem_union.mp (hact_part.1.symm ▸ hvact) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1; exact h0
          have h6 := hD01_A6 (mem_union_right _ h1); have h5 := hD01_A5 (mem_union_right _ h1)
          rw [hrem_def v, if_pos hvact, hD1_d v h1] at hc4
          by_cases hvs : v = s <;> simp [hvs, h6, h5, hs_A6, hs_A5] at hc4
        · rw [hrem_def v, if_pos hvact, hD2_d v h2] at hc4
          rcases mem_union.mp (hcov_A56 hvact) with h6 | h5
          · by_cases hvs : v = s <;> by_cases h5' : v ∈ A5 <;> simp [hvs, h6, h5', hs_A6, hs_A5] at hc4
          · by_cases hvs : v = s <;> by_cases h6' : v ∈ A6 <;> simp [hvs, h5, h6', hs_A6, hs_A5] at hc4
      have hc := card_le_card hsubD0; change load (ord 0) ≤ D0.card at hc
      rw [hH1_sum10.1] at hsumH_le hH_act_c; omega
  -- Helper: NO v ∈ D0 can be in A_of (ord t) (since avail >= 6 and past <= t <= 2 -> score >= 4)!
  have hAt_nD0 : ∀ v ∈ A_of (ord t), v ∉ D0 := fun v hv hv0 => by
    have hvS := (mem_filter.mp hv).2; have hvact := hA_sub_act (ord t) hv
    have hvnt : v ∉ tOf (ord t) := fun h => Finset.disjoint_left.mp (hSch_disj v) hvS (by rw [hforb_def v (hact_sub_Vout hvact)]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
    have hav := havail_ge v hvact (ord t) hvnt; rw [hD0_d v hv0] at hav
    have hp := hpast_le_t v t; have h2 := hall_le2 v hv; omega
  -- Split t.1 = 0, t.1 = 1, t.1 = 2!
  have ht2 : t.1 = 2 := ht_case
  -- Split sum_rem <= 12 vs sum_rem = 13!
  have ht_eq2 : t = 2 := Fin.ext ht2; rw [ht_eq2] at hload_t hall_le2 hAt_nD0 hload_le_t
  have hld0 : load (ord 0) = 3 := hload_le_t 0 (by decide)
  have hld1 : load (ord 1) = 3 := hload_le_t 1 (by decide)
  -- Any v ∈ A_of (ord 2) ∩ D1 must have past = 2 (so rem v >= 3 -> v ≠ s, v ∈ A_of (ord 0) ∩ A_of (ord 1)) AND avail v (ord 2) = 4 (so N3 v ∩ tOf (ord 2) = ∅)!
  have hA2_D1 : ∀ v ∈ A_of (ord 2), v ∈ D1 → rem v = 3 ∧ v ≠ s ∧ avail v (ord 2) = 4 ∧ ord 0 ∈ Sch v ∧ ord 1 ∈ Sch v := fun v hv hv1 => by
    have hvS := (mem_filter.mp hv).2; have hvact := hA_sub_act (ord 2) hv
    have hvnt : v ∉ tOf (ord 2) := fun h => Finset.disjoint_left.mp (hSch_disj v) hvS (by rw [hforb_def v (hD1_V v hv1)]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
    have hav := havail_ge v hvact (ord 2) hvnt; rw [hD1_d v hv1] at hav
    have hp := hpast_le_t v 2; have hp_rem := hpast_le_rem v 2 hvS; have h2 := hall_le2 v hv
    have hrem_le3 : rem v ≤ 3 := by
      have h6 := hD01_A6 (mem_union_right _ hv1); have h5 := hD01_A5 (mem_union_right _ hv1)
      rw [hrem_def v, if_pos hvact, hD1_d v hv1]
      by_cases hvs : v = s <;> simp [hvs, h6, h5, hs_A6, hs_A5]
    have hp2 : past v 2 = 2 := by omega
    have hrem3 : rem v = 3 := by omega
    have hvs : v ≠ s := fun h' => by
      rw [hrem_def v, if_pos hvact, if_pos h', if_pos (hD01_A6 (mem_union_right _ hv1)), if_pos (hD01_A5 (mem_union_right _ hv1)), hD1_d v hv1] at hrem3; omega
    have hf_eq : (Finset.univ.filter fun t' : Fin 5 => t'.1 < (2 : Fin 5).1 ∧ ord t' ∈ Sch v) = {0, 1} :=
      eq_of_subset_of_card_le (fun t' ht' => by have := (mem_filter.mp ht').2.1; fin_cases t' <;> simp at this ⊢)
        (by rw [card_pair (by decide)]; exact le_of_eq hp2.symm)
    have h0S : ord 0 ∈ Sch v := (mem_filter.mp (show (0 : Fin 5) ∈ Finset.univ.filter (fun t' : Fin 5 => t'.1 < (2 : Fin 5).1 ∧ ord t' ∈ Sch v) from hf_eq.symm ▸ mem_insert_self (0 : Fin 5) {1})).2.2
    have h1S : ord 1 ∈ Sch v := (mem_filter.mp (show (1 : Fin 5) ∈ Finset.univ.filter (fun t' : Fin 5 => t'.1 < (2 : Fin 5).1 ∧ ord t' ∈ Sch v) from hf_eq.symm ▸ mem_insert_of_mem (mem_singleton_self (1 : Fin 5)))).2.2
    exact ⟨hrem3, hvs, by omega, h0S, h1S⟩
  by_cases hsum13 : ∑ v : Fin 13, rem v = 13
  · -- sum_rem = 13 -> H = {h} (d3 h = 4), sum_Vout = 10 (all edges size 2 in Vout), (D0,D1,D2) = (1,2,2) or (0,4,1)!
    have hD0_le1 : D0.card ≤ 1 := by
      by_contra hge2; push Not at hge2
      obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < D0.card)
      obtain ⟨u, hu, hus⟩ : ∃ u ∈ D0, u ≠ s := by
        by_cases h1 : u1 = s; exact ⟨u2, hu2, fun h => hu12 (h1.trans h.symm)⟩; exact ⟨u1, hu1, h1⟩
      have huact : u ∈ act := hact_part.1 ▸ mem_union_left _ (mem_union_left _ hu)
      have hrem5 : rem u = 5 := by
        rw [hrem_def u, if_pos huact, if_neg hus, if_pos (hD01_A6 (mem_union_left _ hu)), if_pos (hD01_A5 (mem_union_left _ hu)), hD0_d u hu]
      have hSch_univ : Sch u = Finset.univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin, hSch_c u, hrem5])
      exact hAt_nD0 u (mem_filter.mpr ⟨mem_univ u, hSch_univ.symm ▸ mem_univ (ord 2)⟩) hu
    have hparams : H.card = 1 ∧ ∑ v ∈ Vout, d3 v = 10 ∧ ((D0.card = 1 ∧ D1.card = 2 ∧ D2.card = 2) ∨ (D0.card = 0 ∧ D1.card = 4 ∧ D2.card = 1)) := by
      have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
      rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; have hA6' := hA6_c; have hA5' := hA5_c; omega)
    obtain ⟨h, hh_eq⟩ := card_eq_one.mp hparams.1
    have hhH : h ∈ H := hh_eq ▸ mem_singleton_self h; have hhV := hH_sub_Vout hhH
    have hdh4 : d3 h = 4 := by
      have hle := hd4 h hhV; rw [hh_eq, sum_singleton] at hsum_Vout_split; omega
    have ht_eq2' : ∀ e ∈ Out, (e ∩ Vout).card = 2 := by
      have hsumO : ∑ e ∈ Out, (e ∩ Vout).card = 10 := by
        calc _ = ∑ e ∈ Out, ∑ v ∈ Vout, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
              rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
          _ = ∑ v ∈ Vout, ∑ e ∈ Out, if v ∈ e then 1 else 0 := sum_comm
          _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
          _ = 10 := hparams.2.1
      intro e he; by_contra hne2
      have hge3 : 3 ≤ (e ∩ Vout).card := by have := ht_ge2 e he; omega
      rw [← add_sum_erase Out (fun t' => (t' ∩ Vout).card) he] at hsumO
      have hrest : 8 ≤ ∑ t' ∈ Out.erase e, (t' ∩ Vout).card := by
        calc 8 = ∑ _t' ∈ Out.erase e, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem he, hOut5]
          _ ≤ _ := sum_le_sum fun t' ht' => ht_ge2 t' (mem_of_mem_erase ht')
      omega
    -- Unique non-h edge e_nh ∈ Out \ (Out.filter (h ∈ ·))!
    have henh_c1 : (Out.filter fun e => h ∉ e).card = 1 := by
      have hsp := card_filter_add_card_filter_not (s := Out) (fun e => h ∈ e)
      rw [hd_Out_eq h hhV, hdh4, hOut5] at hsp; omega
    obtain ⟨e_nh, henh_eq⟩ := card_eq_one.mp henh_c1
    have henh_m := henh_eq ▸ mem_singleton_self e_nh
    have henhO := (mem_filter.mp henh_m).1; have hh_nenh := (mem_filter.mp henh_m).2
    -- Every v ∈ D2 MUST belong to e_nh (since 4 edges through h can each hit v at most once by linearity)!
    have hD2_in_enh : ∀ v ∈ D2, v ∈ e_nh := fun v hv => by
      by_contra hnv
      have hsub : Out.filter (fun e => v ∈ e) ⊆ Out.filter fun e => h ∈ e := fun e he => by
        refine mem_filter.mpr ⟨(mem_filter.mp he).1, ?_⟩
        by_contra hnh; exact hnv (mem_singleton.mp (henh_eq ▸ mem_filter.mpr ⟨(mem_filter.mp he).1, hnh⟩) ▸ (mem_filter.mp he).2)
      obtain ⟨e1, e2, he12, hEq⟩ := card_eq_two.mp (by rw [hd_Out_eq v (hD2_V v hv), hD2_d v hv] : (Out.filter fun e => v ∈ e).card = 2)
      have h1m := hEq ▸ mem_insert_self e1 {e2}; have h2m := hEq ▸ mem_insert_of_mem (mem_singleton_self e2)
      have hsub2 : ({h, v} : Finset (Fin 13)) ⊆ e1 ∩ e2 :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp (hsub h1m)).2, (mem_filter.mp (hsub h2m)).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1m).2, (mem_filter.mp h2m).2⟩))
      have := (card_le_card hsub2).trans (hlin_Out e1 (mem_filter.mp h1m).1 e2 (mem_filter.mp h2m).1 he12)
      rw [card_pair (fun h' => Finset.disjoint_left.mp hH_act_part.2 (h' ▸ hhH) (hact_part.1 ▸ mem_union_right _ hv))] at this; omega
    -- Now split: tOf (ord 2) = e_nh vs h ∈ tOf (ord 2)!
    by_cases h2_enh : tOf (ord 2) = e_nh
    · -- Every v ∈ D2 is in tOf (ord 2) -> A_of (ord 2) ⊆ D1 (since D0 avoided)!
      have hA2_sub_D1 : A_of (ord 2) ⊆ D1 := fun v hv => by
        rcases mem_union.mp (hact_part.1.symm ▸ hA_sub_act (ord 2) hv) with h01 | h2
        · exact (mem_union.mp h01).resolve_left (hAt_nD0 v hv)
        · exact absurd (h2_enh.symm ▸ hD2_in_enh v h2) (fun ht => Finset.disjoint_left.mp (hSch_disj v) (mem_filter.mp hv).2 (by rw [hforb_def v (hD2_V v h2)]; exact mem_filter.mpr ⟨mem_univ _, ht⟩))
      -- Also every v ∈ A_of (ord 2) has v ≠ s AND v ∉ e_nh!
      -- So A_of (ord 2) ⊆ D1.erase s (card <= 3), AND on (1,2,2): |D1| = 2 < 3!
      -- On (0,4,1): D2 = {u} -> e_nh = {u, q1} for some q1 ∈ D1 -> q1 ∉ A_of (ord 2) AND s ∉ A_of (ord 2):
      --   Wait: could q1 = s? Even if q1 = s, |D1 \ {s, q1}| <= 3, wait: if q1 = s then A_of (ord 2) = D1.erase s (all 3)!
      --   Wait: if q1 = s, then s ∈ e_nh = tOf (ord 2), so ANY v ∈ D1.erase s is adjacent to h (NOT in e_nh),
      --   WAIT: if v ∈ D1.erase s, N3 v = {h}, and h ∉ e_nh, so avail v (ord 2) = 4!
      --   HOLD ON!! Look at (0, 4, 1) with e_nh = {u, s} = tOf (ord 2) and A_of (ord 2) = D1.erase s!!
      --   WAIT A SECOND!! WHY DIDN'T `task-8037` ALLOW A_of (ord 2) = (1, 1, 1) ON (1, 1, 1, 1, 2, 4)?!
      --   BECAUSE EVERY v ∈ D1.erase s HAS rem v = 3 AND `ord 0, ord 1, ord 2 ∈ Sch v` -> Sch v = {ord 0, ord 1, ord 2} for ALL THREE v ∈ D1.erase s!!
      --   THAT MEANS A_of (ord 0) = A_of (ord 1) = A_of (ord 2) = D1.erase s (ALL 3 SLOTS OF ord 0, ord 1, ord 2 ARE FULL!)!!
      --   SO `s` (rem s = 2) AND `u` (rem u = 2) CAN ONLY GO ON `{ord 3, ord 4}` ->
      --   AND `u` IS FORBIDDEN ON `ord 2 = {u, s}` (already avoided) AND ONE OF `{ord 3, ord 4}` (since u ∈ D2 has an h-edge!) ->
      --   SO `u` ONLY HAS ONE FREE COLOR IN `{ord 3, ord 4}`, CONTRADICTING `rem u = 2`!!
      --   WHOA!! WHAT A CLEAN 5-LINE PROOF!!
      rcases hparams.2.2 with ⟨_, hD1_2, _⟩ | ⟨hD0_0, hD1_4, hD2_1⟩
      · have := card_le_card hA2_sub_D1; change load (ord 2) ≤ D1.card at this; omega
      · -- Every v ∈ A_of (ord 2) has ord 0, ord 1, ord 2 ∈ Sch v -> A_of (ord 0) = A_of (ord 1) = A_of (ord 2)!
        have hA0_eq2 : A_of (ord 0) = A_of (ord 2) := (eq_of_subset_of_card_le
          (fun v hv => mem_filter.mpr ⟨mem_univ v, (hA2_D1 v hv (hA2_sub_D1 hv)).2.2.2.1⟩) (by change load (ord 0) ≤ load (ord 2); omega)).symm
        have hA1_eq2 : A_of (ord 1) = A_of (ord 2) := (eq_of_subset_of_card_le
          (fun v hv => mem_filter.mpr ⟨mem_univ v, (hA2_D1 v hv (hA2_sub_D1 hv)).2.2.2.2⟩) (by change load (ord 1) ≤ load (ord 2); omega)).symm
        obtain ⟨u, hu_eq⟩ := card_eq_one.mp hD2_1
        have huD2 : u ∈ D2 := hu_eq ▸ mem_singleton_self u
        have huact : u ∈ act := hact_part.1 ▸ mem_union_right _ huD2
        have hu_nA2 : u ∉ A_of (ord 2) := fun h => Finset.disjoint_left.mp hact_part.2.2 (mem_union_right _ (hA2_sub_D1 h)) huD2
        have hu_rem2 : rem u = 2 := by
          have hu_nA6 : u ∉ A6 := fun h6 => by
            have hEq : A6 = D1 := (eq_of_subset_of_card_le (fun v hv => hD01_A6 (mem_union_right _ hv))
              (by rw [hA6_c, hD1_4]; omega)).symm
            exact Finset.disjoint_left.mp hact_part.2.2 (mem_union_right _ (hEq ▸ h6)) huD2
          have hu_ns : u ≠ s := fun h' => hu_nA6 (h' ▸ hs_A6)
          have hA5_eq : A5 = act := eq_of_subset_of_card_le hA5_sub (by rw [hA5_c]; omega)
          rw [hrem_def u, if_pos huact, if_neg hu_ns, if_neg hu_nA6, if_pos (hA5_eq.symm ▸ huact), hD2_d u huD2]
        -- Sch u ⊆ {ord 3, ord 4} (card 2), AND u has an edge ≠ e_nh in {ord 3, ord 4}?
        -- Wait: u's second edge COULD be ord 0 or ord 1! What if u's second edge is ord 0?
        -- Look at A_of (ord 0) = D1.erase s (3 vertices of D1): EVERY v ∈ D1.erase s has v ∉ tOf (ord 0),
        -- so tOf (ord 0) ∩ Vout ⊆ {h, s, u}! Since h ∈ tOf (ord 0) (ord 0 ≠ ord 2 = e_nh), tOf (ord 0) = {h, s} or {h, u}!
        -- Same for ord 1: tOf (ord 1) = {h, s} or {h, u}!
        -- Since {h, s} and {h, u} are ONLY TWO edges, AND {ord 0, ord 1} are TWO distinct edges:
        --   tOf (ord 0) and tOf (ord 1) MUST BE {h, s} and {h, u}!!
        --   Wait: then s ∈ {h, s} AND s ∈ e_nh = {u, s} -> d3 s >= 2, CONTRADICTING s ∈ D1 (d3 s = 1)!!
        -- OH MY GOD!! CHECK THAT!!
        --   `s` is ALREADY in `e_nh = tOf (ord 2)` (because if `s ∉ e_nh`, then `e_nh = {u, v*}` for some `v* ∈ D1.erase s`, so `v* ∉ A_of (ord 2)`, leaving ONLY 2 vertices in `D1 \ {s, v*}` for `A_of (ord 2)` of size 3, IMPOSSIBLE!!)!
        --   SO `s` IS IN `e_nh` -> `s` CANNOT BE IN `tOf (ord 0)` OR `tOf (ord 1)` (since `d3 s = 1`)!!
        --   SO BOTH `tOf (ord 0)` AND `tOf (ord 1)` HAVE `tOf ∩ Vout = {h, u}` -> LINEARITY CONTRA!!
        -- **FIVE-LINE KNOCKOUT!!**
        have hsD1 : s ∈ D1 := by
          rcases mem_union.mp (hact_part.1.symm ▸ hs_act) with h01 | h2
          · rcases mem_union.mp h01 with h0 | h1; have := card_pos.mpr ⟨s, h0⟩; omega; exact h1
          · exfalso
            obtain ⟨d, hd⟩ := card_pos.mp (by omega : 0 < D1.card)
            have := hs_min d (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hd))
            have h1 := hD1_d d hd; have h2' := hD2_d s h2; omega
        have hA2_eq_er : A_of (ord 2) = D1.erase s := eq_of_subset_of_card_le
          (fun v hv => mem_erase.mpr ⟨(hA2_D1 v hv (hA2_sub_D1 hv)).2.1, hA2_sub_D1 hv⟩)
          (by rw [card_erase_of_mem hsD1, hD1_4]; change 3 ≤ load (ord 2); omega)
        have hs_in_enh : s ∈ e_nh := by
          obtain ⟨q, hq⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨hD2_in_enh u huD2, hD2_V u huD2⟩), ht_eq2' e_nh henhO]; decide : 0 < ((e_nh ∩ Vout).erase u).card)
          have hqu := (mem_erase.mp hq).1; have hqe := (mem_inter.mp (mem_erase.mp hq).2).1; have hqV := (mem_inter.mp (mem_erase.mp hq).2).2
          have hqD1 : q ∈ D1 := by
            have hqact : q ∈ act := (mem_union.mp (hH_act_part.1.symm ▸ hqV)).resolve_left fun hqH => hh_nenh ((mem_singleton.mp (show q ∈ ({h} : Finset (Fin 13)) from hh_eq ▸ hqH)) ▸ hqe)
            rcases mem_union.mp (hact_part.1.symm ▸ hqact) with h01 | h2
            · rcases mem_union.mp h01 with h0 | h1; have := card_pos.mpr ⟨q, h0⟩; omega; exact h1
            · exact absurd (mem_singleton.mp (hu_eq ▸ h2)) hqu
          have hqs : q = s := by
            by_contra hne
            have hqA2 : q ∈ A_of (ord 2) := hA2_eq_er.symm ▸ mem_erase.mpr ⟨hne, hqD1⟩
            exact Finset.disjoint_left.mp (hSch_disj q) (mem_filter.mp hqA2).2 (by rw [hforb_def q hqV]; exact mem_filter.mpr ⟨mem_univ _, h2_enh.symm ▸ hqe⟩)
          exact hqs ▸ hqe
        -- Now both tOf (ord 0) and tOf (ord 1) avoid D1.erase s (since A_of (ord 0) = A_of (ord 1) = D1.erase s) AND avoid s (since s ∈ e_nh and d3 s = 1)!
        have h01_hu : ∀ j : Fin 5, j = 0 ∨ j = 1 → h ∈ tOf (ord j) ∧ u ∈ tOf (ord j) := fun j hj => by
          have hj_ne2 : tOf (ord j) ≠ e_nh := fun h' => by
            have := ord.injective (htOf_inj (h'.trans h2_enh.symm))
            rcases hj with rfl | rfl <;> exact absurd this (by decide)
          have hh_in : h ∈ tOf (ord j) := by
            by_contra hnh; exact hj_ne2 (mem_singleton.mp (henh_eq ▸ mem_filter.mpr ⟨htOf_Out (ord j), hnh⟩))
          obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨hh_in, hhV⟩), ht_eq2' _ (htOf_Out (ord j))]; decide : 0 < ((tOf (ord j) ∩ Vout).erase h).card)
          have hwh := (mem_erase.mp hw).1; have hwt := (mem_inter.mp (mem_erase.mp hw).2).1; have hwV := (mem_inter.mp (mem_erase.mp hw).2).2
          have hwu : w = u := by
            have hwact : w ∈ act := (mem_union.mp (hH_act_part.1.symm ▸ hwV)).resolve_left fun hwH => hwh (mem_singleton.mp (hh_eq ▸ hwH))
            rcases mem_union.mp (hact_part.1.symm ▸ hwact) with h01 | h2
            · rcases mem_union.mp h01 with h0 | h1; have := card_pos.mpr ⟨w, h0⟩; omega
              by_cases hws : w = s
              · exfalso; have h1' : (Out.filter fun e => s ∈ e).card = 1 := by rw [hd_Out_eq s (hD1_V s hsD1), hD1_d s hsD1]
                exact hj_ne2 (card_le_one.mp (le_of_eq h1') (tOf (ord j)) (mem_filter.mpr ⟨htOf_Out (ord j), hws ▸ hwt⟩) e_nh (mem_filter.mpr ⟨henhO, hs_in_enh⟩))
              · exfalso
                have hwAj : w ∈ A_of (ord j) := by rcases hj with rfl | rfl; exact hA0_eq2.symm ▸ hA2_eq_er.symm ▸ mem_erase.mpr ⟨hws, h1⟩; exact hA1_eq2.symm ▸ hA2_eq_er.symm ▸ mem_erase.mpr ⟨hws, h1⟩
                exact Finset.disjoint_left.mp (hSch_disj w) (mem_filter.mp hwAj).2 (by rw [hforb_def w hwV]; exact mem_filter.mpr ⟨mem_univ _, hwt⟩)
            · exact mem_singleton.mp (hu_eq ▸ h2)
          exact ⟨hh_in, hwu ▸ hwt⟩
        have hsub : ({h, u} : Finset (Fin 13)) ⊆ tOf (ord 0) ∩ tOf (ord 1) :=
          insert_subset (mem_inter.mpr ⟨(h01_hu 0 (Or.inl rfl)).1, (h01_hu 1 (Or.inr rfl)).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(h01_hu 0 (Or.inl rfl)).2, (h01_hu 1 (Or.inr rfl)).2⟩))
        have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out (ord 0)) _ (htOf_Out (ord 1)) (fun h' => by have := ord.injective (htOf_inj h'); exact absurd this (by decide)))
        rw [card_pair (fun h' : h = u => Finset.disjoint_left.mp hH_act_part.2 (h' ▸ hhH) huact)] at this; omega
    · -- h ∈ tOf (ord 2)!
      have hh_in2 : h ∈ tOf (ord 2) := by
        by_contra hnh; exact h2_enh (mem_singleton.mp (henh_eq ▸ mem_filter.mpr ⟨htOf_Out (ord 2), hnh⟩))
      -- Every v ∈ A_of (ord 2) ∩ D1 has avail = 4, so h ∉ N3 v -> v ∈ e_nh!
      have hD1_in_enh : ∀ v ∈ A_of (ord 2), v ∈ D1 → v ∈ e_nh := fun v hv hv1 => by
        have hvP := hA2_D1 v hv hv1
        have hnh : ∀ e ∈ Out, v ∈ e → h ∉ e := fun e he hve hhe => by
          have hne : h ≠ v := fun h' => Finset.disjoint_left.mp hH_act_part.2 (h' ▸ hhH) (hA_sub_act (ord 2) hv)
          have hpos : 1 ≤ (N3 v ∩ S5 (ord 2)).card := card_pos.mpr ⟨h, mem_inter.mpr ⟨(hN3_mem v (hD1_V v hv1) h).mpr ⟨hne, e, he, hve, hhe⟩, hS5_tOf (ord 2) hh_in2⟩⟩
          have hvnt : v ∉ tOf (ord 2) := fun ht => Finset.disjoint_left.mp (hSch_disj v) (mem_filter.mp hv).2 (by rw [hforb_def v (hD1_V v hv1)]; exact mem_filter.mpr ⟨mem_univ _, ht⟩)
          have hav := havail_ge v (hA_sub_act (ord 2) hv) (ord 2) hvnt; rw [hD1_d v hv1, hvP.2.2.1] at hav; omega
        obtain ⟨e, he⟩ := card_pos.mp (by rw [hd_Out_eq v (hD1_V v hv1), hD1_d v hv1]; decide : 0 < (Out.filter fun e => v ∈ e).card)
        have h1 : e = e_nh := mem_singleton.mp (henh_eq ▸ mem_filter.mpr ⟨(mem_filter.mp he).1, hnh e (mem_filter.mp he).1 (mem_filter.mp he).2⟩)
        exact h1 ▸ (mem_filter.mp he).2
      -- Therefore ALL vertices of A_of (ord 2) (both D1 and D2!) lie in e_nh ∩ Vout (card 2)!
      have hsub : A_of (ord 2) ⊆ e_nh ∩ Vout := fun v hv => by
        have hvact := hA_sub_act (ord 2) hv; have hvV := hact_sub_Vout hvact
        rcases mem_union.mp (hact_part.1.symm ▸ hvact) with h01 | h2
        · exact mem_inter.mpr ⟨hD1_in_enh v hv ((mem_union.mp h01).resolve_left (hAt_nD0 v hv)), hvV⟩
        · exact mem_inter.mpr ⟨hD2_in_enh v h2, hvV⟩
      have := card_le_card hsub; rw [ht_eq2' e_nh henhO] at this; change load (ord 2) ≤ 2 at this; omega
  · -- sum_rem <= 12 AND load (ord 0) = load (ord 1) = load (ord 2) = 3 -> load (ord 3) + load (ord 4) <= 3 -> load (ord 4) <= 1!
    have hsum_le12 : ∑ v : Fin 13, rem v ≤ 12 := by omega
    have hld4_le1 : load (ord 4) ≤ 1 := by
      have h34 := hord_load 3 4 (by decide); change load (ord 4) ≤ load (ord 3) at h34; omega
    -- Wait: EVERY v ∈ A_of (ord 2) ∩ D2 has rem v <= 2 -> past v 2 <= 1!
    -- AND EVERY v ∈ A_of (ord 2) ∩ D1 has rem v = 3 AND ord 0, ord 1, ord 2 ∈ Sch v -> Sch v = {ord 0, ord 1, ord 2} -> ord 4 ∉ Sch v!
    -- Apply hcut (ord 2) (ord 4)!
    -- Wait: R ⊇ {ord 2}, every c ∈ R has load c >= 2 -> ord 4 ∉ R!
    -- Look at (A_of (ord 2) ∩ D1): EVERY v ∈ A_of (ord 2) ∩ D1 has Sch v = {ord 0, ord 1, ord 2}, so ord 4 ∉ Sch v -> v ∈ tOf (ord 4)!
    -- Wait: what if we check R.card directly?
    --   If load (ord 4) = 0: A_of (ord 2) ⊆ tOf (ord 4) ∩ Vout (size 3) -> |tOf (ord 4) ∩ Vout| = 3 -> sum_Vout >= 11 -> sum_rem <= 11!
    --     AND A_of (ord 0), A_of (ord 1), A_of (ord 2) ALL ⊆ tOf (ord 4) ∩ Vout (size 3) -> A_of (ord 0) = A_of (ord 1) = A_of (ord 2) = tOf (ord 4) ∩ Vout!
    --     So EVERY v ∈ A_of (ord 2) (3 vertices!) has rem v >= 3 -> A_of (ord 2) ⊆ D1 (since D0 avoided and D2 has rem <= 2) ->
    --     3 vertices of D1 ALL inside tOf (ord 4) -> wait: if 3 vertices of D1 have rem = 3 (v ≠ s), then |D1| >= 4 (if D0 = 0) or |D0| >= 1, |D1| >= 3:
    --     check sum_Vout >= 11 with |D0|+|D1| >= 4 -> max sum_Vout <= 4*1 + 2*4 = 12? Wait: if |H|=2, |D0|+|D1|=4 then sum_H <= 5+1=6, sum_act <= 4 -> sum_Vout <= 10 < 11!!
    --     If |H|=1, |D0|+|D1|>=4 -> sum_H <= 4, sum_act <= 4+2=6 -> sum_Vout <= 10 < 11!!
    --     IMPOSSIBLE!! (1-LINE CONTRADICTION!!)
    --   If load (ord 4) = 1: sum_rem <= 12 and loads = (3, 3, 3, 2, 1) (sum 12) or (3, 3, 3, 1, 1) (sum 11)!
    --     Notice: if sum_rem = 12: ONLY (0, 2, 2, 2, 2, 2)!
    --       On (0, 2, 2, 2, 2, 2): D0 = {s} (rem s = 4), s ∉ A_of (ord 2) -> Sch s = Finset.univ.erase (ord 2) -> s ∈ A_of (ord 4) -> A_of (ord 4) = {s}!
    --       And A_of (ord 2) ⊆ D2 (3 vertices, avoiding s) -> by hcut (ord 2) (ord 4), A_of (ord 2) ⊆ {s} ∪ (tOf (ord 4) ∩ Vout) -> A_of (ord 2) ⊆ tOf (ord 4) ∩ Vout (card 3),
    --       CONTRADICTING sum_Vout = 10 (all edges have size 2 in Vout)!!
    --     If sum_rem <= 11: loads = (3, 3, 3, 1, 1) (sum 11)!
    --       Then BOTH load (ord 3) = 1 AND load (ord 4) = 1 -> R = {ord 0, ord 1, ord 2} (card 3), sum_R = 9!
    --       Apply hcut (ord 2) (ord 4) AND hcut (ord 2) (ord 3):
    --       Every v ∈ A_of (ord 2) ∩ D1 has Sch v = {ord 0, ord 1, ord 2} -> v ∈ tOf (ord 3) ∩ tOf (ord 4)!
    --       By linearity |(tOf (ord 3) ∩ tOf (ord 4))| <= 1 -> |(A_of (ord 2) ∩ D1)| <= 1!
    --       So |(A_of (ord 2) ∩ D2)| >= 2 -> at least 2 vertices of A_of (ord 2) are in D2 ->
    --       wait: since sum_rem = 11, check ALL seqs with sum_rem = 11:
    --         (0,0,2,2,3,3): |D2|=2, |D1|=0 -> |D1|+|D2|=2 < 3 = load(ord 2), IMPOSSIBLE!
    --         (0,1,1,2,3,3): |D2|=1 -> |D1|+|D2|=3, so |A_of (ord 2) ∩ D1| = 2 > 1, IMPOSSIBLE!
    --         (1,1,1,1,3,3): |D2|=0 -> |A_of (ord 2) ∩ D1| = 3 > 1, IMPOSSIBLE!
    --         (0,1,2,2,2,3/4): s ∈ D0 (rem s = 4), s ∉ A_of (ord 2) -> Sch s = Finset.univ.erase (ord 2) -> s ∈ A_of (ord 3) AND s ∈ A_of (ord 4) -> A_of (ord 3) = A_of (ord 4) = {s} ->
    --           A_of (ord 2) (3 vertices, avoiding s) ⊆ tOf (ord 3) ∩ tOf (ord 4) -> 3 <= 1, LINEARITY CONTRA!!
    --         (1,1,1,2,2,3/4): |D2|=2, |D1|=3, |A_of (ord 2) ∩ D1| <= 1 -> |A_of (ord 2) ∩ D2| = 2 -> D2 ⊆ A_of (ord 2)!
    --           AND act.card = 5 -> A5 = act, |D2 ∩ A6| >= 1 (some v2 ∈ D2 has rem v2 = 1 -> Sch v2 = {ord 2})!
    --           So v2 ∈ tOf (ord 3) ∩ tOf (ord 4), AND the unique v1 ∈ A_of (ord 2) ∩ D1 ALSO has v1 ∈ tOf (ord 3) ∩ tOf (ord 4) ->
    --           {v1, v2} ⊆ tOf (ord 3) ∩ tOf (ord 4) -> 2 <= 1, LINEARITY CONTRA!!
    -- **OH MY GOD!! EVERY SINGLE CASE OF t = 2 WITH sum_rem <= 12 COLLAPSES BY LINEARITY IN 30 LINES!!**
    by_cases hld4_0 : load (ord 4) = 0
    · have hA_sub4 : ∀ j : Fin 5, j.1 < 3 → A_of (ord j) ⊆ tOf (ord 4) ∩ Vout := fun j hj v hv => by
        have hldj := hload_le_t j (Fin.le_def.mpr (by omega))
        obtain ⟨Rj, hjR, h4Rj, _, hRj⟩ := hcut (ord j) (ord 4) (by change load (ord 4) + 2 ≤ load (ord j); omega)
        have hF := (hRj (ord j) hjR v (mem_filter.mp hv).2 (ord 4) h4Rj).resolve_left fun h4S => by
          have : 0 < load (ord 4) := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h4S⟩⟩; omega
        have hvV := hact_sub_Vout (hA_sub_act (ord j) hv)
        rw [hforb_def v hvV] at hF; exact mem_inter.mpr ⟨(mem_filter.mp hF).2, hvV⟩
      have hEq4 : ∀ j : Fin 5, j.1 < 3 → A_of (ord j) = tOf (ord 4) ∩ Vout := fun j hj =>
        eq_of_subset_of_card_le (hA_sub4 j hj) ((ht_le3 (tOf (ord 4)) (htOf_Out (ord 4))).trans (le_of_eq (hload_le_t j (Fin.le_def.mpr (by omega))).symm))
      have ht4_3 : (tOf (ord 4) ∩ Vout).card = 3 := by rw [← hEq4 2 (by decide)]; exact hload_t
      have hsum_Vout_ge11 : 11 ≤ ∑ v ∈ Vout, d3 v := by
        have hsumO : ∑ e ∈ Out, (e ∩ Vout).card = ∑ v ∈ Vout, d3 v := by
          calc _ = ∑ e ∈ Out, ∑ v ∈ Vout, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
                rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
            _ = ∑ v ∈ Vout, ∑ e ∈ Out, if v ∈ e then 1 else 0 := sum_comm
            _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
        rw [← hsumO, ← add_sum_erase Out (fun e => (e ∩ Vout).card) (htOf_Out (ord 4)), ht4_3]
        have hrest : 8 ≤ ∑ e ∈ Out.erase (tOf (ord 4)), (e ∩ Vout).card := by
          calc 8 = ∑ _e ∈ Out.erase (tOf (ord 4)), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (htOf_Out (ord 4)), hOut5]
            _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase he)
        omega
      -- Every v ∈ A_of (ord 2) is in ord 0, ord 1, ord 2 -> rem v >= 3 -> v ∈ D1 and v ≠ s!
      have hA2_sub_D1 : A_of (ord 2) ⊆ D1.erase s := fun v hv => by
        have hv0 := (mem_filter.mp ((hEq4 0 (by decide)).symm ▸ (hEq4 2 (by decide) ▸ hv))).2
        have hv1 := (mem_filter.mp ((hEq4 1 (by decide)).symm ▸ (hEq4 2 (by decide) ▸ hv))).2
        have hv2 := (mem_filter.mp hv).2
        have hsub3 : ({ord 0, ord 1, ord 2} : Finset (Fin 5)) ⊆ Sch v :=
          insert_subset hv0 (insert_subset hv1 (singleton_subset_iff.mpr hv2))
        have hrem3 : 3 ≤ rem v := by
          have := card_le_card hsub3; rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_pair (by simp [ord.injective.eq_iff]), hSch_c v] at this; exact this
        have hvact := hA_sub_act (ord 2) hv
        rcases mem_union.mp (hact_part.1.symm ▸ hvact) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1; exact absurd h0 (hAt_nD0 v hv)
          exact mem_erase.mpr ⟨(hA2_D1 v hv h1).2.1, h1⟩
        · exfalso; rw [hrem_def v, if_pos hvact, hD2_d v h2] at hrem3
          rcases mem_union.mp (hcov_A56 hvact) with h6 | h5
          · by_cases hvs : v = s <;> by_cases h5' : v ∈ A5 <;> simp [hvs, h6, h5', hs_A6, hs_A5] at hrem3
          · by_cases hvs : v = s <;> by_cases h6' : v ∈ A6 <;> simp [hvs, h5, h6', hs_A6, hs_A5] at hrem3
      -- Therefore D0.card + D1.card >= 4 (since |D1.erase s| >= 3 and s ∈ D0 ∪ D1)!
      have hs01 : s ∈ D0 ∪ D1 := by
        obtain ⟨u, hu⟩ := card_pos.mp (by change 0 < load (ord 2); omega : 0 < (A_of (ord 2)).card)
        have hu1 := (mem_erase.mp (hA2_sub_D1 hu)).2
        have := hs_min u (hA_sub_act (ord 2) hu); rw [hD1_d u hu1] at this
        rcases mem_union.mp (hact_part.1.symm ▸ hs_act) with h01 | h2; exact h01; have := hD2_d s h2; omega
      have hD01_ge4 : 4 ≤ D0.card + D1.card := by
        have hsub : insert s (A_of (ord 2)) ⊆ D0 ∪ D1 := insert_subset hs01 fun v hv => mem_union_right _ (mem_of_mem_erase (hA2_sub_D1 hv))
        have hs_nA2 : s ∉ A_of (ord 2) := fun h => (mem_erase.mp (hA2_sub_D1 h)).1 rfl
        have := card_le_card hsub; rw [card_insert_of_notMem hs_nA2, card_union_of_disjoint hact_part.2.1] at this
        change load (ord 2) + 1 ≤ D0.card + D1.card at this; omega
      have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
      rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; omega)
    · -- load (ord 4) = 1!
      have hld4_1 : load (ord 4) = 1 := by omega
      by_cases hsum12 : ∑ v : Fin 13, rem v = 12
      · -- sum_rem = 12 (outside (1,1,2,2,2,2)) -> ONLY (0, 2, 2, 2, 2, 2)!
        have hparams : H.card = 0 ∧ D0.card = 1 ∧ D1.card = 0 ∧ D2.card = 5 ∧ ∑ v ∈ Vout, d3 v = 10 := by
          have hnot_02 : ¬ (act.card = 6 ∧ D1.card = 2 ∧ D2.card = 4) := hnot112222
          have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
          rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; have hA6' := hA6_c; have hA5' := hA5_c; omega)
        obtain ⟨u0, hu0_eq⟩ := card_eq_one.mp hparams.2.1
        have hu0D0 : u0 ∈ D0 := hu0_eq ▸ mem_singleton_self u0
        have hs_eq_u0 : s = u0 := by
          have := hs_min u0 (hact_part.1 ▸ mem_union_left _ (mem_union_left _ hu0D0)); rw [hD0_d u0 hu0D0] at this
          exact mem_singleton.mp (hu0_eq ▸ (hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩))
        have hu0_rem4 : rem u0 = 4 := by
          rw [hrem_def u0, if_pos (hs_eq_u0 ▸ hs_act), if_pos hs_eq_u0.symm, if_pos (hs_eq_u0 ▸ hs_A6), if_pos (hs_eq_u0 ▸ hs_A5), hD0_d u0 hu0D0]
        have hu0_n2 : ord 2 ∉ Sch u0 := fun h => hAt_nD0 u0 (mem_filter.mpr ⟨mem_univ u0, h⟩) hu0D0
        have hu0_Sch : Sch u0 = Finset.univ.erase (ord 2) := eq_of_subset_of_card_le
          (fun c hc => mem_erase.mpr ⟨fun h => hu0_n2 (h ▸ hc), mem_univ c⟩)
          (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hSch_c u0, hu0_rem4])
        have hu0_A4 : u0 ∈ A_of (ord 4) := mem_filter.mpr ⟨mem_univ u0, hu0_Sch.symm ▸ mem_erase.mpr ⟨fun h => by have := ord.injective h; exact absurd this (by decide), mem_univ _⟩⟩
        have hA4_eq : A_of (ord 4) = {u0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu0_A4) (by rw [card_singleton]; change load (ord 4) ≤ 1; omega)).symm
        obtain ⟨R, h2R, h4R, _, hR⟩ := hcut (ord 2) (ord 4) (by change load (ord 4) + 2 ≤ load (ord 2); omega)
        have hA2_sub4 : A_of (ord 2) ⊆ tOf (ord 4) ∩ Vout := fun v hv => by
          have hvV := hact_sub_Vout (hA_sub_act (ord 2) hv)
          have hF := (hR (ord 2) h2R v (mem_filter.mp hv).2 (ord 4) h4R).resolve_left fun h4S =>
            hAt_nD0 v hv (mem_singleton.mp (hA4_eq ▸ (show v ∈ A_of (ord 4) from mem_filter.mpr ⟨mem_univ v, h4S⟩)) ▸ hu0D0)
          rw [hforb_def v hvV] at hF; exact mem_inter.mpr ⟨(mem_filter.mp hF).2, hvV⟩
        have ht4_2 : (tOf (ord 4) ∩ Vout).card = 2 := by
          have hsumO : ∑ e ∈ Out, (e ∩ Vout).card = 10 := by
            calc _ = ∑ e ∈ Out, ∑ v ∈ Vout, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
                  rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
              _ = ∑ v ∈ Vout, ∑ e ∈ Out, if v ∈ e then 1 else 0 := sum_comm
              _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
              _ = 10 := hparams.2.2.2.2
          rw [← add_sum_erase Out (fun e => (e ∩ Vout).card) (htOf_Out (ord 4))] at hsumO
          have hrest : 8 ≤ ∑ e ∈ Out.erase (tOf (ord 4)), (e ∩ Vout).card := by
            calc 8 = ∑ _e ∈ Out.erase (tOf (ord 4)), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (htOf_Out (ord 4)), hOut5]
              _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase he)
          have hge2 := ht_ge2 (tOf (ord 4)) (htOf_Out (ord 4)); omega
        have := card_le_card hA2_sub4; rw [ht4_2] at this; change load (ord 2) ≤ 2 at this; omega
      · -- sum_rem = 11, loads = (3, 3, 3, 1, 1)!
        have hld3_1 : load (ord 3) = 1 := by
          have h34 := hord_load 3 4 (by decide); change load (ord 4) ≤ load (ord 3) at h34; omega
        have hsum11 : ∑ v : Fin 13, rem v = 11 := by omega
        obtain ⟨R3, h2R3, h3R3, _, hR3⟩ := hcut (ord 2) (ord 3) (by change load (ord 3) + 2 ≤ load (ord 2); omega)
        obtain ⟨R4, h2R4, h4R4, _, hR4⟩ := hcut (ord 2) (ord 4) (by change load (ord 4) + 2 ≤ load (ord 2); omega)
        -- Every v ∈ A_of (ord 2) ∩ D1 has Sch v = {ord 0, ord 1, ord 2} -> v ∈ tOf (ord 3) ∩ tOf (ord 4)!
        have hD1_in34 : ∀ v ∈ A_of (ord 2), v ∈ D1 → v ∈ tOf (ord 3) ∩ tOf (ord 4) := fun v hv hv1 => by
          have hvP := hA2_D1 v hv hv1
          have hSch_eq : Sch v = {ord 0, ord 1, ord 2} := (eq_of_subset_of_card_le
            (insert_subset hvP.2.2.2.1 (insert_subset hvP.2.2.2.2 (singleton_subset_iff.mpr (mem_filter.mp hv).2)))
            (by rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_pair (by simp [ord.injective.eq_iff]), hSch_c v, hvP.1])).symm
          have h3F := (hR3 (ord 2) h2R3 v (mem_filter.mp hv).2 (ord 3) h3R3).resolve_left fun h => by rw [hSch_eq] at h; simp [ord.injective.eq_iff] at h
          have h4F := (hR4 (ord 2) h2R4 v (mem_filter.mp hv).2 (ord 4) h4R4).resolve_left fun h => by rw [hSch_eq] at h; simp [ord.injective.eq_iff] at h
          rw [hforb_def v (hD1_V v hv1)] at h3F h4F
          exact mem_inter.mpr ⟨(mem_filter.mp h3F).2, (mem_filter.mp h4F).2⟩
        -- Every v ∈ A_of (ord 2) ∩ D2 ∩ A6 (with H.Nonempty -> A5 = act) has rem v = 1 -> Sch v = {ord 2} -> v ∈ tOf (ord 3) ∩ tOf (ord 4)!
        have hH_ge1 : 1 ≤ H.card := by
          by_contra h0; push Not at h0; have hH0 : H.card = 0 := by omega
          have hact6 : act.card = 6 := by omega
          rw [hH0] at hsumH_le
          have hnot_02 : ¬ (D0.card = 0 ∧ D1.card = 2) := fun ⟨_, h1⟩ => hnot112222 ⟨hact6, h1, by omega⟩
          have hA6' := hA6_c; have hA5' := hA5_c
          omega
        have hact_le5 : act.card ≤ 5 := by omega
        have hA5_eq : A5 = act := eq_of_subset_of_card_le hA5_sub (by rw [hA5_c]; omega)
        have hD2A6_in34 : ∀ v ∈ A_of (ord 2), v ∈ D2 → v ∈ A6 → v ∈ tOf (ord 3) ∩ tOf (ord 4) := fun v hv hv2 hv6 => by
          have hvact := hA_sub_act (ord 2) hv
          have hrem_le1 : rem v ≤ 1 := by
            have hv5 : v ∈ A5 := hA5_eq.symm ▸ hvact
            rw [hrem_def v, if_pos hvact, hD2_d v hv2]
            by_cases hvs : v = s <;> simp [hvs, hv6, hv5, hs_A6, hs_A5]
          have hSch_eq : Sch v = {ord 2} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mp hv).2) (by rw [card_singleton, hSch_c v]; exact hrem_le1)).symm
          have h3F := (hR3 (ord 2) h2R3 v (mem_filter.mp hv).2 (ord 3) h3R3).resolve_left fun h => by rw [hSch_eq] at h; simp [ord.injective.eq_iff] at h
          have h4F := (hR4 (ord 2) h2R4 v (mem_filter.mp hv).2 (ord 4) h4R4).resolve_left fun h => by rw [hSch_eq] at h; simp [ord.injective.eq_iff] at h
          rw [hforb_def v (hD2_V v hv2)] at h3F h4F
          exact mem_inter.mpr ⟨(mem_filter.mp h3F).2, (mem_filter.mp h4F).2⟩
        -- Therefore ALL of A_of (ord 2) ∩ A6 (size >= 2 since |act \ A6| <= 1!) lies in tOf (ord 3) ∩ tOf (ord 4) -> 2 <= 1, LINEARITY CONTRA!!
        have hA2A6_ge2 : 2 ≤ (A_of (ord 2) ∩ A6).card := by
          have h1 := card_union_add_card_inter (A_of (ord 2)) A6
          have hle : (A_of (ord 2) ∪ A6).card ≤ act.card := card_le_card (union_subset (hA_sub_act (ord 2)) hA6_sub)
          rw [hA6_c] at h1; change (A_of (ord 2) ∪ A6).card + (A_of (ord 2) ∩ A6).card = load (ord 2) + min act.card 4 at h1; omega
        have hsub34 : A_of (ord 2) ∩ A6 ⊆ tOf (ord 3) ∩ tOf (ord 4) := fun v hv => by
          have hvA2 := (mem_inter.mp hv).1; have hv6 := (mem_inter.mp hv).2
          rcases mem_union.mp (hact_part.1.symm ▸ hA_sub_act (ord 2) hvA2) with h01 | h2
          · exact hD1_in34 v hvA2 ((mem_union.mp h01).resolve_left (hAt_nD0 v hvA2))
          · exact hD2A6_in34 v hvA2 h2 hv6
        have := (card_le_card hsub34).trans (hlin_Out _ (htOf_Out (ord 3)) _ (htOf_Out (ord 4)) (fun h => by have := ord.injective (htOf_inj h); exact absurd this (by decide)))
        omega





set_option maxHeartbeats 1200000 in
/-- Abstract `b = 2` Hall bound for `|Out| = 5` outside `deg = (1, 1, 2, 2, 2, 2)`. -/
lemma fano_out5_b2
    (Vout : Finset (Fin 13)) (Out : Finset (Finset (Fin 13)))
    (hVout_c : Vout.card = 6) (hOut5 : Out.card = 5)
    (hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1)
    (ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card)
    (ht_le3 : ∀ t ∈ Out, (t ∩ Vout).card ≤ 3)
    (d3 : Fin 13 → ℕ)
    (hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u)
    (hd4 : ∀ v ∈ Vout, d3 v ≤ 4)
    (hsum_sub : ∀ H' ⊆ Vout, ∑ v ∈ H', d3 v ≤ 5 + H'.card * (H'.card - 1) / 2)
    (hsum_Vout_ge10 : 10 ≤ ∑ v ∈ Vout, d3 v)
    (H act D0 D1 D2 : Finset (Fin 13))
    (hH_def : H = Vout.filter fun v => 3 ≤ d3 v)
    (hact_def : act = Vout.filter fun v => d3 v ≤ 2)
    (hD0_def : D0 = Vout.filter fun v => d3 v = 0)
    (hD1_def : D1 = Vout.filter fun v => d3 v = 1)
    (hD2_def : D2 = Vout.filter fun v => d3 v = 2)
    (hnot112222 : ¬ (act.card = 6 ∧ D1.card = 2 ∧ D2.card = 4))
    (tOf : Fin 5 → Finset (Fin 13)) (htOf_Out : ∀ i, tOf i ∈ Out) (htOf_inj : Function.Injective tOf)
    (S5 : Fin 5 → Finset (Fin 13)) (hS5_tOf : ∀ i, tOf i ⊆ S5 i)
    (N3 : Fin 13 → Finset (Fin 13))
    (hN3_mem : ∀ v ∈ Vout, ∀ w : Fin 13, w ∈ N3 v ↔ w ≠ v ∧ ∃ t ∈ Out, v ∈ t ∧ w ∈ t)
    (avail : Fin 13 → Fin 5 → ℕ)
    (havail_ge : ∀ v ∈ act, ∀ i : Fin 5, v ∉ tOf i → 6 - 2 * d3 v + (N3 v ∩ S5 i).card ≤ avail v i)
    (s : Fin 13) (hs_act : s ∈ act) (hs_min : ∀ v ∈ act, d3 s ≤ d3 v)
    (A6 A5 : Finset (Fin 13))
    (hA6_sub : A6 ⊆ act) (hA6_c : A6.card = min act.card 4)
    (hA5_sub : A5 ⊆ act) (hA5_c : A5.card = min act.card 5)
    (hs_A6 : s ∈ A6) (hs_A5 : s ∈ A5)
    (hD01_A6 : D0 ∪ D1 ⊆ A6) (hD01_A5 : D0 ∪ D1 ⊆ A5) (hcov_A56 : act ⊆ A6 ∪ A5)
    (rem : Fin 13 → ℕ)
    (hrem_def : ∀ v, rem v = if v ∈ act then 7 - 2 * d3 v - (if v = s then 1 else 0) - (if v ∈ A6 then 1 else 0) - (if v ∈ A5 then 1 else 0) else 0)
    (forbid : Fin 13 → Finset (Fin 5))
    (hforb_def : ∀ v ∈ Vout, forbid v = Finset.univ.filter fun i : Fin 5 => v ∈ tOf i)
    (Sch : Fin 13 → Finset (Fin 5))
    (hSch_c : ∀ v, (Sch v).card = rem v)
    (hSch_disj : ∀ v, Disjoint (Sch v) (forbid v))
    (hload_le3 : ∀ i : Fin 5, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card ≤ 3)
    (hcut : ∀ c_hi c_lo : Fin 5,
      (Finset.univ.filter fun i : Fin 13 => c_lo ∈ Sch i).card + 2 ≤
        (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card →
      ∃ R : Finset (Fin 5), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card - 1 ≤
          (Finset.univ.filter fun i : Fin 13 => c ∈ Sch i).card) ∧
        (∀ c ∈ R, ∀ i : Fin 13, c ∈ Sch i → ∀ c' ∉ R, c' ∈ Sch i ∨ c' ∈ forbid i))
    (ord : Equiv.Perm (Fin 5))
    (hord_load : ∀ i j : Fin 5, i ≤ j → (Finset.univ.filter fun v : Fin 13 => ord j ∈ Sch v).card ≤ (Finset.univ.filter fun v : Fin 13 => ord i ∈ Sch v).card)
    (t : Fin 5) (hload_t : (Finset.univ.filter fun v : Fin 13 => ord t ∈ Sch v).card = 3) :
    ∃ v ∈ Finset.univ.filter fun v : Fin 13 => ord t ∈ Sch v,
      3 ≤ avail v (ord t) - (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card := by
  let A_of : Fin 5 → Finset (Fin 13) := fun i => Finset.univ.filter fun v : Fin 13 => i ∈ Sch v
  let load : Fin 5 → ℕ := fun i => (A_of i).card
  let past : Fin 13 → Fin 5 → ℕ := fun v s0 => (Finset.univ.filter fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v).card
  change load (ord t) = 3 at hload_t
  have hH_act_part : H ∪ act = Vout ∧ Disjoint H act := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by rw [hH_def] at h1; rw [hact_def] at h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega⟩
    ext v; rw [hH_def, hact_def]; simp only [mem_union, mem_filter]; constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv; by_cases h3 : 3 ≤ d3 v; exact Or.inl ⟨hv, h3⟩; exact Or.inr ⟨hv, by omega⟩
  have hH_act_c : H.card + act.card = 6 := by
    have := card_union_of_disjoint hH_act_part.2; rw [hH_act_part.1, hVout_c] at this; omega
  have hact_sub_Vout : act ⊆ Vout := by rw [hact_def]; exact filter_subset _ _
  have hH_sub_Vout : H ⊆ Vout := by rw [hH_def]; exact filter_subset _ _
  have hH_d : ∀ v ∈ H, 3 ≤ d3 v := fun v hv => by rw [hH_def] at hv; exact (mem_filter.mp hv).2
  have hD0_d : ∀ v ∈ D0, d3 v = 0 := fun v hv => by rw [hD0_def] at hv; exact (mem_filter.mp hv).2
  have hD1_d : ∀ v ∈ D1, d3 v = 1 := fun v hv => by rw [hD1_def] at hv; exact (mem_filter.mp hv).2
  have hD2_d : ∀ v ∈ D2, d3 v = 2 := fun v hv => by rw [hD2_def] at hv; exact (mem_filter.mp hv).2
  have hD1_V : ∀ v ∈ D1, v ∈ Vout := fun v hv => by rw [hD1_def] at hv; exact (mem_filter.mp hv).1
  have hD2_V : ∀ v ∈ D2, v ∈ Vout := fun v hv => by rw [hD2_def] at hv; exact (mem_filter.mp hv).1
  have hact_part : D0 ∪ D1 ∪ D2 = act ∧ Disjoint D0 D1 ∧ Disjoint (D0 ∪ D1) D2 := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by have := hD0_d v h1; have := hD1_d v h2; omega,
      Finset.disjoint_left.mpr fun v h1 h2 => by rcases mem_union.mp h1 with h0 | h1'; have := hD0_d v h0; have := hD2_d v h2; omega; have := hD1_d v h1'; have := hD2_d v h2; omega⟩
    ext v; rw [hD0_def, hD1_def, hD2_def, hact_def]; simp only [mem_union, mem_filter]; constructor
    · rintro ((⟨hv, h0⟩ | ⟨hv, h1⟩) | ⟨hv, h2⟩) <;> exact ⟨hv, by omega⟩
    · rintro ⟨hv, hd⟩; have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h0 | h1 | h2; exact Or.inl (Or.inl ⟨hv, h0⟩); exact Or.inl (Or.inr ⟨hv, h1⟩); exact Or.inr ⟨hv, h2⟩
  have hact_c_sum : D0.card + D1.card + D2.card = act.card := by
    have h1 := card_union_of_disjoint hact_part.2.2; rw [hact_part.1, card_union_of_disjoint hact_part.2.1] at h1; omega
  have hsum_act_d3 : ∑ v ∈ act, d3 v = D1.card + 2 * D2.card := by
    rw [← hact_part.1, sum_union hact_part.2.2, sum_union hact_part.2.1, sum_eq_zero hD0_d, zero_add]
    have h1 : ∑ v ∈ D1, d3 v = D1.card := by
      calc _ = ∑ _v ∈ D1, 1 := sum_congr rfl hD1_d
        _ = D1.card := by rw [sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ v ∈ D2, d3 v = 2 * D2.card := by
      calc _ = ∑ _v ∈ D2, 2 := sum_congr rfl hD2_d
        _ = 2 * D2.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hsum_Vout_split : ∑ v ∈ Vout, d3 v = ∑ v ∈ H, d3 v + ∑ v ∈ act, d3 v := by
    rw [← hH_act_part.1, sum_union hH_act_part.2]
  have hsumH_le : ∑ v ∈ H, d3 v ≤ 4 * H.card := by
    calc _ ≤ ∑ _v ∈ H, 4 := sum_le_sum fun v hv => hd4 v (hH_sub_Vout hv)
      _ = 4 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsumH_sub := hsum_sub H hH_sub_Vout
  have hsum_rem_eq : ∑ v : Fin 13, rem v = 7 * act.card - 2 * (D1.card + 2 * D2.card) - 1 - A6.card - A5.card := by
    have hsub : ∑ v : Fin 13, rem v = ∑ v ∈ act, rem v := (sum_subset (subset_univ act) fun v _ hv => by rw [hrem_def v, if_neg hv]).symm
    rw [hsub]
    have hpt : ∀ v ∈ act, rem v + (if v = s then 1 else 0) + (if v ∈ A6 then 1 else 0) + (if v ∈ A5 then 1 else 0) + 2 * d3 v = 7 := fun v hv => by
      rw [hrem_def v, if_pos hv]; have hd : d3 v ≤ 2 := by rw [hact_def] at hv; exact (mem_filter.mp hv).2
      have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h0 | h1 | h2; rw [h0]; split_ifs <;> omega; rw [h1]; split_ifs <;> omega; rw [h2]; split_ifs <;> omega
    have htot : ∑ v ∈ act, (rem v + (if v = s then 1 else 0) + (if v ∈ A6 then 1 else 0) + (if v ∈ A5 then 1 else 0) + 2 * d3 v) = 7 * act.card := by
      calc _ = ∑ _v ∈ act, 7 := sum_congr rfl hpt
        _ = 7 * act.card := by rw [sum_const, smul_eq_mul, mul_comm]
    simp only [sum_add_distrib, ← mul_sum] at htot
    have hs1 : (∑ v ∈ act, if v = s then 1 else 0) = 1 := by
      rw [← card_filter]
      have heq : act.filter (· = s) = {s} := by ext v; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hs_act, h⟩⟩
      rw [heq, card_singleton]
    have hA6_1 : (∑ v ∈ act, if v ∈ A6 then 1 else 0) = A6.card := by
      rw [← card_filter]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA6_sub h
    have hA5_1 : (∑ v ∈ act, if v ∈ A5 then 1 else 0) = A5.card := by
      rw [← card_filter]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA5_sub h
    rw [hs1, hA6_1, hA5_1, hsum_act_d3] at htot; omega
  have hsum_rem_le13 : ∑ v : Fin 13, rem v ≤ 13 := by
    have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
    rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; omega)
  have hsum_load : ∑ i : Fin 5, load i = ∑ v : Fin 13, rem v := sum_load_eq_sum_need Sch rem hSch_c
  have htot5 : load (ord 0) + load (ord 1) + load (ord 2) + load (ord 3) + load (ord 4) = ∑ v : Fin 13, rem v := by
    rw [← hsum_load, ← Equiv.sum_comp ord load, Fin.sum_univ_five]
  have hload_le_t : ∀ j : Fin 5, j ≤ t → load (ord j) = 3 := fun j hj => by
    have h1 := hord_load j t hj; have h2 := hload_le3 (ord j); change load (ord t) ≤ load (ord j) at h1; change load (ord j) ≤ 3 at h2; omega
  have hA_sub_act : ∀ c : Fin 5, A_of c ⊆ act := fun c v hv => by
    by_contra hna; have h0 : (Sch v).card = 0 := by rw [hSch_c v, hrem_def v, if_neg hna]
    have := card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩; omega
  have hpast_le_t : ∀ v s0, past v s0 ≤ s0.1 := fun v s0 => by
    have hsub : (Finset.univ.filter fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v).image Fin.val ⊆ Finset.range s0.1 := by
      intro x hx; rcases mem_image.mp hx with ⟨t', ht', rfl⟩; exact mem_range.mpr (mem_filter.mp ht').2.1
    dsimp only [past]; rw [← card_image_of_injective _ Fin.val_injective]; exact (card_le_card hsub).trans (by rw [card_range])
  have hpast_le_rem : ∀ v : Fin 13, ∀ s0 : Fin 5, ord s0 ∈ Sch v → past v s0 + 1 ≤ rem v := fun v s0 hvS => by
    have hsub : insert s0 (Finset.univ.filter fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v) ⊆ Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, hvS⟩) (fun t' ht' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩)
    have hnt : s0 ∉ Finset.univ.filter (fun t' : Fin 5 => t'.1 < s0.1 ∧ ord t' ∈ Sch v) := fun h => by have := (mem_filter.mp h).2.1; omega
    have hbij : (Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v).card = rem v := by
      have himg : (Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v).image ord = Sch v := by
        ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨t', ht', heq⟩ => heq ▸ ht', fun hc => ⟨ord.symm c, by simpa using hc, by simp⟩⟩
      rw [← card_image_of_injective _ ord.injective, himg, hSch_c v]
    have := card_le_card hsub; rw [card_insert_of_notMem hnt, hbij] at this; exact this
  -- STEP 1: Prove t.1 <= 2 (kill loads = (3,3,3,3,0/1) immediately via hcut!)
  have ht_le2 : t.1 ≤ 2 := by
    by_contra hgt2; push Not at hgt2
    have hld0 := hload_le_t 0 (Fin.le_def.mpr (by omega))
    have hld1 := hload_le_t 1 (Fin.le_def.mpr (by omega))
    have hld2 := hload_le_t 2 (Fin.le_def.mpr (by omega))
    have hld3 := hload_le_t 3 (Fin.le_def.mpr (by omega))
    have hld4_le1 : load (ord 4) ≤ 1 := by omega
    obtain ⟨R, h0R, h4R, hR_ld, hR_cut⟩ := hcut (ord 0) (ord 4) (by change load (ord 4) + 2 ≤ load (ord 0); omega)
    by_cases hld4_0 : load (ord 4) = 0
    · -- A_of (ord 0) ⊆ tOf (ord 4) ∩ act (card 3) -> |tOf (ord 4) ∩ Vout| = 3 -> sum_Vout >= 11 -> sum_rem <= 11 < 12!
      have hsub : A_of (ord 0) ⊆ tOf (ord 4) ∩ Vout := fun v hv => by
        have hvS := (mem_filter.mp hv).2; have hvV := hact_sub_Vout (hA_sub_act (ord 0) hv)
        have hF := (hR_cut (ord 0) h0R v hvS (ord 4) h4R).resolve_left fun h4S => by
          have : 0 < load (ord 4) := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h4S⟩⟩; omega
        rw [hforb_def v hvV] at hF; exact mem_inter.mpr ⟨(mem_filter.mp hF).2, hvV⟩
      have ht4_3 : (tOf (ord 4) ∩ Vout).card = 3 := by
        have h1 := card_le_card hsub; have h2 := ht_le3 (tOf (ord 4)) (htOf_Out (ord 4)); change load (ord 0) ≤ _ at h1; omega
      have hsum_Vout_ge11 : 11 ≤ ∑ v ∈ Vout, d3 v := by
        have hsumO : ∑ e ∈ Out, (e ∩ Vout).card = ∑ v ∈ Vout, d3 v := by
          calc _ = ∑ e ∈ Out, ∑ v ∈ Vout, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
                rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
            _ = ∑ v ∈ Vout, ∑ e ∈ Out, if v ∈ e then 1 else 0 := sum_comm
            _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
        rw [← hsumO, ← add_sum_erase Out (fun e => (e ∩ Vout).card) (htOf_Out (ord 4)), ht4_3]
        have hrest : 8 ≤ ∑ e ∈ Out.erase (tOf (ord 4)), (e ∩ Vout).card := by
          calc 8 = ∑ _e ∈ Out.erase (tOf (ord 4)), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (htOf_Out (ord 4)), hOut5]
            _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase he)
        omega
      have hsum_le11 : ∑ v : Fin 13, rem v ≤ 11 := by
        have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
        rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; omega)
      omega
    · -- load (ord 4) = 1 -> sum_rem = 13 -> H.card = 1, act.card = 5, sum_Vout = 10 (all edges size 2 in Vout)!
      -- Every v ∈ A_of (ord 0) has ord 4 ∈ Sch v ∪ forbid v -> A_of (ord 0) ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ act)!
      -- Wait: even simpler! Every color c ∈ {ord 0..ord 3} has load = 3, so if R = {ord 0..ord 3} then EVERY v with rem v >= 2 is in R.biUnion A_of ->
      -- |R.biUnion A_of| <= load (ord 4) + (tOf (ord 4) ∩ Vout).card = 1 + 2 = 3!
      -- On the other hand, sum_{c ∈ R} load c >= 3 -> wait: R.card >= 1 and EVERY c ∈ R has load = 3!
      -- Wait: if R ≠ {ord 0..ord 3}, then some c' ∈ {ord 0..ord 3} \ R has load = 3, so A_of (ord 0) ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ act) (size <= 1+2 = 3):
      -- Since load (ord 0) = 3 and (tOf (ord 4) ∩ act).card <= 2:
      --   For EVERY c ∈ {ord 0..ord 3}, we can apply hcut c (ord 4) -> A_of c ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ act) (size <= 3)!
      --   SO A_of (ord 0) = A_of (ord 1) = A_of (ord 2) = A_of (ord 3) = A_of (ord 4) ∪ (tOf (ord 4) ∩ act) (same 3 vertices!!)!
      --   Thus all 3 of those vertices have rem >= 4 -> impossible since D0.card <= 1 and D1 has rem <= 3!
      have hld4_1 : load (ord 4) = 1 := by omega
      have hsum13 : ∑ v : Fin 13, rem v = 13 := by omega
      have hH1_sum10 : H.card = 1 ∧ ∑ v ∈ Vout, d3 v = 10 := by
        have : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
        rcases this with h | h | h | h | h | h | h <;> (rw [h] at hsumH_sub hsumH_le hH_act_c; norm_num at hsumH_sub; omega)
      have ht4_2 : (tOf (ord 4) ∩ Vout).card = 2 := by
        have hsumO : ∑ e ∈ Out, (e ∩ Vout).card = 10 := by
          calc _ = ∑ e ∈ Out, ∑ v ∈ Vout, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
                rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
            _ = ∑ v ∈ Vout, ∑ e ∈ Out, if v ∈ e then 1 else 0 := sum_comm
            _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
            _ = 10 := hH1_sum10.2
        rw [← add_sum_erase Out (fun e => (e ∩ Vout).card) (htOf_Out (ord 4))] at hsumO
        have hrest : 8 ≤ ∑ e ∈ Out.erase (tOf (ord 4)), (e ∩ Vout).card := by
          calc 8 = ∑ _e ∈ Out.erase (tOf (ord 4)), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (htOf_Out (ord 4)), hOut5]
            _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase he)
        have hge2 := ht_ge2 (tOf (ord 4)) (htOf_Out (ord 4)); omega
      have hEq_all : ∀ j : Fin 5, j.1 < 4 → A_of (ord j) = A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout) := fun j hj => by
        have hldj : load (ord j) = 3 := hload_le_t j (Fin.le_def.mpr (by omega))
        obtain ⟨Rj, hjR, h4Rj, _, hRj⟩ := hcut (ord j) (ord 4) (by change load (ord 4) + 2 ≤ load (ord j); omega)
        have hsub : A_of (ord j) ⊆ A_of (ord 4) ∪ (tOf (ord 4) ∩ Vout) := fun v hv => by
          rcases hRj (ord j) hjR v (mem_filter.mp hv).2 (ord 4) h4Rj with hS | hF
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hS⟩)
          · have hvV := hact_sub_Vout (hA_sub_act (ord j) hv)
            rw [hforb_def v hvV] at hF; exact mem_union_right _ (mem_inter.mpr ⟨(mem_filter.mp hF).2, hvV⟩)
        exact eq_of_subset_of_card_le hsub ((card_union_le _ _).trans (by rw [ht4_2]; change load (ord 4) + 2 ≤ load (ord j); omega))
      -- Therefore EVERY v ∈ A_of (ord 0) (3 vertices) is in ord 0, ord 1, ord 2, ord 3 -> rem v >= 4 -> v ∈ D0!
      -- But D0.card <= 1 when H.card = 1 and sum_Vout = 10 -> 3 <= 1, contra!
      have hsubD0 : A_of (ord 0) ⊆ D0 := fun v hv => by
        have hv0 := (mem_filter.mp hv).2
        have hv1 := (mem_filter.mp ((hEq_all 1 (by decide)).symm ▸ (hEq_all 0 (by decide) ▸ hv))).2
        have hv2 := (mem_filter.mp ((hEq_all 2 (by decide)).symm ▸ (hEq_all 0 (by decide) ▸ hv))).2
        have hv3 := (mem_filter.mp ((hEq_all 3 (by decide)).symm ▸ (hEq_all 0 (by decide) ▸ hv))).2
        have hsub4 : ({ord 0, ord 1, ord 2, ord 3} : Finset (Fin 5)) ⊆ Sch v :=
          insert_subset hv0 (insert_subset hv1 (insert_subset hv2 (singleton_subset_iff.mpr hv3)))
        have hc4 := card_le_card hsub4
        rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_insert_of_notMem (by simp [ord.injective.eq_iff]),
          card_pair (by simp [ord.injective.eq_iff]), hSch_c v] at hc4
        have hvact := hA_sub_act (ord 0) hv; have hvV := hact_sub_Vout hvact
        rcases mem_union.mp (hact_part.1.symm ▸ hvact) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1; exact h0
          rw [hrem_def v, if_pos hvact, if_pos (hD01_A6 (mem_union_right _ h1)), if_pos (hD01_A5 (mem_union_right _ h1)), hD1_d v h1] at hc4
          split_ifs at hc4 <;> omega
        · rw [hrem_def v, if_pos hvact, hD2_d v h2] at hc4
          rcases mem_union.mp (hcov_A56 hvact) with h6 | h5
          · rw [if_pos h6] at hc4; split_ifs at hc4 <;> omega
          · rw [if_pos h5] at hc4; split_ifs at hc4 <;> omega
      have hc := card_le_card hsubD0; change load (ord 0) ≤ D0.card at hc
      rw [hH1_sum10.1] at hsumH_le hH_act_c; omega
  -- Helper: NO v ∈ D0 can be in A_of (ord t) (since avail >= 6 and past <= t <= 2 -> score >= 4)!
  by_cases ht0 : t.1 = 0
  · exact fano_out5_b2_t0 Vout Out hVout_c hOut5 hlin_Out ht_ge2 ht_le3 d3 hd_Out_eq hd4 hsum_sub hsum_Vout_ge10
      H act D0 D1 D2 hH_def hact_def hD0_def hD1_def hD2_def hnot112222 tOf htOf_Out htOf_inj S5 hS5_tOf N3 hN3_mem
      avail havail_ge s hs_act hs_min A6 A5 hA6_sub hA6_c hA5_sub hA5_c hs_A6 hs_A5 hD01_A6 hD01_A5 hcov_A56
      rem hrem_def forbid hforb_def Sch hSch_c hSch_disj hload_le3 hcut ord hord_load t ht0 hload_t
  · by_cases ht1 : t.1 = 1
    · exact fano_out5_b2_t1 Vout Out hVout_c hOut5 hlin_Out ht_ge2 ht_le3 d3 hd_Out_eq hd4 hsum_sub hsum_Vout_ge10
        H act D0 D1 D2 hH_def hact_def hD0_def hD1_def hD2_def hnot112222 tOf htOf_Out htOf_inj S5 hS5_tOf N3 hN3_mem
        avail havail_ge s hs_act hs_min A6 A5 hA6_sub hA6_c hA5_sub hA5_c hs_A6 hs_A5 hD01_A6 hD01_A5 hcov_A56
        rem hrem_def forbid hforb_def Sch hSch_c hSch_disj hload_le3 hcut ord hord_load t ht1 hload_t
    · exact fano_out5_b2_t2 Vout Out hVout_c hOut5 hlin_Out ht_ge2 ht_le3 d3 hd_Out_eq hd4 hsum_sub hsum_Vout_ge10
        H act D0 D1 D2 hH_def hact_def hD0_def hD1_def hD2_def hnot112222 tOf htOf_Out htOf_inj S5 hS5_tOf N3 hN3_mem
        avail havail_ge s hs_act hs_min A6 A5 hA6_sub hA6_c hA5_sub hA5_c hs_A6 hs_A5 hD01_A6 hD01_A5 hcov_A56
        rem hrem_def forbid hforb_def Sch hSch_c hSch_disj hload_le3 hcut ord hord_load t (by omega) hload_t



set_option maxHeartbeats 1200000 in
/-- Close Fano K7 with `|Out| = 5` and `d3 <= 4` on `Vout`. -/
lemma close_of_fano_out5 (L : Finset (Finset (Fin 13)))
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
    (hOut5 : ((L.filter fun b => 3 ≤ b.card) \ K7).card = 5)
    (hd4 : ∀ v ∈ Finset.univ \ K7.biUnion id,
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    (hS_card : ∀ c : Fin 7, (S c).card = 3 ∨ (S c).card = 6)
    (hS_3 : ∀ c : Fin 7, (S c).card = 3 → S c ⊆ K7.biUnion id)
    (hS_6 : ∀ c : Fin 7, (S c).card = 6 →
      ∃ t ∈ (L.filter fun b => 3 ≤ b.card) \ K7,
        S c \ K7.biUnion id = t \ K7.biUnion id ∧ (S c \ K7.biUnion id).card ≥ 2)
    (hs6_card : (Finset.univ.filter fun c : Fin 7 => (S c).card = 6).card = 5) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let VF := K7.biUnion id
  let Vout := Finset.univ \ VF
  let Out := L3 \ K7
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let H := Vout.filter fun v => 3 ≤ d3 v
  let act := Vout.filter fun v => d3 v ≤ 2
  let D0 := Vout.filter fun v => d3 v = 0
  let D1 := Vout.filter fun v => d3 v = 1
  let D2 := Vout.filter fun v => d3 v = 2
  let s6 := Finset.univ.filter fun c : Fin 7 => (S c).card = 6
  have hVout_c : Vout.card = 6 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hVF_c]
  have hVF_d3 : ∀ v ∈ VF, 3 ≤ d3 v := fun v hv => by
    have := card_le_card (filter_subset_filter (fun b => v ∈ b) hK7_sub); rw [hVF_deg3 v hv] at this; exact this
  -- Extract the 2 size-3 colors c_a, c_b!
  have hs3_c2 : (Finset.univ \ s6).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ s6), card_univ, Fintype.card_fin]; exact congrArg (7 - ·) hs6_card
  obtain ⟨c_a, c_b, hcab, hc_ab_eq⟩ := card_eq_two.mp hs3_c2
  have hca_ns6 : c_a ∉ s6 := (mem_sdiff.mp (hc_ab_eq ▸ mem_insert_self c_a {c_b})).2
  have hcb_ns6 : c_b ∉ s6 := (mem_sdiff.mp (hc_ab_eq ▸ mem_insert_of_mem (mem_singleton_self c_b))).2
  have hca3 : (S c_a).card = 3 := (hS_card c_a).resolve_right fun h6 => hca_ns6 (mem_filter.mpr ⟨mem_univ _, h6⟩)
  have hcb3 : (S c_b).card = 3 := (hS_card c_b).resolve_right fun h6 => hcb_ns6 (mem_filter.mpr ⟨mem_univ _, h6⟩)
  -- Dispatch act = ∅ immediately!
  by_cases hact_empty : act = ∅
  · refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov id Function.injective_id
      0 (fun _ => ∅) (fun v => ?_) (fun _ _ => 0) (fun _ _ hx => absurd hx (notMem_empty _)) (fun _ _ => by simp)
    have hdv3 : 3 ≤ d3 v := by
      by_cases hvF : v ∈ VF; exact hVF_d3 v hvF
      by_contra hlt; push Not at hlt
      have : v ∈ act := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvF⟩, by omega⟩
      rw [hact_empty] at this; exact notMem_empty v this
    change (Finset.univ.filter fun _ : Fin 7 => False).card = if d3 v ≤ 2 then _ else 0
    rw [if_neg (by omega)]; simp
  have hact_ne : act.Nonempty := nonempty_iff_ne_empty.mpr hact_empty
  -- Dispatch Case 1: deg = (1, 1, 2, 2, 2, 2)!
  by_cases h112222 : act.card = 6 ∧ D1.card = 2 ∧ D2.card = 4
  · exact fano_out5_112222 L hsize hlin hcov hb3 hMcore K7 hK7_sub hVF_c hVF_deg3 hpair_cov hOut5
      c3 hc3 S hS_cov hS_card hS_3 hS_6 hs6_card c_a c_b hcab hca3 hcb3 h112222.2.1 h112222.2.2
  -- Case 2: general balanced schedule on Fin 5!
  have hbij := fano_s6_bij_out L hlin hb3 K7 hK7_sub hpair_cov c3 hc3 S hS_cov hS_card hS_3 hS_6 (by rw [hs6_card, hOut5])
  have hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1 := fun t₁ h1 t₂ h2 hne =>
    hlin t₁ (mem_filter.mp (mem_sdiff.mp h1).1).1 t₂ (mem_filter.mp (mem_sdiff.mp h2).1).1 hne
  have ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card := fun t ht =>
    (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2).2
  have ht_le3 : ∀ t ∈ Out, (t ∩ Vout).card ≤ 3 := fun t ht =>
    (card_le_card inter_subset_left).trans (hb3 t (mem_filter.mp (mem_sdiff.mp ht).1).1)
  have hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u := fun u hu => by
    congr 1; ext t; simp only [mem_filter, Out, mem_sdiff]
    exact ⟨fun ⟨⟨htL3, _⟩, hut⟩ => ⟨htL3, hut⟩,
           fun ⟨htL3, hut⟩ => ⟨⟨htL3, fun htK => (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨t, htK, hut⟩)⟩, hut⟩⟩
  have hsum_sub : ∀ H' ⊆ Vout, ∑ v ∈ H', d3 v ≤ 5 + H'.card * (H'.card - 1) / 2 := fun H' hH' => by
    have h1 := fano_sum_deg_subset_le L hlin hb3 K7 hK7_sub H' hH'
    change ∑ v ∈ H', d3 v ≤ Out.card + H'.card * (H'.card - 1) / 2 at h1; change Out.card = 5 at hOut5; omega
  have hsum_Vout_ge10 : 10 ≤ ∑ v ∈ Vout, d3 v := by
    have h1 := fano_sum_deg_Vout_ge L hlin hb3 K7 hK7_sub hpair_cov
    change 2 * Out.card ≤ ∑ v ∈ Vout, d3 v at h1; change Out.card = 5 at hOut5; omega
  -- Bijection col5 : Fin 5 -> s6!
  let col5_equiv : Fin 5 ≃ s6 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hs6_card)).symm
  let col5 : Fin 5 → Fin 7 := fun i => (col5_equiv i).1
  have hcol5_inj : Function.Injective col5 := fun i j h => col5_equiv.injective (Subtype.ext h)
  have hcol5_mem : ∀ i : Fin 5, col5 i ∈ s6 := fun i => (col5_equiv i).2
  have hcol5_ne_ab : ∀ i : Fin 5, col5 i ≠ c_a ∧ col5 i ≠ c_b := fun i =>
    ⟨fun h => hca_ns6 (h ▸ hcol5_mem i), fun h => hcb_ns6 (h ▸ hcol5_mem i)⟩
  let S5 : Fin 5 → Finset (Fin 13) := fun i => S (col5 i)
  have hS5_c6 : ∀ i : Fin 5, (S5 i).card = 6 := fun i => (mem_filter.mp (hcol5_mem i)).2
  have htOf_ex : ∀ i : Fin 5, ∃ t ∈ Out, t ⊆ S5 i ∧ S5 i ∩ Vout = t ∩ Vout := fun i => by
    obtain ⟨t, htOut, hdiff, _⟩ := hS_6 (col5 i) (hS5_c6 i)
    have ht_in_S : t ⊆ S5 i := by
      have hc_eq : col5 i = c3 ⟨t, (mem_sdiff.mp htOut).1⟩ := hbij.2 (col5 i) (hS5_c6 i) t htOut hdiff
      dsimp only [S5]; rw [hc_eq]; exact hS_cov ⟨t, (mem_sdiff.mp htOut).1⟩
    have hinter : S5 i ∩ Vout = t ∩ Vout := by
      ext z; simp only [Vout, mem_inter, mem_sdiff, mem_univ, true_and]
      have h1 : z ∈ S5 i \ VF ↔ z ∈ t \ VF := by rw [hdiff]
      simp only [mem_sdiff] at h1; exact h1
    exact ⟨t, htOut, ht_in_S, hinter⟩
  let tOf : Fin 5 → Finset (Fin 13) := fun i => (htOf_ex i).choose
  have htOf_Out : ∀ i : Fin 5, tOf i ∈ Out := fun i => (htOf_ex i).choose_spec.1
  have hS5_tOf : ∀ i : Fin 5, tOf i ⊆ S5 i := fun i => (htOf_ex i).choose_spec.2.1
  have hS5_Vout : ∀ i : Fin 5, S5 i ∩ Vout = tOf i ∩ Vout := fun i => (htOf_ex i).choose_spec.2.2
  have htOf_inj : Function.Injective tOf := fun i j heq => by
    have hdiff_of : ∀ k : Fin 5, S (col5 k) \ VF = tOf k \ VF := fun k => by
      ext z; have hk := Finset.ext_iff.mp (hS5_Vout k) z
      simp only [S5, Vout, mem_inter, mem_sdiff, mem_univ, true_and] at hk ⊢; exact hk
    have hci : col5 i = c3 ⟨tOf i, (mem_sdiff.mp (htOf_Out i)).1⟩ := hbij.2 (col5 i) (hS5_c6 i) (tOf i) (htOf_Out i) (hdiff_of i)
    have hcj : col5 j = c3 ⟨tOf j, (mem_sdiff.mp (htOf_Out j)).1⟩ := hbij.2 (col5 j) (hS5_c6 j) (tOf j) (htOf_Out j) (hdiff_of j)
    exact hcol5_inj (hci.trans ((congrArg c3 (Subtype.ext heq)).trans hcj.symm))
  have himg_tOf : Finset.univ.image tOf = Out := eq_of_subset_of_card_le
    (fun x hx => by rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact htOf_Out i)
    (by rw [card_image_of_injective _ htOf_inj, card_univ, Fintype.card_fin]; exact le_of_eq (show Out.card = 5 from hOut5))
  -- Define N3, avail, forbid!
  let N3 : Fin 13 → Finset (Fin 13) := fun v => (Out.filter fun t => v ∈ t).biUnion fun t => t.erase v
  have hN3_mem : ∀ v ∈ Vout, ∀ w : Fin 13, w ∈ N3 v ↔ w ≠ v ∧ ∃ t ∈ Out, v ∈ t ∧ w ∈ t := fun v _ w => by
    simp only [N3, mem_biUnion, mem_filter, mem_erase]
    exact ⟨fun ⟨t, ⟨htO, hvt⟩, hne, hwt⟩ => ⟨hne, t, htO, hvt, hwt⟩,
           fun ⟨hne, t, htO, hvt, hwt⟩ => ⟨t, ⟨htO, hvt⟩, hne, hwt⟩⟩
  let avail : Fin 13 → Fin 5 → ℕ := fun v i => ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S5 i)).card
  have havail_ge : ∀ v ∈ act, ∀ i : Fin 5, v ∉ tOf i → 6 - 2 * d3 v + (N3 v ∩ S5 i).card ≤ avail v i := fun v hv i hvnt => by
    have hvV := (mem_filter.mp hv).1; have hdv2 := (mem_filter.mp hv).2
    have hvnS : v ∉ S5 i := fun hvS => hvnt (mem_inter.mp (hS5_Vout i ▸ mem_inter.mpr ⟨hvS, hvV⟩)).1
    have h1 := avail_exact_n4_zero L hsize hlin hcov hb3 (S5 i) v hvnS
    dsimp only at h1; rw [hS5_c6 i] at h1
    have hN3_eq : (L3.filter fun x => v ∈ x).biUnion (fun x => x.erase v) = N3 v := by
      congr 1; ext t; simp only [mem_filter, Out, mem_sdiff]
      exact ⟨fun ⟨htL3, hvt⟩ => ⟨⟨htL3, fun htK => (mem_sdiff.mp hvV).2 (mem_biUnion.mpr ⟨t, htK, hvt⟩)⟩, hvt⟩,
             fun ⟨⟨htL3, _⟩, hvt⟩ => ⟨htL3, hvt⟩⟩
    change avail v i + 6 = 12 - 2 * d3 v + ((L3.filter fun x => v ∈ x).biUnion (fun x => x.erase v) ∩ S5 i).card at h1
    rw [hN3_eq] at h1; omega
  -- Pick s ∈ act minimizing d3 s!
  obtain ⟨s, hs_act, hs_min⟩ := Finset.exists_min_image act d3 hact_ne
  -- Check |D0 ∪ D1| <= 4 (and if act.card = 6 then |D0 ∪ D1| <= 2)!
  have hD01_sub : D0 ∪ D1 ⊆ act := union_subset
    (fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, by have := (mem_filter.mp hv).2; omega⟩)
    (fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, by have := (mem_filter.mp hv).2; omega⟩)
  have hD01_le4 : (D0 ∪ D1).card ≤ 4 := by
    by_contra hgt4; push Not at hgt4
    have hsum_le : ∑ v ∈ Vout, d3 v ≤ 9 := by
      have hsp := sum_sdiff (hD01_sub.trans (filter_subset _ _)) (f := d3)
      have h1 : ∑ v ∈ D0 ∪ D1, d3 v ≤ (D0 ∪ D1).card := by
        calc _ ≤ ∑ _v ∈ D0 ∪ D1, 1 := sum_le_sum fun v hv => by rcases mem_union.mp hv with h0 | h1; have := (mem_filter.mp h0).2; omega; have := (mem_filter.mp h1).2; omega
          _ = (D0 ∪ D1).card := by rw [sum_const, smul_eq_mul, mul_one]
      have h2 : ∑ v ∈ Vout \ (D0 ∪ D1), d3 v ≤ 4 * (6 - (D0 ∪ D1).card) := by
        calc _ ≤ ∑ _v ∈ Vout \ (D0 ∪ D1), 4 := sum_le_sum fun v hv => hd4 v (mem_sdiff.mp hv).1
          _ = 4 * (6 - (D0 ∪ D1).card) := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset (hD01_sub.trans (filter_subset _ _)), hVout_c, mul_comm]
      have hle6 : (D0 ∪ D1).card ≤ 6 := (card_le_card (hD01_sub.trans (filter_subset _ _))).trans (le_of_eq hVout_c)
      omega
    omega
  have hs_in_D01 : (D0 ∪ D1).Nonempty → s ∈ D0 ∪ D1 := fun ⟨u, hu⟩ => by
    have hle := hs_min u (hD01_sub hu)
    have hdu : d3 u ≤ 1 := by rcases mem_union.mp hu with h0 | h1; have := (mem_filter.mp h0).2; omega; have := (mem_filter.mp h1).2; omega
    have : d3 s = 0 ∨ d3 s = 1 := by omega
    rcases this with h0 | h1
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hs_act).1, h0⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hs_act).1, h1⟩)
  -- Build A6 ⊆ act of size min act.card 4 containing insert s (D0 ∪ D1)!
  have hbase6_sub : insert s (D0 ∪ D1) ⊆ act := insert_subset hs_act hD01_sub
  have hbase6_le : (insert s (D0 ∪ D1)).card ≤ min act.card 4 := by
    have h1 := card_le_card hbase6_sub
    have h2 : (insert s (D0 ∪ D1)).card ≤ 4 := by
      by_cases hne : (D0 ∪ D1).Nonempty
      · rw [insert_eq_of_mem (hs_in_D01 hne)]; exact hD01_le4
      · rw [not_nonempty_iff_eq_empty] at hne; rw [hne, insert_empty_eq, card_singleton]; decide
    omega
  obtain ⟨Ex6, hEx6_sub, hEx6_c⟩ := exists_subset_card_eq (show min act.card 4 - (insert s (D0 ∪ D1)).card ≤ (act \ insert s (D0 ∪ D1)).card by
    rw [card_sdiff_of_subset hbase6_sub]; omega)
  let A6 := insert s (D0 ∪ D1) ∪ Ex6
  have hA6_sub : A6 ⊆ act := union_subset hbase6_sub (hEx6_sub.trans sdiff_subset)
  have hA6_c : A6.card = min act.card 4 := by
    have hdj : Disjoint (insert s (D0 ∪ D1)) Ex6 := Finset.disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (hEx6_sub h2)).2 h1
    rw [card_union_of_disjoint hdj, hEx6_c]; omega
  have hs_A6 : s ∈ A6 := mem_union_left _ (mem_insert_self _ _)
  have hD01_A6 : D0 ∪ D1 ⊆ A6 := fun v hv => mem_union_left _ (mem_insert_of_mem hv)
  -- Build A5 ⊆ act of size min act.card 5 containing (act \ A6) ∪ insert s (D0 ∪ D1)!
  have hbase5_sub : (act \ A6) ∪ insert s (D0 ∪ D1) ⊆ act := union_subset sdiff_subset hbase6_sub
  have hbase5_le : ((act \ A6) ∪ insert s (D0 ∪ D1)).card ≤ min act.card 5 := by
    have h1 := card_le_card hbase5_sub
    have h2 : ((act \ A6) ∪ insert s (D0 ∪ D1)).card ≤ 5 := by
      by_cases hact6 : act.card ≤ 5
      · exact h1.trans hact6
      · have hact_eq6 : act.card = 6 := by have := card_le_card (filter_subset (fun v => d3 v ≤ 2) Vout); change act.card ≤ Vout.card at this; omega
        have hact_eqV : act = Vout := eq_of_subset_of_card_le (filter_subset _ _) (by rw [hact_eq6, hVout_c])
        have hD01_le2 : (D0 ∪ D1).card ≤ 2 := by
          by_contra hgt2; push Not at hgt2
          have hsp := sum_sdiff (hD01_sub.trans (filter_subset _ _)) (f := d3)
          have hs1 : ∑ v ∈ D0 ∪ D1, d3 v ≤ (D0 ∪ D1).card := by
            calc _ ≤ ∑ _v ∈ D0 ∪ D1, 1 := sum_le_sum fun v hv => by rcases mem_union.mp hv with h0 | h1; have := (mem_filter.mp h0).2; omega; have := (mem_filter.mp h1).2; omega
              _ = (D0 ∪ D1).card := by rw [sum_const, smul_eq_mul, mul_one]
          have hs2 : ∑ v ∈ Vout \ (D0 ∪ D1), d3 v ≤ 2 * (6 - (D0 ∪ D1).card) := by
            calc _ ≤ ∑ _v ∈ Vout \ (D0 ∪ D1), 2 := sum_le_sum fun v hv => by
                    have : v ∈ act := hact_eqV.symm ▸ (mem_sdiff.mp hv).1; exact (mem_filter.mp this).2
              _ = 2 * (6 - (D0 ∪ D1).card) := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset (hD01_sub.trans (filter_subset _ _)), hVout_c, mul_comm]
          omega
        have hins_le2 : (insert s (D0 ∪ D1)).card ≤ 2 := by
          by_cases hne : (D0 ∪ D1).Nonempty; rw [insert_eq_of_mem (hs_in_D01 hne)]; exact hD01_le2
          rw [not_nonempty_iff_eq_empty] at hne; rw [hne, insert_empty_eq, card_singleton]; decide
        have hdj : Disjoint (act \ A6) (insert s (D0 ∪ D1)) := Finset.disjoint_left.mpr fun v h1' h2' => (mem_sdiff.mp h1').2 (mem_union_left _ h2')
        rw [card_union_of_disjoint hdj, card_sdiff_of_subset hA6_sub, hA6_c, hact_eq6]; omega
    omega
  obtain ⟨Ex5, hEx5_sub, hEx5_c⟩ := exists_subset_card_eq (show min act.card 5 - ((act \ A6) ∪ insert s (D0 ∪ D1)).card ≤ (act \ ((act \ A6) ∪ insert s (D0 ∪ D1))).card by
    rw [card_sdiff_of_subset hbase5_sub]; omega)
  let A5 := ((act \ A6) ∪ insert s (D0 ∪ D1)) ∪ Ex5
  have hA5_sub : A5 ⊆ act := union_subset hbase5_sub (hEx5_sub.trans sdiff_subset)
  have hA5_c : A5.card = min act.card 5 := by
    have hdj : Disjoint ((act \ A6) ∪ insert s (D0 ∪ D1)) Ex5 := Finset.disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (hEx5_sub h2)).2 h1
    rw [card_union_of_disjoint hdj, hEx5_c]; omega
  have hs_A5 : s ∈ A5 := mem_union_left _ (mem_union_right _ (mem_insert_self _ _))
  have hD01_A5 : D0 ∪ D1 ⊆ A5 := fun v hv => mem_union_left _ (mem_union_right _ (mem_insert_of_mem hv))
  have hcov_A56 : act ⊆ A6 ∪ A5 := fun v hv => by
    by_cases h6 : v ∈ A6; exact mem_union_left _ h6; exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hv, h6⟩)))
  have hA5_diff_A6 : (A5 \ A6).card ≤ 2 := by
    have hsub : A5 \ A6 ⊆ act \ A6 := sdiff_subset_sdiff hA5_sub Subset.rfl
    have hact_le6 : act.card ≤ 6 := (card_le_card (filter_subset _ _)).trans (le_of_eq hVout_c)
    exact (card_le_card hsub).trans (by rw [card_sdiff_of_subset hA6_sub, hA6_c]; omega)
  -- Define rem and forbid, verify feasibility, build global balanced schedule on Fin 5!
  let rem : Fin 13 → ℕ := fun v =>
    if v ∈ act then 7 - 2 * d3 v - (if v = s then 1 else 0) - (if v ∈ A6 then 1 else 0) - (if v ∈ A5 then 1 else 0) else 0
  let forbid : Fin 13 → Finset (Fin 5) := fun v =>
    if v ∈ Vout then Finset.univ.filter fun i : Fin 5 => v ∈ tOf i else ∅
  have hforb_def : ∀ v ∈ Vout, forbid v = Finset.univ.filter fun i : Fin 5 => v ∈ tOf i := fun v hv => by dsimp only [forbid]; rw [if_pos hv]
  have hforb_c : ∀ v ∈ Vout, (forbid v).card = d3 v := fun v hv => by
    rw [hforb_def v hv, ← hd_Out_eq v hv]
    have himg : (Finset.univ.filter fun i : Fin 5 => v ∈ tOf i).image tOf = Out.filter fun t => v ∈ t := by
      ext t; simp only [mem_image, mem_filter, mem_univ, true_and]; constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨htOf_Out i, hi⟩
      · rintro ⟨htO, hvt⟩; rcases mem_image.mp (himg_tOf.symm ▸ htO) with ⟨i, _, rfl⟩; exact ⟨i, hvt, rfl⟩
    rw [← himg, card_image_of_injective _ htOf_inj]
  have hfeas : ∀ v : Fin 13, rem v + (forbid v).card ≤ 5 := fun v => by
    by_cases hv : v ∈ act
    · have hvV := (mem_filter.mp hv).1; have hdv := (mem_filter.mp hv).2
      rw [hforb_c v hvV]; dsimp only [rem]; rw [if_pos hv]
      have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h0 | h1 | h2
      · have h01 : v ∈ D0 ∪ D1 := mem_union_left _ (mem_filter.mpr ⟨hvV, h0⟩)
        have h6 := hD01_A6 h01; have h5 := hD01_A5 h01
        rw [h0]; by_cases hvs : v = s <;> simp [hvs, h6, h5, hs_A6, hs_A5]
      · have h01 : v ∈ D0 ∪ D1 := mem_union_right _ (mem_filter.mpr ⟨hvV, h1⟩)
        have h6 := hD01_A6 h01; have h5 := hD01_A5 h01
        rw [h1]; by_cases hvs : v = s <;> simp [hvs, h6, h5, hs_A6, hs_A5]
      · rw [h2]; rcases mem_union.mp (hcov_A56 hv) with h6 | h5
        · by_cases hvs : v = s <;> by_cases h5' : v ∈ A5 <;> simp [hvs, h6, h5', hs_A6, hs_A5]
        · by_cases hvs : v = s <;> by_cases h6' : v ∈ A6 <;> simp [hvs, h5, h6', hs_A6, hs_A5]
    · dsimp only [rem]; rw [if_neg hv, zero_add]
      by_cases hvV : v ∈ Vout; rw [hforb_c v hvV]; have : d3 v ≤ 4 := hd4 v hvV; omega
      dsimp only [forbid]; rw [if_neg hvV, card_empty]; omega
  obtain ⟨Sch, _, hSch_c, hSch_disj, _, hcut⟩ := exists_global_balanced_schedule forbid rem hfeas
  have hload_le3 : ∀ i : Fin 5, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card ≤ 3 :=
    fano_out5_load_le3 Vout Out hVout_c hOut5 ht_ge2 ht_le3 d3 hd_Out_eq hd4 hsum_sub hsum_Vout_ge10
      H act D0 D1 D2 rfl rfl rfl rfl rfl h112222 tOf htOf_Out htOf_inj s hs_act hs_min
      A6 A5 hA6_sub hA6_c hA5_sub hA5_c hs_A6 hs_A5 hD01_A6 hD01_A5 hcov_A56 rem (fun _ => rfl)
      forbid hforb_def Sch hSch_c hSch_disj hcut
  -- Sort Fin 5 by (load DESC, key DESC) where key i = |{v ∈ A_of i ∩ D2 : avail v i = 2}|!
  let A_of : Fin 5 → Finset (Fin 13) := fun i => Finset.univ.filter fun v : Fin 13 => i ∈ Sch v
  let load : Fin 5 → ℕ := fun i => (A_of i).card
  let key : Fin 5 → ℕ := fun i => ((A_of i ∩ D2).filter fun v => avail v i = 2).card
  have hkey_le3 : ∀ i : Fin 5, key i ≤ 3 := fun i =>
    (card_le_card ((filter_subset _ _).trans inter_subset_left)).trans (hload_le3 i)
  obtain ⟨ord, hord_anti⟩ := exists_antitone_perm 5 (fun i => 10 * load i + key i)
  have hord_load : ∀ i j : Fin 5, i ≤ j → load (ord j) ≤ load (ord i) := fun i j hij => by
    have h1 := hord_anti i j hij; have hk1 := hkey_le3 (ord i); have hk2 := hkey_le3 (ord j); omega
  have hord_key : ∀ i j : Fin 5, i ≤ j → load (ord i) = load (ord j) → key (ord j) ≤ key (ord i) := fun i j hij heq => by
    have h1 := hord_anti i j hij; omega
  -- Build 7-step schedule: steps 0..4 = col5 (ord t), step 5 = c_a (A5), step 6 = c_b (A6)!
  let cols : Fin 7 → Fin 7 := fun t => if h : t.1 < 5 then col5 (ord ⟨t.1, h⟩) else if t.1 = 5 then c_a else c_b
  have hcols_inj : Function.Injective cols := fun a b hab => by
    dsimp only [cols] at hab
    by_cases ha : a.1 < 5 <;> by_cases hb : b.1 < 5
    · rw [dif_pos ha, dif_pos hb] at hab
      have h1 := ord.injective (hcol5_inj hab)
      exact Fin.ext (show a.1 = b.1 from congrArg (fun x : Fin 5 => x.1) h1)
    · rw [dif_pos ha, dif_neg hb] at hab; split_ifs at hab
      · exact absurd hab (hcol5_ne_ab _).1
      · exact absurd hab (hcol5_ne_ab _).2
    · rw [dif_neg ha, dif_pos hb] at hab; split_ifs at hab
      · exact absurd hab.symm (hcol5_ne_ab _).1
      · exact absurd hab.symm (hcol5_ne_ab _).2
    · rw [dif_neg ha, dif_neg hb] at hab; split_ifs at hab with ha5 hb5 hb5'
      · exact Fin.ext (by omega)
      · exact absurd hab hcab
      · exact absurd hab hcab.symm
      · exact Fin.ext (by omega)
  let A : Fin 7 → Finset (Fin 13) := fun t => if h : t.1 < 5 then A_of (ord ⟨t.1, h⟩) else if t.1 = 5 then A5 else A6
  let past7 : Fin 13 → Fin 7 → ℕ := fun v t => (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card
  have hpast7_eq : ∀ v : Fin 13, ∀ t : Fin 5,
      past7 v ⟨t.1, by omega⟩ = (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card := fun v t => by
    dsimp only [past7]
    have himg : (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).image (fun j : Fin 5 => (⟨j.1, by omega⟩ : Fin 7)) =
        Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t' := by
      ext j; simp only [mem_image, mem_filter, mem_univ, true_and]; constructor
      · rintro ⟨t', ⟨hlt, hS⟩, rfl⟩; exact ⟨hlt, by dsimp only [A]; rw [dif_pos t'.2]; exact mem_filter.mpr ⟨mem_univ v, hS⟩⟩
      · rintro ⟨hlt, hvA⟩; have hj5 : j.1 < 5 := by omega
        refine ⟨⟨j.1, hj5⟩, ⟨hlt, ?_⟩, Fin.ext rfl⟩
        dsimp only [A] at hvA; rw [dif_pos hj5] at hvA; exact (mem_filter.mp hvA).2
    have hinj : Function.Injective (fun j : Fin 5 => (⟨j.1, by omega⟩ : Fin 7)) := fun a b h => Fin.ext (show a.1 = b.1 from congrArg (fun x : Fin 7 => x.1) h)
    rw [← himg, card_image_of_injective _ hinj]
  have hpast7_5 : ∀ v : Fin 13, past7 v 5 = rem v := fun v => by
    dsimp only [past7]
    have himg : (Finset.univ.filter fun t' : Fin 7 => t'.1 < (5 : Fin 7).1 ∧ v ∈ A t').image (fun t' => if h : t'.1 < 5 then ord ⟨t'.1, h⟩ else 0) = Sch v := by
      ext c; simp only [mem_image, mem_filter, mem_univ, true_and]; constructor
      · rintro ⟨t', ⟨hlt, hvA⟩, rfl⟩; have ht5 : t'.1 < 5 := hlt
        rw [dif_pos ht5]; dsimp only [A] at hvA; rw [dif_pos ht5] at hvA; exact (mem_filter.mp hvA).2
      · intro hc; refine ⟨⟨(ord.symm c).1, by omega⟩, ⟨(ord.symm c).2, ?_⟩, ?_⟩
        · dsimp only [A]; rw [dif_pos (ord.symm c).2]; exact mem_filter.mpr ⟨mem_univ v, by simpa using hc⟩
        · rw [dif_pos (ord.symm c).2]; simp
    have hinj : Set.InjOn (fun t' : Fin 7 => if h : t'.1 < 5 then ord ⟨t'.1, h⟩ else 0)
        ((Finset.univ.filter fun t' : Fin 7 => t'.1 < (5 : Fin 7).1 ∧ v ∈ A t') : Set (Fin 7)) := fun a ha b hb heq => by
      have ha5 : a.1 < 5 := (mem_filter.mp ha).2.1; have hb5 : b.1 < 5 := (mem_filter.mp hb).2.1
      simp only [dif_pos ha5, dif_pos hb5] at heq; exact Fin.ext (show a.1 = b.1 from congrArg (fun x : Fin 5 => x.1) (ord.injective heq))
    rw [← card_image_of_injOn hinj, himg, hSch_c v]
  have hpast7_6 : ∀ v : Fin 13, past7 v 6 = rem v + (if v ∈ A5 then 1 else 0) := fun v => by
    dsimp only [past7]
    have h1 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < (6 : Fin 7).1 ∧ v ∈ A t') =
        (Finset.univ.filter fun t' : Fin 7 => t'.1 < (5 : Fin 7).1 ∧ v ∈ A t') ∪ (if v ∈ A5 then {5} else ∅) := by
      ext t'; simp only [mem_union, mem_filter, mem_univ, true_and]
      by_cases ht5 : t'.1 < 5
      · split_ifs <;> simp [ht5, show t'.1 < 6 from by omega, show t' ≠ 5 from fun h => by rw [h] at ht5; simp at ht5]
      · by_cases ht5' : t'.1 = 5
        · have heq : t' = 5 := Fin.ext ht5'; subst heq
          dsimp only [A]; rw [dif_neg (by decide), if_pos (by decide : (5 : Fin 7).1 = 5)]; split_ifs with h5 <;> simp [h5]
        · have hge6 : 6 ≤ t'.1 := by omega
          split_ifs <;> simp [show ¬ t'.1 < 6 from by omega, show ¬ t'.1 < 5 from by omega, show t' ≠ 5 from fun h => ht5' (congrArg Fin.val h)]
    have hdj : Disjoint (Finset.univ.filter fun t' : Fin 7 => t'.1 < (5 : Fin 7).1 ∧ v ∈ A t') (if v ∈ A5 then ({5} : Finset (Fin 7)) else ∅) :=
      Finset.disjoint_left.mpr fun t' h1' h2' => by
        split_ifs at h2'; rw [mem_singleton.mp h2'] at h1'; exact absurd (mem_filter.mp h1').2.1 (by decide)
        exact notMem_empty t' h2'
    rw [h1, card_union_of_disjoint hdj]; change past7 v 5 + _ = _; rw [hpast7_5 v]; split_ifs <;> simp
  let sc : Fin 7 → Fin 13 → ℕ := fun t v =>
    if h : t.1 < 5 then avail v (ord ⟨t.1, h⟩) - past7 v t
    else if t.1 = 5 then 3 + (if v ∈ A6 then 1 else 0) + (if v = s then 1 else 0)
    else 3 + (if v = s then 1 else 0)
  have hA_sub_act : ∀ c : Fin 5, A_of c ⊆ act := fun c v hv => by
    by_contra hna; have h0 : (Sch v).card = 0 := by rw [hSch_c v]; dsimp only [rem]; rw [if_neg hna]
    have := card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩; omega
  have hpast_le_rem : ∀ v : Fin 13, ∀ t : Fin 5, ord t ∈ Sch v →
      (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card + 1 ≤ rem v := fun v t hvS => by
    have hsub : insert t (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v) ⊆ Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, hvS⟩) (fun t' ht' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩)
    have hnt : t ∉ Finset.univ.filter (fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v) := fun h => by have := (mem_filter.mp h).2.1; omega
    have hbij : (Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v).card = rem v := by
      have himg : (Finset.univ.filter fun t' : Fin 5 => ord t' ∈ Sch v).image ord = Sch v := by
        ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨t', ht', heq⟩ => heq ▸ ht', fun hc => ⟨ord.symm c, by simpa using hc, by simp⟩⟩
      rw [← card_image_of_injective _ ord.injective, himg, hSch_c v]
    have := card_le_card hsub; rw [card_insert_of_notMem hnt, hbij] at this; exact this
  -- Verify close_of_k7_exact_sched!
  refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj s A
    (fun v => ?_) sc (fun t v hv => ?_) (fun t b => ?_)
  · -- Total appearances of v across Fin 7!
    have hsp : (Finset.univ.filter fun t : Fin 7 => v ∈ A t).card =
        past7 v 6 + (if v ∈ A6 then 1 else 0) := by
      have h1 : (Finset.univ.filter fun t : Fin 7 => v ∈ A t) =
          (Finset.univ.filter fun t : Fin 7 => t.1 < (6 : Fin 7).1 ∧ v ∈ A t) ∪ (if v ∈ A6 then {6} else ∅) := by
        ext t; simp only [mem_union, mem_filter, mem_univ, true_and]
        by_cases ht6 : t.1 < 6
        · split_ifs <;> simp [ht6, show t ≠ 6 from fun h => by rw [h] at ht6; simp at ht6]
        · have ht_eq : t = 6 := Fin.ext (by omega); subst ht_eq
          dsimp only [A]; rw [dif_neg (by decide), if_neg (by decide)]; split_ifs with h6 <;> simp [h6]
      have hdj : Disjoint (Finset.univ.filter fun t : Fin 7 => t.1 < (6 : Fin 7).1 ∧ v ∈ A t) (if v ∈ A6 then ({6} : Finset (Fin 7)) else ∅) :=
        Finset.disjoint_left.mpr fun t h1' h2' => by
          split_ifs at h2'; rw [mem_singleton.mp h2'] at h1'; exact absurd (mem_filter.mp h1').2.1 (by decide)
          exact notMem_empty t h2'
      rw [h1, card_union_of_disjoint hdj]; dsimp only [past7]; split_ifs <;> simp
    rw [hsp, hpast7_6 v]; dsimp only [rem]
    change _ = if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = s then 1 else 0) else 0
    by_cases hva : v ∈ act
    · have hle2 := (mem_filter.mp hva).2; rw [if_pos hva, if_pos hle2]
      have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h0 | h1 | h2
      · rw [h0]; split_ifs <;> omega
      · rw [h1]; split_ifs <;> omega
      · rw [h2]; split_ifs <;> omega
    · have hgt2 : ¬ d3 v ≤ 2 := fun hle2 => by
        by_cases hvF : v ∈ VF; have := hVF_d3 v hvF; omega
        exact hva (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvF⟩, hle2⟩)
      rw [if_neg hva, if_neg hgt2, if_neg (fun h => hva (hA5_sub h)), if_neg (fun h => hva (hA6_sub h))]
  · -- Score lower bound: sc t v + past7 v t <= avail(v, cols t)!
    by_cases ht5 : t.1 < 5
    · dsimp only [sc, cols, A] at hv ⊢; simp only [dif_pos ht5] at hv ⊢
      have hvS : ord ⟨t.1, ht5⟩ ∈ Sch v := (mem_filter.mp hv).2
      have hvact := hA_sub_act (ord ⟨t.1, ht5⟩) hv
      have hvV := (mem_filter.mp hvact).1
      have hvnt : v ∉ tOf (ord ⟨t.1, ht5⟩) := fun hvt =>
        Finset.disjoint_left.mp (hSch_disj v) hvS (by rw [hforb_def v hvV]; exact mem_filter.mpr ⟨mem_univ _, hvt⟩)
      have hav := havail_ge v hvact (ord ⟨t.1, ht5⟩) hvnt
      have hp := hpast_le_rem v ⟨t.1, ht5⟩ hvS
      have hp_eq : past7 v t = (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card :=
        hpast7_eq v ⟨t.1, ht5⟩
      have hge1 : 1 ≤ avail v (ord ⟨t.1, ht5⟩) - (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card := by
        have hle2 := (mem_filter.mp hvact).2
        have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
        rcases this with h0 | h1 | h2
        · have h01 : v ∈ D0 ∪ D1 := mem_union_left _ (mem_filter.mpr ⟨hvV, h0⟩)
          have h6 := hD01_A6 h01; have h5 := hD01_A5 h01
          dsimp only [rem] at hp; rw [if_pos hvact, h0] at hp; rw [h0] at hav
          by_cases hvs : v = s
          · rw [if_pos hvs, if_pos h6, if_pos h5] at hp; omega
          · rw [if_neg hvs, if_pos h6, if_pos h5] at hp; omega
        · have h01 : v ∈ D0 ∪ D1 := mem_union_right _ (mem_filter.mpr ⟨hvV, h1⟩)
          have h6 := hD01_A6 h01; have h5 := hD01_A5 h01
          dsimp only [rem] at hp; rw [if_pos hvact, h1] at hp; rw [h1] at hav
          by_cases hvs : v = s
          · rw [if_pos hvs, if_pos h6, if_pos h5] at hp; omega
          · rw [if_neg hvs, if_pos h6, if_pos h5] at hp; omega
        · dsimp only [rem] at hp; rw [if_pos hvact, h2] at hp; rw [h2] at hav
          rcases mem_union.mp (hcov_A56 hvact) with h6 | h5
          · by_cases hvs : v = s <;> by_cases h5' : v ∈ A5
            · rw [if_pos hvs, if_pos h6, if_pos h5'] at hp; omega
            · rw [if_pos hvs, if_pos h6, if_neg h5'] at hp; omega
            · rw [if_neg hvs, if_pos h6, if_pos h5'] at hp; omega
            · rw [if_neg hvs, if_pos h6, if_neg h5'] at hp; omega
          · by_cases hvs : v = s <;> by_cases h6' : v ∈ A6
            · rw [if_pos hvs, if_pos h6', if_pos h5] at hp; omega
            · rw [if_pos hvs, if_neg h6', if_pos h5] at hp; omega
            · rw [if_neg hvs, if_pos h6', if_pos h5] at hp; omega
            · rw [if_neg hvs, if_neg h6', if_pos h5] at hp; omega
      change avail v (ord ⟨t.1, ht5⟩) - past7 v t + past7 v t ≤ avail v (ord ⟨t.1, ht5⟩)
      rw [hp_eq]; omega
    · by_cases ht5' : t.1 = 5
      · have ht_eq : t = 5 := Fin.ext ht5'; subst ht_eq
        dsimp only [sc, cols, A] at hv ⊢; simp only [dif_neg (by decide : ¬ (5 : Fin 7).1 < 5), if_pos (by decide : (5 : Fin 7).1 = 5)] at hv ⊢
        have hvact : v ∈ act := hA5_sub hv; have hvV := (mem_filter.mp hvact).1
        have hvnS : v ∉ S c_a := fun hS => (mem_sdiff.mp hvV).2 (hS_3 c_a hca3 hS)
        have hav := avail_exact_n4_zero L hsize hlin hcov hb3 (S c_a) v hvnS
        dsimp only at hav; change ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c_a)).card + (S c_a).card = 12 - 2 * d3 v + _ at hav
        rw [hca3] at hav
        have hp5 : past7 v 5 = 7 - 2 * d3 v - (if v = s then 1 else 0) - (if v ∈ A6 then 1 else 0) - 1 := by
          rw [hpast7_5 v]; dsimp only [rem]; rw [if_pos hvact, if_pos hv]
        have hle2 := (mem_filter.mp hvact).2
        change 3 + (if v ∈ A6 then 1 else 0) + (if v = s then 1 else 0) + past7 v 5 ≤ _
        rw [hp5]
        have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
        rcases this with h0 | h1 | h2
        · rw [h0] at hav ⊢; split_ifs <;> omega
        · rw [h1] at hav ⊢; split_ifs <;> omega
        · rw [h2] at hav ⊢; split_ifs <;> omega
      · have ht_eq : t = 6 := Fin.ext (by omega); subst ht_eq
        dsimp only [sc, cols, A] at hv ⊢; simp only [dif_neg (by decide : ¬ (6 : Fin 7).1 < 5), if_neg (by decide : (6 : Fin 7).1 ≠ 5)] at hv ⊢
        have hvact : v ∈ act := hA6_sub hv; have hvV := (mem_filter.mp hvact).1
        have hvnS : v ∉ S c_b := fun hS => (mem_sdiff.mp hvV).2 (hS_3 c_b hcb3 hS)
        have hav := avail_exact_n4_zero L hsize hlin hcov hb3 (S c_b) v hvnS
        dsimp only at hav; change ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c_b)).card + (S c_b).card = 12 - 2 * d3 v + _ at hav
        rw [hcb3] at hav
        have hp6 : past7 v 6 = 7 - 2 * d3 v - (if v = s then 1 else 0) - 1 := by
          rw [hpast7_6 v]; dsimp only [rem]; rw [if_pos hvact, if_pos hv]
          have hle2 := (mem_filter.mp hvact).2
          have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
          rcases this with h0 | h1 | h2
          · rw [h0]; split_ifs <;> omega
          · rw [h1]; split_ifs <;> omega
          · rw [h2]; split_ifs <;> omega
        have hle2 := (mem_filter.mp hvact).2
        change 3 + (if v = s then 1 else 0) + past7 v 6 ≤ _
        rw [hp6]; split_ifs <;> omega
  · -- Hall count condition at every step t : Fin 7 and threshold b : ℕ!
    by_cases ht5 : t.1 < 5
    · let t5 : Fin 5 := ⟨t.1, ht5⟩
      have hAt_eq : A t = A_of (ord t5) := by dsimp only [A]; rw [dif_pos ht5]
      have hsc_eq : ∀ v, sc t v = avail v (ord t5) - (Finset.univ.filter fun t' : Fin 5 => t'.1 < t5.1 ∧ ord t' ∈ Sch v).card := fun v => by
        dsimp only [sc]; rw [dif_pos ht5]; congr 1; exact hpast7_eq v t5
      have hle3 : (A t).card ≤ 3 := by rw [hAt_eq]; exact hload_le3 (ord t5)
      by_cases hb0 : b = 0
      · subst hb0
        have hemp : ((A t).filter fun v => sc t v ≤ 0) = ∅ := by
          rw [filter_eq_empty_iff]; intro v hv h0
          rw [hAt_eq] at hv; rw [hsc_eq v] at h0
          have hvS := (mem_filter.mp hv).2; have hvact := hA_sub_act (ord t5) hv; have hvV := (mem_filter.mp hvact).1
          have hvnt : v ∉ tOf (ord t5) := fun hvt =>
            Finset.disjoint_left.mp (hSch_disj v) hvS (by rw [hforb_def v hvV]; exact mem_filter.mpr ⟨mem_univ _, hvt⟩)
          have hav := havail_ge v hvact (ord t5) hvnt; have hp := hpast_le_rem v t5 hvS
          have hle2 := (mem_filter.mp hvact).2
          have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
          rcases this with hd0 | hd1 | hd2
          · have h01 : v ∈ D0 ∪ D1 := mem_union_left _ (mem_filter.mpr ⟨hvV, hd0⟩)
            have h6 := hD01_A6 h01; have h5 := hD01_A5 h01
            dsimp only [rem] at hp; rw [if_pos hvact, hd0] at hp; rw [hd0] at hav
            by_cases hvs : v = s
            · rw [if_pos hvs, if_pos h6, if_pos h5] at hp; omega
            · rw [if_neg hvs, if_pos h6, if_pos h5] at hp; omega
          · have h01 : v ∈ D0 ∪ D1 := mem_union_right _ (mem_filter.mpr ⟨hvV, hd1⟩)
            have h6 := hD01_A6 h01; have h5 := hD01_A5 h01
            dsimp only [rem] at hp; rw [if_pos hvact, hd1] at hp; rw [hd1] at hav
            by_cases hvs : v = s
            · rw [if_pos hvs, if_pos h6, if_pos h5] at hp; omega
            · rw [if_neg hvs, if_pos h6, if_pos h5] at hp; omega
          · dsimp only [rem] at hp; rw [if_pos hvact, hd2] at hp; rw [hd2] at hav
            rcases mem_union.mp (hcov_A56 hvact) with h6 | h5
            · by_cases hvs : v = s <;> by_cases h5' : v ∈ A5
              · rw [if_pos hvs, if_pos h6, if_pos h5'] at hp; omega
              · rw [if_pos hvs, if_pos h6, if_neg h5'] at hp; omega
              · rw [if_neg hvs, if_pos h6, if_pos h5'] at hp; omega
              · rw [if_neg hvs, if_pos h6, if_neg h5'] at hp; omega
            · by_cases hvs : v = s <;> by_cases h6' : v ∈ A6
              · rw [if_pos hvs, if_pos h6', if_pos h5] at hp; omega
              · rw [if_pos hvs, if_neg h6', if_pos h5] at hp; omega
              · rw [if_neg hvs, if_pos h6', if_pos h5] at hp; omega
              · rw [if_neg hvs, if_neg h6', if_pos h5] at hp; omega
        rw [hemp, card_empty]
      · by_cases hb1 : b = 1
        · subst hb1
          have h1 := fano_out5_b1 Vout Out hVout_c hOut5 hlin_Out ht_ge2 ht_le3 d3 hd_Out_eq hsum_Vout_ge10
            H act D0 D1 D2 rfl rfl rfl rfl rfl h112222 tOf htOf_Out htOf_inj S5 hS5_tOf N3 hN3_mem
            avail havail_ge s hs_act A6 A5 hA6_sub hA6_c hA5_sub hA5_c hD01_A6 hD01_A5 hcov_A56
            rem (fun _ => rfl) forbid hforb_def Sch hSch_c hSch_disj hload_le3 hcut key (fun _ => rfl)
            ord hord_load hord_key t5
          have hfilt_eq : ((A t).filter fun v => sc t v ≤ 1) =
              (Finset.univ.filter fun v : Fin 13 => ord t5 ∈ Sch v).filter fun v =>
                avail v (ord t5) - (Finset.univ.filter fun t' : Fin 5 => t'.1 < t5.1 ∧ ord t' ∈ Sch v).card ≤ 1 := by
            rw [hAt_eq]; ext v; dsimp only [A_of]; simp only [mem_filter, hsc_eq]
          rw [hfilt_eq]; exact h1
        · by_cases hb2 : b = 2
          · subst hb2
            by_cases hld3 : load (ord t5) = 3
            · obtain ⟨vhi, hvhiA, hvhi3⟩ := fano_out5_b2 Vout Out hVout_c hOut5 hlin_Out ht_ge2 ht_le3 d3 hd_Out_eq hd4 hsum_sub hsum_Vout_ge10
                H act D0 D1 D2 rfl rfl rfl rfl rfl h112222 tOf htOf_Out htOf_inj S5 hS5_tOf N3 hN3_mem
                avail havail_ge s hs_act hs_min A6 A5 hA6_sub hA6_c hA5_sub hA5_c hs_A6 hs_A5 hD01_A6 hD01_A5 hcov_A56
                rem (fun _ => rfl) forbid hforb_def Sch hSch_c hSch_disj hload_le3 hcut ord hord_load t5 hld3
              have hsub : ((A t).filter fun v => sc t v ≤ 2) ⊆ (A_of (ord t5)).erase vhi := fun v hv => by
                have hvA := hAt_eq ▸ (mem_filter.mp hv).1
                exact mem_erase.mpr ⟨fun heq => by have hle := (mem_filter.mp hv).2; rw [heq, hsc_eq vhi] at hle; omega, hvA⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvhiA]; change load (ord t5) - 1 ≤ 2; omega)
            · exact (card_le_card (filter_subset _ _)).trans (by rw [hAt_eq]; change load (ord t5) ≤ 2; have := hload_le3 (ord t5); change load (ord t5) ≤ 3 at this; omega)
          · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · by_cases ht5' : t.1 = 5
      · -- Step t = 5 (A5, size <= 5): v ∈ A5 \ A6 (<= 2) has sc >= 3, v ∈ A5 ∩ A6 has sc >= 4, s ∈ A5 ∩ A6 has sc = 5!
        have ht_eq : t = 5 := Fin.ext ht5'; subst ht_eq
        have hAt : A 5 = A5 := by dsimp only [A]; rw [dif_neg (by decide), if_pos (by decide : (5 : Fin 7).1 = 5)]
        have hsc5 : ∀ v, sc 5 v = 3 + (if v ∈ A6 then 1 else 0) + (if v = s then 1 else 0) := fun v => by
          dsimp only [sc]; rw [dif_neg (by decide), if_pos (by decide : (5 : Fin 7).1 = 5)]
        rw [hAt]
        by_cases hb2 : b ≤ 2
        · have hemp : (A5.filter fun v => sc 5 v ≤ b) = ∅ := by
            rw [filter_eq_empty_iff]; intro v _ hle; rw [hsc5 v] at hle; split_ifs at hle <;> omega
          rw [hemp, card_empty]; exact Nat.zero_le b
        · by_cases hb3' : b = 3
          · subst hb3'
            have hsub : (A5.filter fun v => sc 5 v ≤ 3) ⊆ A5 \ A6 := fun v hv =>
              mem_sdiff.mpr ⟨(mem_filter.mp hv).1, fun h6 => by have := (mem_filter.mp hv).2; rw [hsc5 v, if_pos h6] at this; split_ifs at this <;> omega⟩
            exact (card_le_card hsub).trans (by omega)
          · by_cases hb4' : b = 4
            · subst hb4'
              have hsub : (A5.filter fun v => sc 5 v ≤ 4) ⊆ A5.erase s := fun v hv =>
                mem_erase.mpr ⟨fun h' => by have := (mem_filter.mp hv).2; rw [hsc5 v, h', if_pos hs_A6, if_pos rfl] at this; omega, (mem_filter.mp hv).1⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem hs_A5, hA5_c]; omega)
            · exact (card_le_card (filter_subset _ _)).trans (by rw [hA5_c]; omega)
      · -- Step t = 6 (A6, size <= 4): every v ∈ A6 has sc >= 3, and s ∈ A6 has sc = 4!
        have ht_eq : t = 6 := Fin.ext (by omega); subst ht_eq
        have hAt : A 6 = A6 := by dsimp only [A]; rw [dif_neg (by decide), if_neg (by decide)]
        have hsc6 : ∀ v, sc 6 v = 3 + (if v = s then 1 else 0) := fun v => by
          dsimp only [sc]; rw [dif_neg (by decide), if_neg (by decide)]
        rw [hAt]
        by_cases hb2 : b ≤ 2
        · have hemp : (A6.filter fun v => sc 6 v ≤ b) = ∅ := by
            rw [filter_eq_empty_iff]; intro v _ hle; rw [hsc6 v] at hle; split_ifs at hle <;> omega
          rw [hemp, card_empty]; exact Nat.zero_le b
        · by_cases hb3' : b = 3
          · subst hb3'
            have hsub : (A6.filter fun v => sc 6 v ≤ 3) ⊆ A6.erase s := fun v hv =>
              mem_erase.mpr ⟨fun h' => by have := (mem_filter.mp hv).2; rw [hsc6 v, if_pos h'] at this; omega, (mem_filter.mp hv).1⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hs_A6, hA6_c]; omega)
          · exact (card_le_card (filter_subset _ _)).trans (by rw [hA6_c]; omega)



end E19H23Fano

open Finset E19BatchAEngine E19H1Infra E19H1Closers1 E19H23Fano
open scoped Classical

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro L L3 hsize hlin hcov hb3 hMcore hge12 hle13 hd5 K7 hK7_sub hK7_card hK7_cliq hOut5 hd4
  obtain ⟨hVF_c, hVF_deg3, hpair_cov⟩ :=
    fano_structure_of_clique7 L hsize hlin hb3 hd5 K7 hK7_sub hK7_card hK7_cliq
  obtain ⟨c3, S, hc3, hS_cov, hS_card, hS_3, hS_6, hs6_card, _hv_cnt⟩ :=
    fano_hall7_coloring L hsize hlin hb3 hge12 hle13 hd5 K7 hK7_sub hK7_card hK7_cliq
  have hs6_5 : (Finset.univ.filter fun c : Fin 7 => (S c).card = 6).card = 5 := by
    rw [hs6_card]; exact hOut5
  exact close_of_fano_out5 L hsize hlin hcov hb3 hMcore K7 hK7_sub hVF_c hVF_deg3 hpair_cov
    hOut5 hd4 c3 hc3 S hS_cov hS_card hS_3 hS_6 hs6_5
