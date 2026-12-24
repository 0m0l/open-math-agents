import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
# Proof `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1` (Fano K7 |Out|=6 H>=1 closer)
-/

namespace E19H23Fano

open Finset E19BatchAEngine E19H1Infra E19H1Closers1
open scoped Classical

set_option maxHeartbeats 1200000 in
/-- Core Out-graph contradiction: when U4 = Vout \ {h, s} ⊆ D2 (card 4) with v_out ∈ U4 has
    E3 ⊆ Fin 6 (card 3) with E3 ⊆ forbid v for all v ∈ U4 and v_out avoiding all edges outside E3. -/
private lemma fano_out6_h1_E3_U4_contra
    (Vout : Finset (Fin 13)) (Out : Finset (Finset (Fin 13)))
    (hVout_c : Vout.card = 6) (hOut6 : Out.card = 6)
    (hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1)
    (ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card)
    (d3 : Fin 13 → ℕ)
    (hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u)
    (h s v_out : Fin 13) (hhV : h ∈ Vout) (hsV : s ∈ Vout) (hhs : h ≠ s)
    (hdh_ge3 : 3 ≤ d3 h)
    (U4 : Finset (Fin 13)) (hU4_eq : U4 = Vout \ {h, s}) (hvoU : v_out ∈ U4)
    (hU4_d2 : ∀ v ∈ U4, d3 v = 2)
    (tOf : Fin 6 → Finset (Fin 13)) (htOf_Out : ∀ i, tOf i ∈ Out) (htOf_inj : Function.Injective tOf)
    (S6 : Fin 6 → Finset (Fin 13)) (hS6_tOf : ∀ i, tOf i ⊆ S6 i)
    (N3 : Fin 13 → Finset (Fin 13))
    (hN3_mem : ∀ v ∈ Vout, ∀ w : Fin 13, w ∈ N3 v ↔ w ≠ v ∧ ∃ t ∈ Out, v ∈ t ∧ w ∈ t)
    (forbid : Fin 13 → Finset (Fin 6))
    (hforb_d2_hit : ∀ v ∈ U4, ∀ i : Fin 6, v ∉ tOf i → (N3 v ∩ S6 i).Nonempty → i ∉ forbid v)
    (E3 : Finset (Fin 6)) (hE3_c : E3.card = 3)
    (hE3_forb : ∀ v ∈ U4, ∀ i ∈ E3, i ∈ forbid v)
    (hvo_ncomp : ∀ i : Fin 6, i ∉ E3 → v_out ∉ tOf i) :
    False := by
  have himg_tOf : Finset.univ.image tOf = Out := eq_of_subset_of_card_le
    (fun x hx => by rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact htOf_Out i)
    (by rw [card_image_of_injective _ htOf_inj, card_univ, Fintype.card_fin, hOut6])
  have hU4_sub : U4 ⊆ Vout := by rw [hU4_eq]; exact sdiff_subset
  have hU4_c : U4.card = 4 := by
    rw [hU4_eq, card_sdiff_of_subset (insert_subset hhV (singleton_subset_iff.mpr hsV)), hVout_c, card_pair hhs]
  have hvoV : v_out ∈ Vout := hU4_sub hvoU
  -- Both edges of v_out lie in E3.image tOf!
  have hvo_E3_c : (E3.filter fun i => v_out ∈ tOf i).card = 2 := by
    have himg : (E3.filter fun i => v_out ∈ tOf i).image tOf = Out.filter fun e => v_out ∈ e := by
      ext e; simp only [mem_image, mem_filter]; constructor
      · rintro ⟨i, ⟨_, hvi⟩, rfl⟩; exact ⟨htOf_Out i, hvi⟩
      · rintro ⟨he, hve⟩; obtain ⟨i, _, rfl⟩ := mem_image.mp (himg_tOf.symm ▸ he)
        have hiE : i ∈ E3 := by by_contra hni; exact hvo_ncomp i hni hve
        exact ⟨i, ⟨hiE, hve⟩, rfl⟩
    rw [← card_image_of_injective _ htOf_inj, himg, hd_Out_eq v_out hvoV, hU4_d2 v_out hvoU]
  obtain ⟨ia, ib, hiab, hvo_E3_eq⟩ := card_eq_two.mp hvo_E3_c
  have hia_m : ia ∈ E3.filter fun i => v_out ∈ tOf i := hvo_E3_eq.symm ▸ mem_insert_self ia {ib}
  have hib_m : ib ∈ E3.filter fun i => v_out ∈ tOf i := hvo_E3_eq.symm ▸ mem_insert_of_mem (mem_singleton_self ib)
  have hiaE : ia ∈ E3 := (mem_filter.mp hia_m).1; have hvoa : v_out ∈ tOf ia := (mem_filter.mp hia_m).2
  have hibE : ib ∈ E3 := (mem_filter.mp hib_m).1; have hvob : v_out ∈ tOf ib := (mem_filter.mp hib_m).2
  have hic_c1 : (E3 \ {ia, ib}).card = 1 := by
    rw [card_sdiff_of_subset (insert_subset hiaE (singleton_subset_iff.mpr hibE)), hE3_c, card_pair hiab]
  obtain ⟨ic, hic_eq⟩ := card_eq_one.mp hic_c1
  have hic_sd : ic ∈ E3 \ {ia, ib} := hic_eq ▸ mem_singleton_self ic
  have hicE : ic ∈ E3 := (mem_sdiff.mp hic_sd).1
  have hic_ne : ic ≠ ia ∧ ic ≠ ib := ⟨fun h => (mem_sdiff.mp hic_sd).2 (h ▸ by simp),
    fun h => (mem_sdiff.mp hic_sd).2 (h ▸ by simp)⟩
  have hvo_nc : v_out ∉ tOf ic := fun hvc => by
    have hm : ic ∈ ({ia, ib} : Finset (Fin 6)) := hvo_E3_eq ▸ mem_filter.mpr ⟨hicE, hvc⟩
    rcases mem_insert.mp hm with h1 | h2; exact hic_ne.1 h1; exact hic_ne.2 (mem_singleton.mp h2)
  -- No vertex p ∈ U4 \ {v_out} can be in tOf ia or tOf ib (else the other edge hits v_out ∈ N3 p, contradicting forbid p)!
  have hab_nU4 : ∀ p ∈ U4.erase v_out, p ∉ tOf ia ∧ p ∉ tOf ib := by
    intro p hp
    have hpvo := (mem_erase.mp hp).1; have hpU := (mem_erase.mp hp).2; have hpV := hU4_sub hpU
    have hno_both : ¬ (p ∈ tOf ia ∧ p ∈ tOf ib) := fun ⟨h1, h2⟩ => by
      have hsub : ({v_out, p} : Finset _) ⊆ tOf ia ∩ tOf ib :=
        insert_subset (mem_inter.mpr ⟨hvoa, hvob⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h1, h2⟩))
      have := (card_le_card hsub).trans (hlin_Out (tOf ia) (htOf_Out ia) (tOf ib) (htOf_Out ib) (fun h' => hiab (htOf_inj h')))
      rw [card_pair hpvo.symm] at this; omega
    refine ⟨fun hpa => ?_, fun hpb => ?_⟩
    · have hpnb : p ∉ tOf ib := fun hpb => hno_both ⟨hpa, hpb⟩
      have hvoN : v_out ∈ N3 p := (hN3_mem p hpV v_out).mpr ⟨hpvo.symm, tOf ia, htOf_Out ia, hpa, hvoa⟩
      exact hforb_d2_hit p hpU ib hpnb ⟨v_out, mem_inter.mpr ⟨hvoN, hS6_tOf ib hvob⟩⟩ (hE3_forb p hpU ib hibE)
    · have hpna : p ∉ tOf ia := fun hpa => hno_both ⟨hpa, hpb⟩
      have hvoN : v_out ∈ N3 p := (hN3_mem p hpV v_out).mpr ⟨hpvo.symm, tOf ib, htOf_Out ib, hpb, hvob⟩
      exact hforb_d2_hit p hpU ia hpna ⟨v_out, mem_inter.mpr ⟨hvoN, hS6_tOf ia hvoa⟩⟩ (hE3_forb p hpU ia hiaE)
  -- Therefore tOf ia ∩ Vout ⊆ {v_out, h, s} and tOf ib ∩ Vout ⊆ {v_out, h, s}; by ht_ge2 & hlin_Out, {tOf ia, tOf ib} ∩ Vout = {{v_out, h}, {v_out, s}}!
  have hhs_in_ab : (h ∈ tOf ia ∨ h ∈ tOf ib) ∧ (s ∈ tOf ia ∨ s ∈ tOf ib) := by
    have hsub_a : (tOf ia ∩ Vout).erase v_out ⊆ {h, s} := fun z hz => by
      have hzvo := (mem_erase.mp hz).1; have hza := (mem_inter.mp (mem_erase.mp hz).2).1; have hzV := (mem_inter.mp (mem_erase.mp hz).2).2
      by_contra hnhs; exact (hab_nU4 z (mem_erase.mpr ⟨hzvo, hU4_eq.symm ▸ mem_sdiff.mpr ⟨hzV, hnhs⟩⟩)).1 hza
    have hsub_b : (tOf ib ∩ Vout).erase v_out ⊆ {h, s} := fun z hz => by
      have hzvo := (mem_erase.mp hz).1; have hzb := (mem_inter.mp (mem_erase.mp hz).2).1; have hzV := (mem_inter.mp (mem_erase.mp hz).2).2
      by_contra hnhs; exact (hab_nU4 z (mem_erase.mpr ⟨hzvo, hU4_eq.symm ▸ mem_sdiff.mpr ⟨hzV, hnhs⟩⟩)).2 hzb
    have ha_pos : 0 < ((tOf ia ∩ Vout).erase v_out).card := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨hvoa, hvoV⟩)]; have := ht_ge2 (tOf ia) (htOf_Out ia); omega
    have hb_pos : 0 < ((tOf ib ∩ Vout).erase v_out).card := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨hvob, hvoV⟩)]; have := ht_ge2 (tOf ib) (htOf_Out ib); omega
    obtain ⟨za, hza⟩ := card_pos.mp ha_pos; obtain ⟨zb, hzb⟩ := card_pos.mp hb_pos
    have hza_ne : za ≠ zb := fun heq => by
      have hsub2 : ({v_out, za} : Finset _) ⊆ tOf ia ∩ tOf ib :=
        insert_subset (mem_inter.mpr ⟨hvoa, hvob⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hza).2).1, heq ▸ (mem_inter.mp (mem_erase.mp hzb).2).1⟩))
      have := (card_le_card hsub2).trans (hlin_Out (tOf ia) (htOf_Out ia) (tOf ib) (htOf_Out ib) (fun h' => hiab (htOf_inj h')))
      rw [card_pair (mem_erase.mp hza).1.symm] at this; omega
    have hza_hs := hsub_a hza; have hzb_hs := hsub_b hzb
    rcases mem_insert.mp hza_hs with ha1 | ha2 <;> rcases mem_insert.mp hzb_hs with hb1 | hb2
    · exact absurd (ha1.trans hb1.symm) hza_ne
    · exact ⟨Or.inl (ha1 ▸ (mem_inter.mp (mem_erase.mp hza).2).1), Or.inr ((mem_singleton.mp hb2) ▸ (mem_inter.mp (mem_erase.mp hzb).2).1)⟩
    · exact ⟨Or.inr (hb1 ▸ (mem_inter.mp (mem_erase.mp hzb).2).1), Or.inl ((mem_singleton.mp ha2) ▸ (mem_inter.mp (mem_erase.mp hza).2).1)⟩
    · exact absurd ((mem_singleton.mp ha2).trans (mem_singleton.mp hb2).symm) hza_ne
  -- Therefore NO p ∈ U4.erase v_out can be adjacent to h (since h ∈ tOf ia ∪ tOf ib and ia, ib ∈ forbid p and p ∉ tOf ia, tOf ib)!
  have hU3_not_adj_h : ∀ p ∈ U4.erase v_out, h ∉ N3 p := fun p hp hhN => by
    have hpU := (mem_erase.mp hp).2
    rcases hhs_in_ab.1 with hha | hhb
    · exact hforb_d2_hit p hpU ia (hab_nU4 p hp).1 ⟨h, mem_inter.mpr ⟨hhN, hS6_tOf ia hha⟩⟩ (hE3_forb p hpU ia hiaE)
    · exact hforb_d2_hit p hpU ib (hab_nU4 p hp).2 ⟨h, mem_inter.mpr ⟨hhN, hS6_tOf ib hhb⟩⟩ (hE3_forb p hpU ib hibE)
  -- So EVERY edge of h in Out can ONLY meet Vout \ {h} inside {v_out, s} (size 2!) -> d3 h <= 2, contradicting d3 h >= 3!
  let Oh := Out.filter fun e => h ∈ e
  have hOh_ge3 : 3 ≤ Oh.card := by rw [hd_Out_eq h hhV]; exact hdh_ge3
  have hex_vs : ∀ e ∈ Oh, ∃ x ∈ ({v_out, s} : Finset (Fin 13)), x ∈ e := fun e he => by
    have heOut := (mem_filter.mp he).1; have hhe := (mem_filter.mp he).2
    have hpos : 0 < ((e ∩ Vout).erase h).card := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨hhe, hhV⟩)]; have := ht_ge2 e heOut; omega
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    have hxh := (mem_erase.mp hx).1; have hxe := (mem_inter.mp (mem_erase.mp hx).2).1; have hxV := (mem_inter.mp (mem_erase.mp hx).2).2
    refine ⟨x, ?_, hxe⟩
    by_contra hx_nvs
    have hx_ns : x ≠ s := fun h' => hx_nvs (h'.symm ▸ mem_insert_of_mem (mem_singleton_self s))
    have hx_nvo : x ≠ v_out := fun h' => hx_nvs (h'.symm ▸ mem_insert_self v_out {s})
    have hxU : x ∈ U4.erase v_out := mem_erase.mpr ⟨hx_nvo, hU4_eq.symm ▸ mem_sdiff.mpr ⟨hxV, by simp [hxh, hx_ns]⟩⟩
    exact hU3_not_adj_h x hxU ((hN3_mem x hxV h).mpr ⟨hxh.symm, e, heOut, hxe, hhe⟩)
  let f : Finset (Fin 13) → Fin 13 := fun e => if he : e ∈ Oh then (hex_vs e he).choose else h
  have hsub : Oh.image f ⊆ {v_out, s} := fun x hx => by
    rcases mem_image.mp hx with ⟨e, he, rfl⟩; simp only [f, dif_pos he]; exact (hex_vs e he).choose_spec.1
  have hinj : Set.InjOn f (Oh : Set (Finset (Fin 13))) := by
    intro e1 he1 e2 he2 heq
    have h1 : e1 ∈ Oh := he1; have h2 : e2 ∈ Oh := he2
    simp only [f, dif_pos h1, dif_pos h2] at heq
    set x := (hex_vs e1 h1).choose
    have hxh : x ≠ h := fun heq' => by
      have hm := (hex_vs e1 h1).choose_spec.1
      rcases mem_insert.mp hm with h1' | h2'
      · have hx_eq : (hex_vs e1 h1).choose = h := heq'
        have := hU4_d2 v_out hvoU; rw [← h1', hx_eq] at this; omega
      · exact hhs (heq'.symm.trans (mem_singleton.mp h2'))
    by_contra hne
    have hsub2 : ({h, x} : Finset _) ⊆ e1 ∩ e2 :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hex_vs e1 h1).choose_spec.2, heq ▸ (hex_vs e2 h2).choose_spec.2⟩))
    have := (card_le_card hsub2).trans (hlin_Out e1 (mem_filter.mp h1).1 e2 (mem_filter.mp h2).1 hne)
    rw [card_pair hxh.symm] at this; omega
  have hvo_ns : v_out ≠ s := fun heq => (mem_sdiff.mp (hU4_eq ▸ hvoU)).2 (heq ▸ by simp)
  have hc := card_le_card hsub; rw [card_image_of_injOn hinj, card_pair hvo_ns] at hc; omega

set_option maxHeartbeats 1200000 in
/-- Helper for t = 2 in hi when |H| = 1, D0 = empty, |D1| = 1, |D2| = 4 (sum rem = 12). -/
private lemma fano_out6_h1_hi2_H1_D11
    (Vout : Finset (Fin 13)) (Out : Finset (Finset (Fin 13)))
    (hVout_c : Vout.card = 6) (hOut6 : Out.card = 6)
    (hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1)
    (ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card)
    (d3 : Fin 13 → ℕ)
    (hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u)
    (hd4 : ∀ v ∈ Vout, d3 v ≤ 4)
    (h s v_out : Fin 13) (hhV : h ∈ Vout) (hsV : s ∈ Vout) (hhs : h ≠ s)
    (hdh_ge3 : 3 ≤ d3 h) (hds1 : d3 s = 1)
    (D2 : Finset (Fin 13)) (hD2_eq : D2 = Vout \ {h, s})
    (hD2_d : ∀ v ∈ D2, d3 v = 2) (hvoD2 : v_out ∈ D2)
    (tOf : Fin 6 → Finset (Fin 13)) (htOf_Out : ∀ i, tOf i ∈ Out) (htOf_inj : Function.Injective tOf)
    (S6 : Fin 6 → Finset (Fin 13)) (hS6_tOf : ∀ i, tOf i ⊆ S6 i)
    (N3 : Fin 13 → Finset (Fin 13))
    (hN3_mem : ∀ v ∈ Vout, ∀ w : Fin 13, w ∈ N3 v ↔ w ≠ v ∧ ∃ t ∈ Out, v ∈ t ∧ w ∈ t)
    (avail : Fin 13 → Fin 6 → ℕ)
    (havail_ge : ∀ v ∈ insert s D2, ∀ i : Fin 6, v ∉ tOf i → 6 - 2 * d3 v + (N3 v ∩ S6 i).card ≤ avail v i)
    (forbid : Fin 13 → Finset (Fin 6))
    (hmem_tOf_forb : ∀ v ∈ Vout, ∀ i : Fin 6, v ∈ tOf i → i ∈ forbid v)
    (hforb_s1 : (forbid s).card = 1)
    (hforb_d2_hit : ∀ v ∈ D2, ∀ i : Fin 6, v ∉ tOf i → (N3 v ∩ S6 i).Nonempty → i ∉ forbid v)
    (Sch : Fin 13 → Finset (Fin 6))
    (hSch_s : (Sch s).card = 3) (hSch_vo : (Sch v_out).card = 3)
    (hSch_d2A : ∀ v ∈ D2.erase v_out, (Sch v).card = 2)
    (hSch_out : ∀ v : Fin 13, v ∉ insert s D2 → (Sch v).card = 0)
    (hSch_disj : ∀ v, Disjoint (Sch v) (forbid v))
    (hcut : ∀ c_hi c_lo : Fin 6,
      (Finset.univ.filter fun i : Fin 13 => c_lo ∈ Sch i).card + 2 ≤
        (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card →
      ∃ R : Finset (Fin 6), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card - 1 ≤
          (Finset.univ.filter fun i : Fin 13 => c ∈ Sch i).card) ∧
        (∀ c ∈ R, ∀ i : Fin 13, c ∈ Sch i → ∀ c' ∉ R, c' ∈ Sch i ∨ c' ∈ forbid i))
    (ord : Equiv.Perm (Fin 6))
    (hld0 : (Finset.univ.filter fun v : Fin 13 => ord 0 ∈ Sch v).card = 3)
    (hld1 : (Finset.univ.filter fun v : Fin 13 => ord 1 ∈ Sch v).card = 3)
    (hld2 : (Finset.univ.filter fun v : Fin 13 => ord 2 ∈ Sch v).card = 3)
    (hld3 : (Finset.univ.filter fun v : Fin 13 => ord 3 ∈ Sch v).card ≤ 2)
    (hld34 : (Finset.univ.filter fun v : Fin 13 => ord 4 ∈ Sch v).card ≤
      (Finset.univ.filter fun v : Fin 13 => ord 3 ∈ Sch v).card)
    (hld45 : (Finset.univ.filter fun v : Fin 13 => ord 5 ∈ Sch v).card ≤
      (Finset.univ.filter fun v : Fin 13 => ord 4 ∈ Sch v).card)
    (hA2_s : ord 2 ∈ Sch s → ord 0 ∈ Sch s ∧ ord 1 ∈ Sch s)
    (hA2_d2A : ∀ v ∈ D2.erase v_out, ord 2 ∈ Sch v → ord 0 ∈ Sch v ∨ ord 1 ∈ Sch v)
    (hA2_vo_both : ord 2 ∈ Sch v_out → ord 0 ∈ Sch v_out ∧ ord 1 ∈ Sch v_out)
    (hhi_no4_d2A : ∀ j : Fin 6, j.1 < 3 → ∀ v ∈ D2.erase v_out, ord j ∈ Sch v → avail v (ord j) ≤ 3) :
    False := by
  let A_of : Fin 6 → Finset (Fin 13) := fun i => Finset.univ.filter fun v : Fin 13 => i ∈ Sch v
  let load : Fin 6 → ℕ := fun i => (A_of i).card
  let H3 : Finset (Fin 6) := {ord 0, ord 1, ord 2}
  let E3 : Finset (Fin 6) := {ord 3, ord 4, ord 5}
  have hD2_sub : D2 ⊆ Vout := by rw [hD2_eq]; exact sdiff_subset
  have hD2_c : D2.card = 4 := by
    rw [hD2_eq, card_sdiff_of_subset (insert_subset hhV (singleton_subset_iff.mpr hsV)), hVout_c, card_pair hhs]
  have hs_nD2 : s ∉ D2 := by rw [hD2_eq]; simp
  have hh_nD2 : h ∉ D2 := by rw [hD2_eq]; simp
  have himg_tOf : Finset.univ.image tOf = Out := eq_of_subset_of_card_le
    (fun x hx => by rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact htOf_Out i)
    (by rw [card_image_of_injective _ htOf_inj, card_univ, Fintype.card_fin, hOut6])
  have hH3_c : H3.card = 3 := by
    rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_pair (by simp [ord.injective.eq_iff])]
  have hE3_c : E3.card = 3 := by
    rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_pair (by simp [ord.injective.eq_iff])]
  have hHE_disj : ∀ c ∈ H3, c ∉ E3 := fun c hc hcE => by
    simp only [H3, E3, mem_insert, mem_singleton] at hc hcE
    rcases hc with rfl | rfl | rfl <;> rcases hcE with h' | h' | h' <;> exact absurd (ord.injective h') (by decide)
  have hHE_part : ∀ c : Fin 6, c ∈ H3 ∨ c ∈ E3 := fun c => by
    have h0 : ord.symm c = 0 ∨ ord.symm c = 1 ∨ ord.symm c = 2 ∨ ord.symm c = 3 ∨ ord.symm c = 4 ∨ ord.symm c = 5 := by
      have := (ord.symm c).2; omega
    rcases h0 with h' | h' | h' | h' | h' | h' <;>
      (rw [← Equiv.apply_symm_apply ord c, h']; simp [H3, E3])
  have hA_sub : ∀ c : Fin 6, A_of c ⊆ insert s D2 := fun c v hv => by
    by_contra hnv
    have h0 := hSch_out v hnv
    have hpos := card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩; omega
  have hsum_loads : ∑ j : Fin 6, load (ord j) = 12 := by
    have h1 : ∑ j : Fin 6, load (ord j) = ∑ i : Fin 6, load i := Equiv.sum_comp ord load
    have h2 : ∑ i : Fin 6, load i = ∑ v : Fin 13, (Sch v).card := by
      calc _ = ∑ i : Fin 6, ∑ v : Fin 13, if i ∈ Sch v then 1 else 0 := sum_congr rfl fun i _ => by dsimp only [load, A_of]; rw [card_filter]
        _ = ∑ v : Fin 13, ∑ i : Fin 6, if i ∈ Sch v then 1 else 0 := sum_comm
        _ = ∑ v : Fin 13, (Sch v).card := sum_congr rfl fun v _ => by
          rw [← card_filter]; congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    have h3 : ∑ v : Fin 13, (Sch v).card = ∑ v ∈ insert s D2, (Sch v).card :=
      (sum_subset (subset_univ _) fun v _ hv => hSch_out v hv).symm
    have h4 : ∑ v ∈ insert s D2, (Sch v).card = 12 := by
      rw [sum_insert hs_nD2, hSch_s, ← add_sum_erase D2 (fun v => (Sch v).card) hvoD2, hSch_vo]
      have h5 : ∑ v ∈ D2.erase v_out, (Sch v).card = 6 := by
        calc _ = ∑ _v ∈ D2.erase v_out, 2 := sum_congr rfl hSch_d2A
          _ = 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hvoD2, hD2_c]
      omega
    omega
  rw [Fin.sum_univ_six] at hsum_loads
  have hld345_sum : load (ord 3) + load (ord 4) + load (ord 5) = 3 := by
    change load (ord 0) = 3 at hld0; change load (ord 1) = 3 at hld1; change load (ord 2) = 3 at hld2; omega
  have hld4_le1 : load (ord 4) ≤ 1 := by
    change load (ord 4) ≤ load (ord 3) at hld34; change load (ord 5) ≤ load (ord 4) at hld45; omega
  have hld5_le1 : load (ord 5) ≤ 1 := by
    change load (ord 5) ≤ load (ord 4) at hld45; omega
  have hldH3 : ∀ c ∈ H3, load c = 3 := fun c hc => by
    simp only [H3, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl; exact hld0; exact hld1; exact hld2
  have hcut_lo : ∀ v : Fin 13, ∀ c ∈ H3, c ∈ Sch v → ∀ i : Fin 6, load i ≤ 1 → i ∉ Sch v → i ∈ forbid v :=
    fun v c hc hcv i hli hni => by
      obtain ⟨R, hcR, hiR, _, hR⟩ := hcut c i (by have := hldH3 c hc; change load i + 2 ≤ load c; omega)
      exact (hR c hcR v hcv i hiR).resolve_left hni
  have hs_n2 : ord 2 ∉ Sch s := fun hs2 => by
    obtain ⟨hs0, hs1⟩ := hA2_s hs2
    have hsub : H3 ⊆ Sch s := insert_subset hs0 (insert_subset hs1 (singleton_subset_iff.mpr hs2))
    have hEq : Sch s = H3 := (eq_of_subset_of_card_le hsub (by rw [hH3_c, hSch_s])).symm
    have h4f : ord 4 ∈ forbid s := hcut_lo s (ord 0) (mem_insert_self _ _) hs0 (ord 4) hld4_le1 (fun hm => hHE_disj (ord 4) (hEq ▸ hm) (by simp [E3]))
    have h5f : ord 5 ∈ forbid s := hcut_lo s (ord 0) (mem_insert_self _ _) hs0 (ord 5) hld5_le1 (fun hm => hHE_disj (ord 5) (hEq ▸ hm) (by simp [E3]))
    have := card_le_card (insert_subset h4f (singleton_subset_iff.mpr h5f))
    rw [card_pair (by simp [ord.injective.eq_iff]), hforb_s1] at this; omega
  have hs_in_H3 : ∃ c ∈ H3, c ∈ Sch s := by
    by_contra hno; push Not at hno
    have hsub : Sch s ⊆ E3 := fun c hc => (hHE_part c).resolve_left fun hcH => hno c hcH hc
    have hEq : Sch s = E3 := eq_of_subset_of_card_le hsub (by rw [hE3_c, hSch_s])
    have hld3_ge1 : 1 ≤ load (ord 3) := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, hEq.symm ▸ mem_insert_self _ _⟩⟩
    have hld4_ge1 : 1 ≤ load (ord 4) := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, hEq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)⟩⟩
    have hld5_ge1 : 1 ≤ load (ord 5) := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, hEq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩⟩
    have hE3_eq1 : ∀ i ∈ E3, A_of i = {s} := fun i hi => by
      have hld1' : load i ≤ 1 := by
        simp only [E3, mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl | rfl <;> omega
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ s, hEq.symm ▸ hi⟩)) (by rw [card_singleton]; exact hld1')).symm
    have hD2_nE3 : ∀ v ∈ D2, ∀ i ∈ E3, i ∉ Sch v := fun v hv i hi hmem =>
      (fun heq : v = s => hs_nD2 (heq ▸ hv)) (mem_singleton.mp (hE3_eq1 i hi ▸ mem_filter.mpr ⟨mem_univ v, hmem⟩))
    have hD2_forb_E3 : ∀ v ∈ D2, ∀ i ∈ E3, i ∈ forbid v := fun v hv i hi => by
      have hpos : 0 < (Sch v).card := by
        by_cases hvo : v = v_out; rw [hvo, hSch_vo]; decide
        rw [hSch_d2A v (mem_erase.mpr ⟨hvo, hv⟩)]; decide
      obtain ⟨c, hc⟩ := card_pos.mp hpos
      have hcH : c ∈ H3 := (hHE_part c).resolve_right fun hcE => hD2_nE3 v hv c hcE hc
      have hli1 : load i ≤ 1 := by simp only [E3, mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl | rfl <;> omega
      exact hcut_lo v c hcH hc i hli1 (hD2_nE3 v hv i hi)
    have hvo_ncomp : ∀ i : Fin 6, i ∉ E3 → v_out ∉ tOf i := fun i hi => by
      have hsub_vo : Sch v_out ⊆ H3 := fun c hc => (hHE_part c).resolve_right fun hcE => hD2_nE3 v_out hvoD2 c hcE hc
      have heq_vo : Sch v_out = H3 := eq_of_subset_of_card_le hsub_vo (by rw [hH3_c, hSch_vo])
      have hiS : i ∈ Sch v_out := heq_vo.symm ▸ (hHE_part i).resolve_right hi
      exact fun hvt => Finset.disjoint_left.mp (hSch_disj v_out) hiS (hmem_tOf_forb v_out (hD2_sub hvoD2) i hvt)
    exact fano_out6_h1_E3_U4_contra Vout Out hVout_c hOut6 hlin_Out ht_ge2 d3 hd_Out_eq h s v_out hhV hsV hhs hdh_ge3
      D2 hD2_eq hvoD2 hD2_d tOf htOf_Out htOf_inj S6 hS6_tOf N3 hN3_mem forbid hforb_d2_hit E3 hE3_c hD2_forb_E3 hvo_ncomp
  obtain ⟨cs, hcsH, hcsS⟩ := hs_in_H3
  have hno_h_of_forb_D2 : ∀ c : Fin 6, s ∉ tOf c → (∀ v ∈ D2, c ∈ forbid v) → h ∉ tOf c := fun c hns hfc hh => by
    let Oh := Out.filter fun e => h ∈ e
    have hOh_c : Oh.card = d3 h := hd_Out_eq h hhV
    have htc_Oh : tOf c ∈ Oh := mem_filter.mpr ⟨htOf_Out c, hh⟩
    have hOther_ge2 : 2 ≤ (Oh.erase (tOf c)).card := by rw [card_erase_of_mem htc_Oh, hOh_c]; omega
    have hOs_le1 : ((Oh.erase (tOf c)).filter fun e => s ∈ e).card ≤ 1 := by
      have hsub : (Oh.erase (tOf c)).filter (fun e => s ∈ e) ⊆ Out.filter fun e => s ∈ e := fun e he =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_of_mem_erase (mem_filter.mp he).1)).1, (mem_filter.mp he).2⟩
      exact (card_le_card hsub).trans (by rw [hd_Out_eq s hsV, hds1])
    have hrem_pos : 0 < ((Oh.erase (tOf c)).filter fun e => s ∉ e).card := by
      have := card_filter_add_card_filter_not (s := Oh.erase (tOf c)) (fun e => s ∈ e); omega
    obtain ⟨e', he'⟩ := card_pos.mp hrem_pos
    have he'_er := (mem_filter.mp he').1
    have he'_ne : e' ≠ tOf c := (mem_erase.mp he'_er).1
    have he'_Out : e' ∈ Out := (mem_filter.mp (mem_of_mem_erase he'_er)).1
    have hh_e' : h ∈ e' := (mem_filter.mp (mem_of_mem_erase he'_er)).2
    have hs_ne' : s ∉ e' := (mem_filter.mp he').2
    have hpos_z : 0 < ((e' ∩ Vout).erase h).card := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨hh_e', hhV⟩)]; have := ht_ge2 e' he'_Out; omega
    obtain ⟨z, hz⟩ := card_pos.mp hpos_z
    have hzh : z ≠ h := (mem_erase.mp hz).1
    have hze' : z ∈ e' := (mem_inter.mp (mem_erase.mp hz).2).1
    have hzV : z ∈ Vout := (mem_inter.mp (mem_erase.mp hz).2).2
    have hzs : z ≠ s := fun heq => hs_ne' (heq ▸ hze')
    have hzD2 : z ∈ D2 := hD2_eq.symm ▸ mem_sdiff.mpr ⟨hzV, by simp [hzh, hzs]⟩
    have hzn_c : z ∉ tOf c := fun hzc => by
      have hsub : ({h, z} : Finset (Fin 13)) ⊆ e' ∩ tOf c :=
        insert_subset (mem_inter.mpr ⟨hh_e', hh⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hze', hzc⟩))
      have := (card_le_card hsub).trans (hlin_Out e' he'_Out (tOf c) (htOf_Out c) he'_ne)
      rw [card_pair hzh.symm] at this; omega
    have hh_N3z : h ∈ N3 z := (hN3_mem z hzV h).mpr ⟨hzh.symm, e', he'_Out, hze', hh_e'⟩
    exact hforb_d2_hit z hzD2 c hzn_c ⟨h, mem_inter.mpr ⟨hh_N3z, hS6_tOf c hh⟩⟩ (hfc z hzD2)
  have hcontra_tri : ∀ c : Fin 6, c ∈ H3 → h ∈ tOf c → ∀ u1 u2 : Fin 13, u1 ∈ D2 → u2 ∈ D2.erase v_out →
      u1 ≠ u2 → u1 ∈ tOf c → c ∈ Sch u2 → (∃ e ∈ Out, u1 ∈ e ∧ u2 ∈ e) → (∃ e ∈ Out, h ∈ e ∧ u2 ∈ e) → False := by
    intro c hcH hhc u1 u2 hu1D2 hu2_er hu12 hu1c hcu2 ⟨e12, he12Out, hu1e, hu2e⟩ ⟨eh2, heh2Out, hhe2, hu2eh⟩
    have hu2D2 : u2 ∈ D2 := mem_of_mem_erase hu2_er
    have hu2nt : u2 ∉ tOf c := fun h' => Finset.disjoint_left.mp (hSch_disj u2) hcu2 (hmem_tOf_forb u2 (hD2_sub hu2D2) c h')
    have hu1_N3 : u1 ∈ N3 u2 := (hN3_mem u2 (hD2_sub hu2D2) u1).mpr ⟨hu12, e12, he12Out, hu2e, hu1e⟩
    have hh_N3 : h ∈ N3 u2 := (hN3_mem u2 (hD2_sub hu2D2) h).mpr ⟨fun heq => hh_nD2 (heq ▸ hu2D2), eh2, heh2Out, hu2eh, hhe2⟩
    have hhu1 : h ≠ u1 := fun heq => hh_nD2 (heq ▸ hu1D2)
    have hsub2 : ({h, u1} : Finset (Fin 13)) ⊆ N3 u2 ∩ S6 c :=
      insert_subset (mem_inter.mpr ⟨hh_N3, hS6_tOf c hhc⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu1_N3, hS6_tOf c hu1c⟩))
    have hc2 := card_le_card hsub2; rw [card_pair hhu1] at hc2
    have hav := havail_ge u2 (mem_insert_of_mem hu2D2) c hu2nt; rw [hD2_d u2 hu2D2] at hav
    have hle3 : avail u2 c ≤ 3 := by
      simp only [H3, mem_insert, mem_singleton] at hcH
      rcases hcH with rfl | rfl | rfl
      · exact hhi_no4_d2A 0 (by decide) u2 hu2_er hcu2
      · exact hhi_no4_d2A 1 (by decide) u2 hu2_er hcu2
      · exact hhi_no4_d2A 2 (by decide) u2 hu2_er hcu2
    omega
  have hld3_12 : load (ord 3) = 1 ∨ load (ord 3) = 2 := by
    change load (ord 3) ≤ 2 at hld3; change load (ord 4) ≤ load (ord 3) at hld34; change load (ord 5) ≤ load (ord 4) at hld45; omega
  rcases hld3_12 with hld3_1 | hld3_2
  · have hldE3_1 : ∀ i ∈ E3, load i = 1 := fun i hi => by
      change load (ord 4) ≤ load (ord 3) at hld34; change load (ord 5) ≤ load (ord 4) at hld45
      simp only [E3, mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl | rfl <;> omega
    have hE3_ns_le1 : (E3.filter fun i => i ∉ Sch s).card ≤ 1 := by
      have hsub : E3.filter (fun i => i ∉ Sch s) ⊆ forbid s := fun i hi =>
        hcut_lo s cs hcsH hcsS i (by rw [hldE3_1 i (mem_filter.mp hi).1]) (mem_filter.mp hi).2
      exact (card_le_card hsub).trans (le_of_eq hforb_s1)
    have hE3_ns_pos : 0 < (E3.filter fun i => i ∉ Sch s).card := by
      by_contra h0; push Not at h0
      have hsub : E3 ⊆ Sch s := fun i hi => by
        by_contra hni
        have : 0 < (E3.filter fun j => j ∉ Sch s).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hni⟩⟩
        omega
      have hsub4 : insert cs E3 ⊆ Sch s := insert_subset hcsS hsub
      have hc := card_le_card hsub4
      rw [card_insert_of_notMem (hHE_disj cs hcsH), hE3_c, hSch_s] at hc; omega
    have hE3_ns_eq1 : (E3.filter fun i => i ∉ Sch s).card = 1 := by omega
    obtain ⟨cx, hcx_eq⟩ := card_eq_one.mp hE3_ns_eq1
    have hcx_m : cx ∈ E3.filter fun i => i ∉ Sch s := hcx_eq ▸ mem_singleton_self cx
    have hcxE : cx ∈ E3 := (mem_filter.mp hcx_m).1
    have hcx_ns : cx ∉ Sch s := (mem_filter.mp hcx_m).2
    have hcx_forb_s : cx ∈ forbid s := hcut_lo s cs hcsH hcsS cx (by rw [hldE3_1 cx hcxE]) hcx_ns
    have hforb_s_eq : forbid s = {cx} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcx_forb_s) (by rw [card_singleton, hforb_s1])).symm
    have hs_in_cx : s ∈ tOf cx := by
      obtain ⟨es, hes⟩ := card_pos.mp (by rw [hd_Out_eq s hsV, hds1]; decide : 0 < (Out.filter fun e => s ∈ e).card)
      obtain ⟨is, _, his⟩ := mem_image.mp (himg_tOf.symm ▸ (mem_filter.mp hes).1)
      have hisf := hmem_tOf_forb s hsV is (his ▸ (mem_filter.mp hes).2)
      rw [hforb_s_eq] at hisf; rw [mem_singleton.mp hisf] at his; exact his ▸ (mem_filter.mp hes).2
    have hs_not_other : ∀ c : Fin 6, c ≠ cx → s ∉ tOf c := fun c hc hsc => by
      have hcf := hmem_tOf_forb s hsV c hsc; rw [hforb_s_eq] at hcf; exact hc (mem_singleton.mp hcf)
    have her_c2 : (E3.erase cx).card = 2 := by rw [card_erase_of_mem hcxE, hE3_c]
    obtain ⟨ea, eb, heab, her_eq⟩ := card_eq_two.mp her_c2
    have hea_er : ea ∈ E3.erase cx := her_eq ▸ mem_insert_self ea {eb}
    have heb_er : eb ∈ E3.erase cx := her_eq ▸ mem_insert_of_mem (mem_singleton_self eb)
    have heaE : ea ∈ E3 := mem_of_mem_erase hea_er; have hea_ne : ea ≠ cx := (mem_erase.mp hea_er).1
    have hebE : eb ∈ E3 := mem_of_mem_erase heb_er; have heb_ne : eb ≠ cx := (mem_erase.mp heb_er).1
    have hea_s : ea ∈ Sch s := by by_contra hni; exact hea_ne (mem_singleton.mp (hcx_eq ▸ mem_filter.mpr ⟨heaE, hni⟩))
    have heb_s : eb ∈ Sch s := by by_contra hni; exact heb_ne (mem_singleton.mp (hcx_eq ▸ mem_filter.mpr ⟨hebE, hni⟩))
    have hA_ea : A_of ea = {s} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ s, hea_s⟩))
      (by rw [card_singleton]; exact le_of_eq (hldE3_1 ea heaE))).symm
    have hA_eb : A_of eb = {s} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ s, heb_s⟩))
      (by rw [card_singleton]; exact le_of_eq (hldE3_1 eb hebE))).symm
    obtain ⟨ux, hux_eq⟩ := card_eq_one.mp (hldE3_1 cx hcxE)
    have hux_in : cx ∈ Sch ux := (mem_filter.mp (show ux ∈ A_of cx from hux_eq ▸ mem_singleton_self ux)).2
    have hux_ne_s : ux ≠ s := fun heq => hcx_ns (heq ▸ hux_in)
    have huxD2 : ux ∈ D2 := (mem_insert.mp (hA_sub cx (show ux ∈ A_of cx from hux_eq ▸ mem_singleton_self ux))).resolve_left hux_ne_s
    have hD2_nea : ∀ v ∈ D2, ea ∉ Sch v := fun v hv hm => (fun heq : v = s => hs_nD2 (heq ▸ hv)) (mem_singleton.mp (hA_ea ▸ mem_filter.mpr ⟨mem_univ v, hm⟩))
    have hD2_neb : ∀ v ∈ D2, eb ∉ Sch v := fun v hv hm => (fun heq : v = s => hs_nD2 (heq ▸ hv)) (mem_singleton.mp (hA_eb ▸ mem_filter.mpr ⟨mem_univ v, hm⟩))
    have hD2_in_H3 : ∀ v ∈ D2, ∃ c ∈ H3, c ∈ Sch v := fun v hv => by
      by_contra hno; push Not at hno
      have hsub : Sch v ⊆ {cx} := fun c hc => by
        have hcE : c ∈ E3 := (hHE_part c).resolve_left fun hcH => hno c hcH hc
        by_contra hncx
        have hcer : c ∈ E3.erase cx := mem_erase.mpr ⟨mem_singleton.not.mp hncx, hcE⟩
        rw [her_eq] at hcer; simp only [mem_insert, mem_singleton] at hcer
        rcases hcer with rfl | rfl; exact hD2_nea v hv hc; exact hD2_neb v hv hc
      have hle := card_le_card hsub; rw [card_singleton] at hle
      by_cases hvo : v = v_out; rw [hvo, hSch_vo] at hle; omega
      rw [hSch_d2A v (mem_erase.mpr ⟨hvo, hv⟩)] at hle; omega
    have hea_forb : ∀ v ∈ D2, ea ∈ forbid v := fun v hv => by
      obtain ⟨c, hcH, hcv⟩ := hD2_in_H3 v hv; exact hcut_lo v c hcH hcv ea (le_of_eq (hldE3_1 ea heaE)) (hD2_nea v hv)
    have heb_forb : ∀ v ∈ D2, eb ∈ forbid v := fun v hv => by
      obtain ⟨c, hcH, hcv⟩ := hD2_in_H3 v hv; exact hcut_lo v c hcH hcv eb (le_of_eq (hldE3_1 eb hebE)) (hD2_neb v hv)
    have hcx_forb : ∀ v ∈ D2.erase ux, cx ∈ forbid v := fun v hv => by
      have hvD2 := mem_of_mem_erase hv; have hvne := (mem_erase.mp hv).1
      obtain ⟨c, hcH, hcv⟩ := hD2_in_H3 v hvD2
      exact hcut_lo v c hcH hcv cx (le_of_eq (hldE3_1 cx hcxE)) (fun hm => hvne (mem_singleton.mp (hux_eq ▸ mem_filter.mpr ⟨mem_univ v, hm⟩)))
    have hh_nea : h ∉ tOf ea := hno_h_of_forb_D2 ea (hs_not_other ea hea_ne) hea_forb
    have hh_neb : h ∉ tOf eb := hno_h_of_forb_D2 eb (hs_not_other eb heb_ne) heb_forb
    have hea_sub_D2 : tOf ea ∩ Vout ⊆ D2 := fun v hv =>
      hD2_eq.symm ▸ mem_sdiff.mpr ⟨(mem_inter.mp hv).2, by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h' => hh_nea (h' ▸ (mem_inter.mp hv).1), fun h' => hs_not_other ea hea_ne (h' ▸ (mem_inter.mp hv).1)⟩⟩
    have heb_sub_D2 : tOf eb ∩ Vout ⊆ D2 := fun v hv =>
      hD2_eq.symm ▸ mem_sdiff.mpr ⟨(mem_inter.mp hv).2, by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h' => hh_neb (h' ▸ (mem_inter.mp hv).1), fun h' => hs_not_other eb heb_ne (h' ▸ (mem_inter.mp hv).1)⟩⟩
    have hea_disj_eb : Disjoint (tOf ea ∩ Vout) (tOf eb ∩ Vout) := by
      by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨p, hpa, hpb⟩ := hnd
      have hpD2 : p ∈ D2 := hea_sub_D2 hpa
      have hpos_q : 0 < ((tOf eb ∩ Vout).erase p).card := by rw [card_erase_of_mem hpb]; have := ht_ge2 _ (htOf_Out eb); omega
      obtain ⟨q, hq⟩ := card_pos.mp hpos_q
      have hqp : q ≠ p := (mem_erase.mp hq).1; have hqb := (mem_erase.mp hq).2; have hqD2 := heb_sub_D2 hqb
      have hqna : q ∉ tOf ea := fun hqa => by
        have hsub : ({p, q} : Finset (Fin 13)) ⊆ tOf ea ∩ tOf eb :=
          insert_subset (mem_inter.mpr ⟨(mem_inter.mp hpa).1, (mem_inter.mp hpb).1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hqa, (mem_inter.mp hqb).1⟩))
        have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out ea) _ (htOf_Out eb) (fun h' => heab (htOf_inj h')))
        rw [card_pair hqp.symm] at this; omega
      have hp_N3q : p ∈ N3 q := (hN3_mem q (hD2_sub hqD2) p).mpr ⟨hqp.symm, tOf eb, htOf_Out eb, (mem_inter.mp hqb).1, (mem_inter.mp hpb).1⟩
      exact hforb_d2_hit q hqD2 ea hqna ⟨p, mem_inter.mpr ⟨hp_N3q, hS6_tOf ea (mem_inter.mp hpa).1⟩⟩ (hea_forb q hqD2)
    have hea_c2 : (tOf ea ∩ Vout).card = 2 := by
      have h1 := ht_ge2 _ (htOf_Out ea); have h2 := ht_ge2 _ (htOf_Out eb)
      have hu := card_union_of_disjoint hea_disj_eb
      have hle := card_le_card (union_subset hea_sub_D2 heb_sub_D2); rw [hD2_c] at hle; omega
    have heb_c2 : (tOf eb ∩ Vout).card = 2 := by
      have h1 := ht_ge2 _ (htOf_Out ea); have h2 := ht_ge2 _ (htOf_Out eb)
      have hu := card_union_of_disjoint hea_disj_eb
      have hle := card_le_card (union_subset hea_sub_D2 heb_sub_D2); rw [hD2_c] at hle; omega
    have hD2_un : (tOf ea ∩ Vout) ∪ (tOf eb ∩ Vout) = D2 :=
      eq_of_subset_of_card_le (union_subset hea_sub_D2 heb_sub_D2) (by rw [card_union_of_disjoint hea_disj_eb, hea_c2, heb_c2, hD2_c])
    have hpart_ux : ∃ (e1 e2 : Fin 6), e1 ∈ ({ea, eb} : Finset (Fin 6)) ∧ e2 ∈ ({ea, eb} : Finset (Fin 6)) ∧ e1 ≠ e2 ∧
        ux ∈ tOf e1 ∩ Vout := by
      rcases mem_union.mp (hD2_un.symm ▸ huxD2) with h1 | h2
      · exact ⟨ea, eb, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _), heab, h1⟩
      · exact ⟨eb, ea, mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _, heab.symm, h2⟩
    obtain ⟨e1, e2, he1_m, he2_m, he12, hux_e1⟩ := hpart_ux
    have he1_c2 : (tOf e1 ∩ Vout).card = 2 := by simp only [mem_insert, mem_singleton] at he1_m; rcases he1_m with rfl | rfl; exact hea_c2; exact heb_c2
    have he2_c2 : (tOf e2 ∩ Vout).card = 2 := by simp only [mem_insert, mem_singleton] at he2_m; rcases he2_m with rfl | rfl; exact hea_c2; exact heb_c2
    have he1_ne_cx : e1 ≠ cx := by simp only [mem_insert, mem_singleton] at he1_m; rcases he1_m with rfl | rfl; exact hea_ne; exact heb_ne
    have he2_ne_cx : e2 ≠ cx := by simp only [mem_insert, mem_singleton] at he2_m; rcases he2_m with rfl | rfl; exact hea_ne; exact heb_ne
    have he12_disj : Disjoint (tOf e1 ∩ Vout) (tOf e2 ∩ Vout) := by
      simp only [mem_insert, mem_singleton] at he1_m he2_m
      rcases he1_m with rfl | rfl <;> rcases he2_m with rfl | rfl
      · exact absurd rfl he12
      · exact hea_disj_eb
      · exact hea_disj_eb.symm
      · exact absurd rfl he12
    have hD2_e12 : (tOf e1 ∩ Vout) ∪ (tOf e2 ∩ Vout) = D2 := by
      simp only [mem_insert, mem_singleton] at he1_m he2_m
      rcases he1_m with rfl | rfl <;> rcases he2_m with rfl | rfl
      · exact absurd rfl he12
      · exact hD2_un
      · rw [union_comm]; exact hD2_un
      · exact absurd rfl he12
    have hy_c1 : ((tOf e1 ∩ Vout).erase ux).card = 1 := by rw [card_erase_of_mem hux_e1, he1_c2]
    obtain ⟨y, hy_eq⟩ := card_eq_one.mp hy_c1
    have hy_er : y ∈ (tOf e1 ∩ Vout).erase ux := hy_eq ▸ mem_singleton_self y
    have hy_ne_ux : y ≠ ux := (mem_erase.mp hy_er).1
    have hy_e1 : y ∈ tOf e1 ∩ Vout := (mem_erase.mp hy_er).2
    have hyD2 : y ∈ D2 := hD2_e12 ▸ mem_union_left _ hy_e1
    obtain ⟨z, w, hzw, he2_eq⟩ := card_eq_two.mp he2_c2
    have hz_e2 : z ∈ tOf e2 ∩ Vout := he2_eq ▸ mem_insert_self z {w}
    have hw_e2 : w ∈ tOf e2 ∩ Vout := he2_eq ▸ mem_insert_of_mem (mem_singleton_self w)
    have hzD2 : z ∈ D2 := hD2_e12 ▸ mem_union_right _ hz_e2
    have hwD2 : w ∈ D2 := hD2_e12 ▸ mem_union_right _ hw_e2
    have hz_ne_ux : z ≠ ux := fun h' => Finset.disjoint_left.mp he12_disj (h' ▸ hux_e1) hz_e2
    have hw_ne_ux : w ≠ ux := fun h' => Finset.disjoint_left.mp he12_disj (h' ▸ hux_e1) hw_e2
    have hux_ncx : ux ∉ tOf cx := fun huxc => by
      have hync : y ∉ tOf cx := fun hyc => by
        have hsub : ({ux, y} : Finset (Fin 13)) ⊆ tOf e1 ∩ tOf cx :=
          insert_subset (mem_inter.mpr ⟨(mem_inter.mp hux_e1).1, huxc⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hy_e1).1, hyc⟩))
        have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out e1) _ (htOf_Out cx) (fun h' => he1_ne_cx (htOf_inj h')))
        rw [card_pair hy_ne_ux.symm] at this; omega
      have hux_N3y : ux ∈ N3 y := (hN3_mem y (hD2_sub hyD2) ux).mpr ⟨hy_ne_ux.symm, tOf e1, htOf_Out e1, (mem_inter.mp hy_e1).1, (mem_inter.mp hux_e1).1⟩
      exact hforb_d2_hit y hyD2 cx hync ⟨ux, mem_inter.mpr ⟨hux_N3y, hS6_tOf cx huxc⟩⟩ (hcx_forb y (mem_erase.mpr ⟨hy_ne_ux, hyD2⟩))
    have hz_ncx : z ∉ tOf cx := fun hzc => by
      have hwnc : w ∉ tOf cx := fun hwc => by
        have hsub : ({z, w} : Finset (Fin 13)) ⊆ tOf e2 ∩ tOf cx :=
          insert_subset (mem_inter.mpr ⟨(mem_inter.mp hz_e2).1, hzc⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw_e2).1, hwc⟩))
        have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out e2) _ (htOf_Out cx) (fun h' => he2_ne_cx (htOf_inj h')))
        rw [card_pair hzw] at this; omega
      have hz_N3w : z ∈ N3 w := (hN3_mem w (hD2_sub hwD2) z).mpr ⟨hzw, tOf e2, htOf_Out e2, (mem_inter.mp hw_e2).1, (mem_inter.mp hz_e2).1⟩
      exact hforb_d2_hit w hwD2 cx hwnc ⟨z, mem_inter.mpr ⟨hz_N3w, hS6_tOf cx hzc⟩⟩ (hcx_forb w (mem_erase.mpr ⟨hw_ne_ux, hwD2⟩))
    have hw_ncx : w ∉ tOf cx := fun hwc => by
      have hw_N3z : w ∈ N3 z := (hN3_mem z (hD2_sub hzD2) w).mpr ⟨hzw.symm, tOf e2, htOf_Out e2, (mem_inter.mp hz_e2).1, (mem_inter.mp hw_e2).1⟩
      exact hforb_d2_hit z hzD2 cx hz_ncx ⟨w, mem_inter.mpr ⟨hw_N3z, hS6_tOf cx hwc⟩⟩ (hcx_forb z (mem_erase.mpr ⟨hz_ne_ux, hzD2⟩))
    have hh_ncx : h ∉ tOf cx := fun hhc => by
      have hz_nh : ∀ e ∈ Out, h ∈ e → z ∉ e := fun e heOut hhe hze =>
        hforb_d2_hit z hzD2 cx hz_ncx ⟨h, mem_inter.mpr ⟨(hN3_mem z (hD2_sub hzD2) h).mpr ⟨fun h' => hh_nD2 (h' ▸ hzD2), e, heOut, hze, hhe⟩, hS6_tOf cx hhc⟩⟩
          (hcx_forb z (mem_erase.mpr ⟨hz_ne_ux, hzD2⟩))
      have hw_nh : ∀ e ∈ Out, h ∈ e → w ∉ e := fun e heOut hhe hwe =>
        hforb_d2_hit w hwD2 cx hw_ncx ⟨h, mem_inter.mpr ⟨(hN3_mem w (hD2_sub hwD2) h).mpr ⟨fun h' => hh_nD2 (h' ▸ hwD2), e, heOut, hwe, hhe⟩, hS6_tOf cx hhc⟩⟩
          (hcx_forb w (mem_erase.mpr ⟨hw_ne_ux, hwD2⟩))
      have hy_nh_other : ∀ e ∈ Out, e ≠ tOf cx → h ∈ e → y ∉ e := fun e heOut hne hhe hye => by
        by_cases hyc : y ∈ tOf cx
        · have hsub : ({h, y} : Finset (Fin 13)) ⊆ e ∩ tOf cx :=
            insert_subset (mem_inter.mpr ⟨hhe, hhc⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hye, hyc⟩))
          have := (card_le_card hsub).trans (hlin_Out e heOut _ (htOf_Out cx) hne)
          rw [card_pair (fun h' : h = y => hh_nD2 (h'.symm ▸ hyD2))] at this; omega
        · exact hforb_d2_hit y hyD2 cx hyc ⟨h, mem_inter.mpr ⟨(hN3_mem y (hD2_sub hyD2) h).mpr ⟨fun h' => hh_nD2 (h' ▸ hyD2), e, heOut, hye, hhe⟩, hS6_tOf cx hhc⟩⟩
            (hcx_forb y (mem_erase.mpr ⟨hy_ne_ux, hyD2⟩))
      let Oh := (Out.filter fun e => h ∈ e).erase (tOf cx)
      have hOh_ge2 : 2 ≤ Oh.card := by rw [card_erase_of_mem (mem_filter.mpr ⟨htOf_Out cx, hhc⟩), hd_Out_eq h hhV]; omega
      obtain ⟨eA, heA, eB, heB, heAB⟩ := one_lt_card.mp (by omega : 1 < Oh.card)
      have heA_ne := (mem_erase.mp heA).1; have heA_Out := (mem_filter.mp (mem_of_mem_erase heA)).1; have hhA := (mem_filter.mp (mem_of_mem_erase heA)).2
      have heB_ne := (mem_erase.mp heB).1; have heB_Out := (mem_filter.mp (mem_of_mem_erase heB)).1; have hhB := (mem_filter.mp (mem_of_mem_erase heB)).2
      have hux_in_e : ∀ e ∈ Out, e ≠ tOf cx → h ∈ e → ux ∈ e := fun e heOut hne hhe => by
        have hpos : 0 < ((e ∩ Vout).erase h).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨hhe, hhV⟩)]; have := ht_ge2 e heOut; omega
        obtain ⟨q, hq⟩ := card_pos.mp hpos
        have hqh := (mem_erase.mp hq).1; have hqe := (mem_inter.mp (mem_erase.mp hq).2).1; have hqV := (mem_inter.mp (mem_erase.mp hq).2).2
        have hqs : q ≠ s := fun h' => by
          obtain ⟨ic, _, hic⟩ := mem_image.mp (himg_tOf.symm ▸ heOut)
          have : ic = cx := by by_contra hne'; exact hs_not_other ic hne' (hic.symm ▸ h' ▸ hqe)
          exact hne (hic.symm.trans (congrArg tOf this))
        have hqD2 : q ∈ D2 := hD2_eq.symm ▸ mem_sdiff.mpr ⟨hqV, by simp [hqh, hqs]⟩
        rcases mem_union.mp (hD2_e12.symm ▸ hqD2) with h1 | h2
        · by_cases hqu : q = ux; exact hqu ▸ hqe
          have hqy : q = y := mem_singleton.mp (hy_eq ▸ mem_erase.mpr ⟨hqu, h1⟩)
          exact absurd (hqy ▸ hqe) (hy_nh_other e heOut hne hhe)
        · rw [he2_eq] at h2; simp only [mem_insert, mem_singleton] at h2
          rcases h2 with rfl | rfl; exact absurd hqe (hz_nh e heOut hhe); exact absurd hqe (hw_nh e heOut hhe)
      have hsub : ({h, ux} : Finset (Fin 13)) ⊆ eA ∩ eB :=
        insert_subset (mem_inter.mpr ⟨hhA, hhB⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hux_in_e eA heA_Out heA_ne hhA, hux_in_e eB heB_Out heB_ne hhB⟩))
      have := (card_le_card hsub).trans (hlin_Out eA heA_Out eB heB_Out heAB)
      rw [card_pair (fun h' : h = ux => hh_nD2 (h'.symm ▸ huxD2))] at this; omega
    have hH3_has_h : ∀ c ∈ H3, h ∈ tOf c := by
      have hsub : Out.filter (fun e => h ∈ e) ⊆ H3.image tOf := fun e he => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp (himg_tOf.symm ▸ (mem_filter.mp he).1)
        refine mem_image.mpr ⟨i, (hHE_part i).resolve_right fun hiE => ?_, rfl⟩
        by_cases hicx : i = cx; exact hh_ncx (hicx ▸ (mem_filter.mp he).2)
        have hier : i ∈ E3.erase cx := mem_erase.mpr ⟨hicx, hiE⟩
        rw [her_eq] at hier; simp only [mem_insert, mem_singleton] at hier
        rcases hier with rfl | rfl; exact hh_nea (mem_filter.mp he).2; exact hh_neb (mem_filter.mp he).2
      have hEq : Out.filter (fun e => h ∈ e) = H3.image tOf := eq_of_subset_of_card_le hsub
        (by rw [card_image_of_injective _ htOf_inj, hH3_c, hd_Out_eq h hhV]; exact hdh_ge3)
      intro c hc; exact (mem_filter.mp (show tOf c ∈ Out.filter (fun e => h ∈ e) from hEq.symm ▸ mem_image_of_mem tOf hc)).2
    have hex_cz : ∃ cz ∈ H3, z ∈ tOf cz := by
      have hz_f : (Out.filter fun e => z ∈ e).card = 2 := by rw [hd_Out_eq z (hD2_sub hzD2), hD2_d z hzD2]
      have hpos : 0 < ((Out.filter fun e => z ∈ e).erase (tOf e2)).card := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨htOf_Out e2, (mem_inter.mp hz_e2).1⟩), hz_f]; decide
      obtain ⟨e, he⟩ := card_pos.mp hpos
      have hene := (mem_erase.mp he).1; have heOut := (mem_filter.mp (mem_of_mem_erase he)).1; have hze := (mem_filter.mp (mem_of_mem_erase he)).2
      obtain ⟨cz, _, rfl⟩ := mem_image.mp (himg_tOf.symm ▸ heOut)
      refine ⟨cz, (hHE_part cz).resolve_right fun hE => ?_, hze⟩
      by_cases hcx' : cz = cx; exact hz_ncx (hcx' ▸ hze)
      have hcer : cz ∈ E3.erase cx := mem_erase.mpr ⟨hcx', hE⟩; rw [her_eq] at hcer
      simp only [mem_insert, mem_singleton] at hcer
      have hz_ne1 : z ∉ tOf e1 := fun h1 => Finset.disjoint_left.mp he12_disj (mem_inter.mpr ⟨h1, hD2_sub hzD2⟩) hz_e2
      rcases hcer with rfl | rfl
      · simp only [mem_insert, mem_singleton] at he1_m he2_m
        rcases he1_m with h1' | h1' <;> rcases he2_m with h2' | h2'
        · exact he12 (h1'.trans h2'.symm)
        · exact hz_ne1 (h1' ▸ hze)
        · exact hene (congrArg tOf h2'.symm)
        · exact he12 (h1'.trans h2'.symm)
      · simp only [mem_insert, mem_singleton] at he1_m he2_m
        rcases he1_m with h1' | h1' <;> rcases he2_m with h2' | h2'
        · exact he12 (h1'.trans h2'.symm)
        · exact hene (congrArg tOf h2'.symm)
        · exact hz_ne1 (h1' ▸ hze)
        · exact he12 (h1'.trans h2'.symm)
    have hex_cw : ∃ cw ∈ H3, w ∈ tOf cw := by
      have hw_f : (Out.filter fun e => w ∈ e).card = 2 := by rw [hd_Out_eq w (hD2_sub hwD2), hD2_d w hwD2]
      have hpos : 0 < ((Out.filter fun e => w ∈ e).erase (tOf e2)).card := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨htOf_Out e2, (mem_inter.mp hw_e2).1⟩), hw_f]; decide
      obtain ⟨e, he⟩ := card_pos.mp hpos
      have hene := (mem_erase.mp he).1; have heOut := (mem_filter.mp (mem_of_mem_erase he)).1; have hwe := (mem_filter.mp (mem_of_mem_erase he)).2
      obtain ⟨cw, _, rfl⟩ := mem_image.mp (himg_tOf.symm ▸ heOut)
      refine ⟨cw, (hHE_part cw).resolve_right fun hE => ?_, hwe⟩
      by_cases hcx' : cw = cx; exact hw_ncx (hcx' ▸ hwe)
      have hcer : cw ∈ E3.erase cx := mem_erase.mpr ⟨hcx', hE⟩; rw [her_eq] at hcer
      simp only [mem_insert, mem_singleton] at hcer
      have hw_ne1 : w ∉ tOf e1 := fun h1 => Finset.disjoint_left.mp he12_disj (mem_inter.mpr ⟨h1, hD2_sub hwD2⟩) hw_e2
      rcases hcer with rfl | rfl
      · simp only [mem_insert, mem_singleton] at he1_m he2_m
        rcases he1_m with h1' | h1' <;> rcases he2_m with h2' | h2'
        · exact he12 (h1'.trans h2'.symm)
        · exact hw_ne1 (h1' ▸ hwe)
        · exact hene (congrArg tOf h2'.symm)
        · exact he12 (h1'.trans h2'.symm)
      · simp only [mem_insert, mem_singleton] at he1_m he2_m
        rcases he1_m with h1' | h1' <;> rcases he2_m with h2' | h2'
        · exact he12 (h1'.trans h2'.symm)
        · exact hene (congrArg tOf h2'.symm)
        · exact hw_ne1 (h1' ▸ hwe)
        · exact he12 (h1'.trans h2'.symm)
    obtain ⟨cz, hczH, hzcz⟩ := hex_cz
    obtain ⟨cw, hcwH, hwcw⟩ := hex_cw
    have hczw : cz ≠ cw := fun heq => by
      have hsub : ({z, w} : Finset (Fin 13)) ⊆ tOf cz ∩ tOf e2 :=
        insert_subset (mem_inter.mpr ⟨hzcz, (mem_inter.mp hz_e2).1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨heq ▸ hwcw, (mem_inter.mp hw_e2).1⟩))
      have hne : tOf cz ≠ tOf e2 := fun h' => hHE_disj cz hczH (by
        have heq2 := htOf_inj h'; subst heq2; simp only [mem_insert, mem_singleton] at he2_m; rcases he2_m with rfl | rfl; exact heaE; exact hebE)
      have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out cz) _ (htOf_Out e2) hne); rw [card_pair hzw] at this; omega
    have hw_nE3 : ∀ i ∈ E3, i ∉ Sch w := fun i hi hm => by
      by_cases hicx : i = cx
      · exact hw_ne_ux (mem_singleton.mp (hux_eq ▸ mem_filter.mpr ⟨mem_univ w, hicx ▸ hm⟩))
      · have hier := mem_erase.mpr ⟨hicx, hi⟩; rw [her_eq] at hier; simp only [mem_insert, mem_singleton] at hier
        rcases hier with rfl | rfl; exact hD2_nea w hwD2 hm; exact hD2_neb w hwD2 hm
    have hw_sub : Sch w ⊆ H3.erase cw := fun c hc =>
      mem_erase.mpr ⟨fun h' => Finset.disjoint_left.mp (hSch_disj w) (h' ▸ hc) (hmem_tOf_forb w (hD2_sub hwD2) cw hwcw),
        (hHE_part c).resolve_right fun hE => hw_nE3 c hE hc⟩
    have hw_nvo : w ≠ v_out := fun h' => by
      have := card_le_card hw_sub; rw [h', hSch_vo, card_erase_of_mem hcwH, hH3_c] at this; omega
    have hw_eq_er : Sch w = H3.erase cw := eq_of_subset_of_card_le hw_sub
      (by rw [card_erase_of_mem hcwH, hH3_c, hSch_d2A w (mem_erase.mpr ⟨hw_nvo, hwD2⟩)])
    exact hcontra_tri cz hczH (hH3_has_h cz hczH) z w hzD2 (mem_erase.mpr ⟨hw_nvo, hwD2⟩) hzw hzcz
      (hw_eq_er.symm ▸ mem_erase.mpr ⟨hczw, hczH⟩)
      ⟨tOf e2, htOf_Out e2, (mem_inter.mp hz_e2).1, (mem_inter.mp hw_e2).1⟩
      ⟨tOf cw, htOf_Out cw, hH3_has_h cw hcwH, hwcw⟩
  · have hld4_1 : load (ord 4) = 1 := by
      change load (ord 4) ≤ load (ord 3) at hld34; change load (ord 5) ≤ load (ord 4) at hld45; omega
    have hld5_0 : load (ord 5) = 0 := by
      change load (ord 4) ≤ load (ord 3) at hld34; change load (ord 5) ≤ load (ord 4) at hld45; omega
    have hA5_empty : ∀ v : Fin 13, ord 5 ∉ Sch v := fun v hv => by
      have : 0 < load (ord 5) := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩; omega
    have h5_forb_s : ord 5 ∈ forbid s := hcut_lo s cs hcsH hcsS (ord 5) (by omega) (hA5_empty s)
    have hforb_s_eq : forbid s = {ord 5} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr h5_forb_s) (by rw [card_singleton, hforb_s1])).symm
    have hs_in5 : s ∈ tOf (ord 5) := by
      obtain ⟨es, hes⟩ := card_pos.mp (by rw [hd_Out_eq s hsV, hds1]; decide : 0 < (Out.filter fun e => s ∈ e).card)
      obtain ⟨is, _, his⟩ := mem_image.mp (himg_tOf.symm ▸ (mem_filter.mp hes).1)
      have hisf := hmem_tOf_forb s hsV is (his ▸ (mem_filter.mp hes).2)
      rw [hforb_s_eq] at hisf; rw [mem_singleton.mp hisf] at his; exact his ▸ (mem_filter.mp hes).2
    have hs_not_other : ∀ c : Fin 6, c ≠ ord 5 → s ∉ tOf c := fun c hc hsc => by
      have hcf := hmem_tOf_forb s hsV c hsc; rw [hforb_s_eq] at hcf; exact hc (mem_singleton.mp hcf)
    have h4_in_s : ord 4 ∈ Sch s := by
      by_contra h4ns
      have h4f := hcut_lo s cs hcsH hcsS (ord 4) (by omega) h4ns
      rw [hforb_s_eq] at h4f; exact absurd (ord.injective (mem_singleton.mp h4f)) (by decide)
    have hA4_eq : A_of (ord 4) = {s} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ s, h4_in_s⟩))
      (by rw [card_singleton]; omega)).symm
    have hD2_n4 : ∀ v ∈ D2, ord 4 ∉ Sch v := fun v hv hm => (fun h' : v = s => hs_nD2 (h' ▸ hv)) (mem_singleton.mp (hA4_eq ▸ mem_filter.mpr ⟨mem_univ v, hm⟩))
    have hD2_in_H3 : ∀ v ∈ D2, ∃ c ∈ H3, c ∈ Sch v := fun v hv => by
      by_contra hno; push Not at hno
      have hsub : Sch v ⊆ {ord 3} := fun c hc => by
        have hcE : c ∈ E3 := (hHE_part c).resolve_left fun hcH => hno c hcH hc
        simp only [E3, mem_insert, mem_singleton] at hcE
        rcases hcE with rfl | rfl | rfl
        · exact mem_singleton_self _
        · exact absurd hc (hD2_n4 v hv)
        · exact absurd hc (hA5_empty v)
      have hle := card_le_card hsub; rw [card_singleton] at hle
      by_cases hvo : v = v_out; rw [hvo, hSch_vo] at hle; omega
      rw [hSch_d2A v (mem_erase.mpr ⟨hvo, hv⟩)] at hle; omega
    have h4_forb : ∀ v ∈ D2, ord 4 ∈ forbid v := fun v hv => by
      obtain ⟨c, hcH, hcv⟩ := hD2_in_H3 v hv; exact hcut_lo v c hcH hcv (ord 4) (by omega) (hD2_n4 v hv)
    have h5_forb : ∀ v ∈ D2, ord 5 ∈ forbid v := fun v hv => by
      obtain ⟨c, hcH, hcv⟩ := hD2_in_H3 v hv; exact hcut_lo v c hcH hcv (ord 5) (by omega) (hA5_empty v)
    have hh_n4 : h ∉ tOf (ord 4) := hno_h_of_forb_D2 (ord 4) (hs_not_other (ord 4) (by simp [ord.injective.eq_iff])) h4_forb
    have h4_sub_D2 : tOf (ord 4) ∩ Vout ⊆ D2 := fun v hv =>
      hD2_eq.symm ▸ mem_sdiff.mpr ⟨(mem_inter.mp hv).2, by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h' => hh_n4 (h' ▸ (mem_inter.mp hv).1), fun h' => hs_not_other (ord 4) (by simp [ord.injective.eq_iff]) (h' ▸ (mem_inter.mp hv).1)⟩⟩
    have hh_n5 : h ∉ tOf (ord 5) := fun hh5 => by
      let Oh := (Out.filter fun e => h ∈ e).erase (tOf (ord 5))
      have hpos : 0 < Oh.card := by rw [card_erase_of_mem (mem_filter.mpr ⟨htOf_Out (ord 5), hh5⟩), hd_Out_eq h hhV]; omega
      obtain ⟨e', he'⟩ := card_pos.mp hpos
      have hene := (mem_erase.mp he').1; have heOut := (mem_filter.mp (mem_of_mem_erase he')).1; have hhe' := (mem_filter.mp (mem_of_mem_erase he')).2
      have hpos_z : 0 < ((e' ∩ Vout).erase h).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨hhe', hhV⟩)]; have := ht_ge2 e' heOut; omega
      obtain ⟨z, hz⟩ := card_pos.mp hpos_z
      have hzh := (mem_erase.mp hz).1; have hze' := (mem_inter.mp (mem_erase.mp hz).2).1; have hzV := (mem_inter.mp (mem_erase.mp hz).2).2
      have hzn5 : z ∉ tOf (ord 5) := fun hz5 => by
        have hsub : ({h, z} : Finset (Fin 13)) ⊆ e' ∩ tOf (ord 5) :=
          insert_subset (mem_inter.mpr ⟨hhe', hh5⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hze', hz5⟩))
        have := (card_le_card hsub).trans (hlin_Out e' heOut _ (htOf_Out (ord 5)) hene); rw [card_pair hzh.symm] at this; omega
      have hzs : z ≠ s := fun h' => hzn5 (h' ▸ hs_in5)
      have hzD2 : z ∈ D2 := hD2_eq.symm ▸ mem_sdiff.mpr ⟨hzV, by simp [hzh, hzs]⟩
      exact hforb_d2_hit z hzD2 (ord 5) hzn5
        ⟨h, mem_inter.mpr ⟨(hN3_mem z hzV h).mpr ⟨hzh.symm, e', heOut, hze', hhe'⟩, hS6_tOf (ord 5) hh5⟩⟩ (h5_forb z hzD2)
    have hsum_Vout_eq : ∑ t ∈ Out, (t ∩ Vout).card = d3 h + 9 := by
      have h1 : ∑ t ∈ Out, (t ∩ Vout).card = ∑ v ∈ Vout, d3 v := by
        calc _ = ∑ t ∈ Out, ∑ v ∈ Vout, if v ∈ t then 1 else 0 := sum_congr rfl fun t _ => by
              rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
          _ = ∑ v ∈ Vout, ∑ t ∈ Out, if v ∈ t then 1 else 0 := sum_comm
          _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
      have h2 : ∑ v ∈ Vout, d3 v = d3 h + d3 s + ∑ v ∈ D2, d3 v := by
        have hsp := sum_sdiff (insert_subset hhV (singleton_subset_iff.mpr hsV)) (f := d3)
        rw [← hD2_eq, sum_pair hhs] at hsp; omega
      have h3 : ∑ v ∈ D2, d3 v = 8 := by
        calc _ = ∑ _v ∈ D2, 2 := sum_congr rfl hD2_d
          _ = 8 := by rw [sum_const, smul_eq_mul, hD2_c]
      omega
    have hdh_le4 : d3 h ≤ 4 := hd4 h hhV
    have h4_le3 : (tOf (ord 4) ∩ Vout).card ≤ 3 := by
      have hsp := add_sum_erase Out (fun t => (t ∩ Vout).card) (htOf_Out (ord 4))
      have hrest : 10 ≤ ∑ t ∈ Out.erase (tOf (ord 4)), (t ∩ Vout).card := by
        calc 10 = ∑ _t ∈ Out.erase (tOf (ord 4)), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (htOf_Out (ord 4)), hOut6]
          _ ≤ _ := sum_le_sum fun t ht => ht_ge2 t (mem_of_mem_erase ht)
      omega
    have h4_23 : (tOf (ord 4) ∩ Vout).card = 3 ∨ (tOf (ord 4) ∩ Vout).card = 2 := by
      have := ht_ge2 _ (htOf_Out (ord 4)); omega
    have hdh4 : d3 h = 4 := by
      rcases h4_23 with h43 | h42
      · have hsp := add_sum_erase Out (fun t => (t ∩ Vout).card) (htOf_Out (ord 4))
        have hrest : 10 ≤ ∑ t ∈ Out.erase (tOf (ord 4)), (t ∩ Vout).card := by
          calc 10 = ∑ _t ∈ Out.erase (tOf (ord 4)), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (htOf_Out (ord 4)), hOut6]
            _ ≤ _ := sum_le_sum fun t ht => ht_ge2 t (mem_of_mem_erase ht)
        omega
      · obtain ⟨x, y, hxy, h4_eq⟩ := card_eq_two.mp h42
        have hx4 : x ∈ tOf (ord 4) ∩ Vout := h4_eq ▸ mem_insert_self x {y}
        have hy4 : y ∈ tOf (ord 4) ∩ Vout := h4_eq ▸ mem_insert_of_mem (mem_singleton_self y)
        have hxD2 := h4_sub_D2 hx4; have hyD2 := h4_sub_D2 hy4
        have hzw_c : (D2 \ {x, y}).card = 2 := by
          rw [card_sdiff_of_subset (insert_subset hxD2 (singleton_subset_iff.mpr hyD2)), hD2_c, card_pair hxy]
        obtain ⟨z, w, hzw, hzw_eq⟩ := card_eq_two.mp hzw_c
        have hzD2 : z ∈ D2 := (mem_sdiff.mp (hzw_eq ▸ mem_insert_self z {w})).1
        have hwD2 : w ∈ D2 := (mem_sdiff.mp (hzw_eq ▸ mem_insert_of_mem (mem_singleton_self w))).1
        have hzn4 : z ∉ tOf (ord 4) := fun h' => (mem_sdiff.mp (hzw_eq ▸ mem_insert_self z {w})).2 (h4_eq ▸ mem_inter.mpr ⟨h', hD2_sub hzD2⟩)
        have hwn4 : w ∉ tOf (ord 4) := fun h' => (mem_sdiff.mp (hzw_eq ▸ mem_insert_of_mem (mem_singleton_self w))).2 (h4_eq ▸ mem_inter.mpr ⟨h', hD2_sub hwD2⟩)
        have hx_n5 : x ∉ tOf (ord 5) := fun hx5 => by
          have hy_n5 : y ∉ tOf (ord 5) := fun hy5 => by
            have hsub : ({x, y} : Finset (Fin 13)) ⊆ tOf (ord 4) ∩ tOf (ord 5) :=
              insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx4).1, hx5⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hy4).1, hy5⟩))
            have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out (ord 4)) _ (htOf_Out (ord 5)) (fun h' => by have := ord.injective (htOf_inj h'); exact absurd this (by decide)))
            rw [card_pair hxy] at this; omega
          exact hforb_d2_hit y hyD2 (ord 5) hy_n5
            ⟨x, mem_inter.mpr ⟨(hN3_mem y (hD2_sub hyD2) x).mpr ⟨hxy, tOf (ord 4), htOf_Out (ord 4), (mem_inter.mp hy4).1, (mem_inter.mp hx4).1⟩, hS6_tOf (ord 5) hx5⟩⟩ (h5_forb y hyD2)
        have hy_n5 : y ∉ tOf (ord 5) := fun hy5 =>
          hforb_d2_hit x hxD2 (ord 5) hx_n5
            ⟨y, mem_inter.mpr ⟨(hN3_mem x (hD2_sub hxD2) y).mpr ⟨hxy.symm, tOf (ord 4), htOf_Out (ord 4), (mem_inter.mp hx4).1, (mem_inter.mp hy4).1⟩, hS6_tOf (ord 5) hy5⟩⟩ (h5_forb x hxD2)
        have hzw_in5 : z ∈ tOf (ord 5) ∧ w ∈ tOf (ord 5) := by
          have hsub5 : (tOf (ord 5) ∩ Vout).erase s ⊆ {z, w} := fun q hq => by
            have hqs := (mem_erase.mp hq).1; have hq5 := (mem_inter.mp (mem_erase.mp hq).2).1; have hqV := (mem_inter.mp (mem_erase.mp hq).2).2
            have hqh : q ≠ h := fun h' => hh_n5 (h' ▸ hq5)
            have hqD2 : q ∈ D2 := hD2_eq.symm ▸ mem_sdiff.mpr ⟨hqV, by simp [hqh, hqs]⟩
            have hq_nxy : q ∉ ({x, y} : Finset (Fin 13)) := by
              simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h' => hx_n5 (h' ▸ hq5), fun h' => hy_n5 (h' ▸ hq5)⟩
            exact hzw_eq ▸ mem_sdiff.mpr ⟨hqD2, hq_nxy⟩
          have hpos5 : 0 < ((tOf (ord 5) ∩ Vout).erase s).card := by
            rw [card_erase_of_mem (mem_inter.mpr ⟨hs_in5, hsV⟩)]; have := ht_ge2 _ (htOf_Out (ord 5)); omega
          have hno_miss : ∀ a b : Fin 13, a ∈ D2 → b ∈ D2 → a ≠ b → a ∉ tOf (ord 4) → b ∉ tOf (ord 4) →
              ({a, b} : Finset (Fin 13)) = D2 \ {x, y} → a ∈ tOf (ord 5) → b ∉ tOf (ord 5) → False := by
            intro a b haD2 hbD2 hab han4 hbn4 hab_eq ha5 hbn5
            have hb2 : (Out.filter fun e => b ∈ e).card = 2 := by rw [hd_Out_eq b (hD2_sub hbD2), hD2_d b hbD2]
            obtain ⟨e1, he1, e2, he2, he12⟩ := one_lt_card.mp (by omega : 1 < (Out.filter fun e => b ∈ e).card)
            have hh_in_e : ∀ e ∈ Out, b ∈ e → h ∈ e := fun e heOut hbe => by
              by_contra hnh
              have hpos : 0 < ((e ∩ Vout).erase b).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨hbe, hD2_sub hbD2⟩)]; have := ht_ge2 e heOut; omega
              obtain ⟨q, hq⟩ := card_pos.mp hpos
              have hqb := (mem_erase.mp hq).1; have hqe := (mem_inter.mp (mem_erase.mp hq).2).1; have hqV := (mem_inter.mp (mem_erase.mp hq).2).2
              have hqh : q ≠ h := fun h' => hnh (h' ▸ hqe)
              have hqs : q ≠ s := fun h' => by
                obtain ⟨i, _, hi⟩ := mem_image.mp (himg_tOf.symm ▸ heOut)
                have : i = ord 5 := by by_contra hne; exact hs_not_other i hne (hi.symm ▸ h' ▸ hqe)
                exact hbn5 (this ▸ hi.symm ▸ hbe)
              have hqD2 : q ∈ D2 := hD2_eq.symm ▸ mem_sdiff.mpr ⟨hqV, by simp [hqh, hqs]⟩
              by_cases hq4 : q ∈ ({x, y} : Finset (Fin 13))
              · have hq_in4 : q ∈ tOf (ord 4) := (mem_inter.mp (h4_eq.symm ▸ hq4)).1
                exact hforb_d2_hit b hbD2 (ord 4) hbn4
                  ⟨q, mem_inter.mpr ⟨(hN3_mem b (hD2_sub hbD2) q).mpr ⟨hqb, e, heOut, hbe, hqe⟩, hS6_tOf (ord 4) hq_in4⟩⟩ (h4_forb b hbD2)
              · have hqab : q ∈ ({a, b} : Finset (Fin 13)) := hab_eq ▸ mem_sdiff.mpr ⟨hqD2, hq4⟩
                simp only [mem_insert, mem_singleton] at hqab
                have hqa : q = a := hqab.resolve_right hqb
                exact hforb_d2_hit b hbD2 (ord 5) hbn5
                  ⟨a, mem_inter.mpr ⟨(hN3_mem b (hD2_sub hbD2) a).mpr ⟨hab, e, heOut, hbe, hqa ▸ hqe⟩, hS6_tOf (ord 5) ha5⟩⟩ (h5_forb b hbD2)
            have hsub : ({b, h} : Finset (Fin 13)) ⊆ e1 ∩ e2 :=
              insert_subset (mem_inter.mpr ⟨(mem_filter.mp he1).2, (mem_filter.mp he2).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hh_in_e e1 (mem_filter.mp he1).1 (mem_filter.mp he1).2, hh_in_e e2 (mem_filter.mp he2).1 (mem_filter.mp he2).2⟩))
            have := (card_le_card hsub).trans (hlin_Out e1 (mem_filter.mp he1).1 e2 (mem_filter.mp he2).1 he12)
            rw [card_pair (fun h' : b = h => hh_nD2 (h' ▸ hbD2))] at this; omega
          obtain ⟨q, hq⟩ := card_pos.mp hpos5
          have hq5 := (mem_inter.mp (mem_erase.mp hq).2).1
          have hqzw := hsub5 hq; simp only [mem_insert, mem_singleton] at hqzw
          rcases hqzw with h' | h'
          · exact ⟨h' ▸ hq5, by by_contra hwn5; exact hno_miss z w hzD2 hwD2 hzw hzn4 hwn4 hzw_eq.symm (h' ▸ hq5) hwn5⟩
          · exact ⟨by by_contra hzn5; exact hno_miss w z hwD2 hzD2 hzw.symm hwn4 hzn4 (by rw [pair_comm]; exact hzw_eq.symm) (h' ▸ hq5) hzn5, h' ▸ hq5⟩
        have h5_ge3 : 3 ≤ (tOf (ord 5) ∩ Vout).card := by
          have hsub : ({s, z, w} : Finset (Fin 13)) ⊆ tOf (ord 5) ∩ Vout :=
            insert_subset (mem_inter.mpr ⟨hs_in5, hsV⟩)
              (insert_subset (mem_inter.mpr ⟨hzw_in5.1, hD2_sub hzD2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzw_in5.2, hD2_sub hwD2⟩)))
          have hsz : s ≠ z := fun h' => hs_nD2 (h' ▸ hzD2)
          have hsw : s ≠ w := fun h' => hs_nD2 (h' ▸ hwD2)
          have hc := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hsz, hsw]), card_pair hzw] at hc; exact hc
        have hsp := add_sum_erase Out (fun t => (t ∩ Vout).card) (htOf_Out (ord 5))
        have hrest : 10 ≤ ∑ t ∈ Out.erase (tOf (ord 5)), (t ∩ Vout).card := by
          calc 10 = ∑ _t ∈ Out.erase (tOf (ord 5)), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (htOf_Out (ord 5)), hOut6]
            _ ≤ _ := sum_le_sum fun t ht => ht_ge2 t (mem_of_mem_erase ht)
        omega
    have h0123_has_h : ∀ j : Fin 6, j.1 < 4 → h ∈ tOf (ord j) := by
      let H4 : Finset (Fin 6) := {ord 0, ord 1, ord 2, ord 3}
      have hH4_c : H4.card = 4 := by
        rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_insert_of_notMem (by simp [ord.injective.eq_iff]),
          card_pair (by simp [ord.injective.eq_iff])]
      have hsub : Out.filter (fun e => h ∈ e) ⊆ H4.image tOf := fun e he => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp (himg_tOf.symm ▸ (mem_filter.mp he).1)
        refine mem_image.mpr ⟨i, ?_, rfl⟩
        have hne4 : i ≠ ord 4 := fun h' => hh_n4 (h' ▸ (mem_filter.mp he).2)
        have hne5 : i ≠ ord 5 := fun h' => hh_n5 (h' ▸ (mem_filter.mp he).2)
        have h0 : ord.symm i = 0 ∨ ord.symm i = 1 ∨ ord.symm i = 2 ∨ ord.symm i = 3 := by
          have h4' : (ord.symm i).1 ≠ 4 := fun h' => hne4 (by rw [← Equiv.apply_symm_apply ord i, show ord.symm i = 4 from Fin.ext h'])
          have h5' : (ord.symm i).1 ≠ 5 := fun h' => hne5 (by rw [← Equiv.apply_symm_apply ord i, show ord.symm i = 5 from Fin.ext h'])
          have := (ord.symm i).2; omega
        rcases h0 with h' | h' | h' | h' <;> (rw [← Equiv.apply_symm_apply ord i, h']; simp [H4])
      have hEq : Out.filter (fun e => h ∈ e) = H4.image tOf := eq_of_subset_of_card_le hsub
        (by rw [card_image_of_injective _ htOf_inj, hH4_c, hd_Out_eq h hhV, hdh4])
      intro j hj
      have hjH4 : ord j ∈ H4 := by
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by have := j.2; omega
        rcases this with rfl | rfl | rfl | rfl <;> simp [H4]
      exact (mem_filter.mp (show tOf (ord j) ∈ Out.filter fun t => h ∈ t from hEq.symm ▸ mem_image_of_mem tOf hjH4)).2
    have h0123_eq2 : ∀ j : Fin 6, j.1 < 4 → (tOf (ord j) ∩ Vout).card = 2 := by
      intro j hj
      have hj_le2 : (tOf (ord j) ∩ Vout).card ≤ 2 := by
        have hdisj : ∀ a b : Fin 6, a.1 < 4 → b.1 < 4 → a ≠ b → Disjoint (tOf (ord a) ∩ D2) (tOf (ord b) ∩ D2) :=
          fun a b ha hb hab => Finset.disjoint_left.mpr fun v hva hvb => by
            have hsub : ({h, v} : Finset (Fin 13)) ⊆ tOf (ord a) ∩ tOf (ord b) :=
              insert_subset (mem_inter.mpr ⟨h0123_has_h a ha, h0123_has_h b hb⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hva).1, (mem_inter.mp hvb).1⟩))
            have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out (ord a)) _ (htOf_Out (ord b)) (fun h' => hab (ord.injective (htOf_inj h'))))
            rw [card_pair (fun h' : h = v => hh_nD2 (h'.symm ▸ (mem_inter.mp hva).2))] at this; omega
        have hge1 : ∀ a : Fin 6, a.1 < 4 → 1 ≤ (tOf (ord a) ∩ D2).card := fun a ha => by
          have hsub : (tOf (ord a) ∩ Vout).erase h ⊆ tOf (ord a) ∩ D2 := fun v hv =>
            mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hv).2).1,
              hD2_eq.symm ▸ mem_sdiff.mpr ⟨(mem_inter.mp (mem_erase.mp hv).2).2,
                by simp only [mem_insert, mem_singleton, not_or]
                   exact ⟨(mem_erase.mp hv).1, fun h' => hs_not_other (ord a) (fun h'' => by have := ord.injective h''; omega) (h' ▸ (mem_inter.mp (mem_erase.mp hv).2).1)⟩⟩⟩
          have hc := card_le_card hsub
          rw [card_erase_of_mem (mem_inter.mpr ⟨h0123_has_h a ha, hhV⟩)] at hc
          have := ht_ge2 _ (htOf_Out (ord a)); omega
        have hsum4 : ∑ k ∈ ({0, 1, 2, 3} : Finset (Fin 6)), (tOf (ord k) ∩ D2).card ≤ 4 := by
          rw [← card_biUnion (fun a ha b hb hab => hdisj a b (by simp at ha; rcases ha with rfl | rfl | rfl | rfl <;> decide)
            (by simp at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide) hab)]
          exact (card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)).trans (le_of_eq hD2_c)
        have h0123 : (tOf (ord 0) ∩ D2).card + (tOf (ord 1) ∩ D2).card + (tOf (ord 2) ∩ D2).card + (tOf (ord 3) ∩ D2).card ≤ 4 := by
          rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)] at hsum4; omega
        have h0 := hge1 0 (by decide); have h1 := hge1 1 (by decide); have h2 := hge1 2 (by decide); have h3 := hge1 3 (by decide)
        have hj1 : (tOf (ord j) ∩ D2).card = 1 := by
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by have := j.2; omega
          rcases this with rfl | rfl | rfl | rfl <;> omega
        have hsubV : tOf (ord j) ∩ Vout ⊆ insert h (tOf (ord j) ∩ D2) := fun v hv => by
          by_cases hvh : v = h; exact hvh ▸ mem_insert_self _ _
          have hvs : v ≠ s := fun h' => hs_not_other (ord j) (fun h'' => by have := ord.injective h''; omega) (h' ▸ (mem_inter.mp hv).1)
          exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hv).1, hD2_eq.symm ▸ mem_sdiff.mpr ⟨(mem_inter.mp hv).2, by simp [hvh, hvs]⟩⟩)
        exact (card_le_card hsubV).trans ((card_insert_le _ _).trans (by omega))
      have := ht_ge2 _ (htOf_Out (ord j)); omega
    have h0123_D2_c1 : ∀ j : Fin 6, j.1 < 4 → (tOf (ord j) ∩ D2).card = 1 := fun j hj => by
      have hsub1 : (tOf (ord j) ∩ Vout).erase h ⊆ tOf (ord j) ∩ D2 := fun v hv =>
        mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hv).2).1,
          hD2_eq.symm ▸ mem_sdiff.mpr ⟨(mem_inter.mp (mem_erase.mp hv).2).2,
            by simp only [mem_insert, mem_singleton, not_or]
               exact ⟨(mem_erase.mp hv).1, fun h' => hs_not_other (ord j) (fun h'' => by have := ord.injective h''; omega) (h' ▸ (mem_inter.mp (mem_erase.mp hv).2).1)⟩⟩⟩
      have hsub2 : tOf (ord j) ∩ D2 ⊆ (tOf (ord j) ∩ Vout).erase h := fun v hv =>
        mem_erase.mpr ⟨fun h' => hh_nD2 (h' ▸ (mem_inter.mp hv).2), mem_inter.mpr ⟨(mem_inter.mp hv).1, hD2_sub (mem_inter.mp hv).2⟩⟩
      rw [← eq_of_subset_of_card_le hsub1 (card_le_card hsub2), card_erase_of_mem (mem_inter.mpr ⟨h0123_has_h j hj, hhV⟩), h0123_eq2 j hj]
    have hD2_adj_h : ∀ v ∈ D2, ∃ j : Fin 6, j.1 < 4 ∧ v ∈ tOf (ord j) := by
      have hdisj : ∀ a b : Fin 6, a.1 < 4 → b.1 < 4 → a ≠ b → Disjoint (tOf (ord a) ∩ D2) (tOf (ord b) ∩ D2) :=
        fun a b ha hb hab => Finset.disjoint_left.mpr fun v hva hvb => by
          have hsub : ({h, v} : Finset (Fin 13)) ⊆ tOf (ord a) ∩ tOf (ord b) :=
            insert_subset (mem_inter.mpr ⟨h0123_has_h a ha, h0123_has_h b hb⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hva).1, (mem_inter.mp hvb).1⟩))
          have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out (ord a)) _ (htOf_Out (ord b)) (fun h' => hab (ord.injective (htOf_inj h'))))
          rw [card_pair (fun h' : h = v => hh_nD2 (h'.symm ▸ (mem_inter.mp hva).2))] at this; omega
      have hun_eq : ({0, 1, 2, 3} : Finset (Fin 6)).biUnion (fun k => tOf (ord k) ∩ D2) = D2 :=
        eq_of_subset_of_card_le (biUnion_subset.mpr fun _ _ => inter_subset_right) (by
          rw [card_biUnion (fun a ha b hb hab => hdisj a b (by simp at ha; rcases ha with rfl | rfl | rfl | rfl <;> decide)
            (by simp at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide) hab)]
          have : ∑ k ∈ ({0, 1, 2, 3} : Finset (Fin 6)), (tOf (ord k) ∩ D2).card = 4 := by
            rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide),
              h0123_D2_c1 0 (by decide), h0123_D2_c1 1 (by decide), h0123_D2_c1 2 (by decide), h0123_D2_c1 3 (by decide)]
            decide
          omega)
      intro v hv
      obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp (hun_eq.symm ▸ hv)
      exact ⟨j, by simp at hj; rcases hj with rfl | rfl | rfl | rfl <;> decide, (mem_inter.mp hvj).1⟩
    have hno_partner_in_H3 : ∀ j : Fin 6, j.1 < 3 → ∀ u1 u2 : Fin 13, u1 ∈ D2 → u2 ∈ D2.erase v_out → u1 ≠ u2 →
        u1 ∈ tOf (ord j) → ((u1 ∈ tOf (ord 4) ∧ u2 ∈ tOf (ord 4)) ∨ (u1 ∈ tOf (ord 5) ∧ u2 ∈ tOf (ord 5))) →
        ord j ∉ Sch u2 := by
      intro j hj u1 u2 hu1D2 hu2_er hu12 hu1j hadj hju2
      obtain ⟨k2, hk2, hu2k⟩ := hD2_adj_h u2 (mem_of_mem_erase hu2_er)
      have hjH : ord j ∈ H3 := by fin_cases j <;> simp at hj ⊢ <;> simp [H3]
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hcontra_tri (ord j) hjH (h0123_has_h j (by omega)) u1 u2 hu1D2 hu2_er hu12 hu1j hju2
          ⟨tOf (ord 4), htOf_Out (ord 4), h1, h2⟩ ⟨tOf (ord k2), htOf_Out (ord k2), h0123_has_h k2 hk2, hu2k⟩
      · exact hcontra_tri (ord j) hjH (h0123_has_h j (by omega)) u1 u2 hu1D2 hu2_er hu12 hu1j hju2
          ⟨tOf (ord 5), htOf_Out (ord 5), h1, h2⟩ ⟨tOf (ord k2), htOf_Out (ord k2), h0123_has_h k2 hk2, hu2k⟩
    obtain ⟨u2, hu2_eq⟩ := card_eq_one.mp (h0123_D2_c1 2 (by decide))
    have hu2_m : u2 ∈ tOf (ord 2) ∩ D2 := hu2_eq ▸ mem_singleton_self u2
    have hu2_t2 : u2 ∈ tOf (ord 2) := (mem_inter.mp hu2_m).1
    have hu2D2 : u2 ∈ D2 := (mem_inter.mp hu2_m).2
    have hA2_eq : A_of (ord 2) = D2.erase u2 := by
      have hsub : A_of (ord 2) ⊆ D2.erase u2 := fun v hv => by
        have hvS := (mem_filter.mp hv).2
        have hvD2 : v ∈ D2 := (mem_insert.mp (hA_sub (ord 2) hv)).resolve_left fun h' => hs_n2 (h' ▸ hvS)
        have hvu2 : v ≠ u2 := fun h' => Finset.disjoint_left.mp (hSch_disj u2) (h' ▸ hvS) (hmem_tOf_forb u2 (hD2_sub hu2D2) (ord 2) hu2_t2)
        exact mem_erase.mpr ⟨hvu2, hvD2⟩
      exact eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hu2D2, hD2_c]; change load (ord 2) = 3 at hld2; change 3 ≤ load (ord 2); omega)
    rcases h4_23 with h43 | h42
    · have hS4_c3 : (tOf (ord 4) ∩ Vout).card = 3 := h43
      have hS4_in2 : u2 ∉ tOf (ord 4) ∩ Vout := fun hu2_4 => by
        have hpos : 0 < (((tOf (ord 4) ∩ Vout).erase u2).erase v_out).card := by
          have h1 : ((tOf (ord 4) ∩ Vout).erase u2).card = 2 := by rw [card_erase_of_mem hu2_4, hS4_c3]
          by_cases hvo : v_out ∈ (tOf (ord 4) ∩ Vout).erase u2
          · rw [card_erase_of_mem hvo, h1]; decide
          · rw [erase_eq_of_notMem hvo, h1]; decide
        obtain ⟨p, hp⟩ := card_pos.mp hpos
        have hp_vo := (mem_erase.mp hp).1
        have hp_u2 := (mem_erase.mp (mem_erase.mp hp).2).1
        have hp4 := (mem_erase.mp (mem_erase.mp hp).2).2
        have hpD2 := h4_sub_D2 hp4
        have hpA2 : ord 2 ∈ Sch p := (mem_filter.mp (show p ∈ A_of (ord 2) from hA2_eq.symm ▸ mem_erase.mpr ⟨hp_u2, hpD2⟩)).2
        exact hno_partner_in_H3 2 (by decide) u2 p hu2D2 (mem_erase.mpr ⟨hp_vo, hpD2⟩) hp_u2.symm hu2_t2
          (Or.inl ⟨(mem_inter.mp hu2_4).1, (mem_inter.mp hp4).1⟩) hpA2
      obtain ⟨u0, hu0_eq⟩ := card_eq_one.mp (h0123_D2_c1 0 (by decide))
      obtain ⟨u1, hu1_eq⟩ := card_eq_one.mp (h0123_D2_c1 1 (by decide))
      have hu0_m : u0 ∈ tOf (ord 0) ∩ D2 := hu0_eq ▸ mem_singleton_self u0
      have hu1_m : u1 ∈ tOf (ord 1) ∩ D2 := hu1_eq ▸ mem_singleton_self u1
      have hu0D2 := (mem_inter.mp hu0_m).2; have hu0_t0 := (mem_inter.mp hu0_m).1
      have hu1D2 := (mem_inter.mp hu1_m).2; have hu1_t1 := (mem_inter.mp hu1_m).1
      have hu02 : u0 ≠ u2 := fun h' => by
        have hsub : ({h, u0} : Finset (Fin 13)) ⊆ tOf (ord 0) ∩ tOf (ord 2) :=
          insert_subset (mem_inter.mpr ⟨h0123_has_h 0 (by decide), h0123_has_h 2 (by decide)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu0_t0, h' ▸ hu2_t2⟩))
        have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out (ord 0)) _ (htOf_Out (ord 2)) (fun h'' => by have := ord.injective (htOf_inj h''); exact absurd this (by decide)))
        rw [card_pair (fun h'' : h = u0 => hh_nD2 (h''.symm ▸ hu0D2))] at this; omega
      have hu12 : u1 ≠ u2 := fun h' => by
        have hsub : ({h, u1} : Finset (Fin 13)) ⊆ tOf (ord 1) ∩ tOf (ord 2) :=
          insert_subset (mem_inter.mpr ⟨h0123_has_h 1 (by decide), h0123_has_h 2 (by decide)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu1_t1, h' ▸ hu2_t2⟩))
        have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out (ord 1)) _ (htOf_Out (ord 2)) (fun h'' => by have := ord.injective (htOf_inj h''); exact absurd this (by decide)))
        rw [card_pair (fun h'' : h = u1 => hh_nD2 (h''.symm ▸ hu1D2))] at this; omega
      have hu01 : u0 ≠ u1 := fun h' => by
        have hsub : ({h, u0} : Finset (Fin 13)) ⊆ tOf (ord 0) ∩ tOf (ord 1) :=
          insert_subset (mem_inter.mpr ⟨h0123_has_h 0 (by decide), h0123_has_h 1 (by decide)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu0_t0, h' ▸ hu1_t1⟩))
        have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out (ord 0)) _ (htOf_Out (ord 1)) (fun h'' => by have := ord.injective (htOf_inj h''); exact absurd this (by decide)))
        rw [card_pair (fun h'' : h = u0 => hh_nD2 (h''.symm ▸ hu0D2))] at this; omega
      have hS4_eq : tOf (ord 4) ∩ Vout = D2.erase u2 :=
        eq_of_subset_of_card_le (fun v hv => mem_erase.mpr ⟨fun h' => hS4_in2 (h' ▸ hv), h4_sub_D2 hv⟩)
          (by rw [card_erase_of_mem hu2D2, hD2_c, hS4_c3])
      have hq_ex : ∃ q ∈ ({u0, u1} : Finset (Fin 13)), q ≠ v_out := by
        by_cases h0 : u0 ≠ v_out; exact ⟨u0, mem_insert_self _ _, h0⟩
        push Not at h0; exact ⟨u1, mem_insert_of_mem (mem_singleton_self _), fun h1 => hu01 (h0.trans h1.symm)⟩
      obtain ⟨q, hq01, hq_vo⟩ := hq_ex
      simp only [mem_insert, mem_singleton] at hq01
      rcases hq01 with h' | h'
      · rw [h'] at hq_vo
        have hqA2 : ord 2 ∈ Sch u0 := (mem_filter.mp (show u0 ∈ A_of (ord 2) from hA2_eq.symm ▸ mem_erase.mpr ⟨hu02, hu0D2⟩)).2
        rcases hA2_d2A u0 (mem_erase.mpr ⟨hq_vo, hu0D2⟩) hqA2 with h0 | h1
        · exact Finset.disjoint_left.mp (hSch_disj u0) h0 (hmem_tOf_forb u0 (hD2_sub hu0D2) (ord 0) hu0_t0)
        · exact hno_partner_in_H3 1 (by decide) u1 u0 hu1D2 (mem_erase.mpr ⟨hq_vo, hu0D2⟩) hu01.symm hu1_t1
            (Or.inl ⟨(mem_inter.mp (hS4_eq.symm ▸ mem_erase.mpr ⟨hu12, hu1D2⟩)).1, (mem_inter.mp (hS4_eq.symm ▸ mem_erase.mpr ⟨hu02, hu0D2⟩)).1⟩) h1
      · rw [h'] at hq_vo
        have hqA2 : ord 2 ∈ Sch u1 := (mem_filter.mp (show u1 ∈ A_of (ord 2) from hA2_eq.symm ▸ mem_erase.mpr ⟨hu12, hu1D2⟩)).2
        rcases hA2_d2A u1 (mem_erase.mpr ⟨hq_vo, hu1D2⟩) hqA2 with h0 | h1
        · exact hno_partner_in_H3 0 (by decide) u0 u1 hu0D2 (mem_erase.mpr ⟨hq_vo, hu1D2⟩) hu01 hu0_t0
            (Or.inl ⟨(mem_inter.mp (hS4_eq.symm ▸ mem_erase.mpr ⟨hu02, hu0D2⟩)).1, (mem_inter.mp (hS4_eq.symm ▸ mem_erase.mpr ⟨hu12, hu1D2⟩)).1⟩) h0
        · exact Finset.disjoint_left.mp (hSch_disj u1) h1 (hmem_tOf_forb u1 (hD2_sub hu1D2) (ord 1) hu1_t1)
    · obtain ⟨x, y, hxy, h4_eq⟩ := card_eq_two.mp h42
      have hx4 := h4_eq ▸ mem_insert_self x {y}; have hy4 := h4_eq ▸ mem_insert_of_mem (mem_singleton_self y)
      have hxD2 := h4_sub_D2 hx4; have hyD2 := h4_sub_D2 hy4
      have hzw_c : (D2 \ {x, y}).card = 2 := by
        rw [card_sdiff_of_subset (insert_subset hxD2 (singleton_subset_iff.mpr hyD2)), hD2_c, card_pair hxy]
      obtain ⟨z, w, hzw, hzw_eq⟩ := card_eq_two.mp hzw_c
      have hzD2 : z ∈ D2 := (mem_sdiff.mp (hzw_eq ▸ mem_insert_self z {w})).1
      have hwD2 : w ∈ D2 := (mem_sdiff.mp (hzw_eq ▸ mem_insert_of_mem (mem_singleton_self w))).1
      have h5_c3 : (tOf (ord 5) ∩ Vout).card = 3 := by
        have htot : ∑ i : Fin 6, (tOf (ord i) ∩ Vout).card = 13 := by
          have h1 := sum_image (f := fun t => (t ∩ Vout).card) (s := (Finset.univ : Finset (Fin 6))) (g := tOf) (fun a _ b _ h => htOf_inj h)
          rw [Equiv.sum_comp ord (fun i => (tOf i ∩ Vout).card), ← h1, himg_tOf, hsum_Vout_eq, hdh4]
        rw [Fin.sum_univ_six, h0123_eq2 0 (by decide), h0123_eq2 1 (by decide), h0123_eq2 2 (by decide), h0123_eq2 3 (by decide), h42] at htot
        omega
      have hx_n5 : x ∉ tOf (ord 5) := fun hx5 => by
        have hy_n5 : y ∉ tOf (ord 5) := fun hy5 => by
          have hsub : ({x, y} : Finset (Fin 13)) ⊆ tOf (ord 4) ∩ tOf (ord 5) :=
            insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx4).1, hx5⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hy4).1, hy5⟩))
          have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out (ord 4)) _ (htOf_Out (ord 5)) (fun h' => by have := ord.injective (htOf_inj h'); exact absurd this (by decide)))
          rw [card_pair hxy] at this; omega
        exact hforb_d2_hit y hyD2 (ord 5) hy_n5
          ⟨x, mem_inter.mpr ⟨(hN3_mem y (hD2_sub hyD2) x).mpr ⟨hxy, tOf (ord 4), htOf_Out (ord 4), (mem_inter.mp hy4).1, (mem_inter.mp hx4).1⟩, hS6_tOf (ord 5) hx5⟩⟩ (h5_forb y hyD2)
      have hy_n5 : y ∉ tOf (ord 5) := fun hy5 =>
        hforb_d2_hit x hxD2 (ord 5) hx_n5
          ⟨y, mem_inter.mpr ⟨(hN3_mem x (hD2_sub hxD2) y).mpr ⟨hxy.symm, tOf (ord 4), htOf_Out (ord 4), (mem_inter.mp hx4).1, (mem_inter.mp hy4).1⟩, hS6_tOf (ord 5) hy5⟩⟩ (h5_forb x hxD2)
      have h5_eq_szw : tOf (ord 5) ∩ Vout = {s, z, w} := by
        have hsub : tOf (ord 5) ∩ Vout ⊆ {s, z, w} := fun q hq => by
          have hq5 := (mem_inter.mp hq).1; have hqV := (mem_inter.mp hq).2
          by_cases hqs : q = s; exact hqs ▸ mem_insert_self _ _
          have hqh : q ≠ h := fun h' => hh_n5 (h' ▸ hq5)
          have hqD2 : q ∈ D2 := hD2_eq.symm ▸ mem_sdiff.mpr ⟨hqV, by simp [hqh, hqs]⟩
          have hq_nxy : q ∉ ({x, y} : Finset (Fin 13)) := by
            simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h' => hx_n5 (h' ▸ hq5), fun h' => hy_n5 (h' ▸ hq5)⟩
          exact mem_insert_of_mem (hzw_eq ▸ mem_sdiff.mpr ⟨hqD2, hq_nxy⟩)
        have hsz : s ≠ z := fun h' => hs_nD2 (h' ▸ hzD2); have hsw : s ≠ w := fun h' => hs_nD2 (h' ▸ hwD2)
        exact eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem (by simp [hsz, hsw]), card_pair hzw, h5_c3])
      have hz5 : z ∈ tOf (ord 5) := (mem_inter.mp (h5_eq_szw.symm ▸ mem_insert_of_mem (mem_insert_self z {w}))).1
      have hw5 : w ∈ tOf (ord 5) := (mem_inter.mp (h5_eq_szw.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w)))).1
      have hpair : ∀ u ∈ D2, ∃ p ∈ D2, p ≠ u ∧ ((u ∈ tOf (ord 4) ∧ p ∈ tOf (ord 4)) ∨ (u ∈ tOf (ord 5) ∧ p ∈ tOf (ord 5))) := fun u hu => by
        by_cases hu4 : u ∈ ({x, y} : Finset (Fin 13))
        · simp only [mem_insert, mem_singleton] at hu4
          rcases hu4 with rfl | rfl
          · exact ⟨y, hyD2, hxy.symm, Or.inl ⟨(mem_inter.mp hx4).1, (mem_inter.mp hy4).1⟩⟩
          · exact ⟨x, hxD2, hxy, Or.inl ⟨(mem_inter.mp hy4).1, (mem_inter.mp hx4).1⟩⟩
        · have huzw : u ∈ ({z, w} : Finset (Fin 13)) := hzw_eq ▸ mem_sdiff.mpr ⟨hu, hu4⟩
          simp only [mem_insert, mem_singleton] at huzw
          rcases huzw with rfl | rfl
          · exact ⟨w, hwD2, hzw.symm, Or.inr ⟨hz5, hw5⟩⟩
          · exact ⟨z, hzD2, hzw, Or.inr ⟨hw5, hz5⟩⟩
      obtain ⟨p2, hp2D2, hp2_ne, hp2_adj⟩ := hpair u2 hu2D2
      have hp2_A2 : ord 2 ∈ Sch p2 := (mem_filter.mp (show p2 ∈ A_of (ord 2) from hA2_eq.symm ▸ mem_erase.mpr ⟨hp2_ne, hp2D2⟩)).2
      have hp2_vo : p2 = v_out := by
        by_contra hne
        exact hno_partner_in_H3 2 (by decide) u2 p2 hu2D2 (mem_erase.mpr ⟨hne, hp2D2⟩) hp2_ne.symm hu2_t2 hp2_adj hp2_A2
      obtain ⟨hvo0, hvo1⟩ := hA2_vo_both (hp2_vo ▸ hp2_A2)
      obtain ⟨u0, hu0_eq⟩ := card_eq_one.mp (h0123_D2_c1 0 (by decide))
      obtain ⟨u1, hu1_eq⟩ := card_eq_one.mp (h0123_D2_c1 1 (by decide))
      have hu0_m : u0 ∈ tOf (ord 0) ∩ D2 := hu0_eq ▸ mem_singleton_self u0
      have hu1_m : u1 ∈ tOf (ord 1) ∩ D2 := hu1_eq ▸ mem_singleton_self u1
      have hu0D2 := (mem_inter.mp hu0_m).2; have hu0_t0 := (mem_inter.mp hu0_m).1
      have hu1D2 := (mem_inter.mp hu1_m).2; have hu1_t1 := (mem_inter.mp hu1_m).1
      have hu0_nvo : u0 ≠ v_out := fun h' => Finset.disjoint_left.mp (hSch_disj v_out) hvo0 (hmem_tOf_forb v_out (hD2_sub hvoD2) (ord 0) (h' ▸ hu0_t0))
      have hu1_nvo : u1 ≠ v_out := fun h' => Finset.disjoint_left.mp (hSch_disj v_out) hvo1 (hmem_tOf_forb v_out (hD2_sub hvoD2) (ord 1) (h' ▸ hu1_t1))
      have hu02 : u0 ≠ u2 := fun h' => by
        have hsub : ({h, u0} : Finset (Fin 13)) ⊆ tOf (ord 0) ∩ tOf (ord 2) :=
          insert_subset (mem_inter.mpr ⟨h0123_has_h 0 (by decide), h0123_has_h 2 (by decide)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu0_t0, h' ▸ hu2_t2⟩))
        have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out (ord 0)) _ (htOf_Out (ord 2)) (fun h'' => by have := ord.injective (htOf_inj h''); exact absurd this (by decide)))
        rw [card_pair (fun h'' : h = u0 => hh_nD2 (h''.symm ▸ hu0D2))] at this; omega
      have hu01 : u0 ≠ u1 := fun h' => by
        have hsub : ({h, u0} : Finset (Fin 13)) ⊆ tOf (ord 0) ∩ tOf (ord 1) :=
          insert_subset (mem_inter.mpr ⟨h0123_has_h 0 (by decide), h0123_has_h 1 (by decide)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu0_t0, h' ▸ hu1_t1⟩))
        have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out (ord 0)) _ (htOf_Out (ord 1)) (fun h'' => by have := ord.injective (htOf_inj h''); exact absurd this (by decide)))
        rw [card_pair (fun h'' : h = u0 => hh_nD2 (h''.symm ▸ hu0D2))] at this; omega
      have hu12 : u1 ≠ u2 := fun h' => by
        have hsub : ({h, u1} : Finset (Fin 13)) ⊆ tOf (ord 1) ∩ tOf (ord 2) :=
          insert_subset (mem_inter.mpr ⟨h0123_has_h 1 (by decide), h0123_has_h 2 (by decide)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu1_t1, h' ▸ hu2_t2⟩))
        have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out (ord 1)) _ (htOf_Out (ord 2)) (fun h'' => by have := ord.injective (htOf_inj h''); exact absurd this (by decide)))
        rw [card_pair (fun h'' : h = u1 => hh_nD2 (h''.symm ▸ hu1D2))] at this; omega
      have hu01_adj : (u0 ∈ tOf (ord 4) ∧ u1 ∈ tOf (ord 4)) ∨ (u0 ∈ tOf (ord 5) ∧ u1 ∈ tOf (ord 5)) := by
        obtain ⟨p0, hp0D2, hp0_ne, hp0_adj⟩ := hpair u0 hu0D2
        have h45_disj : ∀ q ∈ D2, ¬ (q ∈ tOf (ord 4) ∧ q ∈ tOf (ord 5)) := fun q hq ⟨h4', h5'⟩ => by
          have hq4 : q ∈ ({x, y} : Finset (Fin 13)) := h4_eq.symm ▸ mem_inter.mpr ⟨h4', hD2_sub hq⟩
          simp only [mem_insert, mem_singleton] at hq4; rcases hq4 with rfl | rfl; exact hx_n5 h5'; exact hy_n5 h5'
        have hp0_eq_u1 : p0 = u1 := by
          have hsub4 : ({u0, u1, u2, v_out} : Finset (Fin 13)) = D2 := eq_of_subset_of_card_le
            (insert_subset hu0D2 (insert_subset hu1D2 (insert_subset hu2D2 (singleton_subset_iff.mpr hvoD2))))
            (by rw [card_insert_of_notMem (by simp [hu01, hu02, hu0_nvo]), card_insert_of_notMem (by simp [hu12, hu1_nvo]),
                card_pair (hp2_vo ▸ hp2_ne.symm), hD2_c])
          have hp0_m := hsub4.symm ▸ hp0D2; simp only [mem_insert, mem_singleton] at hp0_m
          rcases hp0_m with h' | h' | h' | h'
          · exact absurd h' hp0_ne
          · exact h'
          · exfalso; rw [h'] at hp0_adj
            rcases hp0_adj with ⟨h04, hu24⟩ | ⟨h05, hu25⟩
            · rcases hp2_adj with ⟨_, hp24⟩ | ⟨hu25, _⟩
              · have hsub3 : ({u0, u2, p2} : Finset (Fin 13)) ⊆ tOf (ord 4) ∩ Vout :=
                  insert_subset (mem_inter.mpr ⟨h04, hD2_sub hu0D2⟩) (insert_subset (mem_inter.mpr ⟨hu24, hD2_sub hu2D2⟩)
                    (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp24, hD2_sub hp2D2⟩)))
                have hc := card_le_card hsub3
                rw [card_insert_of_notMem (by simp [hu02, hp2_vo ▸ hu0_nvo]), card_pair hp2_ne.symm, h42] at hc; omega
              · exact h45_disj u2 hu2D2 ⟨hu24, hu25⟩
            · rcases hp2_adj with ⟨hu24, _⟩ | ⟨_, hp25⟩
              · exact h45_disj u2 hu2D2 ⟨hu24, hu25⟩
              · have hsub4' : ({s, u0, u2, p2} : Finset (Fin 13)) ⊆ tOf (ord 5) ∩ Vout :=
                  insert_subset (mem_inter.mpr ⟨hs_in5, hsV⟩) (insert_subset (mem_inter.mpr ⟨h05, hD2_sub hu0D2⟩)
                    (insert_subset (mem_inter.mpr ⟨hu25, hD2_sub hu2D2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp25, hD2_sub hp2D2⟩))))
                have hc := card_le_card hsub4'
                rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h'' => hs_nD2 (h'' ▸ hu0D2), fun h'' => hs_nD2 (h'' ▸ hu2D2), fun h'' => hs_nD2 (h'' ▸ hp2D2)⟩),
                  card_insert_of_notMem (by simp [hu02, hp2_vo ▸ hu0_nvo]), card_pair hp2_ne.symm, h5_c3] at hc; omega
          · exfalso; rw [← hp2_vo] at h'; rw [h'] at hp0_adj
            rcases hp0_adj with ⟨h04, hp24⟩ | ⟨h05, hp25⟩
            · rcases hp2_adj with ⟨hu24, _⟩ | ⟨_, hp25⟩
              · have hsub3 : ({u0, u2, p2} : Finset (Fin 13)) ⊆ tOf (ord 4) ∩ Vout :=
                  insert_subset (mem_inter.mpr ⟨h04, hD2_sub hu0D2⟩) (insert_subset (mem_inter.mpr ⟨hu24, hD2_sub hu2D2⟩)
                    (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp24, hD2_sub hp2D2⟩)))
                have hc := card_le_card hsub3
                rw [card_insert_of_notMem (by simp [hu02, hp2_vo ▸ hu0_nvo]), card_pair hp2_ne.symm, h42] at hc; omega
              · exact h45_disj p2 hp2D2 ⟨hp24, hp25⟩
            · rcases hp2_adj with ⟨_, hp24⟩ | ⟨hu25, _⟩
              · exact h45_disj p2 hp2D2 ⟨hp24, hp25⟩
              · have hsub4' : ({s, u0, u2, p2} : Finset (Fin 13)) ⊆ tOf (ord 5) ∩ Vout :=
                  insert_subset (mem_inter.mpr ⟨hs_in5, hsV⟩) (insert_subset (mem_inter.mpr ⟨h05, hD2_sub hu0D2⟩)
                    (insert_subset (mem_inter.mpr ⟨hu25, hD2_sub hu2D2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp25, hD2_sub hp2D2⟩))))
                have hc := card_le_card hsub4'
                rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h'' => hs_nD2 (h'' ▸ hu0D2), fun h'' => hs_nD2 (h'' ▸ hu2D2), fun h'' => hs_nD2 (h'' ▸ hp2D2)⟩),
                  card_insert_of_notMem (by simp [hu02, hp2_vo ▸ hu0_nvo]), card_pair hp2_ne.symm, h5_c3] at hc; omega
        rw [hp0_eq_u1] at hp0_adj; exact hp0_adj
      have hu0_A2 : ord 2 ∈ Sch u0 := (mem_filter.mp (show u0 ∈ A_of (ord 2) from hA2_eq.symm ▸ mem_erase.mpr ⟨hu02, hu0D2⟩)).2
      rcases hA2_d2A u0 (mem_erase.mpr ⟨hu0_nvo, hu0D2⟩) hu0_A2 with h0 | h1
      · exact Finset.disjoint_left.mp (hSch_disj u0) h0 (hmem_tOf_forb u0 (hD2_sub hu0D2) (ord 0) hu0_t0)
      · exact hno_partner_in_H3 1 (by decide) u1 u0 hu1D2 (mem_erase.mpr ⟨hu0_nvo, hu0D2⟩) hu01.symm hu1_t1
          (hu01_adj.imp And.symm And.symm) h1

set_option maxHeartbeats 1200000 in
/-- Helper for t = 2 in hi when |H| = 1, D0 = empty, |D1| = 2, |D2| = 3 (sum rem = 14, loads = 3,3,3,2,2,1). -/
private lemma fano_out6_h1_hi2_H1_D12
    (Vout : Finset (Fin 13)) (Out : Finset (Finset (Fin 13)))
    (hVout_c : Vout.card = 6) (hOut6 : Out.card = 6)
    (hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1)
    (ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card)
    (d3 : Fin 13 → ℕ)
    (hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u)
    (h h_s w1 v_out : Fin 13)
    (hhV : h ∈ Vout) (hsV : h_s ∈ Vout) (hw1V : w1 ∈ Vout)
    (hhs : h ≠ h_s) (hhw1 : h ≠ w1) (hsw1 : h_s ≠ w1)
    (hdh4 : d3 h = 4) (hds1 : d3 h_s = 1) (hdw1 : d3 w1 = 1)
    (D2 : Finset (Fin 13)) (hD2_eq : D2 = Vout \ {h, h_s, w1})
    (hD2_d : ∀ v ∈ D2, d3 v = 2) (hvoD2 : v_out ∈ D2)
    (hw1_adj_h : ∃ t ∈ Out, h ∈ t ∧ w1 ∈ t)
    (tOf : Fin 6 → Finset (Fin 13)) (htOf_Out : ∀ i, tOf i ∈ Out) (htOf_inj : Function.Injective tOf)
    (S6 : Fin 6 → Finset (Fin 13)) (hS6_tOf : ∀ i, tOf i ⊆ S6 i)
    (N3 : Fin 13 → Finset (Fin 13))
    (hN3_mem : ∀ v ∈ Vout, ∀ w : Fin 13, w ∈ N3 v ↔ w ≠ v ∧ ∃ t ∈ Out, v ∈ t ∧ w ∈ t)
    (avail : Fin 13 → Fin 6 → ℕ)
    (havail_ge : ∀ v ∈ insert h_s (insert w1 D2), ∀ i : Fin 6, v ∉ tOf i → 6 - 2 * d3 v + (N3 v ∩ S6 i).card ≤ avail v i)
    (forbid : Fin 13 → Finset (Fin 6))
    (hmem_tOf_forb : ∀ v ∈ Vout, ∀ i : Fin 6, v ∈ tOf i → i ∈ forbid v)
    (hforb_s1 : (forbid h_s).card = 1)
    (hforb_d2_hit : ∀ v ∈ D2, ∀ i : Fin 6, v ∉ tOf i → (N3 v ∩ S6 i).Nonempty → i ∉ forbid v)
    (Sch : Fin 13 → Finset (Fin 6))
    (hSch_s : (Sch h_s).card = 3) (hSch_w1 : (Sch w1).card = 4) (hSch_vo : (Sch v_out).card = 3)
    (hSch_d2A : ∀ v ∈ D2.erase v_out, (Sch v).card = 2)
    (hSch_out : ∀ v : Fin 13, v ∉ insert h_s (insert w1 D2) → (Sch v).card = 0)
    (hSch_disj : ∀ v, Disjoint (Sch v) (forbid v))
    (hcut : ∀ c_hi c_lo : Fin 6,
      (Finset.univ.filter fun i : Fin 13 => c_lo ∈ Sch i).card + 2 ≤
        (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card →
      ∃ R : Finset (Fin 6), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card - 1 ≤
          (Finset.univ.filter fun i : Fin 13 => c ∈ Sch i).card) ∧
        (∀ c ∈ R, ∀ i : Fin 13, c ∈ Sch i → ∀ c' ∉ R, c' ∈ Sch i ∨ c' ∈ forbid i))
    (ord : Equiv.Perm (Fin 6))
    (hld0 : (Finset.univ.filter fun v : Fin 13 => ord 0 ∈ Sch v).card = 3)
    (hld1 : (Finset.univ.filter fun v : Fin 13 => ord 1 ∈ Sch v).card = 3)
    (hld2 : (Finset.univ.filter fun v : Fin 13 => ord 2 ∈ Sch v).card = 3)
    (hld3 : (Finset.univ.filter fun v : Fin 13 => ord 3 ∈ Sch v).card ≤ 2)
    (hld34 : (Finset.univ.filter fun v : Fin 13 => ord 4 ∈ Sch v).card ≤
      (Finset.univ.filter fun v : Fin 13 => ord 3 ∈ Sch v).card)
    (hld45 : (Finset.univ.filter fun v : Fin 13 => ord 5 ∈ Sch v).card ≤
      (Finset.univ.filter fun v : Fin 13 => ord 4 ∈ Sch v).card)
    (hA2_d1 : ∀ v ∈ ({h_s, w1} : Finset (Fin 13)), ord 2 ∈ Sch v → ord 0 ∈ Sch v ∧ ord 1 ∈ Sch v)
    (hA2_d2A : ∀ v ∈ D2.erase v_out, ord 2 ∈ Sch v → ord 0 ∈ Sch v ∨ ord 1 ∈ Sch v)
    (hA2_vo_both : ord 2 ∈ Sch v_out → ord 0 ∈ Sch v_out ∧ ord 1 ∈ Sch v_out)
    (hhi_no5_d1 : ∀ j : Fin 6, j.1 < 3 → ∀ v ∈ ({h_s, w1} : Finset (Fin 13)), ord j ∈ Sch v → avail v (ord j) ≤ 4)
    (hhi_no4_d2A : ∀ j : Fin 6, j.1 < 3 → ∀ v ∈ D2.erase v_out, ord j ∈ Sch v → avail v (ord j) ≤ 3)
    (hhi_vo4_all3 : ∀ j : Fin 6, j.1 < 3 → ord j ∈ Sch v_out → 4 ≤ avail v_out (ord j) →
      ord 0 ∈ Sch v_out ∧ ord 1 ∈ Sch v_out ∧ ord 2 ∈ Sch v_out) :
    False := by
  let A_of : Fin 6 → Finset (Fin 13) := fun i => Finset.univ.filter fun v : Fin 13 => i ∈ Sch v
  let load : Fin 6 → ℕ := fun i => (A_of i).card
  let H3 : Finset (Fin 6) := {ord 0, ord 1, ord 2}
  let E3 : Finset (Fin 6) := {ord 3, ord 4, ord 5}
  have hD2_sub : D2 ⊆ Vout := by rw [hD2_eq]; exact sdiff_subset
  have hD2_c : D2.card = 3 := by
    rw [hD2_eq, card_sdiff_of_subset (insert_subset hhV (insert_subset hsV (singleton_subset_iff.mpr hw1V))),
      hVout_c, card_insert_of_notMem (by simp [hhs, hhw1]), card_pair hsw1]
  have hh_nD2 : h ∉ D2 := by rw [hD2_eq]; simp
  have hs_nD2 : h_s ∉ D2 := by rw [hD2_eq]; simp
  have hw1_nD2 : w1 ∉ D2 := by rw [hD2_eq]; simp
  have himg_tOf : Finset.univ.image tOf = Out := eq_of_subset_of_card_le
    (fun x hx => by rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact htOf_Out i)
    (by rw [card_image_of_injective _ htOf_inj, card_univ, Fintype.card_fin, hOut6])
  have hH3_c : H3.card = 3 := by
    rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_pair (by simp [ord.injective.eq_iff])]
  have hE3_c : E3.card = 3 := by
    rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_pair (by simp [ord.injective.eq_iff])]
  have hHE_disj : ∀ c ∈ H3, c ∉ E3 := fun c hc hcE => by
    simp only [H3, E3, mem_insert, mem_singleton] at hc hcE
    rcases hc with rfl | rfl | rfl <;> rcases hcE with h' | h' | h' <;> exact absurd (ord.injective h') (by decide)
  have hHE_part : ∀ c : Fin 6, c ∈ H3 ∨ c ∈ E3 := fun c => by
    have h0 : ord.symm c = 0 ∨ ord.symm c = 1 ∨ ord.symm c = 2 ∨ ord.symm c = 3 ∨ ord.symm c = 4 ∨ ord.symm c = 5 := by
      have := (ord.symm c).2; omega
    rcases h0 with h' | h' | h' | h' | h' | h' <;> (rw [← Equiv.apply_symm_apply ord c, h']; simp [H3, E3])
  have hA_sub : ∀ c : Fin 6, A_of c ⊆ insert h_s (insert w1 D2) := fun c v hv => by
    by_contra hnv
    have h0 := hSch_out v hnv; have hpos := card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩; omega
  have ht_eq2 : ∀ t ∈ Out, (t ∩ Vout).card = 2 := by
    have hsum12 : ∑ t ∈ Out, (t ∩ Vout).card = 12 := by
      calc _ = ∑ t ∈ Out, ∑ v ∈ Vout, if v ∈ t then 1 else 0 := sum_congr rfl fun t _ => by
            rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
        _ = ∑ v ∈ Vout, ∑ t ∈ Out, if v ∈ t then 1 else 0 := sum_comm
        _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
        _ = 12 := by
          have hsp := sum_sdiff (insert_subset hhV (insert_subset hsV (singleton_subset_iff.mpr hw1V))) (f := d3)
          rw [← hD2_eq, sum_insert (by simp [hhs, hhw1]), sum_pair hsw1] at hsp
          have hD2_6 : ∑ v ∈ D2, d3 v = 6 := by
            calc _ = ∑ _v ∈ D2, 2 := sum_congr rfl hD2_d
              _ = 6 := by rw [sum_const, smul_eq_mul, hD2_c]
          omega
    intro t ht; by_contra hne
    have hge3 : 3 ≤ (t ∩ Vout).card := by have := ht_ge2 t ht; omega
    have hsp := add_sum_erase Out (fun e => (e ∩ Vout).card) ht
    have hrest : 10 ≤ ∑ e ∈ Out.erase t, (e ∩ Vout).card := by
      calc 10 = ∑ _e ∈ Out.erase t, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem ht, hOut6]
        _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase he)
    omega
  have hsum_loads : ∑ j : Fin 6, load (ord j) = 14 := by
    have h1 : ∑ j : Fin 6, load (ord j) = ∑ i : Fin 6, load i := Equiv.sum_comp ord load
    have h2 : ∑ i : Fin 6, load i = ∑ v : Fin 13, (Sch v).card := by
      calc _ = ∑ i : Fin 6, ∑ v : Fin 13, if i ∈ Sch v then 1 else 0 := sum_congr rfl fun i _ => by dsimp only [load, A_of]; rw [card_filter]
        _ = ∑ v : Fin 13, ∑ i : Fin 6, if i ∈ Sch v then 1 else 0 := sum_comm
        _ = ∑ v : Fin 13, (Sch v).card := sum_congr rfl fun v _ => by
          rw [← card_filter]; congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    have h3 : ∑ v : Fin 13, (Sch v).card = ∑ v ∈ insert h_s (insert w1 D2), (Sch v).card :=
      (sum_subset (subset_univ _) fun v _ hv => hSch_out v hv).symm
    have h4 : ∑ v ∈ insert h_s (insert w1 D2), (Sch v).card = 14 := by
      rw [sum_insert (by simp [hsw1, hs_nD2]), sum_insert hw1_nD2, hSch_s, hSch_w1,
        ← add_sum_erase D2 (fun v => (Sch v).card) hvoD2, hSch_vo]
      have h5 : ∑ v ∈ D2.erase v_out, (Sch v).card = 4 := by
        calc _ = ∑ _v ∈ D2.erase v_out, 2 := sum_congr rfl hSch_d2A
          _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hvoD2, hD2_c]
      omega
    omega
  rw [Fin.sum_univ_six] at hsum_loads
  have hld345_eq : load (ord 3) = 2 ∧ load (ord 4) = 2 ∧ load (ord 5) = 1 := by
    change load (ord 0) = 3 at hld0; change load (ord 1) = 3 at hld1; change load (ord 2) = 3 at hld2
    change load (ord 3) ≤ 2 at hld3; change load (ord 4) ≤ load (ord 3) at hld34; change load (ord 5) ≤ load (ord 4) at hld45
    omega
  have hh_N3_w1 : h ∈ N3 w1 := by
    obtain ⟨t, htOut, hht, hw1t⟩ := hw1_adj_h
    exact (hN3_mem w1 hw1V h).mpr ⟨hhw1, t, htOut, hw1t, hht⟩
  have hw1_nh_in_H3 : ∀ c ∈ H3, c ∈ Sch w1 → h ∉ tOf c := fun c hcH hcw1 hhc => by
    have hw1nt : w1 ∉ tOf c := fun h' => Finset.disjoint_left.mp (hSch_disj w1) hcw1 (hmem_tOf_forb w1 hw1V c h')
    have hav := havail_ge w1 (mem_insert_of_mem (mem_insert_self w1 D2)) c hw1nt
    have hpos : 1 ≤ (N3 w1 ∩ S6 c).card := card_pos.mpr ⟨h, mem_inter.mpr ⟨hh_N3_w1, hS6_tOf c hhc⟩⟩
    rw [hdw1] at hav
    have hle4 : avail w1 c ≤ 4 := by
      simp only [H3, mem_insert, mem_singleton] at hcH
      rcases hcH with rfl | rfl | rfl
      · exact hhi_no5_d1 0 (by decide) w1 (mem_insert_of_mem (mem_singleton_self w1)) hcw1
      · exact hhi_no5_d1 1 (by decide) w1 (mem_insert_of_mem (mem_singleton_self w1)) hcw1
      · exact hhi_no5_d1 2 (by decide) w1 (mem_insert_of_mem (mem_singleton_self w1)) hcw1
    omega
  let NonH : Finset (Fin 6) := Finset.univ.filter fun c => h ∉ tOf c
  have hNonH_c2 : NonH.card = 2 := by
    have h1 : (Finset.univ.filter fun c => h ∈ tOf c).card = 4 := by
      have himg : (Finset.univ.filter fun c => h ∈ tOf c).image tOf = Out.filter fun e => h ∈ e := by
        ext e; simp only [mem_image, mem_filter, mem_univ, true_and]; constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨htOf_Out i, hi⟩
        · rintro ⟨he, hh⟩; obtain ⟨i, _, rfl⟩ := mem_image.mp (himg_tOf.symm ▸ he); exact ⟨i, hh, rfl⟩
      rw [← card_image_of_injective _ htOf_inj, himg, hd_Out_eq h hhV, hdh4]
    have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6))) (fun c => h ∈ tOf c)
    rw [card_univ, Fintype.card_fin] at hsp; change (Finset.univ.filter fun c => h ∈ tOf c).card + NonH.card = 6 at hsp; omega
  have hw1_H3_sub : Sch w1 ∩ H3 ⊆ NonH := fun c hc => mem_filter.mpr ⟨mem_univ c, hw1_nh_in_H3 c (mem_inter.mp hc).2 (mem_inter.mp hc).1⟩
  have hw1_H3_le2 : (Sch w1 ∩ H3).card ≤ 2 := (card_le_card hw1_H3_sub).trans (le_of_eq hNonH_c2)
  have hw1_n2 : ord 2 ∉ Sch w1 := fun hw2 => by
    obtain ⟨hw0, hw1⟩ := hA2_d1 w1 (mem_insert_of_mem (mem_singleton_self w1)) hw2
    have hsub : H3 ⊆ Sch w1 ∩ H3 := fun c hc => mem_inter.mpr ⟨by
      simp only [H3, mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl | rfl; exact hw0; exact hw1; exact hw2, hc⟩
    have := card_le_card hsub; rw [hH3_c] at this; omega
  have hno_hD2_in_H3 : ∀ (e_sx e_yz : Fin 6) (x y z : Fin 13),
      x ∈ D2 → y ∈ D2 → z ∈ D2 → x ≠ y → x ≠ z → y ≠ z →
      tOf e_sx ∩ Vout = {h_s, x} → tOf e_yz ∩ Vout = {y, z} →
      e_yz ∈ H3 →
      (∀ u ∈ D2, ∃ c : Fin 6, h ∈ tOf c ∧ u ∈ tOf c) →
      ∀ c ∈ H3, h ∈ tOf c → w1 ∈ tOf c := by
    intro e_sx e_yz x y z hxD2 hyD2 hzD2 hxy hxz hyz hesx heyz heyzH hD2_h c hcH hhc
    have hD2_xyz : D2 = {x, y, z} := (eq_of_subset_of_card_le
      (insert_subset hxD2 (insert_subset hyD2 (singleton_subset_iff.mpr hzD2)))
      (by rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz, hD2_c])).symm
    have hw1_nc : w1 ∉ A_of c := fun hw1c => hw1_nh_in_H3 c hcH (mem_filter.mp hw1c).2 hhc
    have hs_nc_t : h_s ∉ tOf c := fun hsc => by
      have hsub : ({tOf c, tOf e_sx} : Finset _) ⊆ Out.filter fun e => h_s ∈ e :=
        insert_subset (mem_filter.mpr ⟨htOf_Out c, hsc⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨htOf_Out e_sx, (mem_inter.mp (hesx.symm ▸ mem_insert_self _ _)).1⟩))
      have hne : tOf c ≠ tOf e_sx := fun h' => by
        have hhh : h ∈ tOf e_sx ∩ Vout := mem_inter.mpr ⟨h' ▸ hhc, hhV⟩
        rw [hesx] at hhh; simp only [mem_insert, mem_singleton] at hhh
        rcases hhh with h'' | h''; exact hhs h''; exact hh_nD2 (h'' ▸ hxD2)
      have := card_le_card hsub; rw [card_pair hne, hd_Out_eq h_s hsV, hds1] at this; omega
    by_contra hw1nt
    have hpos : 0 < ((tOf c ∩ Vout).erase h).card := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨hhc, hhV⟩), ht_eq2 _ (htOf_Out c)]; decide
    obtain ⟨u, hu⟩ := card_pos.mp hpos
    have huh := (mem_erase.mp hu).1; have huc := (mem_inter.mp (mem_erase.mp hu).2).1; have huV := (mem_inter.mp (mem_erase.mp hu).2).2
    have hus : u ≠ h_s := fun h' => hs_nc_t (h' ▸ huc)
    have huw1 : u ≠ w1 := fun h' => hw1nt (h' ▸ huc)
    have huD2 : u ∈ D2 := hD2_eq.symm ▸ mem_sdiff.mpr ⟨huV, by simp [huh, hus, huw1]⟩
    have hAc_eq : A_of c = (insert h_s D2).erase u := by
      have hsub : A_of c ⊆ (insert h_s D2).erase u := fun v hv => by
        have hvS := (mem_filter.mp hv).2
        have hv_in : v ∈ insert h_s D2 := by
          rcases mem_insert.mp (hA_sub c hv) with rfl | hv1
          · exact mem_insert_self _ _
          · rcases mem_insert.mp hv1 with rfl | hv2
            · exact absurd hv hw1_nc
            · exact mem_insert_of_mem hv2
        exact mem_erase.mpr ⟨fun h' => Finset.disjoint_left.mp (hSch_disj u) (h' ▸ hvS) (hmem_tOf_forb u huV c huc), hv_in⟩
      have hldc3 : load c = 3 := by
        simp only [H3, mem_insert, mem_singleton] at hcH; rcases hcH with rfl | rfl | rfl; exact hld0; exact hld1; exact hld2
      exact eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (mem_insert_of_mem huD2), card_insert_of_notMem hs_nD2, hD2_c]; exact le_of_eq hldc3.symm)
    rw [hD2_xyz] at huD2; simp only [mem_insert, mem_singleton] at huD2
    rcases huD2 with h' | h' | h'
    · rw [h'] at huc hAc_eq
      have hsAc : c ∈ Sch h_s := (mem_filter.mp (show h_s ∈ A_of c from hAc_eq.symm ▸ mem_erase.mpr ⟨fun h'' => hs_nD2 (h'' ▸ hxD2), mem_insert_self _ _⟩)).2
      have hx_N3s : x ∈ N3 h_s := (hN3_mem h_s hsV x).mpr ⟨fun h' => hs_nD2 (h'.symm ▸ hxD2), tOf e_sx, htOf_Out e_sx,
        (mem_inter.mp (hesx.symm ▸ mem_insert_self _ _)).1, (mem_inter.mp (hesx.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
      have hav := havail_ge h_s (mem_insert_self _ _) c hs_nc_t
      have hpos1 : 1 ≤ (N3 h_s ∩ S6 c).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx_N3s, hS6_tOf c huc⟩⟩
      rw [hds1] at hav
      have hle4 : avail h_s c ≤ 4 := by
        simp only [H3, mem_insert, mem_singleton] at hcH; rcases hcH with rfl | rfl | rfl
        · exact hhi_no5_d1 0 (by decide) h_s (mem_insert_self _ _) hsAc
        · exact hhi_no5_d1 1 (by decide) h_s (mem_insert_self _ _) hsAc
        · exact hhi_no5_d1 2 (by decide) h_s (mem_insert_self _ _) hsAc
      omega
    · rw [h'] at huc hAc_eq
      have hzAc : c ∈ Sch z := (mem_filter.mp (show z ∈ A_of c from hAc_eq.symm ▸ mem_erase.mpr ⟨hyz.symm, mem_insert_of_mem hzD2⟩)).2
      obtain ⟨cz, hhz, hzz⟩ := hD2_h z hzD2
      have hh_N3z : h ∈ N3 z := (hN3_mem z (hD2_sub hzD2) h).mpr ⟨fun h' => hh_nD2 (h' ▸ hzD2), tOf cz, htOf_Out cz, hzz, hhz⟩
      have hy_N3z : y ∈ N3 z := (hN3_mem z (hD2_sub hzD2) y).mpr ⟨hyz, tOf e_yz, htOf_Out e_yz,
        (mem_inter.mp (heyz.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1, (mem_inter.mp (heyz.symm ▸ mem_insert_self _ _)).1⟩
      have hsub2 : ({h, y} : Finset (Fin 13)) ⊆ N3 z ∩ S6 c :=
        insert_subset (mem_inter.mpr ⟨hh_N3z, hS6_tOf c hhc⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy_N3z, hS6_tOf c huc⟩))
      have hc2 := card_le_card hsub2; rw [card_pair (fun h' : h = y => hh_nD2 (h'.symm ▸ hyD2))] at hc2
      have hznt : z ∉ tOf c := fun h' => Finset.disjoint_left.mp (hSch_disj z) hzAc (hmem_tOf_forb z (hD2_sub hzD2) c h')
      have hav := havail_ge z (mem_insert_of_mem (mem_insert_of_mem hzD2)) c hznt; rw [hD2_d z hzD2] at hav
      by_cases hzvo : z = v_out
      · subst hzvo
        have hall3 : ord 0 ∈ Sch z ∧ ord 1 ∈ Sch z ∧ ord 2 ∈ Sch z := by
          simp only [H3, mem_insert, mem_singleton] at hcH; rcases hcH with rfl | rfl | rfl
          · exact hhi_vo4_all3 0 (by decide) hzAc (by omega)
          · exact hhi_vo4_all3 1 (by decide) hzAc (by omega)
          · exact hhi_vo4_all3 2 (by decide) hzAc (by omega)
        have heyzS : e_yz ∈ Sch z := by
          simp only [H3, mem_insert, mem_singleton] at heyzH; rcases heyzH with rfl | rfl | rfl; exact hall3.1; exact hall3.2.1; exact hall3.2.2
        exact Finset.disjoint_left.mp (hSch_disj z) heyzS
          (hmem_tOf_forb z (hD2_sub hzD2) e_yz (mem_inter.mp (heyz.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1)
      · have hle3 : avail z c ≤ 3 := by
          simp only [H3, mem_insert, mem_singleton] at hcH; rcases hcH with rfl | rfl | rfl
          · exact hhi_no4_d2A 0 (by decide) z (mem_erase.mpr ⟨hzvo, hzD2⟩) hzAc
          · exact hhi_no4_d2A 1 (by decide) z (mem_erase.mpr ⟨hzvo, hzD2⟩) hzAc
          · exact hhi_no4_d2A 2 (by decide) z (mem_erase.mpr ⟨hzvo, hzD2⟩) hzAc
        omega
    · rw [h'] at huc hAc_eq
      have hyAc : c ∈ Sch y := (mem_filter.mp (show y ∈ A_of c from hAc_eq.symm ▸ mem_erase.mpr ⟨hyz, mem_insert_of_mem hyD2⟩)).2
      obtain ⟨cy, hhy, hyy⟩ := hD2_h y hyD2
      have hh_N3y : h ∈ N3 y := (hN3_mem y (hD2_sub hyD2) h).mpr ⟨fun h' => hh_nD2 (h' ▸ hyD2), tOf cy, htOf_Out cy, hyy, hhy⟩
      have hz_N3y : z ∈ N3 y := (hN3_mem y (hD2_sub hyD2) z).mpr ⟨hyz.symm, tOf e_yz, htOf_Out e_yz,
        (mem_inter.mp (heyz.symm ▸ mem_insert_self _ _)).1, (mem_inter.mp (heyz.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
      have hsub2 : ({h, z} : Finset (Fin 13)) ⊆ N3 y ∩ S6 c :=
        insert_subset (mem_inter.mpr ⟨hh_N3y, hS6_tOf c hhc⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz_N3y, hS6_tOf c huc⟩))
      have hc2 := card_le_card hsub2; rw [card_pair (fun h' : h = z => hh_nD2 (h'.symm ▸ hzD2))] at hc2
      have hynt : y ∉ tOf c := fun h' => Finset.disjoint_left.mp (hSch_disj y) hyAc (hmem_tOf_forb y (hD2_sub hyD2) c h')
      have hav := havail_ge y (mem_insert_of_mem (mem_insert_of_mem hyD2)) c hynt; rw [hD2_d y hyD2] at hav
      by_cases hyvo : y = v_out
      · subst hyvo
        have hall3 : ord 0 ∈ Sch y ∧ ord 1 ∈ Sch y ∧ ord 2 ∈ Sch y := by
          simp only [H3, mem_insert, mem_singleton] at hcH; rcases hcH with rfl | rfl | rfl
          · exact hhi_vo4_all3 0 (by decide) hyAc (by omega)
          · exact hhi_vo4_all3 1 (by decide) hyAc (by omega)
          · exact hhi_vo4_all3 2 (by decide) hyAc (by omega)
        have heyzS : e_yz ∈ Sch y := by
          simp only [H3, mem_insert, mem_singleton] at heyzH; rcases heyzH with rfl | rfl | rfl; exact hall3.1; exact hall3.2.1; exact hall3.2.2
        exact Finset.disjoint_left.mp (hSch_disj y) heyzS
          (hmem_tOf_forb y (hD2_sub hyD2) e_yz (mem_inter.mp (heyz.symm ▸ mem_insert_self _ _)).1)
      · have hle3 : avail y c ≤ 3 := by
          simp only [H3, mem_insert, mem_singleton] at hcH; rcases hcH with rfl | rfl | rfl
          · exact hhi_no4_d2A 0 (by decide) y (mem_erase.mpr ⟨hyvo, hyD2⟩) hyAc
          · exact hhi_no4_d2A 1 (by decide) y (mem_erase.mpr ⟨hyvo, hyD2⟩) hyAc
          · exact hhi_no4_d2A 2 (by decide) y (mem_erase.mpr ⟨hyvo, hyD2⟩) hyAc
        omega
  have hstruct_s_nh : (∀ t ∈ Out, ¬ (h ∈ t ∧ h_s ∈ t)) →
      ∃ (e_sx e_yz : Fin 6) (x y z : Fin 13), e_sx ≠ e_yz ∧ NonH = {e_sx, e_yz} ∧
        x ∈ D2 ∧ y ∈ D2 ∧ z ∈ D2 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        tOf e_sx ∩ Vout = {h_s, x} ∧ tOf e_yz ∩ Vout = {y, z} ∧
        (∀ u ∈ D2, ∃ c : Fin 6, h ∈ tOf c ∧ u ∈ tOf c) := by
    intro hs_nh
    have hD2_h : ∀ u ∈ D2, ∃ c : Fin 6, h ∈ tOf c ∧ u ∈ tOf c := by
      let Oh := Finset.univ.filter fun c : Fin 6 => h ∈ tOf c
      have hOh_c : Oh.card = 4 := by
        have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6))) (fun c => h ∈ tOf c)
        rw [card_univ, Fintype.card_fin] at hsp; change Oh.card + NonH.card = 6 at hsp; omega
      have hdisj : ∀ a ∈ Oh, ∀ b ∈ Oh, a ≠ b → Disjoint ((tOf a ∩ Vout).erase h) ((tOf b ∩ Vout).erase h) :=
        fun a ha b hb hab => Finset.disjoint_left.mpr fun v hva hvb => by
          have hsub : ({h, v} : Finset (Fin 13)) ⊆ tOf a ∩ tOf b :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hva).2).1, (mem_inter.mp (mem_erase.mp hvb).2).1⟩))
          have := (card_le_card hsub).trans (hlin_Out _ (htOf_Out a) _ (htOf_Out b) (fun h' => hab (htOf_inj h')))
          rw [card_pair (mem_erase.mp hva).1.symm] at this; omega
      have hun_sub : Oh.biUnion (fun c => (tOf c ∩ Vout).erase h) ⊆ insert w1 D2 := biUnion_subset.mpr fun c hc v hv => by
        have hvh := (mem_erase.mp hv).1; have hvc := (mem_inter.mp (mem_erase.mp hv).2).1; have hvV := (mem_inter.mp (mem_erase.mp hv).2).2
        have hvs : v ≠ h_s := fun h' => hs_nh (tOf c) (htOf_Out c) ⟨(mem_filter.mp hc).2, h' ▸ hvc⟩
        by_cases hvw1 : v = w1; exact hvw1 ▸ mem_insert_self _ _
        exact mem_insert_of_mem (hD2_eq.symm ▸ mem_sdiff.mpr ⟨hvV, by simp [hvh, hvs, hvw1]⟩)
      have hun_eq : Oh.biUnion (fun c => (tOf c ∩ Vout).erase h) = insert w1 D2 := eq_of_subset_of_card_le hun_sub (by
        rw [card_biUnion hdisj, card_insert_of_notMem hw1_nD2, hD2_c]
        have : ∑ c ∈ Oh, ((tOf c ∩ Vout).erase h).card = 4 := by
          calc _ = ∑ _c ∈ Oh, 1 := sum_congr rfl fun c hc => by rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hc).2, hhV⟩), ht_eq2 _ (htOf_Out c)]
            _ = 4 := by rw [sum_const, smul_eq_mul, hOh_c, mul_one]
        omega)
      intro u hu
      obtain ⟨c, hc, huc⟩ := mem_biUnion.mp (hun_eq.symm ▸ mem_insert_of_mem hu)
      exact ⟨c, (mem_filter.mp hc).2, (mem_inter.mp (mem_erase.mp huc).2).1⟩
    obtain ⟨es, hes⟩ := card_pos.mp (by rw [hd_Out_eq h_s hsV, hds1]; decide : 0 < (Out.filter fun e => h_s ∈ e).card)
    obtain ⟨e_sx, _, he_sx⟩ := mem_image.mp (himg_tOf.symm ▸ (mem_filter.mp hes).1)
    have hs_in_esx : h_s ∈ tOf e_sx := he_sx ▸ (mem_filter.mp hes).2
    have hh_nesx : h ∉ tOf e_sx := fun hh => hs_nh _ (htOf_Out e_sx) ⟨hh, hs_in_esx⟩
    have hesx_NonH : e_sx ∈ NonH := mem_filter.mpr ⟨mem_univ e_sx, hh_nesx⟩
    have her_c1 : (NonH.erase e_sx).card = 1 := by rw [card_erase_of_mem hesx_NonH, hNonH_c2]
    obtain ⟨e_yz, heyz_eq⟩ := card_eq_one.mp her_c1
    have heyz_er : e_yz ∈ NonH.erase e_sx := heyz_eq ▸ mem_singleton_self e_yz
    have he_ne : e_sx ≠ e_yz := (mem_erase.mp heyz_er).1.symm
    have heyz_NonH : e_yz ∈ NonH := mem_of_mem_erase heyz_er
    have hNonH_eq : NonH = {e_sx, e_yz} := by
      ext c; simp only [mem_insert, mem_singleton]; constructor
      · intro hc; by_cases h' : c = e_sx; exact Or.inl h'
        exact Or.inr (mem_singleton.mp (heyz_eq ▸ mem_erase.mpr ⟨h', hc⟩))
      · rintro (rfl | rfl); exact hesx_NonH; exact heyz_NonH
    have hw1_nNonH : ∀ c ∈ NonH, w1 ∉ tOf c := fun c hc hw1c => by
      obtain ⟨thw, hthwOut, hhthw, hw1thw⟩ := hw1_adj_h
      have hne : tOf c ≠ thw := fun h' => (mem_filter.mp hc).2 (h' ▸ hhthw)
      have hsub : ({tOf c, thw} : Finset _) ⊆ Out.filter fun e => w1 ∈ e :=
        insert_subset (mem_filter.mpr ⟨htOf_Out c, hw1c⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hthwOut, hw1thw⟩))
      have := card_le_card hsub; rw [card_pair hne, hd_Out_eq w1 hw1V, hdw1] at this; omega
    have hs_neyz : h_s ∉ tOf e_yz := fun hsyz => by
      have hsub : ({tOf e_sx, tOf e_yz} : Finset _) ⊆ Out.filter fun e => h_s ∈ e :=
        insert_subset (mem_filter.mpr ⟨htOf_Out e_sx, hs_in_esx⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨htOf_Out e_yz, hsyz⟩))
      have := card_le_card hsub; rw [card_pair (fun h' => he_ne (htOf_inj h')), hd_Out_eq h_s hsV, hds1] at this; omega
    have hx_c1 : ((tOf e_sx ∩ Vout).erase h_s).card = 1 := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨hs_in_esx, hsV⟩), ht_eq2 _ (htOf_Out e_sx)]
    obtain ⟨x, hx_eq⟩ := card_eq_one.mp hx_c1
    have hx_er := hx_eq ▸ mem_singleton_self x
    have hxs : x ≠ h_s := (mem_erase.mp hx_er).1
    have hx_esx : x ∈ tOf e_sx := (mem_inter.mp (mem_erase.mp hx_er).2).1
    have hxV : x ∈ Vout := (mem_inter.mp (mem_erase.mp hx_er).2).2
    have hxD2 : x ∈ D2 := hD2_eq.symm ▸ mem_sdiff.mpr ⟨hxV, by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h' => hh_nesx (h' ▸ hx_esx), hxs, fun h' => hw1_nNonH e_sx hesx_NonH (h' ▸ hx_esx)⟩⟩
    have hesx_eq : tOf e_sx ∩ Vout = {h_s, x} := by
      ext v; simp only [mem_insert, mem_singleton]; constructor
      · intro hv; by_cases h' : v = h_s; exact Or.inl h'
        exact Or.inr (mem_singleton.mp (hx_eq ▸ mem_erase.mpr ⟨h', hv⟩))
      · rintro (rfl | rfl); exact mem_inter.mpr ⟨hs_in_esx, hsV⟩; exact mem_inter.mpr ⟨hx_esx, hxV⟩
    obtain ⟨y, z, hyz, heyz_eq'⟩ := card_eq_two.mp (ht_eq2 _ (htOf_Out e_yz))
    have hy_m : y ∈ tOf e_yz ∩ Vout := heyz_eq' ▸ mem_insert_self y {z}
    have hz_m : z ∈ tOf e_yz ∩ Vout := heyz_eq' ▸ mem_insert_of_mem (mem_singleton_self z)
    have hyD2 : y ∈ D2 := hD2_eq.symm ▸ mem_sdiff.mpr ⟨(mem_inter.mp hy_m).2, by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h' => (mem_filter.mp heyz_NonH).2 (h' ▸ (mem_inter.mp hy_m).1), fun h' => hs_neyz (h' ▸ (mem_inter.mp hy_m).1),
        fun h' => hw1_nNonH e_yz heyz_NonH (h' ▸ (mem_inter.mp hy_m).1)⟩⟩
    have hzD2 : z ∈ D2 := hD2_eq.symm ▸ mem_sdiff.mpr ⟨(mem_inter.mp hz_m).2, by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h' => (mem_filter.mp heyz_NonH).2 (h' ▸ (mem_inter.mp hz_m).1), fun h' => hs_neyz (h' ▸ (mem_inter.mp hz_m).1),
        fun h' => hw1_nNonH e_yz heyz_NonH (h' ▸ (mem_inter.mp hz_m).1)⟩⟩
    have hx_neyz : x ∉ tOf e_yz := fun hxyz => by
      obtain ⟨cx, hhx, hxx⟩ := hD2_h x hxD2
      have hne1 : tOf cx ≠ tOf e_sx := fun h' => hh_nesx (h' ▸ hhx)
      have hne2 : tOf cx ≠ tOf e_yz := fun h' => (mem_filter.mp heyz_NonH).2 (h' ▸ hhx)
      have hne3 : tOf e_sx ≠ tOf e_yz := fun h' => he_ne (htOf_inj h')
      have hsub : ({tOf cx, tOf e_sx, tOf e_yz} : Finset _) ⊆ Out.filter fun e => x ∈ e :=
        insert_subset (mem_filter.mpr ⟨htOf_Out cx, hxx⟩) (insert_subset (mem_filter.mpr ⟨htOf_Out e_sx, hx_esx⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨htOf_Out e_yz, hxyz⟩)))
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3, hd_Out_eq x hxV, hD2_d x hxD2] at hc; omega
    have hxy : x ≠ y := fun h' => hx_neyz (h' ▸ (mem_inter.mp hy_m).1)
    have hxz : x ≠ z := fun h' => hx_neyz (h' ▸ (mem_inter.mp hz_m).1)
    exact ⟨e_sx, e_yz, x, y, z, he_ne, hNonH_eq, hxD2, hyD2, hzD2, hxy, hxz, hyz, hesx_eq, heyz_eq', hD2_h⟩
  by_cases hw1_le1 : (Sch w1 ∩ H3).card ≤ 1
  · have hE3_sub_w1 : E3 ⊆ Sch w1 := by
      have hsp := card_union_of_disjoint (Finset.disjoint_left.mpr fun c h1 h2 => hHE_disj c (mem_inter.mp h1).2 (mem_inter.mp h2).2 : Disjoint (Sch w1 ∩ H3) (Sch w1 ∩ E3))
      have hun : (Sch w1 ∩ H3) ∪ (Sch w1 ∩ E3) = Sch w1 := by
        ext c; simp only [mem_union, mem_inter]; exact ⟨fun h => h.elim And.left And.left, fun h => (hHE_part c).imp (And.intro h) (And.intro h)⟩
      rw [hun, hSch_w1] at hsp
      have hEq : Sch w1 ∩ E3 = E3 := eq_of_subset_of_card_le inter_subset_right (by rw [hE3_c]; omega)
      exact hEq ▸ inter_subset_left
    have hA5_eq : A_of (ord 5) = {w1} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ w1, hE3_sub_w1 (by simp [E3])⟩))
      (by rw [card_singleton]; exact le_of_eq hld345_eq.2.2)).symm
    have hcut5 : ∀ v : Fin 13, v ≠ w1 → (∃ c ∈ H3, c ∈ Sch v) → ord 5 ∈ forbid v := fun v hvw ⟨c, hcH, hcv⟩ => by
      have hldc3 : load c = 3 := by simp only [H3, mem_insert, mem_singleton] at hcH; rcases hcH with rfl | rfl | rfl; exact hld0; exact hld1; exact hld2
      obtain ⟨R, hcR, h5R, _, hR⟩ := hcut c (ord 5) (by change load (ord 5) + 2 ≤ load c; omega)
      exact (hR c hcR v hcv (ord 5) h5R).resolve_left fun h5v => hvw (mem_singleton.mp (hA5_eq ▸ mem_filter.mpr ⟨mem_univ v, h5v⟩))
    have hs_in_H3 : ∃ c ∈ H3, c ∈ Sch h_s := by
      by_contra hno; push Not at hno
      have hsub : Sch h_s ⊆ {ord 3, ord 4} := fun c hc => by
        have hcE := (hHE_part c).resolve_left fun hH => hno c hH hc
        simp only [E3, mem_insert, mem_singleton] at hcE
        rcases hcE with rfl | rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)
        exact absurd (mem_singleton.mp (hA5_eq ▸ mem_filter.mpr ⟨mem_univ h_s, hc⟩)) hsw1
      have := card_le_card hsub; rw [card_pair (by simp [ord.injective.eq_iff]), hSch_s] at this; omega
    have h5_forb_s : ord 5 ∈ forbid h_s := hcut5 h_s hsw1 hs_in_H3
    have hs_in5 : h_s ∈ tOf (ord 5) := by
      have hfs_eq : forbid h_s = {ord 5} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr h5_forb_s) (by rw [card_singleton, hforb_s1])).symm
      obtain ⟨es, hes⟩ := card_pos.mp (by rw [hd_Out_eq h_s hsV, hds1]; decide : 0 < (Out.filter fun e => h_s ∈ e).card)
      obtain ⟨is, _, his⟩ := mem_image.mp (himg_tOf.symm ▸ (mem_filter.mp hes).1)
      have hisf := hmem_tOf_forb h_s hsV is (his ▸ (mem_filter.mp hes).2)
      rw [hfs_eq] at hisf; rw [mem_singleton.mp hisf] at his; exact his ▸ (mem_filter.mp hes).2
    have hD2_H3_ge2 : 2 ≤ (D2.filter fun v => ∃ c ∈ H3, c ∈ Sch v).card := by
      have hvo_H3 : ∃ c ∈ H3, c ∈ Sch v_out := by
        by_contra hno; push Not at hno
        have hsub : Sch v_out ⊆ {ord 3, ord 4} := fun c hc => by
          have hcE := (hHE_part c).resolve_left fun hH => hno c hH hc
          simp only [E3, mem_insert, mem_singleton] at hcE
          rcases hcE with rfl | rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)
          exact absurd (mem_singleton.mp (show v_out ∈ ({w1} : Finset (Fin 13)) from hA5_eq ▸ mem_filter.mpr ⟨mem_univ v_out, hc⟩)) (fun h' : v_out = w1 => hw1_nD2 (h' ▸ hvoD2))
        have := card_le_card hsub; rw [card_pair (by simp [ord.injective.eq_iff]), hSch_vo] at this; omega
      have hno2_avoid : (D2.filter fun v => ¬ ∃ c ∈ H3, c ∈ Sch v).card ≤ 1 := by
        have hsub : D2.filter (fun v => ¬ ∃ c ∈ H3, c ∈ Sch v) ⊆ (A_of (ord 3)).erase w1 := fun v hv => by
          have hvD2 := (mem_filter.mp hv).1; have hnv := (mem_filter.mp hv).2
          have hv_nvo : v ≠ v_out := fun h' => hnv (h' ▸ hvo_H3)
          have hsub34 : Sch v ⊆ {ord 3, ord 4} := fun c hc => by
            have hcE := (hHE_part c).resolve_left fun hH => hnv ⟨c, hH, hc⟩
            simp only [E3, mem_insert, mem_singleton] at hcE
            rcases hcE with rfl | rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)
            exact absurd (mem_singleton.mp (show v ∈ ({w1} : Finset (Fin 13)) from hA5_eq ▸ mem_filter.mpr ⟨mem_univ v, hc⟩)) (fun h' : v = w1 => hw1_nD2 (h' ▸ hvD2))
          have hEq : Sch v = {ord 3, ord 4} := eq_of_subset_of_card_le hsub34
            (by rw [card_pair (by simp [ord.injective.eq_iff]), hSch_d2A v (mem_erase.mpr ⟨hv_nvo, hvD2⟩)])
          exact mem_erase.mpr ⟨fun h' => hw1_nD2 (h' ▸ hvD2), mem_filter.mpr ⟨mem_univ v, hEq.symm ▸ mem_insert_self _ _⟩⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ w1, hE3_sub_w1 (by simp [E3])⟩)]; change load (ord 3) - 1 ≤ 1; omega)
      have hsp := card_filter_add_card_filter_not (s := D2) (fun v => ∃ c ∈ H3, c ∈ Sch v); omega
    have hs_nh : ∀ t ∈ Out, ¬ (h ∈ t ∧ h_s ∈ t) := fun t htOut ⟨hht, hst⟩ => by
      have ht_eq5 : t = tOf (ord 5) := by
        by_contra hne
        have hsub : ({t, tOf (ord 5)} : Finset _) ⊆ Out.filter fun e => h_s ∈ e :=
          insert_subset (mem_filter.mpr ⟨htOut, hst⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨htOf_Out (ord 5), hs_in5⟩))
        have := card_le_card hsub; rw [card_pair hne, hd_Out_eq h_s hsV, hds1] at this; omega
      have hh5 : h ∈ tOf (ord 5) := ht_eq5 ▸ hht
      have h5_eq : tOf (ord 5) ∩ Vout = {h, h_s} := (eq_of_subset_of_card_le
        (insert_subset (mem_inter.mpr ⟨hh5, hhV⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hs_in5, hsV⟩)))
        (by rw [card_pair hhs, ht_eq2 _ (htOf_Out (ord 5))])).symm
      have hno_h : ∀ v ∈ D2.filter (fun v => ∃ c ∈ H3, c ∈ Sch v), ∀ e ∈ Out, h ∈ e → v ∉ e := fun v hv e heOut hhe hve => by
        have hvD2 := (mem_filter.mp hv).1
        have hvn5 : v ∉ tOf (ord 5) := fun hv5 => by
          have hm : v ∈ ({h, h_s} : Finset (Fin 13)) := h5_eq ▸ mem_inter.mpr ⟨hv5, hD2_sub hvD2⟩
          simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hh_nD2 hvD2; exact hs_nD2 hvD2
        exact hforb_d2_hit v hvD2 (ord 5) hvn5
          ⟨h, mem_inter.mpr ⟨(hN3_mem v (hD2_sub hvD2) h).mpr ⟨fun h' => hh_nD2 (h' ▸ hvD2), e, heOut, hve, hhe⟩, hS6_tOf (ord 5) hh5⟩⟩
          (hcut5 v (fun h' => hw1_nD2 (h' ▸ hvD2)) (mem_filter.mp hv).2)
      let Oh := Out.filter fun e => h ∈ e
      have hdisj : ∀ e1 ∈ Oh, ∀ e2 ∈ Oh, e1 ≠ e2 → Disjoint ((e1 ∩ Vout).erase h) ((e2 ∩ Vout).erase h) :=
        fun e1 h1 e2 h2 hne => Finset.disjoint_left.mpr fun v hv1 hv2 => by
          have hsub : ({h, v} : Finset (Fin 13)) ⊆ e1 ∩ e2 :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hv1).2).1, (mem_inter.mp (mem_erase.mp hv2).2).1⟩))
          have := (card_le_card hsub).trans (hlin_Out e1 (mem_filter.mp h1).1 e2 (mem_filter.mp h2).1 hne)
          rw [card_pair (mem_erase.mp hv1).1.symm] at this; omega
      have hun_sub : Oh.biUnion (fun e => (e ∩ Vout).erase h) ⊆ (Vout.erase h) \ (D2.filter fun v => ∃ c ∈ H3, c ∈ Sch v) :=
        biUnion_subset.mpr fun e he v hv => mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hv).1, (mem_inter.mp (mem_erase.mp hv).2).2⟩,
          fun hvF => hno_h v hvF e (mem_filter.mp he).1 (mem_filter.mp he).2 (mem_inter.mp (mem_erase.mp hv).2).1⟩
      have hcard_l : (Oh.biUnion fun e => (e ∩ Vout).erase h).card = 4 := by
        rw [card_biUnion hdisj]
        calc _ = ∑ _e ∈ Oh, 1 := sum_congr rfl fun e he => by rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp he).2, hhV⟩), ht_eq2 e (mem_filter.mp he).1]
          _ = 4 := by rw [sum_const, smul_eq_mul, hd_Out_eq h hhV, hdh4, mul_one]
      have hsub_er : D2.filter (fun v => ∃ c ∈ H3, c ∈ Sch v) ⊆ Vout.erase h := fun v hv =>
        mem_erase.mpr ⟨fun h' => hh_nD2 (h' ▸ (mem_filter.mp hv).1), hD2_sub (mem_filter.mp hv).1⟩
      have hc := card_le_card hun_sub; rw [hcard_l, card_sdiff_of_subset hsub_er, card_erase_of_mem hhV, hVout_c] at hc; omega
    obtain ⟨e_sx, e_yz, x, y, z, he_ne, hNonH_eq, hxD2, hyD2, hzD2, hxy, hxz, hyz, hesx, heyz, hD2_h⟩ := hstruct_s_nh hs_nh
    have hesx_eq5 : e_sx = ord 5 := by
      by_contra hne
      have hsub : ({tOf e_sx, tOf (ord 5)} : Finset _) ⊆ Out.filter fun e => h_s ∈ e :=
        insert_subset (mem_filter.mpr ⟨htOf_Out e_sx, (mem_inter.mp (hesx.symm ▸ mem_insert_self _ _)).1⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨htOf_Out (ord 5), hs_in5⟩))
      have := card_le_card hsub; rw [card_pair (fun h' => hne (htOf_inj h')), hd_Out_eq h_s hsV, hds1] at this; omega
    have hw1_H3_pos : 0 < (Sch w1 ∩ H3).card := by
      have hsp := card_union_of_disjoint (Finset.disjoint_left.mpr fun c h1 h2 => hHE_disj c (mem_inter.mp h1).2 (mem_inter.mp h2).2 : Disjoint (Sch w1 ∩ H3) (Sch w1 ∩ E3))
      have hun : (Sch w1 ∩ H3) ∪ (Sch w1 ∩ E3) = Sch w1 := by
        ext c; simp only [mem_union, mem_inter]; exact ⟨fun h => h.elim And.left And.left, fun h => (hHE_part c).imp (And.intro h) (And.intro h)⟩
      rw [hun, hSch_w1] at hsp; have := card_le_card (inter_subset_right (s₁ := Sch w1) (s₂ := E3)); rw [hE3_c] at this; omega
    obtain ⟨cw1, hcw1⟩ := card_pos.mp hw1_H3_pos
    have hcw1_NonH : cw1 ∈ NonH := hw1_H3_sub hcw1
    rw [hNonH_eq, hesx_eq5] at hcw1_NonH; simp only [mem_insert, mem_singleton] at hcw1_NonH
    have heyzH : e_yz ∈ H3 := by
      rcases hcw1_NonH with h5 | hyz'
      · exact absurd (h5 ▸ (mem_inter.mp hcw1).2) (fun hH => hHE_disj (ord 5) hH (by simp [E3]))
      · exact hyz' ▸ (mem_inter.mp hcw1).2
    have her_c2 : (H3.erase e_yz).card = 2 := by rw [card_erase_of_mem heyzH, hH3_c]
    obtain ⟨c1, c2, hc12, her_eq⟩ := card_eq_two.mp her_c2
    have hc1_er : c1 ∈ H3.erase e_yz := her_eq ▸ mem_insert_self c1 {c2}
    have hc2_er : c2 ∈ H3.erase e_yz := her_eq ▸ mem_insert_of_mem (mem_singleton_self c2)
    have hc1H := mem_of_mem_erase hc1_er; have hc2H := mem_of_mem_erase hc2_er
    have hc1_h : h ∈ tOf c1 := by
      by_contra hnh
      have hm : c1 ∈ ({ord 5, e_yz} : Finset (Fin 6)) := hesx_eq5 ▸ hNonH_eq ▸ mem_filter.mpr ⟨mem_univ c1, hnh⟩
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl; exact hHE_disj (ord 5) hc1H (by simp [E3]); exact (mem_erase.mp hc1_er).1 rfl
    have hc2_h : h ∈ tOf c2 := by
      by_contra hnh
      have hm : c2 ∈ ({ord 5, e_yz} : Finset (Fin 6)) := hesx_eq5 ▸ hNonH_eq ▸ mem_filter.mpr ⟨mem_univ c2, hnh⟩
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl; exact hHE_disj (ord 5) hc2H (by simp [E3]); exact (mem_erase.mp hc2_er).1 rfl
    have hw1_c1 := hno_hD2_in_H3 e_sx e_yz x y z hxD2 hyD2 hzD2 hxy hxz hyz hesx heyz heyzH hD2_h c1 hc1H hc1_h
    have hw1_c2 := hno_hD2_in_H3 e_sx e_yz x y z hxD2 hyD2 hzD2 hxy hxz hyz hesx heyz heyzH hD2_h c2 hc2H hc2_h
    have hsub : ({tOf c1, tOf c2} : Finset _) ⊆ Out.filter fun e => w1 ∈ e :=
      insert_subset (mem_filter.mpr ⟨htOf_Out c1, hw1_c1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨htOf_Out c2, hw1_c2⟩))
    have := card_le_card hsub; rw [card_pair (fun h' => hc12 (htOf_inj h')), hd_Out_eq w1 hw1V, hdw1] at this; omega
  · have hw1_H3_2 : (Sch w1 ∩ H3).card = 2 := by omega
    have hNonH_eq_w1 : Sch w1 ∩ H3 = NonH := eq_of_subset_of_card_le hw1_H3_sub (by rw [hw1_H3_2, hNonH_c2])
    have hNonH_01 : NonH = {ord 0, ord 1} := by
      have hsub : Sch w1 ∩ H3 ⊆ {ord 0, ord 1} := fun c hc => by
        have hcH := (mem_inter.mp hc).2; simp only [H3, mem_insert, mem_singleton] at hcH
        rcases hcH with rfl | rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)
        exact absurd (mem_inter.mp hc).1 hw1_n2
      rw [← hNonH_eq_w1]
      exact eq_of_subset_of_card_le hsub (by rw [card_pair (by simp [ord.injective.eq_iff]), hw1_H3_2])
    have hh_in2 : h ∈ tOf (ord 2) := by
      by_contra hnh
      have hm : ord 2 ∈ ({ord 0, ord 1} : Finset (Fin 6)) := hNonH_01 ▸ mem_filter.mpr ⟨mem_univ _, hnh⟩
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h' | h' <;> exact absurd (ord.injective h') (by decide)
    by_cases hs_adj_h : ∃ t ∈ Out, h ∈ t ∧ h_s ∈ t
    · obtain ⟨ths, hthsOut, hhths, hsths⟩ := hs_adj_h
      have hs_n2 : ord 2 ∉ Sch h_s := fun hs2 => by
        have hsnt : h_s ∉ tOf (ord 2) := fun h' => Finset.disjoint_left.mp (hSch_disj h_s) hs2 (hmem_tOf_forb h_s hsV (ord 2) h')
        have hh_N3s : h ∈ N3 h_s := (hN3_mem h_s hsV h).mpr ⟨hhs, ths, hthsOut, hsths, hhths⟩
        have hav := havail_ge h_s (mem_insert_self _ _) (ord 2) hsnt
        have hpos : 1 ≤ (N3 h_s ∩ S6 (ord 2)).card := card_pos.mpr ⟨h, mem_inter.mpr ⟨hh_N3s, hS6_tOf (ord 2) hh_in2⟩⟩
        rw [hds1] at hav; have hle4 := hhi_no5_d1 2 (by decide) h_s (mem_insert_self _ _) hs2; omega
      have hA2_eq_D2 : A_of (ord 2) = D2 := by
        have hsub : A_of (ord 2) ⊆ D2 := fun v hv => by
          rcases mem_insert.mp (hA_sub (ord 2) hv) with rfl | hv1
          · exact absurd (mem_filter.mp hv).2 hs_n2
          · rcases mem_insert.mp hv1 with rfl | hv2
            · exact absurd (mem_filter.mp hv).2 hw1_n2
            · exact hv2
        exact eq_of_subset_of_card_le hsub (by rw [hD2_c]; change load (ord 2) = 3 at hld2; change 3 ≤ load (ord 2); omega)
      have h01_sub_D2 : ∀ j : Fin 6, j = 0 ∨ j = 1 → tOf (ord j) ∩ Vout ⊆ D2 := fun j hj v hv => by
        have hm : ord j ∈ NonH := hNonH_01.symm ▸ (by rcases hj with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _))
        have hnh : h ∉ tOf (ord j) := (mem_filter.mp hm).2
        have hns : h_s ∉ tOf (ord j) := fun hsj => by
          have hne : tOf (ord j) ≠ ths := fun h' => hnh (h' ▸ hhths)
          have hsub : ({tOf (ord j), ths} : Finset _) ⊆ Out.filter fun e => h_s ∈ e :=
            insert_subset (mem_filter.mpr ⟨htOf_Out (ord j), hsj⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hthsOut, hsths⟩))
          have := card_le_card hsub; rw [card_pair hne, hd_Out_eq h_s hsV, hds1] at this; omega
        have hnw1 : w1 ∉ tOf (ord j) := fun hwj => by
          obtain ⟨thw, hthwOut, hhthw, hw1thw⟩ := hw1_adj_h
          have hne : tOf (ord j) ≠ thw := fun h' => hnh (h' ▸ hhthw)
          have hsub : ({tOf (ord j), thw} : Finset _) ⊆ Out.filter fun e => w1 ∈ e :=
            insert_subset (mem_filter.mpr ⟨htOf_Out (ord j), hwj⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hthwOut, hw1thw⟩))
          have := card_le_card hsub; rw [card_pair hne, hd_Out_eq w1 hw1V, hdw1] at this; omega
        exact hD2_eq.symm ▸ mem_sdiff.mpr ⟨(mem_inter.mp hv).2, by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h' => hnh (h' ▸ (mem_inter.mp hv).1), fun h' => hns (h' ▸ (mem_inter.mp hv).1), fun h' => hnw1 (h' ▸ (mem_inter.mp hv).1)⟩⟩
      have hinter_pos : 0 < ((tOf (ord 0) ∩ Vout) ∩ (tOf (ord 1) ∩ Vout)).card := by
        have h1 := card_union_add_card_inter (tOf (ord 0) ∩ Vout) (tOf (ord 1) ∩ Vout)
        have hle := card_le_card (union_subset (h01_sub_D2 0 (Or.inl rfl)) (h01_sub_D2 1 (Or.inr rfl)))
        rw [ht_eq2 _ (htOf_Out (ord 0)), ht_eq2 _ (htOf_Out (ord 1))] at h1; rw [hD2_c] at hle; omega
      obtain ⟨u, hu⟩ := card_pos.mp hinter_pos
      have hu0 := (mem_inter.mp (mem_inter.mp hu).1).1; have hu1 := (mem_inter.mp (mem_inter.mp hu).2).1
      have huD2 : u ∈ D2 := h01_sub_D2 0 (Or.inl rfl) (mem_inter.mp hu).1
      have huA2 : ord 2 ∈ Sch u := (mem_filter.mp (show u ∈ A_of (ord 2) from hA2_eq_D2.symm ▸ huD2)).2
      have hu_n0 : ord 0 ∉ Sch u := fun h' => Finset.disjoint_left.mp (hSch_disj u) h' (hmem_tOf_forb u (hD2_sub huD2) (ord 0) hu0)
      have hu_n1 : ord 1 ∉ Sch u := fun h' => Finset.disjoint_left.mp (hSch_disj u) h' (hmem_tOf_forb u (hD2_sub huD2) (ord 1) hu1)
      by_cases huvo : u = v_out
      · exact hu_n0 (huvo ▸ (hA2_vo_both (huvo ▸ huA2)).1)
      · rcases hA2_d2A u (mem_erase.mpr ⟨huvo, huD2⟩) huA2 with h0 | h1; exact hu_n0 h0; exact hu_n1 h1
    · push Not at hs_adj_h
      obtain ⟨e_sx, e_yz, x, y, z, he_ne, hNonH_eq, hxD2, hyD2, hzD2, hxy, hxz, hyz, hesx, heyz, hD2_h⟩ :=
        hstruct_s_nh (fun t ht ⟨h1, h2⟩ => hs_adj_h t ht h1 h2)
      have h01_eq : ({ord 0, ord 1} : Finset (Fin 6)) = {e_sx, e_yz} := hNonH_01.symm.trans hNonH_eq
      have heyzH : e_yz ∈ H3 := by
        have hm : e_yz ∈ ({ord 0, ord 1} : Finset (Fin 6)) := h01_eq.symm ▸ mem_insert_of_mem (mem_singleton_self e_yz)
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with h' | h'; rw [h']; exact mem_insert_self _ _; rw [h']; exact mem_insert_of_mem (mem_insert_self _ _)
      have _hw1_in2 := hno_hD2_in_H3 e_sx e_yz x y z hxD2 hyD2 hzD2 hxy hxz hyz hesx heyz heyzH hD2_h (ord 2)
        (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hh_in2
      have hs_n2 : ord 2 ∉ Sch h_s := fun hs2 => by
        obtain ⟨hs0, hs1⟩ := hA2_d1 h_s (mem_insert_self _ _) hs2
        have hm : e_sx ∈ ({ord 0, ord 1} : Finset (Fin 6)) := h01_eq.symm ▸ mem_insert_self _ _
        have hs_esx : e_sx ∈ Sch h_s := by simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hs0; exact hs1
        exact Finset.disjoint_left.mp (hSch_disj h_s) hs_esx
          (hmem_tOf_forb h_s hsV e_sx (mem_inter.mp (hesx.symm ▸ mem_insert_self _ _)).1)
      have hA2_eq_D2 : A_of (ord 2) = D2 := by
        have hsub : A_of (ord 2) ⊆ D2 := fun v hv => by
          rcases mem_insert.mp (hA_sub (ord 2) hv) with rfl | hv1
          · exact absurd (mem_filter.mp hv).2 hs_n2
          · rcases mem_insert.mp hv1 with rfl | hv2
            · exact absurd (mem_filter.mp hv).2 hw1_n2
            · exact hv2
        exact eq_of_subset_of_card_le hsub (by rw [hD2_c]; change load (ord 2) = 3 at hld2; change 3 ≤ load (ord 2); omega)
      obtain ⟨hvo0, hvo1⟩ := hA2_vo_both (mem_filter.mp (show v_out ∈ A_of (ord 2) from hA2_eq_D2.symm ▸ hvoD2)).2
      have hvo_esx : e_sx ∈ Sch v_out := by
        have hm : e_sx ∈ ({ord 0, ord 1} : Finset (Fin 6)) := h01_eq.symm ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hvo0; exact hvo1
      have hvo_eyz : e_yz ∈ Sch v_out := by
        have hm : e_yz ∈ ({ord 0, ord 1} : Finset (Fin 6)) := h01_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hvo0; exact hvo1
      have hD2_xyz : D2 = {x, y, z} := (eq_of_subset_of_card_le
        (insert_subset hxD2 (insert_subset hyD2 (singleton_subset_iff.mpr hzD2)))
        (by rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz, hD2_c])).symm
      rw [hD2_xyz] at hvoD2; simp only [mem_insert, mem_singleton] at hvoD2
      rcases hvoD2 with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (hSch_disj v_out) hvo_esx
          (hmem_tOf_forb v_out (hD2_sub hxD2) e_sx (mem_inter.mp (hesx.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1)
      · exact Finset.disjoint_left.mp (hSch_disj v_out) hvo_eyz
          (hmem_tOf_forb v_out (hD2_sub hyD2) e_yz (mem_inter.mp (heyz.symm ▸ mem_insert_self _ _)).1)
      · exact Finset.disjoint_left.mp (hSch_disj v_out) hvo_eyz
          (hmem_tOf_forb v_out (hD2_sub hzD2) e_yz (mem_inter.mp (heyz.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1)

set_option maxHeartbeats 1200000 in
/-- At step t >= 2 with load (ord t) = 3, at least one vertex in A_of (ord t) has score >= 3. -/
lemma fano_out6_h1_hi_t23
    (Vout : Finset (Fin 13)) (Out : Finset (Finset (Fin 13)))
    (hVout_c : Vout.card = 6) (hOut6 : Out.card = 6)
    (hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1)
    (ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card)
    (d3 : Fin 13 → ℕ)
    (hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u)
    (hd4 : ∀ v ∈ Vout, d3 v ≤ 4)
    (hsum_sub : ∀ H' ⊆ Vout, ∑ v ∈ H', d3 v ≤ 6 + H'.card * (H'.card - 1) / 2)
    (hsum_Vout_ge12 : 12 ≤ ∑ v ∈ Vout, d3 v)
    (H act D0 D1 D2 : Finset (Fin 13))
    (hH_def : H = Vout.filter fun v => 3 ≤ d3 v)
    (hact_def : act = Vout.filter fun v => d3 v ≤ 2)
    (hD0_def : D0 = Vout.filter fun v => d3 v = 0)
    (hD1_def : D1 = Vout.filter fun v => d3 v = 1)
    (hD2_def : D2 = Vout.filter fun v => d3 v = 2)
    (hH_pos : H.Nonempty) (hn0_le1 : D0.card ≤ 1)
    (tOf : Fin 6 → Finset (Fin 13))
    (htOf_Out : ∀ i, tOf i ∈ Out) (htOf_inj : Function.Injective tOf)
    (S6 : Fin 6 → Finset (Fin 13))
    (hS6_tOf : ∀ i, tOf i ⊆ S6 i)
    (N3 : Fin 13 → Finset (Fin 13))
    (hN3_mem : ∀ v ∈ Vout, ∀ w : Fin 13, w ∈ N3 v ↔ w ≠ v ∧ ∃ t ∈ Out, v ∈ t ∧ w ∈ t)
    (avail : Fin 13 → Fin 6 → ℕ)
    (havail_ge : ∀ v ∈ act, ∀ i : Fin 6, v ∉ tOf i → 6 - 2 * d3 v + (N3 v ∩ S6 i).card ≤ avail v i)
    (s : Fin 13) (hs_act : s ∈ act) (hs_min : ∀ v ∈ act, d3 s ≤ d3 v)
    (hs_nonadj : H.card = 1 → D0.card = 0 → D1.card = 2 → ∀ h ∈ H, ∀ w ∈ D1, w ≠ s → ∃ t ∈ Out, h ∈ t ∧ w ∈ t)
    (A_last : Finset (Fin 13)) (hA_sub : A_last ⊆ act) (hA_card : A_last.card = min act.card 4)
    (hs_A : s ∈ A_last)
    (hD01_A : ∀ v ∈ Vout, d3 v ≤ 1 → v ∈ A_last)
    (rem : Fin 13 → ℕ)
    (hrem_def : ∀ v, rem v = if v ∈ act then (7 - 2 * d3 v - (if v = s then 1 else 0)) - (if v ∈ A_last then 1 else 0) else 0)
    (forbid : Fin 13 → Finset (Fin 6))
    (hmem_tOf_forb : ∀ v ∈ Vout, ∀ i : Fin 6, v ∈ tOf i → i ∈ forbid v)
    (hforb_d1 : ∀ v ∈ D1, (forbid v).card = 1)
    (hforb_d2_hit : ∀ v ∈ D2, ∀ i : Fin 6, v ∉ tOf i → (N3 v ∩ S6 i).Nonempty → i ∉ forbid v)
    (hforb_d2_miss : ∀ v ∈ D2, ∀ i : Fin 6, i ∉ forbid v → v ∉ tOf i ∧ (N3 v ∩ S6 i).Nonempty)
    (Sch : Fin 13 → Finset (Fin 6))
    (hSch_c : ∀ v, (Sch v).card = rem v)
    (hSch_disj : ∀ v, Disjoint (Sch v) (forbid v))
    (hload_le3 : ∀ i : Fin 6, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card ≤ 3)
    (hcut : ∀ c_hi c_lo : Fin 6,
      (Finset.univ.filter fun i : Fin 13 => c_lo ∈ Sch i).card + 2 ≤
        (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card →
      ∃ R : Finset (Fin 6), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card - 1 ≤
          (Finset.univ.filter fun i : Fin 13 => c ∈ Sch i).card) ∧
        (∀ c ∈ R, ∀ i : Fin 13, c ∈ Sch i → ∀ c' ∉ R, c' ∈ Sch i ∨ c' ∈ forbid i))
    (key : Fin 6 → ℕ)
    (hkey_def : ∀ i : Fin 6,
      let Ai := Finset.univ.filter fun v : Fin 13 => i ∈ Sch v
      key i = (if s ∈ Ai ∧ d3 s ≠ 1 then 100 else 0) +
        10 * ((Ai ∩ D1).filter fun v => 5 ≤ avail v i).card +
        4 * ((Ai ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v i).card +
        (if ((Ai ∩ (D2 \ A_last)).filter fun v => avail v i = 3).Nonempty then 0 else 2) +
        ((Ai ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v i).card)
    (ord : Equiv.Perm (Fin 6))
    (hord_load : ∀ i j : Fin 6, i ≤ j →
      (Finset.univ.filter fun v : Fin 13 => ord j ∈ Sch v).card ≤
        (Finset.univ.filter fun v : Fin 13 => ord i ∈ Sch v).card)
    (hord_key : ∀ i j : Fin 6, i ≤ j →
      (Finset.univ.filter fun v : Fin 13 => ord i ∈ Sch v).card =
        (Finset.univ.filter fun v : Fin 13 => ord j ∈ Sch v).card →
      key (ord i) ≤ key (ord j))
    (t : Fin 6) (ht2 : 2 ≤ t.1)
    (hload_t : (Finset.univ.filter fun v : Fin 13 => ord t ∈ Sch v).card = 3) :
    ∃ v ∈ Finset.univ.filter fun v : Fin 13 => ord t ∈ Sch v,
      3 ≤ avail v (ord t) - (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card := by
  let A_of : Fin 6 → Finset (Fin 13) := fun i => Finset.univ.filter fun v : Fin 13 => i ∈ Sch v
  let load : Fin 6 → ℕ := fun i => (A_of i).card
  let past : Fin 13 → Fin 6 → ℕ := fun v s0 => (Finset.univ.filter fun t' : Fin 6 => t'.1 < s0.1 ∧ ord t' ∈ Sch v).card
  by_contra hno; push Not at hno
  have hall_le2 : ∀ v ∈ A_of (ord t), avail v (ord t) - past v t ≤ 2 := fun v hv => by
    have := hno v hv; change avail v (ord t) - past v t < 3 at this; omega
  have hH_act_part : H ∪ act = Vout ∧ Disjoint H act := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by
      rw [hH_def] at h1; rw [hact_def] at h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega⟩
    ext v; rw [hH_def, hact_def]; simp only [mem_union, mem_filter]; constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv; by_cases h3 : 3 ≤ d3 v; exact Or.inl ⟨hv, h3⟩; exact Or.inr ⟨hv, by omega⟩
  have hH_act_c : H.card + act.card = 6 := by
    have := card_union_of_disjoint hH_act_part.2; rw [hH_act_part.1, hVout_c] at this; exact this.symm
  have hact_sub_Vout : act ⊆ Vout := by rw [hact_def]; exact filter_subset _ Vout
  have hH_sub_Vout : H ⊆ Vout := by rw [hH_def]; exact filter_subset _ Vout
  have hact_d : ∀ v ∈ act, d3 v ≤ 2 := fun v hv => by rw [hact_def] at hv; exact (mem_filter.mp hv).2
  have hH_d : ∀ v ∈ H, 3 ≤ d3 v := fun v hv => by rw [hH_def] at hv; exact (mem_filter.mp hv).2
  have hD0_V : ∀ v ∈ D0, v ∈ Vout := fun v hv => by rw [hD0_def] at hv; exact (mem_filter.mp hv).1
  have hD0_d : ∀ v ∈ D0, d3 v = 0 := fun v hv => by rw [hD0_def] at hv; exact (mem_filter.mp hv).2
  have hD1_V : ∀ v ∈ D1, v ∈ Vout := fun v hv => by rw [hD1_def] at hv; exact (mem_filter.mp hv).1
  have hD1_d : ∀ v ∈ D1, d3 v = 1 := fun v hv => by rw [hD1_def] at hv; exact (mem_filter.mp hv).2
  have hD2_V : ∀ v ∈ D2, v ∈ Vout := fun v hv => by rw [hD2_def] at hv; exact (mem_filter.mp hv).1
  have hD2_d : ∀ v ∈ D2, d3 v = 2 := fun v hv => by rw [hD2_def] at hv; exact (mem_filter.mp hv).2
  have hact_part : D0 ∪ D1 ∪ D2 = act ∧ Disjoint D0 D1 ∧ Disjoint (D0 ∪ D1) D2 := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by have := hD0_d v h1; have := hD1_d v h2; omega,
      Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases mem_union.mp h1 with h0 | h1'; have := hD0_d v h0; have := hD2_d v h2; omega
        have := hD1_d v h1'; have := hD2_d v h2; omega⟩
    ext v; rw [hD0_def, hD1_def, hD2_def, hact_def]; simp only [mem_union, mem_filter]; constructor
    · rintro ((⟨hv, h0⟩ | ⟨hv, h1⟩) | ⟨hv, h2⟩) <;> exact ⟨hv, by omega⟩
    · rintro ⟨hv, hd⟩; have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hv, h0⟩)
      · exact Or.inl (Or.inr ⟨hv, h1⟩)
      · exact Or.inr ⟨hv, h2⟩
  have hact_c_sum : D0.card + D1.card + D2.card = act.card := by
    have h1 := card_union_of_disjoint hact_part.2.2
    rw [hact_part.1, card_union_of_disjoint hact_part.2.1] at h1; omega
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
  have hA_sub_act : ∀ c : Fin 6, A_of c ⊆ act := fun c v hv => by
    by_contra hna; have h0 : (Sch v).card = 0 := by rw [hSch_c v, hrem_def v, if_neg hna]
    have := card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩; omega
  have hpast_le_t : ∀ v s0, past v s0 ≤ s0.1 := fun v s0 => by
    have hsub : (Finset.univ.filter fun t' : Fin 6 => t'.1 < s0.1 ∧ ord t' ∈ Sch v).image Fin.val ⊆ Finset.range s0.1 := by
      intro x hx; rcases mem_image.mp hx with ⟨t', ht', rfl⟩; exact mem_range.mpr (mem_filter.mp ht').2.1
    dsimp only [past]; rw [← card_image_of_injective _ Fin.val_injective]; exact (card_le_card hsub).trans (by rw [card_range])
  -- Helper: key is < 100 whenever s ∉ A_of i or d3 s = 1!
  have hkey_lt100 : ∀ i : Fin 6, ¬ (s ∈ A_of i ∧ d3 s ≠ 1) → key i < 100 := by
    intro i hns; rw [hkey_def i, if_neg hns]
    have h1 : ((A_of i ∩ D1).filter fun v => 5 ≤ avail v i).card ≤ 3 :=
      (card_le_card (filter_subset _ _)).trans ((card_le_card inter_subset_left).trans (hload_le3 i))
    have h2 : ((A_of i ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v i).card ≤ 3 :=
      (card_le_card (filter_subset _ _)).trans ((card_le_card inter_subset_left).trans (hload_le3 i))
    have h3 : ((A_of i ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v i).card ≤ 3 :=
      (card_le_card (filter_subset _ _)).trans ((card_le_card inter_subset_left).trans (hload_le3 i))
    change 0 + 10 * ((A_of i ∩ D1).filter fun v => 5 ≤ avail v i).card +
      4 * ((A_of i ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v i).card +
      (if ((A_of i ∩ (D2 \ A_last)).filter fun v => avail v i = 3).Nonempty then 0 else 2) +
      ((A_of i ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v i).card < 100
    split_ifs <;> omega
  -- Helper: sum of rem!
  have hsum_rem_eq : ∑ v : Fin 13, rem v = 7 * D0.card + 5 * D1.card + 3 * D2.card - 1 - A_last.card := by
    have hsub : ∑ v : Fin 13, rem v = ∑ v ∈ act, rem v :=
      (sum_subset (subset_univ act) fun v _ hvn => by rw [hrem_def v, if_neg hvn]).symm
    rw [hsub]
    have hpt : ∀ v ∈ act, rem v + (if v = s then 1 else 0) + (if v ∈ A_last then 1 else 0) = 7 - 2 * d3 v := fun v hv => by
      rw [hrem_def v, if_pos hv]; have := hact_d v hv; split_ifs <;> omega
    have hsum_add : (∑ v ∈ act, rem v) + (∑ v ∈ act, if v = s then 1 else 0) + (∑ v ∈ act, if v ∈ A_last then 1 else 0) =
        ∑ v ∈ act, (7 - 2 * d3 v) := by
      rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl hpt
    have hs1 : (∑ v ∈ act, if v = s then 1 else 0) = 1 := by
      rw [← card_filter]; have : act.filter (fun v => v = s) = {s} := by
        ext v; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hs_act, h⟩⟩
      rw [this, card_singleton]
    have hA1 : (∑ v ∈ act, if v ∈ A_last then 1 else 0) = A_last.card := by
      rw [← card_filter]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA_sub h
    have h72 : ∑ v ∈ act, (7 - 2 * d3 v) = 7 * D0.card + 5 * D1.card + 3 * D2.card := by
      rw [← hact_part.1, sum_union hact_part.2.2, sum_union hact_part.2.1]
      have h0 : ∑ v ∈ D0, (7 - 2 * d3 v) = 7 * D0.card := by
        calc _ = ∑ _v ∈ D0, 7 := sum_congr rfl fun v hv => by rw [hD0_d v hv]
          _ = 7 * D0.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h1 : ∑ v ∈ D1, (7 - 2 * d3 v) = 5 * D1.card := by
        calc _ = ∑ _v ∈ D1, 5 := sum_congr rfl fun v hv => by rw [hD1_d v hv]
          _ = 5 * D1.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ v ∈ D2, (7 - 2 * d3 v) = 3 * D2.card := by
        calc _ = ∑ _v ∈ D2, 3 := sum_congr rfl fun v hv => by rw [hD2_d v hv]
          _ = 3 * D2.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    omega
  have hload_sum : ∑ i : Fin 6, load i = ∑ v : Fin 13, rem v := sum_load_eq_sum_need Sch rem hSch_c
  change load (ord t) = 3 at hload_t
  -- Every j <= t has load (ord j) = 3!
  have hload_le_t : ∀ j : Fin 6, j ≤ t → load (ord j) = 3 := fun j hj => by
    have h1 := hord_load j t hj; have h2 := hload_le3 (ord j); change load (ord t) ≤ load (ord j) at h1; change load (ord j) ≤ 3 at h2; omega
  have ht_le3 : t.1 ≤ 3 := by
    by_contra hgt3; push Not at hgt3
    have h4 : 15 ≤ ∑ i : Fin 6, load i := by
      have hsub : ({0, 1, 2, 3, 4} : Finset (Fin 6)).image ord ⊆ Finset.univ := subset_univ _
      have hle := sum_le_sum_of_subset (f := load) hsub
      rw [sum_image (fun _ _ _ _ h => ord.injective h)] at hle
      have h5 : ∑ j ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)), load (ord j) = 15 := by
        calc _ = ∑ _j ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)), 3 := sum_congr rfl fun j hj =>
                hload_le_t j (Fin.le_def.mpr (by simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega))
          _ = 15 := by decide
      omega
    have hsum_le14 : ∑ v : Fin 13, rem v ≤ 14 := by
      have hsubH := hsum_sub H hH_sub_Vout
      have hsumH_le : ∑ v ∈ H, d3 v ≤ 4 * H.card := by
        calc _ ≤ ∑ _v ∈ H, 4 := sum_le_sum fun v hv => hd4 v (hH_sub_Vout hv)
          _ = 4 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hsumH_ge : 3 * H.card ≤ ∑ v ∈ H, d3 v := by
        calc _ = ∑ _v ∈ H, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ H, d3 v := sum_le_sum hH_d
      have hH_ge1 : 1 ≤ H.card := card_pos.mpr hH_pos
      have : H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
      rcases this with h | h | h | h | h | h <;> (rw [h] at hsubH hsumH_le hsumH_ge hH_act_c; norm_num at hsubH; omega)
    omega
  -- STEP 1: Kill D0.card = 1 immediately (s ∈ D0 has weight +100)!
  have hD0_0 : D0.card = 0 := by
    by_contra hne
    have hD0_1 : D0.card = 1 := by omega
    obtain ⟨v0, hv0⟩ := card_eq_one.mp hD0_1
    have hds0 : d3 s = 0 := by
      have := hs_min v0 (hact_part.1 ▸ mem_union_left _ (mem_union_left _ (hv0 ▸ mem_singleton_self v0)))
      rw [hD0_d v0 (hv0 ▸ mem_singleton_self v0)] at this; omega
    have hs_nAt : s ∉ A_of (ord t) := fun hsAt => by
      have hsnt : s ∉ tOf (ord t) := fun h =>
        Finset.disjoint_left.mp (hSch_disj s) (mem_filter.mp hsAt).2 (hmem_tOf_forb s (hact_sub_Vout hs_act) (ord t) h)
      have hav := havail_ge s hs_act (ord t) hsnt; rw [hds0] at hav
      have hp := hpast_le_t s t; have h2 := hall_le2 s hsAt; omega
    have hkt_lt100 : key (ord t) < 100 := hkey_lt100 (ord t) (fun h => hs_nAt h.1)
    -- So for ALL j <= t, key (ord j) < 100 -> s ∉ A_of (ord j)!
    have hs_nle : ∀ j : Fin 6, j ≤ t → ord j ∉ Sch s := fun j hj hmem => by
      have hk := hord_key j t hj (by change load (ord j) = load (ord t); rw [hload_le_t j hj, hload_t])
      have h100 : 100 ≤ key (ord j) := by
        rw [hkey_def (ord j), if_pos ⟨mem_filter.mpr ⟨mem_univ s, hmem⟩, by omega⟩]; omega
      omega
    -- Therefore Sch s ⊆ {ord j : t < j} (size <= 6 - 3 = 3), contradicting rem s = 5!
    have hsub : Sch s ⊆ (Finset.univ.filter fun j : Fin 6 => t.1 < j.1).image ord := fun c hc => by
      refine mem_image.mpr ⟨ord.symm c, mem_filter.mpr ⟨mem_univ _, ?_⟩, Equiv.apply_symm_apply ord c⟩
      by_contra hle; push Not at hle
      exact hs_nle (ord.symm c) (Fin.le_def.mpr hle) (by simpa using hc)
    have hrem_s5 : rem s = 5 := by rw [hrem_def s, if_pos hs_act, if_pos rfl, if_pos hs_A, hds0]
    have hfilt_le3 : (Finset.univ.filter fun j : Fin 6 => t.1 < j.1).card ≤ 3 := by
      have hsub3 : (Finset.univ.filter fun j : Fin 6 => t.1 < j.1) ⊆ {3, 4, 5} := fun j hj => by
        have := (mem_filter.mp hj).2; fin_cases j <;> simp at this ⊢ <;> omega
      exact (card_le_card hsub3).trans (by decide)
    have hc := card_le_card hsub; rw [hSch_c s, hrem_s5, card_image_of_injective _ ord.injective] at hc; omega
  -- STEP 2: Since D0.card = 0, by fano_out6_h1_hi_le3 at most 3 colors have load = 3 -> t = 2 AND hi = {ord 0, ord 1, ord 2}!
  have hhi_le3 : (Finset.univ.filter fun i : Fin 6 => load i = 3).card ≤ 3 :=
    fano_out6_h1_hi_le3 Vout Out hVout_c hOut6 hlin_Out ht_ge2 d3 hd_Out_eq hd4 hsum_sub hsum_Vout_ge12
      H act D0 D1 D2 hH_def hact_def hD0_def hD1_def hD2_def hH_pos hD0_0 tOf htOf_Out htOf_inj
      S6 hS6_tOf N3 hN3_mem s hs_act hs_min A_last hA_sub hA_card hs_A rem hrem_def forbid
      hmem_tOf_forb hforb_d1 hforb_d2_hit Sch hSch_c hSch_disj hload_le3 hcut
  have ht_eq2 : t = 2 := by
    have ht_lt3 : t.1 < 3 := by
      by_contra hge3; push Not at hge3
      have hsub : ({0, 1, 2, 3} : Finset (Fin 6)).image ord ⊆ Finset.univ.filter fun i => load i = 3 := by
        intro c hc; rcases mem_image.mp hc with ⟨j, hj, rfl⟩
        refine mem_filter.mpr ⟨mem_univ _, hload_le_t j (Fin.le_def.mpr ?_)⟩
        simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl | rfl | rfl <;> simp <;> omega
      have hc := card_le_card hsub; rw [card_image_of_injective _ ord.injective] at hc; simp at hc; omega
    exact Fin.ext (by omega)
  subst ht_eq2
  -- Key properties at t = 2:
  have hld0 : load (ord 0) = 3 := hload_le_t 0 (by decide)
  have hld1 : load (ord 1) = 3 := hload_le_t 1 (by decide)
  have hld2 : load (ord 2) = 3 := hload_t
  have hld345 : load (ord 3) ≤ 2 ∧ load (ord 4) ≤ 2 ∧ load (ord 5) ≤ 2 := by
    have h3 : load (ord 3) ≤ 2 := by
      by_contra hgt; push Not at hgt
      have h3_3 : load (ord 3) = 3 := by have h2 := hload_le3 (ord 3); change load (ord 3) ≤ 3 at h2; omega
      have hsub : ({0, 1, 2, 3} : Finset (Fin 6)).image ord ⊆ Finset.univ.filter fun i => load i = 3 := by
        intro c hc; rcases mem_image.mp hc with ⟨j, hj, rfl⟩
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl | rfl | rfl <;> omega
      have hc := card_le_card hsub; rw [card_image_of_injective _ ord.injective] at hc; simp at hc; omega
    have h4 : load (ord 4) ≤ 2 := (hord_load 3 4 (by decide)).trans h3
    have h5 : load (ord 5) ≤ 2 := (hord_load 3 5 (by decide)).trans h3
    exact ⟨h3, h4, h5⟩
  -- Every v ∈ A_of (ord 2) satisfies tight conditions, so key (ord 2) <= 3!
  have hA2_props : ∀ v ∈ A_of (ord 2),
      (v ∈ D1 → avail v (ord 2) = 4 ∧ ord 0 ∈ Sch v ∧ ord 1 ∈ Sch v) ∧
      (v ∈ D2 ∩ A_last → v ≠ s ∧ avail v (ord 2) = 3 ∧ (ord 0 ∈ Sch v ∨ ord 1 ∈ Sch v)) ∧
      (v ∈ D2 \ A_last → (avail v (ord 2) = 3 ∧ (ord 0 ∈ Sch v ∨ ord 1 ∈ Sch v)) ∨
        (avail v (ord 2) = 4 ∧ ord 0 ∈ Sch v ∧ ord 1 ∈ Sch v)) := by
    intro v hv
    have hvact := hA_sub_act (ord 2) hv
    have hvS2 : ord 2 ∈ Sch v := (mem_filter.mp hv).2
    have hvnt : v ∉ tOf (ord 2) := fun h =>
      Finset.disjoint_left.mp (hSch_disj v) hvS2 (hmem_tOf_forb v (hact_sub_Vout hvact) (ord 2) h)
    have hav := havail_ge v hvact (ord 2) hvnt
    have hsc2 := hall_le2 v hv
    have hp_eq : past v 2 = (if ord 0 ∈ Sch v then 1 else 0) + (if ord 1 ∈ Sch v then 1 else 0) := by
      have hfilt : (Finset.univ.filter fun t' : Fin 6 => t'.1 < (2 : Fin 6).1 ∧ ord t' ∈ Sch v) =
          ({0, 1} : Finset (Fin 6)).filter fun t' => ord t' ∈ Sch v := by
        ext t'; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hlt, hm⟩; exact ⟨by fin_cases t' <;> simp at hlt ⊢, hm⟩
        · rintro ⟨h01, hm⟩; exact ⟨by rcases h01 with rfl | rfl <;> decide, hm⟩
      dsimp only [past]; rw [hfilt]
      by_cases h0 : ord 0 ∈ Sch v <;> by_cases h1 : ord 1 ∈ Sch v
      · have : ({0, 1} : Finset (Fin 6)).filter (fun t' => ord t' ∈ Sch v) = {0, 1} := by
          ext t'; simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]; rintro (rfl | rfl) <;> assumption
        rw [this, if_pos h0, if_pos h1, card_pair (by decide)]
      · have : ({0, 1} : Finset (Fin 6)).filter (fun t' => ord t' ∈ Sch v) = {0} := by
          ext t'; simp only [mem_filter, mem_insert, mem_singleton]; constructor
          · rintro ⟨rfl | rfl, hm⟩; rfl; exact absurd hm h1
          · rintro rfl; exact ⟨Or.inl rfl, h0⟩
        rw [this, if_pos h0, if_neg h1, card_singleton]
      · have : ({0, 1} : Finset (Fin 6)).filter (fun t' => ord t' ∈ Sch v) = {1} := by
          ext t'; simp only [mem_filter, mem_insert, mem_singleton]; constructor
          · rintro ⟨rfl | rfl, hm⟩; exact absurd hm h0; rfl
          · rintro rfl; exact ⟨Or.inr rfl, h1⟩
        rw [this, if_neg h0, if_pos h1, card_singleton]
      · have : ({0, 1} : Finset (Fin 6)).filter (fun t' => ord t' ∈ Sch v) = ∅ := by
          ext t'; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) <;> assumption
        rw [this, if_neg h0, if_neg h1, card_empty]
    refine ⟨fun hv1 => ?_, fun hv2A => ?_, fun hv2nA => ?_⟩
    · rw [hD1_d v hv1] at hav
      by_cases h0 : ord 0 ∈ Sch v <;> by_cases h1 : ord 1 ∈ Sch v <;>
        (simp [h0, h1] at hp_eq; try omega)
      exact ⟨by omega, h0, h1⟩
    · have hv2 := (mem_inter.mp hv2A).1; have hvA := (mem_inter.mp hv2A).2
      have hhit : 1 ≤ (N3 v ∩ S6 (ord 2)).card :=
        card_pos.mpr (hforb_d2_miss v hv2 (ord 2) (Finset.disjoint_left.mp (hSch_disj v) hvS2)).2
      rw [hD2_d v hv2] at hav
      have hvs : v ≠ s := fun heq => by
        have hrem1 : rem v = 1 := by rw [hrem_def v, if_pos hvact, if_pos heq, if_pos hvA, hD2_d v hv2]
        have h0n : ord 0 ∉ Sch v := fun h0 => by
          have := card_le_card (insert_subset h0 (singleton_subset_iff.mpr hvS2))
          rw [card_pair (fun h' => by have := congrArg Fin.val (ord.injective h'); simp at this), hSch_c v, hrem1] at this; omega
        have h1n : ord 1 ∉ Sch v := fun h1 => by
          have := card_le_card (insert_subset h1 (singleton_subset_iff.mpr hvS2))
          rw [card_pair (fun h' => by have := congrArg Fin.val (ord.injective h'); simp at this), hSch_c v, hrem1] at this; omega
        simp [h0n, h1n] at hp_eq; omega
      have hrem2 : rem v = 2 := by rw [hrem_def v, if_pos hvact, if_neg hvs, if_pos hvA, hD2_d v hv2]
      have hnotboth : ¬ (ord 0 ∈ Sch v ∧ ord 1 ∈ Sch v) := fun ⟨h0, h1⟩ => by
        have hsub : ({ord 0, ord 1, ord 2} : Finset (Fin 6)) ⊆ Sch v :=
          insert_subset h0 (insert_subset h1 (singleton_subset_iff.mpr hvS2))
        have hc := card_le_card hsub
        rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_pair (by simp [ord.injective.eq_iff]), hSch_c v, hrem2] at hc; omega
      by_cases h0 : ord 0 ∈ Sch v <;> by_cases h1 : ord 1 ∈ Sch v <;> (simp [h0, h1] at hp_eq; try omega)
      · exact absurd ⟨h0, h1⟩ hnotboth
      · exact ⟨hvs, by omega, Or.inl h0⟩
      · exact ⟨hvs, by omega, Or.inr h1⟩
    · have hv2 := (mem_sdiff.mp hv2nA).1
      have hhit : 1 ≤ (N3 v ∩ S6 (ord 2)).card :=
        card_pos.mpr (hforb_d2_miss v hv2 (ord 2) (Finset.disjoint_left.mp (hSch_disj v) hvS2)).2
      rw [hD2_d v hv2] at hav
      by_cases h0 : ord 0 ∈ Sch v <;> by_cases h1 : ord 1 ∈ Sch v <;> (simp [h0, h1] at hp_eq; try omega)
      · by_cases h3 : avail v (ord 2) = 3; exact Or.inl ⟨h3, Or.inl h0⟩; exact Or.inr ⟨by omega, h0, h1⟩
      · exact Or.inl ⟨by omega, Or.inl h0⟩
      · exact Or.inl ⟨by omega, Or.inr h1⟩
  -- Therefore key (ord 2) <= 3, and hence key (ord 0) <= key (ord 1) <= key (ord 2) <= 3!
  have hkey2_le3 : key (ord 2) ≤ 3 := by
    rw [hkey_def (ord 2)]
    have hns : ¬ (s ∈ A_of (ord 2) ∧ d3 s ≠ 1) := fun ⟨hs2, hne1⟩ => by
      have hds0 : d3 s ≠ 0 := fun h0 => by have := card_pos.mpr ⟨s, hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, h0⟩⟩; omega
      have hds2 : d3 s = 2 := by have := hact_d s hs_act; omega
      exact (hA2_props s hs2).2.1 (mem_inter.mpr ⟨hD2_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, hds2⟩, hs_A⟩) |>.1 rfl
    have hD1_0 : ((A_of (ord 2) ∩ D1).filter fun v => 5 ≤ avail v (ord 2)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro v hv h5
      have := ((hA2_props v (mem_inter.mp hv).1).1 (mem_inter.mp hv).2).1; omega
    have hD2A_0 : ((A_of (ord 2) ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro v hv h4
      have := ((hA2_props v (mem_inter.mp hv).1).2.1 (mem_inter.mp hv).2).2.1; omega
    have hvo_le1 : ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card ≤ 1 := by
      have hsub : ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord 2)) ⊆ act \ A_last :=
        fun v hv => mem_sdiff.mpr ⟨hA_sub_act (ord 2) (mem_inter.mp (mem_filter.mp hv).1).1, (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hv).1).2).2⟩
      have hH_ge1 : 1 ≤ H.card := card_pos.mpr hH_pos
      exact (card_le_card hsub).trans (by rw [card_sdiff_of_subset hA_sub, hA_card]; omega)
    change (if s ∈ A_of (ord 2) ∧ d3 s ≠ 1 then 100 else 0) +
      10 * ((A_of (ord 2) ∩ D1).filter fun v => 5 ≤ avail v (ord 2)).card +
      4 * ((A_of (ord 2) ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card +
      (if ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => avail v (ord 2) = 3).Nonempty then 0 else 2) +
      ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card ≤ 3
    rw [if_neg hns, hD1_0, hD2A_0]; split_ifs <;> omega
  have hkey_hi_le3 : ∀ j : Fin 6, j.1 < 3 → key (ord j) ≤ 3 := fun j hj =>
    (hord_key j 2 (Fin.le_def.mpr (by omega)) (by change load (ord j) = load (ord 2); rw [hload_le_t j (Fin.le_def.mpr (by omega)), hld2])).trans hkey2_le3
  -- Consequence: on EVERY c ∈ {ord 0, ord 1, ord 2}, NO v ∈ D1 has avail >= 5, NO v ∈ D2 ∩ A_last has avail >= 4, and s ∉ A_of c if d3 s = 2!
  have hhi_av_D1 : ∀ j : Fin 6, j.1 < 3 → ∀ v ∈ A_of (ord j), v ∈ D1 → avail v (ord j) = 4 := by
    intro j hj v hv hv1
    have hvnt : v ∉ tOf (ord j) := fun h => Finset.disjoint_left.mp (hSch_disj v) (mem_filter.mp hv).2 (hmem_tOf_forb v (hD1_V v hv1) (ord j) h)
    have hav := havail_ge v (hA_sub_act (ord j) hv) (ord j) hvnt; rw [hD1_d v hv1] at hav
    by_contra hne
    have h10 : 10 ≤ key (ord j) := by
      rw [hkey_def (ord j)]
      have hp : 1 ≤ ((A_of (ord j) ∩ D1).filter fun x => 5 ≤ avail x (ord j)).card :=
        card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_inter.mpr ⟨hv, hv1⟩, by omega⟩⟩
      change 10 ≤ _ + 10 * ((A_of (ord j) ∩ D1).filter fun x => 5 ≤ avail x (ord j)).card + _ + _ + _; omega
    have := hkey_hi_le3 j hj; omega
  have hhi_av_D2A : ∀ j : Fin 6, j.1 < 3 → ∀ v ∈ A_of (ord j), v ∈ D2 ∩ A_last → avail v (ord j) = 3 := by
    intro j hj v hv hv2A
    have hv2 := (mem_inter.mp hv2A).1
    have hvnt : v ∉ tOf (ord j) := fun h => Finset.disjoint_left.mp (hSch_disj v) (mem_filter.mp hv).2 (hmem_tOf_forb v (hD2_V v hv2) (ord j) h)
    have hhit : 1 ≤ (N3 v ∩ S6 (ord j)).card :=
      card_pos.mpr (hforb_d2_miss v hv2 (ord j) (Finset.disjoint_left.mp (hSch_disj v) (mem_filter.mp hv).2)).2
    have hav := havail_ge v (hA_sub_act (ord j) hv) (ord j) hvnt; rw [hD2_d v hv2] at hav
    by_contra hne
    have h4 : 4 ≤ key (ord j) := by
      rw [hkey_def (ord j)]
      have hp : 1 ≤ ((A_of (ord j) ∩ (D2 ∩ A_last)).filter fun x => 4 ≤ avail x (ord j)).card :=
        card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_inter.mpr ⟨hv, hv2A⟩, by omega⟩⟩
      change 4 ≤ _ + _ + 4 * ((A_of (ord j) ∩ (D2 ∩ A_last)).filter fun x => 4 ≤ avail x (ord j)).card + _ + _; omega
    have := hkey_hi_le3 j hj; omega
  have hsum_rem_ge9 : 9 ≤ ∑ v : Fin 13, rem v := by
    have htot : ∑ j : Fin 6, load (ord j) = ∑ v : Fin 13, rem v := by rw [Equiv.sum_comp ord load]; exact hload_sum
    rw [Fin.sum_univ_six] at htot; omega
  have himg_tOf : Finset.univ.image tOf = Out := eq_of_subset_of_card_le
    (fun x hx => by rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact htOf_Out i)
    (by rw [card_image_of_injective _ htOf_inj, card_univ, Fintype.card_fin, hOut6])
  have hH_ge1 : 1 ≤ H.card := card_pos.mpr hH_pos
  have hH_le3 : H.card ≤ 3 := by
    have hle : 3 ≤ act.card := by
      have := card_le_card (hA_sub_act (ord 2)); change load (ord 2) ≤ act.card at this; omega
    omega
  -- Split on H.card ∈ {3, 2, 1}!
  have hH_cases : H.card = 3 ∨ H.card = 2 ∨ H.card = 1 := by omega
  rcases hH_cases with hH3 | hH2 | hH1
  · -- H.card = 3: act.card = 3, A_of (ord 0) = A_of (ord 1) = A_of (ord 2) = act -> every v ∈ act has rem v >= 3 -> D2 = empty -> (3,3,3,1,1,1)!
    have hact3 : act.card = 3 := by omega
    have hA_eq_act : A_of (ord 2) = act := eq_of_subset_of_card_le (hA_sub_act (ord 2)) (by change act.card ≤ load (ord 2); omega)
    have hD2_0 : D2.card = 0 := by
      by_contra hne; obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < D2.card)
      have huact : u ∈ act := hact_part.1 ▸ mem_union_right _ hu
      have hAeq : A_last = act := eq_of_subset_of_card_le hA_sub (by rw [hA_card, hact3]; decide)
      have hrem_le2 : rem u ≤ 2 := by rw [hrem_def u, if_pos huact, if_pos (show u ∈ A_last from hAeq.symm ▸ huact), hD2_d u hu]; split_ifs <;> omega
      have h0eq : A_of (ord 0) = act := eq_of_subset_of_card_le (hA_sub_act (ord 0)) (by change act.card ≤ load (ord 0); omega)
      have h1eq : A_of (ord 1) = act := eq_of_subset_of_card_le (hA_sub_act (ord 1)) (by change act.card ≤ load (ord 1); omega)
      have hsub : ({ord 0, ord 1, ord 2} : Finset (Fin 6)) ⊆ Sch u :=
        insert_subset (mem_filter.mp (show u ∈ A_of (ord 0) from h0eq.symm ▸ huact)).2
          (insert_subset (mem_filter.mp (show u ∈ A_of (ord 1) from h1eq.symm ▸ huact)).2
            (singleton_subset_iff.mpr (mem_filter.mp (show u ∈ A_of (ord 2) from hA_eq_act.symm ▸ huact)).2))
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_pair (by simp [ord.injective.eq_iff]), hSch_c u] at hc; omega
    -- Now D1 = act (card 3), sum rem = 11, so load (ord 5) = 0 -> hcut gives act ⊆ tOf (ord 5), contra with (tOf ∩ Vout).card = 2!
    have hD1_3 : D1.card = 3 := by omega
    have hsubH := hsum_sub H hH_sub_Vout; rw [hH3] at hsubH
    have hsum12 : ∑ v ∈ Vout, d3 v = 12 := by omega
    have hsum_rem11 : ∑ v : Fin 13, rem v = 11 := by rw [hsum_rem_eq, hD0_0, hD1_3, hD2_0, hA_card, hact3]; decide
    have hld5_0 : load (ord 5) = 0 := by
      have htot : ∑ j : Fin 6, load (ord j) = 11 := by rw [Equiv.sum_comp ord load, hload_sum, hsum_rem11]
      rw [Fin.sum_univ_six] at htot
      have h34 : load (ord 4) ≤ load (ord 3) := hord_load 3 4 (by decide)
      have h45 : load (ord 5) ≤ load (ord 4) := hord_load 4 5 (by decide)
      omega
    obtain ⟨R, h2R, h5R, _, hR_cut⟩ := hcut (ord 2) (ord 5) (by change load (ord 5) + 2 ≤ load (ord 2); omega)
    have hforb_D1 : ∀ v ∈ D1, ∀ c : Fin 6, c ∈ forbid v → v ∈ tOf c := fun v hv c hcf => by
      by_contra hvnc
      have hvd1 : (Out.filter fun e => v ∈ e).card = 1 := by rw [hd_Out_eq v (hD1_V v hv), hD1_d v hv]
      obtain ⟨ev, hev⟩ := card_eq_one.mp hvd1
      have hev_m : ev ∈ Out.filter fun e => v ∈ e := hev.symm ▸ mem_singleton_self ev
      obtain ⟨iv, _, hiv⟩ := mem_image.mp (himg_tOf.symm ▸ (mem_filter.mp hev_m).1)
      have hiv_f := hmem_tOf_forb v (hD1_V v hv) iv (hiv ▸ (mem_filter.mp hev_m).2)
      have hne : c ≠ iv := fun h => hvnc (h ▸ hiv ▸ (mem_filter.mp hev_m).2)
      have := card_le_card (insert_subset hcf (singleton_subset_iff.mpr hiv_f))
      rw [card_pair hne, hforb_d1 v hv] at this; omega
    have hact_sub_t5 : act ⊆ tOf (ord 5) ∩ Vout := fun v hv => by
      have hv1 : v ∈ D1 := by
        rcases mem_union.mp (hact_part.1.symm ▸ hv) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1; have := card_pos.mpr ⟨v, h0⟩; omega; exact h1
        · have := card_pos.mpr ⟨v, h2⟩; omega
      have h5f : ord 5 ∈ forbid v := (hR_cut (ord 2) h2R v (mem_filter.mp (show v ∈ A_of (ord 2) from hA_eq_act.symm ▸ hv)).2 (ord 5) h5R).resolve_left
        fun h5s => by have : 0 < load (ord 5) := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h5s⟩⟩; omega
      exact mem_inter.mpr ⟨hforb_D1 v hv1 (ord 5) h5f, hact_sub_Vout hv⟩
    -- But sum_{Vout} d3 = 12 forces (tOf (ord 5) ∩ Vout).card = 2, contradicting 3 = act.card <= (tOf (ord 5) ∩ Vout).card!
    have ht5_eq2 : (tOf (ord 5) ∩ Vout).card = 2 := by
      have hsum_Out : ∑ e ∈ Out, (e ∩ Vout).card = 12 := by
        calc ∑ e ∈ Out, (e ∩ Vout).card
            = ∑ e ∈ Out, ∑ v ∈ Vout, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
              rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
          _ = ∑ v ∈ Vout, ∑ e ∈ Out, if v ∈ e then 1 else 0 := sum_comm
          _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
          _ = 12 := hsum12
      by_contra hne
      have hge3 : 3 ≤ (tOf (ord 5) ∩ Vout).card := by have := ht_ge2 _ (htOf_Out (ord 5)); omega
      have hsp := add_sum_erase Out (fun e => (e ∩ Vout).card) (htOf_Out (ord 5))
      have hrest : 10 ≤ ∑ e ∈ Out.erase (tOf (ord 5)), (e ∩ Vout).card := by
        calc 10 = ∑ _e ∈ Out.erase (tOf (ord 5)), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (htOf_Out (ord 5)), hOut6]
          _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase he)
      omega
    have := card_le_card hact_sub_t5; omega
  · -- H.card = 2: act.card = 4, A_last = act, sum_sub H <= 7 -> D1.card ∈ {1, 2, 3} (since sum rem >= 9)!
    have hact4 : act.card = 4 := by omega
    have hA4 : A_last.card = 4 := by rw [hA_card, hact4]; decide
    have hAeq : A_last = act := eq_of_subset_of_card_le hA_sub (by omega)
    have hsubH := hsum_sub H hH_sub_Vout; rw [hH2] at hsubH
    have hD1_123 : D1.card = 1 ∨ D1.card = 2 ∨ D1.card = 3 := by omega
    rcases hD1_123 with hD1_1 | hD1_2 | hD1_3
    · -- D1.card = 1, D2.card = 3: sum rem = 9 -> load (ord 3) = load (ord 4) = load (ord 5) = 0 -> 3 <= |forbid s| = 1!
      have hsum9 : ∑ v : Fin 13, rem v = 9 := by rw [hsum_rem_eq, hD0_0, hD1_1, hA4]; omega
      have hld345_0 : load (ord 3) = 0 ∧ load (ord 4) = 0 ∧ load (ord 5) = 0 := by
        have htot : ∑ j : Fin 6, load (ord j) = 9 := by rw [Equiv.sum_comp ord load, hload_sum, hsum9]
        rw [Fin.sum_univ_six] at htot; omega
      obtain ⟨d, hd⟩ := card_eq_one.mp hD1_1
      have hsD1 : s ∈ D1 := by
        have hds : d3 s ≤ 1 := (hs_min d (hact_part.1 ▸ mem_union_left _ (mem_union_right _ (hd ▸ mem_singleton_self d)))).trans
          (le_of_eq (hD1_d d (hd ▸ mem_singleton_self d)))
        have hne0 : d3 s ≠ 0 := fun h0 => by have := card_pos.mpr ⟨s, hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, h0⟩⟩; omega
        exact hD1_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩
      have hrem_s3 : rem s = 3 := by rw [hrem_def s, if_pos hs_act, if_pos rfl, if_pos hs_A, hD1_d s hsD1]
      have hs0 : ord 0 ∈ Sch s := by
        by_contra hn0
        have hsub : Sch s ⊆ {ord 1, ord 2} := fun c hc => by
          have hlt3 : (ord.symm c).1 < 3 := by
            by_contra hge3; push Not at hge3
            have : ord.symm c = 3 ∨ ord.symm c = 4 ∨ ord.symm c = 5 := by
              have : (ord.symm c).1 = 3 ∨ (ord.symm c).1 = 4 ∨ (ord.symm c).1 = 5 := by omega
              rcases this with h | h | h; exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h)); exact Or.inr (Or.inr (Fin.ext h))
            rcases this with h | h | h
            · have hm : 0 < load (ord 3) := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, (by rw [← h, Equiv.apply_symm_apply]; exact hc)⟩⟩; omega
            · have hm : 0 < load (ord 4) := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, (by rw [← h, Equiv.apply_symm_apply]; exact hc)⟩⟩; omega
            · have hm : 0 < load (ord 5) := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, (by rw [← h, Equiv.apply_symm_apply]; exact hc)⟩⟩; omega
          have hne0 : ord.symm c ≠ 0 := fun h0 => hn0 (by rw [← h0, Equiv.apply_symm_apply]; exact hc)
          have : ord.symm c = 1 ∨ ord.symm c = 2 := by
            have : (ord.symm c).1 = 1 ∨ (ord.symm c).1 = 2 := by have : (ord.symm c).1 ≠ 0 := fun h => hne0 (Fin.ext h); omega
            rcases this with h | h; exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)
          rcases this with h | h
          · rw [← Equiv.apply_symm_apply ord c, h]; exact mem_insert_self _ _
          · rw [← Equiv.apply_symm_apply ord c, h]; exact mem_insert_of_mem (mem_singleton_self _)
        have := card_le_card hsub; rw [hSch_c s, hrem_s3, card_pair (by simp [ord.injective.eq_iff])] at this; omega
      have hf3 : ord 3 ∈ forbid s := by
        obtain ⟨R, h0R, h3R, _, hR⟩ := hcut (ord 0) (ord 3) (by change load (ord 3) + 2 ≤ load (ord 0); omega)
        exact (hR (ord 0) h0R s hs0 (ord 3) h3R).resolve_left fun h => by
          have : 0 < load (ord 3) := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, h⟩⟩; omega
      have hf4 : ord 4 ∈ forbid s := by
        obtain ⟨R, h0R, h4R, _, hR⟩ := hcut (ord 0) (ord 4) (by change load (ord 4) + 2 ≤ load (ord 0); omega)
        exact (hR (ord 0) h0R s hs0 (ord 4) h4R).resolve_left fun h => by
          have : 0 < load (ord 4) := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, h⟩⟩; omega
      have := card_le_card (insert_subset hf3 (singleton_subset_iff.mpr hf4))
      rw [card_pair (by simp [ord.injective.eq_iff]), hforb_d1 s hsD1] at this; omega
    · -- D1.card = 2, D2.card = 2: sum rem = 11 -> loads on {3,4,5} sum to 2 -> (2,0,0) or (1,1,0); pigeonhole gives c_hi ∈ {0,1,2} with s, w1 ∈ A_of c_hi -> contra!
      have hsum11 : ∑ v : Fin 13, rem v = 11 := by rw [hsum_rem_eq, hD0_0, hD1_2, hA4]; omega
      have htot : ∑ j : Fin 6, load (ord j) = 11 := by rw [Equiv.sum_comp ord load, hload_sum, hsum11]
      rw [Fin.sum_univ_six] at htot
      obtain ⟨d1, d2, hd12, hD1_eq⟩ := card_eq_two.mp hD1_2
      have hd1_D1 : d1 ∈ D1 := hD1_eq ▸ mem_insert_self d1 {d2}
      have hd2_D1 : d2 ∈ D1 := hD1_eq ▸ mem_insert_of_mem (mem_singleton_self d2)
      -- Pigeonhole: D2 contributes <= 4 slots to {ord 0, ord 1, ord 2}, so d1 + d2 contribute >= 5 -> share some j < 3!
      have hex_share : ∃ j : Fin 6, j.1 < 3 ∧ ord j ∈ Sch d1 ∧ ord j ∈ Sch d2 := by
        let H3 : Finset (Fin 6) := {ord 0, ord 1, ord 2}
        have hH3_c : H3.card = 3 := by rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_pair (by simp [ord.injective.eq_iff])]
        have hsum_H3 : ∑ v ∈ act, (Sch v ∩ H3).card = 9 := by
          have h1 : ∑ v : Fin 13, (Sch v ∩ H3).card = ∑ c ∈ H3, load c := (sum_load_over_sub Sch H3).symm
          have h2 : ∑ v : Fin 13, (Sch v ∩ H3).card = ∑ v ∈ act, (Sch v ∩ H3).card :=
            (sum_subset (subset_univ act) fun v _ hvn => by
              have h0 : (Sch v).card = 0 := by rw [hSch_c v, hrem_def v, if_neg hvn]
              rw [card_eq_zero.mp h0, empty_inter, card_empty]).symm
          have h3 : ∑ c ∈ H3, load c = 9 := by
            rw [sum_insert (by simp [ord.injective.eq_iff]), sum_pair (by simp [ord.injective.eq_iff])]; omega
          omega
        have hD2_le4 : ∑ v ∈ D2, (Sch v ∩ H3).card ≤ 4 := by
          calc ∑ v ∈ D2, (Sch v ∩ H3).card ≤ ∑ v ∈ D2, 2 := sum_le_sum fun v hv => by
                have hle : (Sch v ∩ H3).card ≤ (Sch v).card := card_le_card inter_subset_left
                rw [hSch_c v, hrem_def v, if_pos (hact_part.1 ▸ mem_union_right _ hv),
                  if_pos (show v ∈ A_last from hAeq.symm ▸ (hact_part.1 ▸ mem_union_right _ hv)), hD2_d v hv] at hle
                split_ifs at hle <;> omega
            _ = 4 := by rw [sum_const, smul_eq_mul]; omega
        have hD1_ge5 : 5 ≤ (Sch d1 ∩ H3).card + (Sch d2 ∩ H3).card := by
          rw [← hact_part.1, sum_union hact_part.2.2, sum_union hact_part.2.1, card_eq_zero.mp hD0_0, sum_empty, hD1_eq, sum_pair hd12] at hsum_H3
          omega
        have hnon : ((Sch d1 ∩ H3) ∩ (Sch d2 ∩ H3)).Nonempty := by
          by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
          have hdj : Disjoint (Sch d1 ∩ H3) (Sch d2 ∩ H3) := disjoint_iff_inter_eq_empty.mpr hemp
          have hu := card_union_of_disjoint hdj
          have hle3 : ((Sch d1 ∩ H3) ∪ (Sch d2 ∩ H3)).card ≤ 3 :=
            (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (le_of_eq hH3_c)
          omega
        obtain ⟨c, hc⟩ := hnon
        have hc1 := (mem_inter.mp (mem_inter.mp hc).1).1
        have hcH := (mem_inter.mp (mem_inter.mp hc).1).2
        have hc2 := (mem_inter.mp (mem_inter.mp hc).2).1
        rcases mem_insert.mp hcH with rfl | h12
        · exact ⟨0, by decide, hc1, hc2⟩
        · rcases mem_insert.mp h12 with rfl | h2'
          · exact ⟨1, by decide, hc1, hc2⟩
          · rw [mem_singleton.mp h2'] at hc1 hc2; exact ⟨2, by decide, hc1, hc2⟩
      obtain ⟨j, hj3, hjd1, hjd2⟩ := hex_share
      have hldj3 : load (ord j) = 3 := hload_le_t j (Fin.le_def.mpr (by omega))
      have h34 : load (ord 4) ≤ load (ord 3) := hord_load 3 4 (by decide)
      have h45 : load (ord 5) ≤ load (ord 4) := hord_load 4 5 (by decide)
      have hld5_0 : load (ord 5) = 0 := by omega
      by_cases hld4_0 : load (ord 4) = 0
      · -- Two load-0 colors -> ord 4, ord 5 ∈ forbid d1 -> 2 <= 1!
        obtain ⟨R4, hjR4, h4R, _, hR4⟩ := hcut (ord j) (ord 4) (by change load (ord 4) + 2 ≤ load (ord j); omega)
        obtain ⟨R5, hjR5, h5R, _, hR5⟩ := hcut (ord j) (ord 5) (by change load (ord 5) + 2 ≤ load (ord j); omega)
        have hf4 : ord 4 ∈ forbid d1 := (hR4 (ord j) hjR4 d1 hjd1 (ord 4) h4R).resolve_left fun h => by
          have : 0 < load (ord 4) := card_pos.mpr ⟨d1, mem_filter.mpr ⟨mem_univ d1, h⟩⟩; omega
        have hf5 : ord 5 ∈ forbid d1 := (hR5 (ord j) hjR5 d1 hjd1 (ord 5) h5R).resolve_left fun h => by
          have : 0 < load (ord 5) := card_pos.mpr ⟨d1, mem_filter.mpr ⟨mem_univ d1, h⟩⟩; omega
        have := card_le_card (insert_subset hf4 (singleton_subset_iff.mpr hf5))
        rw [card_pair (by simp [ord.injective.eq_iff]), hforb_d1 d1 hd1_D1] at this; omega
      · -- loads on {3,4,5} = (1, 1, 0): ord 5 ∈ forbid d1 ∩ forbid d2 -> ord 3 ∉ forbid d1, d2 -> ord 3 ∈ Sch d1 ∩ Sch d2 -> 2 <= load (ord 3) = 1!
        have hld31 : load (ord 3) = 1 := by omega
        obtain ⟨R5, hjR5, h5R, _, hR5⟩ := hcut (ord j) (ord 5) (by change load (ord 5) + 2 ≤ load (ord j); omega)
        have hf51 : ord 5 ∈ forbid d1 := (hR5 (ord j) hjR5 d1 hjd1 (ord 5) h5R).resolve_left fun h => by
          have : 0 < load (ord 5) := card_pos.mpr ⟨d1, mem_filter.mpr ⟨mem_univ d1, h⟩⟩; omega
        have hf52 : ord 5 ∈ forbid d2 := (hR5 (ord j) hjR5 d2 hjd2 (ord 5) h5R).resolve_left fun h => by
          have : 0 < load (ord 5) := card_pos.mpr ⟨d2, mem_filter.mpr ⟨mem_univ d2, h⟩⟩; omega
        have h3nf1 : ord 3 ∉ forbid d1 := fun hf3 => by
          have := card_le_card (insert_subset hf3 (singleton_subset_iff.mpr hf51))
          rw [card_pair (by simp [ord.injective.eq_iff]), hforb_d1 d1 hd1_D1] at this; omega
        have h3nf2 : ord 3 ∉ forbid d2 := fun hf3 => by
          have := card_le_card (insert_subset hf3 (singleton_subset_iff.mpr hf52))
          rw [card_pair (by simp [ord.injective.eq_iff]), hforb_d1 d2 hd2_D1] at this; omega
        obtain ⟨R3, hjR3, h3R, _, hR3⟩ := hcut (ord j) (ord 3) (by change load (ord 3) + 2 ≤ load (ord j); omega)
        have h3s1 : ord 3 ∈ Sch d1 := (hR3 (ord j) hjR3 d1 hjd1 (ord 3) h3R).resolve_right h3nf1
        have h3s2 : ord 3 ∈ Sch d2 := (hR3 (ord j) hjR3 d2 hjd2 (ord 3) h3R).resolve_right h3nf2
        have hle2 : 2 ≤ load (ord 3) := by
          have hsub : ({d1, d2} : Finset (Fin 13)) ⊆ A_of (ord 3) :=
            insert_subset (mem_filter.mpr ⟨mem_univ d1, h3s1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ d2, h3s2⟩))
          have := card_le_card hsub; rw [card_pair hd12] at this; exact this
        omega
    · -- D1.card = 3, D2.card = 1: (4,3,1,1,1,2) -> sum rem = 13, EVERY edge hits H and forbid v = {i : v ∈ tOf i} -> load >= 2 -> hi.card <= 1 < 3!
      have hD2_1 : D2.card = 1 := by omega
      have hsumH7 : ∑ v ∈ H, d3 v = 7 := by omega
      have hsum12 : ∑ v ∈ Vout, d3 v = 12 := by omega
      have hsum13 : ∑ v : Fin 13, rem v = 13 := by rw [hsum_rem_eq, hD0_0, hD1_3, hD2_1, hA4]
      have htot : ∑ j : Fin 6, load (ord j) = 13 := by rw [Equiv.sum_comp ord load, hload_sum, hsum13]
      rw [Fin.sum_univ_six] at htot
      have hld5_le1 : load (ord 5) ≤ 1 := by
        have h34 := hord_load 3 4 (by decide); have h45 := hord_load 4 5 (by decide)
        change load (ord 4) ≤ load (ord 3) at h34; change load (ord 5) ≤ load (ord 4) at h45; omega
      have ht_eq2 : ∀ e ∈ Out, (e ∩ Vout).card = 2 := by
        intro e he
        have hsum_Out : ∑ f ∈ Out, (f ∩ Vout).card = 12 := by
          calc _ = ∑ f ∈ Out, ∑ v ∈ Vout, if v ∈ f then 1 else 0 := sum_congr rfl fun f _ => by
                rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
            _ = ∑ v ∈ Vout, ∑ f ∈ Out, if v ∈ f then 1 else 0 := sum_comm
            _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
            _ = 12 := hsum12
        by_contra hne
        have hge3 : 3 ≤ (e ∩ Vout).card := by have := ht_ge2 e he; omega
        have hsp := add_sum_erase Out (fun f => (f ∩ Vout).card) he
        have hrest : 10 ≤ ∑ f ∈ Out.erase e, (f ∩ Vout).card := by
          calc 10 = ∑ _f ∈ Out.erase e, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem he, hOut6]
            _ ≤ _ := sum_le_sum fun f hf => ht_ge2 f (mem_of_mem_erase hf)
        omega
      obtain ⟨h1, h2, hh12, hH_eq⟩ := card_eq_two.mp hH2
      have hh1H : h1 ∈ H := hH_eq ▸ mem_insert_self h1 {h2}; have hh2H : h2 ∈ H := hH_eq ▸ mem_insert_of_mem (mem_singleton_self h2)
      have hh1V := hH_sub_Vout hh1H; have hh2V := hH_sub_Vout hh2H
      have hd_h12 : d3 h1 + d3 h2 = 7 := by rw [hH_eq, sum_pair hh12] at hsumH7; exact hsumH7
      have hall_hit_H : ∀ e ∈ Out, h1 ∈ e ∨ h2 ∈ e := by
        let O1 := Out.filter fun e => h1 ∈ e; let O2 := Out.filter fun e => h2 ∈ e
        have h12_le1 : (O1 ∩ O2).card ≤ 1 := card_le_one.mpr fun t1 ht1 t2 ht2 => by
          by_contra hne
          have hsub : ({h1, h2} : Finset _) ⊆ t1 ∩ t2 :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp ht1).1).2, (mem_filter.mp (mem_inter.mp ht2).1).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp ht1).2).2, (mem_filter.mp (mem_inter.mp ht2).2).2⟩))
          have := (card_le_card hsub).trans (hlin_Out t1 (mem_filter.mp (mem_inter.mp ht1).1).1 t2 (mem_filter.mp (mem_inter.mp ht2).1).1 hne)
          rw [card_pair hh12] at this; omega
        have hun_eq : O1 ∪ O2 = Out := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _)) (by
          have hcu := card_union_add_card_inter O1 O2
          have hO1 : O1.card = d3 h1 := hd_Out_eq h1 hh1V; have hO2 : O2.card = d3 h2 := hd_Out_eq h2 hh2V; omega)
        intro e he; rcases mem_union.mp (hun_eq.symm ▸ he) with hm | hm
        · exact Or.inl (mem_filter.mp hm).2
        · exact Or.inr (mem_filter.mp hm).2
      have ht_act_le1 : (tOf (ord 5) ∩ act).card ≤ 1 := by
        have hsub : tOf (ord 5) ∩ act ⊆ (tOf (ord 5) ∩ Vout).erase (if h1 ∈ tOf (ord 5) then h1 else h2) := fun v hv => by
          refine mem_erase.mpr ⟨?_, mem_inter.mpr ⟨(mem_inter.mp hv).1, hact_sub_Vout (mem_inter.mp hv).2⟩⟩
          split_ifs with h1e
          · exact fun heq => Finset.disjoint_left.mp hH_act_part.2 (heq ▸ hh1H) (mem_inter.mp hv).2
          · exact fun heq => Finset.disjoint_left.mp hH_act_part.2 (heq ▸ hh2H) (mem_inter.mp hv).2
        have hmem : (if h1 ∈ tOf (ord 5) then h1 else h2) ∈ tOf (ord 5) ∩ Vout := by
          split_ifs with h1e; exact mem_inter.mpr ⟨h1e, hh1V⟩; exact mem_inter.mpr ⟨(hall_hit_H _ (htOf_Out (ord 5))).resolve_left h1e, hh2V⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hmem, ht_eq2 _ (htOf_Out (ord 5))])
      obtain ⟨u, hu_eq⟩ := card_eq_one.mp hD2_1
      have huD2 : u ∈ D2 := hu_eq ▸ mem_singleton_self u; have huV := hD2_V u huD2
      have hu_h12 : h1 ∈ N3 u ∧ h2 ∈ N3 u := by
        have hu2 : (Out.filter fun e => u ∈ e).card = 2 := by rw [hd_Out_eq u huV, hD2_d u huD2]
        obtain ⟨e1, e2, he12, hu_f⟩ := card_eq_two.mp hu2
        have he1_m : e1 ∈ Out.filter fun e => u ∈ e := hu_f.symm ▸ mem_insert_self e1 {e2}
        have he2_m : e2 ∈ Out.filter fun e => u ∈ e := hu_f.symm ▸ mem_insert_of_mem (mem_singleton_self e2)
        have he1Out := (mem_filter.mp he1_m).1; have hue1 := (mem_filter.mp he1_m).2
        have he2Out := (mem_filter.mp he2_m).1; have hue2 := (mem_filter.mp he2_m).2
        have huh1 : h1 ≠ u := fun h => Finset.disjoint_left.mp hH_act_part.2 (h ▸ hh1H) (hact_part.1 ▸ mem_union_right _ huD2)
        have huh2 : h2 ≠ u := fun h => Finset.disjoint_left.mp hH_act_part.2 (h ▸ hh2H) (hact_part.1 ▸ mem_union_right _ huD2)
        have hno1 : ¬ (h1 ∈ e1 ∧ h1 ∈ e2) := fun ⟨a, b⟩ => by
          have hsub : ({u, h1} : Finset _) ⊆ e1 ∩ e2 := insert_subset (mem_inter.mpr ⟨hue1, hue2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨a, b⟩))
          have := (card_le_card hsub).trans (hlin_Out e1 he1Out e2 he2Out he12); rw [card_pair huh1.symm] at this; omega
        have hno2 : ¬ (h2 ∈ e1 ∧ h2 ∈ e2) := fun ⟨a, b⟩ => by
          have hsub : ({u, h2} : Finset _) ⊆ e1 ∩ e2 := insert_subset (mem_inter.mpr ⟨hue1, hue2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨a, b⟩))
          have := (card_le_card hsub).trans (hlin_Out e1 he1Out e2 he2Out he12); rw [card_pair huh2.symm] at this; omega
        rcases hall_hit_H e1 he1Out with h11 | h21 <;> rcases hall_hit_H e2 he2Out with h12' | h22
        · exact absurd ⟨h11, h12'⟩ hno1
        · exact ⟨(hN3_mem u huV h1).mpr ⟨huh1, e1, he1Out, hue1, h11⟩, (hN3_mem u huV h2).mpr ⟨huh2, e2, he2Out, hue2, h22⟩⟩
        · exact ⟨(hN3_mem u huV h1).mpr ⟨huh1, e2, he2Out, hue2, h12'⟩, (hN3_mem u huV h2).mpr ⟨huh2, e1, he1Out, hue1, h21⟩⟩
        · exact absurd ⟨h21, h22⟩ hno2
      have hforb_act : ∀ v ∈ act, ord 5 ∈ forbid v → v ∈ tOf (ord 5) := fun v hv h5f => by
        by_contra hvn5
        rcases mem_union.mp (hact_part.1.symm ▸ hv) with h01 | hv2
        · rcases mem_union.mp h01 with h0 | hv1
          · have := card_pos.mpr ⟨v, h0⟩; omega
          · have hvd1 : (Out.filter fun e => v ∈ e).card = 1 := by rw [hd_Out_eq v (hD1_V v hv1), hD1_d v hv1]
            obtain ⟨ev, hev⟩ := card_eq_one.mp hvd1
            have hev_m : ev ∈ Out.filter fun e => v ∈ e := hev.symm ▸ mem_singleton_self ev
            obtain ⟨iv, _, hiv⟩ := mem_image.mp (himg_tOf.symm ▸ (mem_filter.mp hev_m).1)
            have hiv_f := hmem_tOf_forb v (hD1_V v hv1) iv (hiv ▸ (mem_filter.mp hev_m).2)
            have hne : ord 5 ≠ iv := fun h => hvn5 (h ▸ hiv ▸ (mem_filter.mp hev_m).2)
            have := card_le_card (insert_subset h5f (singleton_subset_iff.mpr hiv_f))
            rw [card_pair hne, hforb_d1 v hv1] at this; omega
        · have hvu : v = u := mem_singleton.mp (hu_eq ▸ hv2); rw [hvu] at hvn5 h5f
          rcases hall_hit_H (tOf (ord 5)) (htOf_Out (ord 5)) with h1t | h2t
          · exact hforb_d2_hit u huD2 (ord 5) hvn5 ⟨h1, mem_inter.mpr ⟨hu_h12.1, hS6_tOf (ord 5) h1t⟩⟩ h5f
          · exact hforb_d2_hit u huD2 (ord 5) hvn5 ⟨h2, mem_inter.mpr ⟨hu_h12.2, hS6_tOf (ord 5) h2t⟩⟩ h5f
      obtain ⟨R, h0R, h5R, _, hR⟩ := hcut (ord 0) (ord 5) (by change load (ord 5) + 2 ≤ load (ord 0); omega)
      have hsub : A_of (ord 0) ⊆ A_of (ord 5) ∪ (tOf (ord 5) ∩ act) := fun v hv => by
        have hvS0 := (mem_filter.mp hv).2; have hvact := hA_sub_act (ord 0) hv
        rcases hR (ord 0) h0R v hvS0 (ord 5) h5R with hS | hF
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hS⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hforb_act v hvact hF, hvact⟩)
      have hc := (card_le_card hsub).trans (card_union_le _ _)
      change load (ord 0) ≤ load (ord 5) + (tOf (ord 5) ∩ act).card at hc; omega
  · -- H.card = 1: act.card = 5, A_last.card = 4, D1.card ∈ {0, 1, 2}!
    have hact5 : act.card = 5 := by omega
    have hA4 : A_last.card = 4 := by rw [hA_card, hact5]; decide
    obtain ⟨h, hh_eq⟩ := card_eq_one.mp hH1
    have hhH : h ∈ H := hh_eq ▸ mem_singleton_self h; have hhV := hH_sub_Vout hhH
    have hdh_ge3 : 3 ≤ d3 h := hH_d h hhH; have hdh_le4 : d3 h ≤ 4 := hd4 h hhV
    have hsumH_eq : ∑ v ∈ H, d3 v = d3 h := by rw [hh_eq, sum_singleton]
    have hvo_c1 : (act \ A_last).card = 1 := by rw [card_sdiff_of_subset hA_sub, hA4, hact5]
    obtain ⟨v_out, hvo_eq⟩ := card_eq_one.mp hvo_c1
    have hvo_sd : v_out ∈ act \ A_last := hvo_eq ▸ mem_singleton_self v_out
    have hvo_act : v_out ∈ act := (mem_sdiff.mp hvo_sd).1
    have hvo_nA : v_out ∉ A_last := (mem_sdiff.mp hvo_sd).2
    have hvoD2 : v_out ∈ D2 := by
      rcases mem_union.mp (hact_part.1.symm ▸ hvo_act) with h01 | h2
      · exfalso; apply hvo_nA
        rcases mem_union.mp h01 with h0 | h1
        · exact hD01_A v_out (hD0_V v_out h0) (by rw [hD0_d v_out h0]; omega)
        · exact hD01_A v_out (hD1_V v_out h1) (by rw [hD1_d v_out h1])
      · exact h2
    have hD2_nA_eq : D2 \ A_last = {v_out} := by
      ext v; simp only [mem_sdiff, mem_singleton]; constructor
      · rintro ⟨hv2, hna⟩; exact mem_singleton.mp (hvo_eq ▸ mem_sdiff.mpr ⟨hact_part.1 ▸ mem_union_right _ hv2, hna⟩)
      · rintro rfl; exact ⟨hvoD2, hvo_nA⟩
    have hD1_012 : D1.card = 0 ∨ D1.card = 1 ∨ D1.card = 2 := by omega
    rcases hD1_012 with hD1_0 | hD1_1 | hD1_2
    · -- Case H1_D10: D1.card = 0, D2.card = 5, sum rem = 10 -> loads = (3,3,3,1,0,0), s ∉ hi (weight 100), E3 = {ord 3, ord 4, ord 5} -> fano_out6_h1_E3_U4_contra!
      have hD2_5 : D2.card = 5 := by omega
      have hsum10 : ∑ v : Fin 13, rem v = 10 := by rw [hsum_rem_eq, hD0_0, hD1_0, hD2_5, hA4]
      have htot : ∑ j : Fin 6, load (ord j) = 10 := by rw [Equiv.sum_comp ord load, hload_sum, hsum10]
      rw [Fin.sum_univ_six] at htot
      have hld345_eq : load (ord 3) = 1 ∧ load (ord 4) = 0 ∧ load (ord 5) = 0 := by
        have h34 := hord_load 3 4 (by decide); have h45 := hord_load 4 5 (by decide)
        change load (ord 4) ≤ load (ord 3) at h34; change load (ord 5) ≤ load (ord 4) at h45; omega
      have hsD2 : s ∈ D2 := by
        rcases mem_union.mp (hact_part.1.symm ▸ hs_act) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1; have := card_pos.mpr ⟨s, h0⟩; omega; have := card_pos.mpr ⟨s, h1⟩; omega
        · exact h2
      have hs_nhi : ∀ j : Fin 6, j.1 < 3 → ord j ∉ Sch s := fun j hj hmem => by
        have hk := hkey_hi_le3 j hj
        have h100 : 100 ≤ key (ord j) := by
          rw [hkey_def (ord j), if_pos ⟨mem_filter.mpr ⟨mem_univ s, hmem⟩, by rw [hD2_d s hsD2]; decide⟩]; omega
        omega
      -- Therefore Sch s = {ord 3} (rem s = 1, load (ord 3) = 1, load (ord 4) = load (ord 5) = 0) -> ALL v ∈ act.erase s avoid {ord 3, ord 4, ord 5}!
      have hrem_s1 : rem s = 1 := by rw [hrem_def s, if_pos hs_act, if_pos rfl, if_pos hs_A, hD2_d s hsD2]
      have hs_in3 : ord 3 ∈ Sch s := by
        obtain ⟨c, hc⟩ := card_pos.mp (by rw [hSch_c s, hrem_s1]; decide : 0 < (Sch s).card)
        have hge3 : 3 ≤ (ord.symm c).1 := by
          by_contra hlt; exact hs_nhi (ord.symm c) (by omega) (by simpa using hc)
        have hne4 : ord.symm c ≠ 4 := fun h4 => by
          have : 0 < load (ord 4) := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, by rw [← h4, Equiv.apply_symm_apply]; exact hc⟩⟩; omega
        have hne5 : ord.symm c ≠ 5 := fun h5 => by
          have : 0 < load (ord 5) := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, by rw [← h5, Equiv.apply_symm_apply]; exact hc⟩⟩; omega
        have h3eq : ord.symm c = 3 := Fin.ext (by
          have h4' : (ord.symm c).1 ≠ 4 := fun h => hne4 (Fin.ext h)
          have h5' : (ord.symm c).1 ≠ 5 := fun h => hne5 (Fin.ext h); omega)
        rw [← h3eq, Equiv.apply_symm_apply]; exact hc
      have hA3_eq : A_of (ord 3) = {s} := (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ s, hs_in3⟩)) (by rw [card_singleton]; change load (ord 3) ≤ 1; omega)).symm
      let E3 : Finset (Fin 6) := {ord 3, ord 4, ord 5}
      have hE3_c : E3.card = 3 := by rw [card_insert_of_notMem (by simp [ord.injective.eq_iff]), card_pair (by simp [ord.injective.eq_iff])]
      let U4 := Vout \ {h, s}
      have hU4_eq_er : U4 = act.erase s := by
        ext v; simp only [U4, mem_sdiff, mem_insert, mem_singleton, mem_erase, not_or]; constructor
        · rintro ⟨hvV, hvh, hvs⟩
          exact ⟨hvs, (mem_union.mp (hH_act_part.1.symm ▸ hvV)).resolve_left fun hvH => hvh (mem_singleton.mp (hh_eq ▸ hvH))⟩
        · rintro ⟨hvs, hvact⟩
          exact ⟨hact_sub_Vout hvact, fun heq => Finset.disjoint_left.mp hH_act_part.2 (heq ▸ hhH) hvact, hvs⟩
      have hU4_nE3 : ∀ v ∈ U4, ∀ i ∈ E3, i ∉ Sch v := fun v hv i hi hmem => by
        have hvs : v ≠ s := (mem_erase.mp (hU4_eq_er ▸ hv)).1
        rcases mem_insert.mp hi with rfl | h45
        · exact hvs (mem_singleton.mp (hA3_eq ▸ mem_filter.mpr ⟨mem_univ v, hmem⟩))
        · rcases mem_insert.mp h45 with rfl | h5'
          · have : 0 < load (ord 4) := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hmem⟩⟩; omega
          · rw [mem_singleton.mp h5'] at hmem
            have : 0 < load (ord 5) := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hmem⟩⟩; omega
      have hU4_sub_D2 : U4 ⊆ D2 := fun v hv => by
        have hvact := (mem_erase.mp (hU4_eq_er ▸ hv)).2
        rcases mem_union.mp (hact_part.1.symm ▸ hvact) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1; have := card_pos.mpr ⟨v, h0⟩; omega; have := card_pos.mpr ⟨v, h1⟩; omega
        · exact h2
      have hU4_forb_E3 : ∀ v ∈ U4, ∀ i ∈ E3, i ∈ forbid v := fun v hv i hi => by
        have hvact := (mem_erase.mp (hU4_eq_er ▸ hv)).2
        have hvs := (mem_erase.mp (hU4_eq_er ▸ hv)).1
        have hrem_ge2 : 2 ≤ rem v := by rw [hrem_def v, if_pos hvact, if_neg hvs, hD2_d v (hU4_sub_D2 hv)]; split_ifs <;> omega
        obtain ⟨c, hc⟩ := card_pos.mp (by rw [hSch_c v]; omega : 0 < (Sch v).card)
        have hc_nE3 : c ∉ E3 := fun hm => hU4_nE3 v hv c hm hc
        have hldc3 : load c = 3 := by
          have hlt3 : (ord.symm c).1 < 3 := by
            by_contra hge3; push Not at hge3
            have : ord.symm c = 3 ∨ ord.symm c = 4 ∨ ord.symm c = 5 := by
              have : (ord.symm c).1 = 3 ∨ (ord.symm c).1 = 4 ∨ (ord.symm c).1 = 5 := by omega
              rcases this with h | h | h; exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h)); exact Or.inr (Or.inr (Fin.ext h))
            rcases this with h | h | h <;> exact hc_nE3 (by rw [← Equiv.apply_symm_apply ord c, h]; simp [E3])
          have := hload_le_t (ord.symm c) (Fin.le_def.mpr (by omega)); simpa using this
        have hldi1 : load i ≤ 1 := by
          rcases mem_insert.mp hi with rfl | h45; omega
          rcases mem_insert.mp h45 with rfl | h5'; omega; rw [mem_singleton.mp h5']; omega
        obtain ⟨R, hcR, hiR, _, hR⟩ := hcut c i (by change load i + 2 ≤ load c; omega)
        exact (hR c hcR v hc i hiR).resolve_left (hU4_nE3 v hv i hi)
      have hvo_U4 : v_out ∈ U4 := hU4_eq_er.symm ▸ mem_erase.mpr ⟨fun h' => hvo_nA (h' ▸ hs_A), hvo_act⟩
      have hvo_ncomp : ∀ i : Fin 6, i ∉ E3 → v_out ∉ tOf i := fun i hi => by
        -- Sch v_out ⊆ Finset.univ \ E3 (size 3 = rem v_out!) -> Sch v_out = Finset.univ \ E3 -> i ∈ Sch v_out -> v_out ∉ tOf i!
        have hrem_vo3 : rem v_out = 3 := by
          rw [hrem_def v_out, if_pos hvo_act, if_neg (fun h' : v_out = s => hvo_nA (h' ▸ hs_A)), if_neg hvo_nA, hD2_d v_out hvoD2]
        have hsub : Sch v_out ⊆ Finset.univ \ E3 := fun c hc => mem_sdiff.mpr ⟨mem_univ c, fun hcE => hU4_nE3 v_out hvo_U4 c hcE hc⟩
        have heq : Sch v_out = Finset.univ \ E3 := eq_of_subset_of_card_le hsub
          (by rw [card_sdiff_of_subset (subset_univ E3), card_univ, Fintype.card_fin, hE3_c, hSch_c v_out, hrem_vo3])
        have hiS : i ∈ Sch v_out := heq.symm ▸ mem_sdiff.mpr ⟨mem_univ i, hi⟩
        exact fun hvt => Finset.disjoint_left.mp (hSch_disj v_out) hiS (hmem_tOf_forb v_out (hD2_V v_out hvoD2) i hvt)
      exact fano_out6_h1_E3_U4_contra Vout Out hVout_c hOut6 hlin_Out ht_ge2 d3 hd_Out_eq h s v_out hhV (hact_sub_Vout hs_act)
        (fun heq => Finset.disjoint_left.mp hH_act_part.2 (heq ▸ hhH) hs_act) hdh_ge3 U4 rfl hvo_U4
        (fun v hv => hD2_d v (hU4_sub_D2 hv)) tOf htOf_Out htOf_inj S6 hS6_tOf N3 hN3_mem forbid
        (fun v hv => hforb_d2_hit v (hU4_sub_D2 hv)) E3 hE3_c hU4_forb_E3 hvo_ncomp
    · -- Case H1_D11: D1.card = 1, D2.card = 4, sum rem = 12 -> call fano_out6_h1_hi2_H1_D11!
      have hD2_4 : D2.card = 4 := by omega
      have hsD1 : s ∈ D1 := by
        obtain ⟨u1, hu1⟩ := card_eq_one.mp hD1_1
        have hu1_in : u1 ∈ D1 := hu1 ▸ mem_singleton_self u1
        have hds_le1 : d3 s ≤ 1 := by
          have := hs_min u1 (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hu1_in)); rw [hD1_d u1 hu1_in] at this; exact this
        have hds_ne0 : d3 s ≠ 0 := fun h0 => by
          have := card_pos.mpr ⟨s, hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, h0⟩⟩; omega
        exact hD1_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩
      have hD1_eq_s : D1 = {s} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsD1) (by rw [card_singleton, hD1_1])).symm
      have hhs : h ≠ s := fun h' => Finset.disjoint_left.mp hH_act_part.2 (h' ▸ hhH) hs_act
      have hD2_eq_sdiff : D2 = Vout \ {h, s} := by
        ext v; simp only [mem_sdiff, mem_insert, mem_singleton, not_or]; constructor
        · intro hv; exact ⟨hD2_V v hv, fun h' => Finset.disjoint_left.mp hH_act_part.2 (h' ▸ hhH) (hact_part.1 ▸ mem_union_right _ hv),
            fun h' => Finset.disjoint_left.mp hact_part.2.2 (mem_union_right _ (h' ▸ hsD1)) hv⟩
        · rintro ⟨hvV, hvh, hvs⟩
          have hvact : v ∈ act := (mem_union.mp (hH_act_part.1.symm ▸ hvV)).resolve_left fun hvH => hvh (mem_singleton.mp (hh_eq ▸ hvH))
          rcases mem_union.mp (hact_part.1.symm ▸ hvact) with h01 | h2
          · rcases mem_union.mp h01 with h0 | h1
            · exact absurd (card_pos.mpr ⟨v, h0⟩) (by omega)
            · exact absurd (mem_singleton.mp (hD1_eq_s ▸ h1)) hvs
          · exact h2
      have hact_eq_ins : act = insert s D2 := by
        rw [← hact_part.1, card_eq_zero.mp hD0_0, empty_union, hD1_eq_s, singleton_union]
      have hD2A_eq : D2 ∩ A_last = D2.erase v_out := by
        ext v; simp only [mem_inter, mem_erase]; constructor
        · rintro ⟨hv2, hvA⟩; exact ⟨fun h' => hvo_nA (h' ▸ hvA), hv2⟩
        · rintro ⟨hvne, hv2⟩; refine ⟨hv2, ?_⟩
          by_contra hna; exact hvne (mem_singleton.mp (hD2_nA_eq ▸ mem_sdiff.mpr ⟨hv2, hna⟩))
      have hA2_vo_both : ord 2 ∈ Sch v_out → ord 0 ∈ Sch v_out ∧ ord 1 ∈ Sch v_out := fun hvo2 => by
        rcases (hA2_props v_out (mem_filter.mpr ⟨mem_univ v_out, hvo2⟩)).2.2 (hD2_nA_eq.symm ▸ mem_singleton_self v_out) with ⟨hav3, _⟩ | ⟨_, h0, h1⟩
        · have hk2_0 : key (ord 2) = 0 := by
            have hlt4 := hkey_hi_le3 2 (by decide)
            rw [hkey_def (ord 2)] at hlt4 ⊢
            have hvo_ne : ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => avail v (ord 2) = 3).Nonempty :=
              ⟨v_out, mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v_out, hvo2⟩, hD2_nA_eq.symm ▸ mem_singleton_self v_out⟩, hav3⟩⟩
            have hvo_n4 : ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
              have hveq : v = v_out := mem_singleton.mp (hD2_nA_eq ▸ (mem_inter.mp (mem_filter.mp hv).1).2)
              have := (mem_filter.mp hv).2; rw [hveq, hav3] at this; omega
            change (if s ∈ A_of (ord 2) ∧ d3 s ≠ 1 then 100 else 0) +
              10 * ((A_of (ord 2) ∩ D1).filter fun v => 5 ≤ avail v (ord 2)).card +
              4 * ((A_of (ord 2) ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card +
              (if ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => avail v (ord 2) = 3).Nonempty then 0 else 2) +
              ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card = 0
            change (if s ∈ A_of (ord 2) ∧ d3 s ≠ 1 then 100 else 0) +
              10 * ((A_of (ord 2) ∩ D1).filter fun v => 5 ≤ avail v (ord 2)).card +
              4 * ((A_of (ord 2) ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card +
              (if ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => avail v (ord 2) = 3).Nonempty then 0 else 2) +
              ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card ≤ 3 at hlt4
            rw [if_pos hvo_ne, hvo_n4] at hlt4 ⊢
            split_ifs at hlt4 ⊢ <;> omega
          have hkey0 : ∀ j : Fin 6, j.1 < 2 → ord j ∈ Sch v_out := fun j hj => by
            have hkj0 : key (ord j) = 0 := by
              have hle := hord_key j 2 (Fin.le_def.mpr (by omega)) (by change load (ord j) = load (ord 2); rw [hload_le_t j (Fin.le_def.mpr (by omega)), hld2]); omega
            rw [hkey_def (ord j)] at hkj0
            have hne : ((A_of (ord j) ∩ (D2 \ A_last)).filter fun v => avail v (ord j) = 3).Nonempty := by
              by_contra hnot
              change (if s ∈ A_of (ord j) ∧ d3 s ≠ 1 then 100 else 0) +
                10 * ((A_of (ord j) ∩ D1).filter fun v => 5 ≤ avail v (ord j)).card +
                4 * ((A_of (ord j) ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v (ord j)).card +
                (if ((A_of (ord j) ∩ (D2 \ A_last)).filter fun v => avail v (ord j) = 3).Nonempty then 0 else 2) +
                ((A_of (ord j) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord j)).card = 0 at hkj0
              rw [if_neg hnot] at hkj0; omega
            obtain ⟨v, hv⟩ := hne
            have hveq : v = v_out := mem_singleton.mp (hD2_nA_eq ▸ (mem_inter.mp (mem_filter.mp hv).1).2)
            exact hveq ▸ (mem_filter.mp (mem_inter.mp (mem_filter.mp hv).1).1).2
          exact ⟨hkey0 0 (by decide), hkey0 1 (by decide)⟩
        · exact ⟨h0, h1⟩
      have hhi_no4_d2A : ∀ j : Fin 6, j.1 < 3 → ∀ v ∈ D2.erase v_out, ord j ∈ Sch v → avail v (ord j) ≤ 3 := fun j hj v hv hvS => by
        by_contra hgt; push Not at hgt
        have hk := hkey_hi_le3 j hj; rw [hkey_def (ord j)] at hk
        have hpos : 1 ≤ ((A_of (ord j) ∩ (D2 ∩ A_last)).filter fun u => 4 ≤ avail u (ord j)).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, hvS⟩, hD2A_eq.symm ▸ hv⟩, hgt⟩⟩
        change (if s ∈ A_of (ord j) ∧ d3 s ≠ 1 then 100 else 0) +
          10 * ((A_of (ord j) ∩ D1).filter fun u => 5 ≤ avail u (ord j)).card +
          4 * ((A_of (ord j) ∩ (D2 ∩ A_last)).filter fun u => 4 ≤ avail u (ord j)).card +
          (if ((A_of (ord j) ∩ (D2 \ A_last)).filter fun u => avail u (ord j) = 3).Nonempty then 0 else 2) +
          ((A_of (ord j) ∩ (D2 \ A_last)).filter fun u => 4 ≤ avail u (ord j)).card ≤ 3 at hk
        omega
      exact fano_out6_h1_hi2_H1_D11 Vout Out hVout_c hOut6 hlin_Out ht_ge2 d3 hd_Out_eq hd4 h s v_out hhV (hact_sub_Vout hs_act) hhs
        hdh_ge3 (hD1_d s hsD1) D2 hD2_eq_sdiff hD2_d hvoD2 tOf htOf_Out htOf_inj S6 hS6_tOf N3 hN3_mem avail
        (fun v hv => havail_ge v (hact_eq_ins.symm ▸ hv)) forbid hmem_tOf_forb (hforb_d1 s hsD1) hforb_d2_hit Sch
        (by rw [hSch_c s, hrem_def s, if_pos hs_act, if_pos rfl, if_pos hs_A, hD1_d s hsD1])
        (by rw [hSch_c v_out, hrem_def v_out, if_pos hvo_act, if_neg (fun h' : v_out = s => hvo_nA (h' ▸ hs_A)), if_neg hvo_nA, hD2_d v_out hvoD2])
        (fun v hv => by
          have hv2A : v ∈ D2 ∩ A_last := hD2A_eq.symm ▸ hv
          have hvne : v ≠ s := fun h' => Finset.disjoint_left.mp hact_part.2.2 (mem_union_right _ (h' ▸ hsD1)) (mem_inter.mp hv2A).1
          rw [hSch_c v, hrem_def v, if_pos (hact_part.1 ▸ mem_union_right _ (mem_inter.mp hv2A).1), if_neg hvne, if_pos (mem_inter.mp hv2A).2, hD2_d v (mem_inter.mp hv2A).1])
        (fun v hv => by rw [hSch_c v, hrem_def v, if_neg (fun h' => hv (hact_eq_ins ▸ h'))])
        hSch_disj hcut ord hld0 hld1 hld2 hld345.1 (hord_load 3 4 (by decide)) (hord_load 4 5 (by decide))
        (fun hs2 => by have := (hA2_props s (mem_filter.mpr ⟨mem_univ s, hs2⟩)).1 hsD1; exact ⟨this.2.1, this.2.2⟩)
        (fun v hv hv2 => ((hA2_props v (mem_filter.mpr ⟨mem_univ v, hv2⟩)).2.1 (hD2A_eq.symm ▸ hv)).2.2)
        hA2_vo_both hhi_no4_d2A
    · -- Case H1_D12: D1.card = 2, D2.card = 3, sum rem = 14 -> call fano_out6_h1_hi2_H1_D12!
      have hD2_3 : D2.card = 3 := by omega
      have hdh4 : d3 h = 4 := by omega
      have hsD1 : s ∈ D1 := by
        obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < D1.card)
        have hds_le1 : d3 s ≤ 1 := by
          have := hs_min u1 (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hu1)); rw [hD1_d u1 hu1] at this; exact this
        have hds_ne0 : d3 s ≠ 0 := fun h0 => by
          have := card_pos.mpr ⟨s, hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, h0⟩⟩; omega
        exact hD1_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩
      have hw1_c1 : (D1.erase s).card = 1 := by rw [card_erase_of_mem hsD1, hD1_2]
      obtain ⟨w1, hw1_eq⟩ := card_eq_one.mp hw1_c1
      have hw1_er : w1 ∈ D1.erase s := hw1_eq ▸ mem_singleton_self w1
      have hsw1 : s ≠ w1 := (mem_erase.mp hw1_er).1.symm
      have hw1D1 : w1 ∈ D1 := mem_of_mem_erase hw1_er
      have hD1_eq : D1 = {s, w1} := by
        ext v; simp only [mem_insert, mem_singleton]; constructor
        · intro hv; by_cases h' : v = s; exact Or.inl h'; exact Or.inr (mem_singleton.mp (hw1_eq ▸ mem_erase.mpr ⟨h', hv⟩))
        · rintro (rfl | rfl); exact hsD1; exact hw1D1
      have hhs : h ≠ s := fun h' => Finset.disjoint_left.mp hH_act_part.2 (h' ▸ hhH) hs_act
      have hhw1 : h ≠ w1 := fun h' => Finset.disjoint_left.mp hH_act_part.2 (h' ▸ hhH) (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hw1D1))
      have hw1_adj_h : ∃ t ∈ Out, h ∈ t ∧ w1 ∈ t := hs_nonadj hH1 hD0_0 hD1_2 h hhH w1 hw1D1 hsw1.symm
      have hD2_eq_sdiff : D2 = Vout \ {h, s, w1} := by
        ext v; simp only [mem_sdiff, mem_insert, mem_singleton, not_or]; constructor
        · intro hv; exact ⟨hD2_V v hv,
            fun h' => Finset.disjoint_left.mp hH_act_part.2 (h' ▸ hhH) (hact_part.1 ▸ mem_union_right _ hv),
            fun h' => Finset.disjoint_left.mp hact_part.2.2 (mem_union_right _ (h' ▸ hsD1)) hv,
            fun h' => Finset.disjoint_left.mp hact_part.2.2 (mem_union_right _ (h' ▸ hw1D1)) hv⟩
        · rintro ⟨hvV, hvh, hvs, hvw1⟩
          have hvact : v ∈ act := (mem_union.mp (hH_act_part.1.symm ▸ hvV)).resolve_left fun hvH => hvh (mem_singleton.mp (hh_eq ▸ hvH))
          rcases mem_union.mp (hact_part.1.symm ▸ hvact) with h01 | h2
          · rcases mem_union.mp h01 with h0 | h1
            · exact absurd (card_pos.mpr ⟨v, h0⟩) (by omega)
            · rw [hD1_eq] at h1; simp only [mem_insert, mem_singleton] at h1; rcases h1 with rfl | rfl; exact absurd rfl hvs; exact absurd rfl hvw1
          · exact h2
      have hact_eq_ins : act = insert s (insert w1 D2) := by
        rw [← hact_part.1, card_eq_zero.mp hD0_0, empty_union, hD1_eq, insert_union, singleton_union]
      have hD2A_eq : D2 ∩ A_last = D2.erase v_out := by
        ext v; simp only [mem_inter, mem_erase]; constructor
        · rintro ⟨hv2, hvA⟩; exact ⟨fun h' => hvo_nA (h' ▸ hvA), hv2⟩
        · rintro ⟨hvne, hv2⟩; refine ⟨hv2, ?_⟩
          by_contra hna; exact hvne (mem_singleton.mp (hD2_nA_eq ▸ mem_sdiff.mpr ⟨hv2, hna⟩))
      have hA2_vo_both : ord 2 ∈ Sch v_out → ord 0 ∈ Sch v_out ∧ ord 1 ∈ Sch v_out := fun hvo2 => by
        rcases (hA2_props v_out (mem_filter.mpr ⟨mem_univ v_out, hvo2⟩)).2.2 (hD2_nA_eq.symm ▸ mem_singleton_self v_out) with ⟨hav3, _⟩ | ⟨_, h0, h1⟩
        · have hk2_0 : key (ord 2) = 0 := by
            have hlt4 := hkey_hi_le3 2 (by decide)
            rw [hkey_def (ord 2)] at hlt4 ⊢
            have hvo_ne : ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => avail v (ord 2) = 3).Nonempty :=
              ⟨v_out, mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v_out, hvo2⟩, hD2_nA_eq.symm ▸ mem_singleton_self v_out⟩, hav3⟩⟩
            have hvo_n4 : ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
              have hveq : v = v_out := mem_singleton.mp (hD2_nA_eq ▸ (mem_inter.mp (mem_filter.mp hv).1).2)
              have := (mem_filter.mp hv).2; rw [hveq, hav3] at this; omega
            change (if s ∈ A_of (ord 2) ∧ d3 s ≠ 1 then 100 else 0) +
              10 * ((A_of (ord 2) ∩ D1).filter fun v => 5 ≤ avail v (ord 2)).card +
              4 * ((A_of (ord 2) ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card +
              (if ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => avail v (ord 2) = 3).Nonempty then 0 else 2) +
              ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card = 0
            change (if s ∈ A_of (ord 2) ∧ d3 s ≠ 1 then 100 else 0) +
              10 * ((A_of (ord 2) ∩ D1).filter fun v => 5 ≤ avail v (ord 2)).card +
              4 * ((A_of (ord 2) ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card +
              (if ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => avail v (ord 2) = 3).Nonempty then 0 else 2) +
              ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card ≤ 3 at hlt4
            rw [if_pos hvo_ne, hvo_n4] at hlt4 ⊢
            split_ifs at hlt4 ⊢ <;> omega
          have hkey0 : ∀ j : Fin 6, j.1 < 2 → ord j ∈ Sch v_out := fun j hj => by
            have hkj0 : key (ord j) = 0 := by
              have hle := hord_key j 2 (Fin.le_def.mpr (by omega)) (by change load (ord j) = load (ord 2); rw [hload_le_t j (Fin.le_def.mpr (by omega)), hld2]); omega
            rw [hkey_def (ord j)] at hkj0
            have hne : ((A_of (ord j) ∩ (D2 \ A_last)).filter fun v => avail v (ord j) = 3).Nonempty := by
              by_contra hnot
              change (if s ∈ A_of (ord j) ∧ d3 s ≠ 1 then 100 else 0) +
                10 * ((A_of (ord j) ∩ D1).filter fun v => 5 ≤ avail v (ord j)).card +
                4 * ((A_of (ord j) ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v (ord j)).card +
                (if ((A_of (ord j) ∩ (D2 \ A_last)).filter fun v => avail v (ord j) = 3).Nonempty then 0 else 2) +
                ((A_of (ord j) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord j)).card = 0 at hkj0
              rw [if_neg hnot] at hkj0; omega
            obtain ⟨v, hv⟩ := hne
            have hveq : v = v_out := mem_singleton.mp (hD2_nA_eq ▸ (mem_inter.mp (mem_filter.mp hv).1).2)
            exact hveq ▸ (mem_filter.mp (mem_inter.mp (mem_filter.mp hv).1).1).2
          exact ⟨hkey0 0 (by decide), hkey0 1 (by decide)⟩
        · exact ⟨h0, h1⟩
      have hhi_no5_d1 : ∀ j : Fin 6, j.1 < 3 → ∀ v ∈ ({s, w1} : Finset (Fin 13)), ord j ∈ Sch v → avail v (ord j) ≤ 4 := fun j hj v hv hvS => by
        by_contra hgt; push Not at hgt
        have hk := hkey_hi_le3 j hj; rw [hkey_def (ord j)] at hk
        have hpos : 1 ≤ ((A_of (ord j) ∩ D1).filter fun u => 5 ≤ avail u (ord j)).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, hvS⟩, hD1_eq.symm ▸ hv⟩, hgt⟩⟩
        change (if s ∈ A_of (ord j) ∧ d3 s ≠ 1 then 100 else 0) +
          10 * ((A_of (ord j) ∩ D1).filter fun u => 5 ≤ avail u (ord j)).card +
          4 * ((A_of (ord j) ∩ (D2 ∩ A_last)).filter fun u => 4 ≤ avail u (ord j)).card +
          (if ((A_of (ord j) ∩ (D2 \ A_last)).filter fun u => avail u (ord j) = 3).Nonempty then 0 else 2) +
          ((A_of (ord j) ∩ (D2 \ A_last)).filter fun u => 4 ≤ avail u (ord j)).card ≤ 3 at hk
        omega
      have hhi_no4_d2A : ∀ j : Fin 6, j.1 < 3 → ∀ v ∈ D2.erase v_out, ord j ∈ Sch v → avail v (ord j) ≤ 3 := fun j hj v hv hvS => by
        by_contra hgt; push Not at hgt
        have hk := hkey_hi_le3 j hj; rw [hkey_def (ord j)] at hk
        have hpos : 1 ≤ ((A_of (ord j) ∩ (D2 ∩ A_last)).filter fun u => 4 ≤ avail u (ord j)).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, hvS⟩, hD2A_eq.symm ▸ hv⟩, hgt⟩⟩
        change (if s ∈ A_of (ord j) ∧ d3 s ≠ 1 then 100 else 0) +
          10 * ((A_of (ord j) ∩ D1).filter fun u => 5 ≤ avail u (ord j)).card +
          4 * ((A_of (ord j) ∩ (D2 ∩ A_last)).filter fun u => 4 ≤ avail u (ord j)).card +
          (if ((A_of (ord j) ∩ (D2 \ A_last)).filter fun u => avail u (ord j) = 3).Nonempty then 0 else 2) +
          ((A_of (ord j) ∩ (D2 \ A_last)).filter fun u => 4 ≤ avail u (ord j)).card ≤ 3 at hk
        omega
      have hhi_vo4_all3 : ∀ j : Fin 6, j.1 < 3 → ord j ∈ Sch v_out → 4 ≤ avail v_out (ord j) →
          ord 0 ∈ Sch v_out ∧ ord 1 ∈ Sch v_out ∧ ord 2 ∈ Sch v_out := fun j hj hvoS hav4 => by
        have hkj_ge3 : 3 ≤ key (ord j) := by
          rw [hkey_def (ord j)]
          have hno3 : ¬ ((A_of (ord j) ∩ (D2 \ A_last)).filter fun v => avail v (ord j) = 3).Nonempty := fun ⟨v, hv⟩ => by
            have hveq : v = v_out := mem_singleton.mp (hD2_nA_eq ▸ (mem_inter.mp (mem_filter.mp hv).1).2)
            have := (mem_filter.mp hv).2; rw [hveq] at this; omega
          have hpos4 : 1 ≤ ((A_of (ord j) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord j)).card :=
            card_pos.mpr ⟨v_out, mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v_out, hvoS⟩, hD2_nA_eq.symm ▸ mem_singleton_self v_out⟩, hav4⟩⟩
          change 3 ≤ (if s ∈ A_of (ord j) ∧ d3 s ≠ 1 then 100 else 0) +
            10 * ((A_of (ord j) ∩ D1).filter fun v => 5 ≤ avail v (ord j)).card +
            4 * ((A_of (ord j) ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v (ord j)).card +
            (if ((A_of (ord j) ∩ (D2 \ A_last)).filter fun v => avail v (ord j) = 3).Nonempty then 0 else 2) +
            ((A_of (ord j) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord j)).card
          rw [if_neg hno3]; omega
        have hk2_eq3 : key (ord 2) = 3 := by
          have hle := hord_key j 2 (Fin.le_def.mpr (by omega)) (by change load (ord j) = load (ord 2); rw [hload_le_t j (Fin.le_def.mpr (by omega)), hld2])
          have h3 := hkey_hi_le3 2 (by decide); omega
        rw [hkey_def (ord 2)] at hk2_eq3
        have hvo2_pos : 1 ≤ ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card := by
          change (if s ∈ A_of (ord 2) ∧ d3 s ≠ 1 then 100 else 0) +
            10 * ((A_of (ord 2) ∩ D1).filter fun v => 5 ≤ avail v (ord 2)).card +
            4 * ((A_of (ord 2) ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card +
            (if ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => avail v (ord 2) = 3).Nonempty then 0 else 2) +
            ((A_of (ord 2) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord 2)).card = 3 at hk2_eq3
          split_ifs at hk2_eq3 <;> omega
        obtain ⟨v, hv⟩ := card_pos.mp hvo2_pos
        have hveq : v = v_out := mem_singleton.mp (hD2_nA_eq ▸ (mem_inter.mp (mem_filter.mp hv).1).2)
        have hvo2 : ord 2 ∈ Sch v_out := hveq ▸ (mem_filter.mp (mem_inter.mp (mem_filter.mp hv).1).1).2
        obtain ⟨h0, h1⟩ := hA2_vo_both hvo2
        exact ⟨h0, h1, hvo2⟩
      exact fano_out6_h1_hi2_H1_D12 Vout Out hVout_c hOut6 hlin_Out ht_ge2 d3 hd_Out_eq h s w1 v_out
        hhV (hact_sub_Vout hs_act) (hD1_V w1 hw1D1) hhs hhw1 hsw1 hdh4 (hD1_d s hsD1) (hD1_d w1 hw1D1)
        D2 hD2_eq_sdiff hD2_d hvoD2 hw1_adj_h tOf htOf_Out htOf_inj S6 hS6_tOf N3 hN3_mem avail
        (fun v hv => havail_ge v (hact_eq_ins.symm ▸ hv)) forbid hmem_tOf_forb (hforb_d1 s hsD1) hforb_d2_hit Sch
        (by rw [hSch_c s, hrem_def s, if_pos hs_act, if_pos rfl, if_pos hs_A, hD1_d s hsD1])
        (by rw [hSch_c w1, hrem_def w1, if_pos (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hw1D1)), if_neg hsw1.symm,
            if_pos (hD01_A w1 (hD1_V w1 hw1D1) (by rw [hD1_d w1 hw1D1])), hD1_d w1 hw1D1])
        (by rw [hSch_c v_out, hrem_def v_out, if_pos hvo_act, if_neg (fun h' : v_out = s => hvo_nA (h' ▸ hs_A)), if_neg hvo_nA, hD2_d v_out hvoD2])
        (fun v hv => by
          have hv2A : v ∈ D2 ∩ A_last := hD2A_eq.symm ▸ hv
          have hvne : v ≠ s := fun h' => Finset.disjoint_left.mp hact_part.2.2 (mem_union_right _ (h' ▸ hsD1)) (mem_inter.mp hv2A).1
          rw [hSch_c v, hrem_def v, if_pos (hact_part.1 ▸ mem_union_right _ (mem_inter.mp hv2A).1), if_neg hvne, if_pos (mem_inter.mp hv2A).2, hD2_d v (mem_inter.mp hv2A).1])
        (fun v hv => by rw [hSch_c v, hrem_def v, if_neg (fun h' => hv (hact_eq_ins ▸ h'))])
        hSch_disj hcut ord hld0 hld1 hld2 hld345.1 (hord_load 3 4 (by decide)) (hord_load 4 5 (by decide))
        (fun v hv hv2 => by have := (hA2_props v (mem_filter.mpr ⟨mem_univ v, hv2⟩)).1 (hD1_eq.symm ▸ hv); exact ⟨this.2.1, this.2.2⟩)
        (fun v hv hv2 => ((hA2_props v (mem_filter.mpr ⟨mem_univ v, hv2⟩)).2.1 (hD2A_eq.symm ▸ hv)).2.2)
        hA2_vo_both hhi_no5_d1 hhi_no4_d2A hhi_vo4_all3



set_option maxHeartbeats 1200000 in
/-- Close Fano K7 with |Out| = 6 when |H| >= 1, d3 <= 4 on Vout, and |D0| <= 1. -/
lemma close_of_fano_out6_Hge1 (L : Finset (Finset (Fin 13)))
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
    (hs6_card : (Finset.univ.filter fun c : Fin 7 => (S c).card = 6).card = 6)
    (hH_pos : ((Finset.univ \ K7.biUnion id).filter fun v =>
      3 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card).Nonempty)
    (hn0_le1 : ((Finset.univ \ K7.biUnion id).filter fun v =>
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 0).card ≤ 1) :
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
  have hVout_c : Vout.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hVF_c]
  have hVF_d3 : ∀ v ∈ VF, 3 ≤ d3 v := fun v hv => by
    have hsub : K7.filter (fun b => v ∈ b) ⊆ L3.filter fun b => v ∈ b :=
      filter_subset_filter _ hK7_sub
    have := card_le_card hsub; rw [hVF_deg3 v hv] at this; exact this
  -- Handle act = empty immediately!
  by_cases hact_empty : act = ∅
  · refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov id Function.injective_id
      0 (fun _ => ∅) (fun v => ?_) (fun _ _ => 0) (fun _ _ hx => absurd hx (notMem_empty _)) (fun _ _ => by simp)
    have hdv3 : 3 ≤ d3 v := by
      by_cases hvF : v ∈ VF
      · exact hVF_d3 v hvF
      · have hvV : v ∈ Vout := mem_sdiff.mpr ⟨mem_univ v, hvF⟩
        by_contra hlt; push Not at hlt
        have : v ∈ act := mem_filter.mpr ⟨hvV, by omega⟩
        rw [hact_empty] at this; exact notMem_empty v this
    change (Finset.univ.filter fun _ : Fin 7 => False).card = if d3 v ≤ 2 then _ else 0
    rw [if_neg (by omega)]; simp
  have hact_ne : act.Nonempty := nonempty_iff_ne_empty.mpr hact_empty
  have hbij := fano_s6_bij_out L hlin hb3 K7 hK7_sub hpair_cov c3 hc3 S hS_cov hS_card hS_3 hS_6 (by rw [hs6_card, hOut6])
  have hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1 := fun t₁ h1 t₂ h2 hne =>
    hlin t₁ (mem_filter.mp (mem_sdiff.mp h1).1).1 t₂ (mem_filter.mp (mem_sdiff.mp h2).1).1 hne
  have ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card := fun t ht =>
    (fano_out_inter_le1 L hlin hb3 K7 hK7_sub hpair_cov t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2).2
  have ht_le3 : ∀ t ∈ Out, t.card = 3 := fun t ht => by
    have h1 := (mem_filter.mp (mem_sdiff.mp ht).1).2
    have h2 := hb3 t (mem_filter.mp (mem_sdiff.mp ht).1).1; omega
  have hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u := fun u hu => by
    congr 1; ext t; simp only [mem_filter, Out, mem_sdiff]
    exact ⟨fun ⟨⟨htL3, _⟩, hut⟩ => ⟨htL3, hut⟩,
           fun ⟨htL3, hut⟩ => ⟨⟨htL3, fun htK => (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨t, htK, hut⟩)⟩, hut⟩⟩
  have hsum_sub : ∀ H' ⊆ Vout, ∑ v ∈ H', d3 v ≤ 6 + H'.card * (H'.card - 1) / 2 := fun H' hH' => by
    have h1 := fano_sum_deg_subset_le L hlin hb3 K7 hK7_sub H' hH'
    change ∑ v ∈ H', d3 v ≤ Out.card + H'.card * (H'.card - 1) / 2 at h1; change Out.card = 6 at hOut6; omega
  have hK7_card : K7.card = 7 := by
    have hsum1 : ∑ a ∈ K7, a.card = 3 * K7.card := by
      calc _ = ∑ _a ∈ K7, 3 := sum_congr rfl fun a ha => by
            have h1 := (mem_filter.mp (hK7_sub ha)).2; have h2 := hb3 a (mem_filter.mp (hK7_sub ha)).1; omega
        _ = 3 * K7.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsum2 : ∑ a ∈ K7, a.card = ∑ v ∈ VF, (K7.filter fun b => v ∈ b).card := by
      calc _ = ∑ a ∈ K7, ∑ v ∈ VF, if v ∈ a then 1 else 0 := sum_congr rfl fun a ha => by
            rw [← card_filter]; congr 1; ext v; simp only [mem_filter, iff_and_self]; exact fun hv => mem_biUnion.mpr ⟨a, ha, hv⟩
        _ = ∑ v ∈ VF, ∑ a ∈ K7, if v ∈ a then 1 else 0 := sum_comm
        _ = ∑ v ∈ VF, (K7.filter fun b => v ∈ b).card := sum_congr rfl fun v _ => by rw [← card_filter]
    have hsum3 : ∑ v ∈ VF, (K7.filter fun b => v ∈ b).card = 21 := by
      calc _ = ∑ _v ∈ VF, 3 := sum_congr rfl hVF_deg3
        _ = 21 := by rw [sum_const, smul_eq_mul, hVF_c]
    omega
  have hsum_Vout_ge12 : 12 ≤ ∑ v ∈ Vout, d3 v := by
    have h1 := fano_sum_deg_Vout_ge L hlin hb3 K7 hK7_sub hpair_cov
    change 2 * Out.card ≤ ∑ v ∈ Vout, d3 v at h1; change Out.card = 6 at hOut6; omega
  -- Extract c_sz3 and bijection col6 : Fin 6 -> s6!
  have hs3_c1 : (Finset.univ \ s6).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ s6), card_univ, Fintype.card_fin]; exact congrArg (7 - ·) hs6_card
  obtain ⟨c_sz3, hc_sz3_eq⟩ := card_eq_one.mp hs3_c1
  have hc_sz3_ns6 : c_sz3 ∉ s6 := (mem_sdiff.mp (hc_sz3_eq ▸ mem_singleton_self c_sz3)).2
  have hc_sz3_c3 : (S c_sz3).card = 3 := (hS_card c_sz3).resolve_right fun h6 => hc_sz3_ns6 (mem_filter.mpr ⟨mem_univ _, h6⟩)
  have hs6_eq_er : s6 = Finset.univ.erase c_sz3 := by
    ext c; simp only [mem_erase, mem_univ, and_true]; constructor
    · intro hc h'; exact hc_sz3_ns6 (h' ▸ hc)
    · intro hne; by_contra hns; exact hne (mem_singleton.mp (hc_sz3_eq ▸ mem_sdiff.mpr ⟨mem_univ c, hns⟩))
  let col6 : Fin 6 → Fin 7 := c_sz3.succAbove
  have hcol6_inj : Function.Injective col6 := Fin.succAbove_right_injective
  have hcol6_mem : ∀ i : Fin 6, col6 i ∈ s6 := fun i =>
    hs6_eq_er.symm ▸ mem_erase.mpr ⟨Fin.succAbove_ne c_sz3 i, mem_univ _⟩
  have hcol6_img : Finset.univ.image col6 = s6 := eq_of_subset_of_card_le
    (fun c hc => by rcases mem_image.mp hc with ⟨i, _, rfl⟩; exact hcol6_mem i)
    (by rw [card_image_of_injective _ hcol6_inj, card_univ, Fintype.card_fin]; exact le_of_eq (show s6.card = 6 from hs6_card))
  let S6 : Fin 6 → Finset (Fin 13) := fun i => S (col6 i)
  have hS6_c6 : ∀ i : Fin 6, (S6 i).card = 6 := fun i => (mem_filter.mp (hcol6_mem i)).2
  have htOf_ex : ∀ i : Fin 6, ∃ t ∈ Out, t ⊆ S6 i ∧ S6 i ∩ Vout = t ∩ Vout := fun i => by
    obtain ⟨t, htOut, hdiff, _⟩ := hS_6 (col6 i) (hS6_c6 i)
    have ht_in_S : t ⊆ S6 i := by
      have hc_eq : col6 i = c3 ⟨t, (mem_sdiff.mp htOut).1⟩ := hbij.2 (col6 i) (hS6_c6 i) t htOut hdiff
      dsimp only [S6]; rw [hc_eq]; exact hS_cov ⟨t, (mem_sdiff.mp htOut).1⟩
    have hinter : S6 i ∩ Vout = t ∩ Vout := by
      ext z; simp only [Vout, mem_inter, mem_sdiff, mem_univ, true_and]
      have h1 : z ∈ S6 i \ VF ↔ z ∈ t \ VF := by rw [hdiff]
      simp only [mem_sdiff] at h1; exact h1
    exact ⟨t, htOut, ht_in_S, hinter⟩
  let tOf : Fin 6 → Finset (Fin 13) := fun i => (htOf_ex i).choose
  have htOf_Out : ∀ i : Fin 6, tOf i ∈ Out := fun i => (htOf_ex i).choose_spec.1
  have hS6_tOf : ∀ i : Fin 6, tOf i ⊆ S6 i := fun i => (htOf_ex i).choose_spec.2.1
  have hS6_Vout : ∀ i : Fin 6, S6 i ∩ Vout = tOf i ∩ Vout := fun i => (htOf_ex i).choose_spec.2.2
  have htOf_inj : Function.Injective tOf := fun i j heq => by
    have hdiff_of : ∀ k : Fin 6, S (col6 k) \ VF = tOf k \ VF := fun k => by
      ext z; have hk := Finset.ext_iff.mp (hS6_Vout k) z
      simp only [S6, Vout, mem_inter, mem_sdiff, mem_univ, true_and] at hk ⊢; exact hk
    have hci : col6 i = c3 ⟨tOf i, (mem_sdiff.mp (htOf_Out i)).1⟩ := hbij.2 (col6 i) (hS6_c6 i) (tOf i) (htOf_Out i) (hdiff_of i)
    have hcj : col6 j = c3 ⟨tOf j, (mem_sdiff.mp (htOf_Out j)).1⟩ := hbij.2 (col6 j) (hS6_c6 j) (tOf j) (htOf_Out j) (hdiff_of j)
    exact hcol6_inj (hci.trans ((congrArg c3 (Subtype.ext heq)).trans hcj.symm))
  have himg_tOf : Finset.univ.image tOf = Out := eq_of_subset_of_card_le
    (fun x hx => by rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact htOf_Out i)
    (by rw [card_image_of_injective _ htOf_inj, card_univ, Fintype.card_fin]; exact le_of_eq (show Out.card = 6 from hOut6))
  -- Define N3, avail, U2, forbid!
  let N3 : Fin 13 → Finset (Fin 13) := fun v => (Out.filter fun t => v ∈ t).biUnion fun t => t.erase v
  have hN3_mem : ∀ v ∈ Vout, ∀ w : Fin 13, w ∈ N3 v ↔ w ≠ v ∧ ∃ t ∈ Out, v ∈ t ∧ w ∈ t := fun v _ w => by
    simp only [N3, mem_biUnion, mem_filter, mem_erase]
    exact ⟨fun ⟨t, ⟨htO, hvt⟩, hne, hwt⟩ => ⟨hne, t, htO, hvt, hwt⟩,
           fun ⟨hne, t, htO, hvt, hwt⟩ => ⟨t, ⟨htO, hvt⟩, hne, hwt⟩⟩
  let avail : Fin 13 → Fin 6 → ℕ := fun v i => ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S6 i)).card
  have havail_eq : ∀ v ∈ Vout, ∀ i : Fin 6, v ∉ tOf i →
      avail v i + 6 = 12 - 2 * d3 v + (N3 v ∩ S6 i).card := fun v hv i hvnt => by
    have hvnS : v ∉ S6 i := fun hvS => hvnt (mem_inter.mp (hS6_Vout i ▸ mem_inter.mpr ⟨hvS, hv⟩)).1
    have h1 := avail_exact_n4_zero L hsize hlin hcov hb3 (S6 i) v hvnS
    dsimp only at h1; rw [hS6_c6 i] at h1
    have hN3_eq : (L3.filter fun x => v ∈ x).biUnion (fun x => x.erase v) = N3 v := by
      congr 1; ext t; simp only [mem_filter, Out, mem_sdiff]
      exact ⟨fun ⟨htL3, hvt⟩ => ⟨⟨htL3, fun htK => (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨t, htK, hvt⟩)⟩, hvt⟩,
             fun ⟨⟨htL3, _⟩, hvt⟩ => ⟨htL3, hvt⟩⟩
    change avail v i + 6 = 12 - 2 * d3 v + ((L3.filter fun x => v ∈ x).biUnion (fun x => x.erase v) ∩ S6 i).card at h1
    rw [hN3_eq] at h1; exact h1
  have havail_ge : ∀ v ∈ act, ∀ i : Fin 6, v ∉ tOf i → 6 - 2 * d3 v + (N3 v ∩ S6 i).card ≤ avail v i := fun v hv i hvnt => by
    have h1 := havail_eq v (mem_filter.mp hv).1 i hvnt
    have hd2 : d3 v ≤ 2 := (mem_filter.mp hv).2; omega
  let U2 := D2.filter fun v => (Finset.univ.filter fun i : Fin 6 => v ∉ tOf i ∧ (N3 v ∩ S6 i).Nonempty).card = 2
  have hU2_sub : U2 ⊆ D2 := filter_subset _ _
  have hg2_bij : ∀ v ∈ D2, (Finset.univ.filter fun i : Fin 6 => v ∉ tOf i ∧ (N3 v ∩ S6 i).Nonempty).card =
      (s6.filter fun c => v ∉ S c ∧ 3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card).card := fun v hv => by
    have hvV := (mem_filter.mp hv).1; have hdv2 := (mem_filter.mp hv).2
    have himg : (Finset.univ.filter fun i : Fin 6 => v ∉ tOf i ∧ (N3 v ∩ S6 i).Nonempty).image col6 =
        s6.filter fun c => v ∉ S c ∧ 3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card := by
      ext c; simp only [mem_image, mem_filter, mem_univ, true_and]; constructor
      · rintro ⟨i, ⟨hvnt, hhit⟩, rfl⟩
        have hvnS : v ∉ S6 i := fun hvS => hvnt (mem_inter.mp (hS6_Vout i ▸ mem_inter.mpr ⟨hvS, hvV⟩)).1
        have h1 := havail_eq v hvV i hvnt; have hpos := card_pos.mpr hhit; rw [hdv2] at h1
        exact ⟨hcol6_mem i, hvnS, by change 3 ≤ avail v i; omega⟩
      · rintro ⟨hcs6, hvnS, h3⟩
        obtain ⟨i, _, rfl⟩ := mem_image.mp (hcol6_img.symm ▸ hcs6)
        have hvnt : v ∉ tOf i := fun hvt => hvnS (hS6_tOf i hvt)
        have h1 := havail_eq v hvV i hvnt; rw [hdv2] at h1
        have hpos : 0 < (N3 v ∩ S6 i).card := by change 3 ≤ avail v i at h3; omega
        exact ⟨i, ⟨hvnt, card_pos.mp hpos⟩, rfl⟩
    rw [← himg, card_image_of_injective _ hcol6_inj]
  have hU2_iff : ∀ v ∈ D2, v ∈ U2 ↔
      (s6.filter fun c => v ∉ S c ∧ 3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card).card = 2 := fun v hv => by
    simp only [U2, mem_filter, hv, true_and, hg2_bij v hv]
  have hu2_all : ∀ u ∈ U2,
      (∀ t ∈ Out, u ∈ t → (t ∩ Vout).card = 2) ∧
      (∀ h ∈ Vout, (∃ b ∈ Out, u ∈ b ∧ h ∈ b) → (Out.filter fun t => h ∈ t).card ≤ 3) ∧
      (∀ h ∈ Vout, (∃ b ∈ Out, u ∈ b ∧ h ∈ b) → (Out.filter fun t => h ∈ t).card = 3 →
        ∀ z ∈ Vout, z ≠ u → z ≠ h → (∃ b ∈ Out, u ∈ b ∧ z ∈ b) → ∀ t ∈ Out, z ∈ t → u ∉ t → h ∈ t) := fun u hu => by
    have huD2 := hU2_sub hu; have huV := (mem_filter.mp huD2).1; have hud2 := (mem_filter.mp huD2).2
    have hp := fano_out6_u2_props L hsize hlin hcov hb3 K7 hK7_sub hVF_c hpair_cov hOut6 c3 hc3 S hS_cov hS_card hS_3 hS_6 hs6_card u huV hud2 ((hU2_iff u huD2).mp hu)
    exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩
  -- Define forbid!
  let forbid : Fin 13 → Finset (Fin 6) := fun v =>
    if v ∈ D2 then Finset.univ.filter fun i : Fin 6 => v ∈ tOf i ∨ ¬ (N3 v ∩ S6 i).Nonempty
    else if v ∈ Vout then Finset.univ.filter fun i : Fin 6 => v ∈ tOf i
    else ∅
  have hmem_tOf_forb : ∀ v ∈ Vout, ∀ i : Fin 6, v ∈ tOf i → i ∈ forbid v := fun v hv i hvt => by
    dsimp only [forbid]; by_cases hv2 : v ∈ D2
    · rw [if_pos hv2]; exact mem_filter.mpr ⟨mem_univ i, Or.inl hvt⟩
    · rw [if_neg hv2, if_pos hv]; exact mem_filter.mpr ⟨mem_univ i, hvt⟩
  have hforb_card_nD2 : ∀ v ∈ Vout, v ∉ D2 → (forbid v).card = d3 v := fun v hv hnv2 => by
    dsimp only [forbid]; rw [if_neg hnv2, if_pos hv]
    have himg : (Finset.univ.filter fun i : Fin 6 => v ∈ tOf i).image tOf = Out.filter fun t => v ∈ t := by
      ext t; simp only [mem_image, mem_filter, mem_univ, true_and]; constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨htOf_Out i, hi⟩
      · rintro ⟨htO, hvt⟩; obtain ⟨i, _, rfl⟩ := mem_image.mp (himg_tOf.symm ▸ htO); exact ⟨i, hvt, rfl⟩
    rw [← card_image_of_injective _ htOf_inj, himg, hd_Out_eq v hv]
  have hforb_d0 : ∀ v ∈ D0, (forbid v).card = 0 := fun v hv => by
    have hvV := (mem_filter.mp hv).1; have hd0 := (mem_filter.mp hv).2
    rw [hforb_card_nD2 v hvV (fun h2 => by have := (mem_filter.mp h2).2; omega), hd0]
  have hforb_d1 : ∀ v ∈ D1, (forbid v).card = 1 := fun v hv => by
    have hvV := (mem_filter.mp hv).1; have hd1 := (mem_filter.mp hv).2
    rw [hforb_card_nD2 v hvV (fun h2 => by have := (mem_filter.mp h2).2; omega), hd1]
  have hforb_d2_hit : ∀ v ∈ D2, ∀ i : Fin 6, v ∉ tOf i → (N3 v ∩ S6 i).Nonempty → i ∉ forbid v := fun v hv i hvnt hhit hf => by
    dsimp only [forbid] at hf; rw [if_pos hv] at hf
    rcases (mem_filter.mp hf).2 with h1 | h2; exact hvnt h1; exact h2 hhit
  have hforb_d2_miss : ∀ v ∈ D2, ∀ i : Fin 6, i ∉ forbid v → v ∉ tOf i ∧ (N3 v ∩ S6 i).Nonempty := fun v hv i hnf => by
    by_contra hnot; apply hnf; dsimp only [forbid]; rw [if_pos hv]
    refine mem_filter.mpr ⟨mem_univ i, ?_⟩
    by_cases h1 : v ∈ tOf i; exact Or.inl h1; exact Or.inr fun h2 => hnot ⟨h1, h2⟩
  have hforb_d2_le4 : ∀ v ∈ D2, (forbid v).card ≤ 4 := fun v hv => by
    have hvV := (mem_filter.mp hv).1; have hdv2 := (mem_filter.mp hv).2
    have hg2 := fano_g2_ge2_of_out6 L hsize hlin hcov hb3 K7 hK7_sub hK7_card hVF_c hVF_deg3 hpair_cov hOut6 c3 hc3 S hS_cov hS_card hS_3 hS_6 hs6_card v hvV hdv2
    rw [← hg2_bij v hv] at hg2
    have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6))) (fun i => v ∉ tOf i ∧ (N3 v ∩ S6 i).Nonempty)
    have heq : Finset.univ.filter (fun i : Fin 6 => ¬ (v ∉ tOf i ∧ (N3 v ∩ S6 i).Nonempty)) = forbid v := by
      ext i; dsimp only [forbid]; rw [if_pos hv]; simp only [mem_filter, mem_univ, true_and]; tauto
    rw [heq, card_univ, Fintype.card_fin] at hsp; omega
  have hforb_d2_nU2 : ∀ v ∈ D2, v ∉ U2 → (forbid v).card ≤ 3 := fun v hv hnu => by
    have hvV := (mem_filter.mp hv).1; have hdv2 := (mem_filter.mp hv).2
    have hg2 := fano_g2_ge2_of_out6 L hsize hlin hcov hb3 K7 hK7_sub hK7_card hVF_c hVF_deg3 hpair_cov hOut6 c3 hc3 S hS_cov hS_card hS_3 hS_6 hs6_card v hvV hdv2
    rw [← hg2_bij v hv] at hg2
    have hne2 : (Finset.univ.filter fun i : Fin 6 => v ∉ tOf i ∧ (N3 v ∩ S6 i).Nonempty).card ≠ 2 := fun h2 => hnu (mem_filter.mpr ⟨hv, h2⟩)
    have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6))) (fun i => v ∉ tOf i ∧ (N3 v ∩ S6 i).Nonempty)
    have heq : Finset.univ.filter (fun i : Fin 6 => ¬ (v ∉ tOf i ∧ (N3 v ∩ S6 i).Nonempty)) = forbid v := by
      ext i; dsimp only [forbid]; rw [if_pos hv]; simp only [mem_filter, mem_univ, true_and]; tauto
    rw [heq, card_univ, Fintype.card_fin] at hsp; omega
  -- Define Urg = D0 ∪ D1 ∪ U2 (card <= 4 by fano_sz6_urgent_le4)!
  let Urg := D0 ∪ D1 ∪ U2
  have hUrg_sub : Urg ⊆ act := fun v hv => by
    rcases mem_union.mp hv with h01 | hu2
    · rcases mem_union.mp h01 with h0 | h1
      · exact mem_filter.mpr ⟨(mem_filter.mp h0).1, by have := (mem_filter.mp h0).2; omega⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp h1).1, by have := (mem_filter.mp h1).2; omega⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp (hU2_sub hu2)).1, by have := (mem_filter.mp (hU2_sub hu2)).2; omega⟩
  have hUrg_le4 : Urg.card ≤ 4 := by
    have h1 := fano_sz6_urgent_le4 L hsize hlin hcov hb3 K7 hK7_sub hVF_c hpair_cov hOut6 hd4 c3 hc3 S hS_cov hS_card hS_3 hS_6 hs6_card hH_pos
    have hEq : Urg = Vout.filter fun v => d3 v ≤ 1 ∨ (d3 v = 2 ∧
        (s6.filter fun c => v ∉ S c ∧ 3 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card).card = 2) := by
      ext v; simp only [Urg, D0, D1, mem_union, mem_filter]; constructor
      · rintro ((⟨hv, h0⟩ | ⟨hv, h1'⟩) | hu2)
        · exact ⟨hv, Or.inl (by omega)⟩
        · exact ⟨hv, Or.inl (by omega)⟩
        · have hvD2 := hU2_sub hu2
          exact ⟨(mem_filter.mp hvD2).1, Or.inr ⟨(mem_filter.mp hvD2).2, (hU2_iff v hvD2).mp hu2⟩⟩
      · rintro ⟨hv, hle1 | ⟨hd2, hg2⟩⟩
        · have : d3 v = 0 ∨ d3 v = 1 := by omega
          rcases this with h0 | h1'; exact Or.inl (Or.inl ⟨hv, h0⟩); exact Or.inl (Or.inr ⟨hv, h1'⟩)
        · exact Or.inr ((hU2_iff v (mem_filter.mpr ⟨hv, hd2⟩)).mpr hg2)
    rw [hEq]; exact h1
  -- Pick s ∈ act minimizing d3 s, with hs_nonadj AND s ∈ Urg whenever Urg.Nonempty!
  have hs_ex : ∃ s ∈ act, (∀ v ∈ act, d3 s ≤ d3 v) ∧
      (H.card = 1 → D0.card = 0 → D1.card = 2 → ∀ h ∈ H, ∀ w ∈ D1, w ≠ s → ∃ t ∈ Out, h ∈ t ∧ w ∈ t) ∧
      (Urg.Nonempty → s ∈ Urg) := by
    by_cases hD0 : D0.Nonempty
    · obtain ⟨s, hs0⟩ := hD0
      refine ⟨s, hUrg_sub (mem_union_left _ (mem_union_left _ hs0)), fun v _ => by rw [(mem_filter.mp hs0).2]; exact Nat.zero_le _,
        fun _ h0 _ _ _ _ _ => absurd (card_pos.mpr ⟨s, hs0⟩) (by omega), fun _ => mem_union_left _ (mem_union_left _ hs0)⟩
    · rw [not_nonempty_iff_eq_empty] at hD0
      by_cases hD1 : D1.Nonempty
      · by_cases hsp : H.card = 1 ∧ D1.card = 2
        · obtain ⟨h, hh_eq⟩ := card_eq_one.mp hsp.1
          have hhH : h ∈ H := hh_eq ▸ mem_singleton_self h
          have hhV : h ∈ Vout := (mem_filter.mp hhH).1
          by_cases hna : ∃ u ∈ D1, ∀ t ∈ Out, ¬ (h ∈ t ∧ u ∈ t)
          · obtain ⟨s, hs1, hs_nh⟩ := hna
            refine ⟨s, hUrg_sub (mem_union_left _ (mem_union_right _ hs1)), fun v hv => ?_, ?_, fun _ => mem_union_left _ (mem_union_right _ hs1)⟩
            · rw [(mem_filter.mp hs1).2]
              by_contra hlt; push Not at hlt
              have hv0 : v ∈ D0 := mem_filter.mpr ⟨(mem_filter.mp hv).1, by omega⟩
              rw [hD0] at hv0; exact notMem_empty v hv0
            · intro _ _ _ h' hh' w hw1 hws
              have hh'eq : h' = h := mem_singleton.mp (hh_eq ▸ hh'); rw [hh'eq]
              -- Since |H|=1, |D0|=0, |D1|=2 -> |D2|=3, d3 h = 4, sum d3 = 12 -> all edges size 2 -> h has 4 neighbors in Vout.erase h (size 5),
              -- and s is NOT adjacent to h -> EVERY v ∈ (Vout.erase h).erase s (including w) IS adjacent to h!
              have hact5 : act.card = 5 := by
                have hdj : Disjoint H act := Finset.disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                have hun : H ∪ act = Vout := by
                  ext v; simp only [H, act, mem_union, mem_filter]; constructor
                  · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
                  · intro hv; by_cases h3 : 3 ≤ d3 v; exact Or.inl ⟨hv, h3⟩; exact Or.inr ⟨hv, by omega⟩
                have := card_union_of_disjoint hdj; rw [hun, hVout_c, hsp.1] at this; omega
              have hD2_3 : D2.card = 3 := by
                have hdj : Disjoint D1 D2 := Finset.disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                have hun : D1 ∪ D2 = act := by
                  ext v; simp only [D1, D2, act, mem_union, mem_filter]; constructor
                  · rintro (⟨hv, h1⟩ | ⟨hv, h2⟩) <;> exact ⟨hv, by omega⟩
                  · rintro ⟨hv, hle⟩; have hne0 : d3 v ≠ 0 := fun h0 => by have : v ∈ D0 := mem_filter.mpr ⟨hv, h0⟩; rw [hD0] at this; exact notMem_empty v this
                    have : d3 v = 1 ∨ d3 v = 2 := by omega
                    rcases this with h1 | h2; exact Or.inl ⟨hv, h1⟩; exact Or.inr ⟨hv, h2⟩
                have := card_union_of_disjoint hdj; rw [hun, hact5, hsp.2] at this; omega
              have hdh4 : d3 h = 4 := by
                have hle4 : d3 h ≤ 4 := hd4 h hhV
                have hsp' := sum_sdiff (singleton_subset_iff.mpr hhV) (f := d3)
                have her_eq : Vout \ {h} = D1 ∪ D2 := by
                  ext v; simp only [D1, D2, mem_sdiff, mem_singleton, mem_union, mem_filter]; constructor
                  · rintro ⟨hv, hvh⟩
                    have hne3 : ¬ 3 ≤ d3 v := fun h3 => hvh (mem_singleton.mp (hh_eq ▸ (mem_filter.mpr ⟨hv, h3⟩ : v ∈ H)))
                    have hne0 : d3 v ≠ 0 := fun h0 => by have : v ∈ D0 := mem_filter.mpr ⟨hv, h0⟩; rw [hD0] at this; exact notMem_empty v this
                    have : d3 v = 1 ∨ d3 v = 2 := by omega
                    rcases this with h1 | h2; exact Or.inl ⟨hv, h1⟩; exact Or.inr ⟨hv, h2⟩
                  · rintro (⟨hv, h1⟩ | ⟨hv, h2⟩) <;> refine ⟨hv, fun h' => by have := (mem_filter.mp hhH).2; rw [← h'] at this; omega⟩
                have hdj : Disjoint D1 D2 := Finset.disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                rw [her_eq, sum_union hdj, sum_singleton] at hsp'
                have h1 : ∑ v ∈ D1, d3 v = 2 := by
                  calc _ = ∑ _v ∈ D1, 1 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
                    _ = 2 := by rw [sum_const, smul_eq_mul, hsp.2]
                have h2 : ∑ v ∈ D2, d3 v = 6 := by
                  calc _ = ∑ _v ∈ D2, 2 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
                    _ = 6 := by rw [sum_const, smul_eq_mul, hD2_3]
                omega
              have hsum12 : ∑ v ∈ Vout, d3 v = 12 := by
                have hsp' := sum_sdiff (singleton_subset_iff.mpr hhV) (f := d3)
                have her_eq : Vout \ {h} = D1 ∪ D2 := by
                  ext v; simp only [D1, D2, mem_sdiff, mem_singleton, mem_union, mem_filter]; constructor
                  · rintro ⟨hv, hvh⟩
                    have hne3 : ¬ 3 ≤ d3 v := fun h3 => hvh (mem_singleton.mp (hh_eq ▸ (mem_filter.mpr ⟨hv, h3⟩ : v ∈ H)))
                    have hne0 : d3 v ≠ 0 := fun h0 => by have : v ∈ D0 := mem_filter.mpr ⟨hv, h0⟩; rw [hD0] at this; exact notMem_empty v this
                    have : d3 v = 1 ∨ d3 v = 2 := by omega
                    rcases this with h1 | h2; exact Or.inl ⟨hv, h1⟩; exact Or.inr ⟨hv, h2⟩
                  · rintro (⟨hv, h1⟩ | ⟨hv, h2⟩) <;> refine ⟨hv, fun h' => by have := (mem_filter.mp hhH).2; rw [← h'] at this; omega⟩
                have hdj : Disjoint D1 D2 := Finset.disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                rw [her_eq, sum_union hdj, sum_singleton] at hsp'
                have h1 : ∑ v ∈ D1, d3 v = 2 := by
                  calc _ = ∑ _v ∈ D1, 1 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
                    _ = 2 := by rw [sum_const, smul_eq_mul, hsp.2]
                have h2 : ∑ v ∈ D2, d3 v = 6 := by
                  calc _ = ∑ _v ∈ D2, 2 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
                    _ = 6 := by rw [sum_const, smul_eq_mul, hD2_3]
                omega
              have ht_eq2 : ∀ t ∈ Out, (t ∩ Vout).card = 2 := by
                have hsumO : ∑ t ∈ Out, (t ∩ Vout).card = 12 := by
                  calc _ = ∑ t ∈ Out, ∑ v ∈ Vout, if v ∈ t then 1 else 0 := sum_congr rfl fun t _ => by
                        rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
                    _ = ∑ v ∈ Vout, ∑ t ∈ Out, if v ∈ t then 1 else 0 := sum_comm
                    _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
                    _ = 12 := hsum12
                intro t ht; by_contra hne
                have hge3 : 3 ≤ (t ∩ Vout).card := by have := ht_ge2 t ht; omega
                have hsp' := add_sum_erase Out (fun e => (e ∩ Vout).card) ht
                have hrest : 10 ≤ ∑ e ∈ Out.erase t, (e ∩ Vout).card := by
                  calc 10 = ∑ _e ∈ Out.erase t, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem ht, hOut6]
                    _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase he)
                omega
              let Oh := Out.filter fun t => h ∈ t
              have hdisj : ∀ e1 ∈ Oh, ∀ e2 ∈ Oh, e1 ≠ e2 → Disjoint ((e1 ∩ Vout).erase h) ((e2 ∩ Vout).erase h) :=
                fun e1 h1 e2 h2 hne => Finset.disjoint_left.mpr fun v hv1 hv2 => by
                  have hsub : ({h, v} : Finset (Fin 13)) ⊆ e1 ∩ e2 :=
                    insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
                      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hv1).2).1, (mem_inter.mp (mem_erase.mp hv2).2).1⟩))
                  have := (card_le_card hsub).trans (hlin_Out e1 (mem_filter.mp h1).1 e2 (mem_filter.mp h2).1 hne)
                  rw [card_pair (mem_erase.mp hv1).1.symm] at this; omega
              have hun_sub : Oh.biUnion (fun e => (e ∩ Vout).erase h) ⊆ (Vout.erase h).erase s :=
                biUnion_subset.mpr fun e he v hv =>
                  mem_erase.mpr ⟨fun h' => hs_nh e (mem_filter.mp he).1 ⟨(mem_filter.mp he).2, h' ▸ (mem_inter.mp (mem_erase.mp hv).2).1⟩,
                    mem_erase.mpr ⟨(mem_erase.mp hv).1, (mem_inter.mp (mem_erase.mp hv).2).2⟩⟩
              have hun_eq : Oh.biUnion (fun e => (e ∩ Vout).erase h) = (Vout.erase h).erase s := eq_of_subset_of_card_le hun_sub (by
                rw [card_biUnion hdisj, card_erase_of_mem (mem_erase.mpr ⟨fun h' => by have := (mem_filter.mp hs1).2; rw [h'] at this; omega, (mem_filter.mp hs1).1⟩),
                  card_erase_of_mem hhV, hVout_c]
                have : ∑ e ∈ Oh, ((e ∩ Vout).erase h).card = 4 := by
                  calc _ = ∑ _e ∈ Oh, 1 := sum_congr rfl fun e he => by rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp he).2, hhV⟩), ht_eq2 e (mem_filter.mp he).1]
                    _ = 4 := by rw [sum_const, smul_eq_mul, hd_Out_eq h hhV, hdh4, mul_one]
                omega)
              have hw_mem : w ∈ Oh.biUnion (fun e => (e ∩ Vout).erase h) := hun_eq.symm ▸ mem_erase.mpr ⟨hws,
                mem_erase.mpr ⟨fun h' => by have := (mem_filter.mp hw1).2; rw [h'] at this; omega, (mem_filter.mp hw1).1⟩⟩
              obtain ⟨e, he, hwe⟩ := mem_biUnion.mp hw_mem
              exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, (mem_inter.mp (mem_erase.mp hwe).2).1⟩
          · push Not at hna
            obtain ⟨s, hs1⟩ := hD1
            refine ⟨s, hUrg_sub (mem_union_left _ (mem_union_right _ hs1)), fun v hv => ?_, ?_, fun _ => mem_union_left _ (mem_union_right _ hs1)⟩
            · rw [(mem_filter.mp hs1).2]
              by_contra hlt; push Not at hlt
              have hv0 : v ∈ D0 := mem_filter.mpr ⟨(mem_filter.mp hv).1, by omega⟩
              rw [hD0] at hv0; exact notMem_empty v hv0
            · intro _ _ _ h' hh' w hw1 _
              have hh'eq : h' = h := mem_singleton.mp (hh_eq ▸ hh'); rw [hh'eq]; exact hna w hw1
        · obtain ⟨s, hs1⟩ := hD1
          refine ⟨s, hUrg_sub (mem_union_left _ (mem_union_right _ hs1)), fun v hv => ?_, fun h1 _ h2 => absurd ⟨h1, h2⟩ hsp,
            fun _ => mem_union_left _ (mem_union_right _ hs1)⟩
          rw [(mem_filter.mp hs1).2]
          by_contra hlt; push Not at hlt
          have hv0 : v ∈ D0 := mem_filter.mpr ⟨(mem_filter.mp hv).1, by omega⟩
          rw [hD0] at hv0; exact notMem_empty v hv0
      · rw [not_nonempty_iff_eq_empty] at hD1
        have hact_d2 : ∀ v ∈ act, d3 v = 2 := fun v hv => by
          have hle := (mem_filter.mp hv).2
          have hne0 : d3 v ≠ 0 := fun h0 => by have : v ∈ D0 := mem_filter.mpr ⟨(mem_filter.mp hv).1, h0⟩; rw [hD0] at this; exact notMem_empty v this
          have hne1 : d3 v ≠ 1 := fun h1 => by have : v ∈ D1 := mem_filter.mpr ⟨(mem_filter.mp hv).1, h1⟩; rw [hD1] at this; exact notMem_empty v this
          omega
        by_cases hU2 : U2.Nonempty
        · obtain ⟨s, hsU2⟩ := hU2
          refine ⟨s, hUrg_sub (mem_union_right _ hsU2), fun v hv => by rw [hact_d2 s (hUrg_sub (mem_union_right _ hsU2)), hact_d2 v hv],
            fun _ _ h2 => by rw [hD1, card_empty] at h2; omega, fun _ => mem_union_right _ hsU2⟩
        · rw [not_nonempty_iff_eq_empty] at hU2
          obtain ⟨s, hsact⟩ := hact_ne
          refine ⟨s, hsact, fun v hv => by rw [hact_d2 s hsact, hact_d2 v hv],
            fun _ _ h2 => by rw [hD1, card_empty] at h2; omega,
            fun hU => by exfalso; rw [show Urg = ∅ by simp [Urg, hD0, hD1, hU2]] at hU; exact not_nonempty_empty hU⟩
  obtain ⟨s, hs_act, hs_min, hs_nonadj, hs_Urg⟩ := hs_ex
  -- Build A_last ⊆ act of size min act.card 4 containing insert s Urg!
  have hbase_sub : insert s Urg ⊆ act := insert_subset hs_act hUrg_sub
  have hbase_le : (insert s Urg).card ≤ min act.card 4 := by
    have h1 : (insert s Urg).card ≤ act.card := card_le_card hbase_sub
    have h2 : (insert s Urg).card ≤ 4 := by
      by_cases hU : Urg.Nonempty
      · rw [insert_eq_of_mem (hs_Urg hU)]; exact hUrg_le4
      · rw [not_nonempty_iff_eq_empty] at hU; rw [hU, insert_empty_eq, card_singleton]; decide
    omega
  obtain ⟨Extra, hExtra_sub, hExtra_c⟩ := exists_subset_card_eq (show min act.card 4 - (insert s Urg).card ≤ (act \ insert s Urg).card by
    rw [card_sdiff_of_subset hbase_sub]; omega)
  let A_last := insert s Urg ∪ Extra
  have hA_sub : A_last ⊆ act := union_subset hbase_sub (hExtra_sub.trans sdiff_subset)
  have hA_card : A_last.card = min act.card 4 := by
    have hdj : Disjoint (insert s Urg) Extra := Finset.disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (hExtra_sub h2)).2 h1
    rw [card_union_of_disjoint hdj, hExtra_c]; omega
  have hs_A : s ∈ A_last := mem_union_left _ (mem_insert_self s Urg)
  have hD01_A : ∀ v ∈ Vout, d3 v ≤ 1 → v ∈ A_last := fun v hv hle => by
    apply mem_union_left; apply mem_insert_of_mem; apply mem_union_left
    have : d3 v = 0 ∨ d3 v = 1 := by omega
    rcases this with h0 | h1; exact mem_union_left _ (mem_filter.mpr ⟨hv, h0⟩); exact mem_union_right _ (mem_filter.mpr ⟨hv, h1⟩)
  have hU2_A : ∀ v ∈ U2, v ∈ A_last := fun v hv => mem_union_left _ (mem_insert_of_mem (mem_union_right _ hv))
  -- Define rem and prove feasibility for exists_global_balanced_schedule!
  let rem : Fin 13 → ℕ := fun v =>
    if v ∈ act then (7 - 2 * d3 v - (if v = s then 1 else 0)) - (if v ∈ A_last then 1 else 0) else 0
  have hfeas : ∀ v : Fin 13, rem v + (forbid v).card ≤ 6 := fun v => by
    dsimp only [rem]
    by_cases hva : v ∈ act
    · rw [if_pos hva]
      have hvV := (mem_filter.mp hva).1; have hle2 := (mem_filter.mp hva).2
      have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h0 | h1 | h2
      · have h0m : v ∈ D0 := mem_filter.mpr ⟨hvV, h0⟩
        rw [hforb_d0 v h0m, h0, if_pos (hD01_A v hvV (by omega))]; split_ifs <;> omega
      · have h1m : v ∈ D1 := mem_filter.mpr ⟨hvV, h1⟩
        rw [hforb_d1 v h1m, h1, if_pos (hD01_A v hvV (by omega))]; split_ifs <;> omega
      · have h2m : v ∈ D2 := mem_filter.mpr ⟨hvV, h2⟩
        by_cases hvu : v ∈ U2
        · have hf4 := hforb_d2_le4 v h2m
          rw [h2, if_pos (hU2_A v hvu)]; split_ifs <;> omega
        · have hf3 := hforb_d2_nU2 v h2m hvu
          rw [h2]; split_ifs <;> omega
    · rw [if_neg hva, zero_add]; exact (card_le_univ _).trans (by rw [Fintype.card_fin])
  -- Get balanced schedule Sch and cut property hcut!
  obtain ⟨Sch, _, hSch_c, hSch_disj, _, hcut⟩ := exists_global_balanced_schedule forbid rem hfeas
  -- Prove load <= 3 via fano_out6_h1_load_le3_abs!
  have hload_le3 : ∀ i : Fin 6, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card ≤ 3 :=
    fano_out6_h1_load_le3_abs Vout Out hVout_c hOut6 hlin_Out ht_ge2 d3 hd_Out_eq hd4 hsum_sub hsum_Vout_ge12
      H act D0 D1 D2 U2 rfl rfl rfl rfl rfl hU2_sub hH_pos hn0_le1 tOf htOf_Out htOf_inj
      s hs_act hs_min A_last hA_sub hA_card hs_A hD01_A rem (fun _ => rfl) forbid hmem_tOf_forb hforb_d0
      (fun hs1 => hforb_d1 s hs1) (fun _ v hv => hforb_d1 v hv) hforb_d2_le4 hforb_d2_nU2
      (fun u hu => (hu2_all u hu).1) (fun u hu => (hu2_all u hu).2.1) (fun u hu => (hu2_all u hu).2.2)
      Sch hSch_c hSch_disj hcut
  -- Define key_v3 and sort Fin 6 by decreasing load, then INCREASING key!
  let A_of : Fin 6 → Finset (Fin 13) := fun i => Finset.univ.filter fun v : Fin 13 => i ∈ Sch v
  let load : Fin 6 → ℕ := fun i => (A_of i).card
  let key : Fin 6 → ℕ := fun i =>
    let Ai := A_of i
    (if s ∈ Ai ∧ d3 s ≠ 1 then 100 else 0) +
    10 * ((Ai ∩ D1).filter fun v => 5 ≤ avail v i).card +
    4 * ((Ai ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v i).card +
    (if ((Ai ∩ (D2 \ A_last)).filter fun v => avail v i = 3).Nonempty then 0 else 2) +
    ((Ai ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v i).card
  have hkey_lt999 : ∀ i : Fin 6, key i < 999 := fun i => by
    dsimp only [key]
    have h1 : ((A_of i ∩ D1).filter fun v => 5 ≤ avail v i).card ≤ 3 :=
      (card_le_card (filter_subset _ _)).trans ((card_le_card inter_subset_left).trans (hload_le3 i))
    have h2 : ((A_of i ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v i).card ≤ 3 :=
      (card_le_card (filter_subset _ _)).trans ((card_le_card inter_subset_left).trans (hload_le3 i))
    have h3 : ((A_of i ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v i).card ≤ 3 :=
      (card_le_card (filter_subset _ _)).trans ((card_le_card inter_subset_left).trans (hload_le3 i))
    split_ifs <;> omega
  obtain ⟨ord, hord_anti⟩ := exists_antitone_perm 6 (fun i => 1000 * load i + (999 - key i))
  have hord_load : ∀ i j : Fin 6, i ≤ j → load (ord j) ≤ load (ord i) := fun i j hij => by
    have h1 := hord_anti i j hij
    have hki := hkey_lt999 (ord i); have hkj := hkey_lt999 (ord j); omega
  have hord_key : ∀ i j : Fin 6, i ≤ j → load (ord i) = load (ord j) → key (ord i) ≤ key (ord j) := fun i j hij heq => by
    have h1 := hord_anti i j hij; rw [heq] at h1
    have hki := hkey_lt999 (ord i); have hkj := hkey_lt999 (ord j); omega
  -- Assemble the 7-step schedule for close_of_k7_exact_sched!
  let cols : Fin 7 → Fin 7 := fun t => if h : t.1 < 6 then col6 (ord ⟨t.1, h⟩) else c_sz3
  have hcols_inj : Function.Injective cols := fun a b hab => by
    dsimp only [cols] at hab
    by_cases ha : a.1 < 6 <;> by_cases hb : b.1 < 6
    · rw [dif_pos ha, dif_pos hb] at hab
      have h1 := ord.injective (hcol6_inj hab)
      exact Fin.ext (show a.1 = b.1 from congrArg (fun x : Fin 6 => x.1) h1)
    · rw [dif_pos ha, dif_neg hb] at hab; exact absurd hab (Fin.succAbove_ne c_sz3 _)
    · rw [dif_neg ha, dif_pos hb] at hab; exact absurd hab.symm (Fin.succAbove_ne c_sz3 _)
    · exact Fin.ext (by omega)
  let A : Fin 7 → Finset (Fin 13) := fun t => if h : t.1 < 6 then A_of (ord ⟨t.1, h⟩) else A_last
  let past7 : Fin 13 → Fin 7 → ℕ := fun v t => (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card
  have hpast7_eq : ∀ v : Fin 13, ∀ t : Fin 6,
      past7 v ⟨t.1, by omega⟩ = (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card := fun v t => by
    dsimp only [past7]
    have himg : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ ord t' ∈ Sch v).image (fun j : Fin 6 => (⟨j.1, by omega⟩ : Fin 7)) =
        Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t' := by
      ext j; simp only [mem_image, mem_filter, mem_univ, true_and]; constructor
      · rintro ⟨t', ⟨hlt, hS⟩, rfl⟩
        exact ⟨hlt, by dsimp only [A]; rw [dif_pos t'.2]; exact mem_filter.mpr ⟨mem_univ v, hS⟩⟩
      · rintro ⟨hlt, hvA⟩
        have hj6 : j.1 < 6 := by omega
        refine ⟨⟨j.1, hj6⟩, ⟨hlt, ?_⟩, Fin.ext rfl⟩
        dsimp only [A] at hvA; rw [dif_pos hj6] at hvA; exact (mem_filter.mp hvA).2
    have hinj : Function.Injective (fun j : Fin 6 => (⟨j.1, by omega⟩ : Fin 7)) := fun a b h => Fin.ext (show a.1 = b.1 from congrArg (fun x : Fin 7 => x.1) h)
    rw [← himg, card_image_of_injective _ hinj]
  have hpast7_6 : ∀ v : Fin 13, past7 v 6 = rem v := fun v => by
    dsimp only [past7]
    have himg : (Finset.univ.filter fun t' : Fin 7 => t'.1 < (6 : Fin 7).1 ∧ v ∈ A t').image (fun t' => if h : t'.1 < 6 then ord ⟨t'.1, h⟩ else 0) = Sch v := by
      ext c; simp only [mem_image, mem_filter, mem_univ, true_and]; constructor
      · rintro ⟨t', ⟨hlt, hvA⟩, rfl⟩
        have ht6 : t'.1 < 6 := hlt
        rw [dif_pos ht6]; dsimp only [A] at hvA; rw [dif_pos ht6] at hvA; exact (mem_filter.mp hvA).2
      · intro hc
        refine ⟨⟨(ord.symm c).1, by omega⟩, ⟨(ord.symm c).2, ?_⟩, ?_⟩
        · dsimp only [A]; rw [dif_pos (ord.symm c).2]; exact mem_filter.mpr ⟨mem_univ v, by simpa using hc⟩
        · rw [dif_pos (ord.symm c).2]; simp
    have hinj : Set.InjOn (fun t' : Fin 7 => if h : t'.1 < 6 then ord ⟨t'.1, h⟩ else 0)
        ((Finset.univ.filter fun t' : Fin 7 => t'.1 < (6 : Fin 7).1 ∧ v ∈ A t') : Set (Fin 7)) := fun a ha b hb heq => by
      have ha6 : a.1 < 6 := (mem_filter.mp ha).2.1; have hb6 : b.1 < 6 := (mem_filter.mp hb).2.1
      simp only [dif_pos ha6, dif_pos hb6] at heq
      exact Fin.ext (show a.1 = b.1 from congrArg (fun x : Fin 6 => x.1) (ord.injective heq))
    rw [← card_image_of_injOn hinj, himg, hSch_c v]
  let sc : Fin 7 → Fin 13 → ℕ := fun t v =>
    if h : t.1 < 6 then avail v (ord ⟨t.1, h⟩) - past7 v t
    else 3 + if v = s then 1 else 0
  have hA_sub_act : ∀ c : Fin 6, A_of c ⊆ act := fun c v hv => by
    by_contra hna; have h0 : (Sch v).card = 0 := by rw [hSch_c v]; dsimp only [rem]; rw [if_neg hna]
    have := card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩; omega
  have hpast_le_rem : ∀ v : Fin 13, ∀ t : Fin 6, ord t ∈ Sch v →
      (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card + 1 ≤ rem v := fun v t hvS => by
    have hsub : insert t (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ ord t' ∈ Sch v) ⊆
        Finset.univ.filter fun t' : Fin 6 => ord t' ∈ Sch v :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, hvS⟩) (fun t' ht' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩)
    have hnt : t ∉ Finset.univ.filter (fun t' : Fin 6 => t'.1 < t.1 ∧ ord t' ∈ Sch v) := fun h => by have := (mem_filter.mp h).2.1; omega
    have hbij : (Finset.univ.filter fun t' : Fin 6 => ord t' ∈ Sch v).card = rem v := by
      have himg : (Finset.univ.filter fun t' : Fin 6 => ord t' ∈ Sch v).image ord = Sch v := by
        ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨t', ht', heq⟩ => heq ▸ ht', fun hc => ⟨ord.symm c, by simpa using hc, by simp⟩⟩
      rw [← card_image_of_injective _ ord.injective, himg, hSch_c v]
    have hc := card_le_card hsub; rw [card_insert_of_notMem hnt, hbij] at hc; exact hc
  -- Verify close_of_k7_exact_sched!
  refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj s A
    (fun v => ?_) sc (fun t v hv => ?_) (fun t b => ?_)
  · -- Need count for every v : Fin 13!
    have hsp : (Finset.univ.filter fun t : Fin 7 => v ∈ A t).card =
        (Finset.univ.filter fun t : Fin 7 => t.1 < (6 : Fin 7).1 ∧ v ∈ A t).card + (if v ∈ A_last then 1 else 0) := by
      have h1 : (Finset.univ.filter fun t : Fin 7 => v ∈ A t) =
          (Finset.univ.filter fun t : Fin 7 => t.1 < (6 : Fin 7).1 ∧ v ∈ A t) ∪
          (if v ∈ A_last then {6} else ∅) := by
        ext t; simp only [mem_union, mem_filter, mem_univ, true_and]
        by_cases ht6 : t.1 < 6
        · split_ifs <;> simp [ht6, show t ≠ 6 from fun h => by rw [h] at ht6; simp at ht6]
        · have ht_eq : t = 6 := Fin.ext (by omega); subst ht_eq
          dsimp only [A]; rw [dif_neg (by decide)]; split_ifs with hA <;> simp [hA]
      have hdj : Disjoint (Finset.univ.filter fun t : Fin 7 => t.1 < (6 : Fin 7).1 ∧ v ∈ A t)
          (if v ∈ A_last then ({6} : Finset (Fin 7)) else ∅) := Finset.disjoint_left.mpr fun t h1' h2' => by
        split_ifs at h2'; rw [mem_singleton.mp h2'] at h1'; exact absurd (mem_filter.mp h1').2.1 (by decide)
        exact notMem_empty t h2'
      rw [h1, card_union_of_disjoint hdj]; split_ifs <;> simp
    rw [hsp]; change past7 v 6 + (if v ∈ A_last then 1 else 0) = if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = s then 1 else 0) else 0
    rw [hpast7_6 v]; dsimp only [rem]
    by_cases hva : v ∈ act
    · have hle2 := (mem_filter.mp hva).2
      rw [if_pos hva, if_pos hle2]; split_ifs <;> omega
    · have hgt2 : ¬ d3 v ≤ 2 := fun hle2 => by
        by_cases hvF : v ∈ VF
        · have := hVF_d3 v hvF; omega
        · exact hva (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvF⟩, hle2⟩)
      rw [if_neg hva, if_neg hgt2, if_neg (fun hA => hva (hA_sub hA))]
  · -- Score lower bound: sc t v + past7 v t <= avail(v, cols t)!
    by_cases ht6 : t.1 < 6
    · dsimp only [sc, cols, A] at hv ⊢; simp only [dif_pos ht6] at hv ⊢
      have hvS : ord ⟨t.1, ht6⟩ ∈ Sch v := (mem_filter.mp hv).2
      have hvact := hA_sub_act (ord ⟨t.1, ht6⟩) hv
      have hvnt : v ∉ tOf (ord ⟨t.1, ht6⟩) := fun hvt =>
        Finset.disjoint_left.mp (hSch_disj v) hvS (hmem_tOf_forb v (mem_filter.mp hvact).1 (ord ⟨t.1, ht6⟩) hvt)
      have hav := havail_ge v hvact (ord ⟨t.1, ht6⟩) hvnt
      have hp := hpast_le_rem v ⟨t.1, ht6⟩ hvS
      have hp_eq : past7 v t = (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card :=
        hpast7_eq v ⟨t.1, ht6⟩
      have hge1 : 1 ≤ avail v (ord ⟨t.1, ht6⟩) - (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card := by
        have hle2 := (mem_filter.mp hvact).2
        have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
        rcases this with h0 | h1 | h2
        · dsimp only [rem] at hp; rw [if_pos hvact, h0, if_pos (hD01_A v (mem_filter.mp hvact).1 (by omega))] at hp; rw [h0] at hav; split_ifs at hp <;> omega
        · dsimp only [rem] at hp; rw [if_pos hvact, h1, if_pos (hD01_A v (mem_filter.mp hvact).1 (by omega))] at hp; rw [h1] at hav; split_ifs at hp <;> omega
        · have h2m : v ∈ D2 := mem_filter.mpr ⟨(mem_filter.mp hvact).1, h2⟩
          have hhit := card_pos.mpr (hforb_d2_miss v h2m (ord ⟨t.1, ht6⟩) (Finset.disjoint_left.mp (hSch_disj v) hvS)).2
          dsimp only [rem] at hp; rw [if_pos hvact, h2] at hp; rw [h2] at hav; split_ifs at hp <;> omega
      change avail v (ord ⟨t.1, ht6⟩) - past7 v t + past7 v t ≤ avail v (ord ⟨t.1, ht6⟩)
      rw [hp_eq]; omega
    · have ht_eq : t = 6 := Fin.ext (by omega); subst ht_eq
      dsimp only [sc, cols, A] at hv ⊢; rw [dif_neg (by decide)] at hv ⊢
      have hvact : v ∈ act := hA_sub hv
      have hvV : v ∈ Vout := (mem_filter.mp hvact).1
      have hvnS : v ∉ S c_sz3 := fun hS => (mem_sdiff.mp hvV).2 (hS_3 c_sz3 hc_sz3_c3 hS)
      have hav := avail_exact_n4_zero L hsize hlin hcov hb3 (S c_sz3) v hvnS
      dsimp only at hav
      change ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c_sz3)).card + (S c_sz3).card =
        (12 - 2 * d3 v) + _ at hav
      rw [hc_sz3_c3] at hav
      have hrem_v : past7 v 6 = (7 - 2 * d3 v - (if v = s then 1 else 0)) - 1 := by
        rw [hpast7_6 v]; dsimp only [rem]; rw [if_pos hvact, if_pos hv]
      have hle2 := (mem_filter.mp hvact).2
      change 3 + (if v = s then 1 else 0) + past7 v 6 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c_sz3)).card
      rw [hrem_v]; split_ifs <;> omega
  · -- Hall count condition at every step t : Fin 7 and threshold b : ℕ!
    by_cases ht6 : t.1 < 6
    · let t6 : Fin 6 := ⟨t.1, ht6⟩
      have hAt_eq : A t = A_of (ord t6) := by dsimp only [A]; rw [dif_pos ht6]
      have hsc_eq : ∀ v, sc t v = avail v (ord t6) - (Finset.univ.filter fun t' : Fin 6 => t'.1 < t6.1 ∧ ord t' ∈ Sch v).card := fun v => by
        dsimp only [sc]; rw [dif_pos ht6]; congr 1; exact hpast7_eq v t6
      have hle3 : (A t).card ≤ 3 := by rw [hAt_eq]; exact hload_le3 (ord t6)
      by_cases hb0 : b = 0
      · subst hb0
        have hemp : ((A t).filter fun v => sc t v ≤ 0) = ∅ := by
          rw [filter_eq_empty_iff]; intro v hv h0
          rw [hAt_eq] at hv; rw [hsc_eq v] at h0
          have hvS := (mem_filter.mp hv).2; have hvact := hA_sub_act (ord t6) hv
          have hvnt : v ∉ tOf (ord t6) := fun hvt =>
            Finset.disjoint_left.mp (hSch_disj v) hvS (hmem_tOf_forb v (mem_filter.mp hvact).1 (ord t6) hvt)
          have hav := havail_ge v hvact (ord t6) hvnt
          have hp := hpast_le_rem v t6 hvS
          have hle2 := (mem_filter.mp hvact).2
          have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
          rcases this with hd0 | hd1 | hd2
          · dsimp only [rem] at hp; rw [if_pos hvact, hd0, if_pos (hD01_A v (mem_filter.mp hvact).1 (by omega))] at hp; rw [hd0] at hav; split_ifs at hp <;> omega
          · dsimp only [rem] at hp; rw [if_pos hvact, hd1, if_pos (hD01_A v (mem_filter.mp hvact).1 (by omega))] at hp; rw [hd1] at hav; split_ifs at hp <;> omega
          · have h2m : v ∈ D2 := mem_filter.mpr ⟨(mem_filter.mp hvact).1, hd2⟩
            have hhit := card_pos.mpr (hforb_d2_miss v h2m (ord t6) (Finset.disjoint_left.mp (hSch_disj v) hvS)).2
            dsimp only [rem] at hp; rw [if_pos hvact, hd2] at hp; rw [hd2] at hav; split_ifs at hp <;> omega
        rw [hemp, card_empty]
      · by_cases hb1 : b = 1
        · subst hb1
          by_cases ht3 : 3 ≤ t6.1
          · have h1 := fano_out6_h1_b1_tge3 Vout Out hVout_c hOut6 hlin_Out ht_ge2 d3 hd_Out_eq hd4 hsum_sub hsum_Vout_ge12
              H act D0 D1 D2 rfl rfl rfl rfl rfl hH_pos hn0_le1 tOf htOf_Out htOf_inj S6 hS6_tOf N3 hN3_mem
              avail havail_ge s hs_act hs_min hs_nonadj A_last hA_sub hA_card hs_A hD01_A rem (fun _ => rfl)
              forbid hmem_tOf_forb hforb_d1 hforb_d2_hit hforb_d2_miss Sch hSch_c hSch_disj hload_le3 hcut
              key (fun _ => rfl) ord hord_load hord_key t6 ht3
            have hfilt_eq : ((A t).filter fun v => sc t v ≤ 1) =
                (Finset.univ.filter fun v : Fin 13 => ord t6 ∈ Sch v).filter fun v =>
                  avail v (ord t6) - (Finset.univ.filter fun t' : Fin 6 => t'.1 < t6.1 ∧ ord t' ∈ Sch v).card ≤ 1 := by
              rw [hAt_eq]; ext v; dsimp only [A_of]; simp only [mem_filter, hsc_eq]
            rw [hfilt_eq]; exact h1
          · -- t6 < 3: every v ∈ A t with score <= 1 must have past = 2 and avail = 3, so v ∈ D2 \ A_last (size <= 1)!
            have hsub : ((A t).filter fun v => sc t v ≤ 1) ⊆ D2 \ A_last := fun v hv => by
              have hvAt := (mem_filter.mp hv).1; have hsc1 := (mem_filter.mp hv).2
              rw [hAt_eq] at hvAt; rw [hsc_eq v] at hsc1
              have hvS := (mem_filter.mp hvAt).2; have hvact := hA_sub_act (ord t6) hvAt
              have hvnt : v ∉ tOf (ord t6) := fun hvt =>
                Finset.disjoint_left.mp (hSch_disj v) hvS (hmem_tOf_forb v (mem_filter.mp hvact).1 (ord t6) hvt)
              have hav := havail_ge v hvact (ord t6) hvnt
              have hp_le2 : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t6.1 ∧ ord t' ∈ Sch v).card ≤ 2 := by
                have hsub2 : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t6.1 ∧ ord t' ∈ Sch v) ⊆ {0, 1} := fun t' ht' => by
                  have hlt := (mem_filter.mp ht').2.1; fin_cases t' <;> simp at hlt ⊢ <;> omega
                exact (card_le_card hsub2).trans (by decide)
              have hp_rem := hpast_le_rem v t6 hvS
              have hle2 := (mem_filter.mp hvact).2
              have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
              rcases this with hd0 | hd1 | hd2
              · rw [hd0] at hav; omega
              · rw [hd1] at hav; omega
              · have h2m : v ∈ D2 := mem_filter.mpr ⟨(mem_filter.mp hvact).1, hd2⟩
                have hhit := card_pos.mpr (hforb_d2_miss v h2m (ord t6) (Finset.disjoint_left.mp (hSch_disj v) hvS)).2
                rw [hd2] at hav
                refine mem_sdiff.mpr ⟨h2m, fun hvA => ?_⟩
                dsimp only [rem] at hp_rem; rw [if_pos hvact, if_pos hvA, hd2] at hp_rem; split_ifs at hp_rem <;> omega
            have hD2_nA_le1 : (D2 \ A_last).card ≤ 1 := by
              have hsub' : D2 \ A_last ⊆ act \ A_last := sdiff_subset_sdiff (fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, by have := (mem_filter.mp hv).2; omega⟩) Subset.rfl
              have hH1 : 1 ≤ H.card := card_pos.mpr hH_pos
              have hact_le5 : act.card ≤ 5 := by
                have hdj : Disjoint H act := Finset.disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                have hun : H ∪ act = Vout := by
                  ext v; simp only [H, act, mem_union, mem_filter]; constructor
                  · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
                  · intro hv; by_cases h3 : 3 ≤ d3 v; exact Or.inl ⟨hv, h3⟩; exact Or.inr ⟨hv, by omega⟩
                have := card_union_of_disjoint hdj; rw [hun, hVout_c] at this; omega
              exact (card_le_card hsub').trans (by rw [card_sdiff_of_subset hA_sub, hA_card]; omega)
            exact (card_le_card hsub).trans hD2_nA_le1
        · by_cases hb2 : b = 2
          · subst hb2
            by_cases hld3 : load (ord t6) = 3
            · -- Need at least one v ∈ A t with score >= 3 (so |{score <= 2}| <= 2)!
              suffices hex : ∃ v ∈ A_of (ord t6),
                  3 ≤ avail v (ord t6) - (Finset.univ.filter fun t' : Fin 6 => t'.1 < t6.1 ∧ ord t' ∈ Sch v).card by
                obtain ⟨vhi, hvhiA, hvhi3⟩ := hex
                have hsub : ((A t).filter fun v => sc t v ≤ 2) ⊆ (A_of (ord t6)).erase vhi := fun v hv => by
                  have hvA := hAt_eq ▸ (mem_filter.mp hv).1
                  refine mem_erase.mpr ⟨fun heq => by have hle := (mem_filter.mp hv).2; rw [heq, hsc_eq vhi] at hle; omega, hvA⟩
                exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvhiA]; change load (ord t6) - 1 ≤ 2; omega)
              by_cases ht0 : t6.1 = 0
              · obtain ⟨v, hv⟩ := card_pos.mp (by change 0 < load (ord t6); omega : 0 < (A_of (ord t6)).card)
                refine ⟨v, hv, ?_⟩
                have hp0 : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t6.1 ∧ ord t' ∈ Sch v).card = 0 := by
                  rw [card_eq_zero, filter_eq_empty_iff]; intro t' _ h'; omega
                rw [hp0, Nat.sub_zero]
                have hvS := (mem_filter.mp hv).2; have hvact := hA_sub_act (ord t6) hv
                have hvnt : v ∉ tOf (ord t6) := fun hvt =>
                  Finset.disjoint_left.mp (hSch_disj v) hvS (hmem_tOf_forb v (mem_filter.mp hvact).1 (ord t6) hvt)
                have hav := havail_ge v hvact (ord t6) hvnt
                have hle2 := (mem_filter.mp hvact).2
                have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
                rcases this with hd0 | hd1 | hd2
                · rw [hd0] at hav; omega
                · rw [hd1] at hav; omega
                · have h2m : v ∈ D2 := mem_filter.mpr ⟨(mem_filter.mp hvact).1, hd2⟩
                  have hhit := card_pos.mpr (hforb_d2_miss v h2m (ord t6) (Finset.disjoint_left.mp (hSch_disj v) hvS)).2
                  rw [hd2] at hav; omega
              · by_cases ht1 : t6.1 = 1
                · -- t6 = 1 with load (ord 1) = 3: if all 3 have score <= 2 -> A 0 = A 1 = U ⊆ D2, avail = 3 on both -> fano_out6_h1_t1_contra!
                  have ht1_eq : t6 = 1 := Fin.ext ht1; rw [ht1_eq] at hld3 ⊢
                  by_contra hno; push Not at hno
                  have hld0 : load (ord 0) = 3 := by
                    have h1 := hord_load 0 1 (by decide); have h2 := hload_le3 (ord 0); change load (ord 0) ≤ 3 at h2; omega
                  have hU_props : ∀ v ∈ A_of (ord 1), v ∈ D2 ∧ avail v (ord 1) = 3 ∧ ord 0 ∈ Sch v := fun v hv => by
                    have hlt3 := hno v hv
                    have hvS := (mem_filter.mp hv).2; have hvact := hA_sub_act (ord 1) hv
                    have hvnt : v ∉ tOf (ord 1) := fun hvt =>
                      Finset.disjoint_left.mp (hSch_disj v) hvS (hmem_tOf_forb v (mem_filter.mp hvact).1 (ord 1) hvt)
                    have hav := havail_ge v hvact (ord 1) hvnt
                    have hp_eq : (Finset.univ.filter fun t' : Fin 6 => t'.1 < (1 : Fin 6).1 ∧ ord t' ∈ Sch v).card =
                        if ord 0 ∈ Sch v then 1 else 0 := by
                      have hf : (Finset.univ.filter fun t' : Fin 6 => t'.1 < (1 : Fin 6).1 ∧ ord t' ∈ Sch v) =
                          if ord 0 ∈ Sch v then {0} else ∅ := by
                        ext t'; split_ifs with h0
                        · simp only [mem_filter, mem_univ, true_and, mem_singleton]; constructor
                          · rintro ⟨hlt, _⟩; exact Fin.ext (by omega)
                          · rintro rfl; exact ⟨by decide, h0⟩
                        · simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
                          intro hlt hS; exact h0 ((show t' = 0 from Fin.ext (by omega)) ▸ hS)
                      rw [hf]; split_ifs <;> simp
                    rw [hp_eq] at hlt3
                    have hle2 := (mem_filter.mp hvact).2
                    have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
                    rcases this with hd0 | hd1 | hd2
                    · rw [hd0] at hav; split_ifs at hlt3 <;> omega
                    · rw [hd1] at hav; split_ifs at hlt3 <;> omega
                    · have h2m : v ∈ D2 := mem_filter.mpr ⟨(mem_filter.mp hvact).1, hd2⟩
                      have hhit := card_pos.mpr (hforb_d2_miss v h2m (ord 1) (Finset.disjoint_left.mp (hSch_disj v) hvS)).2
                      rw [hd2] at hav
                      by_cases h0 : ord 0 ∈ Sch v
                      · rw [if_pos h0] at hlt3; exact ⟨h2m, by omega, h0⟩
                      · rw [if_neg h0] at hlt3; omega
                  have hA0_eq_A1 : A_of (ord 0) = A_of (ord 1) := (eq_of_subset_of_card_le
                    (fun v hv => mem_filter.mpr ⟨mem_univ v, (hU_props v hv).2.2⟩) (by change load (ord 0) ≤ load (ord 1); omega)).symm
                  have hU_sub_D2 : A_of (ord 1) ⊆ D2 := fun v hv => (hU_props v hv).1
                  -- Since key (ord 0) <= key (ord 1), show ∀ v ∈ A_of (ord 1), avail v (ord 0) = 3!
                  have hk_le : key (ord 0) ≤ key (ord 1) := hord_key 0 1 (by decide) (by rw [hld0, hld3])
                  have hav0_3 : ∀ v ∈ A_of (ord 1), avail v (ord 0) = 3 := fun v hv => by
                    have hv0 : v ∈ A_of (ord 0) := hA0_eq_A1.symm ▸ hv
                    have hvD2 := hU_sub_D2 hv
                    have hge3 : 3 ≤ avail v (ord 0) := by
                      have hvS := (mem_filter.mp hv0).2
                      have hmiss := hforb_d2_miss v hvD2 (ord 0) (Finset.disjoint_left.mp (hSch_disj v) hvS)
                      have hav := havail_ge v (hA_sub_act (ord 0) hv0) (ord 0) hmiss.1
                      have hhit := card_pos.mpr hmiss.2; rw [(mem_filter.mp hvD2).2] at hav; omega
                    by_contra hne3; have hge4 : 4 ≤ avail v (ord 0) := by omega
                    -- Show key (ord 1) < key (ord 0)!
                    have hk1_le2 : key (ord 1) = if (A_of (ord 1) ∩ (D2 \ A_last)).Nonempty then 0 else 2 := by
                      dsimp only [key]
                      have hns1 : s ∉ A_of (ord 1) := fun hs1 => by
                        -- If s ∈ A_of (ord 1) ⊆ D2 then d3 s = 2 -> all of act is D2 -> s ∈ A_last, rem s = 1, contradicting ord 0, ord 1 ∈ Sch s!
                        have hsD2 := hU_sub_D2 hs1
                        have hrem1 : rem s = 1 := by dsimp only [rem]; rw [if_pos hs_act, if_pos rfl, if_pos hs_A, (mem_filter.mp hsD2).2]
                        have hsub : ({ord 0, ord 1} : Finset (Fin 6)) ⊆ Sch s :=
                          insert_subset (hU_props s hs1).2.2 (singleton_subset_iff.mpr (mem_filter.mp hs1).2)
                        have := card_le_card hsub; rw [card_pair (by simp [ord.injective.eq_iff]), hSch_c s, hrem1] at this; omega
                      have hD1_0 : ((A_of (ord 1) ∩ D1).filter fun u => 5 ≤ avail u (ord 1)).card = 0 := by
                        rw [card_eq_zero, filter_eq_empty_iff]; intro u hu _
                        have h1 := (mem_filter.mp (mem_inter.mp hu).2).2
                        have h2 := (mem_filter.mp (hU_sub_D2 (mem_inter.mp hu).1)).2; omega
                      have hD2A_0 : ((A_of (ord 1) ∩ (D2 ∩ A_last)).filter fun u => 4 ≤ avail u (ord 1)).card = 0 := by
                        rw [card_eq_zero, filter_eq_empty_iff]; intro u hu h4
                        have := (hU_props u (mem_inter.mp hu).1).2.1; omega
                      have hvo4_0 : ((A_of (ord 1) ∩ (D2 \ A_last)).filter fun u => 4 ≤ avail u (ord 1)).card = 0 := by
                        rw [card_eq_zero, filter_eq_empty_iff]; intro u hu h4
                        have := (hU_props u (mem_inter.mp hu).1).2.1; omega
                      have hvo3_iff : ((A_of (ord 1) ∩ (D2 \ A_last)).filter fun u => avail u (ord 1) = 3).Nonempty ↔
                          (A_of (ord 1) ∩ (D2 \ A_last)).Nonempty :=
                        ⟨fun ⟨u, hu⟩ => ⟨u, (mem_filter.mp hu).1⟩,
                         fun ⟨u, hu⟩ => ⟨u, mem_filter.mpr ⟨hu, (hU_props u (mem_inter.mp hu).1).2.1⟩⟩⟩
                      rw [if_neg (fun h => hns1 h.1), hD1_0, hD2A_0, hvo4_0]; simp [hvo3_iff]
                    by_cases hvA : v ∈ A_last
                    · have h4 : 4 ≤ key (ord 0) := by
                        dsimp only [key]
                        have hpos : 1 ≤ ((A_of (ord 0) ∩ (D2 ∩ A_last)).filter fun u => 4 ≤ avail u (ord 0)).card :=
                          card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_inter.mpr ⟨hv0, mem_inter.mpr ⟨hvD2, hvA⟩⟩, hge4⟩⟩
                        omega
                      split_ifs at hk1_le2 <;> omega
                    · -- v ∈ D2 \ A_last (unique since |D2 \ A_last| <= 1)! So key (ord 1) = 0, while key (ord 0) >= 2!
                      have hvo_c1 : (D2 \ A_last).card ≤ 1 := by
                        have hsub' : D2 \ A_last ⊆ act \ A_last := sdiff_subset_sdiff (fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1, by have := (mem_filter.mp hu).2; omega⟩) Subset.rfl
                        have hH1 : 1 ≤ H.card := card_pos.mpr hH_pos
                        have hact_le5 : act.card ≤ 5 := by
                          have hdj : Disjoint H act := Finset.disjoint_left.mpr fun u h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                          have hun : H ∪ act = Vout := by
                            ext u; simp only [H, act, mem_union, mem_filter]; constructor
                            · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
                            · intro hu; by_cases h3 : 3 ≤ d3 u; exact Or.inl ⟨hu, h3⟩; exact Or.inr ⟨hu, by omega⟩
                          have := card_union_of_disjoint hdj; rw [hun, hVout_c] at this; omega
                        exact (card_le_card hsub').trans (by rw [card_sdiff_of_subset hA_sub, hA_card]; omega)
                      have hne1 : (A_of (ord 1) ∩ (D2 \ A_last)).Nonempty := ⟨v, mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨hvD2, hvA⟩⟩⟩
                      rw [if_pos hne1] at hk1_le2
                      have hno3 : ¬ ((A_of (ord 0) ∩ (D2 \ A_last)).filter fun u => avail u (ord 0) = 3).Nonempty := fun ⟨u, hu⟩ => by
                        have hueq : u = v := card_le_one.mp hvo_c1 u (mem_inter.mp (mem_filter.mp hu).1).2 v (mem_sdiff.mpr ⟨hvD2, hvA⟩)
                        have := (mem_filter.mp hu).2; rw [hueq] at this; omega
                      have h2 : 2 ≤ key (ord 0) := by dsimp only [key]; rw [if_neg hno3]; omega
                      omega
                  exact fano_out6_h1_t1_contra Vout Out hVout_c hOut6 hlin_Out ht_ge2 ht_le3 d3 hd_Out_eq hd4 hsum_sub hsum_Vout_ge12
                    H act D0 D1 D2 rfl rfl rfl rfl rfl hH_pos hn0_le1 tOf htOf_Out htOf_inj S6 hS6_tOf hS6_Vout N3 hN3_mem
                    avail havail_ge s hs_act hs_min A_last hA_sub hA_card hs_A hD01_A rem (fun _ => rfl)
                    forbid hmem_tOf_forb (fun hs1 => hforb_d1 s hs1) hforb_d2_hit hforb_d2_miss Sch hSch_c hSch_disj hload_le3 hcut
                    (ord 0) (ord 1) (by simp [ord.injective.eq_iff]) (A_of (ord 1)) hld3 hU_sub_D2 hA0_eq_A1 rfl hav0_3
                    (fun v hv => (hU_props v hv).2.1)
                · -- t6 >= 2 with load (ord t6) = 3 -> proved by fano_out6_h1_hi_t23!
                  exact fano_out6_h1_hi_t23 Vout Out hVout_c hOut6 hlin_Out ht_ge2 d3 hd_Out_eq hd4 hsum_sub hsum_Vout_ge12
                    H act D0 D1 D2 rfl rfl rfl rfl rfl hH_pos hn0_le1 tOf htOf_Out htOf_inj S6 hS6_tOf N3 hN3_mem
                    avail havail_ge s hs_act hs_min hs_nonadj A_last hA_sub hA_card hs_A hD01_A rem (fun _ => rfl)
                    forbid hmem_tOf_forb hforb_d1 hforb_d2_hit hforb_d2_miss Sch hSch_c hSch_disj hload_le3 hcut
                    key (fun _ => rfl) ord hord_load hord_key t6 (by omega) hld3
            · -- load (ord t6) <= 2 -> |A t| <= 2!
              have hle2 : (A t).card ≤ 2 := by rw [hAt_eq]; change load (ord t6) ≤ 2; have := hload_le3 (ord t6); change load (ord t6) ≤ 3 at this; omega
              exact (card_le_card (filter_subset _ _)).trans hle2
          · -- b >= 3 -> |A t| <= 3 <= b!
            exact (card_le_card (filter_subset _ _)).trans (hle3.trans (by omega))
    · -- t = 6 (c_sz3): A 6 = A_last (card <= 4), sc 6 v = 3 + (if v = s then 1 else 0), s ∈ A_last!
      have ht_eq : t = 6 := Fin.ext (by omega); subst ht_eq
      have hA6 : A 6 = A_last := by dsimp only [A]; rw [dif_neg (by decide)]
      have hsc6 : ∀ v, sc 6 v = 3 + if v = s then 1 else 0 := fun v => by dsimp only [sc]; rw [dif_neg (by decide)]
      rw [hA6]
      by_cases hb2 : b ≤ 2
      · have hemp : (A_last.filter fun v => sc 6 v ≤ b) = ∅ := by
          rw [filter_eq_empty_iff]; intro v _ hle; rw [hsc6 v] at hle; omega
        rw [hemp, card_empty]; exact Nat.zero_le _
      · by_cases hb3' : b = 3
        · subst hb3'
          have hsub : (A_last.filter fun v => sc 6 v ≤ 3) ⊆ A_last.erase s := fun v hv =>
            mem_erase.mpr ⟨fun heq => by have hle := (mem_filter.mp hv).2; rw [heq, hsc6 s, if_pos rfl] at hle; omega, (mem_filter.mp hv).1⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem hs_A, hA_card]; omega)
        · exact (card_le_card (filter_subset _ _)).trans (by rw [hA_card]; omega)



end E19H23Fano

open Finset E19BatchAEngine E19H1Infra E19H1Closers1 E19H23Fano
open scoped Classical

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro L L3 hsize hlin hcov hb3 hMcore hge12 hle13 hd5 K7 hK7_sub hK7_card hK7_cliq hOut6 hd4 hHc hn0_le1
  obtain ⟨hVF_c, hVF_deg3, hpair_cov⟩ :=
    fano_structure_of_clique7 L hsize hlin hb3 hd5 K7 hK7_sub hK7_card hK7_cliq
  obtain ⟨c3, S, hc3, hS_cov, hS_card, hS_3, hS_6, hs6_card, _hv_cnt⟩ :=
    fano_hall7_coloring L hsize hlin hb3 hge12 hle13 hd5 K7 hK7_sub hK7_card hK7_cliq
  have hs6_6 : (Finset.univ.filter fun c : Fin 7 => (S c).card = 6).card = 6 := by
    rw [hs6_card]; exact hOut6
  exact close_of_fano_out6_Hge1 L hsize hlin hcov hb3 hMcore K7 hK7_sub hVF_c hVF_deg3 hpair_cov
    hOut6 hd4 c3 hc3 S hS_cov hS_card hS_3 hS_6 hs6_6 (card_pos.mp (by dsimp only [L3] at hHc; omega)) hn0_le1
