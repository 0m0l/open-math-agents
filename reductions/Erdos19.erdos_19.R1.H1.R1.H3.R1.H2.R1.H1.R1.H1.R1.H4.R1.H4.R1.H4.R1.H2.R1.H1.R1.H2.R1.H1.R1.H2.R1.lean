import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1` (Fano K7 |Out|=6 H>=1 load/t1/score engine + |H|=1 vs |H|>=2 split)
-/

namespace E19H23Fano

open Finset E19BatchAEngine E19H1Infra E19H1Closers1
open scoped Classical

/-- Pure Out-graph contradiction for the |B| = 4 tight case in fano_out6_h1_load_le3. -/
private lemma fano_out6_load_B4_contra
    (Vout : Finset (Fin 13)) (Out : Finset (Finset (Fin 13)))
    (hOut6 : Out.card = 6)
    (hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1)
    (ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card)
    (d3 : Fin 13 → ℕ)
    (hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u)
    (h s : Fin 13) (hhV : h ∈ Vout) (hhs : h ≠ s)
    (hdh_ge3 : 3 ≤ d3 h) (hdh_le4 : d3 h ≤ 4)
    (B U2 : Finset (Fin 13)) (hB4 : B.card = 4)
    (hB_sub_Vout : B ⊆ Vout) (hVB_eq : Vout \ B = {h, s})
    (hs_nB : s ∉ B) (hB_d2 : ∀ v ∈ B, d3 v = 2)
    (hU2_B_ge3 : 3 ≤ (B ∩ U2).card)
    (hu2_1 : ∀ u ∈ B ∩ U2, ∀ t ∈ Out, u ∈ t → (t ∩ Vout).card = 2)
    (hu2_3 : ∀ u ∈ B ∩ U2, (∃ b ∈ Out, u ∈ b ∧ h ∈ b) → (Out.filter fun t => h ∈ t).card ≤ 3)
    (hu2_4 : ∀ u ∈ B ∩ U2, (∃ b ∈ Out, u ∈ b ∧ h ∈ b) → (Out.filter fun t => h ∈ t).card = 3 →
      ∀ z ∈ Vout, z ≠ u → z ≠ h → (∃ b ∈ Out, u ∈ b ∧ z ∈ b) → ∀ t ∈ Out, z ∈ t → u ∉ t → h ∈ t)
    (t0 : Finset (Fin 13)) (ht0Out : t0 ∈ Out) (ht0_V : t0 ∩ Vout = {h, s}) :
    False := by
  have hh_t0 : h ∈ t0 := (mem_inter.mp (ht0_V.symm ▸ mem_insert_self h {s})).1
  have hs_t0 : s ∈ t0 := (mem_inter.mp (ht0_V.symm ▸ mem_insert_of_mem (mem_singleton_self s))).1
  have hB_nh : ∀ x ∈ B, x ≠ h := fun x hx heq => by have := hB_d2 x hx; rw [heq] at this; omega
  have hdh_cases : d3 h = 4 ∨ d3 h = 3 := by omega
  rcases hdh_cases with hdh4 | hdh3
  · let Oh_er := (Out.filter fun t => h ∈ t).erase t0
    have hOh_c3 : Oh_er.card = 3 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨ht0Out, hh_t0⟩), hd_Out_eq h hhV, hdh4]
    have hex_B : ∀ t ∈ Oh_er, ∃ x ∈ B, x ∈ t := by
      intro t ht
      have htne : t ≠ t0 := (mem_erase.mp ht).1
      have htOut : t ∈ Out := (mem_filter.mp (mem_erase.mp ht).2).1
      have hht : h ∈ t := (mem_filter.mp (mem_erase.mp ht).2).2
      have hsnt : s ∉ t := fun hst => by
        have hlin' := hlin_Out t htOut t0 ht0Out htne
        have hsub : ({h, s} : Finset _) ⊆ t ∩ t0 :=
          insert_subset (mem_inter.mpr ⟨hht, hh_t0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hst, hs_t0⟩))
        have := card_le_card hsub; rw [card_pair hhs] at this; omega
      have h1 : 1 ≤ ((t ∩ Vout).erase h).card := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨hht, hhV⟩)]; have := ht_ge2 t htOut; omega
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < ((t ∩ Vout).erase h).card)
      have hxh : x ≠ h := (mem_erase.mp hx).1
      have hxt : x ∈ t := (mem_inter.mp (mem_erase.mp hx).2).1
      have hxV : x ∈ Vout := (mem_inter.mp (mem_erase.mp hx).2).2
      have hxs : x ≠ s := fun heq => hsnt (heq ▸ hxt)
      have hxB : x ∈ B := by
        by_contra hnx
        have hm : x ∈ ({h, s} : Finset _) := hVB_eq ▸ mem_sdiff.mpr ⟨hxV, hnx⟩
        rcases mem_insert.mp hm with h1' | h1'; exact hxh h1'; exact hxs (mem_singleton.mp h1')
      exact ⟨x, hxB, hxt⟩
    let f : Finset (Fin 13) → Fin 13 := fun t => if ht : t ∈ Oh_er then (hex_B t ht).choose else h
    have hsub_nU2 : Oh_er.image f ⊆ B \ U2 := by
      intro x hx; obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
      simp only [f, dif_pos ht]
      have hxB := (hex_B t ht).choose_spec.1; have hxt := (hex_B t ht).choose_spec.2
      refine mem_sdiff.mpr ⟨hxB, fun hxU2 => ?_⟩
      have hle3 := hu2_3 _ (mem_inter.mpr ⟨hxB, hxU2⟩) ⟨t, (mem_filter.mp (mem_erase.mp ht).2).1, hxt, (mem_filter.mp (mem_erase.mp ht).2).2⟩
      rw [hd_Out_eq h hhV, hdh4] at hle3; omega
    have hinj : Set.InjOn f (Oh_er : Set (Finset (Fin 13))) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1 : t₁ ∈ Oh_er := ht₁; have h2 : t₂ ∈ Oh_er := ht₂
      simp only [f, dif_pos h1, dif_pos h2] at heq
      set x := (hex_B t₁ h1).choose
      have hxh : x ≠ h := hB_nh x (hex_B t₁ h1).choose_spec.1
      have hxt1 := (hex_B t₁ h1).choose_spec.2
      have hxt2 : x ∈ t₂ := heq ▸ (hex_B t₂ h2).choose_spec.2
      by_contra hne
      have hlin' := hlin_Out t₁ (mem_filter.mp (mem_erase.mp h1).2).1 t₂ (mem_filter.mp (mem_erase.mp h2).2).1 hne
      have hsub : ({h, x} : Finset _) ⊆ t₁ ∩ t₂ :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_erase.mp h1).2).2, (mem_filter.mp (mem_erase.mp h2).2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxt1, hxt2⟩))
      have hc := card_le_card hsub; rw [card_pair hxh.symm] at hc; omega
    have hge3 : 3 ≤ (B \ U2).card := by
      calc 3 = Oh_er.card := hOh_c3.symm
        _ = (Oh_er.image f).card := (card_image_of_injOn hinj).symm
        _ ≤ (B \ U2).card := card_le_card hsub_nU2
    have hsd := card_sdiff_add_card_inter B U2
    omega
  · let Oh_er := (Out.filter fun t => h ∈ t).erase t0
    have hOh_c2 : Oh_er.card = 2 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨ht0Out, hh_t0⟩), hd_Out_eq h hhV, hdh3]
    have ht_Oh_2 : ∀ t ∈ Oh_er, (t ∩ Vout).card = 2 := by
      intro t ht
      have htne : t ≠ t0 := (mem_erase.mp ht).1
      have htOut : t ∈ Out := (mem_filter.mp (mem_erase.mp ht).2).1
      have hht : h ∈ t := (mem_filter.mp (mem_erase.mp ht).2).2
      have hsnt : s ∉ t := fun hst => by
        have hlin' := hlin_Out t htOut t0 ht0Out htne
        have hsub : ({h, s} : Finset _) ⊆ t ∩ t0 :=
          insert_subset (mem_inter.mpr ⟨hht, hh_t0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hst, hs_t0⟩))
        have := card_le_card hsub; rw [card_pair hhs] at this; omega
      by_contra hne2
      have hge3 : 3 ≤ (t ∩ Vout).card := by have := ht_ge2 t htOut; omega
      have hhit : (t ∩ (B ∩ U2)).Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
        have hsub : (t ∩ Vout).erase h ⊆ B \ U2 := by
          intro z hz
          have hzh : z ≠ h := (mem_erase.mp hz).1
          have hzt : z ∈ t := (mem_inter.mp (mem_erase.mp hz).2).1
          have hzV : z ∈ Vout := (mem_inter.mp (mem_erase.mp hz).2).2
          have hzs : z ≠ s := fun heq => hsnt (heq ▸ hzt)
          have hzB : z ∈ B := by
            by_contra hnz
            have hm : z ∈ ({h, s} : Finset _) := hVB_eq ▸ mem_sdiff.mpr ⟨hzV, hnz⟩
            rcases mem_insert.mp hm with h1 | h1; exact hzh h1; exact hzs (mem_singleton.mp h1)
          exact mem_sdiff.mpr ⟨hzB, fun hzU => notMem_empty z (hemp ▸ mem_inter.mpr ⟨hzt, mem_inter.mpr ⟨hzB, hzU⟩⟩)⟩
        have hc := card_le_card hsub
        rw [card_erase_of_mem (mem_inter.mpr ⟨hht, hhV⟩)] at hc
        have hsd := card_sdiff_add_card_inter B U2
        omega
      obtain ⟨u, hu⟩ := hhit
      have h2 := hu2_1 u (mem_inter.mp hu).2 t htOut (mem_inter.mp hu).1
      omega
    let NhB := B.filter fun x => ∃ t ∈ Oh_er, x ∈ t
    have hNhB_c2 : NhB.card = 2 := by
      have hother : ∀ t ∈ Oh_er, ∃ x ∈ B, t ∩ Vout = {h, x} := by
        intro t ht
        have htne : t ≠ t0 := (mem_erase.mp ht).1
        have htOut : t ∈ Out := (mem_filter.mp (mem_erase.mp ht).2).1
        have hht : h ∈ t := (mem_filter.mp (mem_erase.mp ht).2).2
        have hsnt : s ∉ t := fun hst => by
          have hlin' := hlin_Out t htOut t0 ht0Out htne
          have hsub : ({h, s} : Finset _) ⊆ t ∩ t0 :=
            insert_subset (mem_inter.mpr ⟨hht, hh_t0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hst, hs_t0⟩))
          have := card_le_card hsub; rw [card_pair hhs] at this; omega
        have h1 : ((t ∩ Vout).erase h).card = 1 := by rw [card_erase_of_mem (mem_inter.mpr ⟨hht, hhV⟩), ht_Oh_2 t ht]
        obtain ⟨x, hx⟩ := card_eq_one.mp h1
        have hxer : x ∈ (t ∩ Vout).erase h := hx ▸ mem_singleton_self x
        have hxh : x ≠ h := (mem_erase.mp hxer).1
        have hxt : x ∈ t := (mem_inter.mp (mem_erase.mp hxer).2).1
        have hxV : x ∈ Vout := (mem_inter.mp (mem_erase.mp hxer).2).2
        have hxs : x ≠ s := fun heq => hsnt (heq ▸ hxt)
        have hxB : x ∈ B := by
          by_contra hnx
          have hm : x ∈ ({h, s} : Finset _) := hVB_eq ▸ mem_sdiff.mpr ⟨hxV, hnx⟩
          rcases mem_insert.mp hm with h1' | h1'; exact hxh h1'; exact hxs (mem_singleton.mp h1')
        refine ⟨x, hxB, ?_⟩; rw [← insert_erase (mem_inter.mpr ⟨hht, hhV⟩), hx]
      let f : Finset (Fin 13) → Fin 13 := fun t => if ht : t ∈ Oh_er then (hother t ht).choose else h
      have himg : Oh_er.image f = NhB := by
        ext x; simp only [mem_image, mem_filter, NhB]
        constructor
        · rintro ⟨t, ht, rfl⟩; simp only [f, dif_pos ht]
          exact ⟨(hother t ht).choose_spec.1, t, ht,
            (mem_inter.mp ((hother t ht).choose_spec.2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
        · rintro ⟨hxB, t, ht, hxt⟩; refine ⟨t, ht, ?_⟩; simp only [f, dif_pos ht]
          have hxh : x ≠ h := hB_nh x hxB
          have hm : x ∈ ({h, (hother t ht).choose} : Finset _) :=
            (hother t ht).choose_spec.2 ▸ mem_inter.mpr ⟨hxt, hB_sub_Vout hxB⟩
          rcases mem_insert.mp hm with h1 | h1; exact absurd h1 hxh; exact (mem_singleton.mp h1).symm
      have hinj : Set.InjOn f (Oh_er : Set (Finset (Fin 13))) := by
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : t₁ ∈ Oh_er := ht₁; have h2 : t₂ ∈ Oh_er := ht₂
        simp only [f, dif_pos h1, dif_pos h2] at heq
        set x := (hother t₁ h1).choose
        have hxh : x ≠ h := hB_nh x (hother t₁ h1).choose_spec.1
        have hxt1 : x ∈ t₁ := (mem_inter.mp ((hother t₁ h1).choose_spec.2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
        have hxt2 : x ∈ t₂ := (mem_inter.mp ((heq ▸ (hother t₂ h2).choose_spec.2).symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
        by_contra hne
        have hlin' := hlin_Out t₁ (mem_filter.mp (mem_erase.mp h1).2).1 t₂ (mem_filter.mp (mem_erase.mp h2).2).1 hne
        have hsub : ({h, x} : Finset _) ⊆ t₁ ∩ t₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_erase.mp h1).2).2, (mem_filter.mp (mem_erase.mp h2).2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxt1, hxt2⟩))
        have hc := card_le_card hsub; rw [card_pair hxh.symm] at hc; omega
      rw [← himg, card_image_of_injOn hinj, hOh_c2]
    have hno_edge_U2 : ∀ a ∈ NhB ∩ U2, ∀ x ∈ B \ NhB, ¬ ∃ t ∈ Out, a ∈ t ∧ x ∈ t := by
      intro a ha x hx ⟨tx, htxOut, hatx, hxtx⟩
      have haNh : a ∈ NhB := (mem_inter.mp ha).1
      have haU2 : a ∈ U2 := (mem_inter.mp ha).2
      have hxB : x ∈ B := (mem_sdiff.mp hx).1
      have hx_nNh : x ∉ NhB := (mem_sdiff.mp hx).2
      have haB : a ∈ B := (mem_filter.mp haNh).1
      have hxV : x ∈ Vout := hB_sub_Vout hxB
      have hxa : x ≠ a := fun heq => hx_nNh (heq ▸ haNh)
      have hxh : x ≠ h := hB_nh x hxB
      obtain ⟨th, hthEr, hath⟩ := (mem_filter.mp haNh).2
      have hthOut : th ∈ Out := (mem_filter.mp (mem_erase.mp hthEr).2).1
      have hhth : h ∈ th := (mem_filter.mp (mem_erase.mp hthEr).2).2
      have hxd2 : (Out.filter fun t => x ∈ t).card = 2 := by rw [hd_Out_eq x hxV]; exact hB_d2 x hxB
      have her1 : ((Out.filter fun t => x ∈ t).erase tx).card = 1 := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨htxOut, hxtx⟩), hxd2]
      obtain ⟨tx2, htx2⟩ := card_pos.mp (by omega : 0 < ((Out.filter fun t => x ∈ t).erase tx).card)
      have htx2_ne : tx2 ≠ tx := (mem_erase.mp htx2).1
      have htx2Out : tx2 ∈ Out := (mem_filter.mp (mem_erase.mp htx2).2).1
      have hxtx2 : x ∈ tx2 := (mem_filter.mp (mem_erase.mp htx2).2).2
      have hantx2 : a ∉ tx2 := fun hatx2 => by
        have hlin' := hlin_Out tx htxOut tx2 htx2Out htx2_ne.symm
        have hsub : ({x, a} : Finset _) ⊆ tx ∩ tx2 :=
          insert_subset (mem_inter.mpr ⟨hxtx, hxtx2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hatx, hatx2⟩))
        have := card_le_card hsub; rw [card_pair hxa] at this; omega
      have hhtx2 := hu2_4 a (mem_inter.mpr ⟨haB, haU2⟩) ⟨th, hthOut, hath, hhth⟩ (by rw [hd_Out_eq h hhV]; exact hdh3)
        x hxV hxa hxh ⟨tx, htxOut, hatx, hxtx⟩ tx2 htx2Out hxtx2 hantx2
      have htx2_ne_t0 : tx2 ≠ t0 := fun heq => by
        have h1 : x ∈ ({h, s} : Finset _) := ht0_V ▸ mem_inter.mpr ⟨heq ▸ hxtx2, hxV⟩
        rcases mem_insert.mp h1 with h2 | h2; exact hxh h2; exact hs_nB (mem_singleton.mp h2 ▸ hxB)
      exact hx_nNh (mem_filter.mpr ⟨hxB, tx2, mem_erase.mpr ⟨htx2_ne_t0, mem_filter.mpr ⟨htx2Out, hhtx2⟩⟩, hxtx2⟩)
    have hNhU2_pos : (NhB ∩ U2).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have hsub : NhB ⊆ B \ U2 := fun z hz => mem_sdiff.mpr ⟨(mem_filter.mp hz).1, fun hzU => notMem_empty z (hemp ▸ mem_inter.mpr ⟨hz, hzU⟩)⟩
      have hc := card_le_card hsub; have hsd := card_sdiff_add_card_inter B U2; omega
    obtain ⟨a1, ha1⟩ := hNhU2_pos
    have ha1Nh : a1 ∈ NhB := (mem_inter.mp ha1).1
    have ha1B : a1 ∈ B := (mem_filter.mp ha1Nh).1
    obtain ⟨th1, hth1Er, ha1th1⟩ := (mem_filter.mp ha1Nh).2
    have hth1Out : th1 ∈ Out := (mem_filter.mp (mem_erase.mp hth1Er).2).1
    have ha1_d2 : (Out.filter fun t => a1 ∈ t).card = 2 := by rw [hd_Out_eq a1 (hB_sub_Vout ha1B)]; exact hB_d2 a1 ha1B
    obtain ⟨ta1, hta1⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨hth1Out, ha1th1⟩), ha1_d2]; omega :
      0 < ((Out.filter fun t => a1 ∈ t).erase th1).card)
    have hta1_ne : ta1 ≠ th1 := (mem_erase.mp hta1).1
    have hta1Out : ta1 ∈ Out := (mem_filter.mp (mem_erase.mp hta1).2).1
    have ha1_ta1 : a1 ∈ ta1 := (mem_filter.mp (mem_erase.mp hta1).2).2
    have hh_nta1 : h ∉ ta1 := fun hhta1 => by
      have ha1h : a1 ≠ h := hB_nh a1 ha1B
      have hlin' := hlin_Out ta1 hta1Out th1 hth1Out hta1_ne
      have hsub : ({a1, h} : Finset _) ⊆ ta1 ∩ th1 :=
        insert_subset (mem_inter.mpr ⟨ha1_ta1, ha1th1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hhta1, (mem_filter.mp (mem_erase.mp hth1Er).2).2⟩))
      have := card_le_card hsub; rw [card_pair ha1h] at this; omega
    let Out_rem := (Out.filter fun t => h ∉ t).erase ta1
    have hOh_c3 : (Out.filter fun t => h ∈ t).card = 3 := by rw [hd_Out_eq h hhV, hdh3]
    have hOn_c3 : (Out.filter fun t => h ∉ t).card = 3 := by
      have := card_filter_add_card_filter_not (s := Out) (p := fun t => h ∈ t); omega
    have hOut_rem_c2 : Out_rem.card = 2 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hta1Out, hh_nta1⟩), hOn_c3]
    have hBNh_c2 : (B \ NhB).card = 2 := by rw [card_sdiff_of_subset (filter_subset _ B), hB4, hNhB_c2]
    obtain ⟨c1, c2, hc12, hBNh_eq⟩ := card_eq_two.mp hBNh_c2
    have hc1_sd : c1 ∈ B \ NhB := hBNh_eq ▸ mem_insert_self _ _
    have hc2_sd : c2 ∈ B \ NhB := hBNh_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hsub_rem : ∀ c ∈ B \ NhB, (Out.filter fun t => c ∈ t) ⊆ Out_rem := by
      intro c hc t ht
      have htOut := (mem_filter.mp ht).1; have hct := (mem_filter.mp ht).2
      have hch : c ≠ h := hB_nh c (mem_sdiff.mp hc).1
      have hhnt : h ∉ t := fun hht => by
        have ht_ne0 : t ≠ t0 := fun heq => by
          have hm : c ∈ ({h, s} : Finset _) := ht0_V ▸ mem_inter.mpr ⟨heq ▸ hct, hB_sub_Vout (mem_sdiff.mp hc).1⟩
          rcases mem_insert.mp hm with h1 | h1; exact hch h1; exact hs_nB (mem_singleton.mp h1 ▸ (mem_sdiff.mp hc).1)
        exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, t, mem_erase.mpr ⟨ht_ne0, mem_filter.mpr ⟨htOut, hht⟩⟩, hct⟩)
      have hne_ta1 : t ≠ ta1 := fun heq => hno_edge_U2 a1 ha1 c hc ⟨ta1, hta1Out, ha1_ta1, heq ▸ hct⟩
      exact mem_erase.mpr ⟨hne_ta1, mem_filter.mpr ⟨htOut, hhnt⟩⟩
    have hc1_eq : Out.filter (fun t => c1 ∈ t) = Out_rem :=
      eq_of_subset_of_card_le (hsub_rem c1 hc1_sd)
        (by rw [hOut_rem_c2, hd_Out_eq c1 (hB_sub_Vout (mem_sdiff.mp hc1_sd).1)]; exact le_of_eq (hB_d2 c1 (mem_sdiff.mp hc1_sd).1).symm)
    have hc2_eq : Out.filter (fun t => c2 ∈ t) = Out_rem :=
      eq_of_subset_of_card_le (hsub_rem c2 hc2_sd)
        (by rw [hOut_rem_c2, hd_Out_eq c2 (hB_sub_Vout (mem_sdiff.mp hc2_sd).1)]; exact le_of_eq (hB_d2 c2 (mem_sdiff.mp hc2_sd).1).symm)
    obtain ⟨r1, r2, hr12, hrem_eq⟩ := card_eq_two.mp hOut_rem_c2
    have hr1m1 := hc1_eq.symm ▸ hrem_eq ▸ mem_insert_self r1 {r2}
    have hr2m1 := hc1_eq.symm ▸ hrem_eq ▸ mem_insert_of_mem (mem_singleton_self r2)
    have hr1m2 := hc2_eq.symm ▸ hrem_eq ▸ mem_insert_self r1 {r2}
    have hr2m2 := hc2_eq.symm ▸ hrem_eq ▸ mem_insert_of_mem (mem_singleton_self r2)
    have hlin' := hlin_Out r1 (mem_filter.mp hr1m1).1 r2 (mem_filter.mp hr2m1).1 hr12
    have hsub12 : ({c1, c2} : Finset _) ⊆ r1 ∩ r2 :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp hr1m1).2, (mem_filter.mp hr2m1).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hr1m2).2, (mem_filter.mp hr2m2).2⟩))
    have hc := card_le_card hsub12; rw [card_pair hc12] at hc; omega

/-- Pure Out-graph contradiction for the (3, 1, 2, 2, 2, 2) tight case in fano_out6_h1_load_le3. -/
private lemma fano_out6_load_B5_dh3_d1_contra
    (Vout : Finset (Fin 13)) (Out : Finset (Finset (Fin 13)))
    (hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1)
    (ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card)
    (d3 : Fin 13 → ℕ)
    (hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u)
    (h s v_out : Fin 13) (hhV : h ∈ Vout) (hvoV : v_out ∈ Vout)
    (hdh3 : d3 h = 3) (hdvo2 : d3 v_out = 2) (hvoh : v_out ≠ h)
    (D2A : Finset (Fin 13)) (hD2A_c3 : D2A.card = 3)
    (hD2A_nh : ∀ u ∈ D2A, u ≠ h) (hvo_nD2A : v_out ∉ D2A)
    (hVout_cov : ∀ u ∈ Vout, u = h ∨ u = s ∨ u = v_out ∨ u ∈ D2A)
    (hOh_avoid : ∀ t ∈ Out, h ∈ t → s ∉ t ∧ v_out ∉ t)
    (hu2_4 : ∀ u ∈ D2A, (∃ b ∈ Out, u ∈ b ∧ h ∈ b) → (Out.filter fun t => h ∈ t).card = 3 →
      ∀ z ∈ Vout, z ≠ u → z ≠ h → (∃ b ∈ Out, u ∈ b ∧ z ∈ b) → ∀ t ∈ Out, z ∈ t → u ∉ t → h ∈ t) :
    False := by
  let Oh := Out.filter fun x => h ∈ x
  have hOh3 : Oh.card = 3 := by rw [hd_Out_eq h hhV, hdh3]
  have hOh_hit : ∀ t ∈ Oh, ∃ u ∈ D2A, u ∈ t := fun t ht => by
    have htOut := (mem_filter.mp ht).1; have hht := (mem_filter.mp ht).2
    have h1 : 1 ≤ ((t ∩ Vout).erase h).card := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨hht, hhV⟩)]; have := ht_ge2 t htOut; omega
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < ((t ∩ Vout).erase h).card)
    have huh : u ≠ h := (mem_erase.mp hu).1
    have hut : u ∈ t := (mem_inter.mp (mem_erase.mp hu).2).1
    have huV : u ∈ Vout := (mem_inter.mp (mem_erase.mp hu).2).2
    have hnsvo := hOh_avoid t htOut hht
    rcases hVout_cov u huV with rfl | rfl | rfl | huD
    · exact absurd rfl huh
    · exact absurd hut hnsvo.1
    · exact absurd hut hnsvo.2
    · exact ⟨u, huD, hut⟩
  have hall_D2A_h : ∀ u ∈ D2A, ∃ t ∈ Out, h ∈ t ∧ u ∈ t := by
    let f : Finset (Fin 13) → Fin 13 := fun t => if ht : t ∈ Oh then (hOh_hit t ht).choose else h
    have himg_sub : Oh.image f ⊆ D2A := by
      intro x hx; rcases mem_image.mp hx with ⟨t, ht, rfl⟩; simp only [f, dif_pos ht]; exact (hOh_hit t ht).choose_spec.1
    have hinj : Set.InjOn f (Oh : Set (Finset (Fin 13))) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1 : t₁ ∈ Oh := ht₁; have h2 : t₂ ∈ Oh := ht₂
      simp only [f, dif_pos h1, dif_pos h2] at heq
      set u := (hOh_hit t₁ h1).choose
      have huh : u ≠ h := hD2A_nh u (hOh_hit t₁ h1).choose_spec.1
      have hut1 := (hOh_hit t₁ h1).choose_spec.2; have hut2 : u ∈ t₂ := heq ▸ (hOh_hit t₂ h2).choose_spec.2
      by_contra hne
      have hlin' := hlin_Out t₁ (mem_filter.mp h1).1 t₂ (mem_filter.mp h2).1 hne
      have hsub : ({h, u} : Finset _) ⊆ t₁ ∩ t₂ :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hut1, hut2⟩))
      have hc := card_le_card hsub; rw [card_pair huh.symm] at hc; omega
    have himg_eq : Oh.image f = D2A :=
      eq_of_subset_of_card_le himg_sub (by rw [card_image_of_injOn hinj, hD2A_c3, hOh3])
    intro u hu
    obtain ⟨t, htOh, hft⟩ := mem_image.mp (himg_eq.symm ▸ hu)
    simp only [f, dif_pos htOh] at hft
    exact ⟨t, (mem_filter.mp htOh).1, (mem_filter.mp htOh).2, hft ▸ (hOh_hit t htOh).choose_spec.2⟩
  have hvo_d2 : (Out.filter fun t => v_out ∈ t).card = 2 := by rw [hd_Out_eq v_out hvoV, hdvo2]
  obtain ⟨tv1, tv2, htv12, hvo_eq⟩ := card_eq_two.mp hvo_d2
  have htv1_m := hvo_eq ▸ mem_insert_self tv1 {tv2}
  have htv2_m := hvo_eq ▸ mem_insert_of_mem (mem_singleton_self tv2)
  have htv1Out : tv1 ∈ Out := (mem_filter.mp htv1_m).1
  have htv2Out : tv2 ∈ Out := (mem_filter.mp htv2_m).1
  have hvo_tv1 : v_out ∈ tv1 := (mem_filter.mp htv1_m).2
  have hvo_tv2 : v_out ∈ tv2 := (mem_filter.mp htv2_m).2
  have hh_ntv1 : h ∉ tv1 := fun h1 => (hOh_avoid tv1 htv1Out h1).2 hvo_tv1
  have hh_ntv2 : h ∉ tv2 := fun h2 => (hOh_avoid tv2 htv2Out h2).2 hvo_tv2
  have hpick : ∀ t ∈ Out, v_out ∈ t → h ∉ t → ∃ w ∈ Vout, w ≠ v_out ∧ w ≠ h ∧ w ∈ t := fun t htOut hvot hhnt => by
    have h1 : 1 ≤ ((t ∩ Vout).erase v_out).card := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨hvot, hvoV⟩)]; have := ht_ge2 t htOut; omega
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((t ∩ Vout).erase v_out).card)
    exact ⟨w, (mem_inter.mp (mem_erase.mp hw).2).2, (mem_erase.mp hw).1,
      fun heq => hhnt (heq ▸ (mem_inter.mp (mem_erase.mp hw).2).1), (mem_inter.mp (mem_erase.mp hw).2).1⟩
  obtain ⟨w1, hw1V, hw1vo, hw1h, hw1t1⟩ := hpick tv1 htv1Out hvo_tv1 hh_ntv1
  obtain ⟨w2, hw2V, hw2vo, hw2h, hw2t2⟩ := hpick tv2 htv2Out hvo_tv2 hh_ntv2
  have hw12 : w1 ≠ w2 := fun heq => by
    have hlin' := hlin_Out tv1 htv1Out tv2 htv2Out htv12
    have hsub : ({v_out, w1} : Finset _) ⊆ tv1 ∩ tv2 :=
      insert_subset (mem_inter.mpr ⟨hvo_tv1, hvo_tv2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw1t1, heq ▸ hw2t2⟩))
    have := card_le_card hsub; rw [card_pair hw1vo.symm] at this; omega
  have hex_u : (∃ u ∈ D2A, u ∈ tv1 ∧ u ∉ tv2) ∨ (∃ u ∈ D2A, u ∈ tv2 ∧ u ∉ tv1) := by
    by_cases hw1s : w1 = s
    · refine Or.inr ⟨w2, ?_, hw2t2, fun hw2t1 => ?_⟩
      · rcases hVout_cov w2 hw2V with h' | h' | h' | h'
        · exact absurd h' hw2h
        · exact absurd (hw1s.trans h'.symm) hw12
        · exact absurd h' hw2vo
        · exact h'
      · have hlin' := hlin_Out tv1 htv1Out tv2 htv2Out htv12
        have hsub : ({v_out, w2} : Finset _) ⊆ tv1 ∩ tv2 :=
          insert_subset (mem_inter.mpr ⟨hvo_tv1, hvo_tv2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw2t1, hw2t2⟩))
        have := card_le_card hsub; rw [card_pair hw2vo.symm] at this; omega
    · refine Or.inl ⟨w1, ?_, hw1t1, fun hw1t2 => ?_⟩
      · rcases hVout_cov w1 hw1V with h' | h' | h' | h'
        · exact absurd h' hw1h
        · exact absurd h' hw1s
        · exact absurd h' hw1vo
        · exact h'
      · have hlin' := hlin_Out tv1 htv1Out tv2 htv2Out htv12
        have hsub : ({v_out, w1} : Finset _) ⊆ tv1 ∩ tv2 :=
          insert_subset (mem_inter.mpr ⟨hvo_tv1, hvo_tv2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw1t1, hw1t2⟩))
        have := card_le_card hsub; rw [card_pair hw1vo.symm] at this; omega
  rcases hex_u with ⟨u, huD, hut1, hunt2⟩ | ⟨u, huD, hut2, hunt1⟩
  · obtain ⟨th, hthOut, hhth, huth⟩ := hall_D2A_h u huD
    have huv : v_out ≠ u := fun heq => hvo_nD2A (heq ▸ huD)
    exact hh_ntv2 (hu2_4 u huD ⟨th, hthOut, huth, hhth⟩ hOh3 v_out hvoV huv hvoh ⟨tv1, htv1Out, hut1, hvo_tv1⟩ tv2 htv2Out hvo_tv2 hunt2)
  · obtain ⟨th, hthOut, hhth, huth⟩ := hall_D2A_h u huD
    have huv : v_out ≠ u := fun heq => hvo_nD2A (heq ▸ huD)
    exact hh_ntv1 (hu2_4 u huD ⟨th, hthOut, huth, hhth⟩ hOh3 v_out hvoV huv hvoh ⟨tv2, htv2Out, hut2, hvo_tv2⟩ tv1 htv1Out hvo_tv1 hunt1)

set_option maxHeartbeats 800000 in
/-- Abstract load <= 3 theorem for Fano K7 with |Out| = 6, |H| >= 1, d3 <= 4 on Vout, |D0| <= 1. -/
lemma fano_out6_h1_load_le3_abs
    (Vout : Finset (Fin 13)) (Out : Finset (Finset (Fin 13)))
    (hVout_c : Vout.card = 6) (hOut6 : Out.card = 6)
    (hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1)
    (ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card)
    (d3 : Fin 13 → ℕ)
    (hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u)
    (hd4 : ∀ v ∈ Vout, d3 v ≤ 4)
    (hsum_sub : ∀ H' ⊆ Vout, ∑ v ∈ H', d3 v ≤ 6 + H'.card * (H'.card - 1) / 2)
    (hsum_Vout_ge12 : 12 ≤ ∑ v ∈ Vout, d3 v)
    (H act D0 D1 D2 U2 : Finset (Fin 13))
    (hH_def : H = Vout.filter fun v => 3 ≤ d3 v)
    (hact_def : act = Vout.filter fun v => d3 v ≤ 2)
    (hD0_def : D0 = Vout.filter fun v => d3 v = 0)
    (hD1_def : D1 = Vout.filter fun v => d3 v = 1)
    (hD2_def : D2 = Vout.filter fun v => d3 v = 2)
    (hU2_sub : U2 ⊆ D2)
    (hH_pos : H.Nonempty) (hn0_le1 : D0.card ≤ 1)
    (tOf : Fin 6 → Finset (Fin 13))
    (htOf_Out : ∀ i, tOf i ∈ Out) (htOf_inj : Function.Injective tOf)
    (s : Fin 13) (hs_act : s ∈ act) (hs_min : ∀ v ∈ act, d3 s ≤ d3 v)
    (A_last : Finset (Fin 13)) (hA_sub : A_last ⊆ act) (hA_card : A_last.card = min act.card 4)
    (hs_A : s ∈ A_last)
    (hD01_A : ∀ v ∈ Vout, d3 v ≤ 1 → v ∈ A_last)
    (rem : Fin 13 → ℕ)
    (hrem_def : ∀ v, rem v = if v ∈ act then (7 - 2 * d3 v - (if v = s then 1 else 0)) - (if v ∈ A_last then 1 else 0) else 0)
    (forbid : Fin 13 → Finset (Fin 6))
    (hmem_tOf_forb : ∀ v ∈ Vout, ∀ i : Fin 6, v ∈ tOf i → i ∈ forbid v)
    (hforb_d0 : ∀ v ∈ D0, (forbid v).card = 0)
    (hforb_d1s : s ∈ D1 → (forbid s).card = 1)
    (hforb_d1_H1 : H.card = 1 → ∀ v ∈ D1, (forbid v).card = 1)
    (hforb_d2_le4 : ∀ v ∈ D2, (forbid v).card ≤ 4)
    (hforb_d2_nU2 : ∀ v ∈ D2, v ∉ U2 → (forbid v).card ≤ 3)
    (hu2_1 : ∀ u ∈ U2, ∀ t ∈ Out, u ∈ t → (t ∩ Vout).card = 2)
    (hu2_3 : ∀ u ∈ U2, ∀ h ∈ Vout, (∃ b ∈ Out, u ∈ b ∧ h ∈ b) → (Out.filter fun t => h ∈ t).card ≤ 3)
    (hu2_4 : ∀ u ∈ U2, ∀ h ∈ Vout, (∃ b ∈ Out, u ∈ b ∧ h ∈ b) → (Out.filter fun t => h ∈ t).card = 3 →
      ∀ z ∈ Vout, z ≠ u → z ≠ h → (∃ b ∈ Out, u ∈ b ∧ z ∈ b) → ∀ t ∈ Out, z ∈ t → u ∉ t → h ∈ t)
    (Sch : Fin 13 → Finset (Fin 6))
    (hSch_c : ∀ v, (Sch v).card = rem v)
    (hSch_disj : ∀ v, Disjoint (Sch v) (forbid v))
    (hcut : ∀ c_hi c_lo : Fin 6,
      (Finset.univ.filter fun i : Fin 13 => c_lo ∈ Sch i).card + 2 ≤
        (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card →
      ∃ R : Finset (Fin 6), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun i : Fin 13 => c_hi ∈ Sch i).card - 1 ≤
          (Finset.univ.filter fun i : Fin 13 => c ∈ Sch i).card) ∧
        (∀ c ∈ R, ∀ i : Fin 13, c ∈ Sch i → ∀ c' ∉ R, c' ∈ Sch i ∨ c' ∈ forbid i)) :
    ∀ i : Fin 6, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card ≤ 3 := by
  have hH_act_part : H ∪ act = Vout ∧ Disjoint H act := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by
      rw [hH_def] at h1; rw [hact_def] at h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega⟩
    ext v; rw [hH_def, hact_def]; simp only [mem_union, mem_filter]; constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv; by_cases h3 : 3 ≤ d3 v; exact Or.inl ⟨hv, h3⟩; exact Or.inr ⟨hv, by omega⟩
  have hH_act_c : H.card + act.card = 6 := by
    have := card_union_of_disjoint hH_act_part.2; rw [hH_act_part.1, hVout_c] at this; exact this.symm
  have hsum_Vout_split : ∑ v ∈ Vout, d3 v = ∑ v ∈ H, d3 v + ∑ v ∈ act, d3 v := by
    rw [← hH_act_part.1, sum_union hH_act_part.2]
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
  have hsum_rem_le14 : ∑ v : Fin 13, rem v ≤ 14 := by
    have hsum_act : ∑ v : Fin 13, rem v = ∑ v ∈ act, rem v := by
      rw [← sum_subset (subset_univ act)]
      intro v _ hvn; rw [hrem_def v, if_neg hvn]
    rw [hsum_act]
    have hadd : ∑ v ∈ act, rem v + 2 * ∑ v ∈ act, d3 v + 1 + A_last.card = 7 * act.card := by
      have h1 : ∑ v ∈ act, (rem v + 2 * d3 v + (if v = s then 1 else 0) + (if v ∈ A_last then 1 else 0)) =
          ∑ _v ∈ act, 7 := sum_congr rfl fun v hv => by
        have hdv : d3 v ≤ 2 := hact_d _ (hv)
        rw [hrem_def v, if_pos hv]; split_ifs <;> omega
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at h1
      have hs1 : (∑ v ∈ act, if v = s then 1 else 0) = 1 := by
        rw [← card_filter]; have heq : act.filter (fun v => v = s) = {s} := by
          ext v; simp only [mem_filter, mem_singleton]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hs_act, h⟩⟩
        rw [heq, card_singleton]
      have hA1 : (∑ v ∈ act, if v ∈ A_last then 1 else 0) = A_last.card := by
        rw [← card_filter]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA_sub h
      rw [hs1, hA1] at h1; omega
    have hH_le := hsum_sub H hH_sub_Vout
    have hH_le4 : ∑ v ∈ H, d3 v ≤ 4 * H.card := by
      calc ∑ v ∈ H, d3 v ≤ ∑ _v ∈ H, 4 := sum_le_sum fun v hv => hd4 v (hH_sub_Vout hv)
        _ = 4 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hH_ge1 : 1 ≤ H.card := card_pos.mpr hH_pos
    have hH_cases : H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
    rcases hH_cases with h1 | h2 | h3 | h4 | h5 | h6
    · rw [h1] at hH_le4 hH_act_c; rw [hA_card] at hadd; omega
    · rw [h2] at hH_le hH_act_c; simp only [Nat.reduceSub, mul_one, Nat.reduceDiv] at hH_le; rw [hA_card] at hadd; omega
    · rw [h3] at hH_le hH_act_c; simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv] at hH_le; rw [hA_card] at hadd; omega
    · rw [h4] at hH_act_c; rw [hA_card] at hadd
      have hact_d_ge1 : 1 ≤ ∑ v ∈ act, d3 v := by
        by_contra h0; push Not at h0
        have hsub : act ⊆ D0 := fun v hv => hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hv, by
          have := single_le_sum (f := d3) (fun _ _ => Nat.zero_le _) hv; omega⟩
        have := card_le_card hsub; omega
      omega
    · rw [h5] at hH_act_c; rw [hA_card] at hadd; omega
    · rw [h6] at hH_act_c; rw [hA_card] at hadd; omega
  intro c_hi
  by_contra hgt3; push Not at hgt3
  have hload_sum : ∑ i : Fin 6, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card = ∑ v : Fin 13, rem v :=
    sum_load_eq_sum_need Sch rem hSch_c
  have hex_lo : ∃ c_lo : Fin 6, (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card ≤ 2 := by
    by_contra hall; push Not at hall
    have hge18 : 18 ≤ ∑ i : Fin 6, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card := by
      calc 18 = ∑ _i : Fin 6, 3 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ _ := sum_le_sum fun i _ => by have := hall i; omega
    omega
  obtain ⟨c_lo, hlo_le2⟩ := hex_lo
  obtain ⟨R, hhiR, hloR, hR_ge3, hR_cut⟩ := hcut c_hi c_lo (by omega)
  have hR_sum_ge : 3 * R.card + 1 ≤ ∑ i ∈ R, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card := by
    have hsp := add_sum_erase R (fun i => (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card) hhiR
    have hrest : 3 * (R.card - 1) ≤ ∑ i ∈ R.erase c_hi, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card := by
      calc 3 * (R.card - 1) = ∑ _i ∈ R.erase c_hi, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hhiR, mul_comm]
        _ ≤ _ := sum_le_sum fun i hi => by have := hR_ge3 i (mem_of_mem_erase hi); omega
    have hRpos : 1 ≤ R.card := card_pos.mpr ⟨c_hi, hhiR⟩
    omega
  let B := act.filter fun v => (Sch v ∩ R).Nonempty
  have hB_sub_act : B ⊆ act := filter_subset _ act
  have hB_sub_Vout : B ⊆ Vout := hB_sub_act.trans hact_sub_Vout
  have hsum_R_eq_B : ∑ i ∈ R, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card = ∑ v ∈ B, (Sch v ∩ R).card := by
    rw [sum_load_over_sub Sch R, ← sum_subset (subset_univ B)]
    intro v _ hvnB
    by_cases hvact : v ∈ act
    · have hemp : ¬ (Sch v ∩ R).Nonempty := fun h => hvnB (mem_filter.mpr ⟨hvact, h⟩)
      rw [not_nonempty_iff_eq_empty] at hemp; rw [hemp, card_empty]
    · have h0 : (Sch v).card = 0 := by rw [hSch_c v, hrem_def v, if_neg hvact]
      rw [card_eq_zero.mp h0, empty_inter, card_empty]
  have hcut_v : ∀ v ∈ B, (Sch v ∩ R).card + (forbid v ∩ R).card + 6 ≤ R.card + rem v + (forbid v).card := by
    intro v hvB
    obtain ⟨c0, hc0⟩ := (mem_filter.mp hvB).2
    have hcov_comp : Finset.univ \ R ⊆ (Sch v \ R) ∪ (forbid v \ R) := by
      intro c' hc'; have hc'nR : c' ∉ R := (mem_sdiff.mp hc').2
      rcases hR_cut c0 (mem_inter.mp hc0).2 v (mem_inter.mp hc0).1 c' hc'nR with h1 | h2
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h1, hc'nR⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h2, hc'nR⟩)
    have hcomp_c : (Finset.univ \ R).card = 6 - R.card := by
      rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]
    have hle_u := (card_le_card hcov_comp).trans (card_union_le _ _)
    have hs1 := card_sdiff_add_card_inter (Sch v) R
    have hs2 := card_sdiff_add_card_inter (forbid v) R
    have hsc : (Sch v).card = rem v := hSch_c v
    have hRle6 : R.card ≤ 6 := by have := card_le_univ R; rw [Fintype.card_fin] at this; exact this
    omega
  have hB_ge4 : 4 ≤ B.card := by
    by_contra hle3; push Not at hle3
    have hsum_le : ∑ v ∈ B, (Sch v ∩ R).card ≤ B.card * R.card := by
      calc ∑ v ∈ B, (Sch v ∩ R).card ≤ ∑ _v ∈ B, R.card := sum_le_sum fun v _ => card_le_card inter_subset_right
        _ = B.card * R.card := by rw [sum_const, smul_eq_mul]
    have : B.card * R.card ≤ 3 * R.card := Nat.mul_le_mul_right R.card (by omega)
    omega
  have hs_slack : rem s + (forbid s).card ≤ 5 := by
    have hsV : s ∈ Vout := hact_sub_Vout hs_act
    have hds : d3 s ≤ 2 := hact_d _ (hs_act)
    have hcases : d3 s = 0 ∨ d3 s = 1 ∨ d3 s = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hf0 := hforb_d0 s (hD0_def.symm ▸ mem_filter.mpr ⟨hsV, h0⟩)
      rw [hrem_def s, if_pos hs_act, if_pos rfl, if_pos hs_A, h0]; omega
    · have hf1 := hforb_d1s (hD1_def.symm ▸ mem_filter.mpr ⟨hsV, h1⟩)
      rw [hrem_def s, if_pos hs_act, if_pos rfl, if_pos hs_A, h1]; omega
    · have hf2 := hforb_d2_le4 s (hD2_def.symm ▸ mem_filter.mpr ⟨hsV, h2⟩)
      rw [hrem_def s, if_pos hs_act, if_pos rfl, if_pos hs_A, h2]; omega
  have hforb_R_ge : ∑ i ∈ R, (tOf i ∩ B).card ≤ ∑ v ∈ B, (forbid v ∩ R).card := by
    calc ∑ i ∈ R, (tOf i ∩ B).card
        = ∑ i ∈ R, ∑ v ∈ B, if v ∈ tOf i then 1 else 0 := sum_congr rfl fun i _ => by
            rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
      _ = ∑ v ∈ B, ∑ i ∈ R, if v ∈ tOf i then 1 else 0 := sum_comm
      _ ≤ ∑ v ∈ B, (forbid v ∩ R).card := sum_le_sum fun v hvB => by
            rw [← card_filter]
            exact card_le_card fun i hi => mem_inter.mpr ⟨hmem_tOf_forb v (hB_sub_Vout hvB) i (mem_filter.mp hi).2, (mem_filter.mp hi).1⟩
  have hfeas_v : ∀ v : Fin 13, rem v + (forbid v).card ≤ 6 := fun v => by
    have h1 := card_union_of_disjoint (hSch_disj v)
    have h2 : (Sch v ∪ forbid v).card ≤ 6 := by have := card_le_univ (Sch v ∪ forbid v); rw [Fintype.card_fin] at this; exact this
    rw [hSch_c v] at h1; omega
  have hB_le5 : B.card ≤ 5 := (card_le_card hB_sub_act).trans (by have := card_pos.mpr hH_pos; omega)
  have hB_cases : B.card = 4 ∨ B.card = 5 := by omega
  rcases hB_cases with hB4 | hB5
  · have hVB_c : (Vout \ B).card = 2 := by rw [card_sdiff_of_subset hB_sub_Vout, hVout_c, hB4]
    have hzero_le1 : (R.filter fun i => (tOf i ∩ B).card = 0).card ≤ 1 := by
      by_contra hge2; push Not at hge2
      obtain ⟨i1, hi1, i2, hi2, hne⟩ := one_lt_card.mp hge2
      have h10 : (tOf i1 ∩ B).card = 0 := (mem_filter.mp hi1).2
      have h20 : (tOf i2 ∩ B).card = 0 := (mem_filter.mp hi2).2
      have hsub1 : tOf i1 ∩ Vout ⊆ Vout \ B := fun z hz =>
        mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun hzB => by have := card_pos.mpr ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).1, hzB⟩⟩; omega⟩
      have hsub2 : tOf i2 ∩ Vout ⊆ Vout \ B := fun z hz =>
        mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun hzB => by have := card_pos.mpr ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).1, hzB⟩⟩; omega⟩
      have heq1 : tOf i1 ∩ Vout = Vout \ B := eq_of_subset_of_card_le hsub1 (by rw [hVB_c]; exact ht_ge2 _ (htOf_Out i1))
      have heq2 : tOf i2 ∩ Vout = Vout \ B := eq_of_subset_of_card_le hsub2 (by rw [hVB_c]; exact ht_ge2 _ (htOf_Out i2))
      have hlin' := hlin_Out (tOf i1) (htOf_Out i1) (tOf i2) (htOf_Out i2) (fun h => hne (htOf_inj h))
      have hsub12 : tOf i1 ∩ Vout ⊆ tOf i1 ∩ tOf i2 := fun z hz =>
        mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp ((heq1.trans heq2.symm) ▸ hz)).1⟩
      have hc := card_le_card hsub12; have hge := ht_ge2 _ (htOf_Out i1); omega
    have hsum_tB_ge : R.card - 1 ≤ ∑ i ∈ R, (tOf i ∩ B).card := by
      let Pos := R.filter fun i => 1 ≤ (tOf i ∩ B).card
      have hPos_ge : R.card - 1 ≤ Pos.card := by
        have hadd := card_filter_add_card_filter_not (s := R) (p := fun i => (tOf i ∩ B).card = 0)
        have heq : (R.filter fun i => ¬ (tOf i ∩ B).card = 0) = Pos := by
          ext i; simp only [mem_filter, Pos]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
        rw [heq] at hadd; omega
      calc R.card - 1 ≤ Pos.card := hPos_ge
        _ = ∑ _i ∈ Pos, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ i ∈ Pos, (tOf i ∩ B).card := sum_le_sum fun i hi => (mem_filter.mp hi).2
        _ ≤ ∑ i ∈ R, (tOf i ∩ B).card := sum_le_sum_of_subset (filter_subset _ R)
    have hsum_cut : ∑ v ∈ B, (Sch v ∩ R).card + ∑ v ∈ B, (forbid v ∩ R).card + 6 * B.card ≤
        B.card * R.card + ∑ v ∈ B, (rem v + (forbid v).card) := by
      have h1 := sum_le_sum hcut_v
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h1
      rw [sum_add_distrib]; omega
    rw [hB4] at hsum_cut
    have hB_slack0 : ∀ v ∈ B, rem v + (forbid v).card = 6 := by
      intro v hvB; by_contra hne
      have hlt : rem v + (forbid v).card ≤ 5 := by have := hfeas_v v; omega
      have hsp := add_sum_erase B (fun u => rem u + (forbid u).card) hvB
      have hrest : ∑ u ∈ B.erase v, (rem u + (forbid u).card) ≤ 6 * (B.card - 1) := by
        calc ∑ u ∈ B.erase v, (rem u + (forbid u).card) ≤ ∑ _u ∈ B.erase v, 6 := sum_le_sum fun u _ => hfeas_v u
          _ = 6 * (B.card - 1) := by rw [sum_const, smul_eq_mul, card_erase_of_mem hvB, mul_comm]
      have hRpos : 1 ≤ R.card := card_pos.mpr ⟨c_hi, hhiR⟩
      omega
    have hs_nB : s ∉ B := fun hsB => by have := hB_slack0 s hsB; omega
    have hact5 : act.card = 5 := by
      have hsub : insert s B ⊆ act := insert_subset hs_act hB_sub_act
      have := card_le_card hsub; rw [card_insert_of_notMem hs_nB, hB4] at this
      have := card_pos.mpr hH_pos; omega
    have hH1 : H.card = 1 := by omega
    obtain ⟨h, hh_eq⟩ := card_eq_one.mp hH1
    have hhH : h ∈ H := hh_eq ▸ mem_singleton_self h
    have hhV : h ∈ Vout := hH_sub_Vout hhH
    have hdh_ge3 : 3 ≤ d3 h := hH_d _ (hhH)
    have hdh_le4 : d3 h ≤ 4 := hd4 h hhV
    have hhs : h ≠ s := fun heq => by have := hact_d _ (hs_act); rw [← heq] at this; omega
    have hB_eq_er : B = act.erase s :=
      eq_of_subset_of_card_le (fun v hv => mem_erase.mpr ⟨fun heq => hs_nB (heq ▸ hv), hB_sub_act hv⟩)
        (by rw [card_erase_of_mem hs_act, hact5, hB4])
    have hVB_eq : Vout \ B = {h, s} := by
      have hsub : ({h, s} : Finset (Fin 13)) ⊆ Vout \ B :=
        insert_subset (mem_sdiff.mpr ⟨hhV, fun hhB => by have := hact_d _ (hB_sub_act hhB); omega⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hact_sub_Vout hs_act, hs_nB⟩))
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hhs, hVB_c])).symm
    have hB_d2 : ∀ v ∈ B, d3 v = 2 := by
      intro v hvB
      have hvact : v ∈ act := hB_sub_act hvB
      have hvV : v ∈ Vout := hact_sub_Vout hvact
      have hdv : d3 v ≤ 2 := hact_d _ (hvact)
      have hvs : v ≠ s := fun heq => hs_nB (heq ▸ hvB)
      have hsl0 := hB_slack0 v hvB
      have hcases : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have hds0 : d3 s = 0 := by have := hs_min v hvact; omega
        have hsub : ({v, s} : Finset _) ⊆ D0 :=
          insert_subset (hD0_def.symm ▸ mem_filter.mpr ⟨hvV, h0⟩)
            (singleton_subset_iff.mpr (hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, hds0⟩))
        have := card_le_card hsub; rw [card_pair hvs] at this; omega
      · have hf1 := hforb_d1_H1 hH1 v (hD1_def.symm ▸ mem_filter.mpr ⟨hvV, h1⟩)
        have hvA : v ∈ A_last := hD01_A v hvV (by omega)
        rw [hrem_def v, if_pos hvact, if_neg hvs, if_pos hvA, h1] at hsl0; omega
      · exact h2
    have hBA_sub_U2 : B ∩ A_last ⊆ U2 := by
      intro v hv
      have hvB := (mem_inter.mp hv).1; have hvA := (mem_inter.mp hv).2
      have hvD2 : v ∈ D2 := hD2_def.symm ▸ mem_filter.mpr ⟨hB_sub_Vout hvB, hB_d2 v hvB⟩
      have hvs : v ≠ s := fun heq => hs_nB (heq ▸ hvB)
      have hsl0 := hB_slack0 v hvB
      by_contra hnu
      have hf3 := hforb_d2_nU2 v hvD2 hnu
      rw [hrem_def v, if_pos (hB_sub_act hvB), if_neg hvs, if_pos hvA, hB_d2 v hvB] at hsl0; omega
    have hBA_c3 : (B ∩ A_last).card = 3 := by
      have heq : B ∩ A_last = A_last.erase s := by
        ext v; simp only [mem_inter, mem_erase, hB_eq_er]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, hA_sub h2⟩, h2⟩⟩
      rw [heq, card_erase_of_mem hs_A, hA_card, hact5]; omega
    have hU2_B_ge3 : 3 ≤ (B ∩ U2).card :=
      hBA_c3 ▸ card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, hBA_sub_U2 hv⟩
    have hex_t0 : ∃ t0 ∈ Out, t0 ∩ Vout = {h, s} := by
      have hne0 : (R.filter fun i => (tOf i ∩ B).card = 0).Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
        have hgeR : R.card ≤ ∑ i ∈ R, (tOf i ∩ B).card := by
          calc R.card = ∑ _i ∈ R, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ i ∈ R, (tOf i ∩ B).card := sum_le_sum fun i hi => by
                by_contra hlt; have h0 : (tOf i ∩ B).card = 0 := by omega
                exact notMem_empty i (hemp ▸ mem_filter.mpr ⟨hi, h0⟩)
        have hsum_f6 : ∑ v ∈ B, (rem v + (forbid v).card) = 24 := by
          calc ∑ v ∈ B, (rem v + (forbid v).card) = ∑ _v ∈ B, 6 := sum_congr rfl hB_slack0
            _ = 24 := by rw [sum_const, smul_eq_mul, hB4]
        omega
      obtain ⟨i0, hi0⟩ := hne0
      have hi0_0 : (tOf i0 ∩ B).card = 0 := (mem_filter.mp hi0).2
      have hsub : tOf i0 ∩ Vout ⊆ Vout \ B := fun z hz =>
        mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun hzB => by have := card_pos.mpr ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).1, hzB⟩⟩; omega⟩
      have heq : tOf i0 ∩ Vout = Vout \ B := eq_of_subset_of_card_le hsub (by rw [hVB_c]; exact ht_ge2 _ (htOf_Out i0))
      exact ⟨tOf i0, htOf_Out i0, heq.trans hVB_eq⟩
    obtain ⟨t0, ht0Out, ht0_V⟩ := hex_t0
    exact fano_out6_load_B4_contra Vout Out hOut6 hlin_Out ht_ge2 d3 hd_Out_eq h s hhV hhs hdh_ge3 hdh_le4
      B U2 hB4 hB_sub_Vout hVB_eq hs_nB hB_d2 hU2_B_ge3
      (fun u hu => hu2_1 u (mem_inter.mp hu).2)
      (fun u hu => hu2_3 u (mem_inter.mp hu).2 h hhV)
      (fun u hu => hu2_4 u (mem_inter.mp hu).2 h hhV)
      t0 ht0Out ht0_V
  · -- CASE B.card = 5: B = act, H.card = 1
    have hact5 : act.card = 5 := by have := card_le_card hB_sub_act; have := card_pos.mpr hH_pos; omega
    have hH1 : H.card = 1 := by omega
    have hB_eq_act : B = act := eq_of_subset_of_card_le hB_sub_act (by omega)
    obtain ⟨h, hh_eq⟩ := card_eq_one.mp hH1
    have hhH : h ∈ H := hh_eq ▸ mem_singleton_self h
    have hhV : h ∈ Vout := hH_sub_Vout hhH
    have hdh_ge3 : 3 ≤ d3 h := hH_d _ (hhH)
    have hdh_le4 : d3 h ≤ 4 := hd4 h hhV
    have hsum_tB_ge : 2 * R.card - (R.filter fun i => h ∈ tOf i).card ≤ ∑ i ∈ R, (tOf i ∩ B).card := by
      have h1 : ∀ i ∈ R, 2 ≤ (tOf i ∩ B).card + (if h ∈ tOf i then 1 else 0) := by
        intro i _
        have hsub : tOf i ∩ Vout ⊆ (tOf i ∩ B) ∪ (if h ∈ tOf i then {h} else ∅) := by
          intro z hz
          have hzt := (mem_inter.mp hz).1; have hzV := (mem_inter.mp hz).2
          by_cases hzh : z = h
          · rw [hzh] at hzt ⊢; exact mem_union_right _ (by rw [if_pos hzt]; exact mem_singleton_self h)
          · refine mem_union_left _ (mem_inter.mpr ⟨hzt, hB_eq_act.symm ▸ ?_⟩)
            exact (mem_union.mp (hH_act_part.1.symm ▸ hzV)).resolve_left fun hzH => hzh (mem_singleton.mp (hh_eq ▸ hzH))
        have hc := (ht_ge2 (tOf i) (htOf_Out i)).trans ((card_le_card hsub).trans (card_union_le _ _))
        by_cases hht : h ∈ tOf i
        · rw [if_pos hht] at hc ⊢; rw [card_singleton] at hc; omega
        · rw [if_neg hht] at hc ⊢; rw [card_empty] at hc; omega
      have hsum := sum_le_sum h1
      rw [sum_const, smul_eq_mul, sum_add_distrib, ← card_filter] at hsum; omega
    have hRh_le : (R.filter fun i => h ∈ tOf i).card ≤ min R.card (d3 h) := by
      refine le_min (card_le_card (filter_subset _ R)) ?_
      have himg : (R.filter fun i => h ∈ tOf i).image tOf ⊆ Out.filter fun t => h ∈ t := by
        intro t ht; rcases mem_image.mp ht with ⟨i, hi, rfl⟩
        exact mem_filter.mpr ⟨htOf_Out i, (mem_filter.mp hi).2⟩
      rw [← hd_Out_eq h hhV, ← card_image_of_injective _ htOf_inj]; exact card_le_card himg
    let slack : Fin 13 → ℕ := fun v => 6 - (rem v + (forbid v).card)
    have hslack_bound : 1 + ∑ v ∈ act, slack v ≤ (R.filter fun i => h ∈ tOf i).card := by
      have h1 : ∀ v ∈ B, (Sch v ∩ R).card + (forbid v ∩ R).card + slack v ≤ R.card := fun v hv => by
        have hc := hcut_v v hv; have hf := hfeas_v v; dsimp only [slack]; omega
      have hsum := sum_le_sum h1
      rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, hB5, hB_eq_act] at hsum
      rw [hB_eq_act] at hsum_R_eq_B hforb_R_ge hsum_tB_ge
      omega
    have hsl_d0 : ∀ v ∈ D0, 1 ≤ slack v := fun v hv => by
      have hvV : v ∈ Vout := hD0_V _ (hv)
      have hdv0 : d3 v = 0 := hD0_d _ (hv)
      have hvact : v ∈ act := hact_def.symm ▸ mem_filter.mpr ⟨hvV, by omega⟩
      have hf0 := hforb_d0 v hv
      have hvA : v ∈ A_last := hD01_A v hvV (by omega)
      have hvs : v = s := by
        by_contra hne
        have hds0 : d3 s = 0 := by have := hs_min v hvact; omega
        have hsub : ({v, s} : Finset _) ⊆ D0 := insert_subset hv (singleton_subset_iff.mpr (hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, hds0⟩))
        have := card_le_card hsub; rw [card_pair hne] at this; omega
      dsimp only [slack]; rw [hrem_def v, if_pos hvact, if_pos hvs, if_pos hvA, hdv0]; omega
    have hsl_d1 : ∀ v ∈ D1, (if v = s then 2 else 1) ≤ slack v := fun v hv => by
      have hvV : v ∈ Vout := hD1_V _ (hv)
      have hdv1 : d3 v = 1 := hD1_d _ (hv)
      have hvact : v ∈ act := hact_def.symm ▸ mem_filter.mpr ⟨hvV, by omega⟩
      have hf1 := hforb_d1_H1 hH1 v hv
      have hvA : v ∈ A_last := hD01_A v hvV (by omega)
      dsimp only [slack]; rw [hrem_def v, if_pos hvact, if_pos hvA, hdv1]; split_ifs <;> omega
    have hsl_d2_good : ∀ v ∈ D2, v ∈ A_last → v ∉ U2 → (if v = s then 2 else 1) ≤ slack v := fun v hv hvA hnu => by
      have hvV : v ∈ Vout := hD2_V _ (hv)
      have hdv2 : d3 v = 2 := hD2_d _ (hv)
      have hvact : v ∈ act := hact_def.symm ▸ mem_filter.mpr ⟨hvV, by omega⟩
      have hf3 := hforb_d2_nU2 v hv hnu
      dsimp only [slack]; rw [hrem_def v, if_pos hvact, if_pos hvA, hdv2]; split_ifs <;> omega
    have hsl_s : 1 ≤ slack s := by dsimp only [slack]; omega
    have hact_part : D0 ∪ D1 ∪ D2 = act ∧ Disjoint D0 D1 ∧ Disjoint (D0 ∪ D1) D2 := by
      refine ⟨?_, Finset.disjoint_left.mpr fun v h0 h1 => by
          have := hD0_d _ (h0); have := hD1_d _ (h1); omega,
        Finset.disjoint_left.mpr fun v h01 h2 => by
          have := hD2_d _ (h2)
          rcases mem_union.mp h01 with h0 | h1
          · have := hD0_d _ (h0); omega
          · have := hD1_d _ (h1); omega⟩
      ext v; rw [hD0_def, hD1_def, hD2_def, hact_def]; simp only [mem_union, mem_filter]; constructor
      · rintro ((⟨hv, h0⟩ | ⟨hv, h1⟩) | ⟨hv, h2⟩) <;> exact ⟨hv, by omega⟩
      · rintro ⟨hv, hd⟩; have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
        rcases this with h0 | h1 | h2
        · exact Or.inl (Or.inl ⟨hv, h0⟩)
        · exact Or.inl (Or.inr ⟨hv, h1⟩)
        · exact Or.inr ⟨hv, h2⟩
    have hact_c_sum : D0.card + D1.card + D2.card = 5 := by
      have h1 := card_union_of_disjoint hact_part.2.2
      rw [hact_part.1, card_union_of_disjoint hact_part.2.1, hact5] at h1; omega
    have hsum_act_d3 : ∑ v ∈ act, d3 v = D1.card + 2 * D2.card := by
      rw [← hact_part.1, sum_union hact_part.2.2, sum_union hact_part.2.1]
      have h0 : ∑ v ∈ D0, d3 v = 0 := sum_eq_zero fun v hv => hD0_d _ (hv)
      have h1 : ∑ v ∈ D1, d3 v = D1.card := by
        calc ∑ v ∈ D1, d3 v = ∑ _v ∈ D1, 1 := sum_congr rfl fun v hv => hD1_d _ (hv)
          _ = D1.card := by rw [sum_const, smul_eq_mul, mul_one]
      have h2 : ∑ v ∈ D2, d3 v = 2 * D2.card := by
        calc ∑ v ∈ D2, d3 v = ∑ _v ∈ D2, 2 := sum_congr rfl fun v hv => hD2_d _ (hv)
          _ = 2 * D2.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    have hdh_cases : d3 h = 4 ∨ d3 h = 3 := by omega
    rcases hdh_cases with hdh4 | hdh3
    · -- d3 h = 4: K = D2 ∩ Nh has card >= 4 - D1.card, none in U2 -> sum slack >= 4 -> 5 <= 4, contradiction!
      let Oh := Out.filter fun t => h ∈ t
      have hOh4 : Oh.card = 4 := by rw [hd_Out_eq h hhV, hdh4]
      let Nh := act.filter fun x => ∃ t ∈ Oh, x ∈ t
      have hNh_ge4 : 4 ≤ Nh.card := by
        have hother : ∀ t ∈ Oh, ∃ x ∈ act, x ∈ t := by
          intro t ht; have htOut := (mem_filter.mp ht).1; have hht := (mem_filter.mp ht).2
          have h1 : 1 ≤ ((t ∩ Vout).erase h).card := by
            rw [card_erase_of_mem (mem_inter.mpr ⟨hht, hhV⟩)]; have := ht_ge2 t htOut; omega
          obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < ((t ∩ Vout).erase h).card)
          have hxh : x ≠ h := (mem_erase.mp hx).1
          have hxt : x ∈ t := (mem_inter.mp (mem_erase.mp hx).2).1
          have hxV : x ∈ Vout := (mem_inter.mp (mem_erase.mp hx).2).2
          have hxact : x ∈ act := (mem_union.mp (hH_act_part.1.symm ▸ hxV)).resolve_left fun hxH => hxh (mem_singleton.mp (hh_eq ▸ hxH))
          exact ⟨x, hxact, hxt⟩
        let f : Finset (Fin 13) → Fin 13 := fun t => if ht : t ∈ Oh then (hother t ht).choose else h
        have hsub : Oh.image f ⊆ Nh := by
          intro x hx; rcases mem_image.mp hx with ⟨t, ht, rfl⟩
          simp only [f, dif_pos ht]; exact mem_filter.mpr ⟨(hother t ht).choose_spec.1, t, ht, (hother t ht).choose_spec.2⟩
        have hinj : Set.InjOn f (Oh : Set (Finset (Fin 13))) := by
          intro t₁ ht₁ t₂ ht₂ heq
          have h1 : t₁ ∈ Oh := ht₁; have h2 : t₂ ∈ Oh := ht₂
          simp only [f, dif_pos h1, dif_pos h2] at heq
          set x := (hother t₁ h1).choose
          have hxh : x ≠ h := fun heq' => by have := hact_d x (hother t₁ h1).choose_spec.1; rw [heq'] at this; omega
          have hxt1 := (hother t₁ h1).choose_spec.2; have hxt2 : x ∈ t₂ := heq ▸ (hother t₂ h2).choose_spec.2
          by_contra hne
          have hlin' := hlin_Out t₁ (mem_filter.mp h1).1 t₂ (mem_filter.mp h2).1 hne
          have hsub2 : ({h, x} : Finset _) ⊆ t₁ ∩ t₂ :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxt1, hxt2⟩))
          have hc := card_le_card hsub2; rw [card_pair hxh.symm] at hc; omega
        calc 4 = Oh.card := hOh4.symm
          _ = (Oh.image f).card := (card_image_of_injOn hinj).symm
          _ ≤ Nh.card := card_le_card hsub
      let K := D2 ∩ Nh
      have hK_ge : 4 - D1.card ≤ K.card := by
        have hsub : Nh ⊆ D1 ∪ K := by
          intro x hx; have hxact := (mem_filter.mp hx).1
          obtain ⟨t, htOh, hxt⟩ := (mem_filter.mp hx).2
          have hxV := hact_sub_Vout hxact
          have hdx_pos : 1 ≤ d3 x := by rw [← hd_Out_eq x hxV]; exact card_pos.mpr ⟨t, mem_filter.mpr ⟨(mem_filter.mp htOh).1, hxt⟩⟩
          have hdx_le2 : d3 x ≤ 2 := hact_d _ (hxact)
          by_cases h1 : d3 x = 1
          · exact mem_union_left _ (hD1_def.symm ▸ mem_filter.mpr ⟨hxV, h1⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hD2_def.symm ▸ mem_filter.mpr ⟨hxV, by omega⟩, hx⟩)
        have := (card_le_card hsub).trans (card_union_le D1 K); omega
      have hK_nU2 : ∀ v ∈ K, v ∉ U2 := fun v hv hvU2 => by
        obtain ⟨t, htOh, hvt⟩ := (mem_filter.mp (mem_inter.mp hv).2).2
        have hle3 := hu2_3 v hvU2 h hhV ⟨t, (mem_filter.mp htOh).1, hvt, (mem_filter.mp htOh).2⟩
        rw [hd_Out_eq h hhV, hdh4] at hle3; omega
      have hKA_ge : 3 - D1.card ≤ (K ∩ A_last).card := by
        have hsub : K \ A_last ⊆ act \ A_last := sdiff_subset_sdiff (inter_subset_right.trans (filter_subset _ act)) Subset.rfl
        have hc1 := card_le_card hsub
        rw [card_sdiff_of_subset hA_sub, hA_card, hact5] at hc1
        have hsd := card_sdiff_add_card_inter K A_last; omega
      have hsum_sl_ge4 : 4 ≤ ∑ v ∈ act, slack v := by
        rw [← hact_part.1, sum_union hact_part.2.2, sum_union hact_part.2.1]
        have hsum_D0 : D0.card ≤ ∑ v ∈ D0, slack v := by
          calc D0.card = ∑ _v ∈ D0, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ v ∈ D0, slack v := sum_le_sum hsl_d0
        have hsum_D1 : D1.card + (if s ∈ D1 then 1 else 0) ≤ ∑ v ∈ D1, slack v := by
          have h1 := sum_le_sum hsl_d1
          have h2 : ∑ v ∈ D1, (if v = s then 2 else 1) = D1.card + (if s ∈ D1 then 1 else 0) := by
            have h3 : ∑ v ∈ D1, (if v = s then 2 else 1) = ∑ v ∈ D1, (1 + if v = s then 1 else 0) :=
              sum_congr rfl fun v _ => by split_ifs <;> omega
            rw [h3, sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter]
            by_cases hs1 : s ∈ D1
            · rw [if_pos hs1]; have : D1.filter (fun v => v = s) = {s} := by ext v; simp; exact fun h => h ▸ hs1
              rw [this, card_singleton]
            · rw [if_neg hs1]; have : D1.filter (fun v => v = s) = ∅ := by ext v; simp; intro h heq; exact hs1 (heq ▸ h)
              rw [this, card_empty]
          omega
        have hsum_D2 : (K ∩ A_last).card + (if s ∈ D2 then 1 else 0) ≤ ∑ v ∈ D2, slack v := by
          have hsub : K ∩ A_last ⊆ D2 := inter_subset_left.trans inter_subset_left
          by_cases hs2 : s ∈ D2
          · rw [if_pos hs2]
            by_cases hsKA : s ∈ K ∩ A_last
            · have h1 : ∑ v ∈ K ∩ A_last, (if v = s then 2 else 1) ≤ ∑ v ∈ K ∩ A_last, slack v :=
                sum_le_sum fun v hv => hsl_d2_good v (hsub hv) (mem_inter.mp hv).2 (hK_nU2 v (mem_inter.mp hv).1)
              have h2 : ∑ v ∈ K ∩ A_last, (if v = s then 2 else 1) = (K ∩ A_last).card + 1 := by
                have h3 : ∑ v ∈ K ∩ A_last, (if v = s then 2 else 1) = ∑ v ∈ K ∩ A_last, (1 + if v = s then 1 else 0) :=
                  sum_congr rfl fun v _ => by split_ifs <;> omega
                rw [h3, sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter]
                have : (K ∩ A_last).filter (fun v => v = s) = {s} := by
                  ext v; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hsKA, h⟩⟩
                rw [this, card_singleton]
              have h3 := sum_le_sum_of_subset (f := slack) hsub; omega
            · have hsub2 : insert s (K ∩ A_last) ⊆ D2 := insert_subset hs2 hsub
              have h1 : (insert s (K ∩ A_last)).card ≤ ∑ v ∈ insert s (K ∩ A_last), slack v := by
                calc (insert s (K ∩ A_last)).card = ∑ _v ∈ insert s (K ∩ A_last), 1 := by rw [sum_const, smul_eq_mul, mul_one]
                  _ ≤ _ := sum_le_sum fun v hv => by
                      rcases mem_insert.mp hv with rfl | hvKA
                      · exact hsl_s
                      · have := hsl_d2_good v (hsub hvKA) (mem_inter.mp hvKA).2 (hK_nU2 v (mem_inter.mp hvKA).1)
                        split_ifs at this <;> omega
              rw [card_insert_of_notMem hsKA] at h1
              have h2 := sum_le_sum_of_subset (f := slack) hsub2; omega
          · rw [if_neg hs2]
            calc (K ∩ A_last).card = ∑ _v ∈ K ∩ A_last, 1 := by rw [sum_const, smul_eq_mul, mul_one]
              _ ≤ ∑ v ∈ K ∩ A_last, slack v := sum_le_sum fun v hv => by
                  have := hsl_d2_good v (hsub hv) (mem_inter.mp hv).2 (hK_nU2 v (mem_inter.mp hv).1)
                  split_ifs at this <;> omega
              _ ≤ ∑ v ∈ D2, slack v := sum_le_sum_of_subset hsub
        have hs_mem : s ∈ D0 ∨ s ∈ D1 ∨ s ∈ D2 := by
          rcases mem_union.mp (hact_part.1.symm ▸ hs_act) with h01 | h2
          · rcases mem_union.mp h01 with h0 | h1; exact Or.inl h0; exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        have hHsum4 : ∑ v ∈ H, d3 v = 4 := by rw [hh_eq, sum_singleton, hdh4]
        rcases hs_mem with hs0 | hs1 | hs2
        · have hD0_ge1 : 1 ≤ D0.card := card_pos.mpr ⟨s, hs0⟩; omega
        · rw [if_pos hs1] at hsum_D1; omega
        · rw [if_pos hs2] at hsum_D2; omega
      omega
    · -- d3 h = 3
      have hH_sum3 : ∑ v ∈ H, d3 v = 3 := by rw [hh_eq, sum_singleton, hdh3]
      have hD0_0 : D0.card = 0 := by omega
      have hD1_cases : D1.card = 1 ∨ D1.card = 0 := by omega
      rcases hD1_cases with hD1_1 | hD1_0
      · -- (3, 1, 2, 2, 2, 2)
        have hsD1 : s ∈ D1 := by
          obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < D1.card)
          have hzact : z ∈ act := hact_def.symm ▸ mem_filter.mpr ⟨hD1_V _ (hz), by have := hD1_d _ (hz); omega⟩
          have hds1 : d3 s ≤ 1 := (hs_min z hzact).trans (le_of_eq (hD1_d _ hz))
          have hds_ne0 : d3 s ≠ 0 := fun h0 => by
            have : s ∈ D0 := hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, h0⟩
            have := card_pos.mpr ⟨s, this⟩; omega
          exact hD1_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩
        have hsl_s2 : 2 ≤ slack s := by have := hsl_d1 s hsD1; rw [if_pos rfl] at this; exact this
        have hsum_sl_ge2 : 2 ≤ ∑ v ∈ act, slack v := by
          have := single_le_sum (f := slack) (fun _ _ => Nat.zero_le _) hs_act; omega
        have hRh3 : (R.filter fun i => h ∈ tOf i).card = 3 := by omega
        have hsum_sl_eq2 : ∑ v ∈ act, slack v = 2 := by omega
        have hsum_rem12 : ∑ v : Fin 13, rem v = 12 := by
          have hsum_act : ∑ v : Fin 13, rem v = ∑ v ∈ act, rem v := by
            rw [← sum_subset (subset_univ act)]; intro v _ hvn; rw [hrem_def v, if_neg hvn]
          rw [hsum_act]
          have hadd : ∑ v ∈ act, (rem v + 2 * d3 v + (if v = s then 1 else 0) + (if v ∈ A_last then 1 else 0)) =
              ∑ _v ∈ act, 7 := sum_congr rfl fun v hv => by
            have hdv : d3 v ≤ 2 := hact_d _ (hv)
            rw [hrem_def v, if_pos hv]; split_ifs <;> omega
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hadd
          have hs1 : (∑ v ∈ act, if v = s then 1 else 0) = 1 := by
            rw [← card_filter]; have : act.filter (fun v => v = s) = {s} := by ext v; simp; exact fun h => h ▸ hs_act
            rw [this, card_singleton]
          have hA1 : (∑ v ∈ act, if v ∈ A_last then 1 else 0) = A_last.card := by
            rw [← card_filter]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA_sub h
          rw [hs1, hA1, hA_card, hact5, hsum_act_d3] at hadd; omega
        have hR_le_tot : ∑ i ∈ R, (univ.filter fun v => i ∈ Sch v).card ≤ ∑ i : Fin 6, (univ.filter fun v => i ∈ Sch v).card :=
          sum_le_sum_of_subset (subset_univ R)
        have hR3 : R.card = 3 := by omega
        have hD2A_sub_U2 : D2 ∩ A_last ⊆ U2 := by
          intro v hv
          have hvD2 := (mem_inter.mp hv).1; have hvA := (mem_inter.mp hv).2
          have hvs : v ≠ s := fun heq => by
            have := hD2_d _ (hvD2); have := hD1_d _ (hsD1); rw [heq] at *; omega
          by_contra hnu
          have hsl1 : 1 ≤ slack v := by have := hsl_d2_good v hvD2 hvA hnu; rw [if_neg hvs] at this; exact this
          have hsub : ({s, v} : Finset _) ⊆ act := insert_subset hs_act (singleton_subset_iff.mpr (hA_sub hvA))
          have h1 := sum_le_sum_of_subset (f := slack) hsub; rw [sum_pair hvs.symm] at h1; omega
        have hD2A_c3 : (D2 ∩ A_last).card = 3 := by
          have heq : D2 ∩ A_last = A_last.erase s := by
            ext v; simp only [mem_inter, mem_erase]; constructor
            · rintro ⟨hv2, hvA⟩
              exact ⟨fun heq => by have := hD2_d _ (hv2); have := hD1_d _ (hsD1); rw [heq] at *; omega, hvA⟩
            · rintro ⟨hvs, hvA⟩
              have hvact := hA_sub hvA; have hvV := hact_sub_Vout hvact; have hdv := hact_d _ (hvact)
              have hne0 : d3 v ≠ 0 := fun h0 => by have : v ∈ D0 := hD0_def.symm ▸ mem_filter.mpr ⟨hvV, h0⟩; have := card_pos.mpr ⟨v, this⟩; omega
              have hne1 : d3 v ≠ 1 := fun h1 => by
                have hsub : ({v, s} : Finset _) ⊆ D1 := insert_subset (hD1_def.symm ▸ mem_filter.mpr ⟨hvV, h1⟩) (singleton_subset_iff.mpr hsD1)
                have := card_le_card hsub; rw [card_pair hvs] at this; omega
              exact ⟨hD2_def.symm ▸ mem_filter.mpr ⟨hvV, by omega⟩, hvA⟩
          rw [heq, card_erase_of_mem hs_A, hA_card, hact5]; omega
        have hvout_c1 : (act \ A_last).card = 1 := by rw [card_sdiff_of_subset hA_sub, hA_card, hact5]; omega
        obtain ⟨v_out, hvout_eq⟩ := card_eq_one.mp hvout_c1
        have hvout_sd : v_out ∈ act \ A_last := hvout_eq ▸ mem_singleton_self v_out
        have hvout_act : v_out ∈ act := (mem_sdiff.mp hvout_sd).1
        have hvout_nA : v_out ∉ A_last := (mem_sdiff.mp hvout_sd).2
        have hvout_s : v_out ≠ s := fun heq => hvout_nA (heq ▸ hs_A)
        have hvout_d2 : d3 v_out = 2 := by
          have hvV := hact_sub_Vout hvout_act; have hdv := hact_d _ (hvout_act)
          have hne0 : d3 v_out ≠ 0 := fun h0 => by have : v_out ∈ D0 := hD0_def.symm ▸ mem_filter.mpr ⟨hvV, h0⟩; have := card_pos.mpr ⟨v_out, this⟩; omega
          have hne1 : d3 v_out ≠ 1 := fun h1 => by
            have hsub : ({v_out, s} : Finset _) ⊆ D1 := insert_subset (hD1_def.symm ▸ mem_filter.mpr ⟨hvV, h1⟩) (singleton_subset_iff.mpr hsD1)
            have := card_le_card hsub; rw [card_pair hvout_s] at this; omega
          omega
        have hsch_s : (Sch s ∩ R).card + (forbid s ∩ R).card ≤ 1 := by
          have := hcut_v s (hB_eq_act.symm ▸ hs_act); dsimp only [slack] at hsl_s2; omega
        have hsch_vo : (Sch v_out ∩ R).card + (forbid v_out ∩ R).card ≤ 3 := by
          have := hcut_v v_out (hB_eq_act.symm ▸ hvout_act); have := hfeas_v v_out; omega
        have hsch_d2a : ∀ v ∈ D2 ∩ A_last, (Sch v ∩ R).card ≤ 2 := fun v hv => by
          have hvs : v ≠ s := fun heq => by have := hD2_d _ ((mem_inter.mp hv).1); have := hD1_d _ (hsD1); rw [heq] at *; omega
          have hle : (Sch v ∩ R).card ≤ (Sch v).card := card_le_card inter_subset_left
          rw [hSch_c v, hrem_def v, if_pos (hA_sub (mem_inter.mp hv).2), if_neg hvs, if_pos (mem_inter.mp hv).2,
            hD2_d _ ((mem_inter.mp hv).1)] at hle; omega
        have hact_split : act = insert s (insert v_out (D2 ∩ A_last)) := by
          ext v; simp only [mem_insert, mem_inter]; constructor
          · intro hv
            by_cases hvA : v ∈ A_last
            · by_cases hvs : v = s
              · exact Or.inl hvs
              · refine Or.inr (Or.inr ⟨?_, hvA⟩)
                have hvV := hact_sub_Vout hv; have hdv := hact_d _ (hv)
                have hne0 : d3 v ≠ 0 := fun h0 => by have : v ∈ D0 := hD0_def.symm ▸ mem_filter.mpr ⟨hvV, h0⟩; have := card_pos.mpr ⟨v, this⟩; omega
                have hne1 : d3 v ≠ 1 := fun h1 => by
                  have hsub : ({v, s} : Finset _) ⊆ D1 := insert_subset (hD1_def.symm ▸ mem_filter.mpr ⟨hvV, h1⟩) (singleton_subset_iff.mpr hsD1)
                  have := card_le_card hsub; rw [card_pair hvs] at this; omega
                exact hD2_def.symm ▸ mem_filter.mpr ⟨hvV, by omega⟩
            · exact Or.inr (Or.inl (mem_singleton.mp (hvout_eq ▸ mem_sdiff.mpr ⟨hv, hvA⟩)))
          · rintro (rfl | rfl | ⟨_, hvA⟩); exact hs_act; exact hvout_act; exact hA_sub hvA
        have hs_nmem : s ∉ insert v_out (D2 ∩ A_last) := by
          simp only [mem_insert, mem_inter, not_or]; refine ⟨hvout_s.symm, fun h => ?_⟩
          have := hD2_d _ (h.1); have := hD1_d _ (hsD1); omega
        have hvo_nmem : v_out ∉ D2 ∩ A_last := fun h => hvout_nA (mem_inter.mp h).2
        have hsum_act_R : ∑ v ∈ act, (Sch v ∩ R).card = (Sch s ∩ R).card + (Sch v_out ∩ R).card + ∑ v ∈ D2 ∩ A_last, (Sch v ∩ R).card := by
          rw [hact_split, sum_insert hs_nmem, sum_insert hvo_nmem]; ring
        have hsum_d2a_le6 : ∑ v ∈ D2 ∩ A_last, (Sch v ∩ R).card ≤ 6 := by
          calc ∑ v ∈ D2 ∩ A_last, (Sch v ∩ R).card ≤ ∑ _v ∈ D2 ∩ A_last, 2 := sum_le_sum hsch_d2a
            _ = 6 := by rw [sum_const, smul_eq_mul, hD2A_c3]
        have hfs0 : (forbid s ∩ R).card = 0 := by rw [hB_eq_act] at hsum_R_eq_B; omega
        have hfvo0 : (forbid v_out ∩ R).card = 0 := by rw [hB_eq_act] at hsum_R_eq_B; omega
        have hR_all_h : ∀ i ∈ R, h ∈ tOf i := fun i hi => by
          have heq : R.filter (fun j => h ∈ tOf j) = R := eq_of_subset_of_card_le (filter_subset _ R) (by omega)
          rw [← heq] at hi; exact (mem_filter.mp hi).2
        have hR_img_Oh : R.image tOf = Out.filter fun t => h ∈ t :=
          eq_of_subset_of_card_le (fun t ht => by rcases mem_image.mp ht with ⟨i, hi, rfl⟩; exact mem_filter.mpr ⟨htOf_Out i, hR_all_h i hi⟩)
            (by rw [card_image_of_injective _ htOf_inj, hR3, hd_Out_eq h hhV, hdh3])
        have hOh_avoid : ∀ t ∈ Out, h ∈ t → s ∉ t ∧ v_out ∉ t := fun t htOut hht => by
          obtain ⟨i, hiR, rfl⟩ := mem_image.mp (hR_img_Oh.symm ▸ mem_filter.mpr ⟨htOut, hht⟩)
          refine ⟨fun hst => ?_, fun hvot => ?_⟩
          · have := card_pos.mpr ⟨i, mem_inter.mpr ⟨hmem_tOf_forb s (hact_sub_Vout hs_act) i hst, hiR⟩⟩; omega
          · have := card_pos.mpr ⟨i, mem_inter.mpr ⟨hmem_tOf_forb v_out (hact_sub_Vout hvout_act) i hvot, hiR⟩⟩; omega
        have hvoh : v_out ≠ h := fun heq => by rw [heq] at hvout_d2; omega
        exact fano_out6_load_B5_dh3_d1_contra Vout Out hlin_Out ht_ge2 d3 hd_Out_eq h s v_out hhV (hact_sub_Vout hvout_act)
          hdh3 hvout_d2 hvoh (D2 ∩ A_last) hD2A_c3
          (fun u hu heq => by have := hD2_d _ ((mem_inter.mp hu).1); rw [heq] at this; omega)
          hvo_nmem
          (fun u hu => by
            rcases mem_union.mp (hH_act_part.1.symm ▸ hu) with huH | huact
            · exact Or.inl (mem_singleton.mp (hh_eq ▸ huH))
            · have hm := hact_split ▸ huact
              rcases mem_insert.mp hm with h1 | h1
              · exact Or.inr (Or.inl h1)
              · rcases mem_insert.mp h1 with h2 | h2; exact Or.inr (Or.inr (Or.inl h2)); exact Or.inr (Or.inr (Or.inr h2)))
          hOh_avoid
          (fun u hu => hu2_4 u (hD2A_sub_U2 hu) h hhV)
      · -- (3, 2, 2, 2, 2, 2)
        have hD2_eq_act : D2 = act := by
          have hsub : D2 ⊆ act := fun v hv => hact_def.symm ▸ mem_filter.mpr ⟨hD2_V _ (hv), by have := hD2_d _ (hv); omega⟩
          exact eq_of_subset_of_card_le hsub (by omega)
        have hsum_rem10 : ∑ v : Fin 13, rem v = 10 := by
          have hsum_act : ∑ v : Fin 13, rem v = ∑ v ∈ act, rem v := by
            rw [← sum_subset (subset_univ act)]; intro v _ hvn; rw [hrem_def v, if_neg hvn]
          rw [hsum_act]
          have hadd : ∑ v ∈ act, (rem v + 2 * d3 v + (if v = s then 1 else 0) + (if v ∈ A_last then 1 else 0)) =
              ∑ _v ∈ act, 7 := sum_congr rfl fun v hv => by
            have hdv : d3 v ≤ 2 := hact_d _ (hv)
            rw [hrem_def v, if_pos hv]; split_ifs <;> omega
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hadd
          have hs1 : (∑ v ∈ act, if v = s then 1 else 0) = 1 := by
            rw [← card_filter]; have : act.filter (fun v => v = s) = {s} := by ext v; simp; exact fun h => h ▸ hs_act
            rw [this, card_singleton]
          have hA1 : (∑ v ∈ act, if v ∈ A_last then 1 else 0) = A_last.card := by
            rw [← card_filter]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA_sub h
          rw [hs1, hA1, hA_card, hact5, hsum_act_d3] at hadd; omega
        have hex_t3 : ∃ t3 ∈ Out, 3 ≤ (t3 ∩ Vout).card := by
          by_contra hall; push Not at hall
          have h12 : ∑ v ∈ Vout, d3 v = 12 := by
            calc ∑ v ∈ Vout, d3 v
                = ∑ v ∈ Vout, (Out.filter fun t => v ∈ t).card := sum_congr rfl fun v hv => (hd_Out_eq v hv).symm
              _ = ∑ v ∈ Vout, ∑ t ∈ Out, if v ∈ t then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
              _ = ∑ t ∈ Out, ∑ v ∈ Vout, if v ∈ t then 1 else 0 := sum_comm
              _ = ∑ t ∈ Out, (t ∩ Vout).card := sum_congr rfl fun t _ => by
                    rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
              _ = ∑ _t ∈ Out, 2 := sum_congr rfl fun t ht => by have := hall t ht; have := ht_ge2 t ht; omega
              _ = 12 := by rw [sum_const, smul_eq_mul, hOut6]
          omega
        obtain ⟨t3, ht3Out, ht3_ge3⟩ := hex_t3
        have ht3_nU2 : ∀ v ∈ t3 ∩ act, v ∉ U2 := fun v hv hvU2 => by
          have := hu2_1 v hvU2 t3 ht3Out (mem_inter.mp hv).1; omega
        have ht3_act_ge2 : 2 ≤ (t3 ∩ act).card := by
          have hsub : (t3 ∩ Vout).erase h ⊆ t3 ∩ act := fun z hz => by
            have hzh : z ≠ h := (mem_erase.mp hz).1
            have hzt : z ∈ t3 := (mem_inter.mp (mem_erase.mp hz).2).1
            have hzV : z ∈ Vout := (mem_inter.mp (mem_erase.mp hz).2).2
            exact mem_inter.mpr ⟨hzt, (mem_union.mp (hH_act_part.1.symm ▸ hzV)).resolve_left fun hH => hzh (mem_singleton.mp (hh_eq ▸ hH))⟩
          have hc := card_le_card hsub
          by_cases hht3 : h ∈ t3
          · rw [card_erase_of_mem (mem_inter.mpr ⟨hht3, hhV⟩)] at hc; omega
          · rw [erase_eq_of_notMem (fun hm => hht3 (mem_inter.mp hm).1)] at hc; omega
        have hvout_c1 : (act \ A_last).card = 1 := by rw [card_sdiff_of_subset hA_sub, hA_card, hact5]; omega
        obtain ⟨v_out, hvout_eq⟩ := card_eq_one.mp hvout_c1
        have hvout_sd : v_out ∈ act \ A_last := hvout_eq ▸ mem_singleton_self v_out
        have hvout_act : v_out ∈ act := (mem_sdiff.mp hvout_sd).1
        have hvout_nA : v_out ∉ A_last := (mem_sdiff.mp hvout_sd).2
        -- Helper: if S2 ⊆ A_last \ U2 has card >= 2, then sum slack >= 3!
        have hsl3_of_sub2 : ∀ S2 : Finset (Fin 13), S2 ⊆ A_last → (∀ v ∈ S2, v ∉ U2) → 2 ≤ S2.card → 3 ≤ ∑ v ∈ act, slack v := by
          intro S2 hS2A hS2nU hS2c
          by_cases hs_S2 : s ∈ S2
          · obtain ⟨u1, hu1⟩ := card_pos.mp (by rw [card_erase_of_mem hs_S2]; omega : 0 < (S2.erase s).card)
            have hu1s : u1 ≠ s := (mem_erase.mp hu1).1
            have hu1S : u1 ∈ S2 := (mem_erase.mp hu1).2
            have hsls2 : 2 ≤ slack s := by have := hsl_d2_good s (hD2_eq_act.symm ▸ hs_act) hs_A (hS2nU s hs_S2); rw [if_pos rfl] at this; exact this
            have hslu1 : 1 ≤ slack u1 := by have := hsl_d2_good u1 (hD2_eq_act.symm ▸ hA_sub (hS2A hu1S)) (hS2A hu1S) (hS2nU u1 hu1S); rw [if_neg hu1s] at this; exact this
            have hsub : ({s, u1} : Finset _) ⊆ act := insert_subset hs_act (singleton_subset_iff.mpr (hA_sub (hS2A hu1S)))
            have hle := sum_le_sum_of_subset (f := slack) hsub; rw [sum_pair hu1s.symm] at hle; omega
          · have hsub : insert s S2 ⊆ act := insert_subset hs_act (hS2A.trans hA_sub)
            have h1 : (insert s S2).card ≤ ∑ v ∈ insert s S2, slack v := by
              calc (insert s S2).card = ∑ _v ∈ insert s S2, 1 := by rw [sum_const, smul_eq_mul, mul_one]
                _ ≤ _ := sum_le_sum fun v hv => by
                    rcases mem_insert.mp hv with rfl | hvS
                    · exact hsl_s
                    · have := hsl_d2_good v (hD2_eq_act.symm ▸ hA_sub (hS2A hvS)) (hS2A hvS) (hS2nU v hvS)
                      split_ifs at this <;> omega
            rw [card_insert_of_notMem hs_S2] at h1
            have hle := sum_le_sum_of_subset (f := slack) hsub; omega
        have ht3_A_pos : ((t3 ∩ act) ∩ A_last).Nonempty := by
          by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
          have hsub : t3 ∩ act ⊆ act \ A_last := fun z hz =>
            mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun hzA => notMem_empty z (hemp ▸ mem_inter.mpr ⟨hz, hzA⟩)⟩
          have := card_le_card hsub; omega
        obtain ⟨u0, hu0⟩ := ht3_A_pos
        have hu0_act : u0 ∈ act := (mem_inter.mp (mem_inter.mp hu0).1).2
        have hu0_A : u0 ∈ A_last := (mem_inter.mp hu0).2
        have hu0_nU2 : u0 ∉ U2 := ht3_nU2 u0 (mem_inter.mp hu0).1
        have hsum_sl_ge2 : 2 ≤ ∑ v ∈ act, slack v := by
          by_cases hus : u0 = s
          · have h2 : 2 ≤ slack s := by have := hsl_d2_good s (hD2_eq_act.symm ▸ hs_act) hs_A (hus ▸ hu0_nU2); rw [if_pos rfl] at this; exact this
            have := single_le_sum (f := slack) (fun _ _ => Nat.zero_le _) hs_act; omega
          · have h1 : 1 ≤ slack u0 := by have := hsl_d2_good u0 (hD2_eq_act.symm ▸ hu0_act) hu0_A hu0_nU2; rw [if_neg hus] at this; exact this
            have hsub : ({s, u0} : Finset _) ⊆ act := insert_subset hs_act (singleton_subset_iff.mpr hu0_act)
            have hle := sum_le_sum_of_subset (f := slack) hsub; rw [sum_pair (Ne.symm hus)] at hle; omega
        have hR_le_tot : ∑ i ∈ R, (univ.filter fun v => i ∈ Sch v).card ≤ ∑ i : Fin 6, (univ.filter fun v => i ∈ Sch v).card :=
          sum_le_sum_of_subset (subset_univ R)
        have hR3 : R.card = 3 := by omega
        have hRh3 : (R.filter fun i => h ∈ tOf i).card = 3 := by omega
        have hsum_sl_eq2 : ∑ v ∈ act, slack v = 2 := by omega
        have hSch_vo_R : (Sch v_out ∩ R).card = 3 := by
          have hrem_vo : rem v_out = 3 := by
            have hvs : v_out ≠ s := fun heq => hvout_nA (heq ▸ hs_A)
            rw [hrem_def v_out, if_pos hvout_act, if_neg hvs, if_neg hvout_nA, hD2_d _ (hD2_eq_act.symm ▸ hvout_act)]
          have hle_all : ∀ v ∈ act, (Sch v ∩ R).card ≤ rem v := fun v _ => by rw [← hSch_c v]; exact card_le_card inter_subset_left
          have hle_vo : (Sch v_out ∩ R).card ≤ 3 := by have := hle_all v_out hvout_act; omega
          have hsp := add_sum_erase act (fun v => (Sch v ∩ R).card) hvout_act
          have hsp2 := add_sum_erase act rem hvout_act
          have hrest : ∑ v ∈ act.erase v_out, (Sch v ∩ R).card ≤ ∑ v ∈ act.erase v_out, rem v :=
            sum_le_sum fun v hv => hle_all v (mem_of_mem_erase hv)
          have hsum_act_rem : ∑ v ∈ act, rem v = 10 := by
            rw [← hsum_rem10, ← sum_subset (subset_univ act)]; intro v _ hvn; rw [hrem_def v, if_neg hvn]
          rw [hB_eq_act] at hsum_R_eq_B; omega
        have hvo_nR : ∀ i ∈ R, v_out ∉ tOf i := fun i hi hvot => by
          have hf := hmem_tOf_forb v_out (hact_sub_Vout hvout_act) i hvot
          have hdisj := Finset.disjoint_left.mp (hSch_disj v_out)
          have hsub : Sch v_out ∩ R ⊆ R.erase i := fun j hj =>
            mem_erase.mpr ⟨fun heq => hdisj (mem_inter.mp hj).1 (heq ▸ hf), (mem_inter.mp hj).2⟩
          have hc := card_le_card hsub; rw [card_erase_of_mem hi, hR3, hSch_vo_R] at hc; omega
        have hvo_in_t3 : v_out ∈ t3 := by
          by_contra hnv
          have hsub_A : t3 ∩ act ⊆ A_last := fun z hz => by
            by_contra hnzA
            exact hnv ((mem_singleton.mp (hvout_eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hz).2, hnzA⟩)) ▸ (mem_inter.mp hz).1)
          have := hsl3_of_sub2 (t3 ∩ act) hsub_A ht3_nU2 ht3_act_ge2; omega
        have hh_in_t3 : h ∈ t3 := by
          by_contra hnh
          have ht3_act_ge3 : 3 ≤ (t3 ∩ act).card := by
            have heq : t3 ∩ Vout = t3 ∩ act := by
              ext z; simp only [mem_inter]; constructor
              · rintro ⟨hzt, hzV⟩
                have hzHa : z ∈ H ∪ act := by rw [hH_act_part.1]; exact hzV
                exact ⟨hzt, (mem_union.mp hzHa).resolve_left fun hzH => hnh ((mem_singleton.mp (by rw [hh_eq] at hzH; exact hzH)) ▸ hzt)⟩
              · rintro ⟨hzt, hzact⟩; exact ⟨hzt, hact_sub_Vout hzact⟩
            rw [← heq]; exact ht3_ge3
          let T2 := (t3 ∩ act).erase v_out
          have hT2_ge2 : 2 ≤ T2.card := by rw [card_erase_of_mem (mem_inter.mpr ⟨hvo_in_t3, hvout_act⟩)]; omega
          have hT2_sub_A : T2 ⊆ A_last := fun z hz => by
            by_contra hnzA
            exact (mem_erase.mp hz).1 (mem_singleton.mp (hvout_eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp (mem_erase.mp hz).2).2, hnzA⟩))
          have := hsl3_of_sub2 T2 hT2_sub_A (fun v hv => ht3_nU2 v (mem_of_mem_erase hv)) hT2_ge2; omega
        have himg_sub : (R.filter fun i => h ∈ tOf i).image tOf ⊆ (Out.filter fun t => h ∈ t).erase t3 := by
          intro t ht; rcases mem_image.mp ht with ⟨i, hi, rfl⟩
          exact mem_erase.mpr ⟨fun heq => hvo_nR i (mem_filter.mp hi).1 (heq ▸ hvo_in_t3), mem_filter.mpr ⟨htOf_Out i, (mem_filter.mp hi).2⟩⟩
        have hc := card_le_card himg_sub
        rw [card_image_of_injective _ htOf_inj, card_erase_of_mem (mem_filter.mpr ⟨ht3Out, hh_in_t3⟩), hd_Out_eq h hhV, hdh3] at hc
        omega



set_option maxHeartbeats 800000 in
/-- Helper for t = 1 Subcase B: when |forbid u1 ∩ forbid u2| >= 2 inside Out \ {tOf c0, tOf c1},
    we get a contradiction with |N3 u ∩ S6 c0| = |N3 u ∩ S6 c1| = 1 for all u ∈ U. -/
private lemma fano_out6_h1_t1_forb2_contra
    (Vout : Finset (Fin 13)) (Out : Finset (Finset (Fin 13)))
    (hOut6 : Out.card = 6)
    (hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1)
    (ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card)
    (d3 : Fin 13 → ℕ)
    (hd_Out_eq : ∀ u ∈ Vout, (Out.filter fun t => u ∈ t).card = d3 u)
    (tOf : Fin 6 → Finset (Fin 13))
    (htOf_Out : ∀ i, tOf i ∈ Out) (htOf_inj : Function.Injective tOf)
    (S6 : Fin 6 → Finset (Fin 13))
    (hS6_tOf : ∀ i, tOf i ⊆ S6 i)
    (hS6_Vout : ∀ i, S6 i ∩ Vout = tOf i ∩ Vout)
    (N3 : Fin 13 → Finset (Fin 13))
    (hN3_mem : ∀ v ∈ Vout, ∀ w : Fin 13, w ∈ N3 v ↔ w ≠ v ∧ ∃ t ∈ Out, v ∈ t ∧ w ∈ t)
    (c0 c1 : Fin 6) (hc01 : c0 ≠ c1)
    (p q r h : Fin 13) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hh_pqr : h ∈ ({p, q, r} : Finset (Fin 13))) (hdh_ge3 : 3 ≤ d3 h)
    (ht0_eq : tOf c0 ∩ Vout = {p, q}) (ht1_eq : tOf c1 ∩ Vout = {p, r})
    (U : Finset (Fin 13)) (hU_c3 : U.card = 3) (hU_sub_Vout : U ⊆ Vout)
    (hVout_eq : Vout = U ∪ {p, q, r}) (hU_disj : Disjoint U {p, q, r})
    (hU_d2 : ∀ u ∈ U, d3 u = 2)
    (hU_nt0 : ∀ u ∈ U, u ∉ tOf c0) (hU_nt1 : ∀ u ∈ U, u ∉ tOf c1)
    (hN_c0_1 : ∀ u ∈ U, (N3 u ∩ S6 c0).card = 1) (hN_c1_1 : ∀ u ∈ U, (N3 u ∩ S6 c1).card = 1)
    (u1 u2 : Fin 13) (hu1U : u1 ∈ U) (hu2U : u2 ∈ U) (hu12 : u1 ≠ u2)
    (forbid : Fin 13 → Finset (Fin 6))
    (hforb_d2_hit : ∀ u ∈ U, ∀ i : Fin 6, u ∉ tOf i → (N3 u ∩ S6 i).Nonempty → i ∉ forbid u)
    (hfc0_1 : c0 ∉ forbid u1) (hfc1_1 : c1 ∉ forbid u1)
    (hfc0_2 : c0 ∉ forbid u2) (hfc1_2 : c1 ∉ forbid u2)
    (hforb_ge2 : 2 ≤ (forbid u1 ∩ forbid u2).card) :
    False := by
  have himg_tOf : Finset.univ.image tOf = Out := eq_of_subset_of_card_le
    (fun x hx => by rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact htOf_Out i)
    (by rw [card_image_of_injective _ htOf_inj, card_univ, Fintype.card_fin, hOut6])
  let Out' := Out \ {tOf c0, tOf c1}
  have hOut'_c : Out'.card = 4 := by
    have hsub : ({tOf c0, tOf c1} : Finset _) ⊆ Out := insert_subset (htOf_Out c0) (singleton_subset_iff.mpr (htOf_Out c1))
    rw [card_sdiff_of_subset hsub, hOut6, card_pair (fun h' => hc01 (htOf_inj h'))]
  -- Pick u3 = unique element of U \ {u1, u2}
  have hu3_c1 : (U \ {u1, u2}).card = 1 := by
    have hsub : ({u1, u2} : Finset _) ⊆ U := insert_subset hu1U (singleton_subset_iff.mpr hu2U)
    rw [card_sdiff_of_subset hsub, hU_c3, card_pair hu12]
  obtain ⟨u3, hu3_eq⟩ := card_eq_one.mp hu3_c1
  have hu3U : u3 ∈ U := (mem_sdiff.mp (hu3_eq ▸ mem_singleton_self u3)).1
  have hu31 : u3 ≠ u1 := fun h' => (mem_sdiff.mp (hu3_eq ▸ mem_singleton_self u3)).2 (h' ▸ by simp)
  have hu32 : u3 ≠ u2 := fun h' => (mem_sdiff.mp (hu3_eq ▸ mem_singleton_self u3)).2 (h' ▸ by simp)
  have hU_eq : U = {u1, u2, u3} := by
    have hsub : ({u1, u2, u3} : Finset _) ⊆ U := insert_subset hu1U (insert_subset hu2U (singleton_subset_iff.mpr hu3U))
    exact (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem (by simp [hu12, hu31.symm]), card_pair hu32.symm, hU_c3])).symm
  -- Helper: if i ∈ forbid u and u ∉ tOf i, then tOf i avoids N3 u!
  have hforb_avoid : ∀ u ∈ U, ∀ i ∈ forbid u, u ∉ tOf i → ∀ z ∈ N3 u, z ∉ tOf i := fun u hu i hi hun z hz hzt =>
    hforb_d2_hit u hu i hun ⟨z, mem_inter.mpr ⟨hz, hS6_tOf i hzt⟩⟩ hi
  -- Helper: u ∈ U has 2 edges in Out'
  have hU_Out'_2 : ∀ u ∈ U, (Out'.filter fun t => u ∈ t).card = 2 := fun u hu => by
    rw [← hU_d2 u hu, ← hd_Out_eq u (hU_sub_Vout hu)]; congr 1; ext t
    simp only [Out', mem_filter, mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨⟨ht, _⟩, hut⟩ => ⟨ht, hut⟩, fun ⟨ht, hut⟩ => ⟨⟨ht, by rintro (rfl | rfl); exact hU_nt0 u hu hut; exact hU_nt1 u hu hut⟩, hut⟩⟩
  -- Helper: p, q ∈ tOf c0 and p, r ∈ tOf c1
  have hp_t0 : p ∈ tOf c0 := (mem_inter.mp (ht0_eq.symm ▸ mem_insert_self p {q})).1
  have hq_t0 : q ∈ tOf c0 := (mem_inter.mp (ht0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self q))).1
  have hp_t1 : p ∈ tOf c1 := (mem_inter.mp (ht1_eq.symm ▸ mem_insert_self p {r})).1
  have hr_t1 : r ∈ tOf c1 := (mem_inter.mp (ht1_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r))).1
  -- Helper: for any u ∈ U, u cannot be adjacent to BOTH p, q (else |N3 u ∩ S6 c0| >= 2) or BOTH p, r!
  have hno_pq : ∀ u ∈ U, ¬ (p ∈ N3 u ∧ q ∈ N3 u) := fun u hu ⟨hp, hq⟩ => by
    have hsub : ({p, q} : Finset _) ⊆ N3 u ∩ S6 c0 :=
      insert_subset (mem_inter.mpr ⟨hp, hS6_tOf c0 hp_t0⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hq, hS6_tOf c0 hq_t0⟩))
    have := card_le_card hsub; rw [card_pair hpq, hN_c0_1 u hu] at this; omega
  have hno_pr : ∀ u ∈ U, ¬ (p ∈ N3 u ∧ r ∈ N3 u) := fun u hu ⟨hp, hr⟩ => by
    have hsub : ({p, r} : Finset _) ⊆ N3 u ∩ S6 c1 :=
      insert_subset (mem_inter.mpr ⟨hp, hS6_tOf c1 hp_t1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hr, hS6_tOf c1 hr_t1⟩))
    have := card_le_card hsub; rw [card_pair hpr, hN_c1_1 u hu] at this; omega
  -- Helper: no u ∈ U can have a non-Vout neighbor f ∈ S6 c_i if it already has a Vout neighbor in tOf c_i!
  have hVF_contra : ∀ (u u' : Fin 13) (c : Fin 6), u ∈ U → u' ∈ U → u ≠ u' → (c = c0 ∨ c = c1) →
      (∀ z ∈ tOf c ∩ Vout, z ∉ N3 u) →
      (∃ z ∈ tOf c ∩ Vout, z ∈ N3 u') →
      (∀ t ∈ Out, u ∈ t → u' ∈ t) → False := by
    intro u u' c hu hu' huu' hc01' hno_u ⟨z, hz_tc, hz_N3u'⟩ hall_share
    have hc1' : (N3 u ∩ S6 c).card = 1 := by rcases hc01' with rfl | rfl; exact hN_c0_1 u hu; exact hN_c1_1 u hu
    have hc1'' : (N3 u' ∩ S6 c).card = 1 := by rcases hc01' with rfl | rfl; exact hN_c0_1 u' hu'; exact hN_c1_1 u' hu'
    obtain ⟨f, hf⟩ := card_pos.mp (by omega : 0 < (N3 u ∩ S6 c).card)
    have hf_N3 := (mem_inter.mp hf).1; have hf_Sc := (mem_inter.mp hf).2
    obtain ⟨hfu, te, hteOut, hute, hfte⟩ := (hN3_mem u (hU_sub_Vout hu) f).mp hf_N3
    have hf_nVout : f ∉ Vout := fun hfV => by
      have hf_tc : f ∈ tOf c ∩ Vout := hS6_Vout c ▸ mem_inter.mpr ⟨hf_Sc, hfV⟩
      exact hno_u f hf_tc hf_N3
    have hfz : f ≠ z := fun heq => hf_nVout (heq ▸ (mem_inter.mp hz_tc).2)
    have hfu' : f ≠ u' := fun heq => hf_nVout (heq ▸ hU_sub_Vout hu')
    have hu'te : u' ∈ te := hall_share te hteOut hute
    have hf_N3u' : f ∈ N3 u' := (hN3_mem u' (hU_sub_Vout hu') f).mpr ⟨hfu', te, hteOut, hu'te, hfte⟩
    have hsub2 : ({z, f} : Finset _) ⊆ N3 u' ∩ S6 c :=
      insert_subset (mem_inter.mpr ⟨hz_N3u', hS6_tOf c (mem_inter.mp hz_tc).1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hf_N3u', hf_Sc⟩))
    have hc2 := card_le_card hsub2; rw [card_pair hfz.symm, hc1''] at hc2; omega
  -- Pick 2 distinct indices ia ≠ ib ∈ forbid u1 ∩ forbid u2 (neither is c0 or c1)
  obtain ⟨ia, hia, ib, hib, hiab⟩ := one_lt_card.mp (by omega : 1 < (forbid u1 ∩ forbid u2).card)
  have hia1 := (mem_inter.mp hia).1; have hia2 := (mem_inter.mp hia).2
  have hib1 := (mem_inter.mp hib).1; have hib2 := (mem_inter.mp hib).2
  -- Case 1: u1 and u2 share an edge t_sh ∈ Out'
  by_cases hsh : ∃ t ∈ Out', u1 ∈ t ∧ u2 ∈ t
  · obtain ⟨t_sh, ht_sh_Out', hu1_sh, hu2_sh⟩ := hsh
    have ht_sh_Out := (mem_sdiff.mp ht_sh_Out').1
    have hu1_N3u2 : u1 ∈ N3 u2 := (hN3_mem u2 (hU_sub_Vout hu2U) u1).mpr ⟨hu12, t_sh, ht_sh_Out, hu2_sh, hu1_sh⟩
    have hu2_N3u1 : u2 ∈ N3 u1 := (hN3_mem u1 (hU_sub_Vout hu1U) u2).mpr ⟨hu12.symm, t_sh, ht_sh_Out, hu1_sh, hu2_sh⟩
    -- Neither u1's other edge nor u2's other edge is in forbid u1 ∩ forbid u2, so at least one of ia, ib gives e4 disjoint from {u1, u2}!
    have hex_e4 : ∃ i4 ∈ forbid u1 ∩ forbid u2, u1 ∉ tOf i4 ∧ u2 ∉ tOf i4 ∧ tOf i4 ∈ Out' := by
      have hnt_sh : ∀ i ∈ forbid u1 ∩ forbid u2, tOf i ≠ t_sh → u1 ∉ tOf i ∧ u2 ∉ tOf i := fun i hi hne => by
        refine ⟨fun hu1i => ?_, fun hu2i => ?_⟩
        · have hu2ni : u2 ∉ tOf i := fun hu2i => by
            have hsub : ({u1, u2} : Finset _) ⊆ tOf i ∩ t_sh :=
              insert_subset (mem_inter.mpr ⟨hu1i, hu1_sh⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu2i, hu2_sh⟩))
            have := (card_le_card hsub).trans (hlin_Out (tOf i) (htOf_Out i) t_sh ht_sh_Out hne); rw [card_pair hu12] at this; omega
          exact hforb_avoid u2 hu2U i (mem_inter.mp hi).2 hu2ni u1 hu1_N3u2 hu1i
        · have hu1ni : u1 ∉ tOf i := fun hu1i => by
            have hsub : ({u1, u2} : Finset _) ⊆ tOf i ∩ t_sh :=
              insert_subset (mem_inter.mpr ⟨hu1i, hu1_sh⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu2i, hu2_sh⟩))
            have := (card_le_card hsub).trans (hlin_Out (tOf i) (htOf_Out i) t_sh ht_sh_Out hne); rw [card_pair hu12] at this; omega
          exact hforb_avoid u1 hu1U i (mem_inter.mp hi).1 hu1ni u2 hu2_N3u1 hu2i
      have hne_01 : ∀ i ∈ forbid u1 ∩ forbid u2, tOf i ∈ Out' := fun i hi =>
        mem_sdiff.mpr ⟨htOf_Out i, by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h' => hfc0_1 (htOf_inj h' ▸ (mem_inter.mp hi).1), fun h' => hfc1_1 (htOf_inj h' ▸ (mem_inter.mp hi).1)⟩⟩
      by_cases ha_sh : tOf ia = t_sh
      · have hne : tOf ib ≠ t_sh := fun h' => hiab (htOf_inj (ha_sh.trans h'.symm))
        exact ⟨ib, hib, (hnt_sh ib hib hne).1, (hnt_sh ib hib hne).2, hne_01 ib hib⟩
      · exact ⟨ia, hia, (hnt_sh ia hia ha_sh).1, (hnt_sh ia hia ha_sh).2, hne_01 ia hia⟩
    obtain ⟨i4, hi4, hu1_n4, hu2_n4, ht4_Out'⟩ := hex_e4
    let e4 := tOf i4
    have he4_avoid1 : ∀ z ∈ N3 u1, z ∉ e4 := hforb_avoid u1 hu1U i4 (mem_inter.mp hi4).1 hu1_n4
    have he4_avoid2 : ∀ z ∈ N3 u2, z ∉ e4 := hforb_avoid u2 hu2U i4 (mem_inter.mp hi4).2 hu2_n4
    -- Pick t1 ≠ t_sh (u1's 2nd edge) and t2 ≠ t_sh (u2's 2nd edge) in Out'
    have ht1_ex : ∃ t1 ∈ Out', t1 ≠ t_sh ∧ u1 ∈ t1 := by
      have hc : 0 < ((Out'.filter fun t => u1 ∈ t).erase t_sh).card := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨ht_sh_Out', hu1_sh⟩), hU_Out'_2 u1 hu1U]; omega
      obtain ⟨t1, ht1⟩ := card_pos.mp hc
      exact ⟨t1, (mem_filter.mp (mem_erase.mp ht1).2).1, (mem_erase.mp ht1).1, (mem_filter.mp (mem_erase.mp ht1).2).2⟩
    have ht2_ex : ∃ t2 ∈ Out', t2 ≠ t_sh ∧ u2 ∈ t2 := by
      have hc : 0 < ((Out'.filter fun t => u2 ∈ t).erase t_sh).card := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨ht_sh_Out', hu2_sh⟩), hU_Out'_2 u2 hu2U]; omega
      obtain ⟨t2, ht2⟩ := card_pos.mp hc
      exact ⟨t2, (mem_filter.mp (mem_erase.mp ht2).2).1, (mem_erase.mp ht2).1, (mem_filter.mp (mem_erase.mp ht2).2).2⟩
    obtain ⟨t1, ht1_Out', ht1_ne, hu1_t1⟩ := ht1_ex
    obtain ⟨t2, ht2_Out', ht2_ne, hu2_t2⟩ := ht2_ex
    have hu2_nt1 : u2 ∉ t1 := fun hu2t1 => by
      have hsub : ({u1, u2} : Finset _) ⊆ t1 ∩ t_sh := insert_subset (mem_inter.mpr ⟨hu1_t1, hu1_sh⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu2t1, hu2_sh⟩))
      have := (card_le_card hsub).trans (hlin_Out t1 (mem_sdiff.mp ht1_Out').1 t_sh ht_sh_Out ht1_ne); rw [card_pair hu12] at this; omega
    have hu1_nt2 : u1 ∉ t2 := fun hu1t2 => by
      have hsub : ({u1, u2} : Finset _) ⊆ t2 ∩ t_sh := insert_subset (mem_inter.mpr ⟨hu1t2, hu1_sh⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu2_t2, hu2_sh⟩))
      have := (card_le_card hsub).trans (hlin_Out t2 (mem_sdiff.mp ht2_Out').1 t_sh ht_sh_Out ht2_ne); rw [card_pair hu12] at this; omega
    have ht12_ne : t1 ≠ t2 := fun h' => hu2_nt1 (h' ▸ hu2_t2)
    have ht4_ne_sh : e4 ≠ t_sh := fun h' => hu1_n4 (by change u1 ∈ e4; rw [h']; exact hu1_sh)
    have ht4_ne_1 : e4 ≠ t1 := fun h' => hu1_n4 (by change u1 ∈ e4; rw [h']; exact hu1_t1)
    have ht4_ne_2 : e4 ≠ t2 := fun h' => hu2_n4 (by change u2 ∈ e4; rw [h']; exact hu2_t2)
    have hOut'_eq : Out' = {t_sh, t1, t2, e4} := by
      have hsub : ({t_sh, t1, t2, e4} : Finset _) ⊆ Out' := insert_subset ht_sh_Out' (insert_subset ht1_Out' (insert_subset ht2_Out' (singleton_subset_iff.mpr ht4_Out')))
      exact (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem (by simp [ht1_ne.symm, ht2_ne.symm, ht4_ne_sh.symm]),
        card_insert_of_notMem (by simp [ht12_ne, ht4_ne_1.symm]), card_pair ht4_ne_2.symm, hOut'_c])).symm
    -- u3 cannot be in e4 (else u3 ∉ t_sh, t1, t2 so d3 u3 = 1 != 2!)
    have hu3_ne4 : u3 ∉ e4 := fun hu3e4 => by
      have hn1 : u3 ∉ t_sh := fun h' => he4_avoid1 u3 ((hN3_mem u1 (hU_sub_Vout hu1U) u3).mpr ⟨hu31, t_sh, ht_sh_Out, hu1_sh, h'⟩) hu3e4
      have hn2 : u3 ∉ t1 := fun h' => he4_avoid1 u3 ((hN3_mem u1 (hU_sub_Vout hu1U) u3).mpr ⟨hu31, t1, (mem_sdiff.mp ht1_Out').1, hu1_t1, h'⟩) hu3e4
      have hn3 : u3 ∉ t2 := fun h' => he4_avoid2 u3 ((hN3_mem u2 (hU_sub_Vout hu2U) u3).mpr ⟨hu32, t2, (mem_sdiff.mp ht2_Out').1, hu2_t2, h'⟩) hu3e4
      have hsub : Out'.filter (fun t => u3 ∈ t) ⊆ {e4} := fun t ht => by
        have hm := (mem_filter.mp ht).1; rw [hOut'_eq] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl; exact absurd (mem_filter.mp ht).2 hn1; exact absurd (mem_filter.mp ht).2 hn2
        exact absurd (mem_filter.mp ht).2 hn3; exact mem_singleton_self e4
      have := card_le_card hsub; rw [hU_Out'_2 u3 hu3U, card_singleton] at this; omega
    -- Hence e4 ∩ Vout ⊆ {p, q, r}, and by hlin with tOf c0={p,q}, tOf c1={p,r}, e4 ∩ Vout = {q, r}!
    have he4_Vout : e4 ∩ Vout = {q, r} := by
      have hsub : e4 ∩ Vout ⊆ {p, q, r} := fun z hz => by
        have hzV := (mem_inter.mp hz).2; rw [hVout_eq] at hzV
        refine (mem_union.mp hzV).resolve_left fun hzU => ?_
        rw [hU_eq] at hzU; simp only [mem_insert, mem_singleton] at hzU
        rcases hzU with rfl | rfl | rfl; exact hu1_n4 (mem_inter.mp hz).1; exact hu2_n4 (mem_inter.mp hz).1; exact hu3_ne4 (mem_inter.mp hz).1
      have hp_ne4 : p ∉ e4 := fun hpe4 => by
        have hc := ht_ge2 e4 (htOf_Out i4)
        have hpos : 0 < ((e4 ∩ Vout).erase p).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨hpe4, hVout_eq ▸ by simp⟩)]; omega
        obtain ⟨z, hz⟩ := card_pos.mp hpos
        have hzp := (mem_erase.mp hz).1; have hze := (mem_inter.mp (mem_erase.mp hz).2).1
        have hz_pqr := hsub (mem_erase.mp hz).2
        simp only [mem_insert, mem_singleton] at hz_pqr
        rcases hz_pqr with hzp' | hzq' | hzr'
        · exact hzp hzp'
        · rw [hzq'] at hze
          have hsub2 : ({p, q} : Finset _) ⊆ e4 ∩ tOf c0 :=
            insert_subset (mem_inter.mpr ⟨hpe4, hp_t0⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hze, hq_t0⟩))
          have := (card_le_card hsub2).trans (hlin_Out e4 (htOf_Out i4) (tOf c0) (htOf_Out c0) (fun h' => hfc0_1 (htOf_inj h' ▸ (mem_inter.mp hi4).1)))
          rw [card_pair hpq] at this; omega
        · rw [hzr'] at hze
          have hsub2 : ({p, r} : Finset _) ⊆ e4 ∩ tOf c1 :=
            insert_subset (mem_inter.mpr ⟨hpe4, hp_t1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hze, hr_t1⟩))
          have := (card_le_card hsub2).trans (hlin_Out e4 (htOf_Out i4) (tOf c1) (htOf_Out c1) (fun h' => hfc1_1 (htOf_inj h' ▸ (mem_inter.mp hi4).1)))
          rw [card_pair hpr] at this; omega
      have hsub2 : e4 ∩ Vout ⊆ {q, r} := fun z hz => by
        have hm := hsub hz; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl; exact absurd (mem_inter.mp hz).1 hp_ne4; simp; simp
      exact eq_of_subset_of_card_le hsub2 (by rw [card_pair hqr]; exact ht_ge2 e4 (htOf_Out i4))
    -- Therefore q, r ∉ t_sh, t1, t2 (since e4 avoids N3 u1 ∪ N3 u2!), so d3 q = 2, d3 r = 2 -> h = p!
    have hq_n123 : q ∉ t_sh ∧ q ∉ t1 ∧ q ∉ t2 := by
      have hqe4 : q ∈ e4 := (mem_inter.mp (he4_Vout.symm ▸ mem_insert_self q {r})).1
      have hq_nu1 : q ≠ u1 := fun h' => Finset.disjoint_left.mp hU_disj hu1U (h' ▸ by simp)
      have hq_nu2 : q ≠ u2 := fun h' => Finset.disjoint_left.mp hU_disj hu2U (h' ▸ by simp)
      refine ⟨fun h' => he4_avoid1 q ((hN3_mem u1 (hU_sub_Vout hu1U) q).mpr ⟨hq_nu1, t_sh, ht_sh_Out, hu1_sh, h'⟩) hqe4,
              fun h' => he4_avoid1 q ((hN3_mem u1 (hU_sub_Vout hu1U) q).mpr ⟨hq_nu1, t1, (mem_sdiff.mp ht1_Out').1, hu1_t1, h'⟩) hqe4,
              fun h' => he4_avoid2 q ((hN3_mem u2 (hU_sub_Vout hu2U) q).mpr ⟨hq_nu2, t2, (mem_sdiff.mp ht2_Out').1, hu2_t2, h'⟩) hqe4⟩
    have hr_n123 : r ∉ t_sh ∧ r ∉ t1 ∧ r ∉ t2 := by
      have hre4 : r ∈ e4 := (mem_inter.mp (he4_Vout.symm ▸ mem_insert_of_mem (mem_singleton_self r))).1
      have hr_nu1 : r ≠ u1 := fun h' => Finset.disjoint_left.mp hU_disj hu1U (h' ▸ by simp)
      have hr_nu2 : r ≠ u2 := fun h' => Finset.disjoint_left.mp hU_disj hu2U (h' ▸ by simp)
      refine ⟨fun h' => he4_avoid1 r ((hN3_mem u1 (hU_sub_Vout hu1U) r).mpr ⟨hr_nu1, t_sh, ht_sh_Out, hu1_sh, h'⟩) hre4,
              fun h' => he4_avoid1 r ((hN3_mem u1 (hU_sub_Vout hu1U) r).mpr ⟨hr_nu1, t1, (mem_sdiff.mp ht1_Out').1, hu1_t1, h'⟩) hre4,
              fun h' => he4_avoid2 r ((hN3_mem u2 (hU_sub_Vout hu2U) r).mpr ⟨hr_nu2, t2, (mem_sdiff.mp ht2_Out').1, hu2_t2, h'⟩) hre4⟩
    -- So u3 MUST be in t1 and t2 (since u3 ∉ e4, and if u3 ∈ t_sh then t1, t2 can't contain u3 by hlin -> d3 u3 = 1!)
    have hu3_t12 : u3 ∈ t1 ∧ u3 ∈ t2 ∧ u3 ∉ t_sh := by
      have h12 : ¬ (u3 ∈ t_sh ∧ u3 ∈ t1) := fun ⟨ha, hb⟩ => by
        have hsub : ({u1, u3} : Finset _) ⊆ t_sh ∩ t1 := insert_subset (mem_inter.mpr ⟨hu1_sh, hu1_t1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha, hb⟩))
        have := (card_le_card hsub).trans (hlin_Out t_sh ht_sh_Out t1 (mem_sdiff.mp ht1_Out').1 ht1_ne.symm); rw [card_pair hu31.symm] at this; omega
      have h13 : ¬ (u3 ∈ t_sh ∧ u3 ∈ t2) := fun ⟨ha, hb⟩ => by
        have hsub : ({u2, u3} : Finset _) ⊆ t_sh ∩ t2 := insert_subset (mem_inter.mpr ⟨hu2_sh, hu2_t2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha, hb⟩))
        have := (card_le_card hsub).trans (hlin_Out t_sh ht_sh_Out t2 (mem_sdiff.mp ht2_Out').1 ht2_ne.symm); rw [card_pair hu32.symm] at this; omega
      have hcnt := hU_Out'_2 u3 hu3U
      by_cases hsh3 : u3 ∈ t_sh
      · have hsub : Out'.filter (fun t => u3 ∈ t) ⊆ {t_sh} := fun t ht => by
          have hm := (mem_filter.mp ht).1; rw [hOut'_eq] at hm; simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl; simp; exact absurd ⟨hsh3, (mem_filter.mp ht).2⟩ h12
          exact absurd ⟨hsh3, (mem_filter.mp ht).2⟩ h13; exact absurd (mem_filter.mp ht).2 hu3_ne4
        have := card_le_card hsub; rw [hcnt, card_singleton] at this; omega
      · have ht1_3 : u3 ∈ t1 := by
          by_contra hnt1
          have hsub : Out'.filter (fun t => u3 ∈ t) ⊆ {t2} := fun t ht => by
            have hm := (mem_filter.mp ht).1; rw [hOut'_eq] at hm; simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl; exact absurd (mem_filter.mp ht).2 hsh3; exact absurd (mem_filter.mp ht).2 hnt1
            simp; exact absurd (mem_filter.mp ht).2 hu3_ne4
          have := card_le_card hsub; rw [hcnt, card_singleton] at this; omega
        have ht2_3 : u3 ∈ t2 := by
          by_contra hnt2
          have hsub : Out'.filter (fun t => u3 ∈ t) ⊆ {t1} := fun t ht => by
            have hm := (mem_filter.mp ht).1; rw [hOut'_eq] at hm; simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl; exact absurd (mem_filter.mp ht).2 hsh3; simp
            exact absurd (mem_filter.mp ht).2 hnt2; exact absurd (mem_filter.mp ht).2 hu3_ne4
          have := card_le_card hsub; rw [hcnt, card_singleton] at this; omega
        exact ⟨ht1_3, ht2_3, hsh3⟩
    -- And h = p (since d3 q <= 2, d3 r <= 2), and p MUST be in at least one of {t_sh, t1, t2}!
    have hp_in_123 : p ∈ t_sh ∨ p ∈ t1 ∨ p ∈ t2 := by
      have hp_eq : h = p := by
        simp only [mem_insert, mem_singleton] at hh_pqr
        rcases hh_pqr with hhp | hhq | hhr
        · exact hhp
        · exfalso
          have hsub : Out.filter (fun t => q ∈ t) ⊆ {tOf c0, e4} := fun t ht => by
            by_cases h01 : t = tOf c0 ∨ t = tOf c1
            · rcases h01 with rfl | rfl; simp
              have hq1 : q ∈ tOf c1 ∩ Vout := mem_inter.mpr ⟨(mem_filter.mp ht).2, hVout_eq ▸ by simp⟩
              rw [ht1_eq] at hq1; simp [hpq.symm, hqr] at hq1
            · have hm : t ∈ Out' := mem_sdiff.mpr ⟨(mem_filter.mp ht).1, by simp [h01]⟩
              rw [hOut'_eq] at hm; simp only [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl | rfl | rfl; exact absurd (mem_filter.mp ht).2 hq_n123.1
              exact absurd (mem_filter.mp ht).2 hq_n123.2.1; exact absurd (mem_filter.mp ht).2 hq_n123.2.2; simp
          have := card_le_card hsub; rw [hd_Out_eq q (hVout_eq ▸ by simp)] at this
          have := (card_pair (fun h' => hfc0_1 (htOf_inj h' ▸ (mem_inter.mp hi4).1)) : ({tOf c0, e4} : Finset _).card = 2)
          rw [hhq] at hdh_ge3; omega
        · exfalso
          have hsub : Out.filter (fun t => r ∈ t) ⊆ {tOf c1, e4} := fun t ht => by
            by_cases h01 : t = tOf c0 ∨ t = tOf c1
            · rcases h01 with rfl | rfl; swap; simp
              have hr0 : r ∈ tOf c0 ∩ Vout := mem_inter.mpr ⟨(mem_filter.mp ht).2, hVout_eq ▸ by simp⟩
              rw [ht0_eq] at hr0; simp [hpr.symm, hqr.symm] at hr0
            · have hm : t ∈ Out' := mem_sdiff.mpr ⟨(mem_filter.mp ht).1, by simp [h01]⟩
              rw [hOut'_eq] at hm; simp only [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl | rfl | rfl; exact absurd (mem_filter.mp ht).2 hr_n123.1
              exact absurd (mem_filter.mp ht).2 hr_n123.2.1; exact absurd (mem_filter.mp ht).2 hr_n123.2.2; simp
          have := card_le_card hsub; rw [hd_Out_eq r (hVout_eq ▸ by simp)] at this
          have := (card_pair (fun h' => hfc1_1 (htOf_inj h' ▸ (mem_inter.mp hi4).1)) : ({tOf c1, e4} : Finset _).card = 2)
          rw [hhr] at hdh_ge3; omega
      by_contra hno; push Not at hno
      have hsub : Out.filter (fun t => p ∈ t) ⊆ {tOf c0, tOf c1} := fun t ht => by
        by_contra h01
        have hm : t ∈ Out' := mem_sdiff.mpr ⟨(mem_filter.mp ht).1, h01⟩
        rw [hOut'_eq] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact hno.1 (mem_filter.mp ht).2
        · exact hno.2.1 (mem_filter.mp ht).2
        · exact hno.2.2 (mem_filter.mp ht).2
        · have hp4 : p ∈ e4 ∩ Vout := mem_inter.mpr ⟨(mem_filter.mp ht).2, hVout_eq ▸ by simp⟩
          rw [he4_Vout] at hp4; simp [hpq, hpr] at hp4
      have := card_le_card hsub; rw [hd_Out_eq p (hVout_eq ▸ by simp), card_pair (fun h' => hc01 (htOf_inj h'))] at this
      rw [hp_eq] at hdh_ge3; omega
    -- Notice: p can be in AT MOST ONE of {t_sh, t1, t2} (since any two share a vertex of U)!
    -- Pick the unique vertex u_miss ∈ U NOT in the edge containing p -> u_miss has NO Vout-neighbor in tOf c0 = {p, q}!
    -- And BOTH edges of u_miss share their OTHER U-vertex with the edge containing p -> VF-contradiction!
    have hp_no2 : ¬ (p ∈ t_sh ∧ p ∈ t1) ∧ ¬ (p ∈ t_sh ∧ p ∈ t2) ∧ ¬ (p ∈ t1 ∧ p ∈ t2) := by
      have hp_nu1 : p ≠ u1 := fun h' => Finset.disjoint_left.mp hU_disj hu1U (h' ▸ by simp)
      have hp_nu2 : p ≠ u2 := fun h' => Finset.disjoint_left.mp hU_disj hu2U (h' ▸ by simp)
      have hp_nu3 : p ≠ u3 := fun h' => Finset.disjoint_left.mp hU_disj hu3U (h' ▸ by simp)
      refine ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨ha, hb⟩ => ?_, fun ⟨ha, hb⟩ => ?_⟩
      · have hsub : ({p, u1} : Finset _) ⊆ t_sh ∩ t1 := insert_subset (mem_inter.mpr ⟨ha, hb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu1_sh, hu1_t1⟩))
        have := (card_le_card hsub).trans (hlin_Out t_sh ht_sh_Out t1 (mem_sdiff.mp ht1_Out').1 ht1_ne.symm); rw [card_pair hp_nu1] at this; omega
      · have hsub : ({p, u2} : Finset _) ⊆ t_sh ∩ t2 := insert_subset (mem_inter.mpr ⟨ha, hb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu2_sh, hu2_t2⟩))
        have := (card_le_card hsub).trans (hlin_Out t_sh ht_sh_Out t2 (mem_sdiff.mp ht2_Out').1 ht2_ne.symm); rw [card_pair hp_nu2] at this; omega
      · have hsub : ({p, u3} : Finset _) ⊆ t1 ∩ t2 := insert_subset (mem_inter.mpr ⟨ha, hb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu3_t12.1, hu3_t12.2.1⟩))
        have := (card_le_card hsub).trans (hlin_Out t1 (mem_sdiff.mp ht1_Out').1 t2 (mem_sdiff.mp ht2_Out').1 ht12_ne); rw [card_pair hp_nu3] at this; omega
    -- Check the 3 cases of hp_in_123: each gives a vertex u_miss whose 2 edges only touch the other two U-vertices (both adjacent to p)!
    have hkill_tri : ∀ (um ua ub : Fin 13) (em1 em2 ep : Finset (Fin 13)),
        um ∈ U → ua ∈ U → ub ∈ U → um ≠ ua → um ≠ ub →
        Out.filter (fun t => um ∈ t) = {em1, em2} →
        ua ∈ em1 → ub ∈ em2 →
        p ∉ em1 → p ∉ em2 → q ∉ em1 → q ∉ em2 →
        ep ∈ Out → p ∈ ep → ua ∈ ep → ub ∈ ep → False := by
      intro um ua ub em1 em2 ep hum hua hub hma hmb hm_eq hua1 hub2 hpn1 hpn2 hqn1 hqn2 hep hpep huaep hubep
      obtain ⟨f, hf⟩ := card_pos.mp (by rw [hN_c0_1 um hum]; omega : 0 < (N3 um ∩ S6 c0).card)
      have hf_N3 := (mem_inter.mp hf).1; have hf_S0 := (mem_inter.mp hf).2
      obtain ⟨hfum, te, hteOut, humte, hfte⟩ := (hN3_mem um (hU_sub_Vout hum) f).mp hf_N3
      have hte12 : te = em1 ∨ te = em2 := by
        have : te ∈ Out.filter (fun t => um ∈ t) := mem_filter.mpr ⟨hteOut, humte⟩
        rw [hm_eq] at this; simp at this; exact this
      have hf_nVout : f ∉ Vout := fun hfV => by
        have hf_t0 : f ∈ tOf c0 ∩ Vout := hS6_Vout c0 ▸ mem_inter.mpr ⟨hf_S0, hfV⟩
        rw [ht0_eq] at hf_t0; simp only [mem_insert, mem_singleton] at hf_t0
        rcases hf_t0 with rfl | rfl
        · rcases hte12 with rfl | rfl; exact hpn1 hfte; exact hpn2 hfte
        · rcases hte12 with rfl | rfl; exact hqn1 hfte; exact hqn2 hfte
      have hfp : f ≠ p := fun heq => hf_nVout (heq ▸ hVout_eq ▸ by simp)
      have hp_S0 : p ∈ S6 c0 := hS6_tOf c0 hp_t0
      rcases hte12 with hte1 | hte2
      · rw [hte1] at hteOut hfte
        have hfua : f ≠ ua := fun heq => hf_nVout (heq ▸ hU_sub_Vout hua)
        have hpua : p ≠ ua := fun heq => Finset.disjoint_left.mp hU_disj hua (heq ▸ by simp)
        have hsub : ({p, f} : Finset _) ⊆ N3 ua ∩ S6 c0 :=
          insert_subset (mem_inter.mpr ⟨(hN3_mem ua (hU_sub_Vout hua) p).mpr ⟨hpua, ep, hep, huaep, hpep⟩, hp_S0⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hN3_mem ua (hU_sub_Vout hua) f).mpr ⟨hfua, em1, hteOut, hua1, hfte⟩, hf_S0⟩))
        have := card_le_card hsub; rw [card_pair hfp.symm, hN_c0_1 ua hua] at this; omega
      · rw [hte2] at hteOut hfte
        have hfub : f ≠ ub := fun heq => hf_nVout (heq ▸ hU_sub_Vout hub)
        have hpub : p ≠ ub := fun heq => Finset.disjoint_left.mp hU_disj hub (heq ▸ by simp)
        have hsub : ({p, f} : Finset _) ⊆ N3 ub ∩ S6 c0 :=
          insert_subset (mem_inter.mpr ⟨(hN3_mem ub (hU_sub_Vout hub) p).mpr ⟨hpub, ep, hep, hubep, hpep⟩, hp_S0⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hN3_mem ub (hU_sub_Vout hub) f).mpr ⟨hfub, em2, hteOut, hub2, hfte⟩, hf_S0⟩))
        have := card_le_card hsub; rw [card_pair hfp.symm, hN_c0_1 ub hub] at this; omega
    rcases hp_in_123 with hp_sh | hp_1 | hp_2
    · refine hkill_tri u3 u1 u2 t1 t2 t_sh hu3U hu1U hu2U hu31 hu32 ?_ hu1_t1 hu2_t2
        (fun h' => hp_no2.1 ⟨hp_sh, h'⟩) (fun h' => hp_no2.2.1 ⟨hp_sh, h'⟩) hq_n123.2.1 hq_n123.2.2 ht_sh_Out hp_sh hu1_sh hu2_sh
      exact (eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp ht1_Out').1, hu3_t12.1⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp ht2_Out').1, hu3_t12.2.1⟩)))
        (by rw [card_pair ht12_ne, hd_Out_eq u3 (hU_sub_Vout hu3U), hU_d2 u3 hu3U])).symm
    · refine hkill_tri u2 u1 u3 t_sh t2 t1 hu2U hu1U hu3U hu12.symm hu32.symm ?_ hu1_sh hu3_t12.2.1
        (fun h' => hp_no2.1 ⟨h', hp_1⟩) (fun h' => hp_no2.2.2 ⟨hp_1, h'⟩) hq_n123.1 hq_n123.2.2 (mem_sdiff.mp ht1_Out').1 hp_1 hu1_t1 hu3_t12.1
      exact (eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨ht_sh_Out, hu2_sh⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp ht2_Out').1, hu2_t2⟩)))
        (by rw [card_pair ht2_ne.symm, hd_Out_eq u2 (hU_sub_Vout hu2U), hU_d2 u2 hu2U])).symm
    · refine hkill_tri u1 u2 u3 t_sh t1 t2 hu1U hu2U hu3U hu12 hu31.symm ?_ hu2_sh hu3_t12.1
        (fun h' => hp_no2.2.1 ⟨h', hp_2⟩) (fun h' => hp_no2.2.2 ⟨h', hp_2⟩) hq_n123.1 hq_n123.2.1 (mem_sdiff.mp ht2_Out').1 hp_2 hu2_t2 hu3_t12.2.1
      exact (eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨ht_sh_Out, hu1_sh⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp ht1_Out').1, hu1_t1⟩)))
        (by rw [card_pair ht1_ne.symm, hd_Out_eq u1 (hU_sub_Vout hu1U), hU_d2 u1 hu1U])).symm
  · -- Case 2: u1 and u2 share NO edge in Out'! So Out' = {e1, e2, e3, e4} where u1 ∈ e1,e2 and u2 ∈ e3,e4!
    push Not at hsh
    obtain ⟨e1, e2, he12, hu1_eq⟩ := card_eq_two.mp (hU_Out'_2 u1 hu1U)
    obtain ⟨e3, e4, he34, hu2_eq⟩ := card_eq_two.mp (hU_Out'_2 u2 hu2U)
    have he1_m : e1 ∈ Out'.filter fun t => u1 ∈ t := hu1_eq.symm ▸ mem_insert_self e1 {e2}
    have he2_m : e2 ∈ Out'.filter fun t => u1 ∈ t := hu1_eq.symm ▸ mem_insert_of_mem (mem_singleton_self e2)
    have he3_m : e3 ∈ Out'.filter fun t => u2 ∈ t := hu2_eq.symm ▸ mem_insert_self e3 {e4}
    have he4_m : e4 ∈ Out'.filter fun t => u2 ∈ t := hu2_eq.symm ▸ mem_insert_of_mem (mem_singleton_self e4)
    have he1_Out' : e1 ∈ Out' := (mem_filter.mp he1_m).1
    have he2_Out' : e2 ∈ Out' := (mem_filter.mp he2_m).1
    have he3_Out' : e3 ∈ Out' := (mem_filter.mp he3_m).1
    have he4_Out' : e4 ∈ Out' := (mem_filter.mp he4_m).1
    have hu1_e1 : u1 ∈ e1 := (mem_filter.mp he1_m).2
    have hu1_e2 : u1 ∈ e2 := (mem_filter.mp he2_m).2
    have hu2_e3 : u2 ∈ e3 := (mem_filter.mp he3_m).2
    have hu2_e4 : u2 ∈ e4 := (mem_filter.mp he4_m).2
    have he13 : e1 ≠ e3 := fun h' => hsh e1 he1_Out' hu1_e1 (h' ▸ hu2_e3)
    have he14 : e1 ≠ e4 := fun h' => hsh e1 he1_Out' hu1_e1 (h' ▸ hu2_e4)
    have he23 : e2 ≠ e3 := fun h' => hsh e2 he2_Out' hu1_e2 (h' ▸ hu2_e3)
    have he24 : e2 ≠ e4 := fun h' => hsh e2 he2_Out' hu1_e2 (h' ▸ hu2_e4)
    have hOut'_eq : Out' = {e1, e2, e3, e4} := by
      have hsub : ({e1, e2, e3, e4} : Finset _) ⊆ Out' := insert_subset he1_Out' (insert_subset he2_Out' (insert_subset he3_Out' (singleton_subset_iff.mpr he4_Out')))
      exact (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem (by simp [he12, he13, he14]),
        card_insert_of_notMem (by simp [he23, he24]), card_pair he34, hOut'_c])).symm
    -- u3 cannot be in both e1, e2 (shares u1) or both e3, e4 (shares u2), so u3 is in 1 of {e1,e2} and 1 of {e3,e4}!
    have hno_u3_12 : ¬ (u3 ∈ e1 ∧ u3 ∈ e2) := fun ⟨ha, hb⟩ => by
      have hsub : ({u1, u3} : Finset _) ⊆ e1 ∩ e2 := insert_subset (mem_inter.mpr ⟨hu1_e1, hu1_e2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha, hb⟩))
      have := (card_le_card hsub).trans (hlin_Out e1 (mem_sdiff.mp he1_Out').1 e2 (mem_sdiff.mp he2_Out').1 he12); rw [card_pair hu31.symm] at this; omega
    have hno_u3_34 : ¬ (u3 ∈ e3 ∧ u3 ∈ e4) := fun ⟨ha, hb⟩ => by
      have hsub : ({u2, u3} : Finset _) ⊆ e3 ∩ e4 := insert_subset (mem_inter.mpr ⟨hu2_e3, hu2_e4⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha, hb⟩))
      have := (card_le_card hsub).trans (hlin_Out e3 (mem_sdiff.mp he3_Out').1 e4 (mem_sdiff.mp he4_Out').1 he34); rw [card_pair hu32.symm] at this; omega
    -- WLOG reorder (e1, e2) -> (ea, eb) with u3 ∈ ea, u3 ∉ eb, and (e3, e4) -> (ec, ed) with u3 ∈ ec, u3 ∉ ed!
    have hex_ord : ∃ ea eb ec ed : Finset (Fin 13), Out' = {ea, eb, ec, ed} ∧
        ea ≠ eb ∧ ea ≠ ec ∧ ea ≠ ed ∧ eb ≠ ec ∧ eb ≠ ed ∧ ec ≠ ed ∧
        u1 ∈ ea ∧ u1 ∈ eb ∧ u1 ∉ ec ∧ u1 ∉ ed ∧
        u2 ∉ ea ∧ u2 ∉ eb ∧ u2 ∈ ec ∧ u2 ∈ ed ∧
        u3 ∈ ea ∧ u3 ∉ eb ∧ u3 ∈ ec ∧ u3 ∉ ed := by
      have hu3_12 : u3 ∈ e1 ∨ u3 ∈ e2 := by
        by_contra hno; push Not at hno
        have hsub : Out'.filter (fun t => u3 ∈ t) ⊆ {e3, e4} := fun t ht => by
          have hm := (mem_filter.mp ht).1; rw [hOut'_eq] at hm; simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl; exact absurd (mem_filter.mp ht).2 hno.1; exact absurd (mem_filter.mp ht).2 hno.2; simp; simp
        have h34 : u3 ∈ e3 ∧ u3 ∈ e4 := by
          have hc := card_le_card hsub; rw [hU_Out'_2 u3 hu3U, card_pair he34] at hc
          have heq := eq_of_subset_of_card_le hsub (by rw [hU_Out'_2 u3 hu3U, card_pair he34])
          have h3m : e3 ∈ Out'.filter fun t => u3 ∈ t := heq.symm ▸ mem_insert_self e3 {e4}
          have h4m : e4 ∈ Out'.filter fun t => u3 ∈ t := heq.symm ▸ mem_insert_of_mem (mem_singleton_self e4)
          exact ⟨(mem_filter.mp h3m).2, (mem_filter.mp h4m).2⟩
        exact hno_u3_34 h34
      have hu3_34 : u3 ∈ e3 ∨ u3 ∈ e4 := by
        by_contra hno; push Not at hno
        have hsub : Out'.filter (fun t => u3 ∈ t) ⊆ {e1, e2} := fun t ht => by
          have hm := (mem_filter.mp ht).1; rw [hOut'_eq] at hm; simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl; simp; simp; exact absurd (mem_filter.mp ht).2 hno.1; exact absurd (mem_filter.mp ht).2 hno.2
        have h12 : u3 ∈ e1 ∧ u3 ∈ e2 := by
          have heq := eq_of_subset_of_card_le hsub (by rw [hU_Out'_2 u3 hu3U, card_pair he12])
          have h1m : e1 ∈ Out'.filter fun t => u3 ∈ t := heq.symm ▸ mem_insert_self e1 {e2}
          have h2m : e2 ∈ Out'.filter fun t => u3 ∈ t := heq.symm ▸ mem_insert_of_mem (mem_singleton_self e2)
          exact ⟨(mem_filter.mp h1m).2, (mem_filter.mp h2m).2⟩
        exact hno_u3_12 h12
      rcases hu3_12 with h1 | h2 <;> rcases hu3_34 with h3 | h4
      · exact ⟨e1, e2, e3, e4, hOut'_eq, he12, he13, he14, he23, he24, he34,
          hu1_e1, hu1_e2, fun h' => hsh e3 he3_Out' h' hu2_e3, fun h' => hsh e4 he4_Out' h' hu2_e4,
          fun h' => hsh e1 he1_Out' hu1_e1 h', fun h' => hsh e2 he2_Out' hu1_e2 h', hu2_e3, hu2_e4,
          h1, fun h' => hno_u3_12 ⟨h1, h'⟩, h3, fun h' => hno_u3_34 ⟨h3, h'⟩⟩
      · refine ⟨e1, e2, e4, e3, ?_, he12, he14, he13, he24, he23, he34.symm,
          hu1_e1, hu1_e2, fun h' => hsh e4 he4_Out' h' hu2_e4, fun h' => hsh e3 he3_Out' h' hu2_e3,
          fun h' => hsh e1 he1_Out' hu1_e1 h', fun h' => hsh e2 he2_Out' hu1_e2 h', hu2_e4, hu2_e3,
          h1, fun h' => hno_u3_12 ⟨h1, h'⟩, h4, fun h' => hno_u3_34 ⟨h', h4⟩⟩
        rw [hOut'_eq]; ext t; simp; tauto
      · refine ⟨e2, e1, e3, e4, ?_, he12.symm, he23, he24, he13, he14, he34,
          hu1_e2, hu1_e1, fun h' => hsh e3 he3_Out' h' hu2_e3, fun h' => hsh e4 he4_Out' h' hu2_e4,
          fun h' => hsh e2 he2_Out' hu1_e2 h', fun h' => hsh e1 he1_Out' hu1_e1 h', hu2_e3, hu2_e4,
          h2, fun h' => hno_u3_12 ⟨h', h2⟩, h3, fun h' => hno_u3_34 ⟨h3, h'⟩⟩
        rw [hOut'_eq]; ext t; simp; tauto
      · refine ⟨e2, e1, e4, e3, ?_, he12.symm, he24, he23, he14, he13, he34.symm,
          hu1_e2, hu1_e1, fun h' => hsh e4 he4_Out' h' hu2_e4, fun h' => hsh e3 he3_Out' h' hu2_e3,
          fun h' => hsh e2 he2_Out' hu1_e2 h', fun h' => hsh e1 he1_Out' hu1_e1 h', hu2_e4, hu2_e3,
          h2, fun h' => hno_u3_12 ⟨h', h2⟩, h4, fun h' => hno_u3_34 ⟨h', h4⟩⟩
        rw [hOut'_eq]; ext t; simp; tauto
    obtain ⟨ea, eb, ec, ed, hOut'_4, hab, hac, had, hbc, hbd, hcd,
      hu1a, hu1b, hu1nc, hu1nd, hu2na, hu2nb, hu2c, hu2d, hu3a, hu3nb, hu3c, hu3nd⟩ := hex_ord
    have hea_Out' : ea ∈ Out' := hOut'_4.symm ▸ mem_insert_self ea {eb, ec, ed}
    have heb_Out' : eb ∈ Out' := hOut'_4.symm ▸ mem_insert_of_mem (mem_insert_self eb {ec, ed})
    have hec_Out' : ec ∈ Out' := hOut'_4.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self ec {ed}))
    have hed_Out' : ed ∈ Out' := hOut'_4.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self ed)))
    have hea_Out : ea ∈ Out := (mem_sdiff.mp hea_Out').1
    have heb_Out : eb ∈ Out := (mem_sdiff.mp heb_Out').1
    have hec_Out : ec ∈ Out := (mem_sdiff.mp hec_Out').1
    have hed_Out : ed ∈ Out := (mem_sdiff.mp hed_Out').1
    -- Since u3 ∈ ea ∩ ec, ec ∉ forbid u1 and ea ∉ forbid u2! So forbid u1 ∩ forbid u2 = {ib, id} corresponding to {eb, ed}!
    have heb_forb2 : ∀ z ∈ N3 u2, z ∉ eb := by
      have hne_ac : ∀ i ∈ forbid u1 ∩ forbid u2, tOf i ≠ ea ∧ tOf i ≠ ec := fun i hi => by
        refine ⟨fun h' => ?_, fun h' => ?_⟩
        · exact hforb_d2_hit u2 hu2U i (h' ▸ hu2na) ⟨u3, mem_inter.mpr ⟨(hN3_mem u2 (hU_sub_Vout hu2U) u3).mpr ⟨hu32, ec, hec_Out, hu2c, hu3c⟩, hS6_tOf i (h' ▸ hu3a)⟩⟩ (mem_inter.mp hi).2
        · exact hforb_d2_hit u1 hu1U i (h' ▸ hu1nc) ⟨u3, mem_inter.mpr ⟨(hN3_mem u1 (hU_sub_Vout hu1U) u3).mpr ⟨hu31, ea, hea_Out, hu1a, hu3a⟩, hS6_tOf i (h' ▸ hu3c)⟩⟩ (mem_inter.mp hi).1
      have hsub_bd : (forbid u1 ∩ forbid u2).image tOf ⊆ {eb, ed} := fun t ht => by
        rcases mem_image.mp ht with ⟨i, hi, rfl⟩
        have hm : tOf i ∈ Out' := mem_sdiff.mpr ⟨htOf_Out i, by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h' => hfc0_1 (htOf_inj h' ▸ (mem_inter.mp hi).1), fun h' => hfc1_1 (htOf_inj h' ▸ (mem_inter.mp hi).1)⟩⟩
        rw [hOut'_4] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with h' | h' | h' | h'
        · exact absurd h' (hne_ac i hi).1
        · rw [h']; exact mem_insert_self eb {ed}
        · exact absurd h' (hne_ac i hi).2
        · rw [h']; exact mem_insert_of_mem (mem_singleton_self ed)
      have heq_bd : (forbid u1 ∩ forbid u2).image tOf = {eb, ed} :=
        eq_of_subset_of_card_le hsub_bd (by rw [card_image_of_injective _ htOf_inj, card_pair hbd]; exact hforb_ge2)
      obtain ⟨ib', hib', htb⟩ := mem_image.mp (show eb ∈ (forbid u1 ∩ forbid u2).image tOf from heq_bd.symm ▸ mem_insert_self eb {ed})
      exact fun z hz hzb => hforb_avoid u2 hu2U ib' (mem_inter.mp hib').2 (htb ▸ hu2nb) z hz (htb ▸ hzb)
    have hed_forb1 : ∀ z ∈ N3 u1, z ∉ ed := by
      have hne_ac : ∀ i ∈ forbid u1 ∩ forbid u2, tOf i ≠ ea ∧ tOf i ≠ ec := fun i hi => by
        refine ⟨fun h' => ?_, fun h' => ?_⟩
        · exact hforb_d2_hit u2 hu2U i (h' ▸ hu2na) ⟨u3, mem_inter.mpr ⟨(hN3_mem u2 (hU_sub_Vout hu2U) u3).mpr ⟨hu32, ec, hec_Out, hu2c, hu3c⟩, hS6_tOf i (h' ▸ hu3a)⟩⟩ (mem_inter.mp hi).2
        · exact hforb_d2_hit u1 hu1U i (h' ▸ hu1nc) ⟨u3, mem_inter.mpr ⟨(hN3_mem u1 (hU_sub_Vout hu1U) u3).mpr ⟨hu31, ea, hea_Out, hu1a, hu3a⟩, hS6_tOf i (h' ▸ hu3c)⟩⟩ (mem_inter.mp hi).1
      have hsub_bd : (forbid u1 ∩ forbid u2).image tOf ⊆ {eb, ed} := fun t ht => by
        rcases mem_image.mp ht with ⟨i, hi, rfl⟩
        have hm : tOf i ∈ Out' := mem_sdiff.mpr ⟨htOf_Out i, by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h' => hfc0_1 (htOf_inj h' ▸ (mem_inter.mp hi).1), fun h' => hfc1_1 (htOf_inj h' ▸ (mem_inter.mp hi).1)⟩⟩
        rw [hOut'_4] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with h' | h' | h' | h'
        · exact absurd h' (hne_ac i hi).1
        · rw [h']; exact mem_insert_self eb {ed}
        · exact absurd h' (hne_ac i hi).2
        · rw [h']; exact mem_insert_of_mem (mem_singleton_self ed)
      have heq_bd : (forbid u1 ∩ forbid u2).image tOf = {eb, ed} :=
        eq_of_subset_of_card_le hsub_bd (by rw [card_image_of_injective _ htOf_inj, card_pair hbd]; exact hforb_ge2)
      obtain ⟨id', hid', htd⟩ := mem_image.mp (show ed ∈ (forbid u1 ∩ forbid u2).image tOf from heq_bd.symm ▸ mem_insert_of_mem (mem_singleton_self ed))
      exact fun z hz hzd => hforb_avoid u1 hu1U id' (mem_inter.mp hid').1 (htd ▸ hu1nd) z hz (htd ▸ hzd)
    -- Therefore ANY v ∈ {p, q, r} appears in AT MOST ONE edge of Out' = {ea, eb, ec, ed}!
    -- (cannot be in ea & eb [u1], ec & ed [u2], ea & ec [u3], eb & {ec,ed} [heb_forb2], ed & {ea,eb} [hed_forb1]!)
    have hpqr_le1 : ∀ z ∈ ({p, q, r} : Finset (Fin 13)), (Out'.filter fun t => z ∈ t).card ≤ 1 := by
      intro z hz
      have hzu1 : z ≠ u1 := fun h' => Finset.disjoint_left.mp hU_disj hu1U (h' ▸ hz)
      have hzu2 : z ≠ u2 := fun h' => Finset.disjoint_left.mp hU_disj hu2U (h' ▸ hz)
      have hzu3 : z ≠ u3 := fun h' => Finset.disjoint_left.mp hU_disj hu3U (h' ▸ hz)
      refine card_le_one.mpr fun t1 ht1 t2 ht2 => ?_
      have h1m := (mem_filter.mp ht1).1; have h1z := (mem_filter.mp ht1).2
      have h2m := (mem_filter.mp ht2).1; have h2z := (mem_filter.mp ht2).2
      rw [hOut'_4] at h1m h2m; simp only [mem_insert, mem_singleton] at h1m h2m
      rcases h1m with h1' | h1' | h1' | h1' <;> rcases h2m with h2' | h2' | h2' | h2' <;>
        (rw [h1'] at h1z ⊢; rw [h2'] at h2z ⊢; try rfl)
      · exfalso; have hsub : ({z, u1} : Finset _) ⊆ ea ∩ eb := insert_subset (mem_inter.mpr ⟨h1z, h2z⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu1a, hu1b⟩))
        have := (card_le_card hsub).trans (hlin_Out ea hea_Out eb heb_Out hab); rw [card_pair hzu1] at this; omega
      · exfalso; have hsub : ({z, u3} : Finset _) ⊆ ea ∩ ec := insert_subset (mem_inter.mpr ⟨h1z, h2z⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu3a, hu3c⟩))
        have := (card_le_card hsub).trans (hlin_Out ea hea_Out ec hec_Out hac); rw [card_pair hzu3] at this; omega
      · exact absurd h2z (hed_forb1 z ((hN3_mem u1 (hU_sub_Vout hu1U) z).mpr ⟨hzu1, ea, hea_Out, hu1a, h1z⟩))
      · exfalso; have hsub : ({z, u1} : Finset _) ⊆ eb ∩ ea := insert_subset (mem_inter.mpr ⟨h1z, h2z⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu1b, hu1a⟩))
        have := (card_le_card hsub).trans (hlin_Out eb heb_Out ea hea_Out hab.symm); rw [card_pair hzu1] at this; omega
      · exact absurd h1z (heb_forb2 z ((hN3_mem u2 (hU_sub_Vout hu2U) z).mpr ⟨hzu2, ec, hec_Out, hu2c, h2z⟩))
      · exact absurd h2z (hed_forb1 z ((hN3_mem u1 (hU_sub_Vout hu1U) z).mpr ⟨hzu1, eb, heb_Out, hu1b, h1z⟩))
      · exfalso; have hsub : ({z, u3} : Finset _) ⊆ ec ∩ ea := insert_subset (mem_inter.mpr ⟨h1z, h2z⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu3c, hu3a⟩))
        have := (card_le_card hsub).trans (hlin_Out ec hec_Out ea hea_Out hac.symm); rw [card_pair hzu3] at this; omega
      · exact absurd h2z (heb_forb2 z ((hN3_mem u2 (hU_sub_Vout hu2U) z).mpr ⟨hzu2, ec, hec_Out, hu2c, h1z⟩))
      · exfalso; have hsub : ({z, u2} : Finset _) ⊆ ec ∩ ed := insert_subset (mem_inter.mpr ⟨h1z, h2z⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu2c, hu2d⟩))
        have := (card_le_card hsub).trans (hlin_Out ec hec_Out ed hed_Out hcd); rw [card_pair hzu2] at this; omega
      · exact absurd h1z (hed_forb1 z ((hN3_mem u1 (hU_sub_Vout hu1U) z).mpr ⟨hzu1, ea, hea_Out, hu1a, h2z⟩))
      · exact absurd h1z (hed_forb1 z ((hN3_mem u1 (hU_sub_Vout hu1U) z).mpr ⟨hzu1, eb, heb_Out, hu1b, h2z⟩))
      · exfalso; have hsub : ({z, u2} : Finset _) ⊆ ed ∩ ec := insert_subset (mem_inter.mpr ⟨h1z, h2z⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu2d, hu2c⟩))
        have := (card_le_card hsub).trans (hlin_Out ed hed_Out ec hec_Out hcd.symm); rw [card_pair hzu2] at this; omega
    -- Hence h = p (since q, r only appear in 1 of {tOf c0, tOf c1}, so d3 q <= 2, d3 r <= 2!) and p is in EXACTLY 1 of {ea, eb, ec, ed}!
    have hp_in_Out' : p ∈ ea ∨ p ∈ eb ∨ p ∈ ec ∨ p ∈ ed := by
      have hp_eq : h = p := by
        simp only [mem_insert, mem_singleton] at hh_pqr
        rcases hh_pqr with hhp | hhq | hhr
        · exact hhp
        · exfalso
          have hq1 : (Out'.filter fun t => q ∈ t).card ≤ 1 := hpqr_le1 q (by simp)
          have hsub : Out.filter (fun t => q ∈ t) ⊆ insert (tOf c0) (Out'.filter fun t => q ∈ t) := fun t ht => by
            by_cases h0 : t = tOf c0; exact h0 ▸ by simp
            have h1 : t ≠ tOf c1 := fun h' => by
              have : q ∈ tOf c1 ∩ Vout := mem_inter.mpr ⟨h' ▸ (mem_filter.mp ht).2, hVout_eq ▸ by simp⟩
              rw [ht1_eq] at this; simp [hpq.symm, hqr] at this
            exact mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp ht).1, by simp [h0, h1]⟩, (mem_filter.mp ht).2⟩)
          have := (card_le_card hsub).trans (card_insert_le _ _); rw [hd_Out_eq q (hVout_eq ▸ by simp)] at this
          rw [hhq] at hdh_ge3; omega
        · exfalso
          have hr1 : (Out'.filter fun t => r ∈ t).card ≤ 1 := hpqr_le1 r (by simp)
          have hsub : Out.filter (fun t => r ∈ t) ⊆ insert (tOf c1) (Out'.filter fun t => r ∈ t) := fun t ht => by
            by_cases h1 : t = tOf c1; exact h1 ▸ by simp
            have h0 : t ≠ tOf c0 := fun h' => by
              have : r ∈ tOf c0 ∩ Vout := mem_inter.mpr ⟨h' ▸ (mem_filter.mp ht).2, hVout_eq ▸ by simp⟩
              rw [ht0_eq] at this; simp [hpr.symm, hqr.symm] at this
            exact mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp ht).1, by simp [h0, h1]⟩, (mem_filter.mp ht).2⟩)
          have := (card_le_card hsub).trans (card_insert_le _ _); rw [hd_Out_eq r (hVout_eq ▸ by simp)] at this
          rw [hhr] at hdh_ge3; omega
      by_contra hno; push Not at hno
      have hsub : Out.filter (fun t => p ∈ t) ⊆ {tOf c0, tOf c1} := fun t ht => by
        by_contra h01
        have hm : t ∈ Out' := mem_sdiff.mpr ⟨(mem_filter.mp ht).1, h01⟩
        rw [hOut'_4] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact hno.1 (mem_filter.mp ht).2
        · exact hno.2.1 (mem_filter.mp ht).2
        · exact hno.2.2.1 (mem_filter.mp ht).2
        · exact hno.2.2.2 (mem_filter.mp ht).2
      have := card_le_card hsub; rw [hd_Out_eq p (hVout_eq ▸ by simp), card_pair (fun h' => hc01 (htOf_inj h'))] at this
      rw [hp_eq] at hdh_ge3; omega
    -- Also eb ∩ {p,q,r} is nonempty (since |eb ∩ Vout| >= 2 and u2, u3 ∉ eb) and ed ∩ {p,q,r} is nonempty (u1, u3 ∉ ed)!
    have heb_pqr : ∃ x ∈ ({p, q, r} : Finset (Fin 13)), x ∈ eb := by
      have hpos : 0 < ((eb ∩ Vout).erase u1).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨hu1b, hU_sub_Vout hu1U⟩)]; have := ht_ge2 eb heb_Out; omega
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      have hxu1 := (mem_erase.mp hx).1; have hxe := (mem_inter.mp (mem_erase.mp hx).2).1; have hxV := (mem_inter.mp (mem_erase.mp hx).2).2
      rw [hVout_eq] at hxV
      refine ⟨x, (mem_union.mp hxV).resolve_left fun hxU => ?_, hxe⟩
      rw [hU_eq] at hxU; simp only [mem_insert, mem_singleton] at hxU
      rcases hxU with rfl | rfl | rfl; exact hxu1 rfl; exact hu2nb hxe; exact hu3nb hxe
    have hed_pqr : ∃ y ∈ ({p, q, r} : Finset (Fin 13)), y ∈ ed := by
      have hpos : 0 < ((ed ∩ Vout).erase u2).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨hu2d, hU_sub_Vout hu2U⟩)]; have := ht_ge2 ed hed_Out; omega
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      have hyu2 := (mem_erase.mp hy).1; have hye := (mem_inter.mp (mem_erase.mp hy).2).1; have hyV := (mem_inter.mp (mem_erase.mp hy).2).2
      rw [hVout_eq] at hyV
      refine ⟨y, (mem_union.mp hyV).resolve_left fun hyU => ?_, hye⟩
      rw [hU_eq] at hyU; simp only [mem_insert, mem_singleton] at hyU
      rcases hyU with rfl | rfl | rfl; exact hu1nd hye; exact hyu2 rfl; exact hu3nd hye
    obtain ⟨x, hx_pqr, hx_eb⟩ := heb_pqr
    obtain ⟨y, hy_pqr, hy_ed⟩ := hed_pqr
    have hxy : x ≠ y := fun h' => by
      have h1 : eb ∈ Out'.filter (fun t => x ∈ t) := mem_filter.mpr ⟨heb_Out', hx_eb⟩
      have h2 : ed ∈ Out'.filter (fun t => x ∈ t) := mem_filter.mpr ⟨hed_Out', h' ▸ hy_ed⟩
      exact hbd (card_le_one.mp (hpqr_le1 x hx_pqr) eb h1 ed h2)
    -- Now check all 4 locations of p ∈ {ea, eb, ec, ed}!
    -- Helper: if p ∈ ea, then x ∈ {q, r} (since p ∉ eb by hpqr_le1!) -> u1 is adjacent to BOTH p (ea) and x (eb), contradicting hno_pq/hno_pr!
    have hp_not_ea : p ∉ ea := fun hpa => by
      have hxp : x ≠ p := fun h' => hab (card_le_one.mp (hpqr_le1 p (by simp)) ea (mem_filter.mpr ⟨hea_Out', hpa⟩) eb (mem_filter.mpr ⟨heb_Out', h' ▸ hx_eb⟩))
      have hpu1 : p ≠ u1 := fun h' => Finset.disjoint_left.mp hU_disj hu1U (h' ▸ by simp)
      have hxu1 : x ≠ u1 := fun h' => Finset.disjoint_left.mp hU_disj hu1U (h' ▸ hx_pqr)
      have hpN : p ∈ N3 u1 := (hN3_mem u1 (hU_sub_Vout hu1U) p).mpr ⟨hpu1, ea, hea_Out, hu1a, hpa⟩
      have hxN : x ∈ N3 u1 := (hN3_mem u1 (hU_sub_Vout hu1U) x).mpr ⟨hxu1, eb, heb_Out, hu1b, hx_eb⟩
      simp only [mem_insert, mem_singleton] at hx_pqr
      rcases hx_pqr with h1 | h2 | h3
      · exact hxp h1
      · rw [h2] at hxN; exact hno_pq u1 hu1U ⟨hpN, hxN⟩
      · rw [h3] at hxN; exact hno_pr u1 hu1U ⟨hpN, hxN⟩
    have hp_not_ec : p ∉ ec := fun hpc => by
      have hyp : y ≠ p := fun h' => hcd (card_le_one.mp (hpqr_le1 p (by simp)) ec (mem_filter.mpr ⟨hec_Out', hpc⟩) ed (mem_filter.mpr ⟨hed_Out', h' ▸ hy_ed⟩))
      have hpu2 : p ≠ u2 := fun h' => Finset.disjoint_left.mp hU_disj hu2U (h' ▸ by simp)
      have hyu2 : y ≠ u2 := fun h' => Finset.disjoint_left.mp hU_disj hu2U (h' ▸ hy_pqr)
      have hpN : p ∈ N3 u2 := (hN3_mem u2 (hU_sub_Vout hu2U) p).mpr ⟨hpu2, ec, hec_Out, hu2c, hpc⟩
      have hyN : y ∈ N3 u2 := (hN3_mem u2 (hU_sub_Vout hu2U) y).mpr ⟨hyu2, ed, hed_Out, hu2d, hy_ed⟩
      simp only [mem_insert, mem_singleton] at hy_pqr
      rcases hy_pqr with h1 | h2 | h3
      · exact hyp h1
      · rw [h2] at hyN; exact hno_pq u2 hu2U ⟨hpN, hyN⟩
      · rw [h3] at hyN; exact hno_pr u2 hu2U ⟨hpN, hyN⟩
    -- So p ∈ eb OR p ∈ ed! Symmetric: in both cases, u3 avoids {p, other_qr} -> VF-contradiction!
    have hkill_bed : ∀ (ua ub : Fin 13) (e1' e2' e3' e4' : Finset (Fin 13)) (z : Fin 13),
        ua ∈ U → ub ∈ U → ua ≠ u3 → ub ≠ u3 →
        e1' ∈ Out → e2' ∈ Out → e3' ∈ Out → e4' ∈ Out →
        Out.filter (fun t => u3 ∈ t) = {e1', e3'} →
        ua ∈ e1' → ua ∈ e2' → ub ∈ e3' → ub ∈ e4' →
        p ∈ e2' → z ∈ ({q, r} : Finset (Fin 13)) → z ∈ e4' →
        p ∉ e1' → p ∉ e3' → z ∉ e1' → z ∉ e3' → False := by
      intro ua ub e1' e2' e3' e4' z hua hub hau3 hbu3 he1' he2' he3' he4' hu3_f hua1 hua2 hub3 hub4 hp2 hz_qr hz4 hpn1 hpn3 hzn1 hzn3
      -- Pick c ∈ {c0, c1} with tOf c ∩ Vout = {p, z}!
      have hcz : ∃ c : Fin 6, (c = c0 ∨ c = c1) ∧ tOf c ∩ Vout = {p, z} := by
        rcases mem_insert.mp hz_qr with rfl | hzr; exact ⟨c0, Or.inl rfl, ht0_eq⟩; rw [mem_singleton.mp hzr]; exact ⟨c1, Or.inr rfl, ht1_eq⟩
      obtain ⟨c, hc01', htc_eq⟩ := hcz
      have hc3 : (N3 u3 ∩ S6 c).card = 1 := by rcases hc01' with rfl | rfl; exact hN_c0_1 u3 hu3U; exact hN_c1_1 u3 hu3U
      have hca : (N3 ua ∩ S6 c).card = 1 := by rcases hc01' with rfl | rfl; exact hN_c0_1 ua hua; exact hN_c1_1 ua hua
      have hcb : (N3 ub ∩ S6 c).card = 1 := by rcases hc01' with rfl | rfl; exact hN_c0_1 ub hub; exact hN_c1_1 ub hub
      obtain ⟨f, hf⟩ := card_pos.mp (by omega : 0 < (N3 u3 ∩ S6 c).card)
      have hf_N3 := (mem_inter.mp hf).1; have hf_Sc := (mem_inter.mp hf).2
      obtain ⟨hfu3, te, hteOut, hu3te, hfte⟩ := (hN3_mem u3 (hU_sub_Vout hu3U) f).mp hf_N3
      have hte13 : te = e1' ∨ te = e3' := by
        have : te ∈ Out.filter (fun t => u3 ∈ t) := mem_filter.mpr ⟨hteOut, hu3te⟩
        rw [hu3_f] at this; simp at this; exact this
      have hf_nVout : f ∉ Vout := fun hfV => by
        have hf_tc : f ∈ tOf c ∩ Vout := hS6_Vout c ▸ mem_inter.mpr ⟨hf_Sc, hfV⟩
        rw [htc_eq] at hf_tc; simp only [mem_insert, mem_singleton] at hf_tc
        rcases hf_tc with rfl | rfl
        · rcases hte13 with rfl | rfl; exact hpn1 hfte; exact hpn3 hfte
        · rcases hte13 with rfl | rfl; exact hzn1 hfte; exact hzn3 hfte
      have hfp : f ≠ p := fun heq => hf_nVout (heq ▸ hVout_eq ▸ by simp)
      have hfz : f ≠ z := fun heq => hf_nVout (heq ▸ hVout_eq ▸ mem_union_right _ (by rcases mem_insert.mp hz_qr with rfl | h'; simp; rw [mem_singleton.mp h']; simp))
      rcases hte13 with hte1 | hte3
      · rw [hte1] at hteOut hfte
        have hfua : f ≠ ua := fun heq => hf_nVout (heq ▸ hU_sub_Vout hua)
        have hpua : p ≠ ua := fun heq => Finset.disjoint_left.mp hU_disj hua (heq ▸ by simp)
        have hsub : ({p, f} : Finset _) ⊆ N3 ua ∩ S6 c :=
          insert_subset (mem_inter.mpr ⟨(hN3_mem ua (hU_sub_Vout hua) p).mpr ⟨hpua, e2', he2', hua2, hp2⟩, hS6_tOf c (mem_inter.mp (htc_eq.symm ▸ mem_insert_self p {z})).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hN3_mem ua (hU_sub_Vout hua) f).mpr ⟨hfua, e1', he1', hua1, hfte⟩, hf_Sc⟩))
        have := card_le_card hsub; rw [card_pair hfp.symm, hca] at this; omega
      · rw [hte3] at hteOut hfte
        have hfub : f ≠ ub := fun heq => hf_nVout (heq ▸ hU_sub_Vout hub)
        have hzub : z ≠ ub := fun heq => Finset.disjoint_left.mp hU_disj hub (heq ▸ by rcases mem_insert.mp hz_qr with rfl | h'; simp; rw [mem_singleton.mp h']; simp)
        have hsub : ({z, f} : Finset _) ⊆ N3 ub ∩ S6 c :=
          insert_subset (mem_inter.mpr ⟨(hN3_mem ub (hU_sub_Vout hub) z).mpr ⟨hzub, e4', he4', hub4, hz4⟩, hS6_tOf c (mem_inter.mp (htc_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z))).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hN3_mem ub (hU_sub_Vout hub) f).mpr ⟨hfub, e3', he3', hub3, hfte⟩, hf_Sc⟩))
        have := card_le_card hsub; rw [card_pair hfz.symm, hcb] at this; omega
    have hu3_eq_ac : Out.filter (fun t => u3 ∈ t) = {ea, ec} :=
      (eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hea_Out, hu3a⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hec_Out, hu3c⟩)))
        (by rw [card_pair hac, hd_Out_eq u3 (hU_sub_Vout hu3U), hU_d2 u3 hu3U])).symm
    rcases hp_in_Out' with hpa | hpb | hpc | hpd
    · exact absurd hpa hp_not_ea
    · have hyp : y ≠ p := fun h' => hbd (card_le_one.mp (hpqr_le1 p (by simp)) eb (mem_filter.mpr ⟨heb_Out', hpb⟩) ed (mem_filter.mpr ⟨hed_Out', h' ▸ hy_ed⟩))
      have hy_qr : y ∈ ({q, r} : Finset (Fin 13)) := by simp only [mem_insert, mem_singleton] at hy_pqr ⊢; exact hy_pqr.resolve_left hyp
      have hyna : y ∉ ea := fun h' => had (card_le_one.mp (hpqr_le1 y hy_pqr) ea (mem_filter.mpr ⟨hea_Out', h'⟩) ed (mem_filter.mpr ⟨hed_Out', hy_ed⟩))
      have hync : y ∉ ec := fun h' => hcd (card_le_one.mp (hpqr_le1 y hy_pqr) ec (mem_filter.mpr ⟨hec_Out', h'⟩) ed (mem_filter.mpr ⟨hed_Out', hy_ed⟩))
      exact hkill_bed u1 u2 ea eb ec ed y hu1U hu2U hu31.symm hu32.symm hea_Out heb_Out hec_Out hed_Out
        hu3_eq_ac hu1a hu1b hu2c hu2d hpb hy_qr hy_ed hp_not_ea hp_not_ec hyna hync
    · exact absurd hpc hp_not_ec
    · have hxp : x ≠ p := fun h' => hbd (card_le_one.mp (hpqr_le1 p (by simp)) eb (mem_filter.mpr ⟨heb_Out', h' ▸ hx_eb⟩) ed (mem_filter.mpr ⟨hed_Out', hpd⟩))
      have hx_qr : x ∈ ({q, r} : Finset (Fin 13)) := by simp only [mem_insert, mem_singleton] at hx_pqr ⊢; exact hx_pqr.resolve_left hxp
      have hxna : x ∉ ea := fun h' => hab (card_le_one.mp (hpqr_le1 x hx_pqr) ea (mem_filter.mpr ⟨hea_Out', h'⟩) eb (mem_filter.mpr ⟨heb_Out', hx_eb⟩))
      have hxnc : x ∉ ec := fun h' => hbc (card_le_one.mp (hpqr_le1 x hx_pqr) eb (mem_filter.mpr ⟨heb_Out', hx_eb⟩) ec (mem_filter.mpr ⟨hec_Out', h'⟩))
      exact hkill_bed u2 u1 ec ed ea eb x hu2U hu1U hu32.symm hu31.symm hec_Out hed_Out hea_Out heb_Out
        (by rw [hu3_eq_ac, pair_comm]) hu2c hu2d hu1a hu1b hpd hx_qr hx_eb hp_not_ec hp_not_ea hxnc hxna

set_option maxHeartbeats 1200000 in
/-- At t = 1 in hi, it is impossible for A(c0) = A(c1) = {u1, u2, u3} ⊆ D2 with avail = 3 on both c0, c1. -/
lemma fano_out6_h1_t1_contra
    (Vout : Finset (Fin 13)) (Out : Finset (Finset (Fin 13)))
    (hVout_c : Vout.card = 6) (hOut6 : Out.card = 6)
    (hlin_Out : ∀ t₁ ∈ Out, ∀ t₂ ∈ Out, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1)
    (ht_ge2 : ∀ t ∈ Out, 2 ≤ (t ∩ Vout).card)
    (ht_le3 : ∀ t ∈ Out, t.card = 3)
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
    (hS6_Vout : ∀ i, S6 i ∩ Vout = tOf i ∩ Vout)
    (N3 : Fin 13 → Finset (Fin 13))
    (hN3_mem : ∀ v ∈ Vout, ∀ w : Fin 13, w ∈ N3 v ↔ w ≠ v ∧ ∃ t ∈ Out, v ∈ t ∧ w ∈ t)
    (avail : Fin 13 → Fin 6 → ℕ)
    (havail_ge : ∀ v ∈ act, ∀ i : Fin 6, v ∉ tOf i → 6 - 2 * d3 v + (N3 v ∩ S6 i).card ≤ avail v i)
    (s : Fin 13) (hs_act : s ∈ act) (hs_min : ∀ v ∈ act, d3 s ≤ d3 v)
    (A_last : Finset (Fin 13)) (hA_sub : A_last ⊆ act) (hA_card : A_last.card = min act.card 4)
    (hs_A : s ∈ A_last)
    (hD01_A : ∀ v ∈ Vout, d3 v ≤ 1 → v ∈ A_last)
    (rem : Fin 13 → ℕ)
    (hrem_def : ∀ v, rem v = if v ∈ act then (7 - 2 * d3 v - (if v = s then 1 else 0)) - (if v ∈ A_last then 1 else 0) else 0)
    (forbid : Fin 13 → Finset (Fin 6))
    (hmem_tOf_forb : ∀ v ∈ Vout, ∀ i : Fin 6, v ∈ tOf i → i ∈ forbid v)
    (hforb_d1s : s ∈ D1 → (forbid s).card = 1)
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
    (c0 c1 : Fin 6) (hc01 : c0 ≠ c1)
    (U : Finset (Fin 13)) (hU_c3 : U.card = 3) (hU_sub_D2 : U ⊆ D2)
    (hA0_eq : (Finset.univ.filter fun v : Fin 13 => c0 ∈ Sch v) = U)
    (hA1_eq : (Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch v) = U)
    (hav0 : ∀ v ∈ U, avail v c0 = 3) (hav1 : ∀ v ∈ U, avail v c1 = 3) :
    False := by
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
  have hD2_sub_act : D2 ⊆ act := fun v hv => by rw [hact_def]; exact mem_filter.mpr ⟨hD2_V v hv, by have := hD2_d v hv; omega⟩
  have hU_sub_act : U ⊆ act := hU_sub_D2.trans hD2_sub_act
  have hU_sub_Vout : U ⊆ Vout := hU_sub_act.trans hact_sub_Vout
  have hU_d2 : ∀ v ∈ U, d3 v = 2 := fun v hv => hD2_d v (hU_sub_D2 hv)
  have hc0_in : ∀ v ∈ U, c0 ∈ Sch v := fun v hv =>
    (mem_filter.mp (show v ∈ Finset.univ.filter fun x : Fin 13 => c0 ∈ Sch x from hA0_eq.symm ▸ hv)).2
  have hc1_in : ∀ v ∈ U, c1 ∈ Sch v := fun v hv =>
    (mem_filter.mp (show v ∈ Finset.univ.filter fun x : Fin 13 => c1 ∈ Sch x from hA1_eq.symm ▸ hv)).2
  -- s ∉ U (since if s ∈ U ⊆ D2 then rem s = 1, contradicting c0, c1 ∈ Sch s!)
  have hs_nU : s ∉ U := fun hsU => by
    have hrem1 : rem s = 1 := by rw [hrem_def s, if_pos hs_act, if_pos rfl, if_pos hs_A, hU_d2 s hsU]
    have hsub : ({c0, c1} : Finset (Fin 6)) ⊆ Sch s := insert_subset (hc0_in s hsU) (singleton_subset_iff.mpr (hc1_in s hsU))
    have hc := card_le_card hsub; rw [card_pair hc01, hSch_c s, hrem1] at hc; omega
  have hact_ge4 : 4 ≤ act.card := by
    have hsub : insert s U ⊆ act := insert_subset hs_act hU_sub_act
    have := card_le_card hsub; rw [card_insert_of_notMem hs_nU, hU_c3] at this; omega
  have hH_le2 : H.card ≤ 2 := by omega
  have hH_ge1 : 1 ≤ H.card := card_pos.mpr hH_pos
  -- U avoids tOf c0 and tOf c1
  have hU_nt0 : ∀ v ∈ U, v ∉ tOf c0 := fun v hv hvt =>
    Finset.disjoint_left.mp (hSch_disj v) (hc0_in v hv) (hmem_tOf_forb v (hU_sub_Vout hv) c0 hvt)
  have hU_nt1 : ∀ v ∈ U, v ∉ tOf c1 := fun v hv hvt =>
    Finset.disjoint_left.mp (hSch_disj v) (hc1_in v hv) (hmem_tOf_forb v (hU_sub_Vout hv) c1 hvt)
  -- For v ∈ U, |N3 v ∩ S6 c0| = 1 and |N3 v ∩ S6 c1| = 1
  have hN_c0_1 : ∀ v ∈ U, (N3 v ∩ S6 c0).card = 1 := fun v hv => by
    have hge1 : 1 ≤ (N3 v ∩ S6 c0).card :=
      card_pos.mpr (hforb_d2_miss v (hU_sub_D2 hv) c0 (Finset.disjoint_left.mp (hSch_disj v) (hc0_in v hv))).2
    have hle1 : (N3 v ∩ S6 c0).card ≤ 1 := by
      have := havail_ge v (hU_sub_act hv) c0 (hU_nt0 v hv); rw [hU_d2 v hv, hav0 v hv] at this; omega
    omega
  have hN_c1_1 : ∀ v ∈ U, (N3 v ∩ S6 c1).card = 1 := fun v hv => by
    have hge1 : 1 ≤ (N3 v ∩ S6 c1).card :=
      card_pos.mpr (hforb_d2_miss v (hU_sub_D2 hv) c1 (Finset.disjoint_left.mp (hSch_disj v) (hc1_in v hv))).2
    have hle1 : (N3 v ∩ S6 c1).card ≤ 1 := by
      have := havail_ge v (hU_sub_act hv) c1 (hU_nt1 v hv); rw [hU_d2 v hv, hav1 v hv] at this; omega
    omega
  -- Define Rest = Vout \ U (card 3), Out' = Out \ {tOf c0, tOf c1} (card 4)
  let Rest := Vout \ U
  have hRest_c3 : Rest.card = 3 := by rw [card_sdiff_of_subset hU_sub_Vout, hVout_c, hU_c3]
  have ht0_sub_Rest : tOf c0 ∩ Vout ⊆ Rest := fun z hz =>
    mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun hzU => hU_nt0 z hzU (mem_inter.mp hz).1⟩
  have ht1_sub_Rest : tOf c1 ∩ Vout ⊆ Rest := fun z hz =>
    mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun hzU => hU_nt1 z hzU (mem_inter.mp hz).1⟩
  have ht0_c2 : (tOf c0 ∩ Vout).card = 2 ∧ (tOf c1 ∩ Vout).card = 2 := by
    have h0g := ht_ge2 _ (htOf_Out c0); have h1g := ht_ge2 _ (htOf_Out c1)
    have h0l := (card_le_card ht0_sub_Rest).trans (le_of_eq hRest_c3)
    have h1l := (card_le_card ht1_sub_Rest).trans (le_of_eq hRest_c3)
    have hlin01 := hlin_Out _ (htOf_Out c0) _ (htOf_Out c1) (fun h => hc01 (htOf_inj h))
    have hint : ((tOf c0 ∩ Vout) ∩ (tOf c1 ∩ Vout)).card ≤ 1 :=
      (card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).1, (mem_inter.mp (mem_inter.mp hz).2).1⟩).trans hlin01
    have hun := card_union_add_card_inter (tOf c0 ∩ Vout) (tOf c1 ∩ Vout)
    have hule : ((tOf c0 ∩ Vout) ∪ (tOf c1 ∩ Vout)).card ≤ 3 :=
      (card_le_card (union_subset ht0_sub_Rest ht1_sub_Rest)).trans (le_of_eq hRest_c3)
    omega
  -- Hence (tOf c0 ∩ Vout) and (tOf c1 ∩ Vout) are two pairs {p, q} and {p, r} inside Rest = {p, q, r}!
  have hex_pqr : ∃ p q r : Fin 13, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      Rest = {p, q, r} ∧ tOf c0 ∩ Vout = {p, q} ∧ tOf c1 ∩ Vout = {p, r} := by
    have hlin01 := hlin_Out _ (htOf_Out c0) _ (htOf_Out c1) (fun h => hc01 (htOf_inj h))
    have hint_le : ((tOf c0 ∩ Vout) ∩ (tOf c1 ∩ Vout)).card ≤ 1 :=
      (card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).1, (mem_inter.mp (mem_inter.mp hz).2).1⟩).trans hlin01
    have hun := card_union_add_card_inter (tOf c0 ∩ Vout) (tOf c1 ∩ Vout)
    have hule : ((tOf c0 ∩ Vout) ∪ (tOf c1 ∩ Vout)).card ≤ 3 :=
      (card_le_card (union_subset ht0_sub_Rest ht1_sub_Rest)).trans (le_of_eq hRest_c3)
    have hint1 : ((tOf c0 ∩ Vout) ∩ (tOf c1 ∩ Vout)).card = 1 := by omega
    obtain ⟨p, hp_eq⟩ := card_eq_one.mp hint1
    have hp0 : p ∈ tOf c0 ∩ Vout := (mem_inter.mp (hp_eq ▸ mem_singleton_self p)).1
    have hp1 : p ∈ tOf c1 ∩ Vout := (mem_inter.mp (hp_eq ▸ mem_singleton_self p)).2
    have hq1 : ((tOf c0 ∩ Vout).erase p).card = 1 := by rw [card_erase_of_mem hp0, ht0_c2.1]
    have hr1 : ((tOf c1 ∩ Vout).erase p).card = 1 := by rw [card_erase_of_mem hp1, ht0_c2.2]
    obtain ⟨q, hq_eq⟩ := card_eq_one.mp hq1
    obtain ⟨r, hr_eq⟩ := card_eq_one.mp hr1
    have hqp : q ≠ p := (mem_erase.mp (hq_eq ▸ mem_singleton_self q)).1
    have hq0 : q ∈ tOf c0 ∩ Vout := (mem_erase.mp (hq_eq ▸ mem_singleton_self q)).2
    have hrp : r ≠ p := (mem_erase.mp (hr_eq ▸ mem_singleton_self r)).1
    have hr1' : r ∈ tOf c1 ∩ Vout := (mem_erase.mp (hr_eq ▸ mem_singleton_self r)).2
    have hqr : q ≠ r := fun heq => by
      have hqi : q ∈ (tOf c0 ∩ Vout) ∩ (tOf c1 ∩ Vout) := mem_inter.mpr ⟨hq0, heq ▸ hr1'⟩
      exact hqp (mem_singleton.mp (hp_eq ▸ hqi))
    have ht0_eq : tOf c0 ∩ Vout = {p, q} := by
      rw [← insert_erase hp0, hq_eq]
    have ht1_eq : tOf c1 ∩ Vout = {p, r} := by
      rw [← insert_erase hp1, hr_eq]
    have hRest_eq : Rest = {p, q, r} := by
      have hsub : ({p, q, r} : Finset (Fin 13)) ⊆ Rest :=
        insert_subset (ht0_sub_Rest hp0) (insert_subset (ht0_sub_Rest hq0) (singleton_subset_iff.mpr (ht1_sub_Rest hr1')))
      exact (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem (by simp [hqp.symm, hrp.symm]), card_pair hqr, hRest_c3])).symm
    exact ⟨p, q, r, hqp.symm, hrp.symm, hqr, hRest_eq, ht0_eq, ht1_eq⟩
  obtain ⟨p, q, r, hpq, hpr, hqr, hRest_eq, ht0_eq, ht1_eq⟩ := hex_pqr
  -- Note: EVERY v ∈ Rest has d3 v >= 1! (p has d3 >= 2, q >= 1, r >= 1)
  have hD0_empty : D0.card = 0 := by
    by_contra hne
    obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < D0.card)
    have hv0V := hD0_V v0 hv0; have hv0d := hD0_d v0 hv0
    have hv0_nU : v0 ∉ U := fun h => by have := hU_d2 v0 h; omega
    have hv0R : v0 ∈ Rest := mem_sdiff.mpr ⟨hv0V, hv0_nU⟩
    rw [hRest_eq] at hv0R; simp only [mem_insert, mem_singleton] at hv0R
    rcases hv0R with hp | hq | hr
    · rw [hp] at hv0V hv0d
      have : 1 ≤ d3 p := by rw [← hd_Out_eq p hv0V]; exact card_pos.mpr ⟨tOf c0, mem_filter.mpr ⟨htOf_Out c0, (mem_inter.mp (ht0_eq.symm ▸ mem_insert_self p {q})).1⟩⟩
      omega
    · rw [hq] at hv0V hv0d
      have : 1 ≤ d3 q := by rw [← hd_Out_eq q hv0V]; exact card_pos.mpr ⟨tOf c0, mem_filter.mpr ⟨htOf_Out c0, (mem_inter.mp (ht0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self q))).1⟩⟩
      omega
    · rw [hr] at hv0V hv0d
      have : 1 ≤ d3 r := by rw [← hd_Out_eq r hv0V]; exact card_pos.mpr ⟨tOf c1, mem_filter.mpr ⟨htOf_Out c1, (mem_inter.mp (ht1_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r))).1⟩⟩
      omega
  -- Split: H.card = 2 vs H.card = 1
  by_cases hH2 : H.card = 2
  · -- H.card = 2: act = insert s U (card 4), A_last = act, every u ∈ U has rem u = 2 -> Sch u = {c0, c1}!
    have hact4 : act.card = 4 := by omega
    have hAeq : A_last = act := eq_of_subset_of_card_le hA_sub (by rw [hA_card, hact4]; omega)
    have hact_eq : act = insert s U := eq_of_subset_of_card_le (insert_subset hs_act hU_sub_act)
      (by rw [card_insert_of_notMem hs_nU, hU_c3, hact4]) |>.symm
    have hU_Sch : ∀ u ∈ U, Sch u = {c0, c1} := fun u hu => by
      have hus : u ≠ s := fun h => hs_nU (h ▸ hu)
      have hrem2 : rem u = 2 := by rw [hrem_def u, if_pos (hU_sub_act hu), if_neg hus, if_pos (hAeq.symm ▸ hU_sub_act hu), hU_d2 u hu]
      exact (eq_of_subset_of_card_le (insert_subset (hc0_in u hu) (singleton_subset_iff.mpr (hc1_in u hu)))
        (by rw [card_pair hc01, hSch_c u, hrem2])).symm
    -- Every c' ∉ {c0, c1} has load <= 1 (only s can be in Sch)!
    have hlo_all : ∀ c' : Fin 6, c' ≠ c0 → c' ≠ c1 → (Finset.univ.filter fun v : Fin 13 => c' ∈ Sch v).card ≤ 1 := by
      intro c' h0 h1
      have hsub : (Finset.univ.filter fun v : Fin 13 => c' ∈ Sch v) ⊆ {s} := by
        intro v hv; have hvc := (mem_filter.mp hv).2
        have hvact : v ∈ act := by
          by_contra hna; have : (Sch v).card = 0 := by rw [hSch_c v, hrem_def v, if_neg hna]
          have := card_pos.mpr ⟨c', hvc⟩; omega
        rw [hact_eq] at hvact
        rcases mem_insert.mp hvact with rfl | hvU
        · exact mem_singleton_self v
        · rw [hU_Sch v hvU] at hvc; simp [h0, h1] at hvc
      exact (card_le_card hsub).trans (by rw [card_singleton])
    -- Pick c_lo ∉ {c0, c1} and apply hcut -> R ⊆ {c0, c1} -> ALL 4 colors outside {c0, c1} are in forbid u for all u ∈ U!
    have hex_lo : ∃ c_lo : Fin 6, c_lo ≠ c0 ∧ c_lo ≠ c1 := by
      have hcard : (Finset.univ \ ({c0, c1} : Finset (Fin 6))).card = 4 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hc01]
      obtain ⟨c_lo, hc_lo⟩ := card_pos.mp (by omega : 0 < (Finset.univ \ ({c0, c1} : Finset (Fin 6))).card)
      exact ⟨c_lo, by simp at hc_lo; exact hc_lo.1, by simp at hc_lo; exact hc_lo.2⟩
    obtain ⟨c_lo, hlo0, hlo1⟩ := hex_lo
    have hload0 : (Finset.univ.filter fun v : Fin 13 => c0 ∈ Sch v).card = 3 := by rw [hA0_eq, hU_c3]
    obtain ⟨R, hc0R, hcloR, hR_ge2, hR_cut⟩ := hcut c0 c_lo (by have := hlo_all c_lo hlo0 hlo1; omega)
    have hR_sub : R ⊆ {c0, c1} := fun c hcR => by
      by_contra hnc; simp only [mem_insert, mem_singleton, not_or] at hnc
      have := hR_ge2 c hcR; have := hlo_all c hnc.1 hnc.2; omega
    -- For every u ∈ U and every c' ∉ {c0, c1}, c' ∈ forbid u!
    have hU_forb_all : ∀ u ∈ U, ∀ c' : Fin 6, c' ≠ c0 → c' ≠ c1 → c' ∈ forbid u := fun u hu c' h0 h1 => by
      have hc'nR : c' ∉ R := fun h => by have := hR_sub h; simp [h0, h1] at this
      have hdisj := hR_cut c0 hc0R u (hc0_in u hu) c' hc'nR
      exact hdisj.resolve_left fun h => by rw [hU_Sch u hu] at h; simp [h0, h1] at h
    -- Therefore EVERY edge t ∈ Out' = Out \ {tOf c0, tOf c1} touching ANY u ∈ U has |t ∩ Vout| = 2!
    -- Wait: even simpler! Count sum_{t ∈ Out'} |t ∩ H|!
    -- First, if some t ∈ Out' has u ∈ t (u ∈ U) and z1, z2 ∈ t ∩ Vout (3 distinct vertices):
    -- Wait: u has d3 u = 2, both edges in Out'. Let e1, e2 be u's two edges in Out'.
    -- Since ALL 4 edges of Out' are in forbid u, the other 2 edges of Out' are disjoint from N3 u!
    -- Even better: for EVERY u ∈ U, u's two edges in Out' contain u, and the other 2 edges of Out' avoid N3 u.
    -- So for ANY two u1, u2 ∈ U: u1, u2 CANNOT share an edge? Wait: if u1, u2 share an edge e_a ∈ Out', then
    -- u1's OTHER edge e_1 hits u1 ∈ N3(u2) -> e_1 ∉ forbid u2 (unless u2 ∈ e_1, impossible by hlin!) -> CONTRADICTION!
    -- WHOA!! U IS AN INDEPENDENT SET IN Out'!!
    have hU_indep : ∀ t ∈ Out, (t ∩ U).card ≤ 1 := by
      intro t ht; by_contra hgt; push Not at hgt
      obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < (t ∩ U).card)
      have hu1t := (mem_inter.mp hu1).1; have hu1U := (mem_inter.mp hu1).2
      have hu2t := (mem_inter.mp hu2).1; have hu2U := (mem_inter.mp hu2).2
      -- u1 has a second edge t' ≠ t in Out
      have hd1 : (Out.filter fun b => u1 ∈ b).card = 2 := by rw [hd_Out_eq u1 (hU_sub_Vout hu1U), hU_d2 u1 hu1U]
      have hpos : 0 < ((Out.filter fun b => u1 ∈ b).erase t).card := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨ht, hu1t⟩), hd1]; omega
      obtain ⟨t', ht'⟩ := card_pos.mp hpos
      have ht'ne : t' ≠ t := (mem_erase.mp ht').1
      have ht'Out : t' ∈ Out := (mem_filter.mp (mem_erase.mp ht').2).1
      have hu1t' : u1 ∈ t' := (mem_filter.mp (mem_erase.mp ht').2).2
      -- Find i' : Fin 6 with tOf i' = t'
      have himg : Finset.univ.image tOf = Out := eq_of_subset_of_card_le
        (fun x hx => by rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact htOf_Out i)
        (by rw [card_image_of_injective _ htOf_inj, card_univ, Fintype.card_fin, hOut6])
      obtain ⟨i', _, hi'eq⟩ := mem_image.mp (himg.symm ▸ ht'Out)
      have hi'0 : i' ≠ c0 := fun h => hU_nt0 u1 hu1U (h ▸ hi'eq.symm ▸ hu1t')
      have hi'1 : i' ≠ c1 := fun h => hU_nt1 u1 hu1U (h ▸ hi'eq.symm ▸ hu1t')
      have hu2nt' : u2 ∉ tOf i' := fun hu2t' => by
        have hsub : ({u1, u2} : Finset (Fin 13)) ⊆ t ∩ t' :=
          insert_subset (mem_inter.mpr ⟨hu1t, hu1t'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu2t, hi'eq ▸ hu2t'⟩))
        have := (card_le_card hsub).trans (hlin_Out t ht t' ht'Out ht'ne.symm); rw [card_pair hu12] at this; omega
      have hu1_N3 : u1 ∈ N3 u2 := (hN3_mem u2 (hU_sub_Vout hu2U) u1).mpr ⟨hu12, t, ht, hu2t, hu1t⟩
      have hnf := hforb_d2_hit u2 (hU_sub_D2 hu2U) i' hu2nt' ⟨u1, mem_inter.mpr ⟨hu1_N3, hS6_tOf i' (hi'eq.symm ▸ hu1t')⟩⟩
      exact hnf (hU_forb_all u2 hu2U i' hi'0 hi'1)
    -- Contradiction: sum_{u ∈ U} d3 u = 6, all inside the 4 edges Out \ {tOf c0, tOf c1}, each holding <= 1 of U -> 6 <= 4!
    let Out' := Out \ {tOf c0, tOf c1}
    have hOut'_c : Out'.card = 4 := by
      have hsub : ({tOf c0, tOf c1} : Finset _) ⊆ Out := insert_subset (htOf_Out c0) (singleton_subset_iff.mpr (htOf_Out c1))
      rw [card_sdiff_of_subset hsub, hOut6, card_pair (fun h => hc01 (htOf_inj h))]
    have hsum6 : ∑ u ∈ U, d3 u = 6 := by
      calc ∑ u ∈ U, d3 u = ∑ _u ∈ U, 2 := sum_congr rfl hU_d2
        _ = 6 := by rw [sum_const, smul_eq_mul, hU_c3]
    have hsum_le4 : ∑ u ∈ U, d3 u ≤ 4 := by
      calc ∑ u ∈ U, d3 u
          = ∑ u ∈ U, (Out'.filter fun t => u ∈ t).card := sum_congr rfl fun u hu => by
              rw [← hd_Out_eq u (hU_sub_Vout hu)]; congr 1; ext t; simp only [Out', mem_filter, mem_sdiff, mem_insert, mem_singleton]
              exact ⟨fun ⟨ht, hut⟩ => ⟨⟨ht, by rintro (rfl | rfl); exact hU_nt0 u hu hut; exact hU_nt1 u hu hut⟩, hut⟩,
                     fun ⟨⟨ht, _⟩, hut⟩ => ⟨ht, hut⟩⟩
        _ = ∑ u ∈ U, ∑ t ∈ Out', if u ∈ t then 1 else 0 := sum_congr rfl fun _ _ => by rw [card_filter]
        _ = ∑ t ∈ Out', ∑ u ∈ U, if u ∈ t then 1 else 0 := sum_comm
        _ = ∑ t ∈ Out', (t ∩ U).card := sum_congr rfl fun t _ => by
              rw [← card_filter]; congr 1; ext u; simp only [mem_filter, mem_inter, and_comm]
        _ ≤ ∑ _t ∈ Out', 1 := sum_le_sum fun t ht => hU_indep t (mem_sdiff.mp ht).1
        _ = 4 := by rw [sum_const, smul_eq_mul, mul_one, hOut'_c]
    omega
  · -- H.card = 1: H = {h}, act = 5, Rest = {h, s, w} = {p, q, r}!
    have hH1 : H.card = 1 := by omega
    have hact5 : act.card = 5 := by omega
    obtain ⟨h, hh_eq⟩ := card_eq_one.mp hH1
    have hhH : h ∈ H := hh_eq ▸ mem_singleton_self h
    have hhV : h ∈ Vout := hH_sub_Vout hhH
    have hdh_ge3 : 3 ≤ d3 h := hH_d h hhH
    have hdh_le4 : d3 h ≤ 4 := hd4 h hhV
    have hhR : h ∈ Rest := mem_sdiff.mpr ⟨hhV, fun hhU => by have := hU_d2 h hhU; omega⟩
    have hsR : s ∈ Rest := mem_sdiff.mpr ⟨hact_sub_Vout hs_act, hs_nU⟩
    have hhs : h ≠ s := fun heq => by have := hact_d s hs_act; rw [← heq] at this; omega
    have hw_c1 : (Rest \ {h, s}).card = 1 := by
      have hsub : ({h, s} : Finset (Fin 13)) ⊆ Rest := insert_subset hhR (singleton_subset_iff.mpr hsR)
      rw [card_sdiff_of_subset hsub, hRest_c3, card_pair hhs]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp hw_c1
    have hwR : w ∈ Rest := (mem_sdiff.mp (hw_eq ▸ mem_singleton_self w)).1
    have hwh : w ≠ h := fun heq => (mem_sdiff.mp (hw_eq ▸ mem_singleton_self w)).2 (heq ▸ by simp)
    have hws : w ≠ s := fun heq => (mem_sdiff.mp (hw_eq ▸ mem_singleton_self w)).2 (heq ▸ by simp)
    have hwV : w ∈ Vout := (mem_sdiff.mp hwR).1
    have hw_nU : w ∉ U := (mem_sdiff.mp hwR).2
    have hw_act : w ∈ act := (mem_union.mp (hH_act_part.1.symm ▸ hwV)).resolve_left fun hwH => hwh (mem_singleton.mp (hh_eq ▸ hwH))
    have hdw_le2 : d3 w ≤ 2 := hact_d w hw_act
    have hds_le2 : d3 s ≤ 2 := hact_d s hs_act
    have hdw_pos : 1 ≤ d3 w := by
      by_contra h0; have : w ∈ D0 := hD0_def.symm ▸ mem_filter.mpr ⟨hwV, by omega⟩
      have := card_pos.mpr ⟨w, this⟩; omega
    have hds_pos : 1 ≤ d3 s := by
      by_contra h0; have : s ∈ D0 := hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩
      have := card_pos.mpr ⟨s, this⟩; omega
    have hRest_hsw : Rest = {h, s, w} := by
      have hsub : ({h, s, w} : Finset (Fin 13)) ⊆ Rest := insert_subset hhR (insert_subset hsR (singleton_subset_iff.mpr hwR))
      exact (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem (by simp [hhs, hwh.symm]), card_pair hws.symm, hRest_c3])).symm
    have hact_split : act = insert s (insert w U) := by
      have hsub : insert s (insert w U) ⊆ act := insert_subset hs_act (insert_subset hw_act hU_sub_act)
      have hc : (insert s (insert w U)).card = 5 := by
        rw [card_insert_of_notMem (by simp [hws.symm, hs_nU]), card_insert_of_notMem hw_nU, hU_c3]
      exact (eq_of_subset_of_card_le hsub (by omega)).symm
    -- Compute sum rem = 10 + (if d3 s = 1 then 2 else 0) + (if d3 w = 1 then 2 else 0)
    have hsum_rem_eq : ∑ v : Fin 13, rem v = 10 + (if d3 s = 1 then 2 else 0) + (if d3 w = 1 then 2 else 0) := by
      have hsum_act : ∑ v : Fin 13, rem v = ∑ v ∈ act, rem v := by
        rw [← sum_subset (subset_univ act)]; intro v _ hvn; rw [hrem_def v, if_neg hvn]
      rw [hsum_act]
      have hadd : ∑ v ∈ act, (rem v + 2 * d3 v + (if v = s then 1 else 0) + (if v ∈ A_last then 1 else 0)) =
          ∑ _v ∈ act, 7 := sum_congr rfl fun v hv => by
        have hdv : d3 v ≤ 2 := hact_d v hv
        rw [hrem_def v, if_pos hv]; split_ifs <;> omega
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hact5] at hadd
      have hs1 : (∑ v ∈ act, if v = s then 1 else 0) = 1 := by
        rw [← card_filter]; have : act.filter (fun v => v = s) = {s} := by ext v; simp; exact fun h => h ▸ hs_act
        rw [this, card_singleton]
      have hA1 : (∑ v ∈ act, if v ∈ A_last then 1 else 0) = 4 := by
        rw [← card_filter]
        have heq : act.filter (fun v => v ∈ A_last) = A_last := by
          ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hv => hA_sub hv
        rw [heq, hA_card, hact5]; decide
      have hd_act : ∑ v ∈ act, d3 v = d3 s + d3 w + 6 := by
        rw [hact_split, sum_insert (by simp [hws.symm, hs_nU]), sum_insert hw_nU]
        have hU6 : ∑ v ∈ U, d3 v = 6 := by
          calc ∑ v ∈ U, d3 v = ∑ _v ∈ U, 2 := sum_congr rfl hU_d2
            _ = 6 := by rw [sum_const, smul_eq_mul, hU_c3]
        omega
      rw [hs1, hA1, hd_act] at hadd; split_ifs <;> omega
    -- Subcase A: d3 s = 1 ∧ d3 w = 1 (i.e. (4,1,1,2,2,2))
    by_cases h11 : d3 s = 1 ∧ d3 w = 1
    · rcases h11 with ⟨hds1, hdw1⟩
      -- Since d3 s = d3 w = 1, p MUST be h (otherwise p ∈ tOf c0 ∩ tOf c1 has d3 p >= 2)!
      have hp_eq_h : p = h := by
        have hp_ge2 : 2 ≤ d3 p := by
          have hpR0 : p ∈ Rest := hRest_eq.symm ▸ mem_insert_self p {q, r}
          rw [← hd_Out_eq p (mem_sdiff.mp hpR0).1]
          have hsub : ({tOf c0, tOf c1} : Finset _) ⊆ Out.filter fun t => p ∈ t :=
            insert_subset (mem_filter.mpr ⟨htOf_Out c0, (mem_inter.mp (ht0_eq.symm ▸ mem_insert_self p {q})).1⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨htOf_Out c1, (mem_inter.mp (ht1_eq.symm ▸ mem_insert_self p {r})).1⟩))
          exact (by rw [card_pair (fun h' => hc01 (htOf_inj h'))] : 2 = ({tOf c0, tOf c1} : Finset _).card) ▸ card_le_card hsub
        have hpR : p ∈ Rest := hRest_eq.symm ▸ by simp
        rw [hRest_hsw] at hpR; simp only [mem_insert, mem_singleton] at hpR
        rcases hpR with rfl | rfl | rfl; rfl; omega; omega
      have hdh4 : d3 h = 4 := by
        have hVsum : ∑ v ∈ Vout, d3 v = d3 h + d3 s + d3 w + 6 := by
          rw [← hH_act_part.1, sum_union hH_act_part.2, hh_eq, sum_singleton, hact_split,
            sum_insert (by simp [hws.symm, hs_nU]), sum_insert hw_nU]
          have hU6 : ∑ v ∈ U, d3 v = 6 := by
            calc ∑ v ∈ U, d3 v = ∑ _v ∈ U, 2 := sum_congr rfl hU_d2
              _ = 6 := by rw [sum_const, smul_eq_mul, hU_c3]
          omega
        omega
      -- s and w already used their unique edges (tOf c0 and tOf c1), so Out' = Out \ {tOf c0, tOf c1} avoids s and w!
      let Out' := Out \ {tOf c0, tOf c1}
      have hOut'_c : Out'.card = 4 := by
        have hsub : ({tOf c0, tOf c1} : Finset _) ⊆ Out := insert_subset (htOf_Out c0) (singleton_subset_iff.mpr (htOf_Out c1))
        rw [card_sdiff_of_subset hsub, hOut6, card_pair (fun h' => hc01 (htOf_inj h'))]
      have hsw_nOut' : ∀ t ∈ Out', s ∉ t ∧ w ∉ t := by
        have hqr_eq : ({q, r} : Finset (Fin 13)) = {s, w} := by
          have h1 : Rest.erase p = {q, r} := by rw [hRest_eq, erase_insert (by simp [hpq, hpr])]
          have h2 : Rest.erase h = {s, w} := by rw [hRest_hsw, erase_insert (by simp [hhs, hwh.symm])]
          rw [← hp_eq_h] at h2; exact h1.symm.trans h2
        have hs_in01 : s ∈ tOf c0 ∨ s ∈ tOf c1 := by
          have hm : s ∈ ({q, r} : Finset (Fin 13)) := hqr_eq.symm ▸ by simp
          rcases mem_insert.mp hm with hsq | hm'
          · exact Or.inl (hsq ▸ (mem_inter.mp (ht0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self q))).1)
          · exact Or.inr ((mem_singleton.mp hm') ▸ (mem_inter.mp (ht1_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r))).1)
        have hw_in01 : w ∈ tOf c0 ∨ w ∈ tOf c1 := by
          have hm : w ∈ ({q, r} : Finset (Fin 13)) := hqr_eq.symm ▸ by simp
          rcases mem_insert.mp hm with hwq | hm'
          · exact Or.inl (hwq ▸ (mem_inter.mp (ht0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self q))).1)
          · exact Or.inr ((mem_singleton.mp hm') ▸ (mem_inter.mp (ht1_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r))).1)
        intro t ht
        have htOut := (mem_sdiff.mp ht).1
        have ht0 : t ≠ tOf c0 := fun h' => (mem_sdiff.mp ht).2 (h' ▸ by simp)
        have ht1 : t ≠ tOf c1 := fun h' => (mem_sdiff.mp ht).2 (h' ▸ by simp)
        refine ⟨fun hst => ?_, fun hwt => ?_⟩
        · rcases hs_in01 with hs0 | hs1
          · have hsub : ({t, tOf c0} : Finset _) ⊆ Out.filter fun b => s ∈ b :=
              insert_subset (mem_filter.mpr ⟨htOut, hst⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨htOf_Out c0, hs0⟩))
            have := card_le_card hsub; rw [card_pair ht0, hd_Out_eq s (hact_sub_Vout hs_act), hds1] at this; omega
          · have hsub : ({t, tOf c1} : Finset _) ⊆ Out.filter fun b => s ∈ b :=
              insert_subset (mem_filter.mpr ⟨htOut, hst⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨htOf_Out c1, hs1⟩))
            have := card_le_card hsub; rw [card_pair ht1, hd_Out_eq s (hact_sub_Vout hs_act), hds1] at this; omega
        · rcases hw_in01 with hw0 | hw1
          · have hsub : ({t, tOf c0} : Finset _) ⊆ Out.filter fun b => w ∈ b :=
              insert_subset (mem_filter.mpr ⟨htOut, hwt⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨htOf_Out c0, hw0⟩))
            have := card_le_card hsub; rw [card_pair ht0, hd_Out_eq w hwV, hdw1] at this; omega
          · have hsub : ({t, tOf c1} : Finset _) ⊆ Out.filter fun b => w ∈ b :=
              insert_subset (mem_filter.mpr ⟨htOut, hwt⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨htOf_Out c1, hw1⟩))
            have := card_le_card hsub; rw [card_pair ht1, hd_Out_eq w hwV, hdw1] at this; omega
      -- In Out' (4 edges): h is in 2 edges (Oh'), and 2 edges avoid h (On').
      let Oh' := Out'.filter fun t => h ∈ t
      let On' := Out'.filter fun t => h ∉ t
      have hOh'2 : Oh'.card = 2 := by
        have hsp : (Out.filter fun t => h ∈ t) = Oh' ∪ {tOf c0, tOf c1} := by
          ext t; simp only [Oh', Out', mem_filter, mem_union, mem_sdiff, mem_insert, mem_singleton]
          constructor
          · rintro ⟨ht, hht⟩; by_cases h01 : t = tOf c0 ∨ t = tOf c1; exact Or.inr h01; exact Or.inl ⟨⟨ht, h01⟩, hht⟩
          · rintro (⟨⟨ht, _⟩, hht⟩ | rfl | rfl)
            · exact ⟨ht, hht⟩
            · exact ⟨htOf_Out c0, hp_eq_h ▸ (mem_inter.mp (ht0_eq.symm ▸ mem_insert_self p {q})).1⟩
            · exact ⟨htOf_Out c1, hp_eq_h ▸ (mem_inter.mp (ht1_eq.symm ▸ mem_insert_self p {r})).1⟩
        have hdj : Disjoint Oh' {tOf c0, tOf c1} := Finset.disjoint_left.mpr fun t ht => (mem_sdiff.mp (mem_filter.mp ht).1).2
        have hc := card_union_of_disjoint hdj
        rw [← hsp, hd_Out_eq h hhV, hdh4, card_pair (fun h' => hc01 (htOf_inj h'))] at hc; omega
      have hOn'2 : On'.card = 2 := by
        have hsp := card_filter_add_card_filter_not (s := Out') (fun t => h ∈ t)
        change Oh'.card + On'.card = Out'.card at hsp; omega
      -- Every t ∈ Out' has t ∩ Vout ⊆ insert h U; for t ∈ On', t ∩ Vout ⊆ U, so |t ∩ U| >= 2.
      have ht_U_on : ∀ t ∈ On', 2 ≤ (t ∩ U).card := fun t ht => by
        have hsub : t ∩ Vout ⊆ t ∩ U := fun z hz => by
          have hzt := (mem_inter.mp hz).1; have hzV := (mem_inter.mp hz).2
          have hzU : z ∈ U := by
            by_contra hnu; have hzR : z ∈ Rest := mem_sdiff.mpr ⟨hzV, hnu⟩
            rw [hRest_hsw] at hzR; simp only [mem_insert, mem_singleton] at hzR
            rcases hzR with rfl | rfl | rfl
            · exact (mem_filter.mp ht).2 hzt
            · exact (hsw_nOut' t (mem_filter.mp ht).1).1 hzt
            · exact (hsw_nOut' t (mem_filter.mp ht).1).2 hzt
          exact mem_inter.mpr ⟨hzt, hzU⟩
        exact (ht_ge2 t (mem_sdiff.mp (mem_filter.mp ht).1).1).trans (card_le_card hsub)
      have ht_U_oh : ∀ t ∈ Oh', 1 ≤ (t ∩ U).card := fun t ht => by
        have hsub : (t ∩ Vout).erase h ⊆ t ∩ U := fun z hz => by
          have hzh := (mem_erase.mp hz).1
          have hzt := (mem_inter.mp (mem_erase.mp hz).2).1; have hzV := (mem_inter.mp (mem_erase.mp hz).2).2
          have hzU : z ∈ U := by
            by_contra hnu; have hzR : z ∈ Rest := mem_sdiff.mpr ⟨hzV, hnu⟩
            rw [hRest_hsw] at hzR; simp only [mem_insert, mem_singleton] at hzR
            rcases hzR with rfl | rfl | rfl
            · exact hzh rfl
            · exact (hsw_nOut' t (mem_filter.mp ht).1).1 hzt
            · exact (hsw_nOut' t (mem_filter.mp ht).1).2 hzt
          exact mem_inter.mpr ⟨hzt, hzU⟩
        have hc := card_le_card hsub
        rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp ht).2, hhV⟩)] at hc
        have := ht_ge2 t (mem_sdiff.mp (mem_filter.mp ht).1).1; omega
      -- Sum of |t ∩ U| over Out' = sum_{u ∈ U} d3 u = 6 = 2*1 + 2*2 -> EVERY t ∈ Oh' has |t ∩ U| = 1, EVERY t ∈ On' has |t ∩ U| = 2!
      have hsum_Out'_U : ∑ t ∈ Out', (t ∩ U).card = 6 := by
        calc ∑ t ∈ Out', (t ∩ U).card
            = ∑ t ∈ Out', ∑ u ∈ U, if u ∈ t then 1 else 0 := sum_congr rfl fun t _ => by
                rw [← card_filter]; congr 1; ext u; simp only [mem_filter, mem_inter, and_comm]
          _ = ∑ u ∈ U, ∑ t ∈ Out', if u ∈ t then 1 else 0 := sum_comm
          _ = ∑ u ∈ U, (Out'.filter fun t => u ∈ t).card := sum_congr rfl fun _ _ => by rw [card_filter]
          _ = ∑ u ∈ U, d3 u := sum_congr rfl fun u hu => by
                rw [← hd_Out_eq u (hU_sub_Vout hu)]; congr 1; ext t; simp only [Out', mem_filter, mem_sdiff, mem_insert, mem_singleton]
                exact ⟨fun ⟨⟨ht, _⟩, hut⟩ => ⟨ht, hut⟩,
                       fun ⟨ht, hut⟩ => ⟨⟨ht, by rintro (rfl | rfl); exact hU_nt0 u hu hut; exact hU_nt1 u hu hut⟩, hut⟩⟩
          _ = ∑ _u ∈ U, 2 := sum_congr rfl hU_d2
          _ = 6 := by rw [sum_const, smul_eq_mul, hU_c3]
      have hOut'_split : ∑ t ∈ Out', (t ∩ U).card = ∑ t ∈ Oh', (t ∩ U).card + ∑ t ∈ On', (t ∩ U).card :=
        (sum_filter_add_sum_filter_not Out' (fun t => h ∈ t) (fun t => (t ∩ U).card)).symm
      have hOh'_sum_ge : 2 ≤ ∑ t ∈ Oh', (t ∩ U).card := by
        calc 2 = ∑ _t ∈ Oh', 1 := by rw [sum_const, smul_eq_mul, mul_one, hOh'2]
          _ ≤ _ := sum_le_sum ht_U_oh
      have hOn'_sum_ge : 4 ≤ ∑ t ∈ On', (t ∩ U).card := by
        calc 4 = ∑ _t ∈ On', 2 := by rw [sum_const, smul_eq_mul, hOn'2]
          _ ≤ _ := sum_le_sum ht_U_on
      have hOh'_eq1 : ∀ t ∈ Oh', (t ∩ U).card = 1 := fun t ht => by
        by_contra hne; have hge2 : 2 ≤ (t ∩ U).card := by have := ht_U_oh t ht; omega
        have hsp := add_sum_erase Oh' (fun b => (b ∩ U).card) ht
        have hrest : 1 ≤ ∑ b ∈ Oh'.erase t, (b ∩ U).card := by
          calc 1 = ∑ _b ∈ Oh'.erase t, 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem ht, hOh'2]
            _ ≤ _ := sum_le_sum fun b hb => ht_U_oh b (mem_of_mem_erase hb)
        omega
      have hOn'_eq2 : ∀ t ∈ On', (t ∩ U).card = 2 := fun t ht => by
        by_contra hne; have hge3 : 3 ≤ (t ∩ U).card := by have := ht_U_on t ht; omega
        have hsp := add_sum_erase On' (fun b => (b ∩ U).card) ht
        have hrest : 2 ≤ ∑ b ∈ On'.erase t, (b ∩ U).card := by
          calc 2 = ∑ _b ∈ On'.erase t, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem ht, hOn'2]
            _ ≤ _ := sum_le_sum fun b hb => ht_U_on b (mem_of_mem_erase hb)
        omega
      -- Write On' = {e1, e2}; their intersection in U has size 1 (call it u3), and the other two are u1 ∈ e1, u2 ∈ e2!
      obtain ⟨e1, e2, he12, hOn'_eq⟩ := card_eq_two.mp hOn'2
      have he1_On : e1 ∈ On' := hOn'_eq ▸ by simp
      have he2_On : e2 ∈ On' := hOn'_eq ▸ by simp
      have he12_int : ((e1 ∩ U) ∩ (e2 ∩ U)).card = 1 := by
        have h1 := hOn'_eq2 e1 he1_On; have h2 := hOn'_eq2 e2 he2_On
        have hlin' := hlin_Out e1 (mem_sdiff.mp (mem_filter.mp he1_On).1).1 e2 (mem_sdiff.mp (mem_filter.mp he2_On).1).1 he12
        have hle1 : ((e1 ∩ U) ∩ (e2 ∩ U)).card ≤ 1 :=
          (card_le_card fun z hz => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).1, (mem_inter.mp (mem_inter.mp hz).2).1⟩).trans hlin'
        have hun := card_union_add_card_inter (e1 ∩ U) (e2 ∩ U)
        have hule : ((e1 ∩ U) ∪ (e2 ∩ U)).card ≤ 3 := (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (le_of_eq hU_c3)
        omega
      obtain ⟨u3, hu3_eq⟩ := card_eq_one.mp he12_int
      have hu3_e1 : u3 ∈ e1 ∩ U := (mem_inter.mp (hu3_eq ▸ mem_singleton_self u3)).1
      have hu3_e2 : u3 ∈ e2 ∩ U := (mem_inter.mp (hu3_eq ▸ mem_singleton_self u3)).2
      have hu3U : u3 ∈ U := (mem_inter.mp hu3_e1).2
      -- u3 already has 2 edges (e1, e2) in On', so u3 is NOT in any edge of Oh', hence u3 is NOT adjacent to h, s, or w!
      have hu3_edges : Out.filter (fun t => u3 ∈ t) = {e1, e2} := by
        have hsub : ({e1, e2} : Finset _) ⊆ Out.filter fun t => u3 ∈ t :=
          insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp he1_On).1).1, (mem_inter.mp hu3_e1).1⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp he2_On).1).1, (mem_inter.mp hu3_e2).1⟩))
        exact (eq_of_subset_of_card_le hsub (by rw [card_pair he12, hd_Out_eq u3 (hU_sub_Vout hu3U), hU_d2 u3 hu3U])).symm
      -- And the other two vertices u1, u2 of U have 1 edge in On' and 1 edge in Oh' -> BOTH u1, u2 ARE adjacent to h!
      have hU_other_adj_h : ∀ u ∈ U, u ≠ u3 → h ∈ N3 u := by
        intro u hu hun3
        have hnot_both : ¬ (u ∈ e1 ∧ u ∈ e2) := fun ⟨h1, h2⟩ =>
          hun3 (mem_singleton.mp (hu3_eq ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1, hu⟩, mem_inter.mpr ⟨h2, hu⟩⟩))
        have hOn_le1 : (On'.filter fun t => u ∈ t).card ≤ 1 := by
          rw [hOn'_eq]; by_cases h1 : u ∈ e1
          · have h2 : u ∉ e2 := fun h2 => hnot_both ⟨h1, h2⟩
            have hfe : ({e1, e2} : Finset _).filter (fun t => u ∈ t) = {e1} := by
              ext t; simp only [mem_filter, mem_insert, mem_singleton]
              exact ⟨fun ht => ht.1.resolve_right fun h' => h2 (h' ▸ ht.2), fun h' => ⟨Or.inl h', h' ▸ h1⟩⟩
            rw [hfe, card_singleton]
          · have hfe : ({e1, e2} : Finset _).filter (fun t => u ∈ t) ⊆ {e2} := fun t ht => by
              have ht' := mem_filter.mp ht
              simp only [mem_insert, mem_singleton] at ht'
              exact mem_singleton.mpr (ht'.1.resolve_left fun h' => h1 (h' ▸ ht'.2))
            exact (card_le_card hfe).trans (by rw [card_singleton])
        have hOut'_2 : (Out'.filter fun t => u ∈ t).card = 2 := by
          rw [← hU_d2 u hu, ← hd_Out_eq u (hU_sub_Vout hu)]; congr 1; ext t
          simp only [Out', mem_filter, mem_sdiff, mem_insert, mem_singleton]
          exact ⟨fun ⟨⟨ht, _⟩, hut⟩ => ⟨ht, hut⟩, fun ⟨ht, hut⟩ => ⟨⟨ht, by rintro (rfl | rfl); exact hU_nt0 u hu hut; exact hU_nt1 u hu hut⟩, hut⟩⟩
        have hOh_pos : 0 < (Oh'.filter fun t => u ∈ t).card := by
          have hsp := card_filter_add_card_filter_not (s := Out'.filter fun t => u ∈ t) (fun t => h ∈ t)
          have h1 : (Out'.filter fun t => u ∈ t).filter (fun t => h ∈ t) = Oh'.filter fun t => u ∈ t := by
            ext t; simp only [Oh', mem_filter]
            exact ⟨fun ⟨⟨ht, hu'⟩, hh⟩ => ⟨⟨ht, hh⟩, hu'⟩, fun ⟨⟨ht, hh⟩, hu'⟩ => ⟨⟨ht, hu'⟩, hh⟩⟩
          have h2 : (Out'.filter fun t => u ∈ t).filter (fun t => h ∉ t) = On'.filter fun t => u ∈ t := by
            ext t; simp only [On', mem_filter]
            exact ⟨fun ⟨⟨ht, hu'⟩, hh⟩ => ⟨⟨ht, hh⟩, hu'⟩, fun ⟨⟨ht, hh⟩, hu'⟩ => ⟨⟨ht, hu'⟩, hh⟩⟩
          rw [h1, h2, hOut'_2] at hsp; omega
        obtain ⟨th, hth⟩ := card_pos.mp hOh_pos
        exact (hN3_mem u (hU_sub_Vout hu) h).mpr ⟨fun heq => by have := hU_d2 u hu; rw [← heq] at this; omega,
          th, (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hth).1).1).1, (mem_filter.mp hth).2, (mem_filter.mp (mem_filter.mp hth).1).2⟩
      -- Now look at N3 u3 ∩ S6 c0 (card 1): pick f ∈ N3 u3 ∩ S6 c0!
      obtain ⟨f, hf⟩ := card_pos.mp (by rw [hN_c0_1 u3 hu3U]; omega : 0 < (N3 u3 ∩ S6 c0).card)
      have hf_N3 := (mem_inter.mp hf).1; have hf_S0 := (mem_inter.mp hf).2
      obtain ⟨hfu3, te, hteOut, hu3te, hfte⟩ := (hN3_mem u3 (hU_sub_Vout hu3U) f).mp hf_N3
      have hte_12 : te = e1 ∨ te = e2 := by
        have hm : te ∈ Out.filter fun t => u3 ∈ t := mem_filter.mpr ⟨hteOut, hu3te⟩
        rw [hu3_edges] at hm; simp only [mem_insert, mem_singleton] at hm; exact hm
      have hte_On : te ∈ On' := by rcases hte_12 with rfl | rfl; exact he1_On; exact he2_On
      -- Pick the OTHER vertex u' ∈ (te ∩ U).erase u3!
      have hpos_u' : 0 < ((te ∩ U).erase u3).card := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨hu3te, hu3U⟩), hOn'_eq2 te hte_On]; omega
      obtain ⟨u', hu'⟩ := card_pos.mp hpos_u'
      have hu'ne : u' ≠ u3 := (mem_erase.mp hu').1
      have hu'te : u' ∈ te := (mem_inter.mp (mem_erase.mp hu').2).1
      have hu'U : u' ∈ U := (mem_inter.mp (mem_erase.mp hu').2).2
      -- f ≠ u' (since u' ∈ U, so u' ∉ S6 c0? Wait: check f ∉ U! Actually f ∈ te ∩ S6 c0: if f = u', u' ∈ S6 c0 impossible? Wait: we didn't pass S6_Vout!)
      -- Actually f ≠ h (since h ∉ te as te ∈ On'!) AND f ∈ N3 u' (if f ≠ u')! Wait: what if f = u'?
      -- Wait: u' ∉ S6 c0 is NOT in our hypotheses unless we pass hS6_Vout! Wait: if f = u', then u' ∈ S6 c0 — let's check hS6_Vout!
      -- Wait: hS6_Vout is literally `S6 i ∩ Vout = tOf i ∩ Vout`, which immediately gives `u' ∉ S6 c0` since `u' ∉ tOf c0`!
      -- Let's make sure hS6_Vout is in the signature!
      have hfh : f ≠ h := fun heq => (mem_filter.mp hte_On).2 (heq ▸ hfte)
      have hh_S0 : h ∈ S6 c0 := hS6_tOf c0 (hp_eq_h ▸ (mem_inter.mp (ht0_eq.symm ▸ mem_insert_self p {q})).1)
      have hh_N3u' : h ∈ N3 u' := hU_other_adj_h u' hu'U hu'ne
      have hfu' : f ≠ u' := fun heq => by
        have hm : u' ∈ tOf c0 ∩ Vout := hS6_Vout c0 ▸ mem_inter.mpr ⟨heq ▸ hf_S0, hU_sub_Vout hu'U⟩
        exact hU_nt0 u' hu'U (mem_inter.mp hm).1
      have hf_N3u' : f ∈ N3 u' := (hN3_mem u' (hU_sub_Vout hu'U) f).mpr ⟨hfu', te, hteOut, hu'te, hfte⟩
      have hsub2 : ({h, f} : Finset (Fin 13)) ⊆ N3 u' ∩ S6 c0 :=
        insert_subset (mem_inter.mpr ⟨hh_N3u', hh_S0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hf_N3u', hf_S0⟩))
      have hc2 := card_le_card hsub2; rw [card_pair hfh.symm, hN_c0_1 u' hu'U] at hc2; omega
    · -- Subcase B: sum rem <= 12 (NOT (d3 s = 1 ∧ d3 w = 1))!
      have hsum_le12 : ∑ v : Fin 13, rem v ≤ 12 := by
        by_cases h1 : d3 s = 1
        · have h2 : d3 w ≠ 1 := fun hw1 => h11 ⟨h1, hw1⟩
          rw [hsum_rem_eq, if_pos h1, if_neg h2]
        · rw [hsum_rem_eq, if_neg h1]; split_ifs <;> omega
      -- Since |A_last| = 4 and |U| = 3, |U ∩ A_last| >= 2: pick u1 ≠ u2 in U ∩ A_last!
      have hUA_ge2 : 2 ≤ (U ∩ A_last).card := by
        have hsd := card_sdiff_add_card_inter U A_last
        have hsub : U \ A_last ⊆ act \ A_last := sdiff_subset_sdiff hU_sub_act Subset.rfl
        have hc := card_le_card hsub; rw [card_sdiff_of_subset hA_sub, hA_card, hact5] at hc; omega
      obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < (U ∩ A_last).card)
      have hu1U := (mem_inter.mp hu1).1; have hu1A := (mem_inter.mp hu1).2
      have hu2U := (mem_inter.mp hu2).1; have hu2A := (mem_inter.mp hu2).2
      have hu1_Sch : Sch u1 = {c0, c1} := by
        have hne : u1 ≠ s := fun heq => hs_nU (heq ▸ hu1U)
        have hr2 : rem u1 = 2 := by rw [hrem_def u1, if_pos (hU_sub_act hu1U), if_neg hne, if_pos hu1A, hU_d2 u1 hu1U]
        exact (eq_of_subset_of_card_le (insert_subset (hc0_in u1 hu1U) (singleton_subset_iff.mpr (hc1_in u1 hu1U)))
          (by rw [card_pair hc01, hSch_c u1, hr2])).symm
      have hu2_Sch : Sch u2 = {c0, c1} := by
        have hne : u2 ≠ s := fun heq => hs_nU (heq ▸ hu2U)
        have hr2 : rem u2 = 2 := by rw [hrem_def u2, if_pos (hU_sub_act hu2U), if_neg hne, if_pos hu2A, hU_d2 u2 hu2U]
        exact (eq_of_subset_of_card_le (insert_subset (hc0_in u2 hu2U) (singleton_subset_iff.mpr (hc1_in u2 hu2U)))
          (by rw [card_pair hc01, hSch_c u2, hr2])).symm
      -- Since load c0 = load c1 = 3 and sum load = sum rem <= 12, there exists c_lo ∉ {c0, c1} with load <= 1!
      have hload_sum : ∑ i : Fin 6, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card = ∑ v : Fin 13, rem v :=
        sum_load_eq_sum_need Sch rem hSch_c
      have hload0 : (Finset.univ.filter fun v : Fin 13 => c0 ∈ Sch v).card = 3 := by rw [hA0_eq, hU_c3]
      have hload1 : (Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch v).card = 3 := by rw [hA1_eq, hU_c3]
      have hex_lo : ∃ c_lo : Fin 6, (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card ≤ 1 := by
        by_contra hall; push Not at hall
        have hsp := sum_sdiff (subset_univ ({c0, c1} : Finset (Fin 6))) (f := fun i => (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card)
        have h2 : ∑ i ∈ ({c0, c1} : Finset (Fin 6)), (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card = 6 := by
          rw [sum_pair hc01, hload0, hload1]
        have hrest : 8 ≤ ∑ i ∈ Finset.univ \ ({c0, c1} : Finset (Fin 6)), (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card := by
          calc 8 = ∑ _i ∈ Finset.univ \ ({c0, c1} : Finset (Fin 6)), 2 := by
                  rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hc01]
            _ ≤ _ := sum_le_sum fun i _ => hall i
        omega
      obtain ⟨c_lo, hlo_le1⟩ := hex_lo
      obtain ⟨R, hc0R, hcloR, hR_ge2, hR_cut⟩ := hcut c0 c_lo (by omega)
      -- For every c' ∉ R, c' ≠ c0, c' ≠ c1? Wait: if c1 ∉ R, u1 ∈ B has c1 ∈ Sch u1, fine!
      -- For every c' ∈ (Finset.univ \ R) \ {c1}, c' ∈ forbid u1 ∩ forbid u2!
      have hsub_forb : (Finset.univ \ R) \ {c1} ⊆ forbid u1 ∩ forbid u2 := by
        intro c' hc'
        have hc'nR : c' ∉ R := (mem_sdiff.mp (mem_sdiff.mp hc').1).2
        have hc'1 : c' ≠ c1 := fun h => (mem_sdiff.mp hc').2 (mem_singleton.mpr h)
        have hc'0 : c' ≠ c0 := fun h => hc'nR (h ▸ hc0R)
        have h1 := (hR_cut c0 hc0R u1 (hc0_in u1 hu1U) c' hc'nR).resolve_left fun h => by rw [hu1_Sch] at h; simp [hc'0, hc'1] at h
        have h2 := (hR_cut c0 hc0R u2 (hc0_in u2 hu2U) c' hc'nR).resolve_left fun h => by rw [hu2_Sch] at h; simp [hc'0, hc'1] at h
        exact mem_inter.mpr ⟨h1, h2⟩
      by_cases hforb_le1 : (forbid u1 ∩ forbid u2).card ≤ 1
      · -- |forbid u1 ∩ forbid u2| <= 1 -> |(univ \ R) \ {c1}| <= 1 -> sum load >= 12 -> sum rem = 12, d3 s = 1,
        -- load(c_lo) = 0, s ∈ B -> c_lo ∈ forbid s -> s ∈ tOf c_lo, contradicting s ∈ {p,q,r} = tOf c0 ∪ tOf c1 and d3 s = 1!
        have hsd_le1 : ((Finset.univ \ R) \ {c1}).card ≤ 1 := (card_le_card hsub_forb).trans hforb_le1
        have hclo_ne1 : c_lo ≠ c1 := fun h' => by rw [h', hload1] at hlo_le1; omega
        have hclo_mem : c_lo ∈ (Finset.univ \ R) \ {c1} :=
          mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ c_lo, hcloR⟩, by simp [hclo_ne1]⟩
        have hsd_eq : (Finset.univ \ R) \ {c1} = {c_lo} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hclo_mem) (by rw [card_singleton]; exact hsd_le1)).symm
        have hsum_R_ge : (if c1 ∈ R then 2 * R.card + 2 else 2 * R.card + 1) ≤
            ∑ i ∈ R, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card := by
          by_cases hc1R : c1 ∈ R
          · rw [if_pos hc1R]
            have hsub01 : ({c0, c1} : Finset (Fin 6)) ⊆ R := insert_subset hc0R (singleton_subset_iff.mpr hc1R)
            have hsp := sum_sdiff hsub01 (f := fun i => (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card)
            have h01 : ∑ i ∈ ({c0, c1} : Finset (Fin 6)), (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card = 6 := by
              rw [sum_pair hc01, hload0, hload1]
            have hrest : 2 * (R.card - 2) ≤ ∑ i ∈ R \ {c0, c1}, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card := by
              calc 2 * (R.card - 2) = ∑ _i ∈ R \ {c0, c1}, 2 := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset hsub01, card_pair hc01, mul_comm]
                _ ≤ _ := sum_le_sum fun i hi => by have := hR_ge2 i (mem_sdiff.mp hi).1; omega
            have hR2 : 2 ≤ R.card := by have := card_le_card hsub01; rw [card_pair hc01] at this; exact this
            omega
          · rw [if_neg hc1R]
            have hsp := add_sum_erase R (fun i => (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card) hc0R
            have hrest : 2 * (R.card - 1) ≤ ∑ i ∈ R.erase c0, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card := by
              calc 2 * (R.card - 1) = ∑ _i ∈ R.erase c0, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hc0R, mul_comm]
                _ ≤ _ := sum_le_sum fun i hi => by have := hR_ge2 i (mem_of_mem_erase hi); omega
            have hR1 : 1 ≤ R.card := card_pos.mpr ⟨c0, hc0R⟩
            omega
        have hcomp_eq : Finset.univ \ R = if c1 ∈ R then {c_lo} else {c_lo, c1} := by
          by_cases hc1R : c1 ∈ R
          · rw [if_pos hc1R]; ext x; simp only [mem_sdiff, mem_univ, true_and, mem_singleton]
            constructor
            · intro hx; have : x ∈ (Finset.univ \ R) \ {c1} := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, hx⟩, mem_singleton.not.mpr fun h' => hx (h' ▸ hc1R)⟩
              rw [hsd_eq] at this; exact mem_singleton.mp this
            · rintro rfl; exact hcloR
          · rw [if_neg hc1R]; ext x; simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
            constructor
            · intro hx; by_cases hx1 : x = c1; exact Or.inr hx1
              have : x ∈ (Finset.univ \ R) \ {c1} := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, hx⟩, by simp [hx1]⟩
              rw [hsd_eq] at this; exact Or.inl (mem_singleton.mp this)
            · rintro (rfl | rfl); exact hcloR; exact hc1R
        have htot_sp := sum_sdiff (subset_univ R) (f := fun i => (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card)
        have hRc_eq : R.card = if c1 ∈ R then 5 else 4 := by
          have hc := card_sdiff_of_subset (subset_univ R); rw [card_univ, Fintype.card_fin, hcomp_eq] at hc
          split_ifs at hc ⊢
          · rw [card_singleton] at hc; omega
          · rw [card_pair hclo_ne1] at hc; omega
        have hclo_0 : (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card = 0 := by
          rw [hcomp_eq] at htot_sp; by_cases hc1R : c1 ∈ R
          · rw [if_pos hc1R, sum_singleton] at htot_sp; rw [if_pos hc1R] at hsum_R_ge hRc_eq; omega
          · rw [if_neg hc1R, sum_pair hclo_ne1, hload1] at htot_sp; rw [if_neg hc1R] at hsum_R_ge hRc_eq; omega
        have hsum12 : ∑ v : Fin 13, rem v = 12 := by
          rw [hcomp_eq] at htot_sp; by_cases hc1R : c1 ∈ R
          · rw [if_pos hc1R, sum_singleton] at htot_sp; rw [if_pos hc1R] at hsum_R_ge hRc_eq; omega
          · rw [if_neg hc1R, sum_pair hclo_ne1, hload1] at htot_sp; rw [if_neg hc1R] at hsum_R_ge hRc_eq; omega
        -- Since sum rem = 12 and ¬(d3 s = 1 ∧ d3 w = 1) and d3 s <= d3 w (by hs_min): d3 s = 1!
        have hds1 : d3 s = 1 := by
          have := hs_min w hw_act; split_ifs at hsum_rem_eq <;> omega
        have hsD1 : s ∈ D1 := hD1_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, hds1⟩
        have hrem_s3 : rem s = 3 := by rw [hrem_def s, if_pos hs_act, if_pos rfl, if_pos hs_A, hds1]
        -- Since rem s = 3 and |(univ \ R)| <= 2, Sch s ∩ R is nonempty -> c_lo ∈ Sch s ∨ c_lo ∈ forbid s!
        have hs_in_R : ∃ c ∈ R, c ∈ Sch s := by
          by_contra hno; push Not at hno
          have hsub : Sch s ⊆ Finset.univ \ R := fun c hc => mem_sdiff.mpr ⟨mem_univ c, fun hcR => hno c hcR hc⟩
          have hc := card_le_card hsub; rw [hSch_c s, hrem_s3, hcomp_eq] at hc
          split_ifs at hc; · rw [card_singleton] at hc; omega
          · rw [card_pair hclo_ne1] at hc; omega
        obtain ⟨cs, hcsR, hcs_Sch⟩ := hs_in_R
        have hclo_forb_s : c_lo ∈ forbid s := (hR_cut cs hcsR s hcs_Sch c_lo hcloR).resolve_left fun h' => by
          have : 0 < (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, h'⟩⟩
          omega
        -- Since s ∈ Rest = {p, q, r} = (tOf c0 ∩ Vout) ∪ (tOf c1 ∩ Vout), s ∈ tOf c0 ∨ s ∈ tOf c1 -> {c0} or {c1} ⊆ forbid s!
        have hs_in01 : c0 ∈ forbid s ∨ c1 ∈ forbid s := by
          have hsr : s ∈ ({p, q, r} : Finset (Fin 13)) := hRest_eq ▸ hsR
          simp only [mem_insert, mem_singleton] at hsr
          rcases hsr with h' | h' | h'
          · exact Or.inl (hmem_tOf_forb s (hact_sub_Vout hs_act) c0 (h'.symm ▸ (mem_inter.mp (ht0_eq.symm ▸ mem_insert_self p {q})).1))
          · exact Or.inl (hmem_tOf_forb s (hact_sub_Vout hs_act) c0 (h'.symm ▸ (mem_inter.mp (ht0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self q))).1))
          · exact Or.inr (hmem_tOf_forb s (hact_sub_Vout hs_act) c1 (h'.symm ▸ (mem_inter.mp (ht1_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r))).1))
        have hclo_ne0 : c_lo ≠ c0 := fun h' => hcloR (h' ▸ hc0R)
        have hfs1 := hforb_d1s hsD1
        rcases hs_in01 with h0 | h1
        · have hsub : ({c_lo, c0} : Finset (Fin 6)) ⊆ forbid s := insert_subset hclo_forb_s (singleton_subset_iff.mpr h0)
          have := card_le_card hsub; rw [card_pair hclo_ne0, hfs1] at this; omega
        · have hsub : ({c_lo, c1} : Finset (Fin 6)) ⊆ forbid s := insert_subset hclo_forb_s (singleton_subset_iff.mpr h1)
          have := card_le_card hsub; rw [card_pair hclo_ne1, hfs1] at this; omega
      · -- 2 <= (forbid u1 ∩ forbid u2).card -> killed by fano_out6_h1_t1_forb2_contra!
        have hVout_pqr : Vout = U ∪ {p, q, r} := by
          rw [← hRest_eq]; ext z; simp only [Rest, mem_union, mem_sdiff]
          exact ⟨fun hz => by by_cases h' : z ∈ U; exact Or.inl h'; exact Or.inr ⟨hz, h'⟩,
                 fun h' => h'.elim (fun hu => hU_sub_Vout hu) (fun hr => hr.1)⟩
        have hU_disj_pqr : Disjoint U {p, q, r} := by rw [← hRest_eq]; exact Finset.disjoint_sdiff
        exact fano_out6_h1_t1_forb2_contra Vout Out hOut6 hlin_Out ht_ge2 d3 hd_Out_eq tOf htOf_Out htOf_inj
          S6 hS6_tOf hS6_Vout N3 hN3_mem c0 c1 hc01 p q r h hpq hpr hqr (hRest_eq ▸ hhR) hdh_ge3
          ht0_eq ht1_eq U hU_c3 hU_sub_Vout hVout_pqr hU_disj_pqr hU_d2 hU_nt0 hU_nt1 hN_c0_1 hN_c1_1
          u1 u2 hu1U hu2U hu12 forbid (fun u hu => hforb_d2_hit u (hU_sub_D2 hu))
          (Finset.disjoint_left.mp (hSch_disj u1) (hc0_in u1 hu1U)) (Finset.disjoint_left.mp (hSch_disj u1) (hc1_in u1 hu1U))
          (Finset.disjoint_left.mp (hSch_disj u2) (hc0_in u2 hu2U)) (Finset.disjoint_left.mp (hSch_disj u2) (hc1_in u2 hu2U))
          (by omega)



set_option maxHeartbeats 1200000 in
/-- When D0 = empty, at most 3 colors have load = 3 in a globally balanced schedule. -/
lemma fano_out6_h1_hi_le3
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
    (hH_pos : H.Nonempty) (hD0_0 : D0.card = 0)
    (tOf : Fin 6 → Finset (Fin 13))
    (htOf_Out : ∀ i, tOf i ∈ Out) (htOf_inj : Function.Injective tOf)
    (S6 : Fin 6 → Finset (Fin 13))
    (hS6_tOf : ∀ i, tOf i ⊆ S6 i)
    (N3 : Fin 13 → Finset (Fin 13))
    (hN3_mem : ∀ v ∈ Vout, ∀ w : Fin 13, w ∈ N3 v ↔ w ≠ v ∧ ∃ t ∈ Out, v ∈ t ∧ w ∈ t)
    (s : Fin 13) (hs_act : s ∈ act) (hs_min : ∀ v ∈ act, d3 s ≤ d3 v)
    (A_last : Finset (Fin 13)) (hA_sub : A_last ⊆ act) (hA_card : A_last.card = min act.card 4)
    (hs_A : s ∈ A_last)
    (rem : Fin 13 → ℕ)
    (hrem_def : ∀ v, rem v = if v ∈ act then (7 - 2 * d3 v - (if v = s then 1 else 0)) - (if v ∈ A_last then 1 else 0) else 0)
    (forbid : Fin 13 → Finset (Fin 6))
    (hmem_tOf_forb : ∀ v ∈ Vout, ∀ i : Fin 6, v ∈ tOf i → i ∈ forbid v)
    (hforb_d1 : ∀ v ∈ D1, (forbid v).card = 1)
    (hforb_d2_hit : ∀ v ∈ D2, ∀ i : Fin 6, v ∉ tOf i → (N3 v ∩ S6 i).Nonempty → i ∉ forbid v)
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
        (∀ c ∈ R, ∀ i : Fin 13, c ∈ Sch i → ∀ c' ∉ R, c' ∈ Sch i ∨ c' ∈ forbid i)) :
    (Finset.univ.filter fun i : Fin 6 => (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card = 3).card ≤ 3 := by
  let load : Fin 6 → ℕ := fun i => (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card
  let hi := Finset.univ.filter fun i : Fin 6 => load i = 3
  change hi.card ≤ 3
  by_contra hhi4; push Not at hhi4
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
  have hD1_V : ∀ v ∈ D1, v ∈ Vout := fun v hv => by rw [hD1_def] at hv; exact (mem_filter.mp hv).1
  have hD1_d : ∀ v ∈ D1, d3 v = 1 := fun v hv => by rw [hD1_def] at hv; exact (mem_filter.mp hv).2
  have hD2_V : ∀ v ∈ D2, v ∈ Vout := fun v hv => by rw [hD2_def] at hv; exact (mem_filter.mp hv).1
  have hD2_d : ∀ v ∈ D2, d3 v = 2 := fun v hv => by rw [hD2_def] at hv; exact (mem_filter.mp hv).2
  have hD12_part : D1 ∪ D2 = act ∧ Disjoint D1 D2 := by
    refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 => by have := hD1_d v h1; have := hD2_d v h2; omega⟩
    ext v; rw [hD1_def, hD2_def, hact_def]; simp only [mem_union, mem_filter]; constructor
    · rintro (⟨hv, h1⟩ | ⟨hv, h2⟩) <;> exact ⟨hv, by omega⟩
    · rintro ⟨hv, hd⟩
      have hne0 : d3 v ≠ 0 := fun h0 => by
        have : v ∈ D0 := hD0_def.symm ▸ mem_filter.mpr ⟨hv, h0⟩
        have := card_pos.mpr ⟨v, this⟩; omega
      by_cases h1 : d3 v = 1; exact Or.inl ⟨hv, h1⟩; exact Or.inr ⟨hv, by omega⟩
  have hD12_c : D1.card + D2.card = act.card := by
    have := card_union_of_disjoint hD12_part.2; rw [hD12_part.1] at this; exact this.symm
  have hsum_act_d3 : ∑ v ∈ act, d3 v = D1.card + 2 * D2.card := by
    rw [← hD12_part.1, sum_union hD12_part.2]
    have h1 : ∑ v ∈ D1, d3 v = D1.card := by
      calc ∑ v ∈ D1, d3 v = ∑ _v ∈ D1, 1 := sum_congr rfl hD1_d
        _ = D1.card := by rw [sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ v ∈ D2, d3 v = 2 * D2.card := by
      calc ∑ v ∈ D2, d3 v = ∑ _v ∈ D2, 2 := sum_congr rfl hD2_d
        _ = 2 * D2.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hsum_Vout_split : ∑ v ∈ Vout, d3 v = ∑ v ∈ H, d3 v + ∑ v ∈ act, d3 v := by
    rw [← hH_act_part.1, sum_union hH_act_part.2]
  have hsum_rem : ∑ v : Fin 13, rem v = 5 * D1.card + 3 * D2.card - 1 - A_last.card := by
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
    have h72 : ∑ v ∈ act, (7 - 2 * d3 v) = 5 * D1.card + 3 * D2.card := by
      rw [← hD12_part.1, sum_union hD12_part.2]
      have h1 : ∑ v ∈ D1, (7 - 2 * d3 v) = 5 * D1.card := by
        calc _ = ∑ _v ∈ D1, 5 := sum_congr rfl fun v hv => by rw [hD1_d v hv]
          _ = 5 * D1.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ v ∈ D2, (7 - 2 * d3 v) = 3 * D2.card := by
        calc _ = ∑ _v ∈ D2, 3 := sum_congr rfl fun v hv => by rw [hD2_d v hv]
          _ = 3 * D2.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    omega
  have hload_sum : ∑ i : Fin 6, load i = ∑ v : Fin 13, rem v := sum_load_eq_sum_need Sch rem hSch_c
  have hsum_ge12 : 12 ≤ ∑ v : Fin 13, rem v := by
    have h1 : ∑ i ∈ hi, load i ≤ ∑ i : Fin 6, load i := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h2 : ∑ i ∈ hi, load i = 3 * hi.card := by
      calc _ = ∑ _i ∈ hi, 3 := sum_congr rfl fun i hi' => (mem_filter.mp hi').2
        _ = 3 * hi.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hH_le2 : H.card ≤ 2 := by
    have hsubH := hsum_sub H hH_sub_Vout
    have hH_ge1 : 1 ≤ H.card := card_pos.mpr hH_pos
    have : H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
    rcases this with h | h | h | h | h | h
    · omega
    · omega
    · rw [h] at hsubH hH_act_c; omega
    · rw [h] at hsubH hH_act_c; omega
    · rw [h] at hsubH hH_act_c; omega
    · rw [h] at hsubH hH_act_c; omega
  have hH_ge1 : 1 ≤ H.card := card_pos.mpr hH_pos
  have himg_tOf : Finset.univ.image tOf = Out := eq_of_subset_of_card_le
    (fun x hx => by rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact htOf_Out i)
    (by rw [card_image_of_injective _ htOf_inj, card_univ, Fintype.card_fin, hOut6])
  -- Helper: when sum_{Vout} d3 = 12, every edge t ∈ Out has (t ∩ Vout).card = 2!
  have hall_eq2_of_sum12 : ∑ v ∈ Vout, d3 v = 12 → ∀ t ∈ Out, (t ∩ Vout).card = 2 := by
    intro h12 t ht
    have hsum_Out : ∑ e ∈ Out, (e ∩ Vout).card = 12 := by
      calc ∑ e ∈ Out, (e ∩ Vout).card
          = ∑ e ∈ Out, ∑ v ∈ Vout, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
            rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
        _ = ∑ v ∈ Vout, ∑ e ∈ Out, if v ∈ e then 1 else 0 := sum_comm
        _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
        _ = 12 := h12
    by_contra hne
    have hge3 : 3 ≤ (t ∩ Vout).card := by have := ht_ge2 t ht; omega
    have hsp := add_sum_erase Out (fun e => (e ∩ Vout).card) ht
    have hrest : 10 ≤ ∑ e ∈ Out.erase t, (e ∩ Vout).card := by
      calc 10 = ∑ _e ∈ Out.erase t, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem ht, hOut6]
        _ ≤ _ := sum_le_sum fun e he => ht_ge2 e (mem_of_mem_erase he)
    omega
  -- Split H.card = 2 vs H.card = 1
  by_cases hH2 : H.card = 2
  · -- H.card = 2 -> act.card = 4, A_last = act, sum_sub H <= 7, sum rem >= 12 -> D1.card = 3, D2.card = 1, (4,3,1,1,1,2)!
    have hact4 : act.card = 4 := by omega
    have hsubH := hsum_sub H hH_sub_Vout
    rw [hH2] at hsubH
    have hD1_3 : D1.card = 3 ∧ D2.card = 1 := by omega
    have hsumH7 : ∑ v ∈ H, d3 v = 7 := by omega
    have hsum12 : ∑ v ∈ Vout, d3 v = 12 := by omega
    have ht_eq2 := hall_eq2_of_sum12 hsum12
    obtain ⟨h1, h2, hh12, hH_eq⟩ := card_eq_two.mp hH2
    have hh1H : h1 ∈ H := hH_eq ▸ mem_insert_self h1 {h2}
    have hh2H : h2 ∈ H := hH_eq ▸ mem_insert_of_mem (mem_singleton_self h2)
    have hh1V : h1 ∈ Vout := hH_sub_Vout hh1H
    have hh2V : h2 ∈ Vout := hH_sub_Vout hh2H
    have hd_h12 : d3 h1 + d3 h2 = 7 := by rw [hH_eq, sum_pair hh12] at hsumH7; exact hsumH7
    -- Every edge t ∈ Out contains h1 or h2 (since |Oh1 ∪ Oh2| = d3 h1 + d3 h2 - |Oh1 ∩ Oh2| >= 7 - 1 = 6 = |Out|)!
    have hall_hit_H : ∀ t ∈ Out, h1 ∈ t ∨ h2 ∈ t := by
      let O1 := Out.filter fun t => h1 ∈ t
      let O2 := Out.filter fun t => h2 ∈ t
      have h12_le1 : (O1 ∩ O2).card ≤ 1 := card_le_one.mpr fun t1 ht1 t2 ht2 => by
        by_contra hne
        have hsub : ({h1, h2} : Finset _) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp ht1).1).2, (mem_filter.mp (mem_inter.mp ht2).1).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp ht1).2).2, (mem_filter.mp (mem_inter.mp ht2).2).2⟩))
        have := (card_le_card hsub).trans (hlin_Out t1 (mem_filter.mp (mem_inter.mp ht1).1).1 t2 (mem_filter.mp (mem_inter.mp ht2).1).1 hne)
        rw [card_pair hh12] at this; omega
      have hun_eq : O1 ∪ O2 = Out := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _)) (by
        have hun := card_union_add_card_inter O1 O2
        have hO1 : O1.card = d3 h1 := hd_Out_eq h1 hh1V
        have hO2 : O2.card = d3 h2 := hd_Out_eq h2 hh2V
        omega)
      intro t ht; rcases mem_union.mp (hun_eq.symm ▸ ht) with hm | hm
      · exact Or.inl (mem_filter.mp hm).2
      · exact Or.inr (mem_filter.mp hm).2
    -- Hence every t ∈ Out has (t ∩ act).card <= 1!
    have ht_act_le1 : ∀ t ∈ Out, (t ∩ act).card ≤ 1 := fun t ht => by
      have hsub : t ∩ act ⊆ (t ∩ Vout).erase (if h1 ∈ t then h1 else h2) := fun v hv => by
        refine mem_erase.mpr ⟨?_, mem_inter.mpr ⟨(mem_inter.mp hv).1, hact_sub_Vout (mem_inter.mp hv).2⟩⟩
        split_ifs with h1t
        · exact fun heq => Finset.disjoint_left.mp hH_act_part.2 (heq ▸ hh1H) (mem_inter.mp hv).2
        · exact fun heq => Finset.disjoint_left.mp hH_act_part.2 (heq ▸ hh2H) (mem_inter.mp hv).2
      have hmem : (if h1 ∈ t then h1 else h2) ∈ t ∩ Vout := by
        split_ifs with h1t
        · exact mem_inter.mpr ⟨h1t, hh1V⟩
        · exact mem_inter.mpr ⟨(hall_hit_H t ht).resolve_left h1t, hh2V⟩
      have := (card_le_card hsub).trans (by rw [card_erase_of_mem hmem, ht_eq2 t ht])
      exact this
    -- The unique u ∈ D2 is adjacent to BOTH h1 and h2 (by hlin_Out), so forbid u = {i : u ∈ tOf i}!
    obtain ⟨u, hu_eq⟩ := card_eq_one.mp hD1_3.2
    have huD2 : u ∈ D2 := hu_eq ▸ mem_singleton_self u
    have huV : u ∈ Vout := hD2_V u huD2
    have hu_h12 : h1 ∈ N3 u ∧ h2 ∈ N3 u := by
      have hu2 : (Out.filter fun t => u ∈ t).card = 2 := by rw [hd_Out_eq u huV, hD2_d u huD2]
      obtain ⟨t1, t2, ht12, hu_f⟩ := card_eq_two.mp hu2
      have ht1_m : t1 ∈ Out.filter fun t => u ∈ t := hu_f.symm ▸ mem_insert_self t1 {t2}
      have ht2_m : t2 ∈ Out.filter fun t => u ∈ t := hu_f.symm ▸ mem_insert_of_mem (mem_singleton_self t2)
      have ht1Out := (mem_filter.mp ht1_m).1; have hut1 := (mem_filter.mp ht1_m).2
      have ht2Out := (mem_filter.mp ht2_m).1; have hut2 := (mem_filter.mp ht2_m).2
      have huh1 : h1 ≠ u := fun h => Finset.disjoint_left.mp hH_act_part.2 (h ▸ hh1H) (hD12_part.1 ▸ mem_union_right _ huD2)
      have huh2 : h2 ≠ u := fun h => Finset.disjoint_left.mp hH_act_part.2 (h ▸ hh2H) (hD12_part.1 ▸ mem_union_right _ huD2)
      have hno1 : ¬ (h1 ∈ t1 ∧ h1 ∈ t2) := fun ⟨a, b⟩ => by
        have hsub : ({u, h1} : Finset _) ⊆ t1 ∩ t2 := insert_subset (mem_inter.mpr ⟨hut1, hut2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨a, b⟩))
        have := (card_le_card hsub).trans (hlin_Out t1 ht1Out t2 ht2Out ht12); rw [card_pair huh1.symm] at this; omega
      have hno2 : ¬ (h2 ∈ t1 ∧ h2 ∈ t2) := fun ⟨a, b⟩ => by
        have hsub : ({u, h2} : Finset _) ⊆ t1 ∩ t2 := insert_subset (mem_inter.mpr ⟨hut1, hut2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨a, b⟩))
        have := (card_le_card hsub).trans (hlin_Out t1 ht1Out t2 ht2Out ht12); rw [card_pair huh2.symm] at this; omega
      rcases hall_hit_H t1 ht1Out with h11 | h21 <;> rcases hall_hit_H t2 ht2Out with h12' | h22
      · exact absurd ⟨h11, h12'⟩ hno1
      · exact ⟨(hN3_mem u huV h1).mpr ⟨huh1, t1, ht1Out, hut1, h11⟩, (hN3_mem u huV h2).mpr ⟨huh2, t2, ht2Out, hut2, h22⟩⟩
      · exact ⟨(hN3_mem u huV h1).mpr ⟨huh1, t2, ht2Out, hut2, h12'⟩, (hN3_mem u huV h2).mpr ⟨huh2, t1, ht1Out, hut1, h21⟩⟩
      · exact absurd ⟨h21, h22⟩ hno2
    have hforb_act : ∀ v ∈ act, ∀ i : Fin 6, i ∈ forbid v → v ∈ tOf i := by
      intro v hv i hif
      by_contra hvnt
      rcases mem_union.mp (hD12_part.1.symm ▸ hv) with hv1 | hv2
      · have hv_d1 : (Out.filter fun t => v ∈ t).card = 1 := by rw [hd_Out_eq v (hD1_V v hv1), hD1_d v hv1]
        obtain ⟨tv, htv⟩ := card_eq_one.mp hv_d1
        have htv_m : tv ∈ Out.filter fun t => v ∈ t := htv.symm ▸ mem_singleton_self tv
        obtain ⟨iv, _, hiv⟩ := mem_image.mp (himg_tOf.symm ▸ (mem_filter.mp htv_m).1)
        have hiv_f : iv ∈ forbid v := hmem_tOf_forb v (hD1_V v hv1) iv (hiv ▸ (mem_filter.mp htv_m).2)
        have hne : i ≠ iv := fun h => hvnt (h ▸ hiv ▸ (mem_filter.mp htv_m).2)
        have hsub : ({i, iv} : Finset _) ⊆ forbid v := insert_subset hif (singleton_subset_iff.mpr hiv_f)
        have := card_le_card hsub; rw [card_pair hne, hforb_d1 v hv1] at this; omega
      · have hvu : v = u := mem_singleton.mp (hu_eq ▸ hv2)
        rcases hall_hit_H (tOf i) (htOf_Out i) with h1t | h2t
        · exact hforb_d2_hit u huD2 i (hvu ▸ hvnt) ⟨h1, mem_inter.mpr ⟨hu_h12.1, hS6_tOf i h1t⟩⟩ (hvu ▸ hif)
        · exact hforb_d2_hit u huD2 i (hvu ▸ hvnt) ⟨h2, mem_inter.mpr ⟨hu_h12.2, hS6_tOf i h2t⟩⟩ (hvu ▸ hif)
    -- Now since sum rem = 13 and hi.card >= 4, some c_lo has load <= 1 -> contradicts hcut!
    have hex_lo : ∃ c_lo : Fin 6, load c_lo ≤ 1 := by
      by_contra hall; push Not at hall
      have hsp := sum_sdiff (subset_univ hi) (f := load)
      have h1 : ∑ i ∈ hi, load i = 3 * hi.card := by
        calc _ = ∑ _i ∈ hi, 3 := sum_congr rfl fun i hi' => (mem_filter.mp hi').2
          _ = 3 * hi.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h2 : 2 * (6 - hi.card) ≤ ∑ i ∈ Finset.univ \ hi, load i := by
        calc 2 * (6 - hi.card) = ∑ _i ∈ Finset.univ \ hi, 2 := by
              rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ hi), card_univ, Fintype.card_fin, mul_comm]
          _ ≤ _ := sum_le_sum fun i _ => by have := hall i; omega
      omega
    obtain ⟨c_hi, hc_hi⟩ := card_pos.mp (by omega : 0 < hi.card)
    obtain ⟨c_lo, hc_lo⟩ := hex_lo
    have hhi3 : load c_hi = 3 := (mem_filter.mp hc_hi).2
    obtain ⟨R, hhiR, hloR, _, hR_cut⟩ := hcut c_hi c_lo (by change load c_lo + 2 ≤ load c_hi; omega)
    have hsub : (Finset.univ.filter fun v : Fin 13 => c_hi ∈ Sch v) ⊆
        (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v) ∪ (tOf c_lo ∩ act) := by
      intro v hv
      have hvSch : c_hi ∈ Sch v := (mem_filter.mp hv).2
      have hvact : v ∈ act := by
        by_contra hna; have h0 : (Sch v).card = 0 := by rw [hSch_c v, hrem_def v, if_neg hna]
        have := card_pos.mpr ⟨c_hi, hvSch⟩; omega
      rcases hR_cut c_hi hhiR v hvSch c_lo hloR with hS | hF
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hS⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hforb_act v hvact c_lo hF, hvact⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have h1 := ht_act_le1 (tOf c_lo) (htOf_Out c_lo)
    change load c_hi ≤ load c_lo + (tOf c_lo ∩ act).card at hc; omega
  · -- H.card = 1: act.card = 5, A_last.card = 4, D1.card + D2.card = 5, sum rem = 10 + 2 * D1.card >= 12 -> D1.card ∈ {1, 2}!
    have hH1 : H.card = 1 := by omega
    have hact5 : act.card = 5 := by omega
    have hA4 : A_last.card = 4 := by rw [hA_card, hact5]; decide
    obtain ⟨h, hh_eq⟩ := card_eq_one.mp hH1
    have hhH : h ∈ H := hh_eq ▸ mem_singleton_self h
    have hhV : h ∈ Vout := hH_sub_Vout hhH
    have hdh_le4 : d3 h ≤ 4 := hd4 h hhV
    have hdh_ge3 : 3 ≤ d3 h := hH_d h hhH
    have hsumH_eq : ∑ v ∈ H, d3 v = d3 h := by rw [hh_eq, sum_singleton]
    have hD1_12 : D1.card = 1 ∨ D1.card = 2 := by omega
    rcases hD1_12 with hD1_1 | hD1_2
    · -- D1.card = 1, D2.card = 4, sum rem = 12, hi.card >= 4 -> hi.card = 4 and the other 2 colors have load = 0 -> 2 <= |forbid s| = 1!
      have hsum12_rem : ∑ v : Fin 13, rem v = 12 := by omega
      have hhi4_eq : hi.card = 4 := by
        have h1 : ∑ i ∈ hi, load i ≤ ∑ i : Fin 6, load i := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have h2 : ∑ i ∈ hi, load i = 3 * hi.card := by
          calc _ = ∑ _i ∈ hi, 3 := sum_congr rfl fun i hi' => (mem_filter.mp hi').2
            _ = 3 * hi.card := by rw [sum_const, smul_eq_mul, mul_comm]
        omega
      have hcomp2 : (Finset.univ \ hi).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ hi), card_univ, Fintype.card_fin, hhi4_eq]
      obtain ⟨c4, c5, hc45, hcomp_eq⟩ := card_eq_two.mp hcomp2
      have hload_45 : load c4 = 0 ∧ load c5 = 0 := by
        have hsp := sum_sdiff (subset_univ hi) (f := load)
        have h1 : ∑ i ∈ hi, load i = 12 := by
          calc _ = ∑ _i ∈ hi, 3 := sum_congr rfl fun i hi' => (mem_filter.mp hi').2
            _ = 3 * hi.card := by rw [sum_const, smul_eq_mul, mul_comm]
            _ = 12 := by rw [hhi4_eq]
        rw [hcomp_eq, sum_pair hc45, h1, hload_sum, hsum12_rem] at hsp; omega
      have hsD1 : s ∈ D1 := by
        obtain ⟨d, hd⟩ := card_eq_one.mp hD1_1
        have hd1 : d3 d = 1 := hD1_d d (hd ▸ mem_singleton_self d)
        have hds : d3 s ≤ 1 := (hs_min d (hD12_part.1 ▸ mem_union_left _ (hd ▸ mem_singleton_self d))).trans (le_of_eq hd1)
        have hne0 : d3 s ≠ 0 := fun h0 => by
          have := card_pos.mpr ⟨s, hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, h0⟩⟩; omega
        exact hD1_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩
      have hrem_s : rem s = 3 := by rw [hrem_def s, if_pos hs_act, if_pos rfl, if_pos hs_A, hD1_d s hsD1]
      have hs_hi : ∃ c_hi ∈ hi, c_hi ∈ Sch s := by
        obtain ⟨c, hc⟩ := card_pos.mp (by rw [hSch_c s, hrem_s]; omega : 0 < (Sch s).card)
        refine ⟨c, ?_, hc⟩
        by_contra hnhi
        have hm : c ∈ ({c4, c5} : Finset (Fin 6)) := hcomp_eq ▸ mem_sdiff.mpr ⟨mem_univ c, hnhi⟩
        rcases mem_insert.mp hm with rfl | h5
        · have : 0 < load c := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, hc⟩⟩; omega
        · rw [mem_singleton.mp h5] at hc
          have : 0 < load c5 := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, hc⟩⟩; omega
      obtain ⟨c_hi, hchi_hi, hchi_s⟩ := hs_hi
      have hchi3 : load c_hi = 3 := (mem_filter.mp hchi_hi).2
      have hforb_4 : c4 ∈ forbid s := by
        obtain ⟨R, hhiR, hloR, _, hR_cut⟩ := hcut c_hi c4 (by change load c4 + 2 ≤ load c_hi; omega)
        exact (hR_cut c_hi hhiR s hchi_s c4 hloR).resolve_left fun h' => by
          have : 0 < load c4 := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, h'⟩⟩; omega
      have hforb_5 : c5 ∈ forbid s := by
        obtain ⟨R, hhiR, hloR, _, hR_cut⟩ := hcut c_hi c5 (by change load c5 + 2 ≤ load c_hi; omega)
        exact (hR_cut c_hi hhiR s hchi_s c5 hloR).resolve_left fun h' => by
          have : 0 < load c5 := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, h'⟩⟩; omega
      have hsub : ({c4, c5} : Finset _) ⊆ forbid s := insert_subset hforb_4 (singleton_subset_iff.mpr hforb_5)
      have := card_le_card hsub; rw [card_pair hc45, hforb_d1 s hsD1] at this; omega
    · -- D1.card = 2, D2.card = 3, d3 h = 4, sum rem = 14, sum_{Vout} d3 = 12 -> all edges size 2 in Vout!
      have hdh4 : d3 h = 4 := by omega
      have hsum12_d3 : ∑ v ∈ Vout, d3 v = 12 := by omega
      have hsum14_rem : ∑ v : Fin 13, rem v = 14 := by omega
      have ht_eq2 := hall_eq2_of_sum12 hsum12_d3
      have hhi4_eq : hi.card = 4 := by
        have h1 : ∑ i ∈ hi, load i ≤ ∑ i : Fin 6, load i := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have h2 : ∑ i ∈ hi, load i = 3 * hi.card := by
          calc _ = ∑ _i ∈ hi, 3 := sum_congr rfl fun i hi' => (mem_filter.mp hi').2
            _ = 3 * hi.card := by rw [sum_const, smul_eq_mul, mul_comm]
        omega
      have hcomp2 : (Finset.univ \ hi).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ hi), card_univ, Fintype.card_fin, hhi4_eq]
      obtain ⟨c4, c5, hc45, hcomp_eq⟩ := card_eq_two.mp hcomp2
      have hsum_45 : load c4 + load c5 = 2 := by
        have hsp := sum_sdiff (subset_univ hi) (f := load)
        have h1 : ∑ i ∈ hi, load i = 12 := by
          calc _ = ∑ _i ∈ hi, 3 := sum_congr rfl fun i hi' => (mem_filter.mp hi').2
            _ = 3 * hi.card := by rw [sum_const, smul_eq_mul, mul_comm]
            _ = 12 := by rw [hhi4_eq]
        rw [hcomp_eq, sum_pair hc45, h1, hload_sum, hsum14_rem] at hsp; omega
      obtain ⟨d1, d2, hd12, hD1_eq⟩ := card_eq_two.mp hD1_2
      have hd1_D1 : d1 ∈ D1 := hD1_eq ▸ mem_insert_self d1 {d2}
      have hd2_D1 : d2 ∈ D1 := hD1_eq ▸ mem_insert_of_mem (mem_singleton_self d2)
      have hd1_act : d1 ∈ act := hD12_part.1 ▸ mem_union_left _ hd1_D1
      have hd2_act : d2 ∈ act := hD12_part.1 ▸ mem_union_left _ hd2_D1
      have hrem_ge2 : ∀ v ∈ act, 2 ≤ rem v := fun v hv => by
        rw [hrem_def v, if_pos hv]
        have hdv := hact_d v hv
        by_cases hvs : v = s
        · have hs1 : d3 s = 1 := by
            have := hs_min d1 hd1_act; rw [hD1_d d1 hd1_D1] at this
            have hne0 : d3 s ≠ 0 := fun h0 => by
              have := card_pos.mpr ⟨s, hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, h0⟩⟩; omega
            omega
          rw [hvs, hs1]; split_ifs <;> omega
        · split_ifs <;> omega
      have hforb_d1_eq : ∀ v ∈ D1, ∀ i : Fin 6, i ∈ forbid v → v ∈ tOf i := fun v hv i hif => by
        by_contra hvnt
        have hvd1 : (Out.filter fun t => v ∈ t).card = 1 := by rw [hd_Out_eq v (hD1_V v hv), hD1_d v hv]
        obtain ⟨tv, htv⟩ := card_eq_one.mp hvd1
        have htv_m : tv ∈ Out.filter fun t => v ∈ t := htv.symm ▸ mem_singleton_self tv
        obtain ⟨iv, _, hiv⟩ := mem_image.mp (himg_tOf.symm ▸ (mem_filter.mp htv_m).1)
        have hiv_f : iv ∈ forbid v := hmem_tOf_forb v (hD1_V v hv) iv (hiv ▸ (mem_filter.mp htv_m).2)
        have hne : i ≠ iv := fun h => hvnt (h ▸ hiv ▸ (mem_filter.mp htv_m).2)
        have hsub : ({i, iv} : Finset _) ⊆ forbid v := insert_subset hif (singleton_subset_iff.mpr hiv_f)
        have := card_le_card hsub; rw [card_pair hne, hforb_d1 v hv] at this; omega
      -- Helper: if load c_lo = 0, then c_lo ∈ forbid v for all v ∈ act -> {d1, d2} = tOf c_lo ∩ Vout -> d3 h <= 3, contra!
      have hno_load0 : ∀ c_lo ∈ ({c4, c5} : Finset (Fin 6)), load c_lo ≠ 0 := by
        intro c_lo hc_lo h0
        have hc_other_ex : ∃ c_ot : Fin 6, ({c4, c5} : Finset (Fin 6)) = {c_lo, c_ot} ∧ c_lo ≠ c_ot := by
          rcases mem_insert.mp hc_lo with rfl | h5
          · exact ⟨c5, rfl, hc45⟩
          · rw [mem_singleton.mp h5]; exact ⟨c4, pair_comm _ _, hc45.symm⟩
        obtain ⟨c_ot, h45_eq, _⟩ := hc_other_ex
        -- Every v ∈ act has rem v >= 2, so Sch v meets hi (since c_lo ∉ Sch v and |{c_ot}| = 1)!
        have hall_forb_clo : ∀ v ∈ act, c_lo ∈ forbid v := by
          intro v hv
          have hex_hi : ∃ c_hi ∈ hi, c_hi ∈ Sch v := by
            by_contra hno; push Not at hno
            have hsub : Sch v ⊆ {c_ot} := fun c hc => by
              have hnhi : c ∉ hi := fun hm => hno c hm hc
              have hm : c ∈ ({c_lo, c_ot} : Finset _) := h45_eq ▸ hcomp_eq ▸ mem_sdiff.mpr ⟨mem_univ c, hnhi⟩
              rcases mem_insert.mp hm with rfl | hot
              · have : 0 < load c := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hc⟩⟩; omega
              · exact hot
            have := card_le_card hsub; rw [hSch_c v, card_singleton] at this; have := hrem_ge2 v hv; omega
          obtain ⟨c_hi, hchi_hi, hchi_v⟩ := hex_hi
          have hchi3 : load c_hi = 3 := (mem_filter.mp hchi_hi).2
          obtain ⟨R, hhiR, hloR, _, hR_cut⟩ := hcut c_hi c_lo (by change load c_lo + 2 ≤ load c_hi; omega)
          exact (hR_cut c_hi hhiR v hchi_v c_lo hloR).resolve_left fun h' => by
            have : 0 < load c_lo := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h'⟩⟩; omega
        have hd1_clo : d1 ∈ tOf c_lo := hforb_d1_eq d1 hd1_D1 c_lo (hall_forb_clo d1 hd1_act)
        have hd2_clo : d2 ∈ tOf c_lo := hforb_d1_eq d2 hd2_D1 c_lo (hall_forb_clo d2 hd2_act)
        have hclo_V : tOf c_lo ∩ Vout = {d1, d2} := (eq_of_subset_of_card_le
          (insert_subset (mem_inter.mpr ⟨hd1_clo, hD1_V d1 hd1_D1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hd2_clo, hD1_V d2 hd2_D1⟩)))
          (by rw [card_pair hd12, ht_eq2 (tOf c_lo) (htOf_Out c_lo)])).symm
        -- Hence neither d1 nor d2 is adjacent to h (since d3 d1 = d3 d2 = 1 used by tOf c_lo, and h ∉ {d1, d2})!
        -- So h has at most |D2| = 3 edges in Out, contradicting d3 h = 4!
        have hh_nd12 : h ≠ d1 ∧ h ≠ d2 := ⟨fun heq => by have := hD1_d d1 hd1_D1; rw [← heq] at this; omega,
          fun heq => by have := hD1_d d2 hd2_D1; rw [← heq] at this; omega⟩
        have hOh_other : ∀ t ∈ Out.filter fun t => h ∈ t, ∃ x ∈ D2, x ∈ t := by
          intro t ht
          have htOut := (mem_filter.mp ht).1; have hht := (mem_filter.mp ht).2
          have h1 : ((t ∩ Vout).erase h).card = 1 := by rw [card_erase_of_mem (mem_inter.mpr ⟨hht, hhV⟩), ht_eq2 t htOut]
          obtain ⟨x, hx⟩ := card_eq_one.mp h1
          have hxer : x ∈ (t ∩ Vout).erase h := hx.symm ▸ mem_singleton_self x
          have hxh := (mem_erase.mp hxer).1
          have hxt := (mem_inter.mp (mem_erase.mp hxer).2).1
          have hxV := (mem_inter.mp (mem_erase.mp hxer).2).2
          have hxact : x ∈ act := (mem_union.mp (hH_act_part.1.symm ▸ hxV)).resolve_left fun hxH => hxh (mem_singleton.mp (hh_eq ▸ hxH))
          have hxt_ne : t ≠ tOf c_lo := fun heq => by
            have hm : h ∈ ({d1, d2} : Finset _) := hclo_V ▸ mem_inter.mpr ⟨heq ▸ hht, hhV⟩
            rcases mem_insert.mp hm with h1' | h2'; exact hh_nd12.1 h1'; exact hh_nd12.2 (mem_singleton.mp h2')
          have hx_nD1 : x ∉ D1 := fun hx1 => by
            have hx_clo : x ∈ tOf c_lo := by
              rw [hD1_eq] at hx1; rcases mem_insert.mp hx1 with rfl | h2'; exact hd1_clo; rw [mem_singleton.mp h2']; exact hd2_clo
            have hsub : ({t, tOf c_lo} : Finset _) ⊆ Out.filter fun b => x ∈ b :=
              insert_subset (mem_filter.mpr ⟨htOut, hxt⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨htOf_Out c_lo, hx_clo⟩))
            have := card_le_card hsub; rw [card_pair hxt_ne, hd_Out_eq x hxV, hD1_d x hx1] at this; omega
          exact ⟨x, (mem_union.mp (hD12_part.1.symm ▸ hxact)).resolve_left hx_nD1, hxt⟩
        let Oh := Out.filter fun t => h ∈ t
        let f : Finset (Fin 13) → Fin 13 := fun t => if ht : t ∈ Oh then (hOh_other t ht).choose else h
        have hsub : Oh.image f ⊆ D2 := fun x hx => by
          rcases mem_image.mp hx with ⟨t, ht, rfl⟩; simp only [f, dif_pos ht]; exact (hOh_other t ht).choose_spec.1
        have hinj : Set.InjOn f (Oh : Set (Finset (Fin 13))) := by
          intro t1 ht1 t2 ht2 heq
          have h1 : t1 ∈ Oh := ht1; have h2 : t2 ∈ Oh := ht2
          simp only [f, dif_pos h1, dif_pos h2] at heq
          set x := (hOh_other t1 h1).choose
          have hxh : x ≠ h := fun heq' => by have := hD2_d x (hOh_other t1 h1).choose_spec.1; rw [heq'] at this; omega
          by_contra hne
          have hsub2 : ({h, x} : Finset _) ⊆ t1 ∩ t2 :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hOh_other t1 h1).choose_spec.2, heq ▸ (hOh_other t2 h2).choose_spec.2⟩))
          have := (card_le_card hsub2).trans (hlin_Out t1 (mem_filter.mp h1).1 t2 (mem_filter.mp h2).1 hne)
          rw [card_pair hxh.symm] at this; omega
        have := card_le_card hsub; rw [card_image_of_injOn hinj, hd_Out_eq h hhV, hdh4] at this; omega
      -- Therefore load c4 = 1 and load c5 = 1!
      have hld41 : load c4 = 1 := by have := hno_load0 c4 (mem_insert_self _ _); have := hno_load0 c5 (mem_insert_of_mem (mem_singleton_self _)); omega
      have hld51 : load c5 = 1 := by omega
      -- Both d1 and d2 have rem >= 3, so both meet hi; by |forbid d1| = |forbid d2| = 1, each is in >= 1 of {c4, c5}!
      -- Since load c4 = load c5 = 1, {A c4, A c5} = {{d1}, {d2}} and EVERY v ∈ D2 avoids {c4, c5}, so {c4, c5} ⊆ forbid v!
      have hd12_rem3 : 3 ≤ rem d1 ∧ 3 ≤ rem d2 := by
        constructor <;> (rw [hrem_def, if_pos (by assumption), hD1_d _ (by assumption)]; split_ifs <;> omega)
      have hD1_hi : ∀ v ∈ D1, ∃ c_hi ∈ hi, c_hi ∈ Sch v := fun v hv => by
        by_contra hno; push Not at hno
        have hsub : Sch v ⊆ {c4, c5} := fun c hc => hcomp_eq ▸ mem_sdiff.mpr ⟨mem_univ c, fun hm => hno c hm hc⟩
        have := card_le_card hsub; rw [hSch_c v, card_pair hc45] at this
        rw [hD1_eq] at hv; rcases mem_insert.mp hv with rfl | h2'; omega; rw [mem_singleton.mp h2'] at this; omega
      have hD1_in45 : ∀ v ∈ D1, c4 ∈ Sch v ∨ c5 ∈ Sch v := fun v hv => by
        by_contra hno; push Not at hno
        obtain ⟨c_hi, hchi_hi, hchi_v⟩ := hD1_hi v hv
        have hchi3 : load c_hi = 3 := (mem_filter.mp hchi_hi).2
        obtain ⟨R4, hhiR4, h4R, _, hR4⟩ := hcut c_hi c4 (by change load c4 + 2 ≤ load c_hi; omega)
        obtain ⟨R5, hhiR5, h5R, _, hR5⟩ := hcut c_hi c5 (by change load c5 + 2 ≤ load c_hi; omega)
        have hf4 : c4 ∈ forbid v := (hR4 c_hi hhiR4 v hchi_v c4 h4R).resolve_left hno.1
        have hf5 : c5 ∈ forbid v := (hR5 c_hi hhiR5 v hchi_v c5 h5R).resolve_left hno.2
        have hsub : ({c4, c5} : Finset _) ⊆ forbid v := insert_subset hf4 (singleton_subset_iff.mpr hf5)
        have := card_le_card hsub; rw [card_pair hc45, hforb_d1 v hv] at this; omega
      have h45_D1 : ∀ v ∈ D2, c4 ∉ Sch v ∧ c5 ∉ Sch v := by
        have hA45 : (Finset.univ.filter fun v : Fin 13 => c4 ∈ Sch v) ∪ (Finset.univ.filter fun v : Fin 13 => c5 ∈ Sch v) = {d1, d2} := by
          have hd_sub : ({d1, d2} : Finset _) ⊆ (Finset.univ.filter fun v : Fin 13 => c4 ∈ Sch v) ∪ (Finset.univ.filter fun v : Fin 13 => c5 ∈ Sch v) := by
            intro v hv; rcases mem_insert.mp hv with h1' | h2'
            · rw [h1']
              rcases hD1_in45 d1 hd1_D1 with h4 | h5
              · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h4⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h5⟩)
            · rw [mem_singleton.mp h2']
              rcases hD1_in45 d2 hd2_D1 with h4 | h5
              · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h4⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h5⟩)
          exact (eq_of_subset_of_card_le hd_sub ((card_union_le _ _).trans (by change load c4 + load c5 ≤ _; rw [card_pair hd12]; omega))).symm
        intro v hv
        have hv_nd12 : v ∉ ({d1, d2} : Finset _) := fun hm =>
          Finset.disjoint_left.mp hD12_part.2 (hD1_eq.symm ▸ hm) hv
        constructor <;> intro hmem
        · exact hv_nd12 (hA45 ▸ mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hmem⟩))
        · exact hv_nd12 (hA45 ▸ mem_union_right _ (mem_filter.mpr ⟨mem_univ v, hmem⟩))
      -- Therefore every v ∈ D2 meets hi (rem v >= 2) and avoids {c4, c5}, so {c4, c5} ⊆ forbid v!
      have hD2_forb45 : ∀ v ∈ D2, c4 ∈ forbid v ∧ c5 ∈ forbid v := fun v hv => by
        have hvact : v ∈ act := hD12_part.1 ▸ mem_union_right _ hv
        obtain ⟨c, hc⟩ := card_pos.mp (by rw [hSch_c v]; have := hrem_ge2 v hvact; omega : 0 < (Sch v).card)
        have hchi : c ∈ hi := by
          by_contra hnhi; have hm : c ∈ ({c4, c5} : Finset _) := hcomp_eq ▸ mem_sdiff.mpr ⟨mem_univ c, hnhi⟩
          rcases mem_insert.mp hm with rfl | h5; exact (h45_D1 v hv).1 hc; rw [mem_singleton.mp h5] at hc; exact (h45_D1 v hv).2 hc
        have hchi3 : load c = 3 := (mem_filter.mp hchi).2
        obtain ⟨R4, hhiR4, h4R, _, hR4⟩ := hcut c c4 (by change load c4 + 2 ≤ load c; omega)
        obtain ⟨R5, hhiR5, h5R, _, hR5⟩ := hcut c c5 (by change load c5 + 2 ≤ load c; omega)
        exact ⟨(hR4 c hhiR4 v hc c4 h4R).resolve_left (h45_D1 v hv).1,
               (hR5 c hhiR5 v hc c5 h5R).resolve_left (h45_D1 v hv).2⟩
      -- Also one of {c4, c5} is in forbid d1 (since load c4 = load c5 = 1 and {d1, d2} covers both, d1 misses one of {c4, c5})!
      -- Same for d2: {tOf c4, tOf c5} contains one edge of d1 and one edge of d2!
      have hd12_forb45 : (c4 ∈ forbid d1 ∨ c5 ∈ forbid d1) ∧ (c4 ∈ forbid d2 ∨ c5 ∈ forbid d2) := by
        have hnotboth : ∀ v ∈ D1, ¬ (c4 ∈ Sch v ∧ c5 ∈ Sch v) := fun v hv ⟨h4, h5⟩ => by
          obtain ⟨w, hwD1, hwne⟩ : ∃ w ∈ D1, w ≠ v := by
            rw [hD1_eq] at hv; rcases mem_insert.mp hv with rfl | h2'
            · exact ⟨d2, hd2_D1, hd12.symm⟩
            · rw [mem_singleton.mp h2']; exact ⟨d1, hd1_D1, hd12⟩
          rcases hD1_in45 w hwD1 with hw4 | hw5
          · have hsub : ({v, w} : Finset _) ⊆ Finset.univ.filter fun x => c4 ∈ Sch x :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, h4⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hw4⟩))
            have := card_le_card hsub; rw [card_pair hwne.symm] at this; change 2 ≤ load c4 at this; omega
          · have hsub : ({v, w} : Finset _) ⊆ Finset.univ.filter fun x => c5 ∈ Sch x :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, h5⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hw5⟩))
            have := card_le_card hsub; rw [card_pair hwne.symm] at this; change 2 ≤ load c5 at this; omega
        constructor
        · obtain ⟨c_hi, hchi_hi, hchi_d1⟩ := hD1_hi d1 hd1_D1
          have hchi3 : load c_hi = 3 := (mem_filter.mp hchi_hi).2
          by_cases h4 : c4 ∈ Sch d1
          · have hn5 : c5 ∉ Sch d1 := fun h5 => hnotboth d1 hd1_D1 ⟨h4, h5⟩
            obtain ⟨R5, hhiR5, h5R, _, hR5⟩ := hcut c_hi c5 (by change load c5 + 2 ≤ load c_hi; omega)
            exact Or.inr ((hR5 c_hi hhiR5 d1 hchi_d1 c5 h5R).resolve_left hn5)
          · obtain ⟨R4, hhiR4, h4R, _, hR4⟩ := hcut c_hi c4 (by change load c4 + 2 ≤ load c_hi; omega)
            exact Or.inl ((hR4 c_hi hhiR4 d1 hchi_d1 c4 h4R).resolve_left h4)
        · obtain ⟨c_hi, hchi_hi, hchi_d2⟩ := hD1_hi d2 hd2_D1
          have hchi3 : load c_hi = 3 := (mem_filter.mp hchi_hi).2
          by_cases h4 : c4 ∈ Sch d2
          · have hn5 : c5 ∉ Sch d2 := fun h5 => hnotboth d2 hd2_D1 ⟨h4, h5⟩
            obtain ⟨R5, hhiR5, h5R, _, hR5⟩ := hcut c_hi c5 (by change load c5 + 2 ≤ load c_hi; omega)
            exact Or.inr ((hR5 c_hi hhiR5 d2 hchi_d2 c5 h5R).resolve_left hn5)
          · obtain ⟨R4, hhiR4, h4R, _, hR4⟩ := hcut c_hi c4 (by change load c4 + 2 ≤ load c_hi; omega)
            exact Or.inl ((hR4 c_hi hhiR4 d2 hchi_d2 c4 h4R).resolve_left h4)
      -- Since d3 h = 4 on Vout (6 vertices), at least one of d1, d2 is adjacent to h -> h ∈ tOf c4 ∨ h ∈ tOf c5!
      have hh_in45 : h ∈ tOf c4 ∨ h ∈ tOf c5 := by
        let Oh := Out.filter fun t => h ∈ t
        have hOh4 : Oh.card = 4 := by rw [hd_Out_eq h hhV, hdh4]
        -- Each edge in Oh gives a distinct neighbor in act; since D2.card = 3, at least one neighbor is in D1!
        have hex_D1 : ∃ t ∈ Oh, ∃ x ∈ D1, x ∈ t := by
          by_contra hno; push Not at hno
          have hother : ∀ t ∈ Oh, ∃ x ∈ D2, x ∈ t := fun t ht => by
            have htOut := (mem_filter.mp ht).1; have hht := (mem_filter.mp ht).2
            have h1 : ((t ∩ Vout).erase h).card = 1 := by rw [card_erase_of_mem (mem_inter.mpr ⟨hht, hhV⟩), ht_eq2 t htOut]
            obtain ⟨x, hx⟩ := card_eq_one.mp h1
            have hxer : x ∈ (t ∩ Vout).erase h := hx.symm ▸ mem_singleton_self x
            have hxact : x ∈ act := (mem_union.mp (hH_act_part.1.symm ▸ (mem_inter.mp (mem_erase.mp hxer).2).2)).resolve_left
              fun hxH => (mem_erase.mp hxer).1 (mem_singleton.mp (hh_eq ▸ hxH))
            exact ⟨x, (mem_union.mp (hD12_part.1.symm ▸ hxact)).resolve_left fun hx1 => hno t ht x hx1 (mem_inter.mp (mem_erase.mp hxer).2).1,
              (mem_inter.mp (mem_erase.mp hxer).2).1⟩
          let f : Finset (Fin 13) → Fin 13 := fun t => if ht : t ∈ Oh then (hother t ht).choose else h
          have hsub : Oh.image f ⊆ D2 := fun x hx => by
            rcases mem_image.mp hx with ⟨t, ht, rfl⟩; simp only [f, dif_pos ht]; exact (hother t ht).choose_spec.1
          have hinj : Set.InjOn f (Oh : Set (Finset (Fin 13))) := by
            intro t1 ht1 t2 ht2 heq
            have h1 : t1 ∈ Oh := ht1; have h2 : t2 ∈ Oh := ht2
            simp only [f, dif_pos h1, dif_pos h2] at heq
            set x := (hother t1 h1).choose
            have hxh : x ≠ h := fun heq' => by have := hD2_d x (hother t1 h1).choose_spec.1; rw [heq'] at this; omega
            by_contra hne
            have hsub2 : ({h, x} : Finset _) ⊆ t1 ∩ t2 :=
              insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hother t1 h1).choose_spec.2, heq ▸ (hother t2 h2).choose_spec.2⟩))
            have := (card_le_card hsub2).trans (hlin_Out t1 (mem_filter.mp h1).1 t2 (mem_filter.mp h2).1 hne)
            rw [card_pair hxh.symm] at this; omega
          have := card_le_card hsub; rw [card_image_of_injOn hinj, hOh4] at this; omega
        obtain ⟨th, hthOh, x, hxD1, hxth⟩ := hex_D1
        have hthOut := (mem_filter.mp hthOh).1; have hhth := (mem_filter.mp hthOh).2
        have hx_c45 : x ∈ tOf c4 ∨ x ∈ tOf c5 := by
          rw [hD1_eq] at hxD1; rcases mem_insert.mp hxD1 with h1' | h2'
          · rw [h1']
            exact hd12_forb45.1.elim (fun h4 => Or.inl (hforb_d1_eq d1 hd1_D1 c4 h4)) (fun h5 => Or.inr (hforb_d1_eq d1 hd1_D1 c5 h5))
          · rw [mem_singleton.mp h2']
            exact hd12_forb45.2.elim (fun h4 => Or.inl (hforb_d1_eq d2 hd2_D1 c4 h4)) (fun h5 => Or.inr (hforb_d1_eq d2 hd2_D1 c5 h5))
        have hx_uniq : ∀ t ∈ Out, x ∈ t → t = th := fun t ht hxt => by
          by_contra hne
          have hsub : ({t, th} : Finset _) ⊆ Out.filter fun b => x ∈ b :=
            insert_subset (mem_filter.mpr ⟨ht, hxt⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hthOut, hxth⟩))
          have := card_le_card hsub; rw [card_pair hne, hd_Out_eq x (hD1_V x hxD1), hD1_d x hxD1] at this; omega
        rcases hx_c45 with hx4 | hx5
        · exact Or.inl ((hx_uniq (tOf c4) (htOf_Out c4) hx4).symm ▸ hhth)
        · exact Or.inr ((hx_uniq (tOf c5) (htOf_Out c5) hx5).symm ▸ hhth)
      -- Pick ci ∈ {c4, c5} with h ∈ tOf ci and one of d1, d2 in tOf ci!
      -- Wait: if ci ∈ {c4, c5} has h ∈ tOf ci AND x ∈ tOf ci (x ∈ D1), then tOf ci ∩ Vout = {h, x}, so NO v ∈ D2 is in tOf ci!
      -- Since ci ∈ forbid v for ALL v ∈ D2, NO v ∈ D2 is adjacent to h -> d3 h <= |D1| = 2, contradicting d3 h = 4!
      have hkill_h45 : ∀ ci : Fin 6, h ∈ tOf ci → (∀ v ∈ D2, ci ∈ forbid v) → False := by
        intro ci hhci hD2f
        -- Every v ∈ D2 is either in tOf ci (at most 1, since h ∈ tOf ci and |tOf ci ∩ Vout| = 2!) or NOT adjacent to h!
        -- So at most 1 vertex of D2 is adjacent to h, plus at most 2 vertices of D1 -> d3 h <= 3 < 4!
        let Oh := Out.filter fun t => h ∈ t
        have hOh4 : Oh.card = 4 := by rw [hd_Out_eq h hhV, hdh4]
        have hbad_sub : Oh.image (fun t => if ht : t ∈ Oh then
            ((t ∩ Vout).erase h).toList.headD h else h) ⊆ D1 ∪ ((tOf ci ∩ Vout).erase h) := by
          intro x hx; rcases mem_image.mp hx with ⟨t, ht, rfl⟩
          simp only [dif_pos ht]
          have htOut := (mem_filter.mp ht).1; have hht := (mem_filter.mp ht).2
          have h1 : ((t ∩ Vout).erase h).card = 1 := by rw [card_erase_of_mem (mem_inter.mpr ⟨hht, hhV⟩), ht_eq2 t htOut]
          obtain ⟨y, hy⟩ := card_eq_one.mp h1
          have hhead : ((t ∩ Vout).erase h).toList.headD h = y := by rw [hy, toList_singleton]; rfl
          rw [hhead]
          have hyer : y ∈ (t ∩ Vout).erase h := hy.symm ▸ mem_singleton_self y
          have hyh := (mem_erase.mp hyer).1
          have hyt := (mem_inter.mp (mem_erase.mp hyer).2).1
          have hyV := (mem_inter.mp (mem_erase.mp hyer).2).2
          have hyact : y ∈ act := (mem_union.mp (hH_act_part.1.symm ▸ hyV)).resolve_left
            fun hyH => hyh (mem_singleton.mp (hh_eq ▸ hyH))
          rcases mem_union.mp (hD12_part.1.symm ▸ hyact) with hy1 | hy2
          · exact mem_union_left _ hy1
          · refine mem_union_right _ (mem_erase.mpr ⟨hyh, mem_inter.mpr ⟨?_, hyV⟩⟩)
            by_contra hynci
            exact hforb_d2_hit y hy2 ci hynci ⟨h, mem_inter.mpr ⟨(hN3_mem y hyV h).mpr ⟨hyh.symm, t, htOut, hyt, hht⟩, hS6_tOf ci hhci⟩⟩ (hD2f y hy2)
        have hinj : Set.InjOn (fun t => if ht : t ∈ Oh then ((t ∩ Vout).erase h).toList.headD h else h) (Oh : Set (Finset (Fin 13))) := by
          intro t1 ht1 t2 ht2 heq
          have h1 : t1 ∈ Oh := ht1; have h2 : t2 ∈ Oh := ht2
          simp only [dif_pos h1, dif_pos h2] at heq
          have h1c : ((t1 ∩ Vout).erase h).card = 1 := by rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp h1).2, hhV⟩), ht_eq2 t1 (mem_filter.mp h1).1]
          have h2c : ((t2 ∩ Vout).erase h).card = 1 := by rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp h2).2, hhV⟩), ht_eq2 t2 (mem_filter.mp h2).1]
          obtain ⟨y1, hy1⟩ := card_eq_one.mp h1c; obtain ⟨y2, hy2⟩ := card_eq_one.mp h2c
          have hh1 : ((t1 ∩ Vout).erase h).toList.headD h = y1 := by rw [hy1, toList_singleton]; rfl
          have hh2 : ((t2 ∩ Vout).erase h).toList.headD h = y2 := by rw [hy2, toList_singleton]; rfl
          rw [hh1, hh2] at heq; subst heq
          have hy1er : y1 ∈ (t1 ∩ Vout).erase h := hy1.symm ▸ mem_singleton_self y1
          have hy2er : y1 ∈ (t2 ∩ Vout).erase h := hy2.symm ▸ mem_singleton_self y1
          by_contra hne
          have hsub2 : ({h, y1} : Finset _) ⊆ t1 ∩ t2 :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hy1er).2).1, (mem_inter.mp (mem_erase.mp hy2er).2).1⟩))
          have := (card_le_card hsub2).trans (hlin_Out t1 (mem_filter.mp h1).1 t2 (mem_filter.mp h2).1 hne)
          rw [card_pair (mem_erase.mp hy1er).1.symm] at this; omega
        have hc := (card_le_card hbad_sub).trans (card_union_le _ _)
        rw [card_image_of_injOn hinj, hOh4, hD1_2, card_erase_of_mem (mem_inter.mpr ⟨hhci, hhV⟩), ht_eq2 (tOf ci) (htOf_Out ci)] at hc
        omega
      rcases hh_in45 with h4 | h5
      · exact hkill_h45 c4 h4 fun v hv => (hD2_forb45 v hv).1
      · exact hkill_h45 c5 h5 fun v hv => (hD2_forb45 v hv).2

set_option maxHeartbeats 1200000 in
/-- At every step t >= 3 (in Fin 6), at most 1 vertex in A_of (ord t) has score <= 1. -/
lemma fano_out6_h1_b1_tge3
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
    (t : Fin 6) (ht3 : 3 ≤ t.1) :
    ((Finset.univ.filter fun v : Fin 13 => ord t ∈ Sch v).filter fun v =>
      avail v (ord t) - (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ 1).card ≤ 1 := by
  let A_of : Fin 6 → Finset (Fin 13) := fun i => Finset.univ.filter fun v : Fin 13 => i ∈ Sch v
  let load : Fin 6 → ℕ := fun i => (A_of i).card
  let past : Fin 13 → Fin 6 → ℕ := fun v s0 => (Finset.univ.filter fun t' : Fin 6 => t'.1 < s0.1 ∧ ord t' ∈ Sch v).card
  let Low := (A_of (ord t)).filter fun v => avail v (ord t) - past v t ≤ 1
  change Low.card ≤ 1
  by_contra hLow2; push Not at hLow2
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
  -- Helper: past v s0 + 1 <= rem v whenever ord s0 ∈ Sch v!
  have hpast_le_rem : ∀ v : Fin 13, ∀ s0 : Fin 6, ord s0 ∈ Sch v → past v s0 + 1 ≤ rem v := by
    intro v s0 hmem
    have hsub : insert s0 (Finset.univ.filter fun t' : Fin 6 => t'.1 < s0.1 ∧ ord t' ∈ Sch v) ⊆
        Finset.univ.filter fun t' : Fin 6 => ord t' ∈ Sch v :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, hmem⟩) (fun t' ht' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩)
    have hns0 : s0 ∉ Finset.univ.filter (fun t' : Fin 6 => t'.1 < s0.1 ∧ ord t' ∈ Sch v) := fun h => by
      have := (mem_filter.mp h).2.1; omega
    have hbij : (Finset.univ.filter fun t' : Fin 6 => ord t' ∈ Sch v).card = (Sch v).card := by
      have himg : (Finset.univ.filter fun t' : Fin 6 => ord t' ∈ Sch v).image ord = Sch v := by
        ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨t', ht', heq⟩ => heq ▸ ht', fun hc => ⟨ord.symm c, by simpa using hc, by simp⟩⟩
      rw [← card_image_of_injective _ ord.injective, himg]
    have hc := card_le_card hsub; rw [card_insert_of_notMem hns0, hbij, hSch_c v] at hc; exact hc
  -- Helper: if ord s0 ∈ Sch v and past v s0 = rem v - 1, then Sch v ⊆ {ord t' : t' <= s0}!
  have hSch_sub_le : ∀ v : Fin 13, ∀ s0 : Fin 6, ord s0 ∈ Sch v → past v s0 + 1 = rem v →
      ∀ c ∈ Sch v, (ord.symm c).1 ≤ s0.1 := by
    intro v s0 hmem heq c hc
    let P := insert s0 (Finset.univ.filter fun t' : Fin 6 => t'.1 < s0.1 ∧ ord t' ∈ Sch v)
    have hsub : P ⊆ Finset.univ.filter fun t' : Fin 6 => ord t' ∈ Sch v :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, hmem⟩) (fun t' ht' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩)
    have hns0 : s0 ∉ Finset.univ.filter (fun t' : Fin 6 => t'.1 < s0.1 ∧ ord t' ∈ Sch v) := fun h => by
      have := (mem_filter.mp h).2.1; omega
    have hbij : (Finset.univ.filter fun t' : Fin 6 => ord t' ∈ Sch v).card = rem v := by
      have himg : (Finset.univ.filter fun t' : Fin 6 => ord t' ∈ Sch v).image ord = Sch v := by
        ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨t', ht', heq'⟩ => heq' ▸ ht', fun hx => ⟨ord.symm x, by simpa using hx, by simp⟩⟩
      rw [← card_image_of_injective _ ord.injective, himg, hSch_c v]
    have hPeq : P = Finset.univ.filter fun t' : Fin 6 => ord t' ∈ Sch v :=
      eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hns0, hbij]; exact le_of_eq heq.symm)
    have hm : ord.symm c ∈ P := hPeq.symm ▸ mem_filter.mpr ⟨mem_univ _, by simpa using hc⟩
    rcases mem_insert.mp hm with h0 | hlt
    · rw [h0]
    · exact Nat.le_of_lt (mem_filter.mp hlt).2.1
  -- Every v ∈ Low lies in crit = (D1 \ {s}) ∪ (D2 \ A_last), with exact avail and past!
  let crit := (D1.erase s) ∪ (D2 \ A_last)
  have hLow_crit : ∀ v ∈ Low, v ∈ crit ∧
      ((v ∈ D1.erase s ∧ avail v (ord t) = 4 ∧ past v t = 3) ∨
       (v ∈ D2 \ A_last ∧ avail v (ord t) = 3 ∧ past v t = 2)) := by
    intro v hv
    have hvA : ord t ∈ Sch v := (mem_filter.mp (mem_filter.mp hv).1).2
    have hsc1 : avail v (ord t) - past v t ≤ 1 := (mem_filter.mp hv).2
    have hvact : v ∈ act := by
      by_contra hna; have h0 : (Sch v).card = 0 := by rw [hSch_c v, hrem_def v, if_neg hna]
      have := card_pos.mpr ⟨ord t, hvA⟩; omega
    have hvnt : v ∉ tOf (ord t) := fun hvt =>
      Finset.disjoint_left.mp (hSch_disj v) hvA (hmem_tOf_forb v (hact_sub_Vout hvact) (ord t) hvt)
    have hp := hpast_le_rem v t hvA
    have hav := havail_ge v hvact (ord t) hvnt
    rcases mem_union.mp (hact_part.1.symm ▸ hvact) with h01 | hv2
    · rcases mem_union.mp h01 with hv0 | hv1
      · -- D0: avail >= 6, rem = 5 (since v = s as D0.card <= 1 and hs_min) -> past <= 4 -> score >= 2, contra!
        have hvs : v = s := by
          have hds0 : d3 s = 0 := by have := hs_min v hvact; rw [hD0_d v hv0] at this; omega
          have hsD0 : s ∈ D0 := hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, hds0⟩
          exact card_le_one.mp hn0_le1 v hv0 s hsD0
        have hrem5 : rem v = 5 := by rw [hrem_def v, if_pos hvact, if_pos hvs, if_pos (hvs ▸ hs_A), hD0_d v hv0]
        rw [hD0_d v hv0] at hav; omega
      · -- D1: v ∈ A_last, avail >= 4; if v = s then rem = 3 -> past <= 2 -> score >= 2! Else rem = 4 -> avail = 4, past = 3!
        have hvAl : v ∈ A_last := hD01_A v (hD1_V v hv1) (by rw [hD1_d v hv1])
        rw [hD1_d v hv1] at hav
        by_cases hvs : v = s
        · have hrem3 : rem v = 3 := by rw [hrem_def v, if_pos hvact, if_pos hvs, if_pos hvAl, hD1_d v hv1]
          omega
        · have hrem4 : rem v = 4 := by rw [hrem_def v, if_pos hvact, if_neg hvs, if_pos hvAl, hD1_d v hv1]
          exact ⟨mem_union_left _ (mem_erase.mpr ⟨hvs, hv1⟩), Or.inl ⟨mem_erase.mpr ⟨hvs, hv1⟩, by omega, by omega⟩⟩
    · -- D2: avail >= 3 (since ord t ∉ forbid v -> N3 hits S6); if v ∈ A_last then rem <= 2 -> past <= 1 -> score >= 2!
      have hhit : 1 ≤ (N3 v ∩ S6 (ord t)).card :=
        card_pos.mpr (hforb_d2_miss v hv2 (ord t) (Finset.disjoint_left.mp (hSch_disj v) hvA)).2
      rw [hD2_d v hv2] at hav
      by_cases hvAl : v ∈ A_last
      · have hrem2 : rem v ≤ 2 := by rw [hrem_def v, if_pos hvact, if_pos hvAl, hD2_d v hv2]; split_ifs <;> omega
        omega
      · have hvs : v ≠ s := fun h => hvAl (h ▸ hs_A)
        have hrem3 : rem v = 3 := by rw [hrem_def v, if_pos hvact, if_neg hvs, if_neg hvAl, hD2_d v hv2]
        exact ⟨mem_union_right _ (mem_sdiff.mpr ⟨hv2, hvAl⟩), Or.inr ⟨mem_sdiff.mpr ⟨hv2, hvAl⟩, by omega, by omega⟩⟩
  have hcrit_ge2 : 2 ≤ crit.card := (by omega : 2 ≤ Low.card).trans (card_le_card fun v hv => (hLow_crit v hv).1)
  -- Compute exact sizes of D1.erase s and D2 \ A_last!
  have hD2_nA_c : (D2 \ A_last).card = if H.card = 1 then 1 else 0 := by
    have heq : D2 \ A_last = act \ A_last := by
      ext v; simp only [mem_sdiff]; constructor
      · rintro ⟨hv2, hna⟩; exact ⟨hact_part.1 ▸ mem_union_right _ hv2, hna⟩
      · rintro ⟨hva, hna⟩; refine ⟨?_, hna⟩
        rcases mem_union.mp (hact_part.1.symm ▸ hva) with h01 | hv2
        · exfalso; apply hna
          rcases mem_union.mp h01 with h0 | h1
          · exact hD01_A v (hD0_V v h0) (by rw [hD0_d v h0]; omega)
          · exact hD01_A v (hD1_V v h1) (by rw [hD1_d v h1])
        · exact hv2
    rw [heq, card_sdiff_of_subset hA_sub, hA_card]; have hH1 : 1 ≤ H.card := card_pos.mpr hH_pos
    split_ifs <;> omega
  have hcrit_le : crit.card ≤ (D1.erase s).card + (D2 \ A_last).card := card_union_le _ _
  have hsumH_ge : 3 * H.card ≤ ∑ v ∈ H, d3 v := by
    calc 3 * H.card = ∑ _v ∈ H, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hH_d
  have hsumH_le : ∑ v ∈ H, d3 v ≤ 4 * H.card := by
    calc _ ≤ ∑ _v ∈ H, 4 := sum_le_sum fun v hv => hd4 v (hH_sub_Vout hv)
      _ = 4 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- Rule out D0.card = 1!
  have hD0_0 : D0.card = 0 := by
    by_contra hne
    have hD0_1 : D0.card = 1 := by omega
    have hsubH := hsum_sub H hH_sub_Vout
    have hD1_er_le : (D1.erase s).card ≤ D1.card := card_le_card (erase_subset _ _)
    have hH_ge1 : 1 ≤ H.card := card_pos.mpr hH_pos
    have : H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
    rcases this with h | h | h | h | h | h <;> (rw [h] at hsubH hH_act_c hD2_nA_c hsumH_ge hsumH_le; norm_num at hsubH; split_ifs at hD2_nA_c <;> omega)
  -- Since D0.card = 0 and crit.card >= 2: D1.card >= 2 (hence s ∈ D1, (D1.erase s).card = D1.card - 1)!
  have hD1_ge2 : 2 ≤ D1.card := by
    have h1 : (D1.erase s).card ≤ D1.card := card_le_card (erase_subset _ _)
    by_cases hs1 : s ∈ D1
    · rw [card_erase_of_mem hs1] at hcrit_le; split_ifs at hD2_nA_c <;> omega
    · -- If s ∉ D1 then D1 = empty (by hs_min and D0 = empty)!
      have hD1_0 : D1.card = 0 := by
        by_contra hne1; obtain ⟨d, hd⟩ := card_pos.mp (by omega : 0 < D1.card)
        have hds : d3 s ≤ 1 := (hs_min d (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hd))).trans (le_of_eq (hD1_d d hd))
        have hne0 : d3 s ≠ 0 := fun h0 => by
          have := card_pos.mpr ⟨s, hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, h0⟩⟩; omega
        exact hs1 (hD1_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩)
      split_ifs at hD2_nA_c <;> omega
  have hsD1 : s ∈ D1 := by
    obtain ⟨d, hd⟩ := card_pos.mp (by omega : 0 < D1.card)
    have hds : d3 s ≤ 1 := (hs_min d (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hd))).trans (le_of_eq (hD1_d d hd))
    have hne0 : d3 s ≠ 0 := fun h0 => by
      have := card_pos.mpr ⟨s, hD0_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, h0⟩⟩; omega
    exact hD1_def.symm ▸ mem_filter.mpr ⟨hact_sub_Vout hs_act, by omega⟩
  have hD1_er_c : (D1.erase s).card = D1.card - 1 := card_erase_of_mem hsD1
  -- By fano_out6_h1_hi_le3, at most 3 colors have load = 3, so load (ord t) <= 2 (since t >= 3)!
  have hhi_le3 : (Finset.univ.filter fun i : Fin 6 => load i = 3).card ≤ 3 :=
    fano_out6_h1_hi_le3 Vout Out hVout_c hOut6 hlin_Out ht_ge2 d3 hd_Out_eq hd4 hsum_sub hsum_Vout_ge12
      H act D0 D1 D2 hH_def hact_def hD0_def hD1_def hD2_def hH_pos hD0_0 tOf htOf_Out htOf_inj
      S6 hS6_tOf N3 hN3_mem s hs_act hs_min A_last hA_sub hA_card hs_A rem hrem_def forbid
      hmem_tOf_forb hforb_d1 hforb_d2_hit Sch hSch_c hSch_disj hload_le3 hcut
  have hload_t_eq2 : load (ord t) = 2 := by
    have hge2 : 2 ≤ load (ord t) := (by omega : 2 ≤ Low.card).trans (card_le_card (filter_subset _ _))
    have hle2 : load (ord t) ≤ 2 := by
      by_contra hgt2; push Not at hgt2
      have ht3' : load (ord t) = 3 := by have h3 := hload_le3 (ord t); change load (ord t) ≤ 3 at h3; omega
      have hsub : ({0, 1, 2, t} : Finset (Fin 6)).image ord ⊆ Finset.univ.filter fun i : Fin 6 => load i = 3 := by
        intro c hc; rcases mem_image.mp hc with ⟨j, hj, rfl⟩
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hjt : j ≤ t := by
          simp only [mem_insert, mem_singleton] at hj
          rcases hj with rfl | rfl | rfl | rfl
          · exact Fin.le_def.mpr (by omega)
          · exact Fin.le_def.mpr (by omega)
          · exact Fin.le_def.mpr (by omega)
          · exact le_rfl
        have h1 := hord_load j t hjt; have h2 := hload_le3 (ord j); change load (ord t) ≤ load (ord j) at h1; change load (ord j) ≤ 3 at h2; omega
      have hc := card_le_card hsub
      have ht_ne : t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 := ⟨fun h => by rw [h] at ht3; simp at ht3,
        fun h => by rw [h] at ht3; simp at ht3, fun h => by rw [h] at ht3; simp at ht3⟩
      rw [card_image_of_injective _ ord.injective,
        card_insert_of_notMem (by simp [ht_ne.1.symm]),
        card_insert_of_notMem (by simp [ht_ne.2.1.symm]),
        card_pair ht_ne.2.2.symm] at hc; omega
    omega
  -- Since Low ⊆ A_of (ord t) and Low.card >= 2 = load (ord t), Low = A_of (ord t)!
  have hLow_eq_At : Low = A_of (ord t) := eq_of_subset_of_card_le (filter_subset _ _) (by change load (ord t) ≤ Low.card; omega)
  have himg_tOf : Finset.univ.image tOf = Out := eq_of_subset_of_card_le
    (fun x hx => by rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact htOf_Out i)
    (by rw [card_image_of_injective _ htOf_inj, card_univ, Fintype.card_fin, hOut6])
  have hall_eq2_of_sum12 : ∑ v ∈ Vout, d3 v = 12 → ∀ e ∈ Out, (e ∩ Vout).card = 2 := by
    intro h12 e he
    have hsum_Out : ∑ f ∈ Out, (f ∩ Vout).card = 12 := by
      calc ∑ f ∈ Out, (f ∩ Vout).card
          = ∑ f ∈ Out, ∑ v ∈ Vout, if v ∈ f then 1 else 0 := sum_congr rfl fun f _ => by
            rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
        _ = ∑ v ∈ Vout, ∑ f ∈ Out, if v ∈ f then 1 else 0 := sum_comm
        _ = ∑ v ∈ Vout, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v hv]
        _ = 12 := h12
    by_contra hne
    have hge3 : 3 ≤ (e ∩ Vout).card := by have := ht_ge2 e he; omega
    have hsp := add_sum_erase Out (fun f => (f ∩ Vout).card) he
    have hrest : 10 ≤ ∑ f ∈ Out.erase e, (f ∩ Vout).card := by
      calc 10 = ∑ _f ∈ Out.erase e, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem he, hOut6]
        _ ≤ _ := sum_le_sum fun f hf => ht_ge2 f (mem_of_mem_erase hf)
    omega
  -- Helper: for w ∈ D1 adjacent to a vertex h' ∈ Vout, at most 6 - d3 h' colors c ∈ Fin 6 satisfy c ∉ forbid w ∧ avail w c = 4!
  have hD1_av4_bound : ∀ w ∈ D1, ∀ h' ∈ Vout, h' ≠ w → (∃ e ∈ Out, w ∈ e ∧ h' ∈ e) →
      (Finset.univ.filter fun c : Fin 6 => c ∉ forbid w ∧ avail w c = 4).card ≤ 6 - d3 h' := by
    intro w hw h' hh' hwh' ⟨ew, hewOut, hwew, hh'ew⟩
    have hsub : (Finset.univ.filter fun c : Fin 6 => h' ∈ tOf c).image tOf = Out.filter fun e => h' ∈ e := by
      ext e; simp only [mem_image, mem_filter, mem_univ, true_and]; constructor
      · rintro ⟨c, hc, rfl⟩; exact ⟨htOf_Out c, hc⟩
      · rintro ⟨he, hh'e⟩; obtain ⟨c, _, rfl⟩ := mem_image.mp (himg_tOf.symm ▸ he); exact ⟨c, hh'e, rfl⟩
    have hOh'_c : (Finset.univ.filter fun c : Fin 6 => h' ∈ tOf c).card = d3 h' := by
      rw [← card_image_of_injective _ htOf_inj, hsub, hd_Out_eq h' hh']
    have hdisj : Disjoint (Finset.univ.filter fun c : Fin 6 => c ∉ forbid w ∧ avail w c = 4)
        (Finset.univ.filter fun c : Fin 6 => h' ∈ tOf c) := Finset.disjoint_left.mpr fun c h1 h2 => by
      have hcnf := (mem_filter.mp h1).2.1
      have hav4 := (mem_filter.mp h1).2.2
      have hh'c := (mem_filter.mp h2).2
      have hwnc : w ∉ tOf c := fun hwc => hcnf (hmem_tOf_forb w (hD1_V w hw) c hwc)
      have hav := havail_ge w (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hw)) c hwnc
      have hh'N : h' ∈ N3 w := (hN3_mem w (hD1_V w hw) h').mpr ⟨hwh', ew, hewOut, hwew, hh'ew⟩
      have hpos : 1 ≤ (N3 w ∩ S6 c).card := card_pos.mpr ⟨h', mem_inter.mpr ⟨hh'N, hS6_tOf c hh'c⟩⟩
      rw [hD1_d w hw] at hav; omega
    have hu := card_union_of_disjoint hdisj
    have hle6 : ((Finset.univ.filter fun c : Fin 6 => c ∉ forbid w ∧ avail w c = 4) ∪
        (Finset.univ.filter fun c : Fin 6 => h' ∈ tOf c)).card ≤ 6 := (card_le_univ _).trans (by rw [Fintype.card_fin])
    omega
  -- Wait: hwh' in hD1_av4_bound needs h' ≠ w! Let's replace hwh' by taking (hwh' : h' ≠ w) explicitly!
  -- Actually let's check: only 3 cases of (H.card, D1.card, D2.card) have crit.card >= 2!
  have hcases : (H.card = 3 ∧ D1.card = 3 ∧ D2.card = 0) ∨
      (H.card = 2 ∧ D1.card = 3 ∧ D2.card = 1) ∨
      (H.card = 1 ∧ D1.card = 2 ∧ D2.card = 3) := by
    have hsubH := hsum_sub H hH_sub_Vout
    have hH_ge1 : 1 ≤ H.card := card_pos.mpr hH_pos
    have : H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 := by omega
    rcases this with h | h | h | h | h | h <;> (rw [h] at hsubH hH_act_c hD2_nA_c hsumH_ge hsumH_le; norm_num at hsubH; split_ifs at hD2_nA_c <;> omega)
  rcases hcases with ⟨hH3, hD1_3, hD2_0⟩ | ⟨hH2, hD1_3, hD2_1⟩ | ⟨hH1, hD1_2, hD2_3⟩
  · -- Case B1: (3, 3, 3, 1, 1, 1)!
    have hsubH := hsum_sub H hH_sub_Vout; rw [hH3] at hsubH
    have hsumH9 : ∑ v ∈ H, d3 v = 9 := by omega
    have hsum12 : ∑ v ∈ Vout, d3 v = 12 := by omega
    have ht_eq2 := hall_eq2_of_sum12 hsum12
    have hH_all3 : ∀ h ∈ H, d3 h = 3 := by
      intro h hh; have hge := hH_d h hh
      by_contra hne; have h4 : 4 ≤ d3 h := by omega
      have hsp := add_sum_erase H d3 hh
      have hrest : 6 ≤ ∑ x ∈ H.erase h, d3 x := by
        calc 6 = ∑ _x ∈ H.erase h, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hh, hH3]
          _ ≤ _ := sum_le_sum fun x hx => hH_d x (mem_of_mem_erase hx)
      omega
    -- Every edge e ∈ Out has (e ∩ D1).card <= 1 (since at most C(3,2)=3 edges inside H -> at least 3 edges cross H-D1, using all sum_{D1} d3 = 3)!
    have he_D1_le1 : ∀ e ∈ Out, (e ∩ D1).card ≤ 1 := by
      have hOH_le3 : (Out.filter fun e => e ∩ Vout ⊆ H).card ≤ 3 := by
        let OH := Out.filter fun e => e ∩ Vout ⊆ H
        have hsub : OH.image (fun e => e ∩ Vout) ⊆ H.powersetCard 2 := by
          intro p hp; rcases mem_image.mp hp with ⟨e, he, rfl⟩
          exact mem_powersetCard.mpr ⟨(mem_filter.mp he).2, ht_eq2 e (mem_filter.mp he).1⟩
        have hinj : Set.InjOn (fun e => e ∩ Vout) (OH : Set (Finset (Fin 13))) := by
          intro e1 he1 e2 he2 heq; dsimp only at heq; by_contra hne
          have hsub2 : e1 ∩ Vout ⊆ e1 ∩ e2 := fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp (by rw [← heq]; exact hz)).1⟩
          have := (card_le_card hsub2).trans (hlin_Out e1 (mem_filter.mp he1).1 e2 (mem_filter.mp he2).1 hne)
          rw [ht_eq2 e1 (mem_filter.mp he1).1] at this; omega
        have := card_le_card hsub; rw [card_image_of_injOn hinj, card_powersetCard, hH3] at this; exact this
      have hact_eq_D1 : act = D1 := by
        ext v; rw [← hact_part.1]; simp only [mem_union]; constructor
        · rintro ((h0 | h1) | h2)
          · have := card_pos.mpr ⟨v, h0⟩; omega
          · exact h1
          · have := card_pos.mpr ⟨v, h2⟩; omega
        · intro h1; exact Or.inl (Or.inr h1)
      have hsum_H_cnt : ∑ e ∈ Out, (e ∩ H).card = 9 := by
        calc ∑ e ∈ Out, (e ∩ H).card = ∑ e ∈ Out, ∑ v ∈ H, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => by
              rw [← card_filter]; congr 1; ext v; simp only [mem_filter, mem_inter, and_comm]
          _ = ∑ v ∈ H, ∑ e ∈ Out, if v ∈ e then 1 else 0 := sum_comm
          _ = ∑ v ∈ H, d3 v := sum_congr rfl fun v hv => by rw [← card_filter, hd_Out_eq v (hH_sub_Vout hv)]
          _ = 9 := hsumH9
      have hsum_split : ∀ e ∈ Out, (e ∩ H).card + (e ∩ D1).card = 2 := fun e he => by
        have hdj : Disjoint (e ∩ H) (e ∩ D1) := Finset.disjoint_left.mpr fun v h1 h2 =>
          Finset.disjoint_left.mp hH_act_part.2 (mem_inter.mp h1).2 (hact_eq_D1.symm ▸ (mem_inter.mp h2).2)
        have hu : (e ∩ H) ∪ (e ∩ D1) = e ∩ Vout := by
          rw [← inter_union_distrib_left, ← hact_eq_D1, hH_act_part.1]
        rw [← card_union_of_disjoint hdj, hu, ht_eq2 e he]
      intro e he; by_contra hgt1; push Not at hgt1
      have heH0 : (e ∩ H).card = 0 := by have := hsum_split e he; omega
      have hsp := add_sum_erase Out (fun f => (f ∩ H).card) he
      let OH := Out.filter fun f => f ∩ Vout ⊆ H
      have hOH_sub : OH ⊆ Out.erase e := fun f hf =>
        mem_erase.mpr ⟨fun hfe => by
          have := (card_le_card ((mem_filter.mp hf).2.trans (subset_refl H)))
          have hsub : e ∩ Vout ⊆ e ∩ H := fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_filter.mp hf).2 (hfe ▸ hz)⟩
          have hc := card_le_card hsub; rw [ht_eq2 e he, heH0] at hc; omega, (mem_filter.mp hf).1⟩
      have hrest : ∑ f ∈ Out.erase e, (f ∩ H).card ≤ 8 := by
        rw [← sum_sdiff hOH_sub]
        have h1 : ∑ f ∈ OH, (f ∩ H).card ≤ 2 * OH.card := by
          calc _ ≤ ∑ _f ∈ OH, 2 := sum_le_sum fun f hf => by have := hsum_split f (mem_filter.mp hf).1; omega
            _ = 2 * OH.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have h2 : ∑ f ∈ Out.erase e \ OH, (f ∩ H).card ≤ (Out.erase e \ OH).card := by
          calc _ ≤ ∑ _f ∈ Out.erase e \ OH, 1 := sum_le_sum fun f hf => by
                have hfOut := (mem_erase.mp (mem_sdiff.mp hf).1).2
                have hnf := (mem_sdiff.mp hf).2
                by_contra hgt; push Not at hgt
                have h2f : (f ∩ H).card = 2 := by have := hsum_split f hfOut; omega
                apply hnf; refine mem_filter.mpr ⟨hfOut, fun z hz => ?_⟩
                have heq : f ∩ H = f ∩ Vout := eq_of_subset_of_card_le (inter_subset_inter_left hH_sub_Vout) (by rw [ht_eq2 f hfOut, h2f])
                exact (mem_inter.mp (heq.symm ▸ hz)).2
            _ = (Out.erase e \ OH).card := by rw [sum_const, smul_eq_mul, mul_one]
        have h3 : (Out.erase e \ OH).card + OH.card = 5 := by
          have hOH_le5 : OH.card ≤ 5 := by have := card_le_card hOH_sub; rw [card_erase_of_mem he, hOut6] at this; exact this
          rw [card_sdiff_of_subset hOH_sub, card_erase_of_mem he, hOut6]; omega
        change OH.card ≤ 3 at hOH_le3; omega
      omega
    -- Hence every c ∈ Fin 6 has load c <= 2! (If load c_hi = 3, sum rem = 11 -> ∃ c_lo with load <= 1 -> hcut gives 3 <= 1 + 1 = 2!)
    have hall_load_le2 : ∀ i : Fin 6, load i ≤ 2 := by
      intro i; by_contra hgt2; push Not at hgt2
      have hi3 : load i = 3 := by have h3 := hload_le3 i; change load i ≤ 3 at h3; omega
      have hsum_rem11 : ∑ v : Fin 13, rem v = 11 := by
        have hsub : ∑ v : Fin 13, rem v = ∑ v ∈ D1, rem v :=
          (sum_subset (subset_univ D1) fun v _ hvn => by
            rw [hrem_def v]; by_cases hva : v ∈ act
            · exfalso; rcases mem_union.mp (hact_part.1.symm ▸ hva) with h01 | h2
              · rcases mem_union.mp h01 with h0 | h1; have := card_pos.mpr ⟨v, h0⟩; omega; exact hvn h1
              · have := card_pos.mpr ⟨v, h2⟩; omega
            · rw [if_neg hva]).symm
        rw [hsub, ← add_sum_erase D1 rem hsD1]
        have hrem_s : rem s = 3 := by rw [hrem_def s, if_pos hs_act, if_pos rfl, if_pos hs_A, hD1_d s hsD1]
        have hrest : ∑ v ∈ D1.erase s, rem v = 8 := by
          calc _ = ∑ _v ∈ D1.erase s, 4 := sum_congr rfl fun v hv => by
                have hv1 := (mem_erase.mp hv).2; have hvs := (mem_erase.mp hv).1
                rw [hrem_def v, if_pos (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hv1)), if_neg hvs,
                    if_pos (hD01_A v (hD1_V v hv1) (by rw [hD1_d v hv1])), hD1_d v hv1]
            _ = 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hsD1, hD1_3]
        omega
      have hload_sum : ∑ j : Fin 6, load j = 11 := (sum_load_eq_sum_need Sch rem hSch_c).trans hsum_rem11
      have hex_lo : ∃ c_lo : Fin 6, load c_lo ≤ 1 := by
        by_contra hall; push Not at hall
        have hsp := add_sum_erase Finset.univ load (mem_univ i)
        have hrest : 10 ≤ ∑ j ∈ Finset.univ.erase i, load j := by
          calc 10 = ∑ _j ∈ Finset.univ.erase i, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
            _ ≤ _ := sum_le_sum fun j _ => by have := hall j; omega
        omega
      obtain ⟨c_lo, hlo1⟩ := hex_lo
      obtain ⟨R, hiR, hloR, _, hR_cut⟩ := hcut i c_lo (by change load c_lo + 2 ≤ load i; omega)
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
      have hsub : A_of i ⊆ A_of c_lo ∪ (tOf c_lo ∩ D1) := by
        intro v hv
        have hvSch : i ∈ Sch v := (mem_filter.mp hv).2
        have hvD1 : v ∈ D1 := by
          by_contra hnd1; have hva : v ∉ act := fun ha => by
            rcases mem_union.mp (hact_part.1.symm ▸ ha) with h01 | h2
            · rcases mem_union.mp h01 with h0 | h1; have := card_pos.mpr ⟨v, h0⟩; omega; exact hnd1 h1
            · have := card_pos.mpr ⟨v, h2⟩; omega
          have h0 : (Sch v).card = 0 := by rw [hSch_c v, hrem_def v, if_neg hva]
          have := card_pos.mpr ⟨i, hvSch⟩; omega
        rcases hR_cut i hiR v hvSch c_lo hloR with hS | hF
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hS⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hforb_D1 v hvD1 c_lo hF, hvD1⟩)
      have hc := (card_le_card hsub).trans (card_union_le _ _)
      have h1 := he_D1_le1 (tOf c_lo) (htOf_Out c_lo)
      change load i ≤ load c_lo + (tOf c_lo ∩ D1).card at hc; omega
    -- Now pick w ∈ Low = A_of (ord t) -> w ∈ D1.erase s, avail w (ord t) = 4, past w t = 3!
    -- Since key (ord t) = 2 and load (ord t') = 2 for all t' <= t, key (ord t') = 2 for all t' <= t!
    -- So ALL 4 colors of Sch w have avail w = 4, contradicting hD1_av4_bound (at most 6 - 3 = 3)!
    obtain ⟨w, hwLow⟩ := card_pos.mp (by omega : 0 < Low.card)
    have hw_info := (hLow_crit w hwLow).2.resolve_right fun ⟨hm, _⟩ => by
      have := card_pos.mpr ⟨w, (mem_sdiff.mp hm).1⟩; omega
    have hwD1 : w ∈ D1 := (mem_erase.mp hw_info.1).2
    have hkey_t : key (ord t) = 2 := by
      rw [hkey_def (ord t)]
      have hns : s ∉ A_of (ord t) := fun hsA => by
        have := hLow_crit s (hLow_eq_At.symm ▸ hsA)
        rcases this.2 with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact (mem_erase.mp hm).1 rfl
        · exact (mem_sdiff.mp hm).2 hs_A
      have hD1_0 : ((A_of (ord t) ∩ D1).filter fun v => 5 ≤ avail v (ord t)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro v hv h5
        rcases (hLow_crit v (hLow_eq_At.symm ▸ (mem_inter.mp hv).1)).2 with ⟨_, h4, _⟩ | ⟨_, h3, _⟩ <;> omega
      have hD2_0' : ((A_of (ord t) ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v (ord t)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro v hv _
        have := card_pos.mpr ⟨v, (mem_inter.mp (mem_inter.mp hv).2).1⟩; omega
      have hvo_0 : ¬ ((A_of (ord t) ∩ (D2 \ A_last)).filter fun v => avail v (ord t) = 3).Nonempty := fun ⟨v, hv⟩ => by
        have := card_pos.mpr ⟨v, (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hv).1).2).1⟩; omega
      have hvo4_0 : ((A_of (ord t) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord t)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro v hv _
        have := card_pos.mpr ⟨v, (mem_sdiff.mp (mem_inter.mp hv).2).1⟩; omega
      change (if s ∈ A_of (ord t) ∧ d3 s ≠ 1 then 100 else 0) +
        10 * ((A_of (ord t) ∩ D1).filter fun v => 5 ≤ avail v (ord t)).card +
        4 * ((A_of (ord t) ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v (ord t)).card +
        (if ((A_of (ord t) ∩ (D2 \ A_last)).filter fun v => avail v (ord t) = 3).Nonempty then 0 else 2) +
        ((A_of (ord t) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord t)).card = 2
      rw [if_neg (fun h => hns h.1), hD1_0, hD2_0', if_neg hvo_0, hvo4_0]
    have hrem_w4 : rem w = 4 := by
      rw [hrem_def w, if_pos (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hwD1)),
        if_neg (mem_erase.mp hw_info.1).1, if_pos (hD01_A w (hD1_V w hwD1) (by rw [hD1_d w hwD1])), hD1_d w hwD1]
    have hSch_w_av4 : Sch w ⊆ Finset.univ.filter fun c : Fin 6 => c ∉ forbid w ∧ avail w c = 4 := by
      intro c hc
      refine mem_filter.mpr ⟨mem_univ c, Finset.disjoint_left.mp (hSch_disj w) hc, ?_⟩
      have hle_t : (ord.symm c).1 ≤ t.1 := hSch_sub_le w t (mem_filter.mp (mem_filter.mp hwLow).1).2 (by omega) c hc
      have hld_eq : load (ord (ord.symm c)) = load (ord t) := by
        have h1 := hord_load (ord.symm c) t (Fin.le_def.mpr hle_t)
        have h2 := hall_load_le2 (ord (ord.symm c)); change load (ord t) ≤ load (ord (ord.symm c)) at h1; omega
      have hkey_le : key c ≤ 2 := by
        have h1 := hord_key (ord.symm c) t (Fin.le_def.mpr hle_t) hld_eq; simp [hkey_t] at h1; exact h1
      have hwc : w ∈ A_of c := mem_filter.mpr ⟨mem_univ w, hc⟩
      have hwnc : w ∉ tOf c := fun h => Finset.disjoint_left.mp (hSch_disj w) hc (hmem_tOf_forb w (hD1_V w hwD1) c h)
      have hav_ge4 : 4 ≤ avail w c := by
        have := havail_ge w (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hwD1)) c hwnc
        rw [hD1_d w hwD1] at this; omega
      by_contra hne4
      have hge5 : 5 ≤ avail w c := by omega
      have h10 : 10 ≤ key c := by
        rw [hkey_def c]
        have hpos : 1 ≤ ((A_of c ∩ D1).filter fun v => 5 ≤ avail v c).card :=
          card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_inter.mpr ⟨hwc, hwD1⟩, hge5⟩⟩
        change 10 ≤ _ + 10 * ((A_of c ∩ D1).filter fun v => 5 ≤ avail v c).card + _ + _ + _; omega
      omega
    -- w's unique edge in Out hits some h' ∈ H (d3 h' = 3) -> at most 6 - 3 = 3 colors have avail = 4, contradicting |Sch w| = 4!
    have hwd1 : (Out.filter fun e => w ∈ e).card = 1 := by rw [hd_Out_eq w (hD1_V w hwD1), hD1_d w hwD1]
    obtain ⟨ew, hew⟩ := card_eq_one.mp hwd1
    have hew_m : ew ∈ Out.filter fun e => w ∈ e := hew.symm ▸ mem_singleton_self ew
    have hewOut := (mem_filter.mp hew_m).1; have hwew := (mem_filter.mp hew_m).2
    have her1 : ((ew ∩ Vout).erase w).card = 1 := by rw [card_erase_of_mem (mem_inter.mpr ⟨hwew, hD1_V w hwD1⟩), ht_eq2 ew hewOut]
    obtain ⟨h', hh'⟩ := card_eq_one.mp her1
    have hh'er : h' ∈ (ew ∩ Vout).erase w := hh'.symm ▸ mem_singleton_self h'
    have hh'w := (mem_erase.mp hh'er).1; have hh'ew := (mem_inter.mp (mem_erase.mp hh'er).2).1; have hh'V := (mem_inter.mp (mem_erase.mp hh'er).2).2
    have hh'H : h' ∈ H := by
      refine (mem_union.mp (hH_act_part.1.symm ▸ hh'V)).resolve_right fun hh'act => ?_
      have hh'D1 : h' ∈ D1 := by
        rcases mem_union.mp (hact_part.1.symm ▸ hh'act) with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1; have := card_pos.mpr ⟨h', h0⟩; omega; exact h1
        · have := card_pos.mpr ⟨h', h2⟩; omega
      have hsub : ({w, h'} : Finset _) ⊆ ew ∩ D1 :=
        insert_subset (mem_inter.mpr ⟨hwew, hwD1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hh'ew, hh'D1⟩))
      have := (card_le_card hsub).trans (he_D1_le1 ew hewOut); rw [card_pair hh'w.symm] at this; omega
    have hbd := (card_le_card hSch_w_av4).trans (hD1_av4_bound w hwD1 h' hh'V hh'w ⟨ew, hewOut, hwew, hh'ew⟩)
    rw [hSch_c w, hrem_w4, hH_all3 h' hh'H] at hbd; omega
  · -- Case B2: (4, 3, 1, 1, 1, 2)!
    have hsubH := hsum_sub H hH_sub_Vout; rw [hH2] at hsubH
    have hsumH7 : ∑ v ∈ H, d3 v = 7 := by omega
    have hsum12 : ∑ v ∈ Vout, d3 v = 12 := by omega
    have ht_eq2 := hall_eq2_of_sum12 hsum12
    obtain ⟨h1, h2, hh12, hH_eq⟩ := card_eq_two.mp hH2
    have hh1H : h1 ∈ H := hH_eq ▸ mem_insert_self h1 {h2}
    have hh2H : h2 ∈ H := hH_eq ▸ mem_insert_of_mem (mem_singleton_self h2)
    have hh1V : h1 ∈ Vout := hH_sub_Vout hh1H
    have hh2V : h2 ∈ Vout := hH_sub_Vout hh2H
    have hd_h12 : d3 h1 + d3 h2 = 7 := by rw [hH_eq, sum_pair hh12] at hsumH7; exact hsumH7
    -- Every edge in Out hits H, so (t ∩ act).card <= 1, and unique u ∈ D2 hits both h1, h2 -> forbid v = {i : v ∈ tOf i} for all v ∈ act!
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
        have hun := card_union_add_card_inter O1 O2
        have hO1 : O1.card = d3 h1 := hd_Out_eq h1 hh1V; have hO2 : O2.card = d3 h2 := hd_Out_eq h2 hh2V; omega)
      intro e he; rcases mem_union.mp (hun_eq.symm ▸ he) with hm | hm
      · exact Or.inl (mem_filter.mp hm).2
      · exact Or.inr (mem_filter.mp hm).2
    have ht_act_le1 : ∀ e ∈ Out, (e ∩ act).card ≤ 1 := fun e he => by
      have hsub : e ∩ act ⊆ (e ∩ Vout).erase (if h1 ∈ e then h1 else h2) := fun v hv => by
        refine mem_erase.mpr ⟨?_, mem_inter.mpr ⟨(mem_inter.mp hv).1, hact_sub_Vout (mem_inter.mp hv).2⟩⟩
        split_ifs with h1e
        · exact fun heq => Finset.disjoint_left.mp hH_act_part.2 (heq ▸ hh1H) (mem_inter.mp hv).2
        · exact fun heq => Finset.disjoint_left.mp hH_act_part.2 (heq ▸ hh2H) (mem_inter.mp hv).2
      have hmem : (if h1 ∈ e then h1 else h2) ∈ e ∩ Vout := by
        split_ifs with h1e; exact mem_inter.mpr ⟨h1e, hh1V⟩; exact mem_inter.mpr ⟨(hall_hit_H e he).resolve_left h1e, hh2V⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hmem, ht_eq2 e he])
    obtain ⟨u, hu_eq⟩ := card_eq_one.mp hD2_1
    have huD2 : u ∈ D2 := hu_eq ▸ mem_singleton_self u
    have huV : u ∈ Vout := hD2_V u huD2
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
    have hforb_act : ∀ v ∈ act, ∀ c : Fin 6, c ∈ forbid v → v ∈ tOf c := fun v hv c hcf => by
      by_contra hvnc
      rcases mem_union.mp (hact_part.1.symm ▸ hv) with h01 | hv2
      · rcases mem_union.mp h01 with h0 | hv1
        · have := card_pos.mpr ⟨v, h0⟩; omega
        · have hvd1 : (Out.filter fun e => v ∈ e).card = 1 := by rw [hd_Out_eq v (hD1_V v hv1), hD1_d v hv1]
          obtain ⟨ev, hev⟩ := card_eq_one.mp hvd1
          have hev_m : ev ∈ Out.filter fun e => v ∈ e := hev.symm ▸ mem_singleton_self ev
          obtain ⟨iv, _, hiv⟩ := mem_image.mp (himg_tOf.symm ▸ (mem_filter.mp hev_m).1)
          have hiv_f := hmem_tOf_forb v (hD1_V v hv1) iv (hiv ▸ (mem_filter.mp hev_m).2)
          have hne : c ≠ iv := fun h => hvnc (h ▸ hiv ▸ (mem_filter.mp hev_m).2)
          have := card_le_card (insert_subset hcf (singleton_subset_iff.mpr hiv_f))
          rw [card_pair hne, hforb_d1 v hv1] at this; omega
      · have hvu : v = u := mem_singleton.mp (hu_eq ▸ hv2)
        rcases hall_hit_H (tOf c) (htOf_Out c) with h1t | h2t
        · exact hforb_d2_hit u huD2 c (hvu ▸ hvnc) ⟨h1, mem_inter.mpr ⟨hu_h12.1, hS6_tOf c h1t⟩⟩ (hvu ▸ hcf)
        · exact hforb_d2_hit u huD2 c (hvu ▸ hvnc) ⟨h2, mem_inter.mpr ⟨hu_h12.2, hS6_tOf c h2t⟩⟩ (hvu ▸ hcf)
    -- Therefore EVERY c_lo has load >= 2 (if load c_lo <= 1, pick c_hi with load 3 -> 3 <= 1 + 1 = 2, contra!)
    -- Since sum rem = 13, loads MUST be (3, 2, 2, 2, 2, 2), so ONLY ord 0 has load 3!
    have hsum_rem13 : ∑ v : Fin 13, rem v = 13 := by
      have hact4 : act.card = 4 := by omega
      have hAeq : A_last = act := eq_of_subset_of_card_le hA_sub (by rw [hA_card, hact4]; omega)
      have hsub : ∑ v : Fin 13, rem v = ∑ v ∈ act, rem v :=
        (sum_subset (subset_univ act) fun v _ hvn => by rw [hrem_def v, if_neg hvn]).symm
      rw [hsub, ← hact_part.1, sum_union hact_part.2.2, sum_union hact_part.2.1]
      have h0 : ∑ v ∈ D0, rem v = 0 := by rw [card_eq_zero.mp hD0_0, sum_empty]
      have h1 : ∑ v ∈ D1, rem v = 11 := by
        rw [← add_sum_erase D1 rem hsD1]
        have hrs : rem s = 3 := by rw [hrem_def s, if_pos hs_act, if_pos rfl, if_pos hs_A, hD1_d s hsD1]
        have hr : ∑ v ∈ D1.erase s, rem v = 8 := by
          calc _ = ∑ _v ∈ D1.erase s, 4 := sum_congr rfl fun v hv => by
                have hv1 := (mem_erase.mp hv).2; have hvs := (mem_erase.mp hv).1
                rw [hrem_def v, if_pos (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hv1)), if_neg hvs,
                    if_pos (hAeq.symm ▸ hact_part.1 ▸ mem_union_left _ (mem_union_right _ hv1)), hD1_d v hv1]
            _ = 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hsD1, hD1_3]
        omega
      have h2 : ∑ v ∈ D2, rem v = 2 := by
        rw [hu_eq, sum_singleton]
        have hus : u ≠ s := fun h => by have h1 := hD2_d u huD2; have h2 := hD1_d s hsD1; rw [h] at h1; omega
        rw [hrem_def u, if_pos (hact_part.1 ▸ mem_union_right _ huD2), if_neg hus,
          if_pos (hAeq.symm ▸ hact_part.1 ▸ mem_union_right _ huD2), hD2_d u huD2]
      omega
    have hload_sum : ∑ j : Fin 6, load j = 13 := (sum_load_eq_sum_need Sch rem hSch_c).trans hsum_rem13
    have hhi_eq1 : ∀ j : Fin 6, 1 ≤ j.1 → load (ord j) = 2 := by
      have hall_ge2 : ∀ i : Fin 6, 2 ≤ load i := by
        intro c_lo; by_contra hlt2; push Not at hlt2
        have hex3 : ∃ c_hi : Fin 6, load c_hi = 3 := by
          by_contra hno; push Not at hno
          have hle12 : ∑ j : Fin 6, load j ≤ 12 := by
            calc _ ≤ ∑ _j : Fin 6, 2 := sum_le_sum fun j _ => by have h3 := hload_le3 j; change load j ≤ 3 at h3; have := hno j; omega
              _ = 12 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
          omega
        obtain ⟨c_hi, hhi3⟩ := hex3
        obtain ⟨R, hhiR, hloR, _, hR_cut⟩ := hcut c_hi c_lo (by change load c_lo + 2 ≤ load c_hi; omega)
        have hsub : A_of c_hi ⊆ A_of c_lo ∪ (tOf c_lo ∩ act) := by
          intro v hv; have hvSch := (mem_filter.mp hv).2
          have hvact : v ∈ act := by
            by_contra hna; have h0 : (Sch v).card = 0 := by rw [hSch_c v, hrem_def v, if_neg hna]
            have := card_pos.mpr ⟨c_hi, hvSch⟩; omega
          rcases hR_cut c_hi hhiR v hvSch c_lo hloR with hS | hF
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hS⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hforb_act v hvact c_lo hF, hvact⟩)
        have hc := (card_le_card hsub).trans (card_union_le _ _)
        have h1 := ht_act_le1 (tOf c_lo) (htOf_Out c_lo)
        change load c_hi ≤ load c_lo + (tOf c_lo ∩ act).card at hc; omega
      intro j hj1
      have hge := hall_ge2 (ord j)
      by_contra hne2
      have hj3 : load (ord j) = 3 := by have h3 := hload_le3 (ord j); change load (ord j) ≤ 3 at h3; omega
      have h03 : load (ord 0) = 3 := by
        have h1 := hord_load 0 j (Fin.zero_le j); have h2 := hload_le3 (ord 0); change load (ord j) ≤ load (ord 0) at h1; change load (ord 0) ≤ 3 at h2; omega
      have hjne0 : ord j ≠ ord 0 := fun h => by have := congrArg Fin.val (ord.injective h); simp at this; omega
      have hsum_ge14 : 14 ≤ ∑ i : Fin 6, load i := by
        have hsp := sum_sdiff (subset_univ ({ord 0, ord j} : Finset (Fin 6))) (f := load)
        have h2 : ∑ i ∈ ({ord 0, ord j} : Finset (Fin 6)), load i = 6 := by rw [sum_pair hjne0.symm]; omega
        have hrest : 8 ≤ ∑ i ∈ Finset.univ \ ({ord 0, ord j} : Finset (Fin 6)), load i := by
          calc 8 = ∑ _i ∈ Finset.univ \ ({ord 0, ord j} : Finset (Fin 6)), 2 := by
                rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hjne0.symm]
            _ ≤ _ := sum_le_sum fun i _ => hall_ge2 i
        omega
      omega
    -- Low = A_of (ord t) = D1.erase s = {w1, w2}! Both w1, w2 have >= 3 colors in Sch \ {ord 0} with avail = 4!
    have hkey_t : key (ord t) = 2 := by
      rw [hkey_def (ord t)]
      have hns : s ∉ A_of (ord t) := fun hsA => by
        rcases (hLow_crit s (hLow_eq_At.symm ▸ hsA)).2 with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact (mem_erase.mp hm).1 rfl
        · exact (mem_sdiff.mp hm).2 hs_A
      have hD1_0 : ((A_of (ord t) ∩ D1).filter fun v => 5 ≤ avail v (ord t)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro v hv h5
        rcases (hLow_crit v (hLow_eq_At.symm ▸ (mem_inter.mp hv).1)).2 with ⟨_, h4, _⟩ | ⟨_, h3, _⟩ <;> omega
      have hD2_0' : ((A_of (ord t) ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v (ord t)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro v hv h4
        rcases (hLow_crit v (hLow_eq_At.symm ▸ (mem_inter.mp hv).1)).2 with ⟨hm, _⟩ | ⟨hm, _⟩
        · have := hD1_d v (mem_erase.mp hm).2; have := hD2_d v (mem_inter.mp (mem_inter.mp hv).2).1; omega
        · exact (mem_sdiff.mp hm).2 (mem_inter.mp (mem_inter.mp hv).2).2
      have hvo_0 : ¬ ((A_of (ord t) ∩ (D2 \ A_last)).filter fun v => avail v (ord t) = 3).Nonempty := fun ⟨v, hv⟩ => by
        have := card_pos.mpr ⟨v, (mem_inter.mp (mem_filter.mp hv).1).2⟩; rw [hH2] at hD2_nA_c; split_ifs at hD2_nA_c <;> omega
      have hvo4_0 : ((A_of (ord t) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord t)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro v hv _
        have := card_pos.mpr ⟨v, (mem_inter.mp hv).2⟩; rw [hH2] at hD2_nA_c; split_ifs at hD2_nA_c <;> omega
      change (if s ∈ A_of (ord t) ∧ d3 s ≠ 1 then 100 else 0) +
        10 * ((A_of (ord t) ∩ D1).filter fun v => 5 ≤ avail v (ord t)).card +
        4 * ((A_of (ord t) ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v (ord t)).card +
        (if ((A_of (ord t) ∩ (D2 \ A_last)).filter fun v => avail v (ord t) = 3).Nonempty then 0 else 2) +
        ((A_of (ord t) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord t)).card = 2
      rw [if_neg (fun h => hns h.1), hD1_0, hD2_0', if_neg hvo_0, hvo4_0]
    have hLow_eq_er : Low = D1.erase s := eq_of_subset_of_card_le
      (fun v hv => (hLow_crit v hv).2.resolve_right (fun ⟨hm, _⟩ => by
        have := card_pos.mpr ⟨v, hm⟩; rw [hH2] at hD2_nA_c; split_ifs at hD2_nA_c <;> omega) |>.1)
      (by rw [hD1_er_c, hD1_3, hLow_eq_At]; change 2 ≤ load (ord t); omega)
    -- Pick h4 ∈ {h1, h2} with d3 h4 = 4! Since h4 has 4 neighbors in Vout \ {h4} (size 5), at least one of D1.erase s is adjacent to h4!
    have hex_h4 : ∃ h4 ∈ H, d3 h4 = 4 := by
      have h1le := hd4 h1 hh1V; have h2le := hd4 h2 hh2V
      by_cases h14 : d3 h1 = 4; exact ⟨h1, hh1H, h14⟩; exact ⟨h2, hh2H, by omega⟩
    obtain ⟨h4, hh4H, hdh4⟩ := hex_h4
    have hh4V : h4 ∈ Vout := hH_sub_Vout hh4H
    have hex_w_adj : ∃ w ∈ D1.erase s, ∃ e ∈ Out, w ∈ e ∧ h4 ∈ e := by
      let Oh4 := Out.filter fun e => h4 ∈ e
      have hOh4 : Oh4.card = 4 := by rw [hd_Out_eq h4 hh4V, hdh4]
      by_contra hno; push Not at hno
      have hsub : Oh4.image (fun e => if he : e ∈ Oh4 then ((e ∩ Vout).erase h4).toList.headD h4 else h4) ⊆
          (Vout.erase h4) \ (D1.erase s) := by
        intro x hx; rcases mem_image.mp hx with ⟨e, he, rfl⟩
        simp only [dif_pos he]
        have heOut := (mem_filter.mp he).1; have hh4e := (mem_filter.mp he).2
        have h1 : ((e ∩ Vout).erase h4).card = 1 := by rw [card_erase_of_mem (mem_inter.mpr ⟨hh4e, hh4V⟩), ht_eq2 e heOut]
        obtain ⟨y, hy⟩ := card_eq_one.mp h1
        have hhead : ((e ∩ Vout).erase h4).toList.headD h4 = y := by rw [hy, toList_singleton]; rfl
        rw [hhead]
        have hyer : y ∈ (e ∩ Vout).erase h4 := hy.symm ▸ mem_singleton_self y
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hyer).1, (mem_inter.mp (mem_erase.mp hyer).2).2⟩,
          fun hyer' => hno y hyer' e heOut (mem_inter.mp (mem_erase.mp hyer).2).1 hh4e⟩
      have hinj : Set.InjOn (fun e => if he : e ∈ Oh4 then ((e ∩ Vout).erase h4).toList.headD h4 else h4) (Oh4 : Set (Finset (Fin 13))) := by
        intro e1 he1 e2 he2 heq
        have h1 : e1 ∈ Oh4 := he1; have h2 : e2 ∈ Oh4 := he2
        simp only [dif_pos h1, dif_pos h2] at heq
        have h1c : ((e1 ∩ Vout).erase h4).card = 1 := by rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp h1).2, hh4V⟩), ht_eq2 e1 (mem_filter.mp h1).1]
        have h2c : ((e2 ∩ Vout).erase h4).card = 1 := by rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp h2).2, hh4V⟩), ht_eq2 e2 (mem_filter.mp h2).1]
        obtain ⟨y1, hy1⟩ := card_eq_one.mp h1c; obtain ⟨y2, hy2⟩ := card_eq_one.mp h2c
        have hh1 : ((e1 ∩ Vout).erase h4).toList.headD h4 = y1 := by rw [hy1, toList_singleton]; rfl
        have hh2 : ((e2 ∩ Vout).erase h4).toList.headD h4 = y2 := by rw [hy2, toList_singleton]; rfl
        rw [hh1, hh2] at heq; subst heq
        have hy1er : y1 ∈ (e1 ∩ Vout).erase h4 := hy1.symm ▸ mem_singleton_self y1
        have hy2er : y1 ∈ (e2 ∩ Vout).erase h4 := hy2.symm ▸ mem_singleton_self y1
        by_contra hne
        have hsub2 : ({h4, y1} : Finset _) ⊆ e1 ∩ e2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hy1er).2).1, (mem_inter.mp (mem_erase.mp hy2er).2).1⟩))
        have := (card_le_card hsub2).trans (hlin_Out e1 (mem_filter.mp h1).1 e2 (mem_filter.mp h2).1 hne)
        rw [card_pair (mem_erase.mp hy1er).1.symm] at this; omega
      have hsub_er : D1.erase s ⊆ Vout.erase h4 := fun x hx =>
        mem_erase.mpr ⟨fun heq => by have := hD1_d x (mem_erase.mp hx).2; rw [heq] at this; omega, hD1_V x (mem_erase.mp hx).2⟩
      have hc := card_le_card hsub
      rw [card_image_of_injOn hinj, hOh4, card_sdiff_of_subset hsub_er, card_erase_of_mem hh4V, hVout_c, hD1_er_c, hD1_3] at hc; omega
    obtain ⟨w, hw_er, ew, hewOut, hwew, hh4ew⟩ := hex_w_adj
    have hwD1 : w ∈ D1 := (mem_erase.mp hw_er).2
    have hwLow : w ∈ Low := hLow_eq_er.symm ▸ hw_er
    have hw_info := (hLow_crit w hwLow).2.resolve_right fun ⟨hm, _⟩ => by
      have := card_pos.mpr ⟨w, hm⟩; rw [hH2] at hD2_nA_c; split_ifs at hD2_nA_c <;> omega
    have hrem_w4 : rem w = 4 := by
      rw [hrem_def w, if_pos (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hwD1)),
        if_neg (mem_erase.mp hw_er).1, if_pos (hD01_A w (hD1_V w hwD1) (by rw [hD1_d w hwD1])), hD1_d w hwD1]
    have hsub3 : (Sch w).erase (ord 0) ⊆ Finset.univ.filter fun c : Fin 6 => c ∉ forbid w ∧ avail w c = 4 := by
      intro c hc
      have hne0 : c ≠ ord 0 := (mem_erase.mp hc).1
      have hcS : c ∈ Sch w := (mem_erase.mp hc).2
      refine mem_filter.mpr ⟨mem_univ c, Finset.disjoint_left.mp (hSch_disj w) hcS, ?_⟩
      have hle_t : (ord.symm c).1 ≤ t.1 := hSch_sub_le w t (mem_filter.mp (mem_filter.mp hwLow).1).2 (by omega) c hcS
      have hge1 : 1 ≤ (ord.symm c).1 := by
        by_contra h0; have : ord.symm c = 0 := Fin.ext (by omega)
        exact hne0 (by rw [← this, Equiv.apply_symm_apply])
      have hld_eq : load (ord (ord.symm c)) = load (ord t) := by rw [hhi_eq1 (ord.symm c) hge1, hload_t_eq2]
      have hkey_le : key c ≤ 2 := by
        have h1 := hord_key (ord.symm c) t (Fin.le_def.mpr hle_t) hld_eq; simp [hkey_t] at h1; exact h1
      have hwnc : w ∉ tOf c := fun h => Finset.disjoint_left.mp (hSch_disj w) hcS (hmem_tOf_forb w (hD1_V w hwD1) c h)
      have hav_ge4 : 4 ≤ avail w c := by
        have := havail_ge w (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hwD1)) c hwnc
        rw [hD1_d w hwD1] at this; omega
      by_contra hne4
      have h10 : 10 ≤ key c := by
        rw [hkey_def c]
        have hpos : 1 ≤ ((A_of c ∩ D1).filter fun v => 5 ≤ avail v c).card :=
          card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ w, hcS⟩, hwD1⟩, by omega⟩⟩
        change 10 ≤ _ + 10 * ((A_of c ∩ D1).filter fun v => 5 ≤ avail v c).card + _ + _ + _; omega
      omega
    have hbd := (card_le_card hsub3).trans (hD1_av4_bound w hwD1 h4 hh4V (fun heq => by have := hD1_d w hwD1; rw [← heq] at this; omega) ⟨ew, hewOut, hwew, hh4ew⟩)
    have her_ge3 : 3 ≤ ((Sch w).erase (ord 0)).card := by
      have := card_erase_le (s := Sch w) (a := ord 0)
      by_cases hm : ord 0 ∈ Sch w
      · rw [card_erase_of_mem hm, hSch_c w, hrem_w4]
      · rw [erase_eq_of_notMem hm, hSch_c w, hrem_w4]; omega
    rw [hdh4] at hbd; omega
  · -- Case B3: (4, 1, 1, 2, 2, 2)! crit = {w1, v_out} = Low = A_of (ord t)!
    have hH_ge1 : 1 ≤ H.card := by omega
    obtain ⟨h, hh_eq⟩ := card_eq_one.mp hH1
    have hhH : h ∈ H := hh_eq ▸ mem_singleton_self h
    have hhV : h ∈ Vout := hH_sub_Vout hhH
    have hdh4 : d3 h = 4 := by
      have h1 := hd4 h hhV; have hsp : ∑ v ∈ H, d3 v = d3 h := by rw [hh_eq, sum_singleton]
      omega
    have hsum12 : ∑ v ∈ Vout, d3 v = 12 := by
      have hsp : ∑ v ∈ H, d3 v = d3 h := by rw [hh_eq, sum_singleton]
      omega
    have ht_eq2 := hall_eq2_of_sum12 hsum12
    have hw1_c1 : (D1.erase s).card = 1 := by omega
    obtain ⟨w1, hw1_eq⟩ := card_eq_one.mp hw1_c1
    have hw1_er : w1 ∈ D1.erase s := hw1_eq ▸ mem_singleton_self w1
    have hw1s : w1 ≠ s := (mem_erase.mp hw1_er).1
    have hw1D1 : w1 ∈ D1 := (mem_erase.mp hw1_er).2
    have hvo_c1 : (D2 \ A_last).card = 1 := by simp [hH1] at hD2_nA_c; exact hD2_nA_c
    obtain ⟨v_out, hvo_eq⟩ := card_eq_one.mp hvo_c1
    have hvo_sd : v_out ∈ D2 \ A_last := hvo_eq ▸ mem_singleton_self v_out
    have hvoD2 : v_out ∈ D2 := (mem_sdiff.mp hvo_sd).1
    have hvo_nA : v_out ∉ A_last := (mem_sdiff.mp hvo_sd).2
    have hcrit_eq : crit = {w1, v_out} := by dsimp only [crit]; rw [hw1_eq, hvo_eq]; ext x; simp
    have hw1_vo : w1 ≠ v_out := fun heq => by have h1 := hD1_d w1 hw1D1; have h2 := hD2_d v_out hvoD2; rw [heq] at h1; omega
    have hLow_eq_crit : Low = {w1, v_out} := eq_of_subset_of_card_le
      (fun v hv => hcrit_eq ▸ (hLow_crit v hv).1) (by rw [card_pair hw1_vo, hLow_eq_At]; change 2 ≤ load (ord t); omega)
    have hAt_eq : A_of (ord t) = {w1, v_out} := hLow_eq_At.symm.trans hLow_eq_crit
    have hw1_info := (hLow_crit w1 (hLow_eq_crit ▸ mem_insert_self _ _)).2.resolve_right fun ⟨hm, _⟩ => hw1_vo (mem_singleton.mp (hvo_eq ▸ hm))
    have hvo_info := (hLow_crit v_out (hLow_eq_crit ▸ mem_insert_of_mem (mem_singleton_self _))).2.resolve_left fun ⟨hm, _⟩ => hw1_vo.symm (mem_singleton.mp (hw1_eq ▸ hm))
    -- By hs_nonadj, w1 is adjacent to h!
    obtain ⟨ew1, hew1Out, hhew1, hw1ew1⟩ := hs_nonadj hH1 hD0_0 hD1_2 h hhH w1 hw1D1 hw1s
    -- Therefore key (ord t) = 0!
    have hkey_t0 : key (ord t) = 0 := by
      rw [hkey_def (ord t)]
      have hns : s ∉ A_of (ord t) := fun hsA => by
        rw [hAt_eq] at hsA; rcases mem_insert.mp hsA with h1 | h2
        · exact hw1s.symm h1
        · exact hvo_nA (mem_singleton.mp h2 ▸ hs_A)
      have hD1_0 : ((A_of (ord t) ∩ D1).filter fun v => 5 ≤ avail v (ord t)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro v hv h5
        have hvAt := (mem_inter.mp hv).1; rw [hAt_eq] at hvAt
        rcases mem_insert.mp hvAt with rfl | h2
        · omega
        · rw [mem_singleton.mp h2] at hv; have := hD1_d v_out (mem_inter.mp hv).2; have := hD2_d v_out hvoD2; omega
      have hD2A_0 : ((A_of (ord t) ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v (ord t)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro v hv _
        have hvAt := (mem_inter.mp hv).1; rw [hAt_eq] at hvAt
        rcases mem_insert.mp hvAt with h1' | h2
        · have h1 := hD1_d w1 hw1D1; have h2' := hD2_d w1 (h1' ▸ (mem_inter.mp (mem_inter.mp hv).2).1); omega
        · rw [mem_singleton.mp h2] at hv; exact hvo_nA (mem_inter.mp (mem_inter.mp hv).2).2
      have hvo_pos : ((A_of (ord t) ∩ (D2 \ A_last)).filter fun v => avail v (ord t) = 3).Nonempty :=
        ⟨v_out, mem_filter.mpr ⟨mem_inter.mpr ⟨hAt_eq ▸ mem_insert_of_mem (mem_singleton_self _), hvo_sd⟩, hvo_info.2.1⟩⟩
      have hvo4_0 : ((A_of (ord t) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord t)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro v hv h4
        have hv' : v = v_out := mem_singleton.mp (hvo_eq ▸ (mem_inter.mp hv).2); subst hv'; omega
      change (if s ∈ A_of (ord t) ∧ d3 s ≠ 1 then 100 else 0) +
        10 * ((A_of (ord t) ∩ D1).filter fun v => 5 ≤ avail v (ord t)).card +
        4 * ((A_of (ord t) ∩ (D2 ∩ A_last)).filter fun v => 4 ≤ avail v (ord t)).card +
        (if ((A_of (ord t) ∩ (D2 \ A_last)).filter fun v => avail v (ord t) = 3).Nonempty then 0 else 2) +
        ((A_of (ord t) ∩ (D2 \ A_last)).filter fun v => 4 ≤ avail v (ord t)).card = 0
      rw [if_neg (fun h => hns h.1), hD1_0, hD2A_0, if_pos hvo_pos, hvo4_0]
    -- Every t' < t with load (ord t') = 2 has key (ord t') = 0 -> v_out ∈ A_of (ord t') AND (w1 ∈ A_of (ord t') -> h ∉ tOf (ord t'))!
    -- Since Out has ONLY 2 non-h edges, and v_out is in at least 1 non-h edge (d3 v_out = 2 and <= 1 edge with h),
    -- ord t is the UNIQUE color c ∈ Sch w1 ∩ Sch v_out with h ∉ tOf c!
    -- Therefore NO t' < t with load (ord t') = 2 can have w1 ∈ A_of (ord t')!
    have hno_lo2_w1 : ∀ t' : Fin 6, t'.1 < t.1 → load (ord t') = 2 → w1 ∉ A_of (ord t') := by
      intro t' ht'lt hld2 hw1t'
      have hkt'0 : key (ord t') = 0 := by
        have := hord_key t' t (Fin.le_def.mpr (Nat.le_of_lt ht'lt)) (by change load (ord t') = load (ord t); rw [hld2, hload_t_eq2]); omega
      -- From key (ord t') = 0: v_out ∈ A_of (ord t') and avail w1 (ord t') < 5 -> h ∉ tOf (ord t')!
      have hvo_t' : v_out ∈ A_of (ord t') := by
        by_contra hnv
        have h2le : 2 ≤ key (ord t') := by
          rw [hkey_def (ord t')]
          have hno : ¬ ((A_of (ord t') ∩ (D2 \ A_last)).filter fun v => avail v (ord t') = 3).Nonempty := fun ⟨v, hv⟩ =>
            hnv ((mem_singleton.mp (hvo_eq ▸ (mem_inter.mp (mem_filter.mp hv).1).2)) ▸ (mem_inter.mp (mem_filter.mp hv).1).1)
          change 2 ≤ _ + _ + _ + (if ((A_of (ord t') ∩ (D2 \ A_last)).filter fun v => avail v (ord t') = 3).Nonempty then 0 else 2) + _
          rw [if_neg hno]; omega
        omega
      have hh_nt' : h ∉ tOf (ord t') := fun hht' => by
        have hw1nc : w1 ∉ tOf (ord t') := fun h' =>
          Finset.disjoint_left.mp (hSch_disj w1) (mem_filter.mp hw1t').2 (hmem_tOf_forb w1 (hD1_V w1 hw1D1) (ord t') h')
        have hhw1 : h ≠ w1 := fun heq => by have := hD1_d w1 hw1D1; rw [← heq] at this; omega
        have hhN : h ∈ N3 w1 := (hN3_mem w1 (hD1_V w1 hw1D1) h).mpr ⟨hhw1, ew1, hew1Out, hw1ew1, hhew1⟩
        have hav := havail_ge w1 (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hw1D1)) (ord t') hw1nc
        have hpos : 1 ≤ (N3 w1 ∩ S6 (ord t')).card := card_pos.mpr ⟨h, mem_inter.mpr ⟨hhN, hS6_tOf (ord t') hht'⟩⟩
        rw [hD1_d w1 hw1D1] at hav
        have h10 : 10 ≤ key (ord t') := by
          rw [hkey_def (ord t')]
          have hp : 1 ≤ ((A_of (ord t') ∩ D1).filter fun v => 5 ≤ avail v (ord t')).card :=
            card_pos.mpr ⟨w1, mem_filter.mpr ⟨mem_inter.mpr ⟨hw1t', hw1D1⟩, by omega⟩⟩
          change 10 ≤ _ + 10 * ((A_of (ord t') ∩ D1).filter fun v => 5 ≤ avail v (ord t')).card + _ + _ + _; omega
        omega
      have hh_nt : h ∉ tOf (ord t) := fun hht => by
        have hw1nc : w1 ∉ tOf (ord t) := fun h' =>
          Finset.disjoint_left.mp (hSch_disj w1) (mem_filter.mp (show w1 ∈ A_of (ord t) from hAt_eq.symm ▸ mem_insert_self _ _)).2 (hmem_tOf_forb w1 (hD1_V w1 hw1D1) (ord t) h')
        have hhw1 : h ≠ w1 := fun heq => by have := hD1_d w1 hw1D1; rw [← heq] at this; omega
        have hhN : h ∈ N3 w1 := (hN3_mem w1 (hD1_V w1 hw1D1) h).mpr ⟨hhw1, ew1, hew1Out, hw1ew1, hhew1⟩
        have hav := havail_ge w1 (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hw1D1)) (ord t) hw1nc
        have hpos : 1 ≤ (N3 w1 ∩ S6 (ord t)).card := card_pos.mpr ⟨h, mem_inter.mpr ⟨hhN, hS6_tOf (ord t) hht⟩⟩
        rw [hD1_d w1 hw1D1] at hav; omega
      -- Now {tOf (ord t'), tOf (ord t)} are 2 distinct edges in Out \ Oh (size 2!), so EVERY non-h edge avoids v_out -> d3 v_out <= 1, contra!
      let On := Out.filter fun e => h ∉ e
      have hOn2 : On.card = 2 := by
        have hsp := card_filter_add_card_filter_not (s := Out) (fun e => h ∈ e)
        change (Out.filter fun e => h ∈ e).card + On.card = Out.card at hsp
        rw [hd_Out_eq h hhV, hdh4, hOut6] at hsp; omega
      have hne : tOf (ord t') ≠ tOf (ord t) := fun heq => by
        have := ord.injective (htOf_inj heq); rw [this] at ht'lt; omega
      have hOn_eq : On = {tOf (ord t'), tOf (ord t)} := (eq_of_subset_of_card_le
        (insert_subset (mem_filter.mpr ⟨htOf_Out (ord t'), hh_nt'⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨htOf_Out (ord t), hh_nt⟩)))
        (by rw [card_pair hne, hOn2])).symm
      have hvo_nt' : v_out ∉ tOf (ord t') := fun h' =>
        Finset.disjoint_left.mp (hSch_disj v_out) (mem_filter.mp hvo_t').2 (hmem_tOf_forb v_out (hD2_V v_out hvoD2) (ord t') h')
      have hvo_nt : v_out ∉ tOf (ord t) := fun h' =>
        Finset.disjoint_left.mp (hSch_disj v_out) (mem_filter.mp (show v_out ∈ A_of (ord t) from hAt_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
          (hmem_tOf_forb v_out (hD2_V v_out hvoD2) (ord t) h')
      -- Every edge of v_out MUST contain h -> at most 1 edge by hlin_Out, contradicting d3 v_out = 2!
      have hvo_sub_h : (Out.filter fun e => v_out ∈ e).card ≤ 1 := card_le_one.mpr fun e1 he1 e2 he2 => by
        have hhe1 : h ∈ e1 := by
          by_contra hnh; have hm : e1 ∈ On := mem_filter.mpr ⟨(mem_filter.mp he1).1, hnh⟩
          rw [hOn_eq] at hm; rcases mem_insert.mp hm with rfl | h2; exact hvo_nt' (mem_filter.mp he1).2
          rw [mem_singleton.mp h2] at he1; exact hvo_nt (mem_filter.mp he1).2
        have hhe2 : h ∈ e2 := by
          by_contra hnh; have hm : e2 ∈ On := mem_filter.mpr ⟨(mem_filter.mp he2).1, hnh⟩
          rw [hOn_eq] at hm; rcases mem_insert.mp hm with rfl | h2; exact hvo_nt' (mem_filter.mp he2).2
          rw [mem_singleton.mp h2] at he2; exact hvo_nt (mem_filter.mp he2).2
        have hhvo : h ≠ v_out := fun heq => by have := hD2_d v_out hvoD2; rw [← heq] at this; omega
        by_contra hne'
        have hsub2 : ({h, v_out} : Finset _) ⊆ e1 ∩ e2 :=
          insert_subset (mem_inter.mpr ⟨hhe1, hhe2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp he1).2, (mem_filter.mp he2).2⟩))
        have := (card_le_card hsub2).trans (hlin_Out e1 (mem_filter.mp he1).1 e2 (mem_filter.mp he2).1 hne')
        rw [card_pair hhvo] at this; omega
      rw [hd_Out_eq v_out (hD2_V v_out hvoD2), hD2_d v_out hvoD2] at hvo_sub_h; omega
    -- Therefore ALL 3 past colors of w1 MUST have load = 3 -> ord 0, ord 1, ord 2 all have load 3 and contain w1!
    have hhi3_w1 : ∀ j : Fin 6, j.1 < 3 → load (ord j) = 3 ∧ w1 ∈ A_of (ord j) := by
      have hsub_hi : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ ord t' ∈ Sch w1) ⊆
          Finset.univ.filter fun t' : Fin 6 => load (ord t') = 3 := fun t' ht' => by
        refine mem_filter.mpr ⟨mem_univ t', ?_⟩
        have h1 := hord_load t' t (Fin.le_def.mpr (Nat.le_of_lt (mem_filter.mp ht').2.1))
        have h2 := hload_le3 (ord t'); change load (ord t) ≤ load (ord t') at h1; change load (ord t') ≤ 3 at h2
        have hne2 : load (ord t') ≠ 2 := fun h2' => hno_lo2_w1 t' (mem_filter.mp ht').2.1 h2' (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩)
        omega
      have h3le : 3 ≤ (Finset.univ.filter fun t' : Fin 6 => load (ord t') = 3).card :=
        (by rw [← hw1_info.2.2] : 3 ≤ past w1 t).trans (card_le_card hsub_hi)
      have hhi_eq3 : (Finset.univ.filter fun t' : Fin 6 => load (ord t') = 3).card = 3 := by
        have himg : (Finset.univ.filter fun t' : Fin 6 => load (ord t') = 3).image ord = Finset.univ.filter fun c => load c = 3 := by
          ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨t', ht', heq⟩ => heq ▸ ht', fun hc => ⟨ord.symm c, by simpa using hc, by simp⟩⟩
        have hle := hhi_le3; rw [← himg, card_image_of_injective _ ord.injective] at hle; omega
      have heq_p : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ ord t' ∈ Sch w1) =
          Finset.univ.filter fun t' : Fin 6 => load (ord t') = 3 :=
        eq_of_subset_of_card_le hsub_hi (by rw [hhi_eq3]; exact le_of_eq hw1_info.2.2.symm)
      have hhi_012 : (Finset.univ.filter fun t' : Fin 6 => load (ord t') = 3) = {0, 1, 2} := by
        have hsub : (Finset.univ.filter fun t' : Fin 6 => load (ord t') = 3) ⊆ {0, 1, 2} := fun t' ht' => by
          have hlt3 : t'.1 < 3 := by
            by_contra hge3; push Not at hge3
            have h3_3 : load (ord 3) = 3 := by
              have h1 := hord_load 3 t' (Fin.le_def.mpr hge3); have h2 := hload_le3 (ord 3)
              have h3 := (mem_filter.mp ht').2; change load (ord t') ≤ load (ord 3) at h1; change load (ord 3) ≤ 3 at h2; omega
            have h0123 : ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ Finset.univ.filter fun j => load (ord j) = 3 := by
              intro j hj; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              have hj3 : j ≤ 3 := by simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl | rfl | rfl <;> decide
              have h1 := hord_load j 3 hj3; have h2 := hload_le3 (ord j); change load (ord 3) ≤ load (ord j) at h1; change load (ord j) ≤ 3 at h2; omega
            have := card_le_card h0123; rw [hhi_eq3] at this; simp at this
          fin_cases t' <;> simp at hlt3 ⊢
        exact eq_of_subset_of_card_le hsub (by rw [hhi_eq3]; decide)
      intro j hj3
      have hjm : j ∈ ({0, 1, 2} : Finset (Fin 6)) := by fin_cases j <;> simp at hj3 ⊢
      have hjhi : j ∈ Finset.univ.filter fun t' : Fin 6 => load (ord t') = 3 := hhi_012.symm ▸ hjm
      exact ⟨(mem_filter.mp hjhi).2, mem_filter.mpr ⟨mem_univ w1, (mem_filter.mp (heq_p.symm ▸ hjhi)).2.2⟩⟩
    -- Since sum rem = 14 and hi = {0, 1, 2} (load 3), load (ord 5) = 1!
    have hsum_rem14 : ∑ v : Fin 13, rem v = 14 := by
      have hact5 : act.card = 5 := by omega
      have hA4 : A_last.card = 4 := by rw [hA_card, hact5]; decide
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
      have hA1 : (∑ v ∈ act, if v ∈ A_last then 1 else 0) = 4 := by
        rw [← card_filter]; have : act.filter (fun v => v ∈ A_last) = A_last := by
          ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hA_sub h
        rw [this, hA4]
      have h72 : ∑ v ∈ act, (7 - 2 * d3 v) = 19 := by
        rw [← hact_part.1, sum_union hact_part.2.2, sum_union hact_part.2.1, card_eq_zero.mp hD0_0, sum_empty]
        have h1 : ∑ v ∈ D1, (7 - 2 * d3 v) = 10 := by
          calc _ = ∑ _v ∈ D1, 5 := sum_congr rfl fun v hv => by rw [hD1_d v hv]
            _ = 10 := by rw [sum_const, smul_eq_mul, hD1_2]
        have h2 : ∑ v ∈ D2, (7 - 2 * d3 v) = 9 := by
          calc _ = ∑ _v ∈ D2, 3 := sum_congr rfl fun v hv => by rw [hD2_d v hv]
            _ = 9 := by rw [sum_const, smul_eq_mul, hD2_3]
        omega
      omega
    have hload5_le1 : load (ord 5) ≤ 1 := by
      have htot : ∑ j : Fin 6, load (ord j) = 14 := by
        have h1 := Equiv.sum_comp ord load; rw [h1]; exact (sum_load_eq_sum_need Sch rem hSch_c).trans hsum_rem14
      have h0 : load (ord 0) = 3 := (hhi3_w1 0 (by decide)).1
      have h1 : load (ord 1) = 3 := (hhi3_w1 1 (by decide)).1
      have h2 : load (ord 2) = 3 := (hhi3_w1 2 (by decide)).1
      have h3le2 : load (ord 3) ≤ 2 := by
        by_contra hgt; push Not at hgt
        have h3_3 : load (ord 3) = 3 := by have h3 := hload_le3 (ord 3); change load (ord 3) ≤ 3 at h3; omega
        have hsub : ({0, 1, 2, 3} : Finset (Fin 6)).image ord ⊆ Finset.univ.filter fun i => load i = 3 := by
          intro c hc; rcases mem_image.mp hc with ⟨j, hj, rfl⟩
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl | rfl | rfl <;> omega
        have := card_le_card hsub; rw [card_image_of_injective _ ord.injective] at this; simp at this; omega
      have h4le2 : load (ord 4) ≤ 2 := (hord_load 3 4 (by decide)).trans h3le2
      change load (ord 4) ≤ 2 at h4le2
      have h43 : load (ord 4) ≤ load (ord 3) := hord_load 3 4 (by decide)
      have h54 : load (ord 5) ≤ load (ord 4) := hord_load 4 5 (by decide)
      rw [Fin.sum_univ_six] at htot; omega
    -- Also t < 5 (since load (ord t) = 2 > 1 >= load (ord 5))!
    have ht_lt5 : t.1 < 5 := by
      by_contra hge5; have ht5 : t = 5 := Fin.ext (by omega); rw [ht5] at hload_t_eq2; omega
    -- Neither w1 nor v_out is in A_of (ord 5) (since ALL of Sch w1 and Sch v_out have index <= t < 5)!
    have hrem_w1 : rem w1 = 4 := by
      rw [hrem_def w1, if_pos (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hw1D1)),
        if_neg hw1s, if_pos (hD01_A w1 (hD1_V w1 hw1D1) (by rw [hD1_d w1 hw1D1])), hD1_d w1 hw1D1]
    have hrem_vo : rem v_out = 3 := by
      have hvos : v_out ≠ s := fun h => hvo_nA (h ▸ hs_A)
      rw [hrem_def v_out, if_pos (hact_part.1 ▸ mem_union_right _ hvoD2), if_neg hvos, if_neg hvo_nA, hD2_d v_out hvoD2]
    have hw1_n5 : ord 5 ∉ Sch w1 := fun h5 => by
      have := hSch_sub_le w1 t (mem_filter.mp (show w1 ∈ A_of (ord t) from hAt_eq.symm ▸ mem_insert_self _ _)).2 (by omega) (ord 5) h5
      simp at this; omega
    have hvo_n5 : ord 5 ∉ Sch v_out := fun h5 => by
      have := hSch_sub_le v_out t (mem_filter.mp (show v_out ∈ A_of (ord t) from hAt_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2 (by omega) (ord 5) h5
      simp at this; omega
    -- Apply hcut on (ord 0, ord 5) -> ord 5 ∈ forbid w1 -> tOf (ord 5) = ew1 (so h ∈ tOf (ord 5))!
    have h5_forb_w1 : ord 5 ∈ forbid w1 := by
      obtain ⟨R, h0R, h5R, _, hR_cut⟩ := hcut (ord 0) (ord 5) (by have := (hhi3_w1 0 (by decide)).1; change load (ord 5) + 2 ≤ load (ord 0); omega)
      exact (hR_cut (ord 0) h0R w1 (mem_filter.mp (hhi3_w1 0 (by decide)).2).2 (ord 5) h5R).resolve_left hw1_n5
    have h5_eq_ew1 : tOf (ord 5) = ew1 := by
      have h1 : (Out.filter fun e => w1 ∈ e).card = 1 := by rw [hd_Out_eq w1 (hD1_V w1 hw1D1), hD1_d w1 hw1D1]
      have hw1_in5 : w1 ∈ tOf (ord 5) := by
        by_contra hnw
        obtain ⟨iw1, _, hiw1⟩ := mem_image.mp (himg_tOf.symm ▸ hew1Out)
        have hiw1_f := hmem_tOf_forb w1 (hD1_V w1 hw1D1) iw1 (hiw1 ▸ hw1ew1)
        have hne : ord 5 ≠ iw1 := fun h => hnw (h ▸ hiw1 ▸ hw1ew1)
        have := card_le_card (insert_subset h5_forb_w1 (singleton_subset_iff.mpr hiw1_f))
        rw [card_pair hne, hforb_d1 w1 hw1D1] at this; omega
      exact card_le_one.mp (le_of_eq h1) (tOf (ord 5)) (mem_filter.mpr ⟨htOf_Out (ord 5), hw1_in5⟩) ew1 (mem_filter.mpr ⟨hew1Out, hw1ew1⟩)
    -- Also v_out MUST appear in at least 1 of {ord 0, ord 1, ord 2} (since rem v_out = 3, ord 5 ∉ Sch v_out, and |{ord 3, ord 4}| = 2)!
    have hvo_hi : ∃ j : Fin 6, j.1 < 3 ∧ ord j ∈ Sch v_out := by
      by_contra hno; push Not at hno
      have hsub : Sch v_out ⊆ {ord 3, ord 4} := fun c hc => by
        have hle := hSch_sub_le v_out t (mem_filter.mp (show v_out ∈ A_of (ord t) from hAt_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2 (by omega) c hc
        have hge3 : 3 ≤ (ord.symm c).1 := by
          by_contra hlt3; exact hno (ord.symm c) (by omega) (by simpa using hc)
        have : ord.symm c = 3 ∨ ord.symm c = 4 := by
          have : (ord.symm c).1 = 3 ∨ (ord.symm c).1 = 4 := by omega
          rcases this with h3 | h4; exact Or.inl (Fin.ext h3); exact Or.inr (Fin.ext h4)
        rcases this with h3 | h4
        · rw [← Equiv.apply_symm_apply ord c, h3]; exact mem_insert_self _ _
        · rw [← Equiv.apply_symm_apply ord c, h4]; exact mem_insert_of_mem (mem_singleton_self _)
      have := card_le_card hsub; rw [hSch_c v_out, hrem_vo, card_pair (fun h => by have := congrArg Fin.val (ord.injective h); simp at this)] at this; omega
    obtain ⟨jv, hjv3, hjv_vo⟩ := hvo_hi
    -- Apply hcut on (ord jv, ord 5) -> ord 5 ∈ forbid v_out!
    have h5_forb_vo : ord 5 ∈ forbid v_out := by
      obtain ⟨R, hjR, h5R, _, hR_cut⟩ := hcut (ord jv) (ord 5) (by have := (hhi3_w1 jv hjv3).1; change load (ord 5) + 2 ≤ load (ord jv); omega)
      exact (hR_cut (ord jv) hjR v_out hjv_vo (ord 5) h5R).resolve_left hvo_n5
    -- Since tOf (ord 5) = ew1 and ew1 ∩ Vout = {h, w1}, v_out ∉ ew1 and h ∈ ew1 -> v_out is NOT adjacent to h!
    have hvo_n5_edge : v_out ∉ tOf (ord 5) := fun hmem => by
      have hew1_V : ew1 ∩ Vout = {h, w1} := (eq_of_subset_of_card_le
        (insert_subset (mem_inter.mpr ⟨hhew1, hhV⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw1ew1, hD1_V w1 hw1D1⟩)))
        (by rw [card_pair (fun heq => by have := hD1_d w1 hw1D1; rw [← heq] at this; omega), ht_eq2 ew1 hew1Out])).symm
      have hm : v_out ∈ ({h, w1} : Finset _) := hew1_V ▸ mem_inter.mpr ⟨h5_eq_ew1 ▸ hmem, hD2_V v_out hvoD2⟩
      rcases mem_insert.mp hm with h1 | h2
      · have := hD2_d v_out hvoD2; rw [h1] at this; omega
      · exact hw1_vo (mem_singleton.mp h2).symm
    have hvo_not_adj_h : ∀ e ∈ Out, v_out ∈ e → h ∉ e := fun e he hvoe hhe =>
      hforb_d2_hit v_out hvoD2 (ord 5) hvo_n5_edge
        ⟨h, mem_inter.mpr ⟨(hN3_mem v_out (hD2_V v_out hvoD2) h).mpr
          ⟨fun heq => by have := hD2_d v_out hvoD2; rw [← heq] at this; omega, e, he, hvoe, hhe⟩,
          hS6_tOf (ord 5) (h5_eq_ew1.symm ▸ hhew1)⟩⟩ h5_forb_vo
    -- Therefore ALL 2 edges of v_out lie in On = Out \ Oh (size 2!), so v_out ∈ e for EVERY non-h edge e!
    -- In particular, v_out ∈ tOf (ord t) (since h ∉ tOf (ord t)), contradicting ord t ∈ Sch v_out!
    let On := Out.filter fun e => h ∉ e
    have hOn2 : On.card = 2 := by
      have hsp := card_filter_add_card_filter_not (s := Out) (fun e => h ∈ e)
      change (Out.filter fun e => h ∈ e).card + On.card = Out.card at hsp
      rw [hd_Out_eq h hhV, hdh4, hOut6] at hsp; omega
    have hvo_On_eq : Out.filter (fun e => v_out ∈ e) = On := eq_of_subset_of_card_le
      (fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1, hvo_not_adj_h e (mem_filter.mp he).1 (mem_filter.mp he).2⟩)
      (by rw [hd_Out_eq v_out (hD2_V v_out hvoD2), hD2_d v_out hvoD2, hOn2])
    have hh_nt : h ∉ tOf (ord t) := fun hht => by
      have hw1nc : w1 ∉ tOf (ord t) := fun h' =>
        Finset.disjoint_left.mp (hSch_disj w1) (mem_filter.mp (show w1 ∈ A_of (ord t) from hAt_eq.symm ▸ mem_insert_self _ _)).2 (hmem_tOf_forb w1 (hD1_V w1 hw1D1) (ord t) h')
      have hhw1 : h ≠ w1 := fun heq => by have := hD1_d w1 hw1D1; rw [← heq] at this; omega
      have hhN : h ∈ N3 w1 := (hN3_mem w1 (hD1_V w1 hw1D1) h).mpr ⟨hhw1, ew1, hew1Out, hw1ew1, hhew1⟩
      have hav := havail_ge w1 (hact_part.1 ▸ mem_union_left _ (mem_union_right _ hw1D1)) (ord t) hw1nc
      have hpos : 1 ≤ (N3 w1 ∩ S6 (ord t)).card := card_pos.mpr ⟨h, mem_inter.mpr ⟨hhN, hS6_tOf (ord t) hht⟩⟩
      rw [hD1_d w1 hw1D1] at hav; omega
    have hvo_in_t : v_out ∈ tOf (ord t) :=
      (mem_filter.mp (show tOf (ord t) ∈ Out.filter (fun e => v_out ∈ e) from hvo_On_eq.symm ▸ mem_filter.mpr ⟨htOf_Out (ord t), hh_nt⟩)).2
    exact Finset.disjoint_left.mp (hSch_disj v_out) (mem_filter.mp (show v_out ∈ A_of (ord t) from hAt_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
      (hmem_tOf_forb v_out (hD2_V v_out hvoD2) (ord t) hvo_in_t)



end E19H23Fano

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Finset E19BatchAEngine E19H1Infra E19H1Closers1 E19H23Fano
open scoped Classical

/-- H1: Fano K7 with |Out| = 6, d3 <= 4, |D0| <= 1, and |H| = 1. -/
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
  (L3 \ K7).card = 6 →
  (∀ v ∈ Finset.univ \ K7.biUnion id, (L3.filter fun b => v ∈ b).card ≤ 4) →
  ((Finset.univ \ K7.biUnion id).filter fun v => 3 ≤ (L3.filter fun b => v ∈ b).card).card = 1 →
  ((Finset.univ \ K7.biUnion id).filter fun v => (L3.filter fun b => v ∈ b).card = 0).card ≤ 1 →
  False

/-- H2: Fano K7 with |Out| = 6, d3 <= 4, |D0| <= 1, and |H| >= 2. -/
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
  2 ≤ ((Finset.univ \ K7.biUnion id).filter fun v => 3 ≤ (L3.filter fun b => v ∈ b).card).card →
  ((Finset.univ \ K7.biUnion id).filter fun v => (L3.filter fun b => v ∈ b).card = 0).card ≤ 1 →
  False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 L L3 hsize hlin hcov hb3 hMcore hge12 hle13 hd5 K7 hK7_sub hK7_card hK7_cliq hOut6 hd4 hH_pos hn0_le1
  have hH_ge1 : 1 ≤ ((Finset.univ \ K7.biUnion id).filter fun v =>
      3 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card).card := card_pos.mpr hH_pos
  by_cases hH1 : ((Finset.univ \ K7.biUnion id).filter fun v =>
      3 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card).card = 1
  · exact h1 L hsize hlin hcov hb3 hMcore hge12 hle13 hd5 K7 hK7_sub hK7_card hK7_cliq hOut6 hd4 hH1 hn0_le1
  · exact h2 L hsize hlin hcov hb3 hMcore hge12 hle13 hd5 K7 hK7_sub hK7_card hK7_cliq hOut6 hd4 (by omega) hn0_le1

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
