import OMAReductions.R_opg_star_chromatic_index_of_cubic_graphs_R3
import Mathlib

theorem OMA.solution : OMA.R_opg_star_chromatic_index_of_cubic_graphs_R3.H1 := by
  intro X _ A hsym hirrefl hdeg good hind s
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hsplit : ∃ (l r : Finset X) (q : X), l ⊂ s ∧ r ⊂ s ∧ l ∪ r = s ∧
        l ∩ r = {q} ∧ (∀ a ∈ s, ∀ b ∈ s, A a b → (a ∈ l ∧ b ∈ l) ∨ (a ∈ r ∧ b ∈ r))
    · rcases hsplit with ⟨l, r, q, hls, hrs, hlur, hlir, hedge⟩
      have hl_lt : l.card < n := hn ▸ Finset.card_lt_card hls
      have hr_lt : r.card < n := hn ▸ Finset.card_lt_card hrs
      obtain ⟨cl, hcl_prop, hcl_star⟩ := ih l.card hl_lt l rfl
      obtain ⟨cr, hcr_prop, hcr_star⟩ := ih r.card hr_lt r rfl
      have hqlr : q ∈ l ∧ q ∈ r := by
        have hq : q ∈ l ∩ r := by rw [hlir]; exact Finset.mem_singleton_self q
        exact Finset.mem_inter.mp hq
      have hql : q ∈ l := hqlr.1
      have hqr : q ∈ r := hqlr.2
      obtain ⟨t, ht_card, ht_mem⟩ := hdeg q
      let Nl : Finset X := l.filter (fun x => A q x)
      let Nr : Finset X := r.filter (fun x => A q x)
      have hdisjN : Disjoint Nl Nr := by
        rw [Finset.disjoint_left]
        intro x hxl hxr
        have hxl' := Finset.mem_filter.mp hxl
        have hxr' := Finset.mem_filter.mp hxr
        have hx : x ∈ l ∩ r := Finset.mem_inter.mpr ⟨hxl'.1, hxr'.1⟩
        rw [hlir, Finset.mem_singleton] at hx
        exact hirrefl q (hx ▸ hxl'.2)
      have hsubt : Nl ∪ Nr ⊆ t := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxl | hxr
        · exact ht_mem x (Finset.mem_filter.mp hxl).2
        · exact ht_mem x (Finset.mem_filter.mp hxr).2
      have hNcard : Nl.card + Nr.card ≤ 5 := by
        calc
          Nl.card + Nr.card = (Nl ∪ Nr).card := (Finset.card_union_of_disjoint hdisjN).symm
          _ ≤ t.card := Finset.card_le_card hsubt
          _ ≤ 5 := ht_card
      let Pl : Finset (Fin 6) := Nl.image cl
      let Pr : Finset (Fin 6) := Nr.image cr
      have hclq_not : cl q ∉ Pl := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, hx, hcx⟩
        have hx' := Finset.mem_filter.mp hx
        exact hcl_prop q hql x hx'.1 hx'.2 hcx.symm
      have hcrq_not : cr q ∉ Pr := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, hx, hcx⟩
        have hx' := Finset.mem_filter.mp hx
        exact hcr_prop q hqr x hx'.1 hx'.2 hcx.symm
      have hPl_sub : Pl ⊆ (Finset.univ : Finset (Fin 6)).erase (cl q) := by
        intro y hy
        exact Finset.mem_erase.mpr ⟨fun h => hclq_not (h ▸ hy), Finset.mem_univ y⟩
      let Avail : Finset (Fin 6) := ((Finset.univ : Finset (Fin 6)).erase (cl q)) \ Pl
      have hcard_erase_l : ((Finset.univ : Finset (Fin 6)).erase (cl q)).card = 5 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hcard_erase_r : ((Finset.univ : Finset (Fin 6)).erase (cr q)).card = 5 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hPr_le_Avail : Pr.card ≤ Avail.card := by
        have h1 : Pl.card ≤ Nl.card := Finset.card_image_le
        have h2 : Pr.card ≤ Nr.card := Finset.card_image_le
        have h3 : Avail.card = ((Finset.univ : Finset (Fin 6)).erase (cl q)).card - Pl.card :=
          Finset.card_sdiff_of_subset hPl_sub
        omega
      obtain ⟨Pr', hPr'_sub, hPr'_card⟩ := Finset.exists_subset_card_eq hPr_le_Avail
      have hPr_sub_erase : Pr ⊆ (Finset.univ : Finset (Fin 6)).erase (cr q) := by
        intro y hy
        exact Finset.mem_erase.mpr ⟨fun h => hcrq_not (h ▸ hy), Finset.mem_univ y⟩
      have hPr'_sub_erase : Pr' ⊆ (Finset.univ : Finset (Fin 6)).erase (cl q) :=
        hPr'_sub.trans Finset.sdiff_subset
      let R1 : Finset (Fin 6) := ((Finset.univ : Finset (Fin 6)).erase (cr q)) \ Pr
      let R2 : Finset (Fin 6) := ((Finset.univ : Finset (Fin 6)).erase (cl q)) \ Pr'
      have hR_card : R1.card = R2.card := by
        rw [Finset.card_sdiff_of_subset hPr_sub_erase, Finset.card_sdiff_of_subset hPr'_sub_erase,
          hcard_erase_r, hcard_erase_l, hPr'_card]
      let e1 : Pr ≃ Pr' := Finset.equivOfCardEq hPr'_card.symm
      let e2 : R1 ≃ R2 := Finset.equivOfCardEq hR_card
      let f : Fin 6 → Fin 6 := fun i =>
        if h1 : i = cr q then cl q
        else if h2 : i ∈ Pr then (e1 ⟨i, h2⟩).1
        else (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1, Finset.mem_univ i⟩, h2⟩⟩).1
      have hf_q : f (cr q) = cl q := dif_pos rfl
      have hf_Pr : ∀ i ∈ Pr, f i ∈ Pr' := by
        intro i hi
        have hne : i ≠ cr q := fun h => hcrq_not (h ▸ hi)
        simp only [f, dif_neg hne, dif_pos hi]
        exact (e1 ⟨i, hi⟩).2
      have hf_disj : ∀ i ∈ Pr, f i ∉ Pl := fun i hi => (Finset.mem_sdiff.mp (hPr'_sub (hf_Pr i hi))).2
      have hf_inj : Function.Injective f := by
        intro i j hij
        by_cases hi1 : i = cr q <;> by_cases hj1 : j = cr q
        · exact hi1.trans hj1.symm
        · exfalso
          simp only [f, dif_pos hi1, dif_neg hj1] at hij
          by_cases hj2 : j ∈ Pr
          · simp only [dif_pos hj2] at hij
            exact (Finset.mem_erase.mp (hPr'_sub_erase (hij ▸ (e1 ⟨j, hj2⟩).2))).1 rfl
          · simp only [dif_neg hj2] at hij
            have hmem := (e2 ⟨j, Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j⟩, hj2⟩⟩).2
            exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hij ▸ hmem)).1).1 rfl
        · exfalso
          simp only [f, dif_neg hi1, dif_pos hj1] at hij
          by_cases hi2 : i ∈ Pr
          · simp only [dif_pos hi2] at hij
            exact (Finset.mem_erase.mp (hPr'_sub_erase (hij.symm ▸ (e1 ⟨i, hi2⟩).2))).1 rfl
          · simp only [dif_neg hi2] at hij
            have hmem := (e2 ⟨i, Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ i⟩, hi2⟩⟩).2
            exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hij.symm ▸ hmem)).1).1 rfl
        · by_cases hi2 : i ∈ Pr <;> by_cases hj2 : j ∈ Pr
          · simp only [f, dif_neg hi1, dif_neg hj1, dif_pos hi2, dif_pos hj2] at hij
            have hsub : (⟨i, hi2⟩ : Pr) = ⟨j, hj2⟩ := e1.injective (Subtype.ext hij)
            exact congrArg Subtype.val hsub
          · exfalso
            simp only [f, dif_neg hi1, dif_neg hj1, dif_pos hi2, dif_neg hj2] at hij
            have hmem1 := (e1 ⟨i, hi2⟩).2
            have hmem2 := (e2 ⟨j, Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j⟩, hj2⟩⟩).2
            exact (Finset.mem_sdiff.mp hmem2).2 (hij ▸ hmem1)
          · exfalso
            simp only [f, dif_neg hi1, dif_neg hj1, dif_neg hi2, dif_pos hj2] at hij
            have hmem1 := (e2 ⟨i, Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ i⟩, hi2⟩⟩).2
            have hmem2 := (e1 ⟨j, hj2⟩).2
            exact (Finset.mem_sdiff.mp hmem1).2 (hij.symm ▸ hmem2)
          · simp only [f, dif_neg hi1, dif_neg hj1, dif_neg hi2, dif_neg hj2] at hij
            have hsub := e2.injective (Subtype.ext hij)
            exact congrArg Subtype.val hsub
      let c : X → Fin 6 := fun x => if x ∈ l then cl x else f (cr x)
      have hc_l : ∀ x ∈ l, c x = cl x := fun x hx => if_pos hx
      have hc_r : ∀ x ∈ r, c x = f (cr x) := by
        intro x hx
        by_cases hxl : x ∈ l
        · have hx' : x ∈ l ∩ r := Finset.mem_inter.mpr ⟨hxl, hx⟩
          rw [hlir, Finset.mem_singleton] at hx'
          subst hx'
          rw [hc_l x hxl, hf_q]
        · exact if_neg hxl
      have hmem_lr : ∀ x ∈ s, x ∈ l ∨ x ∈ r := by
        intro x hx
        rw [← hlur] at hx
        exact Finset.mem_union.mp hx
      have hside_l : ∀ u ∈ s, ∀ v ∈ s, A u v → u ∈ l → u ≠ q → v ∈ l := by
        intro u hu v hv huv hul huq
        rcases hedge u hu v hv huv with ⟨_, hvl⟩ | ⟨hur, _⟩
        · exact hvl
        · exfalso
          have hmem : u ∈ l ∩ r := Finset.mem_inter.mpr ⟨hul, hur⟩
          rw [hlir, Finset.mem_singleton] at hmem
          exact huq hmem
      have hside_r : ∀ u ∈ s, ∀ v ∈ s, A u v → u ∈ r → u ≠ q → v ∈ r := by
        intro u hu v hv huv hur huq
        rcases hedge u hu v hv huv with ⟨hul, _⟩ | ⟨_, hvr⟩
        · exfalso
          have hmem : u ∈ l ∩ r := Finset.mem_inter.mpr ⟨hul, hur⟩
          rw [hlir, Finset.mem_singleton] at hmem
          exact huq hmem
        · exact hvr
      have hcol_ne : ∀ x y, x ∈ l → y ∈ r → A q x → A q y → c x ≠ c y := by
        intro x y hxl hyr hqx hqy
        rw [hc_l x hxl, hc_r y hyr]
        have hxPl : cl x ∈ Pl := Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxl, hqx⟩, rfl⟩
        have hyPr : cr y ∈ Pr := Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyr, hqy⟩, rfl⟩
        intro heq
        exact hf_disj (cr y) hyPr (heq ▸ hxPl)
      refine ⟨c, ?_, ?_⟩
      · intro a ha b hb hab
        rcases hedge a ha b hb hab with ⟨hal, hbl⟩ | ⟨har, hbr⟩
        · rw [hc_l a hal, hc_l b hbl]
          exact hcl_prop a hal b hbl hab
        · rw [hc_r a har, hc_r b hbr]
          exact fun h => hcr_prop a har b hbr hab (hf_inj h)
      · intro a ha b hb d hd e he hab hbd hde had hbe hcad
        have star_l : a ∈ l → b ∈ l → d ∈ l → e ∈ l → c b ≠ c e := by
          intro hal hbl hdl hel
          rw [hc_l a hal, hc_l d hdl] at hcad
          rw [hc_l b hbl, hc_l e hel]
          exact hcl_star a hal b hbl d hdl e hel hab hbd hde had hbe hcad
        have star_r : a ∈ r → b ∈ r → d ∈ r → e ∈ r → c b ≠ c e := by
          intro har hbr hdr her
          rw [hc_r a har, hc_r d hdr] at hcad
          rw [hc_r b hbr, hc_r e her]
          exact fun h => hcr_star a har b hbr d hdr e her hab hbd hde had hbe (hf_inj hcad) (hf_inj h)
        by_cases hbq : b = q
        · subst hbq
          have hqa : A b a := hsym a b hab
          have hdq : d ≠ b := fun h => hirrefl b (h ▸ hbd)
          rcases hmem_lr a ha with hal | har <;> rcases hmem_lr d hd with hdl | hdr
          · exact star_l hal hql hdl (hside_l d hd e he hde hdl hdq)
          · exact absurd hcad (hcol_ne a d hal hdr hqa hbd)
          · exact absurd hcad.symm (hcol_ne d a hdl har hbd hqa)
          · exact star_r har hqr hdr (hside_r d hd e he hde hdr hdq)
        · by_cases hdq : d = q
          · subst hdq
            have hqb : A d b := hsym b d hbd
            rcases hmem_lr b hb with hbl | hbr <;> rcases hmem_lr e he with hel | her
            · exact star_l (hside_l b hb a ha (hsym a b hab) hbl hbq) hbl hql hel
            · exact hcol_ne b e hbl her hqb hde
            · exact (hcol_ne e b hel hbr hde hqb).symm
            · exact star_r (hside_r b hb a ha (hsym a b hab) hbr hbq) hbr hqr her
          · rcases hmem_lr b hb with hbl | hbr
            · have hal := hside_l b hb a ha (hsym a b hab) hbl hbq
              have hdl := hside_l b hb d hd hbd hbl hbq
              have hel := hside_l d hd e he hde hdl hdq
              exact star_l hal hbl hdl hel
            · have har := hside_r b hb a ha (hsym a b hab) hbr hbq
              have hdr := hside_r b hb d hd hbd hbr hbq
              have her := hside_r d hd e he hde hdr hdq
              exact star_r har hbr hdr her
    · exact hind s hsplit
