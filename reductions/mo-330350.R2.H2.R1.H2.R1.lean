import OMAReductions.R_mo_330350_R2_H2_R1

namespace OMA.R_mo_330350_R2_H2_R1_H2_R1

private def k4Color (i j : Fin 4) : Fin 4 :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 0
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 1
  | 0, 3 | 3, 0 | 1, 2 | 2, 1 => 2
  | _, _ => 3

private lemma k4Color_symm (i j : Fin 4) : k4Color i j = k4Color j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma k4Color_inj_right (i j k : Fin 4) (hj : j ≠ i) (hk : k ≠ i)
    (heq : k4Color i j = k4Color i k) : j = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [k4Color]

private lemma exists_inj_to_colors {α : Type*} [DecidableEq α] (S : Finset α) (C : Finset (Fin 4))
    (hle : S.card ≤ C.card) : ∃ g : α → Fin 4, (∀ x ∈ S, g x ∈ C) ∧ Set.InjOn g (S : Set α) := by
  classical
  have ⟨e⟩ : Nonempty (S ↪ C) := Function.Embedding.nonempty_of_card_le (by simpa using hle)
  refine ⟨fun x => if hx : x ∈ S then (e ⟨x, hx⟩).1 else 0, ?_, ?_⟩
  · intro x hx
    simp [hx]
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    simp only [dif_pos hx, dif_pos hy] at hxy
    have : (⟨x, hx⟩ : S) = ⟨y, hy⟩ := e.injective (Subtype.ext hxy)
    exact congrArg Subtype.val this

private theorem efl_four (V : Type) [Fintype V] [DecidableEq V] (D : Fin 4 → Finset V)
    (hlt : ∀ i, (D i).card < 4)
    (hinter : ∀ i j, i ≠ j → (D i ∩ D j).card ≤ 1)
    (hsh : ∀ i v, v ∈ D i → ∃ j, j ≠ i ∧ v ∈ D j)
    (hnp : ¬ ∃ p : V, ∀ i, p ∈ D i) :
    ∃ f : V → Fin 4, ∀ i, Set.InjOn f (D i : Set V) := by
  classical
  by_cases hdeg3 : ∃ (v : V) (i₀ : Fin 4), ∀ i : Fin 4, i ≠ i₀ → v ∈ D i
  · rcases hdeg3 with ⟨v, i₀, hv⟩
    have hv_not : v ∉ D i₀ := by
      intro hmem
      refine hnp ⟨v, fun i => ?_⟩
      by_cases hi : i = i₀
      · rwa [hi]
      · exact hv i hi
    have hinter_eq : ∀ i j : Fin 4, i ≠ j → i ≠ i₀ → j ≠ i₀ → ∀ w, w ∈ D i → w ∈ D j → w = v := by
      intro i j hij hi hj w hwi hwj
      have hsub : ({w, v} : Finset V) ⊆ D i ∩ D j := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hwi, hwj⟩
        · exact Finset.mem_inter.mpr ⟨hv i hi, hv j hj⟩
      have hcard := (Finset.card_le_card hsub).trans (hinter i j hij)
      by_contra hne
      rw [Finset.card_pair hne] at hcard
      omega
    -- Step 1: color D i₀ injectively with {1, 2, 3}
    let C123 : Finset (Fin 4) := {1, 2, 3}
    have hC123_card : C123.card = 3 := by decide
    obtain ⟨g0, hg0_mem, hg0_inj⟩ := exists_inj_to_colors (D i₀) C123 (by have := hlt i₀; omega)
    -- Step 2: for each i ≠ i₀, color R i = (D i).erase v \ D i₀ injectively into C123 \ g0(D i ∩ D i₀)
    let R : Fin 4 → Finset V := fun i => ((D i).erase v) \ D i₀
    let avail : Fin 4 → Finset (Fin 4) := fun i => C123 \ (D i ∩ D i₀).image g0
    have hR_le : ∀ i : Fin 4, i ≠ i₀ → (R i).card ≤ (avail i).card := by
      intro i hi
      have hcard_er : ((D i).erase v).card = (D i).card - 1 := Finset.card_erase_of_mem (hv i hi)
      have hcard_di : (D i ∩ D i₀).card ≤ 1 := hinter i i₀ hi
      have hsub : D i ∩ D i₀ ⊆ (D i).erase v := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxi, hxi0⟩
        exact Finset.mem_erase.mpr ⟨fun he => hv_not (he ▸ hxi0), hxi⟩
      have hR_card : (R i).card = ((D i).erase v).card - (D i ∩ D i₀).card := by
        have hEq : (R i) = ((D i).erase v) \ (D i ∩ D i₀) := by
          ext x
          simp only [R, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_inter]
          tauto
        rw [hEq, Finset.card_sdiff_of_subset hsub]
      have hav_sub : (D i ∩ D i₀).image g0 ⊆ C123 := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
        exact hg0_mem x (Finset.mem_inter.mp hx).2
      have hav_card : (avail i).card = 3 - ((D i ∩ D i₀).image g0).card := by
        rw [Finset.card_sdiff_of_subset hav_sub, hC123_card]
      have himg_le : ((D i ∩ D i₀).image g0).card ≤ (D i ∩ D i₀).card := Finset.card_image_le
      have := hlt i
      omega
    have hex_g : ∀ i : Fin 4, ∃ gi : V → Fin 4,
        (i ≠ i₀ → (∀ x ∈ R i, gi x ∈ avail i) ∧ Set.InjOn gi (R i : Set V)) := by
      intro i
      by_cases hi : i = i₀
      · exact ⟨fun _ => 0, fun h => absurd hi h⟩
      · obtain ⟨gi, hgm, hgi⟩ := exists_inj_to_colors (R i) (avail i) (hR_le i hi)
        exact ⟨gi, fun _ => ⟨hgm, hgi⟩⟩
    choose g hg using hex_g
    -- Combine into f
    let f : V → Fin 4 := fun w =>
      if w = v then 0
      else if w ∈ D i₀ then g0 w
      else if h : ∃ i : Fin 4, i ≠ i₀ ∧ w ∈ R i then g (Classical.choose h) w
      else 0
    have hf_v : f v = 0 := by simp [f]
    have hf_d0 : ∀ w ∈ D i₀, f w = g0 w := by
      intro w hw
      have hwv : w ≠ v := fun he => hv_not (he ▸ hw)
      simp [f, hwv, hw]
    have hf_R : ∀ i : Fin 4, i ≠ i₀ → ∀ w ∈ R i, f w = g i w := by
      intro i hi w hw
      have hwv : w ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1
      have hwd0 : w ∉ D i₀ := (Finset.mem_sdiff.mp hw).2
      have hwi : w ∈ D i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2
      have hex : ∃ j : Fin 4, j ≠ i₀ ∧ w ∈ R j := ⟨i, hi, hw⟩
      have hj_spec := Classical.choose_spec hex
      have hj_eq : Classical.choose hex = i := by
        by_contra hne
        have hwj : w ∈ D (Classical.choose hex) :=
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj_spec.2).1).2
        exact hwv (hinter_eq (Classical.choose hex) i hne hj_spec.1 hi w hwj hwi)
      simp only [f, if_neg hwv, if_neg hwd0, dif_pos hex, hj_eq]
    have zero_not_C123 : (0 : Fin 4) ∉ C123 := by decide
    refine ⟨f, fun i => ?_⟩
    by_cases hi : i = i₀
    · subst hi
      intro x hx y hy hxy
      simp only [Finset.mem_coe] at hx hy
      rw [hf_d0 x hx, hf_d0 y hy] at hxy
      exact hg0_inj hx hy hxy
    · intro x hx y hy hxy
      simp only [Finset.mem_coe] at hx hy
      rcases hg i hi with ⟨hgm, hgi⟩
      by_cases hxv : x = v <;> by_cases hyv : y = v
      · exact hxv.trans hyv.symm
      · exfalso
        rw [hxv, hf_v] at hxy
        by_cases hyd0 : y ∈ D i₀
        · rw [hf_d0 y hyd0] at hxy
          exact zero_not_C123 (hxy ▸ hg0_mem y hyd0)
        · have hyR : y ∈ R i := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyv, hy⟩, hyd0⟩
          rw [hf_R i hi y hyR] at hxy
          exact zero_not_C123 (Finset.mem_sdiff.mp (hxy ▸ hgm y hyR)).1
      · exfalso
        rw [hyv, hf_v] at hxy
        by_cases hxd0 : x ∈ D i₀
        · rw [hf_d0 x hxd0] at hxy
          exact zero_not_C123 (hxy.symm ▸ hg0_mem x hxd0)
        · have hxR : x ∈ R i := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hx⟩, hxd0⟩
          rw [hf_R i hi x hxR] at hxy
          exact zero_not_C123 (Finset.mem_sdiff.mp (hxy.symm ▸ hgm x hxR)).1
      · by_cases hxd0 : x ∈ D i₀ <;> by_cases hyd0 : y ∈ D i₀
        · rw [hf_d0 x hxd0, hf_d0 y hyd0] at hxy
          exact hg0_inj hxd0 hyd0 hxy
        · exfalso
          have hyR : y ∈ R i := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyv, hy⟩, hyd0⟩
          rw [hf_d0 x hxd0, hf_R i hi y hyR] at hxy
          have hmem_img : g0 x ∈ (D i ∩ D i₀).image g0 :=
            Finset.mem_image_of_mem g0 (Finset.mem_inter.mpr ⟨hx, hxd0⟩)
          exact (Finset.mem_sdiff.mp (hgm y hyR)).2 (hxy ▸ hmem_img)
        · exfalso
          have hxR : x ∈ R i := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hx⟩, hxd0⟩
          rw [hf_R i hi x hxR, hf_d0 y hyd0] at hxy
          have hmem_img : g0 y ∈ (D i ∩ D i₀).image g0 :=
            Finset.mem_image_of_mem g0 (Finset.mem_inter.mpr ⟨hy, hyd0⟩)
          exact (Finset.mem_sdiff.mp (hgm x hxR)).2 (hxy.symm ▸ hmem_img)
        · have hxR : x ∈ R i := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hx⟩, hxd0⟩
          have hyR : y ∈ R i := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyv, hy⟩, hyd0⟩
          rw [hf_R i hi x hxR, hf_R i hi y hyR] at hxy
          exact hgi hxR hyR hxy
  · -- Case 2: every vertex belongs to at most 2 cliques, so use the 3-edge-coloring of K_4
    push Not at hdeg3
    have hpair_uniq : ∀ (v : V) (i j l : Fin 4), i ≠ j → v ∈ D i → v ∈ D j → v ∈ D l →
        l = i ∨ l = j := by
      intro v i j l hij hvi hvj hvl
      by_contra h
      push Not at h
      obtain ⟨hli, hlj⟩ := h
      let S : Finset (Fin 4) := {i, j, l}
      have hSc : S.card = 3 := by
        simp [S, Finset.card_insert_of_notMem, hij, hli.symm, hlj.symm]
      have hSsub : S ⊆ Finset.univ.filter (fun m : Fin 4 => v ∈ D m) := by
        intro m hm
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hm with rfl | rfl | rfl <;> assumption
      have hScompl : (Finset.univ \ S).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hSc]
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hScompl
      obtain ⟨m, hm_ne, hm_not⟩ := hdeg3 v i₀
      have hmS : m ∈ S := by
        by_contra hnot
        have : m ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hnot⟩
        rw [hi₀, Finset.mem_singleton] at this
        exact hm_ne this
      exact hm_not (Finset.mem_filter.mp (hSsub hmS)).2
    let f : V → Fin 4 := fun w =>
      if h : ∃ i j : Fin 4, i ≠ j ∧ w ∈ D i ∧ w ∈ D j then
        let i := Classical.choose h
        let j := Classical.choose (Classical.choose_spec h)
        k4Color i j
      else 3
    have hf_pair : ∀ (w : V) (i j : Fin 4), i ≠ j → w ∈ D i → w ∈ D j → f w = k4Color i j := by
      intro w i j hij hwi hwj
      have hex : ∃ a b : Fin 4, a ≠ b ∧ w ∈ D a ∧ w ∈ D b := ⟨i, j, hij, hwi, hwj⟩
      simp only [f, dif_pos hex]
      set a := Classical.choose hex
      set b := Classical.choose (Classical.choose_spec hex)
      rcases Classical.choose_spec (Classical.choose_spec hex) with ⟨hab, hwa, hwb⟩
      have ha_mem := hpair_uniq w i j a hij hwi hwj hwa
      have hb_mem := hpair_uniq w i j b hij hwi hwj hwb
      change k4Color a b = k4Color i j
      rcases ha_mem with ha_eq | ha_eq <;> rcases hb_mem with hb_eq | hb_eq
      · exact absurd (ha_eq.trans hb_eq.symm) hab
      · rw [ha_eq, hb_eq]
      · rw [ha_eq, hb_eq]
        exact k4Color_symm j i
      · exact absurd (ha_eq.trans hb_eq.symm) hab
    refine ⟨f, fun i x hx y hy hxy => ?_⟩
    simp only [Finset.mem_coe] at hx hy
    obtain ⟨j, hji, hxj⟩ := hsh i x hx
    obtain ⟨k, hki, hyk⟩ := hsh i y hy
    rw [hf_pair x i j hji.symm hx hxj, hf_pair y i k hki.symm hy hyk] at hxy
    have hjk : j = k := k4Color_inj_right i j k hji hki hxy
    subst hjk
    have hsub : ({x, y} : Finset V) ⊆ D i ∩ D j := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hx, hxj⟩
      · exact Finset.mem_inter.mpr ⟨hy, hyk⟩
    have hcard := (Finset.card_le_card hsub).trans (hinter i j hji.symm)
    by_contra hne
    rw [Finset.card_pair hne] at hcard
    omega

/-- Case `k = 5` of `mo-330350.R2.H2.R1.H2`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Fin 5 → Finset V),
    (∀ i, (D i).card < 5) → (∀ i j, i ≠ j → (D i ∩ D j).card ≤ 1) →
    (∀ i v, v ∈ D i → ∃ j, j ≠ i ∧ v ∈ D j) →
    (¬ ∃ p : V, ∀ i, p ∈ D i) →
    ∃ f : V → Fin 5, ∀ i, Set.InjOn f (D i : Set V)

/-- Case `6 ≤ k` of `mo-330350.R2.H2.R1.H2`. -/
def H2 : Prop :=
  ∀ (k : ℕ), 6 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Fin k → Finset V),
    (∀ i, (D i).card < k) → (∀ i j, i ≠ j → (D i ∩ D j).card ≤ 1) →
    (∀ i v, v ∈ D i → ∃ j, j ≠ i ∧ v ∈ D j) →
    (¬ ∃ p : V, ∀ i, p ∈ D i) →
    ∃ f : V → Fin k, ∀ i, Set.InjOn f (D i : Set V)

theorem main : H1 → H2 → OMA.R_mo_330350_R2_H2_R1.H2 := by
  intro h1 h2 k hk V _ _ D hlt hinter hsh hnp
  rcases (show k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl | rfl | h6
  · exact efl_four V D hlt hinter hsh hnp
  · exact h1 V D hlt hinter hsh hnp
  · exact h2 k h6 V D hlt hinter hsh hnp

end OMA.R_mo_330350_R2_H2_R1_H2_R1
