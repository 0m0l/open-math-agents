import OMAReductions.R_Erdos107_erdos_107_R2_H2_R1

namespace OMA.P_Erdos107_R2_H2_R1_H1

open Finset

private def turn (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

private noncomputable def slope (a b : ℝ × ℝ) : ℝ :=
  (b.2 - a.2) / (b.1 - a.1)

private lemma turn_pos_iff_slope_lt {a b c : ℝ × ℝ} (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    0 < turn a b c ↔ slope a b < slope b c := by
  unfold turn slope
  have h1 : 0 < b.1 - a.1 := sub_pos.mpr hab
  have h2 : 0 < c.1 - b.1 := sub_pos.mpr hbc
  rw [div_lt_div_iff₀ h1 h2]
  constructor <;> intro h <;> linarith

private lemma turn_neg_iff_slope_gt {a b c : ℝ × ℝ} (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    turn a b c < 0 ↔ slope b c < slope a b := by
  unfold turn slope
  have h1 : 0 < b.1 - a.1 := sub_pos.mpr hab
  have h2 : 0 < c.1 - b.1 := sub_pos.mpr hbc
  rw [div_lt_div_iff₀ h2 h1]
  constructor <;> intro h <;> linarith

private lemma slope_between_of_lt {a b c : ℝ × ℝ} (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (h : slope a b < slope b c) : slope a b < slope a c ∧ slope a c < slope b c := by
  unfold slope at *
  have h1 : 0 < b.1 - a.1 := sub_pos.mpr hab
  have h2 : 0 < c.1 - b.1 := sub_pos.mpr hbc
  have h3 : 0 < c.1 - a.1 := sub_pos.mpr (hab.trans hbc)
  rw [div_lt_div_iff₀ h1 h2] at h
  constructor
  · rw [div_lt_div_iff₀ h1 h3]; nlinarith
  · rw [div_lt_div_iff₀ h3 h2]; nlinarith

private lemma slope_between_of_gt {a b c : ℝ × ℝ} (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (h : slope b c < slope a b) : slope b c < slope a c ∧ slope a c < slope a b := by
  unfold slope at *
  have h1 : 0 < b.1 - a.1 := sub_pos.mpr hab
  have h2 : 0 < c.1 - b.1 := sub_pos.mpr hbc
  have h3 : 0 < c.1 - a.1 := sub_pos.mpr (hab.trans hbc)
  rw [div_lt_div_iff₀ h2 h1] at h
  constructor
  · rw [div_lt_div_iff₀ h2 h3]; nlinarith
  · rw [div_lt_div_iff₀ h3 h1]; nlinarith

private def IsCup {ι : Type*} [LinearOrder ι] (P : ι → ℝ × ℝ) (C : Finset ι) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k → 0 < turn (P i) (P j) (P k)

private def IsCap {ι : Type*} [LinearOrder ι] (P : ι → ℝ × ℝ) (D : Finset ι) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k → turn (P i) (P j) (P k) < 0

private lemma isCup_insert_max {ι : Type*} [LinearOrder ι] {P : ι → ℝ × ℝ}
    (hmono : StrictMono (fun i => (P i).1)) {C : Finset ι} (hC : IsCup P C)
    {u x y : ι} (hu : u ∈ C) (hx : x ∈ C) (hux : u < x) (hxy : x < y)
    (hmax : ∀ z ∈ C, z ≤ x) (hpre : ∀ z ∈ C, z < x → z ≤ u)
    (ht : 0 < turn (P u) (P x) (P y)) : IsCup P (insert y C) := by
  intro i hi j hj k hk hij hjk
  have hylt : ∀ z ∈ C, z < y := fun z hz => lt_of_le_of_lt (hmax z hz) hxy
  rcases mem_insert.mp hi with rfl | hiC
  · exfalso
    rcases mem_insert.mp hj with rfl | hjC
    · exact lt_irrefl _ hij
    · exact not_lt_of_gt (hylt j hjC) hij
  rcases mem_insert.mp hj with rfl | hjC
  · exfalso
    rcases mem_insert.mp hk with rfl | hkC
    · exact lt_irrefl _ hjk
    · exact not_lt_of_gt (hylt k hkC) hjk
  rcases mem_insert.mp hk with hky | hkC
  · subst k
    rw [turn_pos_iff_slope_lt (hmono hij) (hmono hjk)]
    have huxy : slope (P u) (P x) < slope (P x) (P y) :=
      (turn_pos_iff_slope_lt (hmono hux) (hmono hxy)).mp ht
    by_cases hjx : j = x
    · subst j
      have hiu : i ≤ u := hpre i hiC hij
      rcases lt_or_eq_of_le hiu with hlt | rfl
      · have hiux : slope (P i) (P u) < slope (P u) (P x) :=
          (turn_pos_iff_slope_lt (hmono hlt) (hmono hux)).mp (hC i hiC u hu x hx hlt hux)
        exact ((slope_between_of_lt (hmono hlt) (hmono hux) hiux).2).trans huxy
      · exact huxy
    · have hjlt : j < x := lt_of_le_of_ne (hmax j hjC) hjx
      have hijx : slope (P i) (P j) < slope (P j) (P x) :=
        (turn_pos_iff_slope_lt (hmono hij) (hmono hjlt)).mp (hC i hiC j hjC x hx hij hjlt)
      have hjxy : slope (P j) (P x) < slope (P x) (P y) := by
        have hju : j ≤ u := hpre j hjC hjlt
        rcases lt_or_eq_of_le hju with hlt | rfl
        · have hjux : slope (P j) (P u) < slope (P u) (P x) :=
            (turn_pos_iff_slope_lt (hmono hlt) (hmono hux)).mp (hC j hjC u hu x hx hlt hux)
          exact ((slope_between_of_lt (hmono hlt) (hmono hux) hjux).2).trans huxy
        · exact huxy
      exact hijx.trans (slope_between_of_lt (hmono hjlt) (hmono hxy) hjxy).1
  · exact hC i hiC j hjC k hkC hij hjk

private lemma isCap_insert_min {ι : Type*} [LinearOrder ι] {P : ι → ℝ × ℝ}
    (hmono : StrictMono (fun i => (P i).1)) {D : Finset ι} (hD : IsCap P D)
    {u x y : ι} (hx : x ∈ D) (hy : y ∈ D) (hux : u < x) (hxy : x < y)
    (hmin : ∀ z ∈ D, x ≤ z) (hnext : ∀ z ∈ D, x < z → y ≤ z)
    (ht : turn (P u) (P x) (P y) < 0) : IsCap P (insert u D) := by
  intro i hi j hj k hk hij hjk
  have hult : ∀ z ∈ D, u < z := fun z hz => lt_of_lt_of_le hux (hmin z hz)
  rcases mem_insert.mp hk with rfl | hkD
  · exfalso
    rcases mem_insert.mp hj with rfl | hjD
    · exact lt_irrefl _ hjk
    · exact not_lt_of_gt (hult j hjD) hjk
  rcases mem_insert.mp hj with rfl | hjD
  · exfalso
    rcases mem_insert.mp hi with rfl | hiD
    · exact lt_irrefl _ hij
    · exact not_lt_of_gt (hult i hiD) hij
  rcases mem_insert.mp hi with hiu | hiD
  · subst i
    rw [turn_neg_iff_slope_gt (hmono hij) (hmono hjk)]
    have huxy : slope (P x) (P y) < slope (P u) (P x) :=
      (turn_neg_iff_slope_gt (hmono hux) (hmono hxy)).mp ht
    by_cases hjx : j = x
    · subst j
      have hyk : y ≤ k := hnext k hkD hjk
      rcases lt_or_eq_of_le hyk with hlt | rfl
      · have hxyk : slope (P y) (P k) < slope (P x) (P y) :=
          (turn_neg_iff_slope_gt (hmono hxy) (hmono hlt)).mp (hD x hx y hy k hkD hxy hlt)
        exact ((slope_between_of_gt (hmono hxy) (hmono hlt) hxyk).2).trans huxy
      · exact huxy
    · have hxlt : x < j := lt_of_le_of_ne (hmin j hjD) (Ne.symm hjx)
      have hxjk : slope (P j) (P k) < slope (P x) (P j) :=
        (turn_neg_iff_slope_gt (hmono hxlt) (hmono hjk)).mp (hD x hx j hjD k hkD hxlt hjk)
      have huxj : slope (P x) (P j) < slope (P u) (P x) := by
        have hyj : y ≤ j := hnext j hjD hxlt
        rcases lt_or_eq_of_le hyj with hlt | rfl
        · have hxyj : slope (P y) (P j) < slope (P x) (P y) :=
            (turn_neg_iff_slope_gt (hmono hxy) (hmono hlt)).mp (hD x hx y hy j hjD hxy hlt)
          exact ((slope_between_of_gt (hmono hxy) (hmono hlt) hxyj).2).trans huxy
        · exact huxy
      exact hxjk.trans (slope_between_of_gt (hmono hux) (hmono hxlt) huxj).1
  · exact hD i hiD j hjD k hkD hij hjk

private lemma erdos_szekeres_finset :
    ∀ n : ℕ, ∀ r s : ℕ, r + s = n →
      ∀ {ι : Type*} [LinearOrder ι] (S : Finset ι) (P : ι → ℝ × ℝ),
        StrictMono (fun i => (P i).1) →
        (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → turn (P i) (P j) (P k) ≠ 0) →
        (r + s).choose r + 1 ≤ S.card →
        (∃ C ⊆ S, C.card = r + 2 ∧ IsCup P C) ∨ (∃ D ⊆ S, D.card = s + 2 ∧ IsCap P D) := by
  intro n
  induction n with
  | zero =>
    intro r s hrs ι _ S P _ _ hcard
    have hr : r = 0 := by omega
    subst hr
    have h2 : 2 ≤ S.card := by simpa using hcard
    obtain ⟨C, hCS, hCcard⟩ := Finset.exists_subset_card_eq h2
    left
    refine ⟨C, hCS, hCcard, fun i hi j hj k hk hij hjk => ?_⟩
    exfalso
    have h3 : ({i, j, k} : Finset ι).card ≤ C.card := Finset.card_le_card (by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
    have hne1 : i ≠ j := ne_of_lt hij
    have hne2 : i ≠ k := ne_of_lt (hij.trans hjk)
    have hne3 : j ≠ k := ne_of_lt hjk
    have hc3 : ({i, j, k} : Finset ι).card = 3 := by
      rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3]
    omega
  | succ n ih =>
    intro r s hrs ι _ S P hmono hgp hcard
    cases r with
    | zero =>
      have h2 : 2 ≤ S.card := by simpa using hcard
      obtain ⟨C, hCS, hCcard⟩ := Finset.exists_subset_card_eq h2
      left
      refine ⟨C, hCS, hCcard, fun i hi j hj k hk hij hjk => ?_⟩
      exfalso
      have h3 : ({i, j, k} : Finset ι).card ≤ C.card := Finset.card_le_card (by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      have hc3 : ({i, j, k} : Finset ι).card = 3 := by
        rw [card_insert_of_notMem (by simp [ne_of_lt hij, ne_of_lt (hij.trans hjk)]), card_pair (ne_of_lt hjk)]
      omega
    | succ r =>
      cases s with
      | zero =>
        have h2 : 2 ≤ S.card := by simpa using hcard
        obtain ⟨D, hDS, hDcard⟩ := Finset.exists_subset_card_eq h2
        right
        refine ⟨D, hDS, hDcard, fun i hi j hj k hk hij hjk => ?_⟩
        exfalso
        have h3 : ({i, j, k} : Finset ι).card ≤ D.card := Finset.card_le_card (by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
        have hc3 : ({i, j, k} : Finset ι).card = 3 := by
          rw [card_insert_of_notMem (by simp [ne_of_lt hij, ne_of_lt (hij.trans hjk)]), card_pair (ne_of_lt hjk)]
        omega
      | succ s =>
        classical
        let E : Finset ι := S.filter fun x =>
          ∃ C ⊆ S, C.card = r + 2 ∧ IsCup P C ∧ x ∈ C ∧ ∀ z ∈ C, z ≤ x
        let F : Finset ι := S \ E
        have hEF : F.card + E.card = S.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S)
        have hpascal : (r + 1 + (s + 1)).choose (r + 1) = (r + (s + 1)).choose r + (r + 1 + s).choose (r + 1) := by
          have h1 : r + 1 + (s + 1) = (r + s + 1) + 1 := by omega
          have h2 : r + (s + 1) = r + s + 1 := by omega
          have h3 : r + 1 + s = r + s + 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
        by_cases hE : (r + 1 + s).choose (r + 1) + 1 ≤ E.card
        · have hgpE : ∀ i ∈ E, ∀ j ∈ E, ∀ k ∈ E, i < j → j < k → turn (P i) (P j) (P k) ≠ 0 :=
            fun i hi j hj k hk => hgp i (Finset.mem_of_mem_filter i hi) j (Finset.mem_of_mem_filter j hj) k (Finset.mem_of_mem_filter k hk)
          rcases ih (r + 1) s (by omega) E P hmono hgpE hE with ⟨C, hCE, hCcard, hCcup⟩ | ⟨D, hDE, hDcard, hDcap⟩
          · exact Or.inl ⟨C, hCE.trans (Finset.filter_subset _ S), hCcard, hCcup⟩
          · have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
            let x := D.min' hDne
            have hxD : x ∈ D := Finset.min'_mem D hDne
            have hDmin : ∀ z ∈ D, x ≤ z := fun z hz => Finset.min'_le D z hz
            have hD'ne : (D.erase x).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hxD]; omega
            let y := (D.erase x).min' hD'ne
            have hyE' : y ∈ D.erase x := Finset.min'_mem _ hD'ne
            have hyD : y ∈ D := Finset.mem_of_mem_erase hyE'
            have hxy : x < y := lt_of_le_of_ne (hDmin y hyD) (Ne.symm (Finset.ne_of_mem_erase hyE'))
            have hDnext : ∀ z ∈ D, x < z → y ≤ z := fun z hz hxz =>
              Finset.min'_le (D.erase x) z (Finset.mem_erase.mpr ⟨ne_of_gt hxz, hz⟩)
            have hxE : x ∈ E := hDE hxD
            obtain ⟨hxS, C, hCS, hCcard, hCcup, hxC, hCmax⟩ := Finset.mem_filter.mp hxE
            have hC'ne : (C.erase x).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hxC]; omega
            let u := (C.erase x).max' hC'ne
            have huC' : u ∈ C.erase x := Finset.max'_mem _ hC'ne
            have huC : u ∈ C := Finset.mem_of_mem_erase huC'
            have hux : u < x := lt_of_le_of_ne (hCmax u huC) (Finset.ne_of_mem_erase huC')
            have hCpre : ∀ z ∈ C, z < x → z ≤ u := fun z hz hzx =>
              Finset.le_max' (C.erase x) z (Finset.mem_erase.mpr ⟨ne_of_lt hzx, hz⟩)
            have hne0 : turn (P u) (P x) (P y) ≠ 0 :=
              hgp u (hCS huC) x hxS y (Finset.mem_of_mem_filter y (hDE hyD)) hux hxy
            rcases lt_or_gt_of_ne hne0 with hneg | hpos
            · right
              have huNotD : u ∉ D := fun huD => not_lt_of_ge (hDmin u huD) hux
              refine ⟨insert u D, Finset.insert_subset (hCS huC) (hDE.trans (Finset.filter_subset _ S)),
                by rw [Finset.card_insert_of_notMem huNotD, hDcard],
                isCap_insert_min hmono hDcap hxD hyD hux hxy hDmin hDnext hneg⟩
            · left
              have hyNotC : y ∉ C := fun hyC => not_lt_of_ge (hCmax y hyC) hxy
              refine ⟨insert y C, Finset.insert_subset (Finset.mem_of_mem_filter y (hDE hyD)) hCS,
                by rw [Finset.card_insert_of_notMem hyNotC, hCcard],
                isCup_insert_max hmono hCcup huC hxC hux hxy hCmax hCpre hpos⟩
        · have hF : (r + (s + 1)).choose r + 1 ≤ F.card := by omega
          have hgpF : ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F, i < j → j < k → turn (P i) (P j) (P k) ≠ 0 :=
            fun i hi j hj k hk => hgp i (Finset.sdiff_subset hi) j (Finset.sdiff_subset hj) k (Finset.sdiff_subset hk)
          rcases ih r (s + 1) (by omega) F P hmono hgpF hF with ⟨C, hCF, hCcard, hCcup⟩ | ⟨D, hDF, hDcard, hDcap⟩
          · exfalso
            have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
            let x := C.max' hCne
            have hxC : x ∈ C := Finset.max'_mem C hCne
            have hxF : x ∈ F := hCF hxC
            have hxE : x ∈ E := Finset.mem_filter.mpr
              ⟨Finset.sdiff_subset hxF, C, hCF.trans Finset.sdiff_subset, hCcard, hCcup, hxC, fun z hz => Finset.le_max' C z hz⟩
            exact (Finset.mem_sdiff.mp hxF).2 hxE
          · exact Or.inr ⟨D, hDF.trans Finset.sdiff_subset, hDcard, hDcap⟩

end OMA.P_Erdos107_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R2_H2_R1.H1 := by
  intro r s P hmono hgp
  have hcard : (r + s).choose r + 1 ≤ (Finset.univ : Finset (Fin ((r + s).choose r + 1))).card := by
    simp
  rcases OMA.P_Erdos107_R2_H2_R1_H1.erdos_szekeres_finset (r + s) r s rfl Finset.univ P hmono
      (fun i _ j _ k _ hij hjk => hgp i j k hij hjk) hcard with ⟨C, _, hCcard, hCcup⟩ | ⟨D, _, hDcard, hDcap⟩
  · exact Or.inl ⟨C, hCcard, hCcup⟩
  · exact Or.inr ⟨D, hDcard, hDcap⟩
