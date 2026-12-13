import OMAStatements.S_mo_343762
import Mathlib

open scoped unitInterval

namespace OMA.S_mo_343762

noncomputable def P (t : ℝ) : ℝ := min (12 * t) (max (5 - 8 * t) (min (4 * t - 1) (8 - 8 * t)))

theorem P1 {t : ℝ} (h : t ≤ 1 / 4) : P t = 12 * t := by
  unfold P; simp only [min_def, max_def]; split_ifs <;> linarith

theorem P2 {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 1 / 2) : P t = 5 - 8 * t := by
  unfold P; simp only [min_def, max_def]; split_ifs <;> linarith

theorem P3 {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 3 / 4) : P t = 4 * t - 1 := by
  unfold P; simp only [min_def, max_def]; split_ifs <;> linarith

theorem P4 {t : ℝ} (h1 : 3 / 4 ≤ t) : P t = 8 - 8 * t := by
  unfold P; simp only [min_def, max_def]; split_ifs <;> linarith

theorem P_range {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ P t ∧ P t ≤ 3 := by
  rcases le_total t (1/4) with h | h
  · rw [P1 h]; constructor <;> linarith
  rcases le_total t (1/2) with h' | h'
  · rw [P2 h h']; constructor <;> linarith
  rcases le_total t (3/4) with h'' | h''
  · rw [P3 h' h'']; constructor <;> linarith
  · rw [P4 h'']; constructor <;> linarith

theorem P_three {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : P t = 3) : t = 1 / 4 := by
  rcases le_total t (1/4) with h' | h'
  · rw [P1 h'] at h; linarith
  rcases le_total t (1/2) with h'' | h''
  · rw [P2 h' h''] at h; linarith
  rcases le_total t (3/4) with h3 | h3
  · rw [P3 h'' h3] at h; linarith
  · rw [P4 h3] at h; linarith

theorem P_cont : Continuous P := by unfold P; fun_prop

noncomputable def pp : C(unitInterval, ℝ) := ⟨fun t => P t, P_cont.comp continuous_subtype_val⟩

noncomputable def qq : C(unitInterval, ℝ) := pp.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

theorem qq_apply (t : unitInterval) : qq t = P (1 - (t : ℝ)) := by
  simp [qq, pp, unitInterval.coe_symm_eq]

theorem reg_real (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ P c ≠ P a := by
  rcases lt_or_ge a (1/4) with h1 | h1
  · refine ⟨min b (1/4), le_min hab.le h1.le, min_le_left _ _, ?_⟩
    rw [P1 (min_le_right _ _), P1 h1.le]
    have : a < min b (1/4) := lt_min hab h1
    intro h; linarith
  rcases lt_or_ge a (1/2) with h2 | h2
  · refine ⟨min b (1/2), le_min hab.le h2.le, min_le_left _ _, ?_⟩
    have : a < min b (1/2) := lt_min hab h2
    rw [P2 (by linarith) (min_le_right _ _), P2 h1 h2.le]
    intro h; linarith
  rcases lt_or_ge a (3/4) with h3 | h3
  · refine ⟨min b (3/4), le_min hab.le h3.le, min_le_left _ _, ?_⟩
    have : a < min b (3/4) := lt_min hab h3
    rw [P3 (by linarith) (min_le_right _ _), P3 h2 h3.le]
    intro h; linarith
  · refine ⟨b, hab.le, le_rfl, ?_⟩
    rw [P4 (by linarith), P4 h3]
    intro h; linarith

theorem reg_pp : RegularPath pp := by
  intro a b hab
  obtain ⟨c, h1, h2, h3⟩ := reg_real a b a.2.1 hab b.2.2
  exact ⟨⟨c, a.2.1.trans h1, h2.trans b.2.2⟩, ⟨h1, h2⟩, h3⟩

/-- For `a < b`, the value `pp b` is visited strictly before some visit of `pp a`. -/
theorem key (a b : unitInterval) (hab : a < b) :
    ∃ c d : unitInterval, c < d ∧ pp c = pp b ∧ pp d = pp a := by
  have hb := P_range b.2.1 b.2.2
  have ha := P_range a.2.1 a.2.2
  change 0 ≤ pp b ∧ pp b ≤ 3 at hb
  change 0 ≤ pp a ∧ pp a ≤ 3 at ha
  set yb := pp b
  set ya := pp a
  have hc : pp ⟨yb / 12, by linarith [hb.1], by linarith [hb.2]⟩ = yb := by
    change P (yb / 12) = yb
    rw [P1 (by linarith [hb.2])]; ring
  rcases lt_or_eq_of_le ha.2 with h3 | h3
  · rcases le_total ya 1 with h1 | h1
    · refine ⟨⟨yb / 12, by linarith [hb.1], by linarith [hb.2]⟩,
        ⟨1 - ya / 8, by linarith, by linarith [ha.1]⟩, ?_, hc, ?_⟩
      · show yb / 12 < 1 - ya / 8; linarith
      · change P (1 - ya / 8) = ya
        rw [P4 (by linarith)]; ring
    · refine ⟨⟨yb / 12, by linarith [hb.1], by linarith [hb.2]⟩,
        ⟨(5 - ya) / 8, by linarith, by linarith⟩, ?_, hc, ?_⟩
      · show yb / 12 < (5 - ya) / 8; linarith
      · change P ((5 - ya) / 8) = ya
        rw [P2 (by linarith) (by linarith)]; ring
  · -- ya = 3, so a = 1/4 and yb < 3
    have ha4 : (a : ℝ) = 1 / 4 := P_three a.2.1 a.2.2 h3
    have hab' : (a : ℝ) < b := hab
    have hyb : yb < 3 := by
      rcases lt_or_eq_of_le hb.2 with h | h
      · exact h
      · have := P_three b.2.1 b.2.2 h; linarith
    refine ⟨⟨yb / 12, by linarith [hb.1], by linarith [hb.2]⟩, a, ?_, hc, rfl⟩
    show yb / 12 < (a : ℝ); rw [ha4]; linarith

theorem symm_val (t : unitInterval) : ((unitInterval.symm t : unitInterval) : ℝ) = 1 - t :=
  unitInterval.coe_symm_eq t

theorem qq_symm (t : unitInterval) : qq (unitInterval.symm t) = pp t := by
  simp [qq]

theorem pp_symm (t : unitInterval) : pp (unitInterval.symm t) = qq t := by
  simp [qq]

theorem symm_lt {a b : unitInterval} (h : a < b) : unitInterval.symm b < unitInterval.symm a := by
  change ((unitInterval.symm b : unitInterval) : ℝ) < (unitInterval.symm a : unitInterval)
  rw [symm_val, symm_val]
  have : (a : ℝ) < b := h
  linarith


end OMA.S_mo_343762

open OMA.S_mo_343762

theorem OMA.solution : type_of% @OMA.S_mo_343762.main := by
  refine ⟨pp, qq, reg_pp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    by_contra hne
    push Not at hne
    have hab' : (a : ℝ) < b := hab
    obtain ⟨c, h1, h2, h3⟩ := reg_real (1 - b) (1 - a) (by linarith [b.2.2]) (by linarith)
      (by linarith [a.2.1])
    have hc1 := hne ⟨1 - c, by linarith [a.2.1], by linarith [b.2.2]⟩ ⟨by
      show (a : ℝ) ≤ 1 - c; linarith, by show 1 - c ≤ (b : ℝ); linarith⟩
    have hb1 := hne b ⟨hab.le, le_rfl⟩
    rw [qq_apply, qq_apply] at hc1 hb1
    simp only [sub_sub_cancel] at hc1
    exact h3 (hc1.trans hb1.symm)
  · rw [qq_apply]; change P 0 = P (1 - 0)
    rw [sub_zero, P1 (show (0:ℝ) ≤ 1/4 by norm_num), P4 (show (3/4:ℝ) ≤ 1 by norm_num)]; norm_num
  · rw [qq_apply]; change P 1 = P (1 - 1)
    rw [sub_self, P1 (show (0:ℝ) ≤ 1/4 by norm_num), P4 (show (3/4:ℝ) ≤ 1 by norm_num)]; norm_num
  · ext y
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨unitInterval.symm t, qq_symm t⟩
    · rintro ⟨t, rfl⟩; exact ⟨unitInterval.symm t, pp_symm t⟩
  · intro y
    exact ⟨{ toFun := fun t => ⟨unitInterval.symm t.1, by rw [qq_symm]; exact t.2⟩
             invFun := fun t => ⟨unitInterval.symm t.1, by rw [pp_symm]; exact t.2⟩
             left_inv := fun t => by simp
             right_inv := fun t => by simp }⟩
  · intro a b hab
    obtain ⟨c, d, hcd, h1, h2⟩ := key a b hab
    exact ⟨unitInterval.symm d, unitInterval.symm c, symm_lt hcd, by rw [qq_symm, h2],
      by rw [qq_symm, h1]⟩
  · intro a b hab
    obtain ⟨c, d, hcd, h1, h2⟩ := key _ _ (symm_lt hab)
    exact ⟨c, d, hcd, by rw [h1, pp_symm], by rw [h2, pp_symm]⟩
  · rintro ⟨e, he, hpe⟩
    have hv : ∀ t : unitInterval, P t = P (1 - (e t : ℝ)) := fun t => by
      have := hpe t; rw [qq_apply] at this; exact this
    let t1 : unitInterval := ⟨1/4, by norm_num, by norm_num⟩
    let t2 : unitInterval := ⟨1/2, by norm_num, by norm_num⟩
    let t3 : unitInterval := ⟨3/4, by norm_num, by norm_num⟩
    have h12 : e t1 < e t2 := he (show t1 < t2 by show (1/4 : ℝ) < 1/2; norm_num)
    have h23 : e t2 < e t3 := he (show t2 < t3 by show (1/2 : ℝ) < 3/4; norm_num)
    have h12' : (e t1 : ℝ) < e t2 := h12
    have h23' : (e t2 : ℝ) < e t3 := h23
    have v1 := hv t1
    have v2 := hv t2
    have v3 := hv t3
    have e3le : (e t3 : ℝ) ≤ 1 := (e t3).2.2
    have e1 : (e t1 : ℝ) = 3 / 4 := by
      have hP : P (1 - (e t1 : ℝ)) = 3 := by
        rw [← v1]; change P (1/4) = 3; rw [P1 (by norm_num)]; norm_num
      have := P_three (by linarith [(e t1).2.2]) (by linarith [(e t1).2.1]) hP
      linarith
    have hs3 : P (1 - (e t3 : ℝ)) = 12 * (1 - (e t3 : ℝ)) := P1 (by linarith)
    have hs2 : P (1 - (e t2 : ℝ)) = 12 * (1 - (e t2 : ℝ)) := P1 (by linarith)
    have p3 : P (3/4 : ℝ) = 2 := by rw [P3 (by norm_num) (by norm_num)]; norm_num
    have p2 : P (1/2 : ℝ) = 1 := by rw [P3 (by norm_num) (by norm_num)]; norm_num
    change P (3/4 : ℝ) = _ at v3
    change P (1/2 : ℝ) = _ at v2
    rw [p3, hs3] at v3
    rw [p2, hs2] at v2
    linarith
