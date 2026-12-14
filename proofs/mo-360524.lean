import OMAStatements.S_mo_360524
import Mathlib

open OMA.S_mo_360524

theorem OMA.mo360524_opt (x y : ℝ) (a b : ℚ) :
    opt x y a b = x * y - (x - a) * (y - b) := by
  simp only [opt, Rat.cast_mul, Rat.smul_def]
  ring

theorem OMA.mo360524_lower_lt {x y t : ℝ} (h : lower x y t) : t < x * y := by
  obtain ⟨a, b, hab, rfl⟩ := h
  rw [OMA.mo360524_opt]
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]
  · nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]

theorem OMA.mo360524_upper_gt {x y t : ℝ} (h : upper x y t) : x * y < t := by
  obtain ⟨a, b, hab, rfl⟩ := h
  rw [OMA.mo360524_opt]
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]
  · nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]

theorem OMA.mo360524_lower_approx (x y w : ℝ) (hw : w < x * y) : ∃ t, lower x y t ∧ w < t := by
  set δ := min 1 (x * y - w) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ x * y - w := min_le_right _ _
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - δ < x by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show y - δ < y by linarith)
  refine ⟨opt x y a b, ⟨a, b, Or.inl ⟨ha2, hb2⟩, rfl⟩, ?_⟩
  rw [OMA.mo360524_opt]
  have h1 : (x - a) * (y - b) < δ * δ :=
    mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

theorem OMA.mo360524_upper_approx (x y w : ℝ) (hw : x * y < w) : ∃ t, upper x y t ∧ t < w := by
  set δ := min 1 (w - x * y) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ w - x * y := min_le_right _ _
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - δ < x by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show y < y + δ by linarith)
  refine ⟨opt x y a b, ⟨a, b, Or.inl ⟨ha2, hb1⟩, rfl⟩, ?_⟩
  rw [OMA.mo360524_opt]
  have h1 : (x - a) * (b - y) < δ * δ :=
    mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

theorem OMA.mo360524_eq (x y : ℝ) : conwayMul x y = x * y := by
  unfold conwayMul
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · obtain ⟨t, ht, -⟩ := OMA.mo360524_lower_approx x y (x * y - 1) (by linarith)
    exact ⟨t, ht⟩
  · intro t ht
    exact (OMA.mo360524_lower_lt ht).le
  · intro w hw
    obtain ⟨t, ht, hwt⟩ := OMA.mo360524_lower_approx x y w hw
    exact ⟨t, ht, hwt⟩

theorem OMA.mo360524_rep (x y : ℝ) : Represents x y (x * y) := by
  intro q
  constructor
  · constructor
    · intro hq
      exact OMA.mo360524_lower_approx x y q hq
    · rintro ⟨t, ht, hqt⟩
      exact lt_trans hqt (OMA.mo360524_lower_lt ht)
  · constructor
    · intro hq
      exact OMA.mo360524_upper_approx x y q hq
    · rintro ⟨t, ht, htq⟩
      exact lt_trans (OMA.mo360524_upper_gt ht) htq

theorem OMA.solution : type_of% @OMA.S_mo_360524.main := by
  refine ⟨fun x y => ?_, fun x y z => ?_, fun x y z => ?_⟩
  · rw [OMA.mo360524_eq]
    exact OMA.mo360524_rep x y
  · rw [OMA.mo360524_eq]
    constructor
    · intro hz
      have hr := OMA.mo360524_rep x y
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
        have := ((hz q).1.mpr ((hr q).1.mp hq2))
        linarith
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
        have := ((hz q).2.mpr ((hr q).2.mp hq1))
        linarith
    · rintro rfl
      exact OMA.mo360524_rep x y
  · rw [OMA.mo360524_eq, OMA.mo360524_eq, OMA.mo360524_eq, OMA.mo360524_eq, mul_assoc]
