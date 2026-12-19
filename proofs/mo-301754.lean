import OMAStatements.S_mo_301754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have h1a : (0:ℝ) < 1 + a := by linarith
  constructor
  · intro h
    rcases le_or_gt 0 (g + w) with hgw | hgw
    · rw [max_eq_right hgw] at h
      have hfg : 0 ≤ f + g := by nlinarith
      rw [if_pos hfg, eq_div_iff h1a.ne']
      linarith
    · rw [max_eq_left hgw.le] at h
      have hfg : ¬ 0 ≤ f + g := by intro hh; linarith
      rw [if_neg hfg]
      linarith
  · intro h
    split_ifs at h with hfg
    · have hw : w * (1 + a) = f - a * g := by rw [h]; field_simp
      have hgw : 0 ≤ g + w := by nlinarith
      rw [max_eq_right hgw]
      linarith
    · subst h
      rw [max_eq_left (by linarith)]
      ring
