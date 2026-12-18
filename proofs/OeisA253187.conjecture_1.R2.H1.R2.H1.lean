import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R2
import Mathlib

/-! Step OeisA253187.conjecture_1.R2.H1.R2.H1: hypothesis H1 of reduction
OeisA253187.conjecture_1.R2.H1.R2
Credit: @nunukim
Every element of `ZMod p` is a sum of two squares; apply this to `d / 2` and take `c = 0`. -/

theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R2_H1_R2.H1 := by
  intro d _ _ _ p hp hp6
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp6 (h'.trans (by norm_num))
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p ((d : ZMod p) / 2)
  have hd : 2 * (a ^ 2 + b ^ 2) = (d : ZMod p) := by
    rw [hab]
    field_simp
  refine ⟨(a.val : ℤ), (b.val : ℤ), 0, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  linear_combination hd
