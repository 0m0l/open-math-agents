import OMAStatements.S_mo_421032
import Mathlib

open OMA.S_mo_421032 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421032.main) := by
  rintro ⟨s, f, -, hm, h1, h⟩
  have h0 := h 0
  simp [zipfMass] at h0
  replace h0 := (lintegral_eq_zero_iff' (by fun_prop)).1 h0
  rw [lintegral_congr_ae (h0.mono fun l hl => (by simp at hl; exact hl.resolve_left (not_le.2 (Real.exp_pos _)) : f l = 0))] at h1
  simp at h1
