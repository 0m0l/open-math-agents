import OMAStatements.S_mo_108903
import Mathlib.Data.Rat.Cast.Order

open OMA.S_mo_108903

theorem OMA.solution : type_of% @OMA.S_mo_108903.main := by
  rintro L _ ⟨f⟩ d hd ⟨α, hα⟩
  have h := congrArg f hα
  rw [map_pow, map_neg, map_ratCast] at h
  have hd' : (0 : ℝ) < (d : ℝ) := Rat.cast_pos.mpr hd
  exact (not_lt_of_ge (sq_nonneg (f α))) (h ▸ neg_lt_zero.mpr hd')
