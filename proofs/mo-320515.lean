import OMAStatements.S_mo_320515
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_320515.main := by
  intro B l inst A ζ hζ h
  rw [Matrix.charpoly_map, Polynomial.IsRoot, Polynomial.eval_map] at h
  have hx : aeval ζ A.charpoly = 0 := h
  have hp := Nat.pos_of_ne_zero (NeZero.ne l)
  have hd := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp) hx
  rw [← Polynomial.cyclotomic_eq_minpoly hζ hp] at hd
  have hh := Polynomial.natDegree_le_of_dvd hd A.charpoly_monic.ne_zero
  rw [Polynomial.natDegree_cyclotomic] at hh
  simpa [Matrix.charpoly_natDegree_eq_dim] using hh
