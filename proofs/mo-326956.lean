import OMAStatements.S_mo_326956
import Mathlib.Analysis.Complex.Polynomial.Basic

theorem OMA.solution : type_of% @OMA.S_mo_326956.main := by
  intro G _ _ V W _ _
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  simpa using FDRep.char_orthonormal V W
