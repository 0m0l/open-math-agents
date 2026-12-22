import OMAStatements.S_mo_326956
import Mathlib.Analysis.Complex.Polynomial.Basic

open CategoryTheory OMA.S_mo_326956

theorem OMA.solution : type_of% @OMA.S_mo_326956.main := by
  intro G _ _ V W _ _
  have hpos : (Nat.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := G)).ne'
  letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hpos
  simpa using FDRep.char_orthonormal V W
