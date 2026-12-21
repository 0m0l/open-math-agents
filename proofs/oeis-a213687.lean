import OMAStatements.S_oeis_a213687
import Mathlib

open OMA.S_oeis_a213687

theorem OMA.solution : type_of% @OMA.S_oeis_a213687.main := by
  intro k t
  have hpos : 0 < esValue k t := by
    unfold esValue
    omega
  constructor
  · exact hpos
  · have h1 : (esValue k t : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    have h2 : (1 + k : ℚ) ≠ 0 := by positivity
    have h3 : (2 * t + 1 : ℚ) ≠ 0 := by positivity
    unfold esValue
    push_cast
    field_simp
    ring
