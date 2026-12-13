import OMAStatements.S_arxiv_2211_00570
import Mathlib

open OMA.S_arxiv_2211_00570

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00570.main := by
  intro r hr n
  have hn : n ≠ 0 := by
    simp only [n]; exact Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro τ; funext p q
    simp only [meridian, thetaSection]
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  · intro f p q
    simp only [meridian, longitude]
    rw [← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    field_simp; ring
