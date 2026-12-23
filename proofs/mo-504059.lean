import OMAStatements.S_mo_504059
import Mathlib

open OMA.S_mo_504059

noncomputable def oma504059_P : LatticeComplex where
  cells := {(0, 0), (1, 1), (0, 1), (3, 3)}
  ordered := by decide
  endpoints := by decide
  commonFace := by decide
  oneDimensional := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504059.main) := by
  intro h
  have hc : ∀ t : ℤ, 0 < t →
      (Polynomial.X + 2 : Polynomial ℤ).eval t = ((latticePoints oma504059_P t).card : ℤ) := by
    intro t ht
    have e : latticePoints oma504059_P t = insert (3 * t) (Finset.Icc 0 t) := by
      ext x
      simp [latticePoints, oma504059_P]
      omega
    have hn : 3 * t ∉ Finset.Icc 0 t := by
      simp
      omega
    rw [e, Finset.card_insert_of_notMem hn, Int.card_Icc]
    simp
    omega
  have := h _ _ hc 1 one_pos
  norm_num at this
