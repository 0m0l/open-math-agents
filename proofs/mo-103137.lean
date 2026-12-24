import OMAStatements.S_mo_103137
import Mathlib

open OMA.S_mo_103137

theorem OMA.solution : type_of% @OMA.S_mo_103137.main := by
  intro n hn a b ha hab
  let h := fun i : ℤ => if i % 2 = 0 then a else b
  refine ⟨h, ?_, ?_, ?_⟩
  · intro i
    simp [h]
  · intro i
    simp [h]
  · intro t i
    have e (k : ℤ) : h (i-k) = h (i+k) := by
      simp only [h, show (i-k)%2 = (i+k)%2 by omega]
    simp [rhs,d1,d3,e]
