import OMAStatements.S_mo_309177
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_309177.main := by
  intro x
  split_ifs with h
  · apply Set.eq_empty_of_forall_notMem
    intro z hz
    have hz' : z ^ 2 - 1 ≤ x := hz
    nlinarith [sq_nonneg z]
  · ext z
    have h0 : 0 ≤ x + 1 := by linarith [not_lt.mp h]
    show z ^ 2 - 1 ≤ x ↔ z ∈ Set.Icc (-Real.sqrt (x + 1)) (Real.sqrt (x + 1))
    rw [Set.mem_Icc, ← Real.sq_le h0]
    constructor <;> intro h' <;> linarith
