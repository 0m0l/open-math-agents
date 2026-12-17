import OMAStatements.S_mo_456404
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456404.main := by
  intro k x y
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only [OMA.S_mo_456404.pairing, OMA.S_mo_456404.reflect, mul_zero, Finset.sum_const_zero,
    neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals first | trivial | ring
