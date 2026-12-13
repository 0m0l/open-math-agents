import OMAStatements.S_mo_381772
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381772.main := by
  intro x y p q
  refine Ideal.mem_span_pair.2 ⟨3 * x, -2, ?_⟩
  simp only [x, y, p, q]
  ring
