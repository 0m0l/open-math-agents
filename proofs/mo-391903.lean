import OMAStatements.S_mo_391903
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_391903

theorem OMA.solution : type_of% @OMA.S_mo_391903.main := by
  intro A _ x y
  refine ⟨fun z => ?_, fun u v => ?_⟩
  · unfold commLeftJMul leftJMul jMul
    noncomm_ring
  · unfold commLeftJMul leftJMul jMul
    noncomm_ring
