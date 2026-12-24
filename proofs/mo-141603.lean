import OMAStatements.S_mo_141603
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_141603.main := by
  refine ⟨?_, ?_, ?_, zero_ne_one⟩
  · unfold OMA.S_mo_141603.F
    fun_prop
  · simp [OMA.S_mo_141603.F]
  · simp [OMA.S_mo_141603.F, Complex.sin_two_pi]
