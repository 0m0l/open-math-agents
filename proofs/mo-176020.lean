import OMAStatements.S_mo_176020
import Mathlib

open OMA.S_mo_176020

theorem OMA.solution : type_of% @OMA.S_mo_176020.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, hasDerivAt_id (0 : ℂ), ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [F]
    · simpa [F] using (hasDerivAt_id (0 : ℂ)).mul_const t
    · simpa [F] using (hasDerivAt_id (0 : ℂ)).mul_const (t^2)
  · intro u t
    change u * (u * t^2) = (u*t)^2
    ring
  · intro x y z
    refine ⟨(z-y)/2, x-z, (z+y)/2, ?_, ?_, ?_⟩ <;> ring
