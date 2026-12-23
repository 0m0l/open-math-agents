import OMAStatements.S_mo_297758
import Mathlib

/-!
Direct entrywise computation of the three commutators of 2x2 complex matrices,
using I * I = -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_297758.main := by
  intro X Y Z
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [X, Y, Z] <;> ring_nf <;> simp [Complex.I_sq]
