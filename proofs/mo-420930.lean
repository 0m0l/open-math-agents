import OMAStatements.S_mo_420930
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Module.Equiv.Defs

theorem OMA.solution : type_of% @OMA.S_mo_420930.main := by
  intro k A B _ _ _ _ _ W
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    simp [mul_assoc]
  · intro x
    simp
  · intro x y z
    simp [mul_add, add_mul]
  · intro c x y
    simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  · intro a b
    simp
