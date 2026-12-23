import OMAStatements.S_mo_420930
import Mathlib

/-- Transport of structure: every identity reduces to the corresponding ring or algebra identity in `A` after cancelling `W.symm ∘ W`. -/
theorem OMA.solution : type_of% @OMA.S_mo_420930.main := by
  intro k A B _ _ _ _ _ W star oneB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    simp [star, mul_assoc]
  · intro x
    simp [star, oneB]
  · intro x y z
    simp [star, mul_add, add_mul]
  · intro c x y
    simp [star]
  · intro a b
    simp [star]
