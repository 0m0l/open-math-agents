import OMAStatements.S_mo_426245
import Mathlib

open OMA.S_mo_426245 in
theorem OMA.solution : type_of% @OMA.S_mo_426245.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have key : ∀ x y z w : F,
        (if x = y ∧ y = z then η else 0) + (if x = y ∧ y = w then η else 0) +
          (if x + y + z = x + y + w ∧ x + y + w = y then η else 0) =
        (if x = y ∧ y = z then η else 0) + (if x = z ∧ z = w then η else 0) +
          (if x + y + z = x + z + w ∧ x + z + w = z then η else 0) := by
      decide +kernel
    have lin : ∀ x y z w : F,
        (x + y + z) + (x + y + w) + y = (x + y + z) + (x + z + w) + z := by
      decide +kernel
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ ⟨w1, w2⟩
    simp only [o]
    refine Prod.ext (lin x1 y1 z1 w1) ?_
    have h := congrArg₂ (· + ·) (lin x2 y2 z2 w2) (key x1 y1 z1 w1)
    convert h using 1 <;> abel_nf
  · dsimp only
    unfold Distinct3
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩ <;>
      decide +kernel
