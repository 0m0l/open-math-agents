import OMAStatements.S_mo_373642
import Mathlib

namespace OMA.MO373642

open OMA.S_mo_373642

open OMA.S_mo_373642

theorem main' : 
    (∀ u : List Nat, coeff u (y7 ++ [a]) = coeff u [[7]] ∧
      coeff u (y13 ++ [b]) = coeff u [[13]]) ∧
    a.sum = 7 ∧ b.sum = 13 ∧
    admissible a = true ∧ admissible b = true ∧
    admissible (a ++ a ++ a ++ a) = false ∧ admissible (b ++ b) = false ∧
    mixed y7 [1,1,1] [1,1,1,1] = 1 ∧
    mixed y13 [1,3] [9] = 1
    := by
  have key : ∀ (u x y : List Nat), OMA.S_mo_373642.coeff u [x, y, y] = OMA.S_mo_373642.coeff u [x] := by
    intro u x y
    unfold OMA.S_mo_373642.coeff
    by_cases hx : x = u <;> by_cases hy : y = u <;> simp [hx, hy]
  refine ⟨fun u => ⟨key u [7] OMA.S_mo_373642.a, key u [13] OMA.S_mo_373642.b⟩, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end OMA.MO373642

theorem OMA.solution : type_of% @OMA.S_mo_373642.main := by
  exact OMA.MO373642.main'
