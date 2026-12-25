import Mathlib

/-!
Source: https://mathoverflow.net/questions/77507
Credit: @Kay0k1

Three-strand matrix model: the unreduced Burau blocks obey the braid relation and are invertible for unit parameter (given inverse). No identification with an F1 group.
-/

namespace OMA.S_mo_77507

theorem main :
  ∀ (R : Type) [CommRing R] (t u : R), t*u = 1 →
    let A : Matrix (Fin 3) (Fin 3) R := !![1-t,t,0;1,0,0;0,0,1]
    let B : Matrix (Fin 3) (Fin 3) R := !![1,0,0;0,1-t,t;0,1,0]
    A*B*A = B*A*B ∧ A.det * (-u) = 1 ∧ B.det * (-u) = 1 := by
  sorry

end OMA.S_mo_77507
