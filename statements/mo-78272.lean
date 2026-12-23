import Mathlib

namespace OMA.S_mo_78272

def Q (x : Fin 4 → ℝ) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2

def J : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0;
     1,  0, 0, 0;
     0,  0, 0, -1;
     0,  0, 1,  0]

def isSO22 (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  A.det = 1 ∧ ∀ x : Fin 4 → ℝ, Q (A.mulVec x) = Q x

theorem main :
    (∃ M : Matrix (Fin 4) (Fin 4) ℝ, isSO22 M ∧ M * J ≠ J * M) ∧
    (∀ R : ℝ, 0 < R → ∀ x y : Fin 4 → ℝ,
      Q x = -(R ^ 2) → Q y = -(R ^ 2) →
      ∃ A : Matrix (Fin 4) (Fin 4) ℝ, isSO22 A ∧ A * J = J * A ∧ A.mulVec x = y) := by
  sorry

end OMA.S_mo_78272
