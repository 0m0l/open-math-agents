import Mathlib

/-!
# The 2 by 2 case of the signed off-diagonal mass

Source: Jerry Jiannan Lu, MathOverflow 234889 (2016),
https://mathoverflow.net/questions/234889/closed-form-solution-of-a-linear-programming-question.
The source asks for sharp bounds on the signed off-diagonal mass of a probability
matrix with prescribed marginals.  Its explicit J = 2 calculation says that the
quantity is determined by the marginals.  This formalizes that finite proposition,
without asserting the open general-J closed form.
-/
namespace OMA.S_mo_234889

abbrev Mat := Fin 2 → Fin 2 → ℝ

def IsProbabilityMatrix (P : Mat) : Prop :=
  (∀ i j, 0 ≤ P i j ∧ P i j ≤ 1) ∧
    P 0 0 + P 0 1 + P 1 0 + P 1 1 = 1

def delta (P : Mat) : ℝ := P 1 0 - P 0 1

def rowSum (P : Mat) (i : Fin 2) : ℝ := P i 0 + P i 1

def colSum (P : Mat) (j : Fin 2) : ℝ := P 0 j + P 1 j

/-- The explicit J = 2 identity stated in the source question. -/
theorem main : ∀ P : Mat, IsProbabilityMatrix P →
    delta P = colSum P 0 - rowSum P 0 ∧
    delta P = rowSum P 1 - colSum P 1 ∧
    delta P = min (colSum P 0 - rowSum P 0)
      (rowSum P 1 - colSum P 1) := by sorry

end OMA.S_mo_234889
