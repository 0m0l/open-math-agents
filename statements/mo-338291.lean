import Mathlib

open Polynomial
noncomputable section

/-!
# The `j`-invariant need not descend to an unmarked monogenic cubic ring

Source: https://mathoverflow.net/questions/338291

This addresses the question about interpreting `j` on the cubic-ring side.
The monic cubics below determine isomorphic integral algebras, but their
Weierstrass models are nonsingular and have different `j = c₄^3 / Δ`.
-/

namespace OMA.S_mo_338291

def firstPolynomial : Polynomial ℤ := X ^ 3 - X + C 1
def secondPolynomial : Polynomial ℤ := X ^ 3 - C 2 * X ^ 2 + C 3 * X - C 1

def leftCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 1⟩
def rightCurve : WeierstrassCurve ℚ := ⟨0, -2, 0, 3, -1⟩

theorem main : Nonempty (AdjoinRoot firstPolynomial ≃ₐ[ℤ] AdjoinRoot secondPolynomial) ∧
    leftCurve.Δ ≠ 0 ∧ rightCurve.Δ ≠ 0 ∧
    leftCurve.c₄ ^ 3 / leftCurve.Δ ≠ rightCurve.c₄ ^ 3 / rightCurve.Δ := by
  sorry

end OMA.S_mo_338291
