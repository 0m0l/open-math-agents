import Mathlib

/-!
# A flat counterexample to the gradient-Laplacian estimate

Source: https://mathoverflow.net/questions/462340

Use the complete flat quotient of Euclidean four-space by translations of length
`L > 0` in the fourth coordinate, that is, `R^3` times a circle of circumference
`L`. The covering coordinates are orthonormal and their transitions are
translations, so the Ricci tensor is zero. A ball about the origin is represented
exactly in the centered half-open fundamental strip by the corresponding
Euclidean ball intersected with the strip. Its Riemannian volume is ordinary
Lebesgue measure on those representatives.

The potential `(x^2-y^2)/8+a*z/4` descends to the quotient and its gradient
never vanishes for `a > 0`. The three nonnegative integrals are expressed using
the extended nonnegative Lebesgue integral.
-/

namespace OMA.S_mo_462340

open Set MeasureTheory
open scoped ENNReal

noncomputable section

abbrev Cover := Fin 4 → ℝ

def cylinderBall (L R : ℝ) : Set Cover :=
  {q | q 3 ∈ Ico (-L / 2) (L / 2) ∧
    q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 < R ^ 2}

def potential (a : ℝ) (q : Cover) : ℝ :=
  (q 0 ^ 2 - q 1 ^ 2) / 8 + a * q 2 / 4

/-- Coordinate differentiation on the Euclidean cover, which commutes with
the translations defining the quotient. -/
def partialDeriv (i : Fin 4) (f : Cover → ℝ) (q : Cover) : ℝ :=
  deriv (fun t : ℝ => f (Function.update q i t)) (q i)

def gradientLength (f : Cover → ℝ) (q : Cover) : ℝ :=
  Real.sqrt (∑ i, partialDeriv i f q ^ 2)

def hessianSq (f : Cover → ℝ) (q : Cover) : ℝ :=
  ∑ i, ∑ j, partialDeriv i (partialDeriv j f) q ^ 2

def laplacian (f : Cover → ℝ) (q : Cover) : ℝ :=
  ∑ i, partialDeriv i (partialDeriv i f) q

/-- For every integer `p >= 2`, the hypotheses can be arbitrarily small
while the integral on the unit ball is finite but at least one. -/
theorem main :
    ∀ (p : ℕ), 2 ≤ p → ∀ ε : ℝ, 0 < ε →
    ∃ L a : ℝ, 0 < L ∧ 0 < a ∧
      (∀ q : Cover, laplacian (potential a) q = 0) ∧
      (∀ q ∈ cylinderBall L 2, 0 < gradientLength (potential a) q ∧
        gradientLength (potential a) q ≤ 1) ∧
      (∫⁻ q in cylinderBall L 2, ENNReal.ofReal |gradientLength (potential a) q - 1|)
        < ENNReal.ofReal ε ∧
      (∫⁻ q in cylinderBall L 2, ENNReal.ofReal (hessianSq (potential a) q ^ p))
        < ENNReal.ofReal ε ∧
      (1 ≤ ∫⁻ q in cylinderBall L 1,
        ENNReal.ofReal (laplacian (gradientLength (potential a)) q ^ p)) ∧
      (∫⁻ q in cylinderBall L 1,
        ENNReal.ofReal (laplacian (gradientLength (potential a)) q ^ p)) < ⊤ := by sorry

end
end OMA.S_mo_462340
