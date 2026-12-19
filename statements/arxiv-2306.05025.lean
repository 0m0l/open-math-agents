import Mathlib

/-!
# The Jacobi continued fraction from elliptic-curve multiples

Paul Barry, *Integer sequences from elliptic curves*, Conjecture 4,
https://arxiv.org/abs/2306.05025v2.
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_2306_05025

open PowerSeries

def curve (a b c d : ℤ) : WeierstrassCurve.Affine ℚ :=
  ⟨a, c, b, d, 0⟩

def basePoint (a b c d : ℤ) (h : (curve a b c d).Δ ≠ 0) :
    (curve a b c d).Point :=
  .some 0 0 ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero h).mp
    (by rw [WeierstrassCurve.Affine.equation_iff]; simp [curve]))

/-- The affine coordinates of the multiples, with the paper's zero index convention. -/
def Coordinates {W : WeierstrassCurve.Affine ℚ} (P : W.Point)
    (x y : ℕ → ℚ) : Prop :=
  x 0 = 0 ∧ y 0 = 0 ∧ ∀ n, 0 < n →
    ∃ h : W.Nonsingular (x n) (y n), n • P = .some (x n) (y n) h

def A (a b c d : ℚ) : ℚ :=
  a^2*b^2*(d+1)^2 - 2*a*b*(2*b^4+b^2*c*(d+1)-(d+1)^3) +
    b^4*(c^2-4*(2*d+1)) - 2*b^2*c*(d+1)^2 + (d+1)^4

def B (a b c d : ℚ) : ℚ :=
  2*(a^2*b^2*(d+1) + a*b*(3*(d+1)^2-b^2*c) -
    2*(b^4+b^2*c*(d+1)-(d+1)^3))

def D (a b _c d : ℚ) : ℚ := 2*(a*b+2*(d+1))

def quadratic (a b c d : ℚ) : ℚ :=
  a^2*b^2 + 6*a*b*(d+1) - 2*(b^2*c-3*(d+1)^2)

def F (a b c d : ℚ) : ℚ := -(a*b*(d+1)+2*b^4-b^2*c+(d+1)^2)

def G (a b _c d : ℚ) : ℚ := 2*(b^4-d-1)-a*b

noncomputable def radicand (a b c d : ℚ) : PowerSeries ℚ :=
  C (A a b c d) * X^4 + C (B a b c d) * X^3 + C (quadratic a b c d) * X^2 +
    C (D a b c d) * X + 1

/-- The displayed formula for `αₙ`, with rational division. A zero Jacobi
numerator makes the subsequent tail irrelevant. -/
def alpha (b d : ℚ) (x y : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => -1
  | n + 2 => b * y (n + 1) / x (n + 1) - (d + 1)

/-- The coefficient at depth `n` is the paper's `βₙ₊₁`. -/
def beta (b : ℚ) (x : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => -b^2 * x (n + 1)

/-- The reciprocal equations encode the successive tails of the formal Jacobi fraction. -/
def IsJacobiFraction (b d : ℚ) (x y : ℕ → ℚ)
    (tail : ℕ → PowerSeries ℚ) : Prop :=
  ∀ n, tail n * (1 - C (alpha b d x y n) * X -
    C (beta b x n) * X^2 * tail (n + 1)) = 1

/-- Conjecture 4, using `(xₙ,yₙ)` at the multiple `n(0,0)` as stated in §3.
The equality with the generating function is cross-multiplied, and the square
root is the formal power series with constant coefficient one. -/
theorem main :
    ∀ (a b c d : ℤ) (h : (curve a b c d).Δ ≠ 0), b ≠ 0 →
      ∀ x y : ℕ → ℚ, Coordinates (basePoint a b c d h) x y →
      ∃ (s : PowerSeries ℚ) (tail : ℕ → PowerSeries ℚ),
        constantCoeff s = 1 ∧ s^2 = radicand a b c d ∧
        IsJacobiFraction b d x y tail ∧
        tail 0 * (s + C (F a b c d) * X^2 + C (G a b c d) * X - 1) =
          C (2 * (b : ℚ)^4) * X := by
  sorry

end OMA.S_arxiv_2306_05025
