import Mathlib

/-!
# MathOverflow 277481: A curvature description for center condition for quadratic vector field

Source: https://mathoverflow.net/questions/277481
Credit: @YevhenDiachenko0

For a planar vector field `V = P ∂x + Q ∂y` with `P, Q ∈ ℝ[x,y]` of degree 2 and
`P(0,0) = Q(0,0) = 0`, let `W = x ∂x + y ∂y`, `ψ = (y dx - x dy)/(x²+y²)` and
`C = {y P - x Q = 0}`. On `ℝ² \ C` consider the Riemannian metric for which
`{V/ψ(V), W/(x²+y²)}` is an orthonormal frame. The question asks whether `V` has a center at the
origin if and only if the Gaussian curvature of this metric vanishes (on `ℝ² \ C`).

Conventions. `ℝ[x,y]` is `MvPolynomial (Fin 2) ℝ` (`x = X 0`, `y = X 1`); "degree 2" is read
literally as total degree exactly 2 for both `P` and `Q`. If `M` is the matrix with columns
`e₁ = V/ψ(V) = (a, c)` and `e₂ = W/(x²+y²) = (b, d)`, the metric making `e₁, e₂` orthonormal has
coefficient matrix `(M⁻¹)ᵀ M⁻¹`, i.e. `E = (c²+d²)/δ²`, `F = -(ac+bd)/δ²`, `G = (a²+b²)/δ²` with
`δ = ad - bc`. The Gaussian curvature is given by the Brioschi formula in the coordinates `(x, y)`,
partial derivatives being derivatives along the coordinate lines. A center is a singular point
surrounded by a band of closed orbits (standard definition): some punctured disc around `0`
consists of regular points each lying on a nonconstant periodic trajectory of `x' = P, y' = Q`.
-/

namespace OMA.S_mo_277481

open MvPolynomial

/-- Value of a polynomial in `ℝ[x,y]` at the point `p = (x, y)`. -/
noncomputable def ev (P : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ :=
  eval ![p.1, p.2] P

/-- `ψ(V) = (y P - x Q)/(x² + y²)`. -/
noncomputable def psiV (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.2 * ev P p - p.1 * ev Q p) / (p.1 ^ 2 + p.2 ^ 2)

/-- First frame vector `e₁ = V/ψ(V) = (fa, fc)`. -/
noncomputable def fa (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ := ev P p / psiV P Q p

noncomputable def fc (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ := ev Q p / psiV P Q p

/-- Second frame vector `e₂ = W/(x²+y²) = (fb, fd)`. -/
noncomputable def fb (p : ℝ × ℝ) : ℝ := p.1 / (p.1 ^ 2 + p.2 ^ 2)

noncomputable def fd (p : ℝ × ℝ) : ℝ := p.2 / (p.1 ^ 2 + p.2 ^ 2)

/-- Determinant of the frame matrix `M = !![fa, fb; fc, fd]`. -/
noncomputable def fdet (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ :=
  fa P Q p * fd p - fb p * fc P Q p

/-- Coefficient `E = g(∂x, ∂x)` of the metric `(M⁻¹)ᵀ M⁻¹` with orthonormal frame `e₁, e₂`. -/
noncomputable def metE (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ :=
  (fc P Q p ^ 2 + fd p ^ 2) / fdet P Q p ^ 2

/-- Coefficient `F = g(∂x, ∂y)`. -/
noncomputable def metF (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ :=
  -(fa P Q p * fc P Q p + fb p * fd p) / fdet P Q p ^ 2

/-- Coefficient `G = g(∂y, ∂y)`. -/
noncomputable def metG (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ :=
  (fa P Q p ^ 2 + fb p ^ 2) / fdet P Q p ^ 2

/-- Partial derivative in `x`. -/
noncomputable def dx (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun t => f (t, p.2)) p.1

/-- Partial derivative in `y`. -/
noncomputable def dy (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun t => f (p.1, t)) p.2

/-- Gaussian curvature of `E dx² + 2F dx dy + G dy²` at `p` (Brioschi formula). -/
noncomputable def gaussCurv (E F G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (Matrix.det !![-dy (dy E) p / 2 + dx (dy F) p - dx (dx G) p / 2, dx E p / 2,
        dx F p - dy E p / 2;
      dy F p - dx G p / 2, E p, F p;
      dy G p / 2, F p, G p] -
    Matrix.det !![0, dy E p / 2, dx G p / 2;
      dy E p / 2, E p, F p;
      dx G p / 2, F p, G p]) / (E p * G p - F p ^ 2) ^ 2

/-- `γ` is a trajectory of `x' = P(x,y), y' = Q(x,y)`. -/
def IsTrajectory (P Q : MvPolynomial (Fin 2) ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t, HasDerivAt γ (ev P (γ t), ev Q (γ t)) t

/-- The origin is a center: every point of some punctured disc around `0` is a regular point
lying on a periodic trajectory (hence on a closed orbit). -/
def IsCenter (P Q : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∃ ε > 0, ∀ p : ℝ × ℝ, p ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < ε ^ 2 →
    (ev P p, ev Q p) ≠ 0 ∧
      ∃ γ : ℝ → ℝ × ℝ, ∃ T > 0, γ 0 = p ∧ (∀ t, γ (t + T) = γ t) ∧ IsTrajectory P Q γ

theorem main : ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree = 2 → Q.totalDegree = 2 →
    ev P 0 = 0 → ev Q 0 = 0 →
    (IsCenter P Q ↔ ∀ p : ℝ × ℝ, p.2 * ev P p - p.1 * ev Q p ≠ 0 →
      gaussCurv (metE P Q) (metF P Q) (metG P Q) p = 0) := by
  sorry

end OMA.S_mo_277481
