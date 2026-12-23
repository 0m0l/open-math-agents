import Mathlib

/-!
Source: https://mathoverflow.net/questions/389264

The question asks whether the simultaneous primal and dual Newton updates for an
augmented Lagrangian converge globally. A fixed positive step size may be chosen
for the problem before the initial point is chosen. Vectors are in Cartesian
coordinates. J is the Jacobian with constraints as rows, so the matrix in the
dual update is J H Jᵀ, with H the primal Hessian exactly as displayed in the
question. Coordinate derivative conditions specify the gradient, Hessian and
Jacobian. Multiplying each update by its invertible matrix avoids division.
We include the favorable case of positive definite update matrices and an
attained constrained minimum with a stationary multiplier. The question also
asks about arbitrary positive semidefinite preconditioners. The same failure
already occurs with the positive definite Newton preconditioners.
The counterexample is f(y, z) = sqrt(1 + z^2) + y^2/2 with constraint y = 0
and penalty 1. The free coordinate follows z ↦ (1 - α(1 + z^2)) z, which is
the classical failure of pure Newton steps with a fixed step size on
sqrt(1 + z^2). Only fixed step sizes are covered: line searches and
local convergence are not addressed.
MathOverflow has no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_389264

open Filter Matrix
open scoped Topology

abbrev Vec (n : ℕ) := Fin n → ℝ

def shift {n : ℕ} (x : Vec n) (i : Fin n) (t : ℝ) : Vec n :=
  Function.update x i (x i + t)

noncomputable def lagrangian {n m : ℕ} (f : Vec n → ℝ) (h : Vec n → Vec m)
    (μ : ℝ) (x : Vec n) (p : Vec m) : ℝ :=
  f x + (∑ j, p j * h x j) + μ / 2 * ∑ j, (h x j) ^ 2

def derivatives {n m : ℕ} (f : Vec n → ℝ) (h : Vec n → Vec m) (μ : ℝ)
    (g : Vec n → Vec m → Vec n)
    (H : Vec n → Vec m → Matrix (Fin n) (Fin n) ℝ)
    (J : Vec n → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ x p i, HasDerivAt (fun t => lagrangian f h μ (shift x i t) p) (g x p i) 0) ∧
  (∀ x p i j, HasDerivAt (fun t => g (shift x j t) p i) (H x p i j) 0) ∧
  (∀ x j i, HasDerivAt (fun t => h (shift x i t) j) (J x j i) 0)

theorem main : ∀ (n m : ℕ) (f : Vec n → ℝ) (h : Vec n → Vec m) (μ : ℝ),
    0 < μ → ContDiff ℝ 2 f → ContDiff ℝ 2 h →
    ∀ (g : Vec n → Vec m → Vec n) (H : Vec n → Vec m → Matrix (Fin n) (Fin n) ℝ)
      (J : Vec n → Matrix (Fin m) (Fin n) ℝ),
    derivatives f h μ g H J →
    (∀ x p, (H x p).PosDef ∧ ((J x) * H x p * (J x).transpose).PosDef) →
    (∃ x p, h x = 0 ∧ g x p = 0 ∧ ∀ y, h y = 0 → f x ≤ f y) →
    ∃ α : ℝ, 0 < α ∧ ∀ (x₀ : Vec n) (p₀ : Vec m),
      ∃ (x : ℕ → Vec n) (p : ℕ → Vec m), x 0 = x₀ ∧ p 0 = p₀ ∧
        (∀ k, (H (x k) (p k)) *ᵥ (x (k+1) - x k) = -α • g (x k) (p k) ∧
          ((J (x k)) * H (x k) (p k) * (J (x k)).transpose) *ᵥ (p (k+1) - p k) =
            α • h (x k)) ∧
        ∃ u v, h u = 0 ∧ g u v = 0 ∧ (∀ y, h y = 0 → f u ≤ f y) ∧
          Tendsto x atTop (𝓝 u) ∧ Tendsto p atTop (𝓝 v) := by
  sorry

end OMA.S_mo_389264
