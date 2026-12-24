import Mathlib

/-!
# Joining Metrics of Positive Ricci Curvature: Obstructions, Gluing, and Ehrlich Deformation

Source: https://mathoverflow.net/q/323425 (question body and comments).

The question asks whether, given a submanifold `S ⊂ M` with a metric `g_S` of positive
Ricci curvature and a second metric `g̃` of positive Ricci curvature on `M \ S`, one can
construct a metric on `M` with positive Ricci curvature, including the 0-dimensional
case. Comments note: (i) partition-of-unity gluing destroys curvature positivity,
(ii) in dimension 2 positivity forces `χ(M) > 0`, (iii) Hamilton's `S² × ℝ` splitting
has a zero-Ricci direction everywhere, and (iv) in the 0-dimensional case, positive Ricci
at a point with nonnegative Ricci everywhere can be deformed to positive Ricci everywhere
(Ehrlich's theorem).

This statement formalizes the core elementary and analytic facts behind each mechanism:
1. Algebraic convexity vs geometric nonlinearity: pointwise convex combinations of
   positive-definite symmetric matrices remain positive definite, **but** a smooth
   partition-of-unity blend of two strictly superharmonic conformal factors `u₁, u₂`
   (`-u₁'' > 0`, `-u₂'' > 0`, modeling positive curvature `K = -e^{-2u} Δu > 0`) can
   have strictly negative curvature (`-u'' < 0`) at a transition point.
2. Dimension-2 sign integral: if `K : [0, 1] → ℝ` is continuous and strictly positive
   outside a single point `x₀ ∈ [0, 1]`, then `∫₀¹ K(x) dx > 0` (the 1D prototype of
   `∫_M K dA > 0` giving `χ(M) > 0`).
3. Hamilton's 3D splitting model `S² × ℝ`: the product Ricci matrix
   `diag(K, K, 0)` with `K > 0` is positive semidefinite with strictly positive scalar
   curvature `2 K > 0`, yet admits a nonzero vector `v` with `Ric(v, v) = 0`.
4. 1D/periodic Ehrlich conformal deformation: given any continuous `2π`-periodic
   function `K : ℝ → ℝ` with `K ≥ 0` everywhere and `K(x₀) > 0` at some point `x₀`,
   there exist a `2π`-periodic `C²` function `f : ℝ → ℝ` and `ε₀ > 0` such that
   `K(x) - ε f''(x) > 0` for all `x ∈ ℝ` and all `ε ∈ (0, ε₀)` (the exact periodic
   conformal curvature perturbation `K_{e^{2εf} g} = e^{-2εf} (K - ε Δf)`).

Not formalized here: general Riemannian gluing theorems, Hamilton's 3-manifold theorem,
Ehrlich's theorem in arbitrary dimension `n ≥ 3`, or Wilking's flat-plane obstructions.

Conventions: `Matrix.PosDef` and `Matrix.PosSemidef` represent positive (semi)definite
symmetric bilinear forms; `deriv` denotes 1D derivatives.
`Credit: @yhay81`.
-/

namespace OMA.S_mo_323425

open Real MeasureTheory Matrix

/-- Algebraic convexity, nonlinear gluing failure, dimension-2 positivity integral,
`S² × ℝ` splitting obstruction, and 1D periodic Ehrlich deformation. -/
theorem main :
    -- (1) Convex combinations preserve positive-definite symmetric matrices.
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ),
      A.PosDef → B.PosDef → 0 ≤ t → t ≤ 1 →
      ((1 - t) • A + t • B).PosDef) ∧
    -- (2) Explicit counterexample showing partition-of-unity blending of two strictly
    --     superharmonic conformal factors (`K_i = -e^{-2 u_i} u_i'' > 0`) produces
    --     strictly negative curvature (`K = -e^{-2 u} u'' < 0`).
    (∃ (u1 u2 χ : ℝ → ℝ) (x0 : ℝ),
      ContDiff ℝ 2 u1 ∧ ContDiff ℝ 2 u2 ∧ ContDiff ℝ 2 χ ∧
      (∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x : ℝ, 0 < -Real.exp (-(2 * u1 x)) * deriv (deriv u1) x) ∧
      (∀ x : ℝ, 0 < -Real.exp (-(2 * u2 x)) * deriv (deriv u2) x) ∧
      (let u : ℝ → ℝ := fun x => (1 - χ x) * u1 x + χ x * u2 x; -(Real.exp (-(2 * u x0))) * deriv (deriv u) x0 < 0)) ∧
    -- (3) Dimension-2 Gauss–Bonnet positivity lemma: continuous `K > 0` away from one
    --     point has strictly positive integral.
    (∀ (K : ℝ → ℝ) (x0 : ℝ),
      Continuous K →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ x0 → 0 < K x) →
      0 < ∫ x in (0 : ℝ)..1, K x) ∧
    -- (4) Product `S² × ℝ` Ricci tensor `diag(K, K, 0)` (`K > 0`) is positive semidefinite
    --     with positive scalar curvature `2 K > 0`, yet not positive definite.
    (∀ K : ℝ, 0 < K →
      let Ric : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![K, K, 0]
      Ric.PosSemidef ∧
      0 < Matrix.trace Ric ∧
      ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ dotProduct v (Ric.mulVec v) = 0) ∧
    -- (5) Periodic 1D Ehrlich deformation: nonnegative continuous `2π`-periodic `K` that
    --     is strictly positive at a single point `x₀` can be deformed via `K - ε f''`
    --     with a `2π`-periodic `C²` function `f` to be strictly positive everywhere for
    --     all sufficiently small `ε > 0`.
    (∀ (K : ℝ → ℝ) (x0 : ℝ),
      Continuous K →
      (∀ x : ℝ, K (x + 2 * Real.pi) = K x) →
      (∀ x : ℝ, 0 ≤ K x) →
      0 < K x0 →
      ∃ (f : ℝ → ℝ) (ε0 : ℝ),
        ContDiff ℝ 2 f ∧
        (∀ x : ℝ, f (x + 2 * Real.pi) = f x) ∧
        0 < ε0 ∧
        ∀ ε : ℝ, 0 < ε → ε < ε0 → ∀ x : ℝ, 0 < K x - ε * deriv (deriv f) x) := by
  sorry

end OMA.S_mo_323425
