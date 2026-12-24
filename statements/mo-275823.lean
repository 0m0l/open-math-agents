import Mathlib

/-!
# Geodesible Quadratic Vector Fields, Adapted 1-Forms, and Curvature Transversality

Source: https://mathoverflow.net/q/275823 (question body).

Given a planar quadratic vector field `V(x, y) = (P(x, y), Q(x, y))` with
`P(0, 0) = Q(0, 0) = 0` and singular algebraic curve `C = {(x, y) | y P - x Q = 0}`,
the question asks for a Riemannian metric `g` on `ℝ² \ C` making the trajectories of
`V` unparametrized geodesics such that either the Gauss curvature `κ ≡ 0` (center case)
or `{κ = 0}` is transverse to `V`.

This statement formalizes the core differential-geometric and dynamical mechanisms on
`ℝ² \ C`:
1. Explicit adapted coframe: whenever `y P(x, y) - x Q(x, y) ≠ 0`, the 1-forms
   `α = (y dx - x dy) / (y P - x Q)` and `β = (-Q dx + P dy) / (y P - x Q)` satisfy
   `α(V) = 1`, `β(V) = 0`, `α(x, y) = 0`, `β(x, y) = 1` (hence form a basis of `T*ℝ²`).
2. Geodesibility / Euler–Lagrange identity: for any `C¹` 1-form `α = a dx + b dy`
   normalized by `α(V) = 1` and complementary `β` with `β(V) = 0`, the unit-speed
   geodesic Euler–Lagrange residual of the kinetic Lagrangian
   `L = (1/2) (α² + β²)` along an integral curve `γ' = V(γ)` is exactly
   `(-(b_x - a_y) Q, (b_x - a_y) P) = -ι_V dα`; hence trajectories of `V` are unit-speed
   geodesics of `g = α² + β²` whenever `dα = 0` (`b_x = a_y`).
3. Center prototype `V = (-y, x)`: `C = {(0, 0)}`, the adapted 1-forms
   `α = (-y dx + x dy) / (x² + y²)` and `β = (x dx + y dy) / (x² + y²)` are both closed
   on `ℝ² \ {0}`, the induced metric `g = (dx² + dy²) / (x² + y²)` has identically zero
   Gauss curvature `κ = -e^{-2u} Δu = 0` (`u = -(1/2) log(x² + y²)`), and every circle
   `γ_r(t) = (r cos t, r sin t)` (`r > 0`) is a unit-speed geodesic.
4. Curvature-zero transversality contrast for the linear focus family
   `V_λ = (-y + λ x, x + λ y)`: for the conformal metric `g = e^{2 cos(log r)} / r² (dx²+dy²)`,
   the Gauss curvature is `κ = e^{-2 cos(log r)} cos(log r)` whose zero set
   `{cos(log r) = 0}` is strictly transverse to `V_λ` (`∇κ · V_λ ≠ 0`) for every `λ ≠ 0`,
   whereas for the center `λ = 0`, `∇κ · V_0 ≡ 0`.
5. Exact-form obstruction to limit cycles: if `α = dΦ` is exact on an open region
   containing a `T`-periodic trajectory `γ` (`T > 0`) of `V` with `α(V) = 1`, then
   `0 = Φ(γ(T)) - Φ(γ(0)) = ∫₀ᵀ α(γ'(t)) dt = T > 0`, contradiction.

Not formalized here: a universal explicit metric construction solving the full
transversality problem for arbitrary degree-2 polynomials `(P, Q)` (which is an open
research question related to finiteness of Hilbert's 16th problem `H(2)`).

Conventions: `ℝ × ℝ` represents `ℝ²`; `deriv` denotes partial and time derivatives.
`Credit: @yhay81`.
-/

namespace OMA.S_mo_275823

open Real

/-- Coframe form `α(v) = (y v₁ - x v₂) / (y P - x Q)`. -/
noncomputable def alphaForm (P Q : ℝ × ℝ → ℝ) (p v : ℝ × ℝ) : ℝ :=
  (p.2 * v.1 - p.1 * v.2) / (p.2 * P p - p.1 * Q p)

/-- Complementary coframe form `β(v) = (-Q v₁ + P v₂) / (y P - x Q)`. -/
noncomputable def betaForm (P Q : ℝ × ℝ → ℝ) (p v : ℝ × ℝ) : ℝ :=
  (-Q p * v.1 + P p * v.2) / (p.2 * P p - p.1 * Q p)

/-- Conformal Gauss curvature `-e^{-2u} (u_{xx} + u_{yy})`. -/
noncomputable def confK (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -Real.exp (-(2 * u p)) *
    (deriv (fun t => deriv (fun s => u (s, p.2)) t) p.1 +
     deriv (fun t => deriv (fun s => u (p.1, s)) t) p.2)

/-- Core geodesible coframe, Euler–Lagrange, center-flatness, curvature-transversality,
and exact-form limit-cycle obstruction results for planar vector fields. -/
theorem main :
    -- (1) Adapted coframe duality on `ℝ² \ C`.
    (∀ (P Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      p.2 * P p - p.1 * Q p ≠ 0 →
      alphaForm P Q p (P p, Q p) = 1 ∧
      betaForm P Q p (P p, Q p) = 0 ∧
      alphaForm P Q p p = 0 ∧
      betaForm P Q p p = 1) ∧
    -- (2) Euler–Lagrange geodesibility identity: if `a P + b Q = 1` on `ℝ²`, then along
    --     any `C¹` integral curve `γ' = (P, Q)(γ)` the Euler–Lagrange residual of
    --     `a(x, y) x' + b(x, y) y'` equals `(-(b_x - a_y) Q, (b_x - a_y) P)` (which
    --     vanishes whenever `dα = 0`, i.e., `b_x = a_y`).
    (∀ (P Q a b : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ),
      ContDiff ℝ 1 a → ContDiff ℝ 1 b →
      (∀ p : ℝ × ℝ, a p * P p + b p * Q p = 1) →
      HasDerivAt γ (P (γ t), Q (γ t)) t →
      let ax := deriv (fun s => a (s, (γ t).2)) (γ t).1
      let ay := deriv (fun s => a ((γ t).1, s)) (γ t).2
      let bx := deriv (fun s => b (s, (γ t).2)) (γ t).1
      let by_ := deriv (fun s => b ((γ t).1, s)) (γ t).2
      deriv (fun s => a (γ s)) t - (ax * P (γ t) + bx * Q (γ t)) = -(bx - ay) * Q (γ t) ∧
      deriv (fun s => b (γ s)) t - (ay * P (γ t) + by_ * Q (γ t)) = (bx - ay) * P (γ t)) ∧
    -- (3) Center singularity `V = (-y, x)`: `α = (-y dx + x dy)/(x²+y²)` and
    --     `β = (x dx + y dy)/(x²+y²)` are closed on `ℝ² \ {0}`, the conformal factor
    --     `u = -(1/2) log(x²+y²)` has identically zero Gauss curvature, and every circle
    --     `γ(t) = (r cos t, r sin t)` (`r > 0`) is a unit-speed trajectory of `V`.
    (∀ p : ℝ × ℝ, p ≠ (0, 0) →
      let r2 : ℝ → ℝ → ℝ := fun x y => x ^ 2 + y ^ 2
      let a : ℝ × ℝ → ℝ := fun q => -q.2 / r2 q.1 q.2
      let b : ℝ × ℝ → ℝ := fun q => q.1 / r2 q.1 q.2
      let c : ℝ × ℝ → ℝ := fun q => q.1 / r2 q.1 q.2
      let d : ℝ × ℝ → ℝ := fun q => q.2 / r2 q.1 q.2
      let u : ℝ × ℝ → ℝ := fun q => -(1 / 2 : ℝ) * Real.log (r2 q.1 q.2)
      deriv (fun s => b (s, p.2)) p.1 = deriv (fun s => a (p.1, s)) p.2 ∧
      deriv (fun s => d (s, p.2)) p.1 = deriv (fun s => c (p.1, s)) p.2 ∧
      confK u p = 0 ∧
      (∀ (r t : ℝ), 0 < r →
        let γ : ℝ → ℝ × ℝ := fun s => (r * Real.cos s, r * Real.sin s)
        HasDerivAt γ (-(γ t).2, (γ t).1) t ∧
        Real.exp (2 * u (γ t)) * ((deriv (fun s => (γ s).1) t) ^ 2 +
          (deriv (fun s => (γ s).2) t) ^ 2) = 1)) ∧
    -- (4) Curvature-zero transversality for `V_λ = (-y + λ x, x + λ y)` with conformal
    --     metric `u(x, y) = cos(log r) - log r`: `κ = e^{-2 cos(log r)} cos(log r)`,
    --     so on `{κ = 0}` we have `∇κ · V_λ ≠ 0` iff `λ ≠ 0`.
    (∀ (lam : ℝ) (p : ℝ × ℝ), p ≠ (0, 0) →
      let r : ℝ × ℝ → ℝ := fun q => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
      let u : ℝ × ℝ → ℝ := fun q => Real.cos (Real.log (r q)) - Real.log (r q)
      let κ : ℝ × ℝ → ℝ := confK u
      κ p = Real.exp (-(2 * Real.cos (Real.log (r p)))) *
              Real.cos (Real.log (r p)) ∧
      (κ p = 0 →
        let gradDotV :=
          deriv (fun s => κ (s, p.2)) p.1 * (-p.2 + lam * p.1) +
          deriv (fun s => κ (p.1, s)) p.2 * (p.1 + lam * p.2)
        (gradDotV ≠ 0 ↔ lam ≠ 0))) ∧
    -- (5) Exact-form obstruction to periodic orbits: no `T`-periodic (`T > 0`) integral
    --     curve can lie where a normalized 1-form `α(V) = 1` is exact `α = dΦ`.
    (∀ (Φ : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (T : ℝ),
      0 < T →
      γ T = γ 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (fun s => Φ (γ s)) 1 t) →
      False) := by
  sorry

end OMA.S_mo_275823
