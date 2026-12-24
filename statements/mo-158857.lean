import Mathlib

/-!
# Tube/Riccati shape-operator formula in space forms and C^{1,α} vs C^{1,1} Riemannian metrics

Source: https://mathoverflow.net/q/158857 (item (iii) of the question on Gromov's tube/Riccati
formula for equidistant hypersurfaces and the curvature quadratic form `B_S`, and comment [0] on
compact `C^{1,α}` metrics not having bounded Alexandrov curvature / `C^{1,1}` regularity).

Item (iii) of the question recalls the tube formula for a hypersurface `W` with shape operator
`A₀` and equidistant parallel hypersurfaces `W_t` with pulled-back shape operator `A_t^*`:
`(d/dt)|_{t=0} A_t^* = -(A₀^*)² + B_S`, where `B_S` determines sectional curvature.
Comments [0] on the answer clarify that compactness does not give `C^{1,1}` regularity or bounded
Alexandrov curvature for a `C^{1,α}` metric (`0 < α < 1`).

We formalize four exact results:
1. Euclidean tube/Riccati formula: for any `d : ℕ` and symmetric `A₀ : Matrix (Fin d) (Fin d) ℝ`,
   for small `t` around `0` the matrix family `A(t) = A₀ * (1 + t • A₀)⁻¹` is symmetric, equals
   `A₀` at `t = 0`, and satisfies the Riccati ODE `A'(t) = -(A(t) * A(t))` entrywise (in
   particular `A'(0) = -(A₀ * A₀)`, so `B_S = 0`).
2. Space-form Riccati formula: for every constant curvature `κ : ℝ`, using the unique solution
   `(s_κ, c_κ)` of `s_κ' = c_κ, c_κ' = -κ s_κ` with `s_κ(0) = 0, c_κ(0) = 1` (explicitly
   `sin / cos` for `κ > 0`, `r / 1` for `κ = 0`, `sinh / cosh` for `κ < 0`), the geodesic-sphere
   shape operator `A(r) = (c_κ(r) / s_κ(r)) • 1` satisfies `A'(r) = -(A(r) * A(r)) - κ • 1`
   entrywise wherever `s_κ(r) ≠ 0` (so `B_S = -κ • 1`).
3. Uniqueness and symmetry of `B_S`: for any matrix family `A : ℝ → Matrix (Fin d) (Fin d) ℝ`
   symmetric near `0` and entrywise differentiable at `0` with `A 0 = A₀` symmetric, there is a
   unique matrix `B` with `deriv (fun t => A t i j) 0 = (-(A₀ * A₀) + B) i j` for all `i, j`,
   and `B` is symmetric.
4. Compact `C^{1,α}` metric that is NOT `C^{1,1}`: for every `α ∈ (0, 1)`, the `2π`-periodic
   positive metric `g(x) = 2 + |Real.sin (x / 2)| ^ (1 + α)` on `ℝ` (defining a Riemannian metric
   on `S¹ = ℝ / 2πℤ`) is strictly positive (`≥ 2`), `2π`-periodic, `C¹` everywhere, has globally
   `α`-Hölder derivative `deriv g` (there exists `C > 0` with `|deriv g x - deriv g y| ≤ C |x - y|^α`),
   yet `deriv g` is NOT locally Lipschitz at `0` (so `g` is NOT `C^{1,1}` near `0`).

What is not stated: Gromov's convergence theorem for manifolds with `|K| ≤ 1` and `InjRad ≥ ρ`,
Nikolaev's `H²` harmonic-coordinate theorem, or the higher-dimensional `C^{1,α}` metric example.

Credit: @yhay81
-/

namespace OMA.S_mo_158857

open scoped Matrix

theorem main :
    -- 1. Euclidean tube/Riccati formula: A(t) = A₀ * (1 + t • A₀)⁻¹ solves A' = -A².
    (∀ (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℝ), A₀.IsSymm →
      ∃ ε : ℝ, 0 < ε ∧
        let A : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t => A₀ * (1 + t • A₀)⁻¹
        A 0 = A₀ ∧
        (∀ t : ℝ, |t| < ε → (A t).IsSymm) ∧
        (∀ t : ℝ, |t| < ε → ∀ i j : Fin d,
          HasDerivAt (fun s => A s i j) (-(A t * A t) i j) t)) ∧
    -- 2. Constant-curvature space forms (κ > 0, κ = 0, κ < 0): geodesic sphere gives B_S = -κ • 1.
    (∀ (d : ℕ) (κ : ℝ),
      ∃ s c : ℝ → ℝ,
        s 0 = 0 ∧ c 0 = 1 ∧
        (∀ r : ℝ, HasDerivAt s (c r) r) ∧
        (∀ r : ℝ, HasDerivAt c (-κ * s r) r) ∧
        (∀ r : ℝ, s r ≠ 0 →
          let A : ℝ → Matrix (Fin d) (Fin d) ℝ := fun u => (c u / s u) • (1 : Matrix (Fin d) (Fin d) ℝ)
          ∀ i j : Fin d,
            HasDerivAt (fun u => A u i j) ((-(A r * A r) - κ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) r)) ∧
    -- 3. Uniqueness and symmetry of the curvature quadratic form B_S.
    (∀ (d : ℕ) (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (A₀ : Matrix (Fin d) (Fin d) ℝ),
      A 0 = A₀ → A₀.IsSymm →
      (∀ t : ℝ, (A t).IsSymm) →
      (∀ i j : Fin d, DifferentiableAt ℝ (fun t => A t i j) 0) →
      ∃! B : Matrix (Fin d) (Fin d) ℝ,
        ∀ i j : Fin d, deriv (fun t => A t i j) 0 = (-(A₀ * A₀) + B) i j ∧
        B.IsSymm) ∧
    -- 4. For every α ∈ (0, 1), a 2π-periodic positive C^{1,α} metric on ℝ (hence S¹) that is not C^{1,1}.
    (∀ α : ℝ, 0 < α → α < 1 →
      let g : ℝ → ℝ := fun x => 2 + |Real.sin (x / 2)| ^ (1 + α)
      Function.Periodic g (2 * Real.pi) ∧
      (∀ x : ℝ, 2 ≤ g x) ∧
      Differentiable ℝ g ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, |deriv g x - deriv g y| ≤ C * |x - y| ^ α) ∧
      ¬ ∃ L : ℝ, 0 ≤ L ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : ℝ, |x| < δ → |y| < δ → |deriv g x - deriv g y| ≤ L * |x - y|) := by
  sorry

end OMA.S_mo_158857
