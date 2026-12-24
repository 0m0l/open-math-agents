import Mathlib

/-!
# Heat Equation with Lateral Boundary Data: Energy Uniqueness and Spectral Regularity

Source: https://mathoverflow.net/q/373703 (question body).

The question considers the heat equation with potential `V` and lateral boundary data `f`,
`∂_t u - Δ_g u + V u = 0` on `(0, T) × M`, `u = f` on `Σ = (0, T) × ∂M`, `u(0, x) = 0`,
and asks for Sobolev regularity results in terms of `f ∈ H^k_0(Σ)` or
`H^r_0(0, T; H^s(∂M))`.

This statement formalizes the core 1D/spectral analytic facts underlying uniqueness,
decay, boundary lifting, and parabolic Sobolev regularity:
1. Energy dissipation and Grönwall uniqueness for `w_t = w_{xx} - V w` on
   `[0, T] × [0, L]` with homogeneous Dirichlet boundary data `w(t, 0) = w(t, L) = 0`
   and `V(t, x) ≥ -M` (`M ≥ 0`): the `L²` energy `E(t) = (1/2) ∫₀ᴸ w(t, x)² dx`
   satisfies `E'(t) ≤ 2 M E(t)`, hence `E(t) ≤ e^{2 M t} E(0)`. In particular,
   `w(0, ·) = 0` forces `w ≡ 0` on `[0, T] × [0, L]` (uniqueness of the lateral BVP
   for any potential bounded below).
2. Sharp elementary 1D Dirichlet Poincaré inequality and exponential decay when
   `V ≥ 0`: for every `C¹` function `g` with `g(0) = g(L) = 0`,
   `∫₀ᴸ g(x)² dx ≤ (L² / 8) ∫₀ᴸ g'(x)² dx`, implying `E(t) ≤ e^{-16 t / L²} E(0)`.
3. Boundary lifting and spectral parabolic energy estimate: for any lateral datum
   `g ∈ C¹([0, T])` with `g(0) = 0`, the affine lift `h(t, x) = (1 - x/L) g(t)` reduces
   `u_t - u_{xx} = 0, u(t, 0) = g(t), u(t, L) = 0, u(0, x) = 0` to the homogeneous-boundary
   forced heat equation `v_t - v_{xx} = -(1 - x/L) g'(t)`; for each Fourier mode
   `λ > 0`, the Duhamel solution `v(t) = ∫₀ᵗ e^{-λ(t-s)} c(s) ds` solves
   `v' + λ v = c`, `v(0) = 0`, and satisfies the parabolic gain estimate
   `v(T)² + λ ∫₀ᵀ v(t)² dt ≤ (1 / λ) ∫₀ᵀ c(t)² dt`.
4. Explicit exponential lateral-data solution: for every `c > 0` and `L > 0`,
   `u(t, x) = e^{c t} sinh(√c (L - x)) / sinh(√c L)` satisfies `u_t - u_{xx} = 0`,
   `u(t, 0) = e^{c t}`, and `u(t, L) = 0`.

Not formalized here: general compact Riemannian manifolds `(M, g)` with smooth
boundary, fractional Sobolev spaces `H^r_0(0, T; H^s(∂M))`, or full Lions–Magenes
lateral trace regularity theory.

Conventions: `deriv` denotes 1D derivatives; `∫ x in a..b` is the interval integral
with respect to Lebesgue measure.
`Credit: @yhay81`.
-/

namespace OMA.S_mo_373703

open Real MeasureTheory

/-- `L²` energy `(1/2) ∫₀ᴸ w(t, x)² dx`. -/
noncomputable def heatEnergy (w : ℝ → ℝ → ℝ) (L t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (w t x) ^ 2

/-- Duhamel modal solution `∫₀ᵗ e^{-λ(t-s)} c(s) ds`. -/
noncomputable def duhamel (lam : ℝ) (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (-(lam * (t - s))) * c s

/-- Core energy uniqueness, Poincaré decay, boundary lifting, Duhamel parabolic
estimate, and explicit lateral-data solution for the heat equation. -/
theorem main :
    -- (1) Energy identity, Grönwall bound, and uniqueness for `w_t - w_{xx} + V w = 0`.
    (∀ (w V : ℝ → ℝ → ℝ) (L T M : ℝ),
      0 < L → 0 < T → 0 ≤ M →
      ContDiff ℝ 2 (Function.uncurry w) →
      Continuous (Function.uncurry V) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Icc (0 : ℝ) L,
        deriv (fun s => w s x) t -
          deriv (fun z => deriv (fun r => w t r) z) x + V t x * w t x = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, w t 0 = 0 ∧ w t L = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Icc (0 : ℝ) L, -M ≤ V t x) →
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        heatEnergy w L t ≤ Real.exp (2 * M * t) * heatEnergy w L 0) ∧
      ((∀ x ∈ Set.Icc (0 : ℝ) L, w 0 x = 0) →
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Icc (0 : ℝ) L, w t x = 0)) ∧
    -- (2) Elementary 1D Dirichlet Poincaré inequality and exponential decay for `V ≥ 0`.
    (∀ (g : ℝ → ℝ) (L : ℝ),
      0 < L → ContDiff ℝ 1 g → g 0 = 0 → g L = 0 →
      (∫ x in (0 : ℝ)..L, (g x) ^ 2) ≤ (L ^ 2 / 8) * ∫ x in (0 : ℝ)..L, (deriv g x) ^ 2) ∧
    (∀ (w V : ℝ → ℝ → ℝ) (L T : ℝ),
      0 < L → 0 < T →
      ContDiff ℝ 2 (Function.uncurry w) →
      Continuous (Function.uncurry V) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Icc (0 : ℝ) L,
        deriv (fun s => w s x) t -
          deriv (fun z => deriv (fun r => w t r) z) x + V t x * w t x = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, w t 0 = 0 ∧ w t L = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Icc (0 : ℝ) L, 0 ≤ V t x) →
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        heatEnergy w L t ≤ Real.exp (-(16 * t / L ^ 2)) * heatEnergy w L 0) ∧
    -- (3) Duhamel modal ODE solution and parabolic `H¹`-gain energy estimate.
    (∀ (lam T : ℝ) (c : ℝ → ℝ),
      0 < lam → 0 < T → Continuous c →
      duhamel lam c 0 = 0 ∧
      (∀ t : ℝ, HasDerivAt (duhamel lam c) (c t - lam * duhamel lam c t) t) ∧
      (duhamel lam c T) ^ 2 + lam * ∫ t in (0 : ℝ)..T, (duhamel lam c t) ^ 2 ≤
        (1 / lam) * ∫ t in (0 : ℝ)..T, (c t) ^ 2) ∧
    -- (4) Exact affine boundary lift reduction on `[0, L]` and explicit exponential
    --     lateral-boundary mode solution.
    (∀ (c L : ℝ), 0 < c → 0 < L →
      let u : ℝ → ℝ → ℝ :=
        fun t x => Real.exp (c * t) * Real.sinh (Real.sqrt c * (L - x)) /
                   Real.sinh (Real.sqrt c * L)
      (∀ t : ℝ, u t 0 = Real.exp (c * t) ∧ u t L = 0) ∧
      (∀ t x : ℝ,
        deriv (fun s => u s x) t -
          deriv (fun z => deriv (fun r => u t r) z) x = 0)) := by
  sorry

end OMA.S_mo_373703
