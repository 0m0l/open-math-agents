import Mathlib

namespace OMA.S_mo_410812

/-!
# Fundamental solutions of the Laplacian in dimension d = 2 versus d >= 3 and elliptic uniqueness

Source: https://mathoverflow.net/q/410812 (question body contrasts Green function estimates for
strongly elliptic divergence-form systems Lu = -div(A grad u) in dimensions d >= 3 with d = 2).

Formalized here are the exact radial fundamental-solution, boundary-flux, asymptotic, and
coercive-uniqueness phenomena distinguishing d = 2 from d >= 3:
(1) in dimension d = 2, G_2(r) = -(1 / (2 pi)) log(r) is radially harmonic on (0, infinity)
    (G_2''(r) + r^(-1) G_2'(r) = 0), has unit outward flux int_0^{2 pi} (-G_2'(R)) * R d theta = 1
    on every circle of radius R > 0, blows up to +infty as r -> 0+, and diverges to -infty as
    r -> +infty (failure of decay and global positivity in d = 2);
(2) in every dimension d >= 3, G_d(r) = r^(2 - d) is radially harmonic on (0, infinity)
    (G_d''(r) + ((d - 1) / r) G_d'(r) = 0), blows up to +infty as r -> 0+, and decays to 0 as
    r -> +infty;
(3) for any uniformly elliptic 1D coefficient a(x) >= lam > 0, any C^2 solution of -(a u')' = 0
    on [x0, x1] with Dirichlet boundary values u(x0) = u(x1) = 0 satisfies u = 0 identically on
    [x0, x1] (energy coercivity uniqueness).

Not formalized: pointwise BMO/logarithmic Green matrix estimates for variable-coefficient strongly
elliptic systems in R^2 (the literature-reference question asked in the post).

Credit: @yhay81
-/

noncomputable def green2 (r : ℝ) : ℝ := -(1 / (2 * Real.pi)) * Real.log r

noncomputable def greenD (d : ℕ) (r : ℝ) : ℝ := r ^ (2 - (d : ℤ))

theorem main : (∀ r : ℝ, 0 < r → deriv green2 r = -1 / (2 * Real.pi * r) ∧ deriv (deriv green2) r + r⁻¹ * deriv green2 r = 0 ∧ (∫ _θ in (0 : ℝ)..(2 * Real.pi), (-deriv green2 r) * r) = 1) ∧ (Filter.Tendsto green2 (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧ Filter.Tendsto green2 Filter.atTop Filter.atBot) ∧ (∀ (d : ℕ), 3 ≤ d → (∀ r : ℝ, 0 < r → deriv (deriv (greenD d)) r + (((d : ℝ) - 1) / r) * deriv (greenD d) r = 0) ∧ Filter.Tendsto (greenD d) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧ Filter.Tendsto (greenD d) Filter.atTop (nhds 0)) ∧ (∀ (x0 x1 lam : ℝ) (a u : ℝ → ℝ), x0 ≤ x1 → 0 < lam → (∀ x ∈ Set.uIcc x0 x1, lam ≤ a x) → u x0 = 0 → u x1 = 0 → (∀ x ∈ Set.uIcc x0 x1, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (fun t => a t * deriv u t) x ∧ deriv (fun t => a t * deriv u t) x = 0) → ContinuousOn (fun x => a x * (deriv u x) ^ 2) (Set.uIcc x0 x1) → ContinuousOn (deriv u) (Set.uIcc x0 x1) → ∀ x ∈ Set.Icc x0 x1, u x = 0) := by sorry

end OMA.S_mo_410812
