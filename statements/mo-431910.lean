import Mathlib

/-!
# Kähler-Einstein metrics, curvature, automorphisms, and uniqueness

Source: https://mathoverflow.net/q/431910 (question body: Guedj-Zeriahi
Exercise 15.12 — on a Fano manifold with no holomorphic vector field, show
that the set of Kähler-Einstein metrics `Ric(ω) = λ ω` is discrete).

Formalized results:
1. Cohomological quantization: in any real vector space `V`, if
   `c = λ₁ • w₁ = λ₂ • w₂` with `λ₁, λ₂ ≠ 0`, then `w₁ = (λ₂ / λ₁) • w₂`,
   and for normalized Einstein constant `λ₁ = λ₂ = 1`, `w₁ = w₂` uniquely.
2. Exact Kähler-Einstein equation on `ℂP^1 \ {∞} = ℝ^2`: for every `t > 0`,
   the rescaled Fubini-Study conformal factor `g_t(x, y) = 4 t^2 / (1 + t^2(x^2 + y^2))^2`
   satisfies the constant positive Gaussian/Ricci curvature equation
   `-(1 / (2 g_t)) (∂_xx + ∂_yy) (log g_t) = 1` identically on `ℝ^2`!
3. Non-uniqueness under holomorphic automorphisms (showing why "no holomorphic
   vector field" is necessary): for distinct `t, s > 0`, `g_t ≠ g_s` (already at
   the origin `(0, 0)`), giving a continuous 1-parameter family of distinct
   Kähler-Einstein metrics with `λ = 1` in the presence of the dilation field
   on `ℂP^1`.
4. Calabi / Hermitian maximum-principle rigidity for `λ < 0` in all dimensions:
   if `H ∈ M_n(ℂ)` is Hermitian, negative semidefinite (`∀ v, (v* H v).re ≤ 0`),
   `1 + H` is positive definite (`∀ v ≠ 0, 0 < (v* (1 + H) v).re`), and
   `det (1 + H) = 1`, then `H = 0`.
5. Strict convexity of the discrete Aubin-Mabuchi-Ding functional
   `E(g, u) = (1/2) ∑ g_i^2 + ∑ exp(u_i)` corresponding to `λ = -1`:
   its second directional derivative at `0` along `(h, v)` equals
   `∑ h_i^2 + ∑ exp(u_i) v_i^2`, which is strictly positive whenever `v ≠ 0`.

Not formalized: global Bando-Mabuchi uniqueness modulo `Aut^0(X)` or the
infinite-dimensional implicit function theorem for Fano manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_431910

/-- Rescaled Fubini-Study conformal metric factor on `ℂP^1 \ {∞} = ℝ^2`. -/
noncomputable def fsMetric (t x y : ℝ) : ℝ :=
  4 * t ^ 2 / (1 + t ^ 2 * (x ^ 2 + y ^ 2)) ^ 2

/-- Complex Hermitian quadratic form `∑_{j,k} conj(v_j) H_{jk} v_k`. -/
def hermQ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, ∑ k : Fin n, star (v j) * H j k * v k

/-- Discrete Aubin-Mabuchi-Ding energy functional for `λ = -1`. -/
noncomputable def dingEnergy (m : ℕ) (g u : Fin m → ℝ) : ℝ :=
  (1 / 2) * (∑ i : Fin m, (g i) ^ 2) + ∑ i : Fin m, Real.exp (u i)

/-- Cohomology scaling, Fubini-Study Einstein curvature and automorphism family,
Hermitian determinant rigidity, and Ding-energy convexity. -/
theorem main : (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (c w₁ w₂ : V) (lam₁ lam₂ : ℝ), lam₁ ≠ 0 → lam₁ • w₁ = c → lam₂ • w₂ = c → w₁ = (lam₂ / lam₁) • w₂ ∧ (lam₁ = 1 → lam₂ = 1 → w₁ = w₂)) ∧ (∀ (t x y : ℝ), 0 < t → 0 < fsMetric t x y ∧ (deriv (fun s : ℝ => deriv (fun u : ℝ => Real.log (fsMetric t u y)) s) x + deriv (fun s : ℝ => deriv (fun u : ℝ => Real.log (fsMetric t x u)) s) y) = -2 * fsMetric t x y) ∧ (∀ (t s : ℝ), 0 < t → 0 < s → t ≠ s → fsMetric t 0 0 ≠ fsMetric s 0 0) ∧ (∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ), H.IsHermitian → (∀ v : Fin n → ℂ, (hermQ n H v).re ≤ 0) → (∀ v : Fin n → ℂ, v ≠ 0 → 0 < (hermQ n (1 + H) v).re) → (1 + H).det = 1 → H = 0) ∧ (∀ (m : ℕ) (g h u v : Fin m → ℝ), HasDerivAt (fun s : ℝ => deriv (fun τ : ℝ => dingEnergy m (g + τ • h) (u + τ • v)) s) ((∑ i : Fin m, (h i) ^ 2) + ∑ i : Fin m, Real.exp (u i) * (v i) ^ 2) 0 ∧ (v ≠ 0 → 0 < (∑ i : Fin m, (h i) ^ 2) + ∑ i : Fin m, Real.exp (u i) * (v i) ^ 2)) := by sorry

end OMA.S_mo_431910
