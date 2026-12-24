import Mathlib

/-!
# Bessel-potential Sobolev space interpolation and Hölder inequalities

Source: https://mathoverflow.net/q/436282 (question body: Bergh-Löfström
Theorem 6.4.5 on complex interpolation of Bessel-potential Sobolev spaces
`‖f‖_{H_p^s} = ‖D^s f‖_{L^p}` with `(D^s f)^^(ξ) = (1 + |ξ|^2)^{s/2} f^^(ξ)`,
and the endpoint interpolation between `H_1^{s₀}` and `H_∞^{s₁}`).

Formalized results:
1. Exact Bessel-potential weight interpolation identity: for any `s₀, s₁ : ℝ`,
   `θ ∈ [0, 1]`, `s = (1 - θ) s₀ + θ s₁`, and `ξ ∈ ℝ^n`,
   `(1 + ‖ξ‖^2)^{s/2} = ((1 + ‖ξ‖^2)^{s₀/2})^{1 - θ} * ((1 + ‖ξ‖^2)^{s₁/2})^θ`.
2. Exact log-convexity / complex interpolation inequality for the Hilbert
   Sobolev norm `H_2^s` (Plancherel frequency model on `Fin m`): for any
   `s₀, s₁ : ℝ`, `θ ∈ (0, 1)`, `s = (1 - θ) s₀ + θ s₁`, frequencies `w_k ≥ 1`,
   and Fourier amplitudes `a_k : ℝ`,
   `∑ w_k^s a_k^2 ≤ (∑ w_k^{s₀} a_k^2)^{1 - θ} * (∑ w_k^{s₁} a_k^2)^θ`!
   (Equivalently `‖f‖_{H_2^s} ≤ ‖f‖_{H_2^{s₀}}^{1 - θ} * ‖f‖_{H_2^{s₁}}^θ`,
   with equality for any single-frequency mode or when `s₀ = s₁`.)
3. Exact `L^1 - L^∞` interpolation inequality (matching Bergh-Löfström
   Theorem 6.4.5(5), `p = 1 / θ` with `θ ∈ (0, 1)`): for any nonnegative
   `a : Fin m → ℝ` and `M ≥ 0` with `∀ k, a k ≤ M`,
   `∑_k (a_k)^{1/θ} ≤ M^{1/θ - 1} * ∑_k a_k`,
   i.e., `‖a‖_{L^p} ≤ ‖a‖_{L^1}^{1/p} * ‖a‖_{L^∞}^{1 - 1/p}`!
4. Sobolev monotonicity / continuous embedding: whenever `s₀ ≤ s₁`,
   `(1 + ‖ξ‖^2)^{s₀/2} ≤ (1 + ‖ξ‖^2)^{s₁/2}` for all `ξ ∈ ℝ^n`, and
   `∑ w_k^{s₀} a_k^2 ≤ ∑ w_k^{s₁} a_k^2` whenever `w_k ≥ 1`.

Not formalized: complex interpolation functor `(H_1^{s₀}, H_∞^{s₁})_{[θ]}`
on `ℝ^n` (Calderón-Lions three-lines theorem / Besov endpoints).

Credit: @yhay81
-/

namespace OMA.S_mo_436282

/-- Bessel-potential Fourier multiplier `(1 + ∑ ξ_i^2)^{s/2}`. -/
noncomputable def besselWt (n : ℕ) (s : ℝ) (ξ : Fin n → ℝ) : ℝ :=
  (1 + ∑ i : Fin n, (ξ i) ^ 2) ^ (s / 2)

/-- Bessel weight factorization, `H_2^s` log-convexity interpolation, `L^1-L^∞`
interpolation at `p = 1/θ`, and Sobolev monotonicity. -/
theorem main : (∀ (n : ℕ) (s₀ s₁ θ : ℝ) (ξ : Fin n → ℝ), besselWt n ((1 - θ) * s₀ + θ * s₁) ξ = besselWt n s₀ ξ ^ (1 - θ) * besselWt n s₁ ξ ^ θ) ∧ (∀ (m : ℕ) (w a : Fin m → ℝ) (s₀ s₁ θ : ℝ), (∀ k, 0 < w k) → 0 < θ → θ < 1 → ∑ k : Fin m, w k ^ ((1 - θ) * s₀ + θ * s₁) * (a k) ^ 2 ≤ (∑ k : Fin m, w k ^ s₀ * (a k) ^ 2) ^ (1 - θ) * (∑ k : Fin m, w k ^ s₁ * (a k) ^ 2) ^ θ) ∧ (∀ (m : ℕ) (a : Fin m → ℝ) (M θ : ℝ), (∀ k, 0 ≤ a k) → (∀ k, a k ≤ M) → 0 ≤ M → 0 < θ → θ < 1 → ∑ k : Fin m, (a k) ^ (1 / θ) ≤ M ^ (1 / θ - 1) * ∑ k : Fin m, a k ∧ (∑ k : Fin m, (a k) ^ (1 / θ)) ^ θ ≤ (∑ k : Fin m, a k) ^ θ * M ^ (1 - θ)) ∧ (∀ (n m : ℕ) (s₀ s₁ : ℝ) (ξ : Fin n → ℝ) (w a : Fin m → ℝ), s₀ ≤ s₁ → (∀ k, 1 ≤ w k) → besselWt n s₀ ξ ≤ besselWt n s₁ ξ ∧ ∑ k : Fin m, w k ^ s₀ * (a k) ^ 2 ≤ ∑ k : Fin m, w k ^ s₁ * (a k) ^ 2) := by sorry

end OMA.S_mo_436282
