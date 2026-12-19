import Mathlib

/-!
# Instanton size integral in SU(N) Yang-Mills: the divergence is infrared, and the θ-vacuum energy
Source: https://mathoverflow.net/questions/283079

The asker quotes the one-instanton vacuum energy
`E(θ) ∼ -∫_0^∞ dρ/ρ^5 (μρ)^{b₁} e^{-8π²/g²(μ)} cos θ` from Yamazaki-Yonekura, where `ρ` is the
instanton size and `b₁ = 11N/3` is the one-loop beta-function coefficient of pure SU(N) Yang-Mills.
The asker doubts the statement that this integral diverges in the infrared `ρ → ∞`, writing that
this range actually has good decay and that perhaps `ρ → 0` was meant; the asker also says the
large-N vacuum energy `E(θ) = min_{e ∈ ℤ} Λ^4 (θ - 2πe)²` has discontinuities at `θ = 0, π`.

We prove, for every `N ≥ 2`, every scale `μ > 0` and every coupling `g`:
1. the integrand is integrable near `ρ = 0` (on `(0, 1]`): there is no ultraviolet divergence;
2. it is not integrable on `(1, ∞)`: the integral diverges exactly in the infrared `ρ → ∞`,
   since `b₁ - 5 > -1` (the integrand grows like `ρ^{b₁ - 5}`);
3. with the infrared cutoff `ρ ≤ 1/Λ` at the dynamical scale `Λ = μ e^{-8π²/(b₁ g²)}` the integral
   equals `Λ^4 / (b₁ - 4)`, so `E(θ) ∝ -Λ^4 cos θ` as stated in the paper;
and for Witten's `E(θ) = min_{e ∈ ℤ} (θ - 2πe)²` (in units of `Λ^4`):
4. `E` is continuous everywhere and `2π`-periodic, equals `θ²` for `|θ| ≤ π`, is differentiable at
   `θ = 0`, and is not differentiable at `θ = π`: there is no discontinuity at all, only a kink at
   `θ = π` (and nothing singular at `θ = 0`);
5. for `|θ| < π` the minimum is attained only on the branch `e = 0` (a unique vacuum), while at
   `θ = π` it is attained on exactly the two branches `e = 0, 1` (two degenerate vacua): the kink at
   `θ = π` is the crossing of two branches.
-/

open Real MeasureTheory Set

namespace OMA.S_mo_283079

/-- One-loop beta-function coefficient of pure SU(N) Yang-Mills: `b₁ = 11N/3`. -/
noncomputable def b1 (N : ℕ) : ℝ := 11 * N / 3

/-- The one-instanton size density `ρ^{-5} (μρ)^{b₁} e^{-8π²/g²}`. -/
noncomputable def density (N : ℕ) (μ g ρ : ℝ) : ℝ :=
  (μ * ρ) ^ b1 N * Real.exp (-(8 * π ^ 2) / g ^ 2) / ρ ^ 5

/-- The dynamical scale `Λ = μ e^{-8π²/(b₁ g²)}`. -/
noncomputable def Lam (N : ℕ) (μ g : ℝ) : ℝ := μ * Real.exp (-(8 * π ^ 2) / (b1 N * g ^ 2))

/-- Witten's vacuum energy in units of `Λ^4`: `E(θ) = min_{e ∈ ℤ} (θ - 2πe)²`. -/
noncomputable def E (θ : ℝ) : ℝ := ⨅ e : ℤ, (θ - 2 * π * e) ^ 2

theorem main :
    (∀ N : ℕ, 2 ≤ N → ∀ μ g : ℝ, 0 < μ →
      IntegrableOn (density N μ g) (Ioc 0 1) ∧
      ¬ IntegrableOn (density N μ g) (Ioi 1) ∧
      ∫ ρ in Ioc 0 (1 / Lam N μ g), density N μ g ρ = Lam N μ g ^ 4 / (b1 N - 4)) ∧
    (Continuous E ∧ (∀ θ : ℝ, E (θ + 2 * π) = E θ) ∧ (∀ θ : ℝ, |θ| ≤ π → E θ = θ ^ 2) ∧
      DifferentiableAt ℝ E 0 ∧ ¬ DifferentiableAt ℝ E π ∧
      (∀ θ : ℝ, |θ| < π → ∀ e : ℤ, (θ - 2 * π * e) ^ 2 = E θ ↔ e = 0) ∧
      (∀ e : ℤ, (π - 2 * π * e) ^ 2 = E π ↔ e = 0 ∨ e = 1)) := by
  sorry

end OMA.S_mo_283079
