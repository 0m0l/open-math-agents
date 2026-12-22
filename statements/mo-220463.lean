import Mathlib

/-!
# Power spectrum of a quasi-periodic function need not exist as a limit
Source: https://mathoverflow.net/questions/220463

The asker defines the power spectrum of a quasi-periodic function
`F(t) = f(ω₁ t, ω₂ t)` (f continuous, `2π`-periodic in each variable, frequencies rationally
independent) by `S(ω) = lim_{T→∞} (1/T) |∫₀ᵀ F(t) e^{-iωt} dt|²`, and expects `S` to consist of
discrete peaks (or to be quasi-periodic).

Claim formalised here (a counterexample to that expectation): there are rationally independent
positive frequencies `ω₁, ω₂` and a continuous doubly `2π`-periodic `f` such that the time
average of `F` tends to `0` (so `ω = 0` carries no Fourier atom of `F`), yet the finite-time
periodogram `(1/T) |∫₀ᵀ F|²` at `ω = 0` is unbounded as `T → ∞`.  Hence the limit defining
`S(0)` does not exist (and is not `0`) for this `F`: the limit definition is not adequate for
general continuous quasi-periodic functions.
-/

namespace OMA.S_mo_220463

open Real Filter Topology

/-- Finite-time periodogram `(1/T) |∫₀ᵀ F(t) e^{-iωt} dt|²`. -/
noncomputable def periodogram (F : ℝ → ℂ) (ω T : ℝ) : ℝ :=
  (1 / T) * ‖∫ t in (0:ℝ)..T, F t * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ)))‖ ^ 2

theorem main :
    ∃ (ω₁ ω₂ : ℝ) (f : ℝ → ℝ → ℝ),
      0 < ω₁ ∧ 0 < ω₂ ∧
      (∀ k₁ k₂ : ℤ, (k₁ : ℝ) * ω₁ + (k₂ : ℝ) * ω₂ = 0 → k₁ = 0 ∧ k₂ = 0) ∧
      Continuous (Function.uncurry f) ∧
      (∀ a b : ℝ, f (a + 2 * π) b = f a b ∧ f a (b + 2 * π) = f a b) ∧
      Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0:ℝ)..T, f (ω₁ * t) (ω₂ * t)) atTop (𝓝 0) ∧
      ∀ M : ℝ, ∃ T : ℝ, 0 < T ∧
        M < periodogram (fun t => ((f (ω₁ * t) (ω₂ * t) : ℝ) : ℂ)) 0 T := by
  sorry

end OMA.S_mo_220463
