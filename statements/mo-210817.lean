import Mathlib

/-!
# Generalization of Pitt's theorem

Source: https://mathoverflow.net/questions/210817

Question (MathOverflow 210817): Pitt's theorem (Pitt 1937) states that the one-dimensional Fourier
transform is well defined and continuous between the weighted spaces `L^p(ℝ, |x|^{bp} dx)` and
`L^q(ℝ, |x|^{βq} dx)`, where `1 < p ≤ q < +∞`, `0 < b < (p - 1) / p`, and
`β := 1 - 1/p - 1/q - b < 0`. Given `α ∈ L^∞(ℝ)`, consider the operator
`T_α f(x) := ∫_{ℝ} e^{-i x y} α(x + y) f(y) dy`.
Does the conclusion of Pitt's theorem also hold for `T_α`?

Conventions:
* `α ∈ L^∞(ℝ)` is formalized via Mathlib's `MeasureTheory.MemLp α ⊤ MeasureTheory.volume` for
  real-valued `α : ℝ → ℝ` (note that by linearity of `T_α` and Minkowski's inequality in `L^q`,
  boundedness for all real-valued `α ∈ L^∞(ℝ, ℝ)` is mathematically equivalent to boundedness
  for all complex-valued `α ∈ L^∞(ℝ, ℂ)`).
* Continuity between `L^p(ℝ, |x|^{bp} dx)` and `L^q(ℝ, |x|^{βq} dx)` is stated via the weighted
  `L^p → L^q` norm inequality on the dense subspace of continuous compactly supported functions
  `f : ℝ → ℂ` (for which the integral defining `T_α f(x)` converges Lebesgue-integrably at every
  `x ∈ ℝ`).
-/

namespace OMA.S_mo_210817

open MeasureTheory

/-- The oscillatory integral operator `T_α f(x) = ∫_ℝ e^{-i x y} α(x + y) f(y) dy`. -/
noncomputable def opT (α : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * ((α (x + y) : ℝ) : ℂ) * f y

/-- Does the weighted `L^p(ℝ, |x|^{bp} dx) → L^q(ℝ, |x|^{βq} dx)` Pitt inequality hold for `T_α`
for all admissible Pitt exponents `(p, q, b, β)` and all `α ∈ L^∞(ℝ)`? -/
theorem main :
    ∀ (p q b β : ℝ),
      1 < p → p ≤ q → 0 < b → b < (p - 1) / p →
      β = 1 - 1 / p - 1 / q - b → β < 0 →
      ∀ (α : ℝ → ℝ), MemLp α ⊤ volume →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ f : ℝ → ℂ, Continuous f → HasCompactSupport f →
            (∫⁻ x : ℝ, ENNReal.ofReal (‖opT α f x‖ ^ q * |x| ^ (β * q))) ^ (1 / q) ≤
              ENNReal.ofReal C *
                (∫⁻ y : ℝ, ENNReal.ofReal (‖f y‖ ^ p * |y| ^ (b * p))) ^ (1 / p) := by
  sorry

end OMA.S_mo_210817
