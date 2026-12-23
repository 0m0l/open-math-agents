import Mathlib

/-!
# No global smooth solution of the Cauchy problem for a first-order operator
Source: https://mathoverflow.net/questions/312310
The asker hopes that for a differential operator `D` on sections of a vector bundle over `M`,
the Cauchy problem `(∂ₜ - D) ψ = 0`, `ψ(0, ·) = ψ₀` on `ℝ × M` has a smooth global solution for every
compactly supported smooth `ψ₀`, like flows of vector fields.
Take `M = ℝ`, `E` the trivial complex line bundle and the first-order operator `D = i d/dx`.
The claim: there is a smooth compactly supported `ψ₀ : ℝ → ℂ` such that no smooth
`ψ : ℝ × ℝ → ℂ` satisfies `∂ₜψ = i ∂ₓψ` and `ψ(0, ·) = ψ₀`.
(Reason: the equation says `ψ` is holomorphic in `x + i t`, so `ψ₀` would be real analytic.)
-/

namespace OMA.S_mo_312310

theorem main : ∃ ψ₀ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ₀ ∧ HasCompactSupport ψ₀ ∧
    ∀ ψ : ℝ → ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry ψ) →
      (∀ x, ψ 0 x = ψ₀ x) →
      ¬ (∀ t x, deriv (fun s => ψ s x) t = Complex.I * deriv (ψ t) x) := by
  sorry

end OMA.S_mo_312310
