import Mathlib

/-! # Convergence of fractional Taylor series
Source: https://mathoverflow.net/questions/327638
-/

open MeasureTheory Set
namespace OMA.S_mo_327638

/-- Left Caputo derivative with lower terminal `a`, using ordinary derivatives
at nonnegative integral orders. The integral formula defines its value also
at the lower terminal. Only nonnegative orders are used below. -/
noncomputable def caputo (a : ℝ) (f : ℝ → ℝ) (t y : ℝ) : ℝ :=
  if t = (⌈t⌉₊ : ℝ) then iteratedDeriv ⌈t⌉₊ f y
  else (∫ s in a..y, (y - s) ^ ((⌈t⌉₊ : ℝ) - t - 1) * iteratedDeriv ⌈t⌉₊ f s) /
    Real.Gamma ((⌈t⌉₊ : ℝ) - t)

/-- The proposed bound for the left Caputo interpretation, on the right-hand
side of the expansion center, in the intersection of the convergence domains. -/
theorem main :
    ∀ (f : ℝ → ℝ) (a x₀ : ℝ), a ≤ x₀ → ContDiff ℝ ⊤ f →
      ∃ C : ℝ, ∀ x : ℝ, x₀ < x →
        Summable (fun n : ℕ => iteratedDeriv n f x₀ * (x - x₀)^n / (n.factorial : ℝ)) →
        IntegrableOn (fun t : ℝ => caputo a f t x₀ / Real.Gamma (1+t) * (x-x₀)^t)
          (Ici 0) →
        |f x - ∫ t in Ici (0 : ℝ), caputo a f t x₀ / Real.Gamma (1+t) * (x-x₀)^t| ≤ C := by sorry

end OMA.S_mo_327638
