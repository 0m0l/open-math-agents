import Mathlib

/-!
Source: https://mathoverflow.net/questions/430368
Credit: @Kay0k1

Uniqueness criterion for a proposed regulator continuation: agreement with zeta on a right half-plane forces agreement throughout any connected analytic domain meeting it. Does not construct an etale comparison.
-/

namespace OMA.S_mo_430368

theorem main :
  ∀ (f : ℂ → ℂ) (U : Set ℂ) (z : ℂ), IsPreconnected U → z ∈ U → 1 < z.re →
    AnalyticOnNhd ℂ f U → AnalyticOnNhd ℂ riemannZeta U →
    (∀ w : ℂ, 1 < w.re → f w = riemannZeta w) → Set.EqOn f riemannZeta U := by
  sorry

end OMA.S_mo_430368
