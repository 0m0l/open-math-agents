import Mathlib

/-!
Source: https://mathoverflow.net/questions/309881
Credit: @Kay0k1

Conditional critical-line bound: a Lipschitz constant D on a zero gap gives gap times peak at most D times half the squared gap. Pointwise throughout the interval; no asymptotic estimate for D.
-/

namespace OMA.S_mo_309881

theorem main :
  ∀ (a b D : ℝ), a < b →
    let f := fun t : ℝ => riemannZeta (1/2 + (t : ℂ) * Complex.I)
    f a = 0 → f b = 0 →
    (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ‖f x - f y‖ ≤ D * |x-y|) →
    ∀ t ∈ Set.Icc a b, (b-a)*‖f t‖ ≤ D*(b-a)^2/2 := by
  sorry

end OMA.S_mo_309881
