import Mathlib

/-! # Top self-intersection of the canonical divisor of a terminalization
https://mathoverflow.net/questions/255109

Counterexample family on the complex projective line, in divisor coordinates.
`none` is infinity. The differential dt is regular and nonvanishing on the
finite chart and equals -s⁻² ds in the parameter s=1/t at infinity.
On a smooth curve, distinct boundary points are SNC, coefficients below one
are klt, and ampleness of a rational divisor is positivity of degree. Thus
under the indicated conditions the identity is a log resolution with no
relative MMP steps, and the top intersection on its output is degree.
-/
namespace OMA.S_mo_255109
abbrev Divisor := Option ℂ →₀ ℚ
noncomputable def degree (D : Divisor) : ℚ := D.sum (fun _ c => c)
noncomputable def canonical : Divisor := Finsupp.single none (-2)
theorem main : ∀ D : Divisor, (∀ p, 0 ≤ D p ∧ D p < 1) →
    0 < degree (canonical + D) → 0 ≤ degree canonical := by sorry
end OMA.S_mo_255109
