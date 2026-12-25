import Mathlib

/-!
Source: https://mathoverflow.net/questions/41704
Credit: @Kay0k1

Rational field Arakelov classes in positive fractional-ideal generator and additive infinite coordinate. Principal rescaling changes the infinite coordinate by minus log. Degree classifies orbits, giving an explicit additive cocycle for the trivial action of the integers. No general number field comparison.
-/

namespace OMA.S_mo_41704

theorem main :
  ∀ (a b : ℚ) (s t : ℝ), 0 < a → 0 < b →
    let c := fun (u : ℚ) (v : ℝ) (n : ℤ) => (n : ℝ) * (Real.log (u : ℝ) + v)
    (∀ m n, c a s (m+n) = c a s m + c a s n) ∧
    (c a s = c b t ↔ ∃ q : ℚ, 0 < q ∧ b = q*a ∧ t = s - Real.log (q : ℝ)) := by
  sorry

end OMA.S_mo_41704
