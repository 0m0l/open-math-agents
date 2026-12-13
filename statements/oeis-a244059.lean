import Mathlib

/-!
# A244059: Leading digits of height-four power towers

Source: https://oeis.org/A244059
Interpretation: https://oeis.org/wiki/Index_to_OEIS:_Section_Be#Benford
OEIS entry by Robert Munafo and Robert G. Wilson v.
Formalization by retiredrats.
-/

namespace OMA.S_oeis_a244059

/-- The first decimal digit of the right-associated power tower of height four. -/
def leadingDigit (n : ℕ) : ℕ :=
  let tower := n ^ (n ^ (n ^ n))
  tower / 10 ^ Nat.log 10 tower

/-- The frequencies of the first decimal digits obey Benford's law. -/
theorem main :
    ∀ d : ℕ, 1 ≤ d → d ≤ 9 →
      Filter.Tendsto
        (fun N : ℕ =>
          (((Finset.Icc 1 N).filter fun n => leadingDigit n = d).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (Real.logb 10 (1 + 1 / (d : ℝ)))) := by
  sorry

end OMA.S_oeis_a244059
