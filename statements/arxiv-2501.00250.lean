import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order

namespace OMA.S_arxiv_2501_00250

open scoped BigOperators

/-- For a coprime multiplier, both sawtooth factors vanish at the zero
residue. Subtract its spurious centered-product contribution of one quarter. -/
def dedekind (a : ℤ) (n : ℕ) : ℚ :=
  (∑ i ∈ Finset.range n,
    ((i : ℚ) / n - 1 / 2) * ((((a * (i : ℤ)) % (n : ℤ) : ℤ) : ℚ) / n - 1 / 2)) -
      1 / 4

/-- Garoufalidis and Yu, Lemma 3.8. For odd n the integer 6 n s(a,n)
has residue zero modulo three unless three divides n, in which case
its residue is that of a. -/
theorem main : ∀ (k : ℕ) (a : ℤ), let n := 2 * k + 1
    IsCoprime a (n : ℤ) →
    ∃ m : ℤ, (m : ℚ) = 6 * (n : ℚ) * dedekind a n ∧
      (m : ZMod 3) = if 3 ∣ n then (a : ZMod 3) else 0 := by
  sorry

end OMA.S_arxiv_2501_00250
