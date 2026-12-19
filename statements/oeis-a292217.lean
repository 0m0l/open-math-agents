import Mathlib

/-!
# Divisibility by ten of sums of sociable cycles

Source: https://oeis.org/A292217 (Zoltán Galántai).
Cycle ordering: https://djm.cc/sociable.txt.
Credit: @deepqntm

Sociable cycles of length greater than two are ordered by their least member.
The conjecture is that the proportion with sum divisible by ten tends to one
as the number of cycles grows.
-/

namespace OMA.S_oeis_a292217

open Filter Function

/-- The aliquot map sums the positive proper divisors. -/
def aliquot (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

/-- The first return to the positive minimum `s` occurs after `length` steps. -/
def IsCycleMinimum (s length : ℕ) : Prop :=
  0 < s ∧ 2 < length ∧ (aliquot^[length]) s = s ∧
    ∀ j : ℕ, 0 < j → j < length → s < (aliquot^[j]) s

def sociableMinima : Set ℕ := {s | ∃ length : ℕ, IsCycleMinimum s length}

def divisibleMinima : Set ℕ :=
  {s | ∃ length : ℕ, IsCycleMinimum s length ∧
    10 ∣ ∑ j ∈ Finset.range length, (aliquot^[j]) s}

noncomputable def countUpTo (minima : Set ℕ) (N : ℕ) : ℕ :=
  (minima ∩ Set.Iic N).ncard

theorem main :
    sociableMinima.Infinite ∧
      Tendsto (fun N : ℕ => (countUpTo divisibleMinima N : ℝ) / countUpTo sociableMinima N)
        atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a292217
