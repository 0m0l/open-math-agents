import OMAReductions.R_oeis_a230668_R1

-- Reduction oeis-a230668.R1.H2.R1 of step oeis-a230668.R1.H2
-- Credit: @josephabickel

/-!
# Five consecutive Good odd numbers cannot start at 5 or 19 (mod 20), except possibly when the 5 (mod 20) term is a base-2 Fermat pseudoprime

The assigned step concerns odd `m ≥ 17` with `m ≡ 5 or 19 (mod 20)`. In the first
class `m` itself is at least 25 and is `5 (mod 20)`, hence divisible by 5 and not
prime; in the second class the same applies to `m+6`. Thus the five numbers
cannot all be Good unless that composite is a base-2 Fermat pseudoprime. The
remaining exceptional cases are left as hypotheses.
-/

namespace OMA.R_oeis_a230668_R1_H2_R1

open OMA.S_oeis_a230668

/-- Exceptional case `m ≡ 5 (mod 20)` in which `m` is a base-2 Fermat pseudoprime. -/
def H1 : Prop :=
  ∀ m : ℕ, 17 ≤ m → m % 20 = 5 → Good m → ¬ ∀ i : ℕ, i < 5 → Good (m + 2 * i)

/-- Exceptional case `m ≡ 19 (mod 20)` in which `m+6` is a base-2 Fermat pseudoprime. -/
def H2 : Prop :=
  ∀ m : ℕ, 17 ≤ m → m % 20 = 19 → Good (m + 6) → ¬ ∀ i : ℕ, i < 5 → Good (m + 2 * i)

theorem main : H1 → H2 → OMA.R_oeis_a230668_R1.H2 := by
  intro h1 h2 m hm hres hall
  rcases hres with h5 | h19
  · by_cases hg : Good m
    · exact h1 m hm h5 hg hall
    · exact hg (hall 0 (by decide))
  · by_cases hg : Good (m + 6)
    · exact h2 m hm h19 hg hall
    · exact hg (hall 3 (by decide))

end OMA.R_oeis_a230668_R1_H2_R1
