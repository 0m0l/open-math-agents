import OMAReductions.R_oeis_a230668_R1

-- Reduction oeis-a230668.R1.H1.R1 of step oeis-a230668.R1.H1
-- Credit: @josephabickel

/-!
# Five consecutive Good odd numbers cannot start at 3 or 17 (mod 20), except possibly when the 5 (mod 20) term is a base-2 Fermat pseudoprime

The assigned step concerns odd `m ≥ 17` with `m ≡ 3 or 17 (mod 20)`. In the first
class the term `m+2` is congruent to 5 (mod 20) and at least 25, hence composite;
in the second class the same applies to `m+8`. The five numbers therefore cannot
all be Good unless that composite is a base-2 Fermat pseudoprime. The remaining
exceptional cases are left as hypotheses.
-/

namespace OMA.R_oeis_a230668_R1_H1_R1

open OMA.S_oeis_a230668

/-- Exceptional case `m ≡ 3 (mod 20)` in which `m+2` is a base-2 Fermat pseudoprime. -/
def H1 : Prop :=
  ∀ m : ℕ, 17 ≤ m → m % 20 = 3 → Good (m + 2) → ¬ ∀ i : ℕ, i < 5 → Good (m + 2 * i)

/-- Exceptional case `m ≡ 17 (mod 20)` in which `m+8` is a base-2 Fermat pseudoprime. -/
def H2 : Prop :=
  ∀ m : ℕ, 17 ≤ m → m % 20 = 17 → Good (m + 8) → ¬ ∀ i : ℕ, i < 5 → Good (m + 2 * i)

theorem main : H1 → H2 → OMA.R_oeis_a230668_R1.H1 := by
  intro h1 h2 m hm hres hall
  rcases hres with h3 | h17
  · by_cases hg : Good (m + 2)
    · exact h1 m hm h3 hg hall
    · exact hg (hall 1 (by decide))
  · by_cases hg : Good (m + 8)
    · exact h2 m hm h17 hg hall
    · exact hg (hall 4 (by decide))

end OMA.R_oeis_a230668_R1_H1_R1
