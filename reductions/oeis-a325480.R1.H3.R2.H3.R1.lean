import OMAReductions.R_oeis_a325480_R1_H3_R2

/-!
# Split the width-36 owner seeds into four ranges

Source: https://oeis.org/A325480
Parent reduction: reductions/oeis-a325480.R1.H3.R2.lean by @parton69.

H3 of the parent asks that all 71 width-36 owner seeds pass the modular sieve.
Checking them all at once in the kernel is far beyond one file: an exact search
finds about 894 thousand tree nodes and 48 million rank tests in total, with no
surviving layout. The seeds are split into four ranges of about equal cost
(about 12 million rank tests each), so each range can be certified separately
with the certificate method of PR 225442.
-/

namespace OMA.R_oeis_a325480_R1_H3_R2_H3_R1

open private A325480Modular.checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2

/-- Width-36 seeds 0 to 24. -/
def H1 : Prop := ∀ i < 25, A325480Modular.checkOwnerSeed 36 i = true

/-- Width-36 seeds 25 to 34. -/
def H2 : Prop := ∀ i < 35, 25 ≤ i → A325480Modular.checkOwnerSeed 36 i = true

/-- Width-36 seeds 35 to 45. -/
def H3 : Prop := ∀ i < 46, 35 ≤ i → A325480Modular.checkOwnerSeed 36 i = true

/-- Width-36 seeds 46 to 70. -/
def H4 : Prop := ∀ i < 71, 46 ≤ i → A325480Modular.checkOwnerSeed 36 i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a325480_R1_H3_R2.H3 := by
  intro h1 h2 h3 h4 i hi
  by_cases a : i < 25
  · exact h1 i a
  · by_cases b : i < 35
    · exact h2 i b (by omega)
    · by_cases c : i < 46
      · exact h3 i c (by omega)
      · exact h4 i hi (by omega)

end OMA.R_oeis_a325480_R1_H3_R2_H3_R1
