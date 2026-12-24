import OMAReductions.R_oeis_a269304_R3

-- Reduction oeis-a269304.R3.H1.R1 of step oeis-a269304.R3.H1
-- Credit: @haroun-wq
-- Split the multiple-of-four case by the 2-adic valuation of m:
-- m = 4 (mod 8) and 8 | m are the two possible shapes when 4 | m.

namespace OMA.R_oeis_a269304_R3_H1_R1

open OMA.S_oeis_a269304

/-- The case m ≡ 4 (mod 8) of adjacent meeting for eligible non-powers of two. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → m % 8 = 4 → (¬ ∃ e : ℕ, m = 2 ^ e) →
    (∃ d : ℕ, d ∣ m ∧ max 1 (m.primeFactors.sup id) < d ∧ (d - 1).Prime) →
    ∃ i j : ℕ, (step^[i]) m = (step^[j]) (m + 1)

/-- The case 8 | m of adjacent meeting for eligible non-powers of two. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → 8 ∣ m → (¬ ∃ e : ℕ, m = 2 ^ e) →
    (∃ d : ℕ, d ∣ m ∧ max 1 (m.primeFactors.sup id) < d ∧ (d - 1).Prime) →
    ∃ i j : ℕ, (step^[i]) m = (step^[j]) (m + 1)

theorem main : H1 → H2 → OMA.R_oeis_a269304_R3.H1 := by
  intro h4 h8 m hm hdiv hnp hel
  have hmod4 : m % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv
  have hlt : m % 8 < 8 := Nat.mod_lt m (by decide)
  have hcases : m % 8 = 4 ∨ m % 8 = 0 := by omega
  rcases hcases with hcase | hcase
  · exact h4 m hm hcase hnp hel
  · exact h8 m hm (Nat.dvd_iff_mod_eq_zero.mpr hcase) hnp hel

end OMA.R_oeis_a269304_R3_H1_R1
