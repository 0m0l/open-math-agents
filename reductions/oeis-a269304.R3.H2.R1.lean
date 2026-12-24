import OMAReductions.R_oeis_a269304_R3

-- Reduction oeis-a269304.R3.H2.R1 of step oeis-a269304.R3.H2
-- Credit: @haroun-wq
-- Split the residue-two case by whether 3 also divides m, separating the
-- mixed factors (3 together with a prime ≡ 3 mod 4 at least 7) from the
-- 3-free instances.

namespace OMA.R_oeis_a269304_R3_H2_R1

open OMA.S_oeis_a269304

/-- The case 3 | m of adjacent meeting in residue two modulo four. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → m % 4 = 2 → 3 ∣ m →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 4 = 3 ∧ 7 ≤ p) →
    (∃ d : ℕ, d ∣ m ∧ max 1 (m.primeFactors.sup id) < d ∧ (d - 1).Prime) →
    ∃ i j : ℕ, (step^[i]) m = (step^[j]) (m + 1)

/-- The case 3 ∤ m of adjacent meeting in residue two modulo four. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → m % 4 = 2 → ¬ 3 ∣ m →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 4 = 3 ∧ 7 ≤ p) →
    (∃ d : ℕ, d ∣ m ∧ max 1 (m.primeFactors.sup id) < d ∧ (d - 1).Prime) →
    ∃ i j : ℕ, (step^[i]) m = (step^[j]) (m + 1)

theorem main : H1 → H2 → OMA.R_oeis_a269304_R3.H2 := by
  intro h3 hfree m hm hres hp hel
  by_cases hdiv3 : 3 ∣ m
  · exact h3 m hm hres hdiv3 hp hel
  · exact hfree m hm hres hdiv3 hp hel

end OMA.R_oeis_a269304_R3_H2_R1
