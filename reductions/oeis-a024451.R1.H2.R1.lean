import OMAReductions.R_oeis_a024451_R1

-- Reduction oeis-a024451.R1.H2.R1 of step oeis-a024451.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Four finite prime-size bands (each a finite check for witnesses later) and the open rest.
-/

namespace OMA.R_oeis_a024451_R1_H2_R1

open OMA.S_oeis_a024451 (a)

/-- Primes `1000 < r ≤ 10 000`. -/
def H1 : Prop :=
  ∀ r : ℕ, r.Prime → 1000 < r → r ≤ 10000 →
    r ∣ a (Nat.count Nat.Prime r) → ¬ r ∣ a (Nat.count Nat.Prime r) / r

/-- Primes `10 000 < r ≤ 100 000`. -/
def H2 : Prop :=
  ∀ r : ℕ, r.Prime → 10000 < r → r ≤ 100000 →
    r ∣ a (Nat.count Nat.Prime r) → ¬ r ∣ a (Nat.count Nat.Prime r) / r

/-- Primes `100 000 < r ≤ 1 000 000`. -/
def H3 : Prop :=
  ∀ r : ℕ, r.Prime → 100000 < r → r ≤ 1000000 →
    r ∣ a (Nat.count Nat.Prime r) → ¬ r ∣ a (Nat.count Nat.Prime r) / r

/-- The open rest: primes `r > 1 000 000`. -/
def H4 : Prop :=
  ∀ r : ℕ, r.Prime → 1000000 < r →
    r ∣ a (Nat.count Nat.Prime r) → ¬ r ∣ a (Nat.count Nat.Prime r) / r

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a024451_R1.H2 := by
  intro h1 h2 h3 h4 r hrp hr1000 hdiv
  by_cases c1 : r ≤ 10000
  · exact h1 r hrp hr1000 c1 hdiv
  by_cases c2 : r ≤ 100000
  · exact h2 r hrp (by omega) c2 hdiv
  by_cases c3 : r ≤ 1000000
  · exact h3 r hrp (by omega) c3 hdiv
  exact h4 r hrp (by omega) hdiv

end OMA.R_oeis_a024451_R1_H2_R1