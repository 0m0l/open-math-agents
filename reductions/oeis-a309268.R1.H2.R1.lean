import OMAReductions.R_oeis_a309268_R1

/-!
For a three-prime Carmichael number there are always at least two
prime divisors failing the Giuga test. This also covers the case
where the given prime itself passes the test.
-/

namespace OMA.R_oeis_a309268_R1_H2_R1

open OMA.S_oeis_a309268

/-- At most three prime factors. There is a failure outside any given prime divisor. -/
def H1 : Prop :=
  ∀ m : ℕ, IsCarmichael m → m.primeFactors.card ≤ 3 →
    ∀ P : ℕ, P.Prime → P ∣ m →
      ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ P ∧ ¬ q ∣ (m / q - 1)

/-- Four or more prime factors. -/
def H2 : Prop :=
  ∀ m : ℕ, IsCarmichael m → 4 ≤ m.primeFactors.card →
    ∀ P : ℕ, P.Prime → P ∣ m → ¬ P ∣ (m / P - 1) →
      ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ P ∧ ¬ q ∣ (m / q - 1)

theorem main : H1 → H2 → OMA.R_oeis_a309268_R1.H2 := by
  intro small large m hm P hp hd hf
  by_cases h : m.primeFactors.card ≤ 3
  · exact small m hm h P hp hd
  · exact large m hm (by omega) P hp hd hf

end OMA.R_oeis_a309268_R1_H2_R1
