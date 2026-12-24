import OMAStatements.S_oeis_a386888

/-!
Split the odd and even sum-of-three-consecutive-primes conjectures in OEIS A386888 into H1 and H2.
-/

namespace OMA.R_oeis_a386888_R1

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 905 < n →
    ∃ u v : ℕ, OMA.S_oeis_a386888.isSumThreeConsecutivePrimes u ∧
      OMA.S_oeis_a386888.isSumThreeConsecutivePrimes v ∧ v ≤ n / 2 ∧ u + 2 * v = n

def H2 : Prop :=
  ∀ n : ℕ, Even n → 1466 < n →
    ∃ u v : ℕ, OMA.S_oeis_a386888.isSumThreeConsecutivePrimes u ∧
      OMA.S_oeis_a386888.isSumThreeConsecutivePrimes v ∧ v ≤ n / 2 ∧ u + v = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a386888.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a386888_R1
