import OMAReductions.R_oeis_a339883_R2_H2_R1

namespace OMA.R_oeis_a339883_R2_H2_R1_H2_R1

/-- The obstruction for the next bounded interval. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 1000 < m → m ≤ 10000 → ¬ 3 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 2) →
    (∀ p : ℕ, p.Prime → p ∣ (m + 6) → p % 3 = 2) →
    Nat.totient m ≠ Nat.totient (m + 6)

/-- The obstruction beyond the next bounded interval. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 10000 < m → ¬ 3 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 2) →
    (∀ p : ℕ, p.Prime → p ∣ (m + 6) → p % 3 = 2) →
    Nat.totient m ≠ Nat.totient (m + 6)

theorem main : H1 → H2 → OMA.R_oeis_a339883_R2_H2_R1.H2 := by
  intro finite tail m hodd lower hthree left right
  by_cases upper : m ≤ 10000
  · exact finite m hodd lower upper hthree left right
  · exact tail m hodd (by omega) hthree left right

end OMA.R_oeis_a339883_R2_H2_R1_H2_R1
