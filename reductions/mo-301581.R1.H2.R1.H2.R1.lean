import OMAReductions.R_mo_301581_R1_H2_R1

namespace OMA.R_mo_301581_R1_H2_R1_H2_R1

/-- Initial range `10000 < n ≤ 10015`: explicit representations `n = a^2 + b^2 + centralBinom c + centralBinom d`. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10015 → 1 < n →
    ¬ (∃ s : ℕ, 2 ≤ s ∧ s ≤ 4 ∧ s ≤ n ∧ (∀ q ∈ (n - s).primeFactors, q % 4 = 3 → Even (padicValNat q (n - s)))) →
    ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + Nat.centralBinom c + Nat.centralBinom d

/-- Remaining integers `10015 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10015 < n → 1 < n →
    ¬ (∃ s : ℕ, 2 ≤ s ∧ s ≤ 4 ∧ s ≤ n ∧ (∀ q ∈ (n - s).primeFactors, q % 4 = 3 → Even (padicValNat q (n - s)))) →
    ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + Nat.centralBinom c + Nat.centralBinom d

theorem main : H1 → H2 → OMA.R_mo_301581_R1_H2_R1.H2 := by
  intro h1 h2 n hgt h1n hno
  by_cases hle : n ≤ 10015
  · exact h1 n hgt hle h1n hno
  · exact h2 n (by omega) h1n hno

end OMA.R_mo_301581_R1_H2_R1_H2_R1
