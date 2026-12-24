import OMAReductions.R_oeis_a005097_R1

open OMA.S_oeis_a005097
namespace OMA.R_oeis_a005097_R1_H2_R1

/-- Even case of `oeis-a005097.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 97234 ≤ n → ¬ (n+1).Prime →
    (∀ a : ℕ, a ≤ 179 → inA005097 a → ¬ (2*(n-a)+1).Prime) →
    ∃ a b : ℕ, 179 < a ∧ a < b ∧ inA005097 a ∧ inA005097 b ∧ a+b=n

/-- Odd case of `oeis-a005097.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 97234 ≤ n → ¬ (n+1).Prime →
    (∀ a : ℕ, a ≤ 179 → inA005097 a → ¬ (2*(n-a)+1).Prime) →
    ∃ a b : ℕ, 179 < a ∧ a < b ∧ inA005097 a ∧ inA005097 b ∧ a+b=n

theorem main : H1 → H2 → OMA.R_oeis_a005097_R1.H2 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_oeis_a005097_R1_H2_R1
