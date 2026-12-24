import OMAReductions.R_oeis_a007366_R1_H2_R1_H2_R1

namespace OMA.R_oeis_a007366_R1_H2_R1_H2_R1_H1_R1

/-- Even case of `oeis-a007366.R1.H2.R1.H2.R1.H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → n.Coprime 30 → Squarefree n → 10 ^ 10807 < n →
    ¬ ∀ p : ℕ, p.Prime → (p ∣ n ↔ 5 < p ∧
      (p - 1 ∣ 40 * n ∨ ∃ e : ℕ, e ∣ 8 * n ∧ p = 20 * e + 1))

/-- Odd case of `oeis-a007366.R1.H2.R1.H2.R1.H1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → n.Coprime 30 → Squarefree n → 10 ^ 10807 < n →
    ¬ ∀ p : ℕ, p.Prime → (p ∣ n ↔ 5 < p ∧
      (p - 1 ∣ 40 * n ∨ ∃ e : ℕ, e ∣ 8 * n ∧ p = 20 * e + 1))

theorem main : H1 → H2 → OMA.R_oeis_a007366_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_oeis_a007366_R1_H2_R1_H2_R1_H1_R1
