import OMAReductions.R_oeis_a089305_R1_H1_R1

namespace OMA.R_oeis_a089305_R1_H1_R1_H1_R1

/-- Small prime divisors `q < 5` (`q ∈ {2, 3}`): `n * (n + 1) * (n + 2) + 1` is always coprime to 6. -/
def H1 : Prop :=
  ∀ n q : ℕ, 100 < n → n % 3 = 1 →
    q.Prime → q < 5 → q ^ 2 ≤ n * (n + 1) * (n + 2) + 1 →
    q ∣ n * (n + 1) * (n + 2) + 1 →
    ∃ m : ℕ, 5 ≤ m ∧ (n.ascFactorial m + 1).Prime

/-- Remaining prime divisors `5 ≤ q`. -/
def H2 : Prop :=
  ∀ n q : ℕ, 100 < n → n % 3 = 1 →
    q.Prime → 5 ≤ q → q ^ 2 ≤ n * (n + 1) * (n + 2) + 1 →
    q ∣ n * (n + 1) * (n + 2) + 1 →
    ∃ m : ℕ, 5 ≤ m ∧ (n.ascFactorial m + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a089305_R1_H1_R1.H1 := by
  intro h1 h2 n q hn hn3 hq hq2 hdvd
  by_cases hlt : q < 5
  · exact h1 n q hn hn3 hq hlt hq2 hdvd
  · exact h2 n q hn hn3 hq (by omega) hq2 hdvd

end OMA.R_oeis_a089305_R1_H1_R1_H1_R1
