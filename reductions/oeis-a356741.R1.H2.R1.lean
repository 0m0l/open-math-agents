import OMAReductions.R_oeis_a356741_R1

/-!
Split tail 1000 < q at q = 1300.
-/

namespace OMA.R_oeis_a356741_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, 1000 < q → q ≤ 1300 → q.Prime → q ≠ 2 → ¬ (q + 2).Prime → ¬ (q + 6).Prime → ¬ (q + 30).Prime → ∃ p : ℕ, p.Prime ∧ (q + primorial p).Prime

def H2 : Prop :=
  ∀ q : ℕ, 1300 < q → q.Prime → q ≠ 2 → ¬ (q + 2).Prime → ¬ (q + 6).Prime → ¬ (q + 30).Prime → ∃ p : ℕ, p.Prime ∧ (q + primorial p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a356741_R1.H2 := by
  intro h1 h2 q hq hqp hne h2q h6q h30q
  by_cases hle : q ≤ 1300
  · exact h1 q hq hle hqp hne h2q h6q h30q
  · exact h2 q (by omega) hqp hne h2q h6q h30q

end OMA.R_oeis_a356741_R1_H2_R1
