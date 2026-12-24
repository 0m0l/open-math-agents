import OMAReductions.R_oeis_a339247_R1

/-!
Split tail q at q = 300.
-/

namespace OMA.R_oeis_a339247_R1_H2_R1

open OMA.S_oeis_a339247

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≤ 300 → q % 3 ≠ 1 → (q = 3 ∨ 13 ≤ q) → ∃ p : ℕ, p.Prime ∧ inv p = 2 * q

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 300 < q → q % 3 ≠ 1 → (q = 3 ∨ 13 ≤ q) → ∃ p : ℕ, p.Prime ∧ inv p = 2 * q

theorem main : H1 → H2 → OMA.R_oeis_a339247_R1.H2 := by
  intro h1 h2 q hq hm hq3
  by_cases hle : q ≤ 300
  · exact h1 q hq hle hm hq3
  · exact h2 q hq (by omega) hm hq3

end OMA.R_oeis_a339247_R1_H2_R1
