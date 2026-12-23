import OMAStatements.S_oeis_a225835
import Mathlib

namespace OMA.R_oeis_a225835_R1

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → p.Prime → q.Prime →
    13 * p ^ 2 ≠ 11 * q ^ 2 + 2 ∧ 15 * p ^ 2 ≠ 13 * q ^ 2 + 2

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → p.Prime → q.Prime →
    13 * p ^ 2 ≠ 11 * q ^ 2 + 2 ∧ 15 * p ^ 2 ≠ 13 * q ^ 2 + 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225835.main := by
  intro h1 h2
  constructor
  · rintro ⟨p, q, hp, hq, heq⟩
    by_cases hle : p ≤ 300
    · exact (h1 p q hle hp hq).1 heq
    · exact (h2 p q (by omega) hp hq).1 heq
  · rintro ⟨p, q, hp, hq, heq⟩
    by_cases hle : p ≤ 300
    · exact (h1 p q hle hp hq).2 heq
    · exact (h2 p q (by omega) hp hq).2 heq

end OMA.R_oeis_a225835_R1
