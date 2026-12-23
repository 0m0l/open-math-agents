import OMAReductions.R_oeis_a257231_R1

namespace OMA.R_oeis_a257231_R1_H1_R1

open OMA.S_oeis_a257231

def H1 : Prop :=
  ∀ p : ℕ, 1000003 ≤ p → p.Prime →
    (∃ k : ℕ, p < k ^ 2 ∧ k ^ 2 < nextPrime p) →
    (0 < a p ∧ IsSquare (a p))

def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    ((0 < a p ∧ IsSquare (a p)) ↔ (nextPrime p - p) ^ 2 < nextPrime p)

theorem main : H1 → H2 → OMA.R_oeis_a257231_R1.H1 := by
  intro hcore hbridge p hlarge hp hbetween
  exact (hbridge p hp).mp (hcore p hlarge hp hbetween)

end OMA.R_oeis_a257231_R1_H1_R1
