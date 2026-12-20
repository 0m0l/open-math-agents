import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R1

/-!
# Reduction `Erdos1160.erdos_1160.R2.H4.R1.H2.R1`

Splits `Erdos1160.erdos_1160.R2.H4.R1.H2` (`g (2 ^ a * p) ≤ g (2 ^ m)` for `2 ≤ a`,
odd prime `p ≤ 2 ^ a`, `3 ≤ m`, and `2 ^ (m - 1) < 2 ^ a * p < 2 ^ m`) into three disjoint regimes:

* `H1`: Large-exponent, large-prime regime (`24 ≤ a` and `2 ^ a ≤ p ^ 2`). Here `3 * a < 2 * m`;
  every group of order `2 ^ a * p` is solvable by Burnside's `p ^ a q ^ b` theorem, giving the
  elementary upper bound `g (2 ^ a * p) ≤ (a + 1) * 2 ^ (a ^ 2 + 3 * a) * g (2 ^ a)`, which is
  strictly below Higman's lower bound for `g (2 ^ m)` once `a ≥ 24`.
* `H2`: Finite large-prime regime (`2 ≤ a < 24` and `2 ^ a ≤ p ^ 2`).
* `H3`: Small-prime regime (`p ^ 2 < 2 ^ a`, including fixed small odd primes `p = 3, 5, 7, ...`),
  isolating the effective automorphism-moment core.
-/

namespace OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1

/-- Large-exponent, large-prime regime (`24 ≤ a` and `2 ^ a ≤ p ^ 2`). -/
def H1 : Prop :=
  ∀ a p m : ℕ, 24 ≤ a → p.Prime → Odd p → 2 ^ a ≤ p ^ 2 → p ≤ 2 ^ a →
    3 ≤ m → 2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

/-- Finite large-prime regime (`2 ≤ a < 24` and `2 ^ a ≤ p ^ 2`). -/
def H2 : Prop :=
  ∀ a p m : ℕ, 2 ≤ a → a < 24 → p.Prime → Odd p → 2 ^ a ≤ p ^ 2 → p ≤ 2 ^ a →
    3 ≤ m → 2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

/-- Small-prime regime (`p ^ 2 < 2 ^ a`). -/
def H3 : Prop :=
  ∀ a p m : ℕ, 2 ≤ a → p.Prime → Odd p → p ^ 2 < 2 ^ a →
    3 ≤ m → 2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_R2_H4_R1.H2 := by
  intro h1 h2 h3 a p m ha hp hodd hle hm hlo hhi
  by_cases hsq : 2 ^ a ≤ p ^ 2
  · by_cases ha24 : 24 ≤ a
    · exact h1 a p m ha24 hp hodd hsq hle hm hlo hhi
    · exact h2 a p m ha (Nat.lt_of_not_ge ha24) hp hodd hsq hle hm hlo hhi
  · exact h3 a p m ha hp hodd (Nat.lt_of_not_ge hsq) hm hlo hhi

end OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1
