-- Credit: @wojcik-kacper
import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1

/-!
# Reduction `Erdos1160.erdos_1160.R2.H4.R1.H2.R1.H3.R1`

Splits `Erdos1160.erdos_1160.R2.H4.R1.H2.R1.H3` (`g (2 ^ a * p) ≤ g (2 ^ m)` for `2 ≤ a`,
odd prime `p` with `p ^ 2 < 2 ^ a`, `3 ≤ m`, and `2 ^ (m - 1) < 2 ^ a * p < 2 ^ m`) into
three disjoint regimes according to whether `2 ^ a ≤ p ^ 3` and whether `189 ≤ a`:

* `H1`: Large-exponent, cube-regime (`189 ≤ a`, `2 ^ a ≤ p ^ 3`, and `p ^ 2 < 2 ^ a`).
  Here `4 * a + 1 ≤ 3 * m`; the Burnside solvability upper bound
  `g (2 ^ a * p) ≤ (a + 1) * 2 ^ (a ^ 2 + 3 * a) * g (2 ^ a)` together with the PC bound
  on `g (2 ^ a)` is bounded above by Higman's lower bound for `g (2 ^ m)` once `189 ≤ a`.
* `H2`: Finite cube-regime (`2 ≤ a < 189`, `2 ^ a ≤ p ^ 3`, and `p ^ 2 < 2 ^ a`).
* `H3`: Smaller-prime regime (`p ^ 3 < 2 ^ a`, which automatically implies `p ^ 2 < 2 ^ a`
  since every odd prime satisfies `p ≥ 3`).
-/

namespace OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H3_R1

/-- Large-exponent cube regime (`189 ≤ a`, `2 ^ a ≤ p ^ 3`, and `p ^ 2 < 2 ^ a`). -/
def H1 : Prop :=
  ∀ a p m : ℕ, 189 ≤ a → p.Prime → Odd p → 2 ^ a ≤ p ^ 3 → p ^ 2 < 2 ^ a →
    3 ≤ m → 2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

/-- Finite cube regime (`2 ≤ a < 189`, `2 ^ a ≤ p ^ 3`, and `p ^ 2 < 2 ^ a`). -/
def H2 : Prop :=
  ∀ a p m : ℕ, 2 ≤ a → a < 189 → p.Prime → Odd p → 2 ^ a ≤ p ^ 3 → p ^ 2 < 2 ^ a →
    3 ≤ m → 2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

/-- Smaller-prime regime (`p ^ 3 < 2 ^ a`). -/
def H3 : Prop :=
  ∀ a p m : ℕ, 2 ≤ a → p.Prime → Odd p → p ^ 3 < 2 ^ a →
    3 ≤ m → 2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 a p m ha hp hodd hsq hm hlo hhi
  by_cases hcube : 2 ^ a ≤ p ^ 3
  · by_cases ha189 : 189 ≤ a
    · exact h1 a p m ha189 hp hodd hcube hsq hm hlo hhi
    · exact h2 a p m ha (Nat.lt_of_not_ge ha189) hp hodd hcube hsq hm hlo hhi
  · exact h3 a p m ha hp hodd (Nat.lt_of_not_ge hcube) hm hlo hhi

end OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H3_R1
