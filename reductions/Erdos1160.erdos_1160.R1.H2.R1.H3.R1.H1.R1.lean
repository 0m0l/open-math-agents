import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1
import Mathlib.Tactic

/-!
Splits three infinite group-theoretic families out of the large-deficit step
`Erdos1160.erdos_1160.R1.H2.R1.H3.R1.H1`:

* `H1`: large prime cofactor `q = p` with `2 ^ a < p` and `a ≥ 2` (`g (2^a * p) ≤ g (2^(m-1))`);
* `H2`: orders `2 * p^2` for odd primes `p` (`g (2 * p^2) ≤ 5 ≤ g 16 ≤ g (2^(m-1))`);
* `H3`: orders `2 * p * r` for distinct odd primes `p < r` (`g (2 * p * r) ≤ 6 ≤ g 16 ≤ g (2^(m-1))`);
* `H4`: all remaining triples `(a, q, m)`.
-/

open Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1_H1_R1

/-- Large prime cofactors `n = 2^a * p` with `a ≥ 2` and `2^a < p`. -/
def H1 : Prop :=
  ∀ a p m : ℕ, 5 ≤ m → 2 ≤ a → a ≤ m - 4 → p.Prime → 2 ^ a < p →
    2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    g (2 ^ a * p) ≤ g (2 ^ (m - 1))

/-- Orders `n = 2 * p^2` for odd primes `p`. -/
def H2 : Prop :=
  ∀ p m : ℕ, 5 ≤ m → p.Prime → Odd p →
    2 ^ (m - 1) < 2 * p ^ 2 → 2 * p ^ 2 < 2 ^ m →
    g (2 * p ^ 2) ≤ g (2 ^ (m - 1))

/-- Squarefree triple-prime orders `n = 2 * p * r` for odd primes `p < r`. -/
def H3 : Prop :=
  ∀ p r m : ℕ, 5 ≤ m → p.Prime → r.Prime → Odd p → Odd r → p < r →
    2 ^ (m - 1) < 2 * (p * r) → 2 * (p * r) < 2 ^ m →
    g (2 * (p * r)) ≤ g (2 ^ (m - 1))

/-- Remaining large-deficit orders `(a, q, m)`. -/
def H4 : Prop :=
  ∀ a q m : ℕ, 5 ≤ m → 1 ≤ a → a ≤ m - 4 → Odd q → 9 ≤ q →
    ¬ (a = 1 ∧ q.Prime) →
    ¬ (2 ≤ a ∧ q.Prime ∧ 2 ^ a < q) →
    ¬ (a = 1 ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ q = p ^ 2) →
    ¬ (a = 1 ∧ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ Odd p ∧ Odd r ∧ p < r ∧ q = p * r) →
    2 ^ (m - 1) < 2 ^ a * q → 2 ^ a * q < 2 ^ m →
    g (2 ^ a * q) ≤ g (2 ^ (m - 1))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 a q m hm ha haq hq hq9 hnot2p hlo hhi
  by_cases c1 : 2 ≤ a ∧ q.Prime ∧ 2 ^ a < q
  · exact h1 a q m hm c1.1 haq c1.2.1 c1.2.2 hlo hhi
  by_cases c2 : a = 1 ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ q = p ^ 2
  · obtain ⟨rfl, p, hp, hpo, rfl⟩ := c2
    rw [pow_one] at hlo hhi ⊢
    exact h2 p m hm hp hpo hlo hhi
  by_cases c3 : a = 1 ∧ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ Odd p ∧ Odd r ∧ p < r ∧ q = p * r
  · obtain ⟨rfl, p, r, hp, hr, hpo, hro, hlt, rfl⟩ := c3
    rw [pow_one] at hlo hhi ⊢
    exact h3 p r m hm hp hr hpo hro hlt hlo hhi
  exact h4 a q m hm ha haq hq hq9 hnot2p c1 c2 c3 hlo hhi

end OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1_H1_R1
