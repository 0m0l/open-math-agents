import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R1

/-!
# Reduction `Erdos1160.erdos_1160.R2.H4.R1.H1.R1`

Splits `OMA.R_Erdos1160_erdos_1160_R2_H4_R1.H1` (even orders `2 ^ a * u` with composite odd part
`u > 1`, `1 ≤ a`, `3 ≤ m`, `2 ^ (m - 1) < 2 ^ a * u < 2 ^ m`) into four exhaustive cases:

* `H1`: `2 * p ^ 2` for an odd prime `p` (solvable via index-2 Sylow `p`-subgroup; `g(2p²) ≤ 5`).
* `H2`: `2 * p * q` for distinct odd primes `p < q` (solvable via Schur-Zassenhaus; `g(2pq) ≤ 6`).
* `H3`: `2 ^ a * p ^ b` for an odd prime `p`, `2 ≤ b`, `2 ^ a ≤ (p ^ b) ^ 2`, and `62 ≤ m`
  (solvable unconditionally by Burnside's `p ^ a q ^ b` theorem).
* `H4`: all remaining composite odd-part orders.
-/

namespace OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H1_R1

/-- Orders `2 * p ^ 2` with `p` an odd prime. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → Odd p → 3 ≤ m →
    2 ^ (m - 1) < 2 * p ^ 2 → 2 * p ^ 2 < 2 ^ m →
    Erdos1160.g (2 * p ^ 2) ≤ Erdos1160.g (2 ^ m)

/-- Orders `2 * p * q` with odd primes `p < q`. -/
def H2 : Prop :=
  ∀ p q m : ℕ, p.Prime → q.Prime → Odd p → Odd q → p < q → 3 ≤ m →
    2 ^ (m - 1) < 2 * (p * q) → 2 * (p * q) < 2 ^ m →
    Erdos1160.g (2 * (p * q)) ≤ Erdos1160.g (2 ^ m)

/-- Two-prime composite orders `2 ^ a * p ^ b` (`b ≥ 2`, `2 ^ a ≤ (p ^ b) ^ 2`, `62 ≤ m`). -/
def H3 : Prop :=
  ∀ a p b m : ℕ, 1 ≤ a → p.Prime → Odd p → 2 ≤ b →
    2 ^ a ≤ (p ^ b) ^ 2 → 62 ≤ m →
    2 ^ (m - 1) < 2 ^ a * p ^ b → 2 ^ a * p ^ b < 2 ^ m →
    Erdos1160.g (2 ^ a * p ^ b) ≤ Erdos1160.g (2 ^ m)

/-- Remaining even orders with composite odd part `u`. -/
def H4 : Prop :=
  ∀ a u m : ℕ, 1 ≤ a → 1 < u → Odd u → ¬ u.Prime → 3 ≤ m →
    ¬ (a = 1 ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ u = p ^ 2) →
    ¬ (a = 1 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p < q ∧ u = p * q) →
    ¬ (62 ≤ m ∧ ∃ p b : ℕ, p.Prime ∧ Odd p ∧ 2 ≤ b ∧ u = p ^ b ∧ 2 ^ a ≤ (p ^ b) ^ 2) →
    2 ^ (m - 1) < 2 ^ a * u → 2 ^ a * u < 2 ^ m →
    Erdos1160.g (2 ^ a * u) ≤ Erdos1160.g (2 ^ m)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1160_erdos_1160_R2_H4_R1.H1 := by
  intro h1 h2 h3 h4 a u m ha hu1 hodd hnp hm hlo hhi
  by_cases c1 : a = 1 ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ u = p ^ 2
  · rcases c1 with ⟨rfl, p, hp, hpo, rfl⟩
    rw [pow_one] at hlo hhi ⊢
    exact h1 p m hp hpo hm hlo hhi
  · by_cases c2 : a = 1 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p < q ∧ u = p * q
    · rcases c2 with ⟨rfl, p, q, hp, hq, hpo, hqo, hpq, rfl⟩
      rw [pow_one] at hlo hhi ⊢
      exact h2 p q m hp hq hpo hqo hpq hm hlo hhi
    · by_cases c3 : 62 ≤ m ∧ ∃ p b : ℕ, p.Prime ∧ Odd p ∧ 2 ≤ b ∧ u = p ^ b ∧ 2 ^ a ≤ (p ^ b) ^ 2
      · rcases c3 with ⟨hm62, p, b, hp, hpo, hb, rfl, hle⟩
        exact h3 a p b m ha hp hpo hb hle hm62 hlo hhi
      · exact h4 a u m ha hu1 hodd hnp hm c1 c2 c3 hlo hhi

end OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H1_R1
