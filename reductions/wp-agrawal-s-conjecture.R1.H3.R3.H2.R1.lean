import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R3

/-!
# Composite Lower Bound (`9 ≤ n`), Composite Exclusion (`p ∉ {8, 9, 10}`), and `p = 7` vs. `11 ≤ p` Split for `wp-agrawal-s-conjecture.R1.H3.R3.H2`

Unconditionally proves:
1. Every odd composite integer `n > 1` satisfies `9 ≤ n` (since `3, 5, 7` are prime).
2. Every prime `p ≥ 7` satisfies either `p = 7` or `11 ≤ p` (since `8, 9, 10` are composite).

Splits `wp-agrawal-s-conjecture.R1.H3.R3.H2` cleanly into:
- `H1`: the next threshold prime `p = 7` (with `9 ≤ n`, `Odd n`, `¬ n.Prime`);
- `H2`: all primes `11 ≤ p` (with `9 ≤ n`, `Odd n`, `¬ n.Prime`).
-/

namespace OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1

open Polynomial

private lemma nine_le_of_odd_composite {n : ℕ} (h1 : 1 < n) (hnp : ¬ n.Prime) (hodd : Odd n) :
    9 ≤ n := by
  by_contra hlt
  obtain ⟨k, rfl⟩ := hodd
  have hk : k ≤ 3 := by omega
  interval_cases k
  · omega
  · exact hnp (by decide)
  · exact hnp (by decide)
  · exact hnp (by decide)

private lemma seven_or_eleven_le {p : ℕ} (hp7 : 7 ≤ p) (hp : p.Prime) :
    p = 7 ∨ 11 ≤ p := by
  by_cases h11 : 11 ≤ p
  · exact Or.inr h11
  · left
    interval_cases p
    · rfl
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)

/-- Next prime threshold `p = 7` on odd composite `n ≥ 9`. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n → ¬ n.Prime → Odd n → Nat.Coprime n 7 →
    8 * n.minFac ≤ n →
    9 * n.minFac ≤ n →
    (IsPrimePow n → 7 < n.minFac) →
    7 ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → 7 ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ 7 - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    7 ∣ n ^ 2 - 1

/-- Higher primes `11 ≤ p` on odd composite `n ≥ 9`. -/
def H2 : Prop :=
  ∀ n p : ℕ, 9 ≤ n → ¬ n.Prime → Odd n → 11 ≤ p → p.Prime → Nat.Coprime n p →
    (p + 1) * n.minFac ≤ n →
    (p + 2) * n.minFac ≤ n →
    (IsPrimePow n → p < n.minFac) →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ p - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    p ∣ n ^ 2 - 1

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1_H3_R3.H2 := by
  intro h7 h11 n p hn hnp hodd hp7 hp hcop hr1 hr2 hpp hfer hwie hmult
  have hn9 : 9 ≤ n := nine_le_of_odd_composite hn hnp hodd
  rcases seven_or_eleven_le hp7 hp with rfl | hp11
  · exact h7 n hn9 hnp hodd hcop hr1 (hr2 hodd) hpp hfer hwie hmult
  · exact h11 n p hn9 hnp hodd hp11 hp hcop hr1 (hr2 hodd) hpp hfer hwie hmult

end OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1
