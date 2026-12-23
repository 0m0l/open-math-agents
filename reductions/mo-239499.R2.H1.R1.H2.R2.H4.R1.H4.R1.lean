import OMAReductions.R_mo_239499_R2_H1_R1_H2_R2_H4_R1

namespace OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1_H4_R1

def H1 : Prop :=
  ∀ d : ℕ, 1202 < d → d ≤ 1214 → d % 4 = 2 →
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 2 ^ d + 1 → q ∣ 2 ^ d + 1 →
      73 < p → p ≤ q → d = orderOf ((2 : ZMod p), (2 : ZMod q)) / 2 →
        ∀ n : ℕ, n % 2 = 1 → 2 * d ∣ n ^ 2 + 3 → p * q ≠ 4 + n ^ 2

def H2 : Prop :=
  ∀ d : ℕ, 1214 < d → d ≤ 1226 → d % 4 = 2 →
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 2 ^ d + 1 → q ∣ 2 ^ d + 1 →
      73 < p → p ≤ q → d = orderOf ((2 : ZMod p), (2 : ZMod q)) / 2 →
        ∀ n : ℕ, n % 2 = 1 → 2 * d ∣ n ^ 2 + 3 → p * q ≠ 4 + n ^ 2

def H3 : Prop :=
  ∀ d : ℕ, 1226 < d → d < 1262 → d % 4 = 2 →
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 2 ^ d + 1 → q ∣ 2 ^ d + 1 →
      73 < p → p ≤ q → d = orderOf ((2 : ZMod p), (2 : ZMod q)) / 2 →
        ∀ n : ℕ, n % 2 = 1 → 2 * d ∣ n ^ 2 + 3 → p * q ≠ 4 + n ^ 2

def H4 : Prop :=
  ∀ d : ℕ, 1262 ≤ d → d % 4 = 2 →
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 2 ^ d + 1 → q ∣ 2 ^ d + 1 →
      73 < p → p ≤ q → d = orderOf ((2 : ZMod p), (2 : ZMod q)) / 2 →
        ∀ n : ℕ, n % 2 = 1 → 2 * d ∣ n ^ 2 + 3 → p * q ≠ 4 + n ^ 2

/-- Partition the least common exponent interval of the parent step. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1.H4 := by
  intro h1 h2 h3 h4 d lo hmod p q hp hq hpd hqd hpbig hpq hd n hn hdiv
  by_cases hi1 : d ≤ 1214
  · exact h1 d lo hi1 hmod p q hp hq hpd hqd hpbig hpq hd n hn hdiv
  by_cases hi2 : d ≤ 1226
  · exact h2 d (by omega) hi2 hmod p q hp hq hpd hqd hpbig hpq hd n hn hdiv
  by_cases hi3 : d < 1262
  · exact h3 d (by omega) hi3 hmod p q hp hq hpd hqd hpbig hpq hd n hn hdiv
  · exact h4 d (by omega) hmod p q hp hq hpd hqd hpbig hpq hd n hn hdiv

end OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1_H4_R1
