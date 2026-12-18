import OMAReductions.R_oeis_a000215_R1

-- Reduction oeis-a000215.R1.H2.R1 of step oeis-a000215.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Exponent `n` bands for the two-prime factor bound; open rest beyond `10 000`.
-/

namespace OMA.R_oeis_a000215_R1_H2_R1

/-- Indices `20 ≤ n ≤ 100`. -/
def H1 : Prop :=
  ∀ n p q : ℕ, 20 ≤ n → n ≤ 100 → p.Prime → q.Prime → p ≤ q →
    p * q = 2 ^ (2 ^ n) + 1 → p < 3 * 2 ^ ((2 ^ n) / 2 - n - 2)

/-- Indices `100 < n ≤ 1 000`. -/
def H2 : Prop :=
  ∀ n p q : ℕ, 100 < n → n ≤ 1000 → p.Prime → q.Prime → p ≤ q →
    p * q = 2 ^ (2 ^ n) + 1 → p < 3 * 2 ^ ((2 ^ n) / 2 - n - 2)

/-- Indices `1 000 < n ≤ 10 000`. -/
def H3 : Prop :=
  ∀ n p q : ℕ, 1000 < n → n ≤ 10000 → p.Prime → q.Prime → p ≤ q →
    p * q = 2 ^ (2 ^ n) + 1 → p < 3 * 2 ^ ((2 ^ n) / 2 - n - 2)

/-- The open rest: indices `n > 10 000`. -/
def H4 : Prop :=
  ∀ n p q : ℕ, 10000 < n → p.Prime → q.Prime → p ≤ q →
    p * q = 2 ^ (2 ^ n) + 1 → p < 3 * 2 ^ ((2 ^ n) / 2 - n - 2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000215_R1.H2 := by
  intro h1 h2 h3 h4 n p q hn hp hq hpq hprod
  by_cases c1 : n ≤ 100
  · exact h1 n p q hn c1 hp hq hpq hprod
  by_cases c2 : n ≤ 1000
  · exact h2 n p q (by omega) c2 hp hq hpq hprod
  by_cases c3 : n ≤ 10000
  · exact h3 n p q (by omega) c3 hp hq hpq hprod
  exact h4 n p q (by omega) hp hq hpq hprod

end OMA.R_oeis_a000215_R1_H2_R1