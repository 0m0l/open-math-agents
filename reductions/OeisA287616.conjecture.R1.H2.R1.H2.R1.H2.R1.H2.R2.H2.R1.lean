import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-!
# Content descent by least prime factor of the gcd

Parent H2 asks for a same-norm odd representation of `120n+23` by
`135a²+5b²+27c²` with strictly smaller triple content whenever the content
exceeds 1. Empirically (and as in CGQFG26 move calculus) the content of an odd
representation of a number `≡ 23 [ZMOD 120]` is never divisible by `2` or `3`,
so the least prime factor is at least `5`. Split the descent into three
chambers by that least prime: `5`, `7`, and `≥ 11`. Each chamber can then be
attacked with a single similarity/move family.
-/

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1

/-- Content descent when `5` divides the triple gcd. -/
def H1 : Prop :=
  ∀ (n : ℕ) (a b c : ℤ),
    n ∉ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ) →
    135 * a ^ 2 + 5 * b ^ 2 + 27 * c ^ 2 = 120 * (n : ℤ) + 23 →
    a % 2 = 1 → b % 2 = 1 → c % 2 = 1 →
    5 ∣ a.natAbs.gcd (b.natAbs.gcd c.natAbs) →
    ∃ x y z : ℤ,
      135 * x ^ 2 + 5 * y ^ 2 + 27 * z ^ 2 = 120 * (n : ℤ) + 23 ∧
        x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 ∧
        x.natAbs.gcd (y.natAbs.gcd z.natAbs) < a.natAbs.gcd (b.natAbs.gcd c.natAbs)

/-- Content descent when `7` divides the triple gcd but `5` does not. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a b c : ℤ),
    n ∉ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ) →
    135 * a ^ 2 + 5 * b ^ 2 + 27 * c ^ 2 = 120 * (n : ℤ) + 23 →
    a % 2 = 1 → b % 2 = 1 → c % 2 = 1 →
    7 ∣ a.natAbs.gcd (b.natAbs.gcd c.natAbs) →
    ¬ 5 ∣ a.natAbs.gcd (b.natAbs.gcd c.natAbs) →
    ∃ x y z : ℤ,
      135 * x ^ 2 + 5 * y ^ 2 + 27 * z ^ 2 = 120 * (n : ℤ) + 23 ∧
        x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 ∧
        x.natAbs.gcd (y.natAbs.gcd z.natAbs) < a.natAbs.gcd (b.natAbs.gcd c.natAbs)

/-- Content descent when the triple gcd exceeds `1` and avoids `5` and `7`
(so its least prime factor is at least `11`). -/
def H3 : Prop :=
  ∀ (n : ℕ) (a b c : ℤ),
    n ∉ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ) →
    135 * a ^ 2 + 5 * b ^ 2 + 27 * c ^ 2 = 120 * (n : ℤ) + 23 →
    a % 2 = 1 → b % 2 = 1 → c % 2 = 1 →
    1 < a.natAbs.gcd (b.natAbs.gcd c.natAbs) →
    ¬ 5 ∣ a.natAbs.gcd (b.natAbs.gcd c.natAbs) →
    ¬ 7 ∣ a.natAbs.gcd (b.natAbs.gcd c.natAbs) →
    ∃ x y z : ℤ,
      135 * x ^ 2 + 5 * y ^ 2 + 27 * z ^ 2 = 120 * (n : ℤ) + 23 ∧
        x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 ∧
        x.natAbs.gcd (y.natAbs.gcd z.natAbs) < a.natAbs.gcd (b.natAbs.gcd c.natAbs)

theorem main :
    H1 → H2 → H3 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro h5 h7 hbig n a b c hn hQ ha hb hc hg
  by_cases h5div : 5 ∣ a.natAbs.gcd (b.natAbs.gcd c.natAbs)
  · exact h5 n a b c hn hQ ha hb hc h5div
  · by_cases h7div : 7 ∣ a.natAbs.gcd (b.natAbs.gcd c.natAbs)
    · exact h7 n a b c hn hQ ha hb hc h7div h5div
    · exact hbig n a b c hn hQ ha hb hc hg h5div h7div

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1

-- retrigger check-proof
