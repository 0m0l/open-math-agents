import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H1.R1.H1.R1 of step BealConjecture.beal_conjecture.R2.H1.R1.H1
-- Credit: @Oceanswave

/-!
# Prime-or-4 Exponent Descent, Mod-8 Restrictions, and FLT(3)/FLT(4) Discharge for Composite-RHS Beal

Decomposes `BealConjecture.beal_conjecture.R2.H1.R1.H1` (primitive Beal equations whose right-hand
base has at least two distinct prime factors) into two halves:

1. `H1`: Normalizes any counterexample `a ^ x + b ^ y = c ^ z` into a pairwise-coprime solution
   with `Odd a'`, `6 ≤ c'`, exponents in `{4} ∪ {odd primes}`, excluding the Fermat triples
   `(3, 3, 3)` and `(4, 4, 4)` (via `fermatLastTheoremThree` and `fermatLastTheoremFour`), and
   enforcing exact mod-8 congruence constraints when `2 ∣ c'` or `2 ∣ b'`.
2. `H2`: Non-existence of any such normalized primitive composite-RHS Beal solution.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1

/-- Descent and congruence normalization: any primitive composite-RHS Beal counterexample yields
one with `Odd a'`, `6 ≤ c'`, pairwise coprimality, prime-or-4 exponents excluding `(3, 3, 3)` and
`(4, 4, 4)`, and exact mod-8 restrictions. -/
def H1 : Prop :=
  ∀ {a b c x y z p q : ℕ}, 0 < a → 0 < b → 0 < c →
    2 < x → 2 < y → 2 < z → Nat.Coprime a b →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c → a ^ x + b ^ y = c ^ z →
    ∃ a' b' c' x' y' z' : ℕ, 0 < a' ∧ 0 < b' ∧ 6 ≤ c' ∧ Odd a' ∧
      Nat.Coprime a' b' ∧ Nat.Coprime a' c' ∧ Nat.Coprime b' c' ∧
      (x' = 4 ∨ (x'.Prime ∧ 3 ≤ x')) ∧
      (y' = 4 ∨ (y'.Prime ∧ 3 ≤ y')) ∧
      (z' = 4 ∨ (z'.Prime ∧ 3 ≤ z')) ∧
      ¬ (x' = 3 ∧ y' = 3 ∧ z' = 3) ∧ ¬ (x' = 4 ∧ y' = 4 ∧ z' = 4) ∧
      (¬ ∃ j : ℕ, 0 < j ∧ a' = 2 ^ j) ∧ (¬ ∃ j : ℕ, 0 < j ∧ b' = 2 ^ j) ∧
      (∃ p' q' : ℕ, p'.Prime ∧ q'.Prime ∧ p' ≠ q' ∧ p' ∣ c' ∧ q' ∣ c') ∧
      (2 ∣ c' → ¬ (x' = 4 ∧ y' = 4) ∧ (x' = 4 → b' % 8 = 7) ∧ (y' = 4 → a' % 8 = 7)) ∧
      (2 ∣ b' → (z' = 4 → x' ≠ 4 → a' % 8 = 1) ∧ (x' = 4 → z' ≠ 4 → c' % 8 = 1)) ∧
      a' ^ x' + b' ^ y' = c' ^ z'

/-- Narrowed composite-RHS Beal core: no normalized pairwise-coprime solution with `Odd a`, `6 ≤ c`,
prime-or-4 exponents excluding `(3, 3, 3)` and `(4, 4, 4)`, and mod-8 constraints exists. -/
def H2 : Prop :=
  ∀ {a b c x y z : ℕ}, 0 < a → 0 < b → 6 ≤ c → Odd a →
    Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
    (x = 4 ∨ (x.Prime ∧ 3 ≤ x)) →
    (y = 4 ∨ (y.Prime ∧ 3 ≤ y)) →
    (z = 4 ∨ (z.Prime ∧ 3 ≤ z)) →
    ¬ (x = 3 ∧ y = 3 ∧ z = 3) → ¬ (x = 4 ∧ y = 4 ∧ z = 4) →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ c ∧ q ∣ c) →
    (2 ∣ c → ¬ (x = 4 ∧ y = 4) ∧ (x = 4 → b % 8 = 7) ∧ (y = 4 → a % 8 = 7)) →
    (2 ∣ b → (z = 4 → x ≠ 4 → a % 8 = 1) ∧ (x = 4 → z ≠ 4 → c % 8 = 1)) →
    a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1.H1 := by
  intro hnorm hcore a b c x y z p q ha hb hc hx hy hz hab hna hnb hp hq hpq hpc hqc heq
  obtain ⟨a', b', c', x', y', z', ha', hb', hc', hodd, hab', hac', hbc',
    hx', hy', hz', h333, h444, hna', hnb', hpq', h2c, h2b, heq'⟩ :=
    hnorm ha hb hc hx hy hz hab hna hnb hp hq hpq hpc hqc heq
  exact hcore ha' hb' hc' hodd hab' hac' hbc' hx' hy' hz' h333 h444 hna' hnb' hpq' h2c h2b heq'

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1
