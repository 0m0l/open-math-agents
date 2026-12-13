import OMAReductions.R_oeis_a000215_R2_H4_R1_H2_R1

-- Reduction oeis-a000215.R2.H4.R1.H2.R1.H2.R1 of step oeis-a000215.R2.H4.R1.H2.R1.H2 (Hasler's
-- converse, case x = 8 mod 16 with x = 8 p^k and x = 24 p^k excluded).
-- Credit: @liangzhang44
-- Step H2 still allows x = 40 p^k for five primes p, each in a few classes of k. Here:
--   H1 is the statement that none of those families passes the test;
--   H2 is the rest, which is the step with x = 40 p^k excluded for every odd prime p.

namespace OMA.R_oeis_a000215_R2_H4_R1_H2_R1_H2_R1

/-- The families x = 40 p^k left open by the step never pass Hasler's test. -/
def H1 : Prop := ∀ p k : ℕ, k ≠ 0 →
    ((p = 3 ∧ (k % 8 = 4 ∨ (k % 30 = 28 ∧ k % 8 = 4) ∨ k % 16 = 1)) ∨
      (p = 7 ∧ (k % 40 = 20 ∨ (k % 16 = 3 ∧ k % 15 = 1))) ∨
      (p = 31 ∧ k % 10 = 5) ∨
      (p = 173 ∧ (k % 2 = 0 ∧ k % 15 = 8 ∧ k % 12336 = 5702)) ∨
      (p = 38317 ∧ (k % 10 = 5 ∧ k % 30840 = 445))) →
    ¬ ((40 * p ^ k) ^ 4 - 1 ∣ 2 ^ (40 * p ^ k) - 1)

/-- The case x = 8 mod 16 with x = 8 p^k, x = 24 p^k and x = 40 p^k all excluded. -/
def H2 : Prop := ∀ x : ℕ, 4 < x → x % 16 = 8 → ¬ (x - 1).Prime →
    (¬ ∃ s : ℕ, x = 2 ^ s) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x ≠ 8 * p ^ k) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x ≠ 24 * p ^ k) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x ≠ 40 * p ^ k) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) →
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)

theorem main : H1 → H2 → OMA.R_oeis_a000215_R2_H4_R1_H2_R1.H2 := by
  intro h1 h2 x hx h16 hnp hpow h8 h24 h40 hm
  by_cases hfam : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 40 * p ^ k
  · obtain ⟨p, k, hp, hp2, hk, rfl⟩ := hfam
    exact h1 p k hk (h40 p k hp hp2 hk rfl)
  · exact h2 x hx h16 hnp hpow h8 h24
      (fun p k hp hp2 hk heq => hfam ⟨p, k, hp, hp2, hk, heq⟩) hm

end OMA.R_oeis_a000215_R2_H4_R1_H2_R1_H2_R1
