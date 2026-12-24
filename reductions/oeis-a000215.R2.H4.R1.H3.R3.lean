import OMAReductions.R_oeis_a000215_R2_H4_R1

-- Reduction oeis-a000215.R2.H4.R1.H3.R3 of step oeis-a000215.R2.H4.R1.H3 (Hasler's converse,
-- case 16 | x).
-- Credit: @liangzhang44
-- The step still allows x = 16 p^k for six primes p and x = 32 p^k for six primes p, each in a
-- few classes of k. Here:
--   H1: the classes of x = 16 p^k for p = 3, 13, 43, 193, 643 never pass the test;
--   H2: the classes of x = 32 p^k never pass the test;
--   H3: the one remaining family, x = 16 * 241^k with k = 1 mod 4;
--   H4: the rest, which is the step with x = 16 p^k and x = 32 p^k excluded for every odd prime p.
-- H1 and H2 are finite-level arguments with kernel-checked certificates. For H3 the same argument
-- at level 1 needs the complete factorization of 2^3856 - 1, whose cofactor (2^1928 + 1) / 257
-- has no known factor.

namespace OMA.R_oeis_a000215_R2_H4_R1_H3_R3

/-- The classes of x = 16 p^k left open by the step, except p = 241, never pass Hasler's test. -/
def H1 : Prop := ∀ p k : ℕ, k ≠ 0 →
    ((p = 3 ∧ (k % 4 = 0 ∨ k % 16 = 8 ∨ k % 256 = 64)) ∨ (p = 13 ∧ k % 4 = 2) ∨
      (p = 43 ∧ (k % 8 = 4 ∨ k % 256 = 192)) ∨ (p = 193 ∧ k % 8 = 2) ∨
      (p = 643 ∧ k % 16 = 4)) →
    ¬ ((16 * p ^ k) ^ 4 - 1 ∣ 2 ^ (16 * p ^ k) - 1)

/-- The classes of x = 32 p^k left open by the step never pass Hasler's test. -/
def H2 : Prop := ∀ p k : ℕ, k ≠ 0 →
    ((p = 3 ∧ (k % 4 = 1 ∨ k % 16 = 10 ∨ k % 256 = 16 ∨ k % 65536 = 51200)) ∨
      (p = 11 ∧ k % 65536 = 14336) ∨ (p = 43 ∧ (k % 8 = 5 ∨ k % 256 = 240)) ∨
      (p = 331 ∧ k % 65536 = 14336) ∨ (p = 643 ∧ k % 16 = 5) ∨ (p = 715827883 ∧ k % 32 = 5)) →
    ¬ ((32 * p ^ k) ^ 4 - 1 ∣ 2 ^ (32 * p ^ k) - 1)

/-- The family x = 16 * 241^k with k = 1 mod 4 never passes Hasler's test. -/
def H3 : Prop := ∀ k : ℕ, k % 4 = 1 →
    ¬ ((16 * 241 ^ k) ^ 4 - 1 ∣ 2 ^ (16 * 241 ^ k) - 1)

/-- The case 16 | x with x = 16 p^k and x = 32 p^k excluded for every odd prime p. -/
def H4 : Prop := ∀ x : ℕ, 4 < x → 16 ∣ x → ¬ (x - 1).Prime →
    (¬ ∃ s : ℕ, x = 2 ^ s) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x ≠ 16 * p ^ k) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x ≠ 32 * p ^ k) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) →
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000215_R2_H4_R1.H3 := by
  intro h1 h2 h3 h4 x hx h16 hnp hpow c16 c32 hm
  by_cases f16 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 16 * p ^ k
  · obtain ⟨p, k, hp, hp2, hk, rfl⟩ := f16
    rcases c16 p k hp hp2 hk rfl with h | h | h | h | h | h
    · exact h1 p k hk (Or.inl h)
    · exact h1 p k hk (Or.inr (Or.inl h))
    · exact h1 p k hk (Or.inr (Or.inr (Or.inl h)))
    · exact h1 p k hk (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · obtain ⟨rfl, hk4⟩ := h
      exact h3 k hk4
    · exact h1 p k hk (Or.inr (Or.inr (Or.inr (Or.inr h))))
  by_cases f32 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 32 * p ^ k
  · obtain ⟨p, k, hp, hp2, hk, rfl⟩ := f32
    exact h2 p k hk (c32 p k hp hp2 hk rfl)
  · exact h4 x hx h16 hnp hpow
      (fun p k hp hp2 hk heq => f16 ⟨p, k, hp, hp2, hk, heq⟩)
      (fun p k hp hp2 hk heq => f32 ⟨p, k, hp, hp2, hk, heq⟩) hm

end OMA.R_oeis_a000215_R2_H4_R1_H3_R3
