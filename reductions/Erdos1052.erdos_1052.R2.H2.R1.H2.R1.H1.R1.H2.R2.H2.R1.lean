import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R1.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R1.H2.R2.H2
-- Credit: @goncalomsdias

/-! The prime `5` step loses the exponent `e` and the product equation.

For `q = 5` every prime of `S` is `3` or `1` modulo `3`. Every odd prime `r ≠ 5` dividing
`1 + 2 ^ a` lies in `S`, and `S` is closed under passing from `p` to the odd prime factors
`s ≠ 5` of `1 + p` (such an `s` divides the left side of the equation, hence the right side).
So an admissible `a` has a set `T` of numbers, none `2` modulo `3`, that contains the odd prime
factors `≠ 5` of `1 + 2 ^ a` and is closed in that sense: the whole tree of primes hanging from
the factors of `2 ^ a + 1` avoids the class `2` modulo `3`. It is enough that this happens for
finitely many `a`. The split is by whether `(1 + 2 ^ a) / 3` is prime: in the prime case
`1 + r = 4 * ((1 + 2 ^ (a - 2)) / 3)` and a congruence modulo `9` decides it; the composite case
is an arithmetic statement about the factors of `2 ^ a + 1` (no exponent below `400` whose
factorisation I could complete passes it). -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1

-- The exponents with `(1 + 2 ^ a) / 3` prime whose prime tree avoids `2` modulo `3`.
def H1 : Prop :=
  {a : ℕ | 5 ≤ a ∧ Odd a ∧ ¬ 3 ∣ a ∧ ((1 + 2 ^ a) / 3).Prime ∧
    ∃ T : Set ℕ, (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 2 ^ a → r ∈ T) ∧
      (∀ p ∈ T, ∀ s : ℕ, s.Prime → s ≠ 2 → s ≠ 5 → s ∣ 1 + p → s ∈ T) ∧
      ∀ p ∈ T, p % 3 ≠ 2}.Finite

-- The exponents with `(1 + 2 ^ a) / 3` not prime whose prime tree avoids `2` modulo `3`.
def H2 : Prop :=
  {a : ℕ | 5 ≤ a ∧ Odd a ∧ ¬ 3 ∣ a ∧ ¬ ((1 + 2 ^ a) / 3).Prime ∧
    ∃ T : Set ℕ, (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 2 ^ a → r ∈ T) ∧
      (∀ p ∈ T, ∀ s : ℕ, s.Prime → s ≠ 2 → s ≠ 5 → s ∣ 1 + p → s ∈ T) ∧
      ∀ p ∈ T, p % 3 ≠ 2}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 q e hq hq2 he heven h9 hmod hsq hq5
  subst hq5
  refine (h1.union h2).subset ?_
  rintro a ⟨ha5, haodd, hmod3, _, _, S, _, _, hSp, _, hS3, hroot2, _, hE⟩
  have h53 : (5 : ℕ) ≠ 3 := by norm_num
  obtain ⟨h3a, _⟩ := hmod3 h53
  obtain ⟨_, hSmod⟩ := hS3 h53
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => (hSp p hp).1
  have hT : ∃ T : Set ℕ, (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 2 ^ a → r ∈ T) ∧
      (∀ p ∈ T, ∀ s : ℕ, s.Prime → s ≠ 2 → s ≠ 5 → s ∣ 1 + p → s ∈ T) ∧
      ∀ p ∈ T, p % 3 ≠ 2 :=
    ⟨(S : Set ℕ), fun r hr hr2 hr5 hd => hroot2 r hr hr2 hr5 hd,
      fun p hp s hs hs2 hs5 hsd =>
        OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R2.closure_mem
          hq hSprime hE hp hs hs2 hs5 hsd,
      fun p hp => hSmod p hp⟩
  by_cases hp : ((1 + 2 ^ a) / 3).Prime
  · exact Or.inl ⟨ha5, haodd, h3a, hp, hT⟩
  · exact Or.inr ⟨ha5, haodd, h3a, hp, hT⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1
