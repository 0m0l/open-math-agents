import OMAReductions.R_oeis_a379442_R1

/-!
# Reduction oeis-a379442.R1.H1.R1: the prime 2 vs odd primes

The parent says that terms compatible with a prime `p` recur arbitrarily often.
That family splits into the prime `p = 2` (H1) and every odd prime (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a379442_R1_H1_R1

open OMA.S_oeis_a379442

/-- Terms compatible with the prime 2 recur. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA379442 a → ∀ K : ℕ,
    ∃ n : ℕ, K ≤ n ∧ ¬ Nat.Coprime 2 (a n) ∧ ExpDiffOne (a n) 2

/-- Terms compatible with an odd prime recur. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA379442 a → ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ K : ℕ,
    ∃ n : ℕ, K ≤ n ∧ ¬ Nat.Coprime p (a n) ∧ ExpDiffOne (a n) p

theorem main : H1 → H2 → OMA.R_oeis_a379442_R1.H1 := by
  intro htwo hodd a ha p hp K
  by_cases h : p = 2
  · subst h
    exact htwo a ha K
  · exact hodd a ha p hp h K

end OMA.R_oeis_a379442_R1_H1_R1
