import Mathlib

namespace OMA.S_oeis_a399819

/-- Admissibility for the prime-tuples conjecture. -/
def admissible (s : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r < p, ∀ a ∈ s, a % p ≠ r

def primeTuples : Prop :=
  ∀ s : Finset ℕ, admissible s →
    ∀ B : ℕ, ∃ t ≥ B, ∀ a ∈ s, (t + a).Prime

def near (p q : ℕ) : Prop := q.Prime ∧ p ≤ q + 8 ∧ q ≤ p + 8

/-- The maximal gap-at-most-8 prime cluster containing p. -/
def cluster (p : ℕ) : Set ℕ :=
  {q | q.Prime ∧ Relation.ReflTransGen near p q}

/-- The admissible prime-tuples conjecture implies that a cluster after
the initial cluster ending at 113 contains at least 31 primes. -/
theorem main :
    primeTuples → ∃ p : ℕ, p.Prime ∧ (cluster p).Finite ∧
      cluster p ⊆ Set.Ici 127 ∧ 31 ≤ (cluster p).encard := by
  sorry

end OMA.S_oeis_a399819
