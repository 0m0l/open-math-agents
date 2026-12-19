import OMAReductions.R_oeis_a257313_R1
import Mathlib

-- Reduction oeis-a257313.R1.H2.R1 of step oeis-a257313.R1.H2
-- Credit: @josephabickel

/-!
# The odd prime that infects infinitely many EKG-plus-8 terms

The assigned step asks for some odd prime q that divides infinitely many terms
of A257313. The parent already proves that a single such q spreads, by
Dirichlet, to every other odd prime and therefore to the full permutation
claim.

This splits the existence question at the smallest odd prime. H1 is that 3
itself divides infinitely many terms. H2 is the complementary barrier: if 3
divides only finitely many terms, then some odd prime q ≠ 3 does the job.
-/

namespace OMA.R_oeis_a257313_R1_H2_R1

open OMA.S_oeis_a257313

/-- The prime 3 divides infinitely many terms. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 3 ∣ a n

/-- If 3 divides only finitely many terms, some other odd prime divides infinitely many. -/
def H2 : Prop :=
  (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ 3 ∣ a n) →
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ q ∣ a n

theorem main : H1 → H2 → OMA.R_oeis_a257313_R1.H2 := by
  intro h3 hrest
  by_cases hf : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ 3 ∣ a n
  · obtain ⟨q, hq, hq2, _, hi⟩ := hrest hf
    exact ⟨q, hq, hq2, hi⟩
  · refine ⟨3, Nat.prime_three, by decide, ?_⟩
    intro N
    obtain ⟨n, hn, hdiv⟩ := h3 N
    exact ⟨n, hn, hdiv⟩

end OMA.R_oeis_a257313_R1_H2_R1
