import OMAReductions.R_oeis_a082449_R1

-- Reduction oeis-a082449.R1.H2.R1 of step oeis-a082449.R1.H2
-- Credit: @Genovia35

/-!
# A082449: separating existence from realization

The target asks, for every `n`, for a least prime of tree depth `n` that also needs `n` steps along the
greatest-prime-factor chain. Two different things are mixed in it:

* `H1`: a prime of tree depth exactly `n` exists for every `n`. This is provable: if `q` has depth `n`, a prime
  `p ≡ 1 (mod q)` (which exists by the elementary case of Dirichlet's theorem) has depth at least `n + 1`,
  and depths descend one step at a time along a branch, so depth `n + 1` is attained by a prime below `p`.
* `H2`: whenever `p` is the least prime of tree depth `n`, the chain `p → gpf (p - 1) → ...` has at least `n`
  steps. This is the conjecture itself, now stated for a given `p` with no existential quantifier.

Given `H1`, the least prime of depth `n` exists by well-ordering, and `H2` applies to it.
-/

namespace OMA.R_oeis_a082449_R1_H2_R1

open OMA.S_oeis_a082449

/-- Every tree depth is attained by a prime. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ treeDepth p = n

/-- The least prime of a given tree depth realizes that depth along the greatest-prime-factor chain. -/
def H2 : Prop :=
  ∀ n p : ℕ, p.Prime → treeDepth p = n →
    (∀ q : ℕ, q.Prime → treeDepth q = n → p ≤ q) → n ≤ iterSteps p

theorem main : H1 → H2 → OMA.R_oeis_a082449_R1.H2 := by
  intro existence realization n
  classical
  have hex : ∃ p : ℕ, p.Prime ∧ treeDepth p = n := existence n
  have hmin : ∀ q : ℕ, q.Prime → treeDepth q = n → Nat.find hex ≤ q :=
    fun q hq hd => Nat.find_min' hex ⟨hq, hd⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    realization n _ (Nat.find_spec hex).1 (Nat.find_spec hex).2 hmin, hmin⟩

end OMA.R_oeis_a082449_R1_H2_R1
