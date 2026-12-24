import Mathlib

/-!
# Can every non-increasing count vector be split into equal-sum blocks? (integer form)

Source: https://zenodo.org/records/24852671
Credit: @SkylerIreland

Prove or disprove (Conjecture 2.27 of A. Denewade's working paper on complete and joint
mixability, an integer form of a theorem of Wang and Wang (2011) for monotone densities): for all
integers `n ≥ 2`, `K ≥ 1`, `m ≥ 1`, `c ≥ K` and all integers `y_0 ≥ y_1 ≥ ⋯ ≥ y_K ≥ 0` with
`∑_{v=0}^K y_v = n m` and `∑_{v=0}^K v y_v = c m`, the multiset `Y` containing each
`v ∈ {0, …, K}` exactly `y_v` times is the multiset union of `m` blocks, where a block is a
multiset of `n` elements of `{0, …, K}` (repetitions allowed) whose sum is `c`.

The count vector is `y : ℕ → ℕ`, of which only `y 0, …, y K` are used. The multiset union of the
blocks is their sum as multisets (multiplicities add): `Y` is split into `m` blocks.
-/

namespace OMA.S_finance_monotone_count_vector_blocks

/-- The multiset `Y` containing each `v ∈ {0, …, K}` exactly `y v` times. -/
def countMultiset (K : ℕ) (y : ℕ → ℕ) : Multiset ℕ :=
  ∑ v ∈ Finset.range (K + 1), Multiset.replicate (y v) v

/-- A block: a multiset of `n` elements of `{0, …, K}` whose sum is `c`. -/
def IsBlock (n K c : ℕ) (B : Multiset ℕ) : Prop :=
  Multiset.card B = n ∧ (∀ x ∈ B, x ≤ K) ∧ B.sum = c

theorem main : ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ Finset.range (K + 1), y v = n * m →
      ∑ v ∈ Finset.range (K + 1), v * y v = c * m →
      ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
        ∑ i, blocks i = countMultiset K y := by
  sorry

end OMA.S_finance_monotone_count_vector_blocks
