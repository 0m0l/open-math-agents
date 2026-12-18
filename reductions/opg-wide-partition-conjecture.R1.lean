import OMAStatements.S_opg_wide_partition_conjecture

-- Reduction opg-wide-partition-conjecture.R1 of the wide partition conjecture (Chow–Taylor)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The equivalence "wide iff Latin" is split into the known direction and three cases of the
-- open direction:
-- * H1: Latin implies wide, for every partition (V. Reiner's observation, Section 4 of
--   T. Y. Chow, C. K. Fan, M. X. Goemans, J. Vondrák, Wide partitions, Latin tableaux, and Rota's
--   basis conjecture, Adv. in Appl. Math. 31 (2003) 334-358, arXiv:math/0205288): restrict a Latin
--   tableau to the rows of a subpartition `μ`; the entries `≤ k` number `μ'₁ + ⋯ + μ'ₖ` and at most
--   `k` of them lie in each column, so they fit into the first `k` rows.
-- * H2: partitions whose smallest part is at least the number of parts ("squarish" in CFGV,
--   Section 3) are Latin; the filling `T i j = (i + j) mod λᵢ + 1` works (elementary).
-- * H3: wide partitions with at most three distinct part sizes are Latin (two sizes: CFGV,
--   Theorem 3; exactly three sizes: arXiv:2511.10548, Rectangles, allocations, and Latin Young
--   diagrams).
-- * H4: the open core, wide partitions with at least four distinct part sizes that are not
--   squarish. CFGV verified the conjecture by computer for all partitions with at most 65 cells.

namespace OMA.R_opg_wide_partition_conjecture_R1

open OMA.S_opg_wide_partition_conjecture

/-- Latin implies wide (Reiner; CFGV Section 4). -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n), IsLatin lam.parts → IsWide lam.parts

/-- A partition whose every part is at least its number of parts is Latin, via the cyclic filling
`T i j = (i + j) mod λᵢ + 1`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n), (∀ p ∈ lam.parts, Multiset.card lam.parts ≤ p) →
    IsLatin lam.parts

/-- Wide partitions with at most three distinct part sizes are Latin (CFGV Theorem 3 for two
sizes; arXiv:2511.10548 for three sizes). -/
def H3 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n), IsWide lam.parts → lam.parts.toFinset.card ≤ 3 →
    IsLatin lam.parts

/-- The open core: wide partitions with at least four distinct part sizes and some part smaller
than the number of parts are Latin. -/
def H4 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n), IsWide lam.parts → 3 < lam.parts.toFinset.card →
    (∃ p ∈ lam.parts, p < Multiset.card lam.parts) → IsLatin lam.parts

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_opg_wide_partition_conjecture.main := by
  intro h1 h2 h3 h4 n lam
  refine ⟨fun hw => ?_, h1 n lam⟩
  by_cases hs : ∀ p ∈ lam.parts, Multiset.card lam.parts ≤ p
  · exact h2 n lam hs
  by_cases hd : lam.parts.toFinset.card ≤ 3
  · exact h3 n lam hw hd
  push Not at hs hd
  exact h4 n lam hw hd hs

end OMA.R_opg_wide_partition_conjecture_R1
