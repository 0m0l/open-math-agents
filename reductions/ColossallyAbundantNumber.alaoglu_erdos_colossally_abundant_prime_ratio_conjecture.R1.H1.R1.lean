import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1
import Mathlib

/-!
# Step `ColossallyAbundantNumber…R1.H1.R1`: split off `n = 2`, the least colossally abundant number

`H1` of that reduction asserts that every colossally abundant number is also Alaoglu–Erdős colossally abundant:

    ∀ n, IsColossallyAbundant n → IsAlaogluErdosColossallyAbundant n

The split is by `n = 2` versus `n ≠ 2`:

* `H1` — `n = 2`. Two is the **smallest colossally abundant number** (the divisor-ratio function `σ(n)/n` first exceeds
  its previous maximum at `2`), so this is the bottom of the sequence. There the claim is a single concrete verification
  about one integer, with no chain of predecessors to reason about.
* `H2` — `n ≠ 2`. Every other colossally abundant number, where `n` has at least one predecessor in the sequence and
  the Alaoglu–Erdős property must be related to that chain — the substantive range.

Both branches are nonempty: `n = 2` is colossally abundant, and so is `n = 6`, so both antecedents are satisfiable.
There is therefore no empty branch (round 506/620) and neither branch is an identity (round 638), since `n = 2` changes
the object from a general chain element to the bottom of the sequence.

**Rules checked before writing:** parent declares
`namespace OMA.R_ColossallyAbundantNumber_…_R1` (round 619); it has **no `open` line** (round 621 — verified); both
branches inhabited (round 506/620); the split axis is one `main` can decide (round 509), since `n = 2` is decidable and
the conclusion has no existential to distribute.

Second of the family's three splittable hypotheses, per the runway policy. Round 640 noted this was the **last** family
in the pool meeting the 3-hypothesis filter, so round 642 exhausts it.
-/

-- Reduction ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1.H1.R1 of step
-- ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1.H1
-- Credit: @thread3d

namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1_H1_R1

/-- The base case `n = 2`, the smallest colossally abundant number. -/
def H1 : Prop :=
  ∀ n : ℕ, ColossallyAbundantNumber.IsColossallyAbundant n → n = 2 →
    ColossallyAbundantNumber.IsAlaogluErdosColossallyAbundant n

/-- The general case `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, ColossallyAbundantNumber.IsColossallyAbundant n → n ≠ 2 →
    ColossallyAbundantNumber.IsAlaogluErdosColossallyAbundant n

theorem main : H1 → H2 →
    OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1.H1 := by
  intro h1 h2 n hca
  by_cases h : n = 2
  · exact h1 n hca h
  · exact h2 n hca h

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1_H1_R1
