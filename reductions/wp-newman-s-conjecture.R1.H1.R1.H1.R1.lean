import OMAReductions.R_wp_newman_s_conjecture_R1_H1_R1
import Mathlib

/-!
# Step `wp-newman…R1.H1.R1.H1.R1`: split off the prime `M = 2`

`H1` of that reduction asserts that the partition numbers are **equidistributed modulo every prime**:

    ∀ M, M.Prime → ∀ r, r < M → ∃ n, (Fintype.card (Nat.Partition n)) % M = r

i.e. for each prime modulus `M`, every residue `r < M` is attained by some partition number. The split is by `M = 2`
versus `2 < M`:

* `H1` — `M = 2`: only two residues exist, `r ∈ {0, 1}`, so the claim is that partition numbers occur in both parities.
  This is a **concrete two-witness** statement: `p(1) = 1` is odd and `p(2) = 2` is even, so both residues are attained
  by explicit small values. It is not an identity or an empty case — two distinct witnesses must be produced — but it
  needs no uniformity in `M`.
* `H2` — `2 < M`: the general odd prime modulus, where the residue range has at least three values and the existence of
  witnesses for every residue is the substantive equidistribution claim.

Both branches are nonempty (`M = 2` and `M = 3` are both prime), so there is no empty branch. The witness `n` is bound
inside the existential in each branch's conclusion, so `main` has no witness to choose between.

**Rules checked before writing:** parent declares `namespace OMA.R_wp_newman_s_conjecture_R1_H1_R1` (round 619); it has
**no `open` line** (round 621 — verified by `grep -cE "^open"` returning 0); both branches inhabited (round 506/620);
neither branch is an identity (round 638), since even `M = 2` requires two distinct witnesses.

The pool of families meeting the stricter 3-splittable-hypothesis filter was exhausted at round 642; this family has
**two** splittable hypotheses at this level plus a further `H2.R1` sibling, so it still offers a multi-round run.
-/

-- Reduction wp-newman-s-conjecture.R1.H1.R1.H1.R1 of step wp-newman-s-conjecture.R1.H1.R1.H1
-- Credit: @thread3d

namespace OMA.R_wp_newman_s_conjecture_R1_H1_R1_H1_R1

/-- The modulus `M = 2`, where only the two parities occur. -/
def H1 : Prop :=
  ∀ M : ℕ, M.Prime → M = 2 → ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

/-- The general odd prime modulus `2 < M`. -/
def H2 : Prop :=
  ∀ M : ℕ, M.Prime → M ≠ 2 → ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

theorem main : H1 → H2 → OMA.R_wp_newman_s_conjecture_R1_H1_R1.H1 := by
  intro h1 h2 M hM
  by_cases h : M = 2
  · exact h1 M hM h
  · exact h2 M hM h

end OMA.R_wp_newman_s_conjecture_R1_H1_R1_H1_R1
