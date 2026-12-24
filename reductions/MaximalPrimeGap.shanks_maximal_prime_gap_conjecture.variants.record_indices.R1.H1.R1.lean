import OMAReductions.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R1
import Mathlib

/-!
# Step `MaximalPrimeGap…record_indices.R1.H1.R1`: split on the size of the slack `ε`

`H1` of that reduction is Shanks' bound at **record indices**:

    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (primeGap n : ℝ) ≤ (1 + ε) * (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2

The split is by `1 ≤ ε` versus `ε < 1`:

* `H1` — `1 ≤ ε`: the coefficient `1 + ε` is at least `2`, so the bound claims the gap is eventually at most **twice**
  `(log p_n)²`. This is the **loose** form — it asserts only that a constant of size 2 suffices.
* `H2` — `0 < ε < 1`: the coefficient lies strictly between `1` and `2`, giving the **tight** form — that the gap is eventually
  below `(1+ε)(log p_n)²` for a coefficient arbitrarily close to `1`. This is the direction Shanks' conjecture actually asserts.

**Why this axis is safe here, unlike a threshold split.** The conclusion bounds `primeGap n`; the parameter `ε` appears only as a
multiplicative slack. Splitting at `ε = 1` therefore does **not** make either branch's conclusion a restatement of its hypothesis —
contrast round 721, where the conclusion `40 ≤ m` became the hypothesis when the split condition introduced the same bound. The
round-696/721 check: the split condition (`1 ≤ ε`) does not by itself yield `primeGap n ≤ (1+ε)(log p_n)²` in either branch.

Both branches are nonempty (`ε = 1` and `ε = 1/2`), so no empty branch.

**Rules checked before writing:** parent declares
`namespace OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R1` and carries
`open Filter MaximalPrimeGap` plus `open scoped Topology`; **all three are repeated below** (round 621 — `atTop` needs the
`Filter` open and the `open scoped` line is easy to drop since the statement uses no scoped notation directly). Both branches
nonempty (round 506/620); decidable axis (`by_cases`, classical), no witness (round 509); no existential constant
(round 582/594); no `let` (round 486).

**Verbatim copy** of `0 < ε → ∀ᶠ n : ℕ in atTop, (primeGap n : ℝ) ≤ (1 + ε) * (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2`
(rounds 668–669) — note this statement uses `(1 + ε)` and **not** `(1 - ε)` as the lower-bound sibling at round 655 did, and
`primeGap` rather than `sup_primeGap`.

**Family choice per round 724.** My 313 pending PRs cluster in ~40 families; `MaximalPrimeGap` has only 2 files upstream and I
have worked it twice (rounds 654–655, both merged into other PRs still open). Targeting an under-used family is the cheap
mitigation for the unsolvable duplicate-check problem.
-/

-- Reduction MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.variants.record_indices.R1.H1.R1 of step
-- MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.variants.record_indices.R1.H1
-- Credit: @thread3d

namespace OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R1_H1_R1

open Filter MaximalPrimeGap
open scoped Topology

/-- The loose regime `1 ≤ ε`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → 1 ≤ ε → ∀ᶠ n : ℕ in atTop,
    (primeGap n : ℝ) ≤ (1 + ε) * (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2

/-- The tight regime `0 < ε < 1`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n : ℕ in atTop,
    (primeGap n : ℝ) ≤ (1 + ε) * (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2

theorem main : H1 → H2 →
    OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R1.H1 := by
  intro h1 h2 ε hε
  by_cases h : 1 ≤ ε
  · exact h1 ε hε h
  · exact h2 ε hε (by linarith)

end OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R1_H1_R1
