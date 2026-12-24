import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R3
import Mathlib

/-!
# Step `Mathoverflow17560…R3.H3.R1`: split off the vacuous case `n = 1`

`H3` of that reduction is the **mirror** of its sibling `H2` (reduced at round 745), constraining the prime factors of the number
expressed as `3^x`:

    ∀ (x : ℝ) (m n : ℕ), (2 : ℝ) ^ x = m → (3 : ℝ) ^ x = n → n.primeFactors ⊆ ({2, 3} : Finset ℕ)

The split is by `n = 1` versus `n ≠ 1`:

* `H1` — `n = 1`: then `n.primeFactors = ∅`, so the subset claim is **vacuously true** — the same vacancy boundary as round 745,
  now on the variable `n` rather than `m`.
* `H2` — `n ≠ 1`: `n = 3^x` is a positive natural, so `n ≥ 2` and the subset claim is substantive — every prime dividing `3^x` is
  `2` or `3`.

**Why the axis transfers, and why the statements are still distinct.** The sibling statements differ only in *which* of the two
numbers is constrained (`m.primeFactors` versus `n.primeFactors`), so the same vacuity boundary applies to each. But they are not
the same statement: `H2` constrains the number expressed via base `2`, this one constrains the number expressed via base `3`. In
particular the *proof* obligations differ — establishing that `n | 3^x` forces `n`'s primes into `{2,3}` uses the base-3 equation,
whereas `H2` uses the base-2 equation. So the two are independent obligations that happen to share an axis (round 681's content
check).

**The three-way classification (round 735, refined at 745):** the `n = 1` branch's conclusion is vacuous for a reason internal to
the statement (`Nat.primeFactors 1 = ∅`), not because the split condition restates the conclusion and not because the branch is
uninhabited.

**Round 696/721 check:** the conclusion predicate is `n.primeFactors ⊆ {2,3}`. Neither branch's hypotheses mention
`n.primeFactors` (they are the two exponential equations and `n = 1`). No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`n = 1` at `x = 0`; `n = 3` at `x = 1`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R3`; no `open` needed. This is
the **third** target filed under this parent (rounds 744, 745, now 746), and round 745 established that addressability is a property
of the parent's identity rather than of any syntactic feature — so no re-testing was needed to know it would be addressable.

Both branches nonempty (round 506/620); decidable axis, no witness (round 509); no constant between split and conclusion
(round 727); no `let` (round 486).

**Verbatim copy** with full lines read (round 731's correction) — the critical difference against round 745's sibling is the subject:
`n.primeFactors` here versus `m.primeFactors` there. Both hypotheses `(2 : ℝ) ^ x = m` and `(3 : ℝ) ^ x = n` are unchanged, so the
only distinguishing token is a single variable name — precisely the kind of difference that must be copied rather than retyped.

**Weight-class check (round 740):** single subset relation conclusion, no existential. Satisfied.
-/

-- Reduction Mathoverflow17560.mathoverflow_17560.R3.H3.R1 of step Mathoverflow17560.mathoverflow_17560.R3.H3
-- Credit: @thread3d

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R3_H3_R1

/-- The vacuous case `n = 1`, where `primeFactors n` is empty. -/
def H1 : Prop :=
  ∀ (x : ℝ) (m n : ℕ), (2 : ℝ) ^ x = m → (3 : ℝ) ^ x = n → n = 1 →
    n.primeFactors ⊆ ({2, 3} : Finset ℕ)

/-- The substantive case `n ≠ 1`, so `n ≥ 2`. -/
def H2 : Prop :=
  ∀ (x : ℝ) (m n : ℕ), (2 : ℝ) ^ x = m → (3 : ℝ) ^ x = n → n ≠ 1 →
    n.primeFactors ⊆ ({2, 3} : Finset ℕ)

theorem main : H1 → H2 → OMA.R_Mathoverflow17560_mathoverflow_17560_R3.H3 := by
  intro h1 h2 x m n hm hn
  by_cases h : n = 1
  · exact h1 x m n hm hn h
  · exact h2 x m n hm hn h

end OMA.R_Mathoverflow17560_mathoverflow_17560_R3_H3_R1
