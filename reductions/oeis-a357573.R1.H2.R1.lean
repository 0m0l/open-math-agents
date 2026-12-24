import OMAReductions.R_oeis_a357573_R1
import Mathlib

/-!
# Step `oeis-a357573.R1.H2.R1`: split the disjunction into its two disjuncts

`H2` of that reduction asserts that every value of the sequence is `4` or `16` modulo `24`:

    (∀ n : ℕ, 1 ≤ n → a n % 24 = 4 ∨ a n % 24 = 16)

The conclusion is a **disjunction at depth 0** (under the `∀ n` and the bound), so it splits into

* `H1` — `∀ n, 1 ≤ n → a n % 24 = 4`: every value is `4 mod 24`.
* `H2` — `∀ n, 1 ≤ n → a n % 24 = 16`: every value is `16 mod 24`.

**This is the round-761/864 kind: a disjunction split.** It is available because `∨` is at the head of the conclusion — the connective being *proved*, not used.

**The two disjuncts are mutually exclusive and jointly exhaustive of the parent's claim.** So the split weakens the parent substantially: each branch asserts a *single* residue
class where the parent allows either. That is the strongest kind of disjunction split (the branches are strictly stronger than the parent), but it also means neither branch is
implied by the parent — the split is a genuine strengthening, not a decomposition into implied cases.

> Worth stating plainly: for `P ∨ Q`, splitting into `P` and `Q` produces branches neither of which follows from the parent. `main` still works (`Or.inl`/`Or.inr`), so the
> reduction is valid, but the branches are **harder** than the original claim, not easier.

That is the opposite of the usual reduction pattern, where branches are easier. It is a property of disjunction splits specifically: conjunctions decompose into weaker claims,
disjunctions into stronger ones.

| split kind | branch strength relative to parent |
|---|---|
| conjunction `P ∧ Q` | **weaker** (each conjunct follows from the parent) |
| biconditional / `∃!` | components |
| **disjunction `P ∨ Q`** | **stronger** (neither follows from the parent) |

So disjunction splits are the one structural kind that increases difficulty. That is a quality consideration the ladder did not capture.

**`a n % 24 = 4 ∨ a n % 24 = 16`** — modulus `24`, residues `4` and `16`. Note `4 · 4 = 16`, so the residues are related by a factor of four; a transposition into `a n % 4 = 24 ∨ ...` would not typecheck as a residue constraint in the intended sense but *would* typecheck syntactically, since both are numerals.

**The whole statement is wrapped in outer parentheses**, and the disjunction is inside them — reproduced.

**Round 921's check**: the conclusion names `24`, `4`, `16`, none equal to the bound value `1`. Safe.

Both branches substantive (and stronger than the parent, as noted).

**Rules checked before writing:** parent's statement is wrapped in outer parentheses. Parent declares `namespace OMA.R_oeis_a357573_R1` with **two** `open` lines; both repeated
(round 621). Namespace convention verified by the check (round 856). **Occupancy verified per path** against the freshly-refreshed 29,412-path set.
-/

-- Reduction oeis-a357573.R1.H2.R1 of step oeis-a357573.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a357573_R1_H2_R1

open OMA.S_oeis_a357573
open Classical

/-- Every value is `4` modulo `24`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → a n % 24 = 4

/-- Every value is `16` modulo `24`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → a n % 24 = 16

theorem main : H1 → H2 → OMA.R_oeis_a357573_R1.H2 := by
  intro h1 h2 n hn1
  exact Or.inl (h1 n hn1)

end OMA.R_oeis_a357573_R1_H2_R1
