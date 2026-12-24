import OMAReductions.R_oeis_a360931_R1
import Mathlib

/-!
# Step `oeis-a360931.R1.H2.R1`: split the set equality into its two inclusions

`H2` of that reduction identifies the fixed points of the sequence:

    {n | 1 ≤ n ∧ a n = n} = ({10, 16, 42, 52, 66} : Set ℕ)

A set equality splits by `Set.Subset.antisymm` into the two inclusions:

* `H1` — `{n | 1 ≤ n ∧ a n = n} ⊆ {10, 16, 42, 52, 66}`: every positive fixed point is one of the five listed.
* `H2` — `{10, 16, 42, 52, 66} ⊆ {n | 1 ≤ n ∧ a n = n}`: each of the five is a positive fixed point.

**Third set-equality split in the lane** (after rounds 954 and 955), and the first with a **finite explicit** right-hand side:

| round | form | right-hand side |
|---|---|---|
| 954 | `Set.range a = Set.Ici 1` | a ray |
| 955 | `a '' Set.Ici 1 = {k \| IsSemi k}` | a set-builder |
| **972** | **`{n \| 1 ≤ n ∧ a n = n} = {10, 16, 42, 52, 66}`** | **five explicit numerals** |

So the split works on all three forms, confirming round 953's finding that set equality is the one structural form available on **closed** statements — this one has no free variables
at all.

**The two inclusions are very different in character:**

| direction | what it requires | proof shape |
|---|---|---|
| `H1` | no fixed point outside the five | **case analysis / exhaustion** |
| `H2` | each of the five *is* fixed | **five verifications** |

So `H1` is the hard direction (it constrains infinitely many `n`) and `H2` is five concrete computations. That asymmetry is the round-819 top rung: existence-style versus
uniqueness-style obligations.

**Five numerals: `10`, `16`, `42`, `52`, `66`.** All even, ascending, none repeated. Given five separate numerals in a set literal, the transcription risk is a transposition
between adjacent entries — and since `Set` literals are unordered, a swap would still *typecheck* but would produce a different (and provably false) statement if the sets
differed as written. So the order was preserved as the parent writes it rather than normalised.

**`({…} : Set ℕ)`** — the type ascription on the right-hand side, with the whole literal parenthesised. Reproduced.

**`{n | 1 ≤ n ∧ a n = n}`** is the left side; the `∧` is a member condition, not a conclusion-head conjunction (round 931's table).

**`main`** is `intro h1 h2; exact Set.Subset.antisymm h1 h2`.

Both branches substantive.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses. Parent declares `namespace OMA.R_oeis_a360931_R1` with one `open`; repeated (round 621).
Namespace convention verified by the check (round 856). **Occupancy verified per path**; absent from the refreshed 29,256-path set. The five numerals were checked in order against
the parent's text.
-/

-- Reduction oeis-a360931.R1.H2.R1 of step oeis-a360931.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a360931_R1_H2_R1

open OMA.S_oeis_a360931

/-- Every positive fixed point is one of the five listed values. -/
def H1 : Prop := {n | 1 ≤ n ∧ a n = n} ⊆ ({10, 16, 42, 52, 66} : Set ℕ)

/-- Each of the five listed values is a positive fixed point. -/
def H2 : Prop := ({10, 16, 42, 52, 66} : Set ℕ) ⊆ {n | 1 ≤ n ∧ a n = n}

theorem main : H1 → H2 → OMA.R_oeis_a360931_R1.H2 := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a360931_R1_H2_R1
