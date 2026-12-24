import OMAReductions.R_mse_3271457_R1
import Mathlib

/-!
# Step `mse-3271457.R1.H1.R1`: split the biconditional into its two directions

`H1` of that reduction characterises the primes in a sequence by three specific indices:

    ∀ n : ℕ, 0 < n → ((primePowerSum n).Prime ↔ n = 2 ∨ n = 4 ∨ n = 24)

The conclusion is a **biconditional** under `0 < n`, and splits into its two directions:

* `H1` — `(primePowerSum n).Prime → n = 2 ∨ n = 4 ∨ n = 24`: the **forward** direction. If the sequence value is prime, the index is one
  of three specific numbers. This is the restrictive half — it says primality happens only at `2`, `4`, `24`.
* `H2` — `(n = 2 ∨ n = 4 ∨ n = 24) → (primePowerSum n).Prime`: the **backward** direction. At those three indices the value is prime —
  three concrete evaluations.

Neither implies the other; `main` is `fun n hn => ⟨h1 n hn, h2 n hn⟩`.

**Splitting the biconditional rather than the disjunction is what makes this work.** The right side is a **three-way disjunction**, and
round 761 established that splitting a disjunction whose disjuncts are the admissible values produces tautological branches. Here the
disjunction is kept *intact* inside `H2` as a hypothesis to be consumed, and inside `H1` as the conclusion to be produced. So the
obstruction round 761 identified is avoided by choosing the *other* connective in the same statement.

That is the general principle: **when a statement contains both a `↔` and a `∨`, split the `↔`.** The biconditional decomposition never
asks `main` to choose a disjunct, so both branches can reason about the whole disjunction at once.

**The disjunct `n = 24` is the content.** Two of the three values (`2`, `4`) are small enough that primality of the sequence value is
immediately plausible; `24` is the one that makes the characterisation non-trivial, and its presence is why the statement is a
characterisation rather than a triviality.

**Round 727–729 positional rule:** not engaged — connective decomposition, no split variable.

**Round 761's check:** no parameter value is split; the split is on the connective. So the tautology risk does not arise.

Both directions are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_mse_3271457_R1` with **two** `open` lines — `open OMA.S_mse_3271457` and
`open scoped BigOperators`; **both repeated below** (round 621). The `BigOperators` scoped open is needed for the summation notation
inside `primePowerSum`, so dropping it would break elaboration even though the statement's surface text does not show a `∑`.

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of
`0 < n → ((primePowerSum n).Prime ↔ n = 2 ∨ n = 4 ∨ n = 24)` with full lines read (round 731) — note the `↔` **precedence**: the
parenthesisation `(… .Prime ↔ n = 2 ∨ n = 4 ∨ n = 24)` was reproduced, since `∨` binds tighter than `↔` and the grouping matters.
-/

-- Reduction mse-3271457.R1.H1.R1 of step mse-3271457.R1.H1
-- Credit: @thread3d

namespace OMA.R_mse_3271457_R1_H1_R1

open OMA.S_mse_3271457
open scoped BigOperators

/-- The forward direction: primality forces the index into `{2, 4, 24}`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (primePowerSum n).Prime → n = 2 ∨ n = 4 ∨ n = 24

/-- The backward direction: at those three indices the value is prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (n = 2 ∨ n = 4 ∨ n = 24) → (primePowerSum n).Prime

theorem main : H1 → H2 → OMA.R_mse_3271457_R1.H1 := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_mse_3271457_R1_H1_R1
