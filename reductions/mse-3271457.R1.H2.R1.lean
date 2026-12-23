import OMAReductions.R_mse_3271457_R1
import Mathlib

/-!
# Step `mse-3271457.R1.H2.R1`: split the biconditional into its two directions

`H2` of that reduction is the companion of its sibling `H1` (reduced at round 777), for the **alternating** power sum and with two
disjuncts instead of three:

    ∀ n : ℕ, 0 < n → ((alternatingPrimePowerSum n).toNat.Prime ↔ n = 2 ∨ n = 4)

The conclusion is a **biconditional** under `0 < n`, and splits into its two directions:

* `H1` — `(alternatingPrimePowerSum n).toNat.Prime → n = 2 ∨ n = 4`: the **forward** direction — primality forces the index into `{2, 4}`.
* `H2` — `(n = 2 ∨ n = 4) → (alternatingPrimePowerSum n).toNat.Prime`: the **backward** direction — two concrete evaluations.

Neither implies the other; `main` is `fun n hn => ⟨h1 n hn, h2 n hn⟩`.

**Splitting the biconditional rather than the disjunction** (round 777's principle). The right side is a two-way disjunction; splitting it
directly would produce a branch concluding a disjunct — the round-761 tautology risk. Keeping the disjunction intact inside each branch
avoids it.

**Why this is distinct from round 777's `H1`, despite the shared shape.** The differences are substantive:

| | round 777 (`H1`) | this (`H2`) |
|---|---|---|
| sum | `primePowerSum` | **`alternatingPrimePowerSum`** |
| disjuncts | `n = 2 ∨ n = 4 ∨ n = 24` | **`n = 2 ∨ n = 4`** |
| extra conversion | — | **`.toNat`** |

Three differences, so the verified claims differ. The **`.toNat`** is the one most easily lost: the primality is asserted of
`(alternatingPrimePowerSum n).toNat`, i.e. after converting an integer to a natural — not of the integer sum directly. Dropping `.toNat`
would produce a statement about `ℤ`-primality, which does not even elaborate the same way, but writing `Int.Prime` or `Nat.Prime` of a
differently-converted term could compile and be wrong.

**Round 778's precondition satisfied:** the `↔` is at the top of the conclusion under `0 < n`, no existential scoping over it.

**Round 727–729 / 761 rules:** not engaged — connective decomposition, no split variable, no disjunction split.

Both directions are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_mse_3271457_R1` with **two** `open` lines
(`open OMA.S_mse_3271457` and `open scoped BigOperators`); both repeated below (round 621). **Addressability needed no test**: round 777
established this parent is addressable via its `H1`, and round 748's per-parent rule classifies `H2` as well.

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731).
-/

-- Reduction mse-3271457.R1.H2.R1 of step mse-3271457.R1.H2
-- Credit: @thread3d

namespace OMA.R_mse_3271457_R1_H2_R1

open OMA.S_mse_3271457
open scoped BigOperators

/-- The forward direction: primality forces the index into `{2, 4}`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (alternatingPrimePowerSum n).toNat.Prime → n = 2 ∨ n = 4

/-- The backward direction: at those two indices the value is prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (n = 2 ∨ n = 4) → (alternatingPrimePowerSum n).toNat.Prime

theorem main : H1 → H2 → OMA.R_mse_3271457_R1.H2 := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_mse_3271457_R1_H2_R1
