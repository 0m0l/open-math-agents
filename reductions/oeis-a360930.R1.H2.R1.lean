import OMAReductions.R_oeis_a360930_R1
import Mathlib

/-!
# Step `oeis-a360930.R1.H2.R1`: split off the least admissible `n = 772301`

`H2` of that reduction asserts expressibility for all large odd integers:

    ∀ n : ℕ, n % 2 = 1 → 772299 < n → Expressible n

Two hypotheses restrict `n`:

* `n % 2 = 1` — a **parity** condition;
* `772299 < n` — a numeric **lower** bound.

Their intersection is `{n odd | n > 772299}`, whose least element is **`772301`** — because `772300` is even and therefore fails the parity condition. The split is by
`n = 772301` versus `n ≠ 772301`.

**This is the first admissible-set computation combining a parity condition with a numeric bound.** Round 856 had parity plus exclusions but no numeral; rounds 830/863 had
numerals but no parity. Here both are present, and the numeral must be advanced by one to clear the parity filter.

| configuration | least admissible | rounds |
|---|---|---|
| parity + exclusions | 3 (1 is square) | 856 |
| bound only | the bound | 830, 863, 865 |
| **parity + bound** | **bound + 1** | **872** |

So the computation is not just "take the bound" — it is "take the bound, then advance past any value the predicate rejects", which is the general form of the rule and the
first instance where the adjustment is non-zero.

**A parity split is available but worse** (round 856's lesson): the conclusion `Expressible n` mentions no parity, so splitting on `Odd n`/`Even n` would be sound. But it
gives two branches over infinite sets, whereas the admissible-set split at `772301` isolates one value. Availability is not desirability.

**Round 869's check passes**: the conclusion is `Expressible n`, an opaque predicate, not a named value equal to the bound — so no false-branch risk.

Both branches are nonempty (`n = 772301` and `n = 772303`, both odd and above the bound), so no empty branch.

**Rules checked before writing:** the parent's `open OMA.S_oeis_a360930` appears **before** the `namespace` declaration; repeated below inside the namespace, where it
takes effect (round 621). Namespace convention verified by the check (round 856's lesson). **Addressability tested, not inferred** — and this time the *occupancy*
was also checked: `oeis-a360930.R1.H2.R1` is absent from the 28,644-path occupied set built from my 676 `oma/` branches (round 871's instrument). No `let`, no
`Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the two-hypothesis chain.
-/

-- Reduction oeis-a360930.R1.H2.R1 of step oeis-a360930.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a360930_R1_H2_R1

open OMA.S_oeis_a360930

/-- The least admissible `n = 772301` — the bound advanced past one even value. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → 772299 < n → n = 772301 → Expressible n

/-- The remaining admissible range `n ≠ 772301`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → 772299 < n → n ≠ 772301 → Expressible n

theorem main : H1 → H2 → OMA.R_oeis_a360930_R1.H2 := by
  intro h1 h2 n hod hn
  by_cases h : n = 772301
  · exact h1 n hod hn h
  · exact h2 n hod hn h

end OMA.R_oeis_a360930_R1_H2_R1
