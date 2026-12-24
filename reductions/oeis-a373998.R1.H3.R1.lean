import OMAReductions.R_oeis_a373998_R1
import Mathlib

/-!
# Step `oeis-a373998.R1.H3.R1`: split the bijection into its three components

`H3` of that reduction asserts a bijection from the positive integers to themselves:

    Set.BijOn a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n}

`Set.BijOn f s t` is defined as `Set.MapsTo f s t ∧ Set.InjOn f s ∧ Set.SurjOn f s t`, so the conclusion decomposes into:

* `H1` — `Set.MapsTo a S T ∧ Set.InjOn a S`: the two **forward** properties.
* `H2` — `Set.SurjOn a S T`: the **reach** property.

`main` is `intro h1 h2; exact ⟨h1.1, h1.2, h2⟩`.

**Both set-builders use the bound variable `n`** — the first time in this split kind. Rounds 798–803 all wrote `{m : ℕ | …}` on the right:

| round | left | right |
|---|---|---|
| 798, 802, 803 | `{n : ℕ | 1 ≤ n}` | `{m : ℕ | 1 ≤ m}` |
| 801 | `{n : ℕ | 1 ≤ n}` | `{m : ℕ | 2 ≤ m}` |
| **804** | **`{n : ℕ | 1 ≤ n}`** | **`{n : ℕ | 1 ≤ n}`** |

The two occurrences of `n` are separately bound — each set-builder introduces its own binder — so `{n : ℕ | 1 ≤ n} = {n : ℕ | 1 ≤ n}` is a
statement about the *same set written twice*, not about a shared variable. The choice of name is cosmetic, but the fact that the parent writes
the same name twice is a signal that the two sets are intended as identical.

**This is the one instance in the kind where the two sets are not merely equal but textually the same term.** In round 802 both bounds were `1`
but the variable names differed; here even that difference is gone. So the file is the closest thing in the lane to a statement with no
distinguishing internal detail — which makes it the *easiest* to copy correctly and the hardest to distinguish from its siblings by reading.

**Definitional-internals dependency** (rounds 798, 801, 802, 803, 804): `main`'s constructor order depends on `BijOn`'s definition. Fifth
instance.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter split.

All three components are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares
`namespace OMA.R_oeis_a373998_R1` with `open OMA.S_oeis_a373998`, repeated below (round 621 — `a` unqualified). **Addressability needed no
test**: round 791 established this parent is addressable via its `H1`, and round 748's per-parent rule classifies `H3` as well — and here the
parent identity genuinely does carry the information, unlike round 803 where the statement matched across two different parents.

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `Set.BijOn a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n}` with
full lines read (round 731) — both occurrences of `n` reproduced as `n`, since changing the second to `m` would compile (the binders are
independent) but would not match the parent's text.
-/

-- Reduction oeis-a373998.R1.H3.R1 of step oeis-a373998.R1.H3
-- Credit: @thread3d

namespace OMA.R_oeis_a373998_R1_H3_R1

open OMA.S_oeis_a373998

/-- Well-definedness and injectivity on the positive integers. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} ∧ Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Surjectivity onto the positive integers. -/
def H2 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n}

theorem main : H1 → H2 → OMA.R_oeis_a373998_R1.H3 := by
  intro h1 h2
  exact ⟨h1.1, h1.2, h2⟩

end OMA.R_oeis_a373998_R1_H3_R1
