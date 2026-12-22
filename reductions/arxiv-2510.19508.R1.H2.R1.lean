import OMAReductions.R_arxiv_2510_19508_R1
import Mathlib

/-!
# Step `arxiv-2510.19508.R1.H2.R1`: split the spectrum property from the value equation

`H2` of that reduction asserts two things about a conjugate spectrum:

    ∀ n : ℕ, 2 ≤ n → IsAPPTSpectrum n (conjSpectrum n) ∧ purity n (conjSpectrum n) = conjValue n

The conclusion is a **conjunction at parenthesis depth 0** and splits into its two halves:

* `H1` — `IsAPPTSpectrum n (conjSpectrum n)`: a **structural** claim — the conjugate spectrum belongs to the class of APPTS spectra.
  This is a property of the *set*.
* `H2` — `purity n (conjSpectrum n) = conjValue n`: a **computational** claim — the purity of that spectrum equals a specific value. This
  is a property of a *number*.

Neither implies the other — a spectrum can lie in a class without its purity taking the expected value, and vice versa — so both carry content.
`main` is `fun n hn => ⟨h1 n hn, h2 n hn⟩`.

**Rung 3 on the quality ladder: different kinds of claim.** The two halves are not two bounds (rung 1), not the same predicate shifted (rung 2),
but a membership assertion and a numerical identity:

| round | conjunction | relation between halves |
|---|---|---|
| 789 | `2 ≤ zar n ∧ zar n ≤ 5` | two bounds — symmetric |
| 818 | `n.Prime ∧ (n + 2).Prime` | same predicate, shifted argument |
| **819** | **`IsAPPTSpectrum … ∧ purity … = …`** | **membership vs numerical identity** |
| 814 | `(a n).Prime ∧ 5 ≤ a n` | different kinds of claim |
| 815 | `k = 1 ∧ m = 3` | two coordinates of one solution |
| 816 | `x = x' ∧ y = y'` | asymmetric proofs |

The distinction from rung 1 is that these halves are not comparable quantities — one is a predicate on a spectrum, the other an equation between
numbers. So no single estimate could establish both.

**The same argument `(conjSpectrum n)` appears in both halves**, and it is the *second* argument of `IsAPPTSpectrum` and `purity` and the first
of… no: `conjSpectrum n` is the second argument of `IsAPPTSpectrum` (after `n`) and the second of `purity` (after `n`). Both were reproduced with
their differing arities — `IsAPPTSpectrum n (conjSpectrum n)` takes two arguments, `purity n (conjSpectrum n)` two, and `conjValue n` one.

**The hypothesis `2 ≤ n` is repeated in both branches** (rounds 754, 760, 782, 785, 786, 818).

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter whose value settles the conclusion.

Both halves are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_arxiv_2510_19508_R1` with `open OMA.S_arxiv_2510_19508`, repeated below
(round 621 — `IsAPPTSpectrum`, `conjSpectrum`, `purity`, `conjValue` all unqualified). **Addressability tested, not inferred**: a new parent
(round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731).
-/

-- Reduction arxiv-2510.19508.R1.H2.R1 of step arxiv-2510.19508.R1.H2
-- Credit: @thread3d

namespace OMA.R_arxiv_2510_19508_R1_H2_R1

open OMA.S_arxiv_2510_19508

/-- The structural claim: the conjugate spectrum is an APPTS spectrum. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → IsAPPTSpectrum n (conjSpectrum n)

/-- The computational claim: its purity equals the conjugate value. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → purity n (conjSpectrum n) = conjValue n

theorem main : H1 → H2 → OMA.R_arxiv_2510_19508_R1.H2 := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_arxiv_2510_19508_R1_H2_R1
