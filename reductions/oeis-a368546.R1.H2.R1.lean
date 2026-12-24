import OMAReductions.R_oeis_a368546_R1
import Mathlib

/-!
# Step `oeis-a368546.R1.H2.R1`: split the uniqueness claim into its two coordinates

`H2` of that reduction is the complement of its sibling `H1` (reduced at round 821): the same bounded-Markov uniqueness claim, but for the range
`c > 13` instead of `c ≤ 13`:

    ∀ a b c a' b' : ℕ, 13 < c → a ≤ b → b ≤ c → a' ≤ b' → b' ≤ c →
      IsMarkov a b c → IsMarkov a' b' c → a = a' ∧ b = b'

The conclusion is a **conjunction at parenthesis depth 0** and splits into its two halves:

* `H1` — `a = a'`: the first coordinate is determined by `c`.
* `H2` — `b = b'`: the second coordinate is determined by `c`.

`main` is `fun a b c a' b' hc hab hbc ha'b' hb'c hm1 hm2 => ⟨hA …, hB …⟩`.

**Rung 4: asymmetric proofs.** `a` is the smaller of the two (enforced by `a ≤ b`), so its uniqueness comes from **minimality**; `b` is then
**forced** by the Markov equation once `a` and `c` are fixed.

**Strict-complement boundary.** `H1` has `c ≤ 13`, this has `13 < c` — literal negations, the round-767/817 pattern rather than the
numeral-plus-successor form. So the two ranges meet exactly at `13` with no gap and no overlap, and the split point reads directly off the pair.

**The complement pair is asymmetric in size**: `H1`'s range is finite (14 values of `c`), this one is infinite. So the pair decomposes the
uniqueness claim into a finite check and an unbounded argument — the same asymmetry as rounds 792/793 and 816/817, now the third instance of it.

**Six hypotheses repeated in both branches** — `13 < c`, the four ordering constraints, and the two `IsMarkov` facts. Every one is needed:
dropping an ordering hypothesis would admit non-ordered triples and make the claim false rather than merely harder (round 821's note).

**A `hiding` question resolved by reading.** The parent carries `open OMA.S_oeis_a368546` before its `namespace` line and **no `hiding` clause**,
so none is required here — checked against the header rather than inferred from rounds 780/783.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter whose value settles the conclusion.

Both halves are genuine obligations, so neither branch is empty.

**Rules checked before writing:** the parent's `open OMA.S_oeis_a368546` is repeated below inside the namespace, where it takes effect (round 621).
**Addressability needed no test**: round 821 established this parent is addressable via its `H1`, and round 748's per-parent rule classifies `H2`
as well.

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731) — the primes in `a', b'`
preserved, the strict bound `13 < c` written as given rather than as `14 ≤ c`, and all six hypotheses in their original order.
-/

-- Reduction oeis-a368546.R1.H2.R1 of step oeis-a368546.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a368546_R1_H2_R1

open OMA.S_oeis_a368546

/-- The first coordinate is determined by the third, for `c > 13`. -/
def H1 : Prop :=
  ∀ a b c a' b' : ℕ, 13 < c → a ≤ b → b ≤ c → a' ≤ b' → b' ≤ c →
    IsMarkov a b c → IsMarkov a' b' c → a = a'

/-- The second coordinate is determined by the third, for `c > 13`. -/
def H2 : Prop :=
  ∀ a b c a' b' : ℕ, 13 < c → a ≤ b → b ≤ c → a' ≤ b' → b' ≤ c →
    IsMarkov a b c → IsMarkov a' b' c → b = b'

theorem main : H1 → H2 → OMA.R_oeis_a368546_R1.H2 := by
  intro h1 h2 a b c a' b' hc hab hbc ha'b' hb'c hm1 hm2
  exact ⟨h1 a b c a' b' hc hab hbc ha'b' hb'c hm1 hm2,
         h2 a b c a' b' hc hab hbc ha'b' hb'c hm1 hm2⟩

end OMA.R_oeis_a368546_R1_H2_R1
