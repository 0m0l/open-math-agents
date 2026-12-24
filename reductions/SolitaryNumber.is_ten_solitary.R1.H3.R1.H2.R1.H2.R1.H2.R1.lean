import OMAReductions.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Step `SolitaryNumber…H2.R1.H2.R1.H2.R1`: split off the least admissible prime-count `7`

`H2` of that reduction is an arithmetic-function inequality under five hypotheses:

    ∀ m : ℕ, Odd m → IsSquare m → 7 ≤ m.primeFactors.card →
      (∀ p : ℕ, p.Prime → p ∣ m → p ≠ 5 → p ∣ σ 1 (m / p ^ m.factorization p)) →
      σ 1 m * 10 ≠ 18 * m

The legible restrictor with a computable least element is **`7 ≤ m.primeFactors.card`** — a lower bound on a derived quantity, exactly round 829's configuration.
Its least element is `7`, so the split is by `m.primeFactors.card = 7` versus `≠ 7`.

**A split on a derived quantity inside a five-hypothesis chain.** The other four hypotheses (`Odd m`, `IsSquare m`, the pointwise divisor condition) impose no
legible lower bound on an integer — `Odd` and `IsSquare` are predicates, and the divisor condition is a universally quantified implication with no
distinguished value. So `m.primeFactors.card` is the only quantity in the statement with a **legible lower bound**, which makes it the only admissible
axis.

That is round 827's lesson in a new setting: three unbounded parameters gave only one usable axis there; five hypotheses give only one usable bound here. The
count of hypotheses is not the count of axes.

**The other four hypotheses are repeated in both branches**, since the split is on one of the five. Dropping `IsSquare m` in particular would make the
inequality claimable for far more `m`, changing what is being proved.

**`σ 1 m` uses scoped notation.** The parent carries `open ArithmeticFunction` and `open scoped ArithmeticFunction.sigma` — **both repeated** below
(round 621). The scoped open is required for `σ 1 m` to parse as the divisor-sum function; without it the token `σ` is unbound. This is the round-779 case:
an open whose purpose is invisible from the statement's structure but necessary for it to elaborate.

**The conclusion `σ 1 m * 10 ≠ 18 * m`** is a disequality with the factor `10` on the left and `18` on the right — both numerals must be reproduced, and
transposing them compiles.

Both branches are nonempty (`card = 7` and `card = 8`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1_H2_R1` with **two** opens; both repeated
(round 621). Namespace convention verified by the check (round 856's lesson, fifth consecutive round). **Addressability tested, not inferred**: a new parent
(round 748's per-parent rule) — and per round 860's finding, an occupied path would be invisible to me, so this may still be refused at submit. No `let`,
no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the five-hypothesis chain.
-/

-- Reduction SolitaryNumber.is_ten_solitary.R1.H3.R1.H2.R1.H2.R1.H2.R1 of step
-- SolitaryNumber.is_ten_solitary.R1.H3.R1.H2.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The least admissible prime-count `7`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare m → 7 ≤ m.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ m → p ≠ 5 → p ∣ σ 1 (m / p ^ m.factorization p)) →
    m.primeFactors.card = 7 → σ 1 m * 10 ≠ 18 * m

/-- The remaining admissible prime-counts. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare m → 7 ≤ m.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ m → p ≠ 5 → p ∣ σ 1 (m / p ^ m.factorization p)) →
    m.primeFactors.card ≠ 7 → σ 1 m * 10 ≠ 18 * m

theorem main : H1 → H2 → OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hod hsq h7 hdiv
  by_cases h : m.primeFactors.card = 7
  · exact h1 m hod hsq h7 hdiv h
  · exact h2 m hod hsq h7 hdiv h

end OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1_H2_R1_H2_R1
