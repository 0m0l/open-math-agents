import OMAReductions.R_OeisA7918_conjecture2_R1_H2_R1
import Mathlib

/-!
# Step `OeisA7918…R1.H2.R1.H2.R1`: split the tail into a computed range and a far range

`H2` of that reduction is the tail of the short-gap claim — the complementary range to `H1`'s `p ≤ 3000`:

    ∀ p, p.Prime → 11 ≤ p → p < 4·10^18 → 3000 < p →
      ∃ q, q.Prime ∧ p < q ∧ (q : ℝ) < p + (log p)²

The range is `3000 < p < 4·10^18`, and the split is at `p = 10^10`:

* `H1` — `p ≤ 10^10`. This range is finite, and a prime in `(p, p + (log p)²)` can be certified by direct
  enumeration for every admissible `p` in it (the check is large but bounded).
* `H2` — `10^10 < p < 4·10^18`. Here no enumeration is possible in practice, and the existence must come from an
  analytic lower bound for primes in short intervals — the range in which the published verifications of
  Legendre-type gap bounds operate.

The split point sits where the *method* changes, as in round 578's prime-counting bounds: below it a computation
suffices, above it an estimate is required. Both halves are nonempty, disjoint and exhaustive, and the witness `q` is
bound by `p` so no constant-combination arises. `main` supplies the case by `by_cases`.
-/

-- Reduction OeisA7918.conjecture2.R1.H2.R1.H2.R1 of step OeisA7918.conjecture2.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1

/-- The computationally verifiable range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → p < 4 * 10 ^ 18 → 3000 < p → p ≤ 10 ^ 10 →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) < p + Real.log p ^ 2

/-- The far range, where an analytic estimate is needed. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → p < 4 * 10 ^ 18 → 3000 < p → 10 ^ 10 < p →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) < p + Real.log p ^ 2

theorem main : H1 → H2 → OMA.R_OeisA7918_conjecture2_R1_H2_R1.H2 := by
  intro h1 h2 p hp h11 hlt h3000
  by_cases h : p ≤ 10 ^ 10
  · exact h1 p hp h11 hlt h3000 h
  · exact h2 p hp h11 hlt h3000 (by omega)

end OMA.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1
