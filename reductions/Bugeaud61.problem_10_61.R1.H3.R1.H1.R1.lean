import OMAReductions.R_Bugeaud61_problem_10_61_R1_H3_R1
import Mathlib

/-!
# Step `Bugeaud61…R1.H3.R1.H1.R1`: split the quartic Pisot numbers at `α = 3`

`H1` of that reduction is the **quartic** case of the non-equidistribution claim:

    ∀ α : ℝ, IsPisot α → 2 < α → (minpoly ℚ α).natDegree = 4 →
      ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne (fun n => ξ * α ^ (n + 1))

The degree is pinned at `4`, so the only remaining parameter is `α` itself. The split is at `α = 3`:

* `H1` — `α < 3`: quartic Pisot numbers in the interval `(2, 3)`. These include the smallest quartic Pisot numbers above
  `2`, whose conjugates lie in a tightly constrained configuration (a dominant real root just above `2` and three
  conjugates inside the unit disc), which is what makes the Pisot–Cantor set `pisotCantorSet α` a genuinely thin set.
* `H2` — `3 ≤ α`: quartics with a larger dominant root, where the conjugate configuration is less constrained and the
  distribution argument must handle the wider spread.

`3` is a natural cut because it separates the quartic Pisot numbers whose dominant root is close to the `2`-boundary
imposed by the hypothesis from those that are comfortably larger. Both branches are nonempty as propositions (there are
quartic Pisot numbers on both sides), and neither is trivial — each carries the full non-equidistribution claim, just
restricted to a range of `α`.

**Rules checked before writing:** parent declares `namespace OMA.R_Bugeaud61_problem_10_61_R1_H3_R1` and its `main`
concludes `OMA.R_Bugeaud61_problem_10_61_R1.H3`; its `open Bugeaud61` is repeated below (round 621); the split axis is one
`main` can decide (`by_cases`, classical) and involves no witness (round 509); no existential constant (round 582/594);
no `let` (round 486); neither branch is an identity (round 638).

Second and final clean hypothesis of the family opened at round 661 — this is the warm follow-up that justifies that
round's 94 s opening, per the two-round threshold measured at round 661.
-/

-- Reduction Bugeaud61.problem_10_61.R1.H3.R1.H1.R1 of step Bugeaud61.problem_10_61.R1.H3.R1.H1
-- Credit: @thread3d

namespace OMA.R_Bugeaud61_problem_10_61_R1_H3_R1_H1_R1

open Bugeaud61

/-- Quartic Pisot numbers below 3. -/
def H1 : Prop :=
  ∀ α : ℝ, IsPisot α → 2 < α → α < 3 → (minpoly ℚ α).natDegree = 4 →
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * α ^ (n + 1))

/-- Quartic Pisot numbers at least 3. -/
def H2 : Prop :=
  ∀ α : ℝ, IsPisot α → 2 < α → 3 ≤ α → (minpoly ℚ α).natDegree = 4 →
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * α ^ (n + 1))

theorem main : H1 → H2 → OMA.R_Bugeaud61_problem_10_61_R1_H3_R1.H1 := by
  intro h1 h2 α hpisot hgt hdeg
  by_cases h : α < 3
  · exact h1 α hpisot hgt h hdeg
  · exact h2 α hpisot hgt (by linarith) hdeg

end OMA.R_Bugeaud61_problem_10_61_R1_H3_R1_H1_R1
