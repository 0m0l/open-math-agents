import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1
import Mathlib

/-!
# Step `Mathoverflow17560…H2.R1.H1.R1`: split on the first index `i`

`H1` of that reduction asserts that for two `ℚ`-linearly independent pairs of complex numbers there is a pair of
indices at which `exp (xᵢ · yⱼ)` is transcendental over `ℚ`:

    ∀ x y : Fin 2 → ℂ, LinearIndependent ℚ x → LinearIndependent ℚ y →
      ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j))

The split is by the **first index** `i`, which ranges over the two-element type `Fin 2`:

* `H1` — `∃ j, Transcendental ℚ (exp (x 0 * y j))`: the transcendental value is found in the row of `x 0`.
* `H2` — `∃ j, Transcendental ℚ (exp (x 1 * y j))`: the value is found in the row of `x 1`.

Both branches are reachable — the hypothesis `LinearIndependent ℚ x` forces `x 0` and `x 1` to be nonzero and
`ℚ`-independent, so neither row is degenerate — and they are disjoint in what they assert, since a `j` witnessing the
first says nothing about the second. `main` combines them by reconstructing the `∃ i j` from whichever branch applies,
so no witness needs to be chosen between the two: the split is on `i` and each branch fixes its own `i`.

**Rules checked before writing:** parent declares `namespace OMA.R_Mathoverflow17560_…_R1_H2_R1` (round 619); it has
**no `open` line** (round 621 — verified by `grep -cE "^open"` returning none); both branches inhabited, since
linear independence makes both `x`-entries nonzero (round 506/620).

This family was opened because the scan showed it has **three** splittable hypotheses, per the family-run policy validated
across rounds 631–633 (3 reductions in 93 s against ~300 s from three cold families).
-/

-- Reduction Mathoverflow17560.mathoverflow_17560.R1.H2.R1.H1.R1 of step
-- Mathoverflow17560.mathoverflow_17560.R1.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1_H1_R1

/-- The row `i = 0`. -/
def H1 : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ), LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ j : Fin 2, Transcendental ℚ (Complex.exp (x 0 * y j))

/-- The row `i = 1`. -/
def H2 : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ), LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ j : Fin 2, Transcendental ℚ (Complex.exp (x 1 * y j))

theorem main : H1 → H2 → OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1.H1 := by
  intro h1 h2 x y hx hy
  by_cases h : ∃ j : Fin 2, Transcendental ℚ (Complex.exp (x 0 * y j))
  · obtain ⟨j, hj⟩ := h
    exact ⟨0, j, hj⟩
  · obtain ⟨j, hj⟩ := h2 x y hx hy
    exact ⟨1, j, hj⟩

end OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1_H1_R1
