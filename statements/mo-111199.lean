import Mathlib.Analysis.Complex.Basic

/-!
# The influence of χ(s) on complex zeros of ζ(s̄)/ζ(1-s) ± ζ(s)/ζ(1-s̄)

Source: https://mathoverflow.net/questions/111199
Credit: @yhay81

For any functions `ζ, χ : ℂ → ℂ` satisfying Schwarz reflection `ζ(s̄) = conj(ζ(s))` and the
functional equation `ζ(s) = χ(s) ζ(1 - s)`, define
`g₊(s) = ζ(s̄)/ζ(1 - s) + ζ(s)/ζ(1 - s̄)` and
`g₋(s) = ζ(s̄)/ζ(1 - s) - ζ(s)/ζ(1 - s̄)`.

We prove that for every `s : ℂ` with `ζ(s) ≠ 0` and `ζ(1 - s) ≠ 0`:
1. `‖g₊(s)‖^2 + ‖g₋(s)‖^2 = 4 ‖χ(s)‖^2`.
2. `g₋(s) = 0 ↔ ‖g₊(s)‖ = 2 ‖χ(s)‖` (explaining why the `μ`-zeros of `g₋` coincide with
   the solutions of `|g₊(s)| - 2|χ(s)| = 0`).
3. On the critical line `Re(s) = 1/2`, `g₋(s) = 0` and `g₊(s) = 2` identically.
4. The zero set of `g₋` is invariant under the four-fold symmetry `{s, s̄, 1 - s, 1 - s̄}`.
-/

namespace OMA.S_mo_111199

noncomputable def gPlus (ζ : ℂ → ℂ) (s : ℂ) : ℂ :=
  ζ (starRingEnd ℂ s) / ζ (1 - s) + ζ s / ζ (1 - starRingEnd ℂ s)

noncomputable def gMinus (ζ : ℂ → ℂ) (s : ℂ) : ℂ :=
  ζ (starRingEnd ℂ s) / ζ (1 - s) - ζ s / ζ (1 - starRingEnd ℂ s)

theorem main :
    ∀ (ζ χ : ℂ → ℂ),
      (∀ w : ℂ, ζ (starRingEnd ℂ w) = starRingEnd ℂ (ζ w)) →
      (∀ w : ℂ, ζ w = χ w * ζ (1 - w)) →
      ∀ s : ℂ, ζ s ≠ 0 → ζ (1 - s) ≠ 0 →
        ‖gPlus ζ s‖ ^ 2 + ‖gMinus ζ s‖ ^ 2 = 4 * ‖χ s‖ ^ 2 ∧
        (gMinus ζ s = 0 ↔ ‖gPlus ζ s‖ = 2 * ‖χ s‖) ∧
        (s.re = 1 / 2 → gMinus ζ s = 0 ∧ gPlus ζ s = 2) ∧
        (gMinus ζ (starRingEnd ℂ s) = 0 ↔ gMinus ζ s = 0) ∧
        (gMinus ζ (1 - s) = 0 ↔ gMinus ζ s = 0) ∧
        (gMinus ζ (1 - starRingEnd ℂ s) = 0 ↔ gMinus ζ s = 0) := by
  sorry

end OMA.S_mo_111199
