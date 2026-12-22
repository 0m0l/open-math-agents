import Mathlib

/-!
# The quintic with `+5 X₀X₁X₂X₃X₄` has a singular point

Source: https://mathoverflow.net/questions/149838 (question body). The asker writes: let
`Y ⊂ ℂP^4` be the quintic threefold `X₀^5 + X₁^5 + X₂^5 + X₃^5 + X₄^5 + 5 X₀X₁X₂X₃X₄ = 0`; it has
125 singular points (and is a degeneration of the smooth quintics with coefficient `5(1+ε)`).

A point of `ℂP^4` is a nonzero vector `x : Fin 5 → ℂ` up to scaling, and it is a singular point of
the hypersurface `F = 0` when `F(x) = 0` and every partial derivative `∂F/∂X_i` vanishes at `x`.
For `F = Σ X_i^5 + 5 Π X_i` the partial derivatives are `5 X_i^4 + 5 Π_{j ≠ i} X_j`, written out
below. The statement is the weakest part of the asker's claim: `Y` has at least one singular
point. (The 125-node quintic of the Dwork pencil is the one with `-5 X₀X₁X₂X₃X₄`.)

Credit: @yhay81

Not stated: the Betti numbers and the questions on conifold transitions that the question asks.
-/

namespace OMA.S_mo_149838

theorem main : ∃ x : Fin 5 → ℂ, x ≠ 0 ∧
    (∑ i, x i ^ 5) + 5 * ∏ i, x i = 0 ∧
    ∀ i, 5 * x i ^ 4 + 5 * ∏ j ∈ Finset.univ.erase i, x j = 0 := by
  sorry

end OMA.S_mo_149838
