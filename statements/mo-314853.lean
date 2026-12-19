import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.Complex.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# `SL₂(ℂ)` meets `a^k = c^k = d^k = 1` in exactly `k³` points

Source: https://mathoverflow.net/questions/314853, comment on the question: for `SL₂` embedded by
the `k`-th symmetric power, "`a^k`, `c^k` and `d^k` are all entries ... Setting these equal to 1
is a codimension 3 linear subspace which intersects `SL₂` in `k³` distinct points, as for each
tuple `a, c, d` with `c` nonzero, `b` is uniquely determined by `a, c, d` via `ad − bc = 1`".

Conventions: `g = !![a, b; c, d] ∈ SL₂(ℂ)` is `Matrix.SpecialLinearGroup (Fin 2) ℂ`, with
`a = g 0 0`, `b = g 0 1`, `c = g 1 0`, `d = g 1 1`.

Stated here: for every `k ≥ 1`, the set of `g ∈ SL₂(ℂ)` with `a^k = c^k = d^k = 1` has exactly
`k³` elements.

Credit: @yhay81

Not stated here: the symmetric-power embedding and the degree of the graph of the product map
(the question's main ask), and the comment's lower bound derived from this count.
-/

namespace OMA.S_mo_314853

theorem main : ∀ k : ℕ, 1 ≤ k →
    Nat.card {g : Matrix.SpecialLinearGroup (Fin 2) ℂ //
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ k = 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ^ k = 1 ∧
        (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ^ k = 1} = k ^ 3 := by
  sorry

end OMA.S_mo_314853
