import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul

/-!
# Minimum number of points on sphere which cannot be covered by three double caps

Source: https://mathoverflow.net/questions/452651 (Tommy Williams, 13 August 2023).
Credit: @yhay81

A double cap on the sphere `S^d ⊂ ℝ^(d+1)` is a set `{x ∈ S^d : |⟨x, a⟩| > 1/√2}` with
`a ∈ S^d`. The question asks for the minimum number of points on `S^d` that cannot be covered
by `d + 1` double caps, mainly for `d = 2`.

In a comment the asker gives an upper bound for `d = 2`: the 13 points of `S^2` in the
directions `(1,0,0), (0,1,0), (0,0,1), (0,±1,1), (±1,0,1), (±1,1,0), (±1,±1,1)` cannot be
covered by three double caps, because two orthogonal points never lie in the same double cap
and the orthogonality graph of these 13 points is not 3-colourable. That claim is stated here.
Vectors of `ℝ^3` are functions `Fin 3 → ℝ` with the dot product `⬝ᵥ`; the `i`th point is the
`i`th listed direction `P i` divided by its length `√(P i ⬝ᵥ P i)`. For every three centres `a 0`,
`a 1`, `a 2` on the unit sphere, some point lies in none of the three double caps.

Not stated here: the minimum number asked for, and the lower bound from the theorem quoted in
the question.
-/

namespace OMA.S_mo_452651

/-- The 13 listed points of `S^2` cannot be covered by three double caps. -/
theorem main :
    ∀ P : Fin 13 → Fin 3 → ℝ,
      P = ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1], ![0, -1, 1], ![1, 0, 1],
        ![-1, 0, 1], ![1, 1, 0], ![-1, 1, 0], ![1, 1, 1], ![1, -1, 1], ![-1, 1, 1],
        ![-1, -1, 1]] →
      ∀ a : Fin 3 → Fin 3 → ℝ, (∀ j, a j ⬝ᵥ a j = 1) →
        ∃ i : Fin 13, ∀ j : Fin 3,
          |(Real.sqrt (P i ⬝ᵥ P i))⁻¹ • P i ⬝ᵥ a j| ≤ 1 / Real.sqrt 2 := by
  sorry

end OMA.S_mo_452651
