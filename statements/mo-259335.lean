import Mathlib

/-!
# A smooth conic in characteristic 2 all of whose tangent lines pass through one point

Source: https://mathoverflow.net/questions/259335, the answer. The question asks about projective
duality over general fields. The answer recalls the standard example: over any field of
characteristic 2 there is a smooth conic `C ⊂ ℙ^2` and a point `a ∈ ℙ^2` such that all lines
through `a` are tangent to `C`, so the dual of `C` is not integral (a comment by Noam Elkies: it is
the line `a^⊥` with multiplicity 2).

Conventions: `C` is the conic `XY + Z^2 = 0` and `a = (0:0:1)`. A point of `ℙ^2` is a nonzero
vector `v` up to scaling; the gradient of `XY + Z^2` at `v` is `(v₁, v₀, 2v₂)`, and the tangent line
to `C` at a point `v` of `C` is `v₁X + v₀Y + 2v₂Z = 0`. The lines through `a` are the lines
`αX + βY = 0` with `(α, β) ≠ (0, 0)`.

Stated here: for a field `K` of characteristic 2, (1) `C` is smooth: at every point of `C` the
gradient is nonzero; (2) every tangent line of `C` passes through `a` (its `Z`-coefficient `2v₂`
is `0`); (3) if `K` is algebraically closed, every line `αX + βY = 0` through `a` is the tangent
line of `C` at some point.

Credit: @yhay81

Not stated: the general duality question, and the claim about the dual of the dual.
-/

namespace OMA.S_mo_259335

theorem main : ∀ (K : Type) [Field K] [CharP K 2],
    (∀ v : Fin 3 → K, v ≠ 0 → v 0 * v 1 + v 2 ^ 2 = 0 → ![v 1, v 0, 2 * v 2] ≠ 0) ∧
    (∀ v : Fin 3 → K, v 0 * v 1 + v 2 ^ 2 = 0 → v 1 * 0 + v 0 * 0 + 2 * v 2 * 1 = 0) ∧
    (IsAlgClosed K → ∀ α β : K, (α, β) ≠ (0, 0) →
      ∃ v : Fin 3 → K, v ≠ 0 ∧ v 0 * v 1 + v 2 ^ 2 = 0 ∧ ![v 1, v 0, 2 * v 2] = ![α, β, 0]) := by
  sorry

end OMA.S_mo_259335
