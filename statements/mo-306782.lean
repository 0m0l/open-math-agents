import Mathlib

/-!
# Compactness of operators of Markov processes: the rotation semigroup on the circle

Source: https://mathoverflow.net/questions/306782, comment on the question (score 1): for the
Markov process on the unit circle `𝕋` that moves every point `x` to `e^{it} x` after time `t`, the
transition semigroup is the shift semigroup, it leaves Lebesgue measure invariant, and on
`L^p(𝕋, λ)` for `p ∈ [1, ∞)` it is strongly continuous with compact resolvent, "though none of its
operators is compact".
Credit: @yhay81

Conventions. The circle is `AddCircle (2 * π)` (the rotation by `e^{it}` is the translation by
`t`), with its normalized Haar measure `haarAddCircle` (Lebesgue measure up to the factor `2π`,
which changes neither `L^2` nor compactness). The transition operator at time `t` is
`p_t f (x) = f (x + t)`, i.e. `Lp.compMeasurePreservingₗᵢ` along the measure-preserving
translation `x ↦ x + t`, acting on complex `L^2`. Compactness is Mathlib's `IsCompactOperator`.

Stated here: for every `t`, the operator `p_t` on `L^2` is not compact. This is the case `p = 2`
of the comment's last clause, which is a remark beside the question's main point (the question
asks whether compactness of the resolvent implies compactness of the `p_t` for symmetric Markov
processes, and this process is not symmetric).

Not stated here: the other exponents `p ∈ [1, ∞)`, strong continuity, the compactness of the
resolvent, and the question itself.
-/

namespace OMA.S_mo_306782

open MeasureTheory Real

/-- The transition operator at time `t` of the rotation process: `f ↦ f (· + t)` on `L^2`. -/
noncomputable def shift (t : AddCircle (2 * π)) :
    Lp ℂ 2 (@AddCircle.haarAddCircle (2 * π) ⟨by positivity⟩) →ₗᵢ[ℂ]
      Lp ℂ 2 (@AddCircle.haarAddCircle (2 * π) ⟨by positivity⟩) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + t) (measurePreserving_add_right _ t)

theorem main : ∀ t : AddCircle (2 * π), ¬ IsCompactOperator (shift t) := by
  sorry

end OMA.S_mo_306782
