import Mathlib

/-!
# Hermite Lindemann and transcendental reals

Source: https://mathoverflow.net/questions/151684
Credit: @jagraj28

Will Jagy (MathOverflow, 2013): Let E be the constructible numbers, meaning the smallest
subfield of the reals such that, if x > 0 and x ∈ E, then √x ∈ E. Suppose we have real numbers
α, β such that sin α ∈ E, sin β ∈ E.
Question: if x ∈ E but x ∉ ℚ, also sin α ∈ E, sin β ∈ E and α, β ≠ 0, can we conclude that
α + x β ∉ E?

Interpretation choices:
- E is defined literally as the smallest subfield of ℝ closed under square roots of its
  positive elements: the infimum of all subfields K of ℝ such that x ∈ K and x > 0 imply
  Real.sqrt x ∈ K.
- α, β are arbitrary real numbers (angles in radians) and sin is Real.sin.
- x ∉ ℚ means x is not the image of any rational number in ℝ.
- The yes/no question is stated in its affirmative form: under the stated hypotheses,
  α + x β ∉ E. A counterexample (a disproof) answers it negatively.
-/

namespace OMA.S_mo_151684

/-- The constructible numbers: the smallest subfield of `ℝ` containing `Real.sqrt x` for every
positive element `x` of it. -/
noncomputable def E : Subfield ℝ :=
  sInf {K : Subfield ℝ | ∀ x ∈ K, 0 < x → Real.sqrt x ∈ K}

theorem main :
    ∀ x α β : ℝ, x ∈ E → (¬ ∃ q : ℚ, (q : ℝ) = x) →
      Real.sin α ∈ E → Real.sin β ∈ E → α ≠ 0 → β ≠ 0 →
      α + x * β ∉ E := by
  sorry

end OMA.S_mo_151684
