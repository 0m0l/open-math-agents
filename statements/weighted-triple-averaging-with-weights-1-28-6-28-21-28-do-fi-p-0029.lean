import Mathlib

/-!
# Weighted triple averaging with weights 1/28, 6/28, 21/28: do five numbers always reach consensus?

Source: https://github.com/test27818/finite-averaging-research/blob/bf76ecd117445334faae641ae38e73619ea114a6/archive/2026-09-07/3-3-triple-average-research-note/outputs/triple_average/proofs/triple_average_all_dimensions_double_triple_invariant.md
Credit: @SkylerIreland

Start with `x ∈ ℚ⁵`. One move chooses an ordered triple of distinct positions `(i, j, ℓ)`, computes
`y = (x_i + 6 x_j + 21 x_ℓ) / 28` from the current entries, and writes `y` simultaneously into all
three selected positions; the other two positions stay fixed. The assignment of the three
weights can change at each move. Success means that after finitely many moves all five entries
are equal; the common value is unrestricted and the moves may depend on the input.

For a nonconstant input, subtract `x₁` from every entry, clear denominators using a positive
common multiple and divide by the gcd of the resulting integer entries. Denote this primitive
integer vector by `v` and let `S = ∑_{i=1}^5 v_i`. Question: can every nonconstant input
`x ∈ ℚ⁵` with `5 ∣ S` be made constant in finitely many moves?

Positions are `Fin 5`, so `x₁` is `x 0`. The primitive vector is described by `x - x₁ = c v` with
`c > 0` rational and the entries of `v` integers with gcd `1`; for a nonconstant `x` there is
exactly one such `v`.
-/

namespace OMA.S_weighted_triple_averaging_with_weights_1_28_6_28_21_28_do_fi_p_0029

/-- One move on the ordered triple of distinct positions `(i, j, l)`. -/
def Move (x x' : Fin 5 → ℚ) : Prop :=
  ∃ i j l : Fin 5, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
    x' = fun m => if m = i ∨ m = j ∨ m = l then (x i + 6 * x j + 21 * x l) / 28 else x m

theorem main : ∀ x : Fin 5 → ℚ, (∃ i j, x i ≠ x j) →
    ∀ (c : ℚ) (v : Fin 5 → ℤ), 0 < c → (∀ i, x i - x 0 = c * v i) → Finset.univ.gcd v = 1 →
      (5 : ℤ) ∣ ∑ i, v i →
        ∃ y : Fin 5 → ℚ, Relation.ReflTransGen Move x y ∧ ∀ i j, y i = y j := by
  sorry

end OMA.S_weighted_triple_averaging_with_weights_1_28_6_28_21_28_do_fi_p_0029
