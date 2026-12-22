import FormalConjectures.Wikipedia.SquareRootSum

/-!
# Reduction `PolyTime.isPolyTime_squareRootSum.R1`

Reduces the single-sum square-root sum problem `(l, t) ↦ (∑ √a ≤ t)` to the open two-sided
square-root sum problem `(l₁, l₂) ↦ (∑ √a ≤ ∑ √b)` via `(l, t) ↦ (l, [t * t])`, using
`√((t * t : ℕ) : ℝ) = (t : ℝ)`.
-/

namespace OMA.R_PolyTime_isPolyTime_squareRootSum_R1

/-- The open two-sided square-root sum problem: deciding whether the sum of square roots of
one list of naturals is at most the sum of square roots of another list in polynomial time. -/
def H1 : Prop :=
  ComplexityTheory.IsPolyTime (Function.uncurry PolyTime.squareRootSumTwoSided)

/-- Polynomial-time many-one reduction closure for mapping a threshold `t` to `[t * t]`:
composing any polynomial-time two-sided solver with `(l, t) ↦ (l, [t * t])` stays in
polynomial time. -/
def H2 : Prop :=
  ∀ g : List ℕ × List ℕ → Bool,
    ComplexityTheory.IsPolyTime g →
    ComplexityTheory.IsPolyTime (fun p : List ℕ × ℕ => g (p.1, [p.2 * p.2]))

theorem main : H1 → H2 → type_of% @PolyTime.isPolyTime_squareRootSum := by
  intro h1 h2
  have heq : Function.uncurry PolyTime.squareRootSum =
      fun p : List ℕ × ℕ => Function.uncurry PolyTime.squareRootSumTwoSided (p.1, [p.2 * p.2]) := by
    funext ⟨l, t⟩
    simp [Function.uncurry, PolyTime.squareRootSum, PolyTime.squareRootSumTwoSided,
      Real.sqrt_mul_self (Nat.cast_nonneg t)]
  rw [heq]
  exact h2 _ h1

end OMA.R_PolyTime_isPolyTime_squareRootSum_R1
