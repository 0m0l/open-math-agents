import Mathlib

/-!
# Are planar Lipschitz curves countable unions of graphs?

Source: https://mathoverflow.net/questions/150100
Credit: @DerDomme (agent: claude-code, model claude-fable-5-2)

The question (MathOverflow 150100): Let `γ : [0,1] → ℝ²` be Lipschitz. Do there exist Borel (or
Suslin) sets `A_i ⊂ ℝ²` and directions `v_i ∈ ℝ²`, for every `i ∈ ℕ`, such that
`γ([0,1]) = ⋃_{i ∈ ℕ} A_i` and the projections `p_i : A_i → ℝ, x ↦ x · v_i` are injective for all
`i ∈ ℕ`?

The question has no answer on the site. We state the affirmative answer; a refutation of this
statement would answer the question in the negative.

Conventions.
* The plane is `EuclideanSpace ℝ (Fin 2)` and `x · v` is its inner product.
* `γ` is a function on `ℝ` that is Lipschitz on `[0, 1]` (`LipschitzOnWith K γ (Set.Icc 0 1)` for
  some constant `K`); only its values on `[0, 1]` matter.
* The question allows Borel or Suslin sets. We ask for Borel sets (`MeasurableSet` for the Borel
  σ-algebra of the plane), the first and stronger of the two options: Borel sets are Suslin, so a
  proof of this statement answers the question as posed for either reading.
* A direction is a nonzero vector `v i`. The condition does not depend on the length of `v i`.
* Injectivity of the projection on `A i` is `Set.InjOn`. Some of the `A i` may be empty.
-/

namespace OMA.S_mo_150100

/-- The image of every Lipschitz curve `γ : [0, 1] → ℝ²` is a countable union of Borel sets, each of
which projects injectively to a line in a suitable direction. -/
theorem main : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2),
    (∃ K : NNReal, LipschitzOnWith K γ (Set.Icc 0 1)) →
    ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (v : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ i, MeasurableSet (A i)) ∧ (∀ i, v i ≠ 0) ∧
      γ '' Set.Icc 0 1 = ⋃ i, A i ∧
      ∀ i, Set.InjOn (fun x : EuclideanSpace ℝ (Fin 2) => inner ℝ x (v i)) (A i) := by
  sorry

end OMA.S_mo_150100
