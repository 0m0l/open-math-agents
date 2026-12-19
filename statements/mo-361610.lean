import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open scoped BigOperators

namespace OMA.S_mo_361610

section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

abbrev Tensor (I J K : Type*) := I → J → K → ℝ

def firstGram (T : Tensor I J K) (i i' : I) : ℝ :=
  ∑ p : J × K, T i p.1 p.2 * T i' p.1 p.2

def secondGram (T : Tensor I J K) (j j' : J) : ℝ :=
  ∑ i, ∑ k, T i j k * T i j' k

def thirdGram (T : Tensor I J K) (k k' : K) : ℝ :=
  ∑ i, ∑ j, T i j k * T i j k'

/-- All three mode Gram matrices are diagonal. -/
def AllOrthogonal (T : Tensor I J K) : Prop :=
  (∀ i i', i ≠ i' → firstGram T i i' = 0) ∧
  (∀ j j', j ≠ j' → secondGram T j j' = 0) ∧
  (∀ k k', k ≠ k' → thirdGram T k k' = 0)

/-- The nonzero first-mode slices form an orthonormal frame. -/
def SliceFrame (U : Tensor I J K) : Prop :=
  (∀ i i', i ≠ i' → firstGram U i i' = 0) ∧
  (∀ i, firstGram U i i = 0 ∨ firstGram U i i = 1)

/-- For a fixed frame, the coefficients are determined by the frame, and the
weight conditions consist of linear equalities and nonnegativity constraints. -/
def WeightCone (U : Tensor I J K) (w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧
  (∀ i, firstGram U i i = 0 → w i = 0) ∧
  (∀ j j', j ≠ j' → (∑ i, w i * (∑ k, U i j k * U i j' k)) = 0) ∧
  (∀ k k', k ≠ k' → (∑ i, w i * (∑ j, U i j k * U i j k')) = 0)

noncomputable def fromFrame (U : Tensor I J K) (w : I → ℝ) : Tensor I J K :=
  fun i j k => Real.sqrt (w i) * U i j k

end

/-- A parameterization addressing MathOverflow 361610 for real three-tensors
of arbitrary finite mode sizes. Choose an orthonormal frame for one mode,
allowing zero slices, then choose squared scales in its nonnegative linear
weight cone. Scaling the slices produces exactly all-orthogonal tensors.
Each weight is the squared norm of the corresponding output slice. -/
theorem main :
    ∀ {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] (T : Tensor I J K),
    (AllOrthogonal T ↔
      ∃ (U : Tensor I J K) (w : I → ℝ),
        SliceFrame U ∧ WeightCone U w ∧ fromFrame U w = T) ∧
    (∀ (U : Tensor I J K) (w : I → ℝ),
      SliceFrame U → WeightCone U w → fromFrame U w = T →
      ∀ i, w i = firstGram T i i) := by
  sorry

end OMA.S_mo_361610
