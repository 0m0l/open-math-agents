import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Variance of the length of a random sum of unit vectors

Source: https://mathoverflow.net/questions/122056
Credit: @gjervis-max

The author clarifies that the set is arbitrary and has centroid zero.
A random tuple is uniform among ordered tuples, with repetition allowed.
For the asymptotic question let the dimension grow with the tuple length,
and assume the set cardinalities are exponential in the dimension and
asymptotically larger than the tuple lengths.
-/

namespace OMA.S_mo_122056

open Filter
open scoped BigOperators Topology

/-- Uniform expectation on a finite space. -/
noncomputable def expectation {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / (Fintype.card ι : ℝ)

/-- The endpoint distance for one ordered tuple of vectors from the set. -/
noncomputable def sumLength {d m : ℕ} {A : Finset (EuclideanSpace ℝ (Fin d))}
    (tuple : Fin m → ↥A) : ℝ :=
  ‖∑ i, (tuple i : EuclideanSpace ℝ (Fin d))‖

/-- Variance of the length under uniform sampling of a tuple. -/
noncomputable def lengthVariance {d : ℕ} (m : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  let X : (Fin m → ↥A) → ℝ := sumLength
  let mean := expectation X
  expectation fun tuple => (X tuple - mean) ^ 2

theorem main :
    ∀ (d : ℕ → ℕ) (A : (m : ℕ) → Finset (EuclideanSpace ℝ (Fin (d m)))),
      Tendsto d atTop atTop →
      (∀ᶠ m in atTop, (∀ v ∈ A m, ‖v‖ = 1) ∧ ∑ v ∈ A m, v = 0) →
      (∃ c C : ℝ, 1 < c ∧ c ≤ C ∧
        ∀ᶠ m in atTop, c ^ (d m) ≤ ((A m).card : ℝ) ∧ ((A m).card : ℝ) ≤ C ^ (d m)) →
      Tendsto (fun m : ℕ => (m : ℝ) / ((A m).card : ℝ)) atTop (𝓝 0) →
      Tendsto (fun m => lengthVariance m (A m) / Real.sqrt (m : ℝ)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_122056
