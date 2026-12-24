import Mathlib

/-!
# Do three uniform points in a centrally symmetric convex body of dimension at least 5 always admit a zero-sum coupling?

Source: https://zenodo.org/records/25053084 (open problem 10.4)
Problem: https://lefttosolve.com/p/finance-symmetric-body-three-copies
Credit: @nlhoahiep

Question, as the source states it: "Prove or disprove: for every d≥5 and every compact convex
K⊂ℝ^d with nonempty interior and K=−K, there are random vectors X₁,X₂,X₃ on one probability space,
each uniformly distributed on K, with X₁+X₂+X₃=0 almost surely."

Conventions:
* `ℝ^d` is `EuclideanSpace ℝ (Fin d)` with its Lebesgue measure `volume`; the uniform distribution
  on `K` is `(volume K)⁻¹ • volume.restrict K`.
* Random vectors `X₁, X₂, X₃` on one probability space are the same as a joint law: a probability
  measure `μ` on `Fin 3 → ℝ^d` (take `Ω = Fin 3 → ℝ^d` and `X_i` the coordinates; conversely take
  the law of `(X₁, X₂, X₃)`). Each is uniform on `K`: the image of `μ` under each coordinate is the
  uniform distribution. `X₁ + X₂ + X₃ = 0` almost surely: `μ`-a.e.
* `K = -K`: `x ∈ K ↔ -x ∈ K`.

`main` states the positive answer. A symmetric convex body in some dimension `d ≥ 5` with no such
coupling disproves it.
-/

namespace OMA.S_finance_symmetric_body_three_copies

open MeasureTheory

/-- The uniform probability measure on `K`. -/
noncomputable def uniformOn {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume K)⁻¹ • volume.restrict K

/-- `K` is a convex body: compact, convex, with nonempty interior. -/
def IsConvexBody {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- Three uniform points in a centrally symmetric convex body of dimension `d ≥ 5` admit a
coupling with zero sum. -/
theorem main :
    ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))), 5 ≤ d → IsConvexBody K →
      (∀ x, x ∈ K ↔ -x ∈ K) →
      ∃ μ : Measure (Fin 3 → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧
        (∀ i, μ.map (fun x => x i) = uniformOn K) ∧ ∀ᵐ x ∂μ, ∑ i, x i = 0 := by
  sorry

end OMA.S_finance_symmetric_body_three_copies
