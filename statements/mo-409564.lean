import Mathlib

/-!
# A rank-one obstruction for the entrywise Gram square

Source: https://mathoverflow.net/questions/409564
Credit: @romechenko

In the isotropic case, R denotes the entrywise square of Q.
For n = 2d, its quadratic forms in the first coordinate and the
normalized all-ones direction converge to one and three. The
quadratic form of Q converges to one in both directions. Consequently
a fixed linear combination of Q and the identity has an operator-norm
error bounded away from zero with probability tending to one.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace OMA.S_mo_409564

local instance matrixMeasurable (ι κ : Type*) : MeasurableSpace (Matrix ι κ ℝ) :=
  inferInstanceAs (MeasurableSpace (ι → κ → ℝ))

abbrev Rows (d : ℕ) := Fin (2 * d)
abbrev Samples (d : ℕ) := Matrix (Rows d) (Fin d) ℝ

noncomputable def sampleLaw (d : ℕ) : Measure (Samples d) :=
  Measure.pi fun _ : Rows d => Measure.pi fun _ : Fin d => gaussianReal 0 1

noncomputable def gram {d : ℕ} (X : Samples d) : Matrix (Rows d) (Rows d) ℝ :=
  (d : ℝ)⁻¹ • (X * X.transpose)

noncomputable def entrywiseSquare {d : ℕ} (X : Samples d) : Matrix (Rows d) (Rows d) ℝ :=
  fun i j => (gram X i j) ^ 2

noncomputable def quadratic {d : ℕ} (A : Matrix (Rows d) (Rows d) ℝ)
    (v : Rows d → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * A i j * v j

def first (d : ℕ) : Rows d → ℝ :=
  fun i => if i.val = 0 then 1 else 0

noncomputable def uniform (d : ℕ) : Rows d → ℝ :=
  fun _ => (Real.sqrt (2 * (d : ℝ)))⁻¹

def ConvergesInProbability (f : ∀ d, Samples d → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun d : ℕ => ((sampleLaw d) {X | ε < |f d X - L|}).toReal) atTop (𝓝 0)

theorem main :
    ConvergesInProbability (fun d X => quadratic (gram X) (first d)) 1 ∧
    ConvergesInProbability (fun d X => quadratic (gram X) (uniform d)) 1 ∧
    ConvergesInProbability (fun d X => quadratic (entrywiseSquare X) (first d)) 1 ∧
    ConvergesInProbability (fun d X => quadratic (entrywiseSquare X) (uniform d)) 3 ∧
    (∀ a b : ℝ,
      Tendsto (fun d : ℕ => ((sampleLaw d) {X |
        ∃ v : Rows d → ℝ, (∑ i, (v i) ^ 2) = 1 ∧
          (1 / 2 : ℝ) < |quadratic (entrywiseSquare X -
            (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) v|}).toReal)
        atTop (𝓝 1)) := by
  sorry

end OMA.S_mo_409564
