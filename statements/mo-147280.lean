import Mathlib

/-!
# Packing and covering symmetric matrices in spectral norm

Source: https://mathoverflow.net/questions/147280
Credit: @i-qedaudit

The additive Haar measure below gives the independent-entry unit cube volume one.
The upper bound applies both to the metric packing number and to finite families
separated by at least the given distance. The lower bound permits external centers.
-/

open scoped Matrix.Norms.L2Operator MatrixOrder NNReal ENNReal
open MeasureTheory Metric Set

namespace OMA.S_mo_147280

/-- Self-adjoint real matrices are precisely the symmetric matrices. The scoped
matrix norm is the operator norm on Euclidean space. -/
abbrev SymmetricMatrices (d : ℕ) :=
  ↥(selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))

/-- The Loewner interval between the scalar matrices aI and bI. -/
def matrixInterval (d : ℕ) (a b : ℝ) : Set (SymmetricMatrices d) :=
  {A | algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) a ≤ A.val ∧
       A.val ≤ algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) b}

theorem main : ∀ (d : ℕ) (a b : ℝ), a ≤ b → ∀ (ε : ℝ≥0), 0 < ε →
    letI : MeasurableSpace (SymmetricMatrices d) := borel _
    let Θ := matrixInterval d a b
    let m := (d + 1).choose 2
    let R := (b - a) / 2
    (∃ μ : Measure (SymmetricMatrices d), μ.IsAddHaarMeasure ∧
      μ {A : SymmetricMatrices d | ∀ i j, A.val i j ∈ Set.Icc (0 : ℝ) 1} = 1 ∧
      (∀ (A : SymmetricMatrices d) (r : ℝ), 0 ≤ r →
        μ (closedBall A r) = ENNReal.ofReal (r ^ m) * μ (closedBall 0 1)) ∧
      μ Θ = ENNReal.ofReal (R ^ m) * μ (closedBall 0 1)) ∧
    (⌈(R / (ε : ℝ)) ^ m⌉₊ : ℕ∞) ≤ externalCoveringNumber ε Θ ∧
    externalCoveringNumber ε Θ ≤ coveringNumber ε Θ ∧
    coveringNumber ε Θ ≤ packingNumber ε Θ ∧
    packingNumber ε Θ ≤ (⌊(1 + (b - a) / (ε : ℝ)) ^ m⌋₊ : ℕ∞) ∧
    ∀ S : Finset (SymmetricMatrices d), (S : Set _) ⊆ Θ →
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → (ε : ℝ) ≤ dist A B) →
      S.card ≤ ⌊(1 + (b - a) / (ε : ℝ)) ^ m⌋₊ := by
  sorry

end OMA.S_mo_147280
