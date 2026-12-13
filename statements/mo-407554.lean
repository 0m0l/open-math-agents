import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The inverse-square trace for a real Gaussian matrix

Source: https://mathoverflow.net/questions/407554

We answer the expectation explicitly asked for by the author in the
comments. We use (n+1) rows and columns and a positive entry variance
(v), covering in particular a positive constant divided by (n+1).
The iterated Lebesgue integral uses the product of the one-dimensional
Gaussian densities, isolating the first diagonal entry. The integrand
is the squared Frobenius norm of ((I-W)^{-1}), which equals the trace
in the question. In every positive dimension the expected normalized
trace is infinite.
-/

open MeasureTheory
open scoped Matrix NNReal ENNReal

namespace OMA.S_mo_407554

abbrev Idx (n : ℕ) := Unit ⊕ Fin n
abbrev Rest (n : ℕ) :=
  (Unit → Fin n → ℝ) × (Fin n → Unit → ℝ) × (Fin n → Fin n → ℝ)

def corner {n : ℕ} (p : Rest n) : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.of p.2.2

def upper {n : ℕ} (p : Rest n) : Matrix Unit (Fin n) ℝ := Matrix.of p.1

def lower {n : ℕ} (p : Rest n) : Matrix (Fin n) Unit ℝ := Matrix.of p.2.1

def gaussianMatrix {n : ℕ} (p : Rest n) (t : ℝ) : Matrix (Idx n) (Idx n) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => t) (upper p) (lower p) (Matrix.of p.2.2)

noncomputable def density {n : ℕ} (v : ℝ≥0) (W : Matrix (Idx n) (Idx n) ℝ) : ℝ :=
  ∏ i, ∏ j, ProbabilityTheory.gaussianPDFReal 0 v (W i j)

noncomputable def normalizedTrace {n : ℕ} (W : Matrix (Idx n) (Idx n) ℝ) : ℝ :=
  let A := (1 - W)⁻¹
  (Aᵀ * A).trace / (n + 1 : ℝ)

theorem main : ∀ (n : ℕ) (v : ℝ≥0), v ≠ 0 →
    (∫⁻ p : Rest n, ∫⁻ t : ℝ,
      ENNReal.ofReal (normalizedTrace (gaussianMatrix p t) *
        density v (gaussianMatrix p t))) = ⊤ := by
  sorry

end OMA.S_mo_407554
