import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bounded orthonormal eigenspinors for a gauge-covariant Dirac operator

Source: https://mathoverflow.net/questions/425721
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

This gives a concrete existence formulation of the two spectral questions
for the defining representation of SU(2). The connection coefficients are
smooth, integrable, traceless skew-Hermitian matrices. Clifford multiplication
acts on the four-dimensional spinor factor and the connection on the
two-dimensional gauge factor. The span is taken in Lebesgue L2, and the
basis contains a bounded member.
-/

namespace OMA.S_mo_425721

open MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise

abbrev Base := EuclideanSpace ℝ (Fin 4)
abbrev Spinors := EuclideanSpace ℂ (Fin 4 × Fin 2)
abbrev SpinMatrix := Matrix (Fin 4) (Fin 4) ℂ
abbrev GaugeMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- Apply the covariant Dirac operator in the standard Euclidean frame. -/
noncomputable def dirac (γ : Fin 4 → SpinMatrix) (A : Fin 4 → Base → GaugeMatrix)
    (ψ : Base → Spinors) (x : Base) : Spinors :=
  WithLp.toLp 2 fun ij =>
    ∑ k : Fin 4, ∑ l : Fin 4, γ k ij.1 l *
      ((fderiv ℝ ψ x (EuclideanSpace.single k 1)) (l, ij.2) +
        ∑ m : Fin 2, A k x ij.2 m * ψ x (l, m))

/-- The nonzero curvature condition excludes connections gauge equivalent to the trivial one. -/
def HasCurvature (A : Fin 4 → Base → GaugeMatrix) : Prop :=
  ∃ (i j : Fin 4) (x : Base),
    fderiv ℝ (A j) x (EuclideanSpace.single i 1) -
      fderiv ℝ (A i) x (EuclideanSpace.single j 1) +
      A i x * A j x - A j x * A i x ≠ 0

theorem main :
    ∀ (γ : Fin 4 → SpinMatrix),
      (∀ i, (γ i).conjTranspose = -γ i) →
      (∀ i, γ i * γ i = -1) →
      (∀ i j, i ≠ j → γ i * γ j + γ j * γ i = 0) →
      ∃ (A : Fin 4 → Base → GaugeMatrix),
        (∀ i x, (A i x).conjTranspose = -A i x ∧ (A i x).trace = 0) ∧
        (∀ i, ContDiff ℝ ⊤ (A i) ∧ ∀ j k, Integrable (fun x => A i x j k) volume) ∧
        HasCurvature A ∧
        ∃ (ψ : ℕ → Base → Spinors) (eigenvalue : ℕ → ℝ)
          (hLp : ∀ n, MemLp (ψ n) 2 volume),
          (∃ (n : ℕ) (C : ℝ), ∀ x, ‖ψ n x‖ ≤ C) ∧
          (∀ n, ContDiff ℝ ⊤ (ψ n) ∧
            ∀ x, dirac γ A (ψ n) x = (eigenvalue n : ℂ) • ψ n x) ∧
          Orthonormal ℂ (fun n => (hLp n).toLp (ψ n)) ∧
          Dense (↑(Submodule.span ℂ (Set.range fun n => (hLp n).toLp (ψ n))) :
            Set (Lp Spinors 2 (volume : Measure Base))) := by
  sorry

end OMA.S_mo_425721
