import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Haar measure on a complex Grassmannian in a Plücker chart

Source: https://mathoverflow.net/questions/136801
Credit: @samuelmichelich

On the chart where the first `k × k` Plücker minor is nonzero, a `k`-plane in `ℂ^(k+m)` is
represented by the columns of `[I; Z]`, where `Z` has `m` rows and `k` columns. Its entries are
signed ratios of the corresponding single-row replacement minors to the first minor. The Haar
probability on the Grassmannian is sampled by taking the column span of a standard complex
Gaussian matrix. If the top and bottom blocks of that matrix are `A` and `B`, the chart coordinate
is `B * A⁻¹`. The excluded minor vanishes on a Gaussian null set.

In these coordinates the Haar density, equivalently the normalized Kähler volume density, is
proportional to `det(I + Zᴴ * Z)^(-(k+m))` with respect to complex Lebesgue measure.
By Cauchy–Binet, the determinant is the sum of the squared moduli of the normalized Plücker
coordinates, including the first coordinate `1`.
-/

namespace OMA.S_mo_136801

open MeasureTheory
open scoped BigOperators Matrix

noncomputable section

abbrev ComplexMatrix (rows cols : ℕ) := Matrix (Fin rows) (Fin cols) ℂ

instance (rows cols : ℕ) : MeasurableSpace (ComplexMatrix rows cols) :=
  inferInstanceAs (MeasurableSpace (Fin rows → Fin cols → ℂ))

def matrixVolume (rows cols : ℕ) : Measure (ComplexMatrix rows cols) :=
  Measure.pi fun _ : Fin rows => Measure.pi fun _ : Fin cols => (volume : Measure ℂ)

/-- Squared Frobenius norm. -/
def energy {rows cols : ℕ} (A : ComplexMatrix rows cols) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (A i j)

/-- Coordinate law of the Gaussian column span, on its full-measure standard chart. -/
def haarChart (k m : ℕ) : Measure (ComplexMatrix m k) :=
  let μ := (matrixVolume k k).prod (matrixVolume m k)
  let density := fun p : ComplexMatrix k k × ComplexMatrix m k =>
    ENNReal.ofReal (Real.exp (-(energy p.1 + energy p.2)) / Real.pi ^ (k * (k + m)))
  Measure.map (fun p : ComplexMatrix k k × ComplexMatrix m k => p.2 * p.1⁻¹)
    ((μ.withDensity density).restrict {p | p.1.det ≠ 0})

/-- The squared Plücker norm of the chart's frame `[I; Z]`. -/
def gramDet {k m : ℕ} (Z : ComplexMatrix m k) : ℝ := (1 + Zᴴ * Z).det.re

theorem main : ∀ (k m : ℕ), 0 < k → 0 < m → ∃ c : ℝ, 0 < c ∧
    IsProbabilityMeasure (haarChart k m) ∧
    haarChart k m = (matrixVolume m k).withDensity
      (fun Z => ENNReal.ofReal (c / gramDet Z ^ (k + m))) := by
  sorry

end

end OMA.S_mo_136801

