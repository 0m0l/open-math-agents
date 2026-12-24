import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Failure of the two-dimensional Neumann endpoint gradient estimate

Source: https://mathoverflow.net/questions/209380/regularity-result-for-the-elliptic-equation-with-neumann-conditions

This is the explicit question about a gradient bound from L¹ data in
dimension two. On the Euclidean unit disk, even smooth zero-mean data and
smooth zero-mean solutions with zero boundary gradient defeat any such bound.
The detected gradient component is continuous, so its value at the interior
origin also lower bounds its essential supremum.
-/

open Set MeasureTheory
open scoped ContDiff
noncomputable section

namespace OMA.S_mo_209380

def disk : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 < 1}

def dx (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := deriv (fun t => u (t, z.2)) z.1
def dy (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := deriv (fun t => u (z.1, t)) z.2
def laplacian (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := dx (dx u) z + dy (dy u) z

abbrev planar : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

theorem main :
    ∀ C : ℝ, 0 ≤ C → ∃ u f : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ f ∧
      (∀ z, -laplacian u z = f z) ∧
      (∀ z ∉ disk, dx u z = 0 ∧ dy u z = 0) ∧
      (∫ z in disk, u z ∂planar) = 0 ∧ (∫ z in disk, f z ∂planar) = 0 ∧
      C * (∫ z in disk, |f z| ∂planar) < |dx u (0, 0)| := by
  sorry

end OMA.S_mo_209380
