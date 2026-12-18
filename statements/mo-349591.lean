import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A logarithmic metric pole obstructs the classical Dolbeault Laplacian

Source: https://mathoverflow.net/questions/349591

We address the question about classical ellipticity. On the trivial
holomorphic line over the complex plane, take the Hermitian metric with
squared length of the standard frame equal to the inverse of the squared
modulus. Its formal Dolbeault Laplacian in degree zero, on the complement of
the pole, sends the smooth section given by complex conjugation to the
reciprocal coordinate. Thus this operator has no smooth differential
extension across the pole. The statement includes the weighted adjoint
identity on compactly supported test sections off the pole.
-/

namespace OMA.S_mo_349591

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate

abbrev regular : Set ℂ := {z | z ≠ 0}

/-- The real coefficient of the frame metric off its pole. The value used by
the totalized real reciprocal at zero is irrelevant to the local operator. -/
noncomputable def weight (z : ℂ) : ℝ := (Complex.normSq z)⁻¹

noncomputable def dz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) / 2

/-- Coefficient in the standard antiholomorphic covector frame. -/
noncomputable def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) / 2

/-- Formal adjoint in the weighted pairing, with the antiholomorphic
covector frame of length one. -/
noncomputable def weightedAdjoint (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  -dz (fun x => (weight x : ℂ) * g x) z / (weight z : ℂ)

noncomputable def weightedLaplace (f : ℂ → ℂ) : ℂ → ℂ :=
  weightedAdjoint (dbar f)

def IsTest (f : ℂ → ℂ) : Prop :=
  ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ 0 ∉ tsupport f

theorem main :
    (∀ z ∈ regular, 0 < weight z) ∧ ContDiffOn ℝ ⊤ weight regular ∧
    (∀ f g : ℂ → ℂ, IsTest f → IsTest g →
      (∫ z : ℂ, (weight z : ℂ) * dbar f z * conj (g z)) =
        ∫ z : ℂ, (weight z : ℂ) * f z * conj (weightedAdjoint g z)) ∧
    (∀ f : ℂ → ℂ, ∀ z ∈ regular, DifferentiableAt ℝ (dbar f) z →
      weightedLaplace f z = -dz (dbar f) z + z⁻¹ * dbar f z) ∧
    ContDiff ℝ ⊤ (conj : ℂ → ℂ) ∧
    (∀ z ∈ regular, weightedLaplace conj z = z⁻¹) ∧
    ¬ ∃ F : ℂ → ℂ, ContinuousAt F 0 ∧
        (∀ᶠ z in 𝓝[≠] (0 : ℂ), F z = weightedLaplace conj z) := by
  sorry

end OMA.S_mo_349591
