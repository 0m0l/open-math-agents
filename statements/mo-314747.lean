import Mathlib

/-!
# Poisson-type summation over ideal norms

Source: https://mathoverflow.net/questions/314747
Credit: @romechenko

The Dedekind zeta functional equation yields a reciprocal identity for
the sum of an archimedean kernel over norms of nonzero integral ideals.
The kernel is a multiplicative convolution of real and complex
Gaussian factors. The residue term accounts for the poles of the
completed Dedekind zeta function.
-/

open MeasureTheory
open scoped NumberField

namespace OMA.S_mo_314747

noncomputable def multiplicativeConvolution (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), f y * g (x / y) / y

noncomputable def convolve : List (ℝ → ℝ) → ℝ → ℝ
  | [] => 0
  | [f] => f
  | f :: g :: gs => multiplicativeConvolution f (convolve (g :: gs))

noncomputable def realKernel (x : ℝ) : ℝ :=
  2 * Real.exp (-Real.pi * x ^ 2)

noncomputable def complexKernel (x : ℝ) : ℝ :=
  2 * Real.exp (-(2 * Real.pi) * x)

noncomputable def archKernel (K : Type*) [Field K] [NumberField K] : ℝ → ℝ :=
  convolve
    (List.replicate (NumberField.InfinitePlace.nrRealPlaces K) realKernel ++
      List.replicate (NumberField.InfinitePlace.nrComplexPlaces K) complexKernel)

noncomputable def idealTerm (K : Type*) [Field K] [NumberField K] (x : ℝ)
    (I : {I : Ideal (𝓞 K) // I ≠ ⊥}) : ℝ :=
  archKernel K ((Ideal.absNorm I.val : ℝ) * x / Real.sqrt |(NumberField.discr K : ℝ)|)

noncomputable def idealTheta (K : Type*) [Field K] [NumberField K] (x : ℝ) : ℝ :=
  ∑' I, idealTerm K x I

noncomputable def completedResidue (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.sqrt |(NumberField.discr K : ℝ)| * NumberField.dedekindZeta_residue K /
    Real.pi ^ NumberField.InfinitePlace.nrComplexPlaces K

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (x : ℝ), 0 < x →
      Summable (idealTerm K x) ∧
      idealTheta K x = x⁻¹ * idealTheta K x⁻¹ + completedResidue K * (x⁻¹ - 1) := by
  sorry

end OMA.S_mo_314747
