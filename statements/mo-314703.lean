import Mathlib

/-!
# Uniform boundedness of the relative discriminant defect

Source: https://mathoverflow.net/questions/314703
Credit: @romechenko

The cyclotomic subfield is interpreted in the sense of the source's
degree formula, as the maximal abelian subextension over the rationals.
For a nonintegral generator, use a locally primitive minimal equation.
Dividing the discriminant ideal by the appropriate power of the
coefficient ideal makes this normalization independent of scaling.
For an integral generator its monic minimal polynomial already has
coefficient ideal one.
-/

open NumberField Polynomial
open scoped nonZeroDivisors

namespace OMA.S_mo_314703

def IsAbelian (F : Type*) [Field F] [CharZero F] : Prop :=
  IsGalois ℚ F ∧ ∀ x y : F ≃ₐ[ℚ] F, x * y = y * x

noncomputable def content {F : Type*} [Field F] [NumberField F]
    (f : F[X]) : FractionalIdeal (𝓞 F)⁰ F :=
  ∑ i ∈ f.support, FractionalIdeal.spanSingleton (𝓞 F)⁰ (f.coeff i)

noncomputable def primitiveDiscrNorm {F : Type*} [Field F] [NumberField F] (f : F[X]) : ℚ :=
  FractionalIdeal.absNorm
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ f.discr / content f ^ (2 * f.natDegree - 2))

noncomputable def relativeDefect {K : Type*} [Field K] [NumberField K]
    (α : K) (F : IntermediateField ℚ K) : ℝ :=
  let d := Module.finrank ℚ K
  let e := Module.finrank F K
  (e : ℝ) / Real.rpow (primitiveDiscrNorm (minpoly F α) : ℝ) ((d : ℝ)⁻¹)

theorem main :
    ∃ B : ℝ, 0 < B ∧
      ∀ (K : Type) [Field K] [NumberField K] (α : K), α ≠ 0 →
        IntermediateField.adjoin ℚ ({α} : Set K) = ⊤ →
        ∀ F : IntermediateField ℚ K, IsAbelian F →
          (∀ E : IntermediateField ℚ K, IsAbelian E → E ≤ F) →
          relativeDefect α F ≤ B := by
  sorry

end OMA.S_mo_314703
