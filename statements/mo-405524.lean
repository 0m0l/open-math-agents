import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Basic

/-!
# Generation by squares in biquadratic crossed-product presentations

Source: https://mathoverflow.net/questions/405524
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

We state the concrete transfer question for biquadratic maximal subfields,
in its unconditional form. A choice of implementing units gives the usual
crossed-product basis over the maximal subfield. Their squares encode
the powers in the question, since the nonidentity Galois elements have order two.
-/

namespace OMA.S_mo_405524

abbrev RationalFunctionField3 := FractionRing (MvPolynomial (Fin 3) ℂ)

/-- A biquadratic extension is Galois of degree four and of Galois exponent two. -/
def IsBiquadratic (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  IsGalois K L ∧ Module.finrank K L = 4 ∧
    ∀ σ : L ≃ₐ[K] L, σ * σ = 1

/-- The implementing units have squares in the embedded field that generate it over ℂ. -/
def HasGeneratingSquares {K L D : Type} [Field K] [Field L] [DivisionRing D]
    [Algebra K L] [Algebra K D] [Algebra ℂ L] (ι : L →ₐ[K] D) : Prop :=
  ∃ (u : (L ≃ₐ[K] L) → Dˣ) (b : (L ≃ₐ[K] L) → L),
    u 1 = 1 ∧
    (∀ σ x, (u σ : D) * ι x = ι (σ x) * (u σ : D)) ∧
    (∀ σ, (u σ : D) ^ 2 = ι (b σ)) ∧
    IntermediateField.adjoin ℂ (Set.range b) = ⊤

theorem main :
    ∀ (K L L₀ D : Type) [Field K] [Field L] [Field L₀] [DivisionRing D]
      [Algebra ℂ K] [Algebra RationalFunctionField3 K]
      [IsScalarTower ℂ RationalFunctionField3 K]
      [FiniteDimensional RationalFunctionField3 K]
      [Algebra K L] [Algebra K L₀] [Algebra K D] [Algebra ℂ L] [Algebra ℂ L₀]
      [IsScalarTower ℂ K L] [IsScalarTower ℂ K L₀]
      (ι : L →ₐ[K] D) (ι₀ : L₀ →ₐ[K] D),
      Module.finrank K D = 16 →
      (∀ x : D, (∀ y : D, x * y = y * x) → ∃ k : K, algebraMap K D k = x) →
      IsBiquadratic K L → IsBiquadratic K L₀ →
      HasGeneratingSquares ι → HasGeneratingSquares ι₀ := by
  sorry

end OMA.S_mo_405524
