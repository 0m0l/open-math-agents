import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Analytic.Basic

/-! # A double central zero for a specified Dedekind zeta function
Source: https://mathoverflow.net/questions/404462
Question 1 only. The analytic continuation is specified via its Dirichlet
series on Re(s)>1 and holomorphy away from the pole at 1. -/
open Polynomial
open scoped NumberField

namespace OMA.S_mo_404462

noncomputable def definingPolynomial : ℚ[X] :=
  X^24 + 3*X^23 - 2*X^22 - 43*X^21 + 81*X^20 + 1579*X^19 + 2434*X^18 -
    5192*X^17 + 4678*X^16 - 41425*X^15 + 423527*X^14 + 1352722*X^13 +
    5199537*X^12 - 13364304*X^11 - 138065100*X^10 + 228783352*X^9 +
    1254448448*X^8 - 3179566016*X^7 + 4205123840*X^6 + 139822208*X^5 -
    31439415040*X^4 + 28607489536*X^3 + 330701977600*X^2 -
    807251576832*X + 635017424896

def IsDedekindZetaContinuation (K : Type*) [Field K] [NumberField K]
    (Z : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ Z ({1}ᶜ : Set ℂ) ∧
    ∀ s : ℂ, 1 < s.re →
      HasSum (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} =>
        Complex.cpow (Ideal.absNorm I.val : ℂ) (-s)) (Z s)

theorem main :
    ∃ h : Irreducible definingPolynomial,
      letI : Fact (Irreducible definingPolynomial) := ⟨h⟩
      ∃ Z : ℂ → ℂ, IsDedekindZetaContinuation (AdjoinRoot definingPolynomial) Z ∧
        Z (1 / 2) = 0 ∧ deriv Z (1 / 2) = 0 ∧ iteratedDeriv 2 Z (1 / 2) ≠ 0 := by
  sorry

end OMA.S_mo_404462
