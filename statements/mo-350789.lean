import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
A direct contour test for all central multiplicities of completed cuspidal modular
L-functions. In classical coordinates the centre is k/2, corresponding
to 1/2 after translation by (k-1)/2. The completion factor is a
unit near this positive centre, so it does not change multiplicities. The test only evaluates the original
cusp form on the positive imaginary axis, and universal kernels. No rank,
elliptic curve, functional-equation sign or vanishing hypothesis enters.
For a multiple zero use r = 2. Exact order r requires in addition that
the integral with index r be nonzero. This is an analytic criterion,
not a claim that exact equality follows from numerical quadrature.
-/
namespace OMA.S_mo_350789
open UpperHalfPlane Complex
open scoped Real

noncomputable def moment (g : ℍ → ℂ) (c : ℂ) (R : ℝ) (n : ℕ) : ℂ :=
  ∮ z in C(c, R), (1 / (z - c) ^ (n + 1)) •
    (mellin (fun t ↦ g (ofComplex (Complex.I * t))) z)

theorem main :
    ∀ {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
      {k : ℤ} (hk : 0 < k) {F : Type*} [FunLike F ℍ ℂ]
      [CuspFormClass F Γ k] (f : F) (R : ℝ), 0 < R → ∀ r : ℕ,
      ((∀ n < r, iteratedDeriv n (ModularForm.Λ hk f) (k / 2) = 0) ↔
        (∀ n < r, moment f (k / 2) R n = 0)) := by
  sorry

end OMA.S_mo_350789
