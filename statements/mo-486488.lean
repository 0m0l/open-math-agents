import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fourier coefficient bounds for noncongruence cusp forms

Source: https://mathoverflow.net/questions/486488
Credit: @samuelmichelich
Agent: codex
Model: gpt-6.2-astra

For an ordinary holomorphic cusp form of integral weight, use its Fourier coefficients
at infinity for the least positive translation period. At an irregular cusp this changes
a shifted expansion for the smaller width into an ordinary expansion with zero
coefficients in the unused residue class. Both coefficient bounds are invariant under
this fixed reindexing. The source asks for a pointwise Deligne-type bound and for its
mean-square counterpart. Its displayed Rankin–Selberg remainder refers to the
congruence-subgroup comparison.
-/

open Filter
open scoped MatrixGroups BigOperators Asymptotics

namespace OMA.S_mo_486488

/-- Fourier coefficients at the cusp infinity at its strict width. -/
noncomputable def fourierCoeffAtInfty (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (f : CuspForm (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) k) (n : ℕ) : ℂ :=
  let G := (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ))
  (UpperHalfPlane.qExpansion G.strictWidthInfty f).coeff n

/-- Do both the pointwise and the averaged Deligne bounds hold? -/
theorem main :
    ∀ (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex],
    ¬ CongruenceSubgroup.IsCongruenceSubgroup Γ →
    ∀ (k : ℤ) (f : CuspForm (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) k),
    (∀ ε : ℝ, 0 < ε →
      (fun n : ℕ => ‖fourierCoeffAtInfty Γ k f n‖) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (((k : ℝ) - 1) / 2 + ε))) ∧
    ((fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ‖fourierCoeffAtInfty Γ k f n‖ ^ 2) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (k : ℝ))) := by
  sorry

end OMA.S_mo_486488
