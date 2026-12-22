import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.Spectrum.Maximal.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# An infinite differential equation for the zeta function of a global function field

Source: https://mathoverflow.net/questions/421973 (The Thin Whistler)
Credit: @samuelkahessay

The question asks for a differential equation and allows infinite order.
We give a constant-coefficient equation with no zeroth-order term. Its step
is the common imaginary period of the Euler factors. The half-plane below
allows a Taylor disk containing a full period. The product ranges over
maximal ideals of the integral closure of 𝔽ₚ[X], as in the question.
-/

namespace OMA.S_mo_421973

open Polynomial
open scoped Polynomial

noncomputable def factor {R : Type} [CommRing R] (s : ℂ) (P : MaximalSpectrum R) : ℂ :=
  (1 - (Nat.card (R ⧸ P.asIdeal) : ℂ) ^ (-s))⁻¹

noncomputable def zeta (R : Type) [CommRing R] (s : ℂ) : ℂ :=
  ∏' P : MaximalSpectrum R, factor s P

noncomputable def period (p : ℕ) : ℂ := 2 * Real.pi * Complex.I / Real.log p

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      [Algebra (ZMod p)[X] K] [Algebra (RatFunc (ZMod p)) K]
      [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) K] [FunctionField (ZMod p) K],
      let R := FunctionField.ringOfIntegers (ZMod p) K
      period p ≠ 0 ∧
      (∀ s : ℂ, 3 < s.re → HasProd (factor (R := R) s) (zeta R s) ∧ zeta R s ≠ 0) ∧
      ∀ s : ℂ, 3 + ‖period p‖ < s.re →
        HasSum (fun n : ℕ => (↑(n + 1).factorial : ℂ)⁻¹ * (period p ^ (n + 1) *
          iteratedDeriv (n + 1) (zeta R) s)) 0 := by
  sorry

end OMA.S_mo_421973
