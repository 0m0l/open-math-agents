import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Quadratic zeros of extremal quaternionic theta cusp forms

Source: https://mathoverflow.net/questions/296636
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The numerical pattern in the question is formulated for the Fricke −1
cuspidal part of the span of normalized left-ideal theta series. The
extremal condition is maximal order of vanishing of the Fourier expansion
at infinity among nonzero members of that space.
-/

open scoped Quaternion TensorProduct

namespace OMA.S_mo_296636

abbrev Quat (a b : ℚ) := ℍ[ℚ,a,b]

/-- The reduced norm of a quaternion in the symbol algebra (a,b). -/
def reducedNorm {a b : ℚ} (x : Quat a b) : ℚ :=
  x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2

/-- Local splitting at the finite prime q. -/
def SplitAt (a b : ℚ) (q : ℕ) [Fact q.Prime] : Prop :=
  Nonempty ((ℚ_[q] ⊗[ℚ] Quat a b) ≃ₐ[ℚ_[q]] Matrix (Fin 2) (Fin 2) ℚ_[q])

/-- An order is a full integral lattice subring. -/
def IsOrder {a b : ℚ} (O : Subring (Quat a b)) : Prop :=
  Module.Finite ℤ O ∧ Submodule.span ℚ (O : Set (Quat a b)) = ⊤

/-- An integral left ideal of O, with the positive generator of its norm ideal. -/
structure LeftIdeal {a b : ℚ} (O : Subring (Quat a b)) where
  lattice : AddSubgroup (Quat a b)
  integral : (lattice : Set (Quat a b)) ⊆ (O : Set (Quat a b))
  full : Submodule.span ℚ (lattice : Set (Quat a b)) = ⊤
  stable : ∀ x ∈ O, ∀ y ∈ lattice, x * y ∈ lattice
  normGenerator : ℚ
  normGenerator_pos : 0 < normGenerator
  generates : ∀ t : ℚ,
    t ∈ AddSubgroup.closure (Set.range fun x : lattice => reducedNorm x.val) ↔
      ∃ z : ℤ, t = (z : ℚ) * normGenerator

/-- The Fourier expansion of the normalized theta series of I. -/
noncomputable def theta {a b : ℚ} {O : Subring (Quat a b)} (I : LeftIdeal O) :
    PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    (Nat.card {x : I.lattice // reducedNorm x.val = (n : ℚ) * I.normGenerator} : ℂ)

/-- The subspace spanned by the normalized left-ideal theta series. -/
noncomputable def thetaSpace {a b : ℚ} (O : Subring (Quat a b)) :
    Submodule ℂ (PowerSeries ℂ) :=
  Submodule.span ℂ (Set.range (theta (O := O)))

/-- Evaluation of the Fourier expansion at an upper-half-plane argument. -/
noncomputable def evaluate (f : PowerSeries ℂ) (τ : ℂ) : ℂ :=
  ∑' n : ℕ, PowerSeries.coeff n f * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n

/-- The two cusp conditions for a prime-level theta combination in the Fricke −1 space. -/
def IsFrickeCusp (p : ℕ) (f : PowerSeries ℂ) : Prop :=
  PowerSeries.constantCoeff f = 0 ∧
    ∀ τ : ℂ, 0 < τ.im →
      evaluate f (-1 / ((p : ℂ) * τ)) = -((p : ℂ) * τ ^ 2) * evaluate f τ

/-- A nonzero cuspidal theta combination with maximal vanishing at infinity has CM zeros. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (a b : ℚ), a < 0 → b < 0 →
      (∀ (q : ℕ) [Fact q.Prime], SplitAt a b q ↔ q ≠ p) →
      ∀ O : Subring (Quat a b), IsOrder O →
      (∀ O' : Subring (Quat a b), IsOrder O' → O ≤ O' → O' = O) →
      ∀ f ∈ thetaSpace O, f ≠ 0 → IsFrickeCusp p f →
      (∀ g ∈ thetaSpace O, g ≠ 0 → IsFrickeCusp p g → g.order ≤ f.order) →
      ∀ τ : ℂ, 0 < τ.im → evaluate f τ = 0 →
        ∃ A B C : ℤ, A ≠ 0 ∧ (A : ℂ) * τ ^ 2 + (B : ℂ) * τ + (C : ℂ) = 0 := by
  sorry

end OMA.S_mo_296636
