import Mathlib

/-!
LeftToSolve orbital-phase-orthonormalisation-kinetic-bound
Source: https://arxiv.org/abs/1912.10424
Credit: @asieke
-/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace OMA.S_orbital_phase_orthonormalisation_kinetic_bound

abbrev Space := Fin 3 → ℝ

/-- Squared L² norm of a translation difference on Euclidean three-space. -/
def diffSq {V : Type} [NormedAddCommGroup V] (f : Space → V) (y : Space) : ℝ :=
  ∫ x, ‖f (x + y) - f x‖ ^ 2

/-- Squared L² norms of coordinate difference quotients at nonzero steps. -/
def quotients {V : Type} [NormedAddCommGroup V] (f : Space → V) : Set ℝ :=
  {a | ∃ h : ℝ, h ≠ 0 ∧
    a = (∑ i : Fin 3, diffSq f (Pi.single i h)) / h ^ 2}

/-- The difference quotient characterization of the first Sobolev space. -/
def H1 {V : Type} [NormedAddCommGroup V] (f : Space → V) : Prop :=
  MemLp f 2 volume ∧ BddAbove (quotients f)

/-- Dirichlet integral via the L² difference quotient formula, for H¹ functions. -/
def kinetic {V : Type} [NormedAddCommGroup V] (f : Space → V) : ℝ :=
  sSup (quotients f)

def overlap (f g : Space → ℂ) : ℂ := ∫ x, conj (f x) * g x

theorem main : ∀ N : ℕ, 2 ≤ N → ∃ C : ℝ, 0 < C ∧
    ∀ φ : Fin N → Space → ℂ,
      (∀ j, H1 (φ j) ∧ (∫ x, ‖φ j x‖ ^ 2) = 1) →
      ∃ ψ : Fin N → Space → ℂ,
        (∀ j, H1 (ψ j) ∧ ∀ᵐ x, ‖ψ j x‖ = ‖φ j x‖) ∧
        (∀ j k, overlap (ψ j) (ψ k) = if j = k then 1 else 0) ∧
        (∑ j, kinetic (ψ j)) ≤ C * ∑ j, kinetic (fun x => ‖φ j x‖) := by
  sorry

end OMA.S_orbital_phase_orthonormalisation_kinetic_bound
