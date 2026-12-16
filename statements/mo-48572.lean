import Mathlib

/-!
# Weakly solid factors?

Source: https://mathoverflow.net/questions/48572/weakly-solid-factors

Is every Γ-solid factor solid? Let M be a type II₁ factor with its faithful
normal tracial state τ. For every unital diffuse von Neumann subalgebra A of M,
suppose A′ ∩ M has property Γ for the restricted trace. This means that for every
finite subset F of A′ ∩ M and every real ε > 0 there is a unitary u in A′ ∩ M
with τ(u) = 0 and ‖u x - x u‖₂ < ε for every x in F, where
‖y‖₂ = √(τ(y* y)). Must A′ ∩ M be injective for every such A?

The quantifier over diffuse subalgebras includes M itself. The relative
commutant need not be a factor, so property Γ on it uses the displayed
trace-zero unitary condition. Injectivity is expressed by its standard
characterization as the existence of a contractive projection from B(H)
onto the concrete von Neumann algebra.
-/

namespace OMA.S_mo_48572

open scoped ComplexOrder

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The intersection of the ambient commutant of A with M. -/
def relativeCommutant (M A : VonNeumannAlgebra H) : Set (H →L[ℂ] H) :=
  {x | x ∈ M ∧ x ∈ A.commutant}

/-- Every nonzero projection has a nonzero proper subprojection. -/
def IsDiffuse (M : VonNeumannAlgebra H) : Prop :=
  ∀ p ∈ M, IsStarProjection p → p ≠ 0 →
    ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧ q ≠ p ∧ q * p = q

/-- All central elements of M are scalar multiples of the identity. -/
def IsFactor (M : VonNeumannAlgebra H) : Prop :=
  ∀ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ M.commutant →
    ∃ z : ℂ, x = z • 1

/-- The trace is positive, normalized, faithful, tracial, and preserves suprema
of nonempty directed sets of positive operators. -/
structure IsFaithfulNormalTracialState (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ) : Prop where
  normalized : τ 1 = 1
  positive : ∀ x : M.toStarSubalgebra, 0 ≤ x → 0 ≤ τ x
  faithful : ∀ x : M.toStarSubalgebra, τ (star x * x) = 0 → x = 0
  tracial : ∀ x y : M.toStarSubalgebra, τ (x * y) = τ (y * x)
  normal : ∀ (S : Set M.toStarSubalgebra) (x : M.toStarSubalgebra),
    S.Nonempty → DirectedOn (· ≤ ·) S → (∀ y ∈ S, 0 ≤ y) →
    IsLUB S x → IsLUB ((fun y => (τ y).re) '' S) (τ x).re

/-- A diffuse factor with a faithful normal tracial state is of type II₁. -/
def IsTypeII1Factor (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ) : Prop :=
  IsFactor M ∧ IsDiffuse M ∧ IsFaithfulNormalTracialState M τ

noncomputable def traceNorm₂ {M : VonNeumannAlgebra H}
    (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ) (x : M.toStarSubalgebra) : ℝ :=
  Real.sqrt (τ (star x * x)).re

def HasGamma (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ)
    (N : Set (H →L[ℂ] H)) : Prop :=
  ∀ (F : Finset {x : M.toStarSubalgebra // (x : H →L[ℂ] H) ∈ N})
    (ε : ℝ), 0 < ε →
      ∃ u : M.toStarSubalgebra,
        (u : H →L[ℂ] H) ∈ N ∧ star u * u = 1 ∧ u * star u = 1 ∧ τ u = 0 ∧
          ∀ x ∈ F, traceNorm₂ τ (u * x.val - x.val * u) < ε

def IsInjective (N : Set (H →L[ℂ] H)) : Prop :=
  ∃ E : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H),
    ‖E‖ ≤ 1 ∧ (∀ x, E x ∈ N) ∧ ∀ x ∈ N, E x = x

def IsGammaSolid (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ) : Prop :=
  ∀ A : VonNeumannAlgebra H, A ≤ M → IsDiffuse A →
    HasGamma M τ (relativeCommutant M A)

def IsSolid (M : VonNeumannAlgebra H) : Prop :=
  ∀ A : VonNeumannAlgebra H, A ≤ M → IsDiffuse A →
    IsInjective (relativeCommutant M A)

theorem main :
    ∀ (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ),
      IsTypeII1Factor M τ → IsGammaSolid M τ → IsSolid M := by sorry

end OMA.S_mo_48572
