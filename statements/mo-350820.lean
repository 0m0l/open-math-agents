import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Is there a non-irreducible maximal subfactor other than two-sided TLJ?

Source: https://mathoverflow.net/questions/350820
Author: Sebastien Palcoux

A subfactor `N ≤ M` is irreducible if `N' ∩ M = ℂ · 1` and maximal if every intermediate subfactor
`N ≤ P ≤ M` satisfies `P = N` or `P = M`. Is there a maximal non-irreducible finite-index type
`II₁` subfactor `N ≤ M` other than the two-sided Temperley-Lieb-Jones subfactors `A_∞^{(1)}` and
`A_n^{(1)}` (for which `N' ∩ M ≅ ℂ²` when `n ≥ 2`) and the trivial depth-1 tensor amplifications
(for which `N' ∩ M` is noncommutative), in particular one whose relative commutant `N' ∩ M` is
commutative of finite complex dimension strictly greater than `2`?
-/

namespace OMA.S_mo_350820

/-- The Loewner order `a ≤ b` on bounded Hilbert-space operators, given by `(b - a).IsPositive`. -/
def OpLe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b : H →L[ℂ] H) : Prop :=
  (b - a).IsPositive

/-- A von Neumann algebra `M` on a nonzero complex Hilbert space `H` is a factor if its center
`M ∩ M'` consists solely of scalar multiples of the identity. -/
def IsFactor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : Prop :=
  Nontrivial H ∧ ∀ z : H →L[ℂ] H, z ∈ M → z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H)

/-- A functional `τ : (H →L[ℂ] H) → ℂ` restricts to a faithful normal normalized tracial state on
`M`. -/
def IsFaithfulNormalTracialState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ) : Prop :=
  τ 1 = 1 ∧
  (∀ a ∈ M, ∀ b ∈ M, τ (a + b) = τ a + τ b) ∧
  (∀ (c : ℂ), ∀ a ∈ M, τ (c • a) = c * τ a) ∧
  (∀ a ∈ M, ∀ b ∈ M, τ (a * b) = τ (b * a)) ∧
  (∀ a ∈ M, 0 ≤ (τ (star a * a)).re ∧ (τ (star a * a)).im = 0) ∧
  (∀ a ∈ M, τ (star a * a) = 0 → a = 0) ∧
  (∀ (S : Set (H →L[ℂ] H)) (a : H →L[ℂ] H),
    S.Nonempty → DirectedOn OpLe S →
    (∀ b ∈ S, b ∈ M ∧ b.IsPositive) →
    a ∈ M → a.IsPositive →
    (∀ b ∈ S, OpLe b a) →
    (∀ c ∈ M, (∀ b ∈ S, OpLe b c) → OpLe a c) →
    IsLUB ((fun b => (τ b).re) '' S) (τ a).re)

/-- A von Neumann algebra `M` with `τ` is a type `II₁` factor if `M` is an infinite-dimensional
factor and `τ` is a faithful normal normalized tracial state on `M`. -/
def IsII1Factor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ) : Prop :=
  IsFactor M ∧
  ¬ FiniteDimensional ℂ (Subalgebra.toSubmodule M.toStarSubalgebra.toSubalgebra) ∧
  IsFaithfulNormalTracialState M τ

/-- A map `E` restricts to the `τ`-preserving positive conditional expectation from `M` onto `N`. -/
def IsTraceConditionalExpectation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  (∀ x ∈ M, E x ∈ N) ∧
  (∀ y ∈ N, E y = y) ∧
  (∀ x ∈ M, ∀ y ∈ N, τ (E x * y) = τ (x * y)) ∧
  (∀ x ∈ M, x.IsPositive → (E x).IsPositive)

/-- Finite Jones index for `N ≤ M` in the sense of Pimsner and Popa: there exist a `τ`-preserving
conditional expectation `E : M → N` and `c > 0` such that `c • x ≤ E x` for all positive `x ∈ M`. -/
def HasFinitePimsnerPopaIndex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ) : Prop :=
  ∃ (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (c : ℝ),
    IsTraceConditionalExpectation N M τ E ∧
    0 < c ∧ ∀ x ∈ M, x.IsPositive → OpLe (c • x) (E x)

/-- The relative commutant `N' ∩ M` of `N` in `M`, as a unital `⋆`-subalgebra of `H →L[ℂ] H`. -/
noncomputable def relCommutant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  N.commutant.toStarSubalgebra ⊓ M.toStarSubalgebra

/-- Commutativity of the relative commutant `N' ∩ M`. -/
def IsCommutativeRelCommutant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) : Prop :=
  ∀ x ∈ relCommutant N M, ∀ y ∈ relCommutant N M, x * y = y * x

/-- A proper subfactor `N < M` is maximal if every intermediate von Neumann subalgebra `N ≤ P ≤ M`
that is a factor equals `N` or `M`. -/
def IsMaximalSubfactor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) : Prop :=
  N < M ∧ ∀ P : VonNeumannAlgebra H, N ≤ P → P ≤ M → IsFactor P → P = N ∨ P = M

/-- Affirmative solution of MathOverflow 350820. -/
theorem main :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ),
      IsII1Factor M τ ∧
      IsII1Factor N τ ∧
      N ≤ M ∧
      HasFinitePimsnerPopaIndex N M τ ∧
      IsMaximalSubfactor N M ∧
      IsCommutativeRelCommutant N M ∧
      2 < Module.finrank ℂ (relCommutant N M) := by
  sorry

end OMA.S_mo_350820
