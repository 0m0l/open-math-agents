import Mathlib

/-!
# Maslov class of a diagonal

Source: https://mathoverflow.net/questions/238021

For a symplectic manifold `(M, ω)`, which condition on `M` ensures that the
diagonal of `(M × M, (ω, -ω))` has zero Maslov class? The question asks for
a condition less restrictive than `H¹(M; ℤ) = 0`.

With the phase convention induced by paired unitary frames, no further
condition on `M` is needed. This is a statement about the canonical
trivialization along the diagonal of the ambient complex determinant line.
For a grading on the entire product, the corresponding convention is the
product of a grading on `M` and its conjugate on the second factor, when
such a grading on `M` is given.

We use the equivalent unitary bundle description. With an `ω`-compatible
complex structure on `TM`, the other factor carries its conjugate complex
structure. The product tangent bundle along the diagonal is the double
`TM ⊕ conj(TM)`, and the real tangent plane to the diagonal is given in
paired coordinates by `(v, conj v)`. The statement applies to the double
of any rank-`n` Hermitian bundle using a unitary atlas. It proves that the
doubled transition matrices have determinant one, and that the
determinant-squared phase of the real diagonal plane admits a continuous
real lift. This lift expresses the vanishing of the integral Maslov class,
which is the pullback of the generator of `H¹(S¹; ℤ)` by the phase map.

No connectedness, compactness, orientability, positive rank, or
cohomology hypothesis is imposed.
-/

namespace OMA.S_mo_238021

open Matrix
open scoped ComplexConjugate

abbrev DoubleIndex (n : ℕ) := Fin n ⊕ Fin n

/-- Unitary local trivializations of a Hermitian bundle, given by their transitions. -/
structure UnitaryAtlas (n : ℕ) (M : Type) [TopologicalSpace M] where
  Index : Type
  domain : Index → Set M
  isOpen_domain : ∀ i, IsOpen (domain i)
  covers : ∀ x : M, ∃ i, x ∈ domain i
  transition : Index → Index → M → Matrix (Fin n) (Fin n) ℂ
  continuous_transition : ∀ i j, ContinuousOn (transition i j) (domain i ∩ domain j)
  unitary_transition : ∀ i j x, x ∈ domain i ∩ domain j →
    (transition i j x)ᴴ * transition i j x = 1
  identity_transition : ∀ i x, x ∈ domain i → transition i i x = 1
  cocycle : ∀ i j k x, x ∈ domain i → x ∈ domain j → x ∈ domain k →
    transition i j x * transition j k x = transition i k x

/-- The transition on the product of a bundle with its conjugate. -/
def doubledTransition {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (DoubleIndex n) (DoubleIndex n) ℂ :=
  fromBlocks G 0 0 (G.map (starRingEnd ℂ))

/-- A unitary matrix whose columns are orthonormal real frame vectors in
the diagonal plane, in the paired coordinates of the Hermitian double. -/
def IsDiagonalFrame {n : ℕ} (A : Matrix (DoubleIndex n) (DoubleIndex n) ℂ) : Prop :=
  Aᴴ * A = 1 ∧ ∀ i j, A (Sum.inr i) j = conj (A (Sum.inl i) j)

/-- The circle-valued determinant-squared phase has a continuous real lift. -/
def HasDiagonalMaslovLift {n : ℕ} {M : Type} [TopologicalSpace M]
    (E : UnitaryAtlas n M) : Prop :=
  ∃ θ : C(M, ℝ), ∀ i x, x ∈ E.domain i →
    ∀ A : Matrix (DoubleIndex n) (DoubleIndex n) ℂ, IsDiagonalFrame A →
      (Circle.exp (θ x) : ℂ) = A.det ^ 2

theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] (E : UnitaryAtlas n M),
      (∃ A : Matrix (DoubleIndex n) (DoubleIndex n) ℂ, IsDiagonalFrame A) ∧
      (∀ i j x, x ∈ E.domain i ∩ E.domain j →
        (doubledTransition (E.transition i j x)).det = 1) ∧
      HasDiagonalMaslovLift E := by
  sorry

end OMA.S_mo_238021
