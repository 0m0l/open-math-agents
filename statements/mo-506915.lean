import Mathlib

/-!
# Finite generation of the Green ring of a finite group scheme

Source: https://mathoverflow.net/questions/506915 (Justin Bloom).
Credit: @deepqntm

A finite group scheme over a field `k` has a finite-dimensional commutative
coordinate Hopf algebra `A`. Its finite-dimensional representations are right
`A`-comodules, expressed here in a basis. The Green ring is the split
Grothendieck ring, with direct sum and tensor product giving its operations.
The question asks whether finite generation as a ring is equivalent to having
only finitely many isomorphism classes of nonzero indecomposables.
-/

namespace OMA.S_mo_506915

universe u v

abbrev MatrixModel (A : Type v) := Σ n : ℕ, Matrix (Fin n) (Fin n) A

variable (k : Type u) [Field k] {A : Type v} [CommRing A] [HopfAlgebra k A]

/-- The counit and coassociativity equations for a comodule matrix. -/
def IsRepresentation (M : MatrixModel A) : Prop :=
  (∀ i j, Coalgebra.counit (R := k) (M.2 i j) = if i = j then 1 else 0) ∧
    ∀ i j, Coalgebra.comul (R := k) (M.2 i j) =
      ∑ l, TensorProduct.tmul k (M.2 i l) (M.2 l j)

/-- The intertwiner is an invertible matrix over the ground field. -/
def IsIsomorphic (M N : MatrixModel A) : Prop :=
  ∃ e : Fin M.1 ≃ Fin N.1, ∃ P : Matrix.GeneralLinearGroup (Fin M.1) k,
    let Q := (P : Matrix (Fin M.1) (Fin M.1) k).map (algebraMap k A)
    Q * M.2 = N.2.submatrix e e * Q

def directSum (M N : MatrixModel A) : MatrixModel A :=
  ⟨M.1 + N.1, (Matrix.fromBlocks M.2 0 0 N.2).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm⟩

def tensor (M N : MatrixModel A) : MatrixModel A :=
  ⟨M.1 * N.1, (Matrix.kronecker M.2 N.2).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm⟩

def unitModel : MatrixModel A := ⟨1, 1⟩

open MvPolynomial

/-- The generators for invalid matrices are sent to zero. Valid matrices are subject to
change of basis, split addition, tensor multiplication and the tensor unit relation. -/
def relations : Set (MvPolynomial (MatrixModel A) ℤ) :=
  {p | (∃ M, ¬ IsRepresentation k M ∧ p = X M) ∨
    (∃ M N, IsRepresentation k M ∧ IsRepresentation k N ∧ IsIsomorphic k M N ∧
      p = X M - X N) ∨
    (∃ M N, IsRepresentation k M ∧ IsRepresentation k N ∧
      p = X (directSum M N) - X M - X N) ∨
    (∃ M N, IsRepresentation k M ∧ IsRepresentation k N ∧
      p = X (tensor M N) - X M * X N) ∨
    p = X (unitModel (A := A)) - 1}

abbrev GreenRing (A : Type v) [CommRing A] [HopfAlgebra k A] :=
  MvPolynomial (MatrixModel A) ℤ ⧸ Ideal.span (relations (A := A) k)

def IsIndecomposable (M : MatrixModel A) : Prop :=
  IsRepresentation k M ∧ 0 < M.1 ∧
    ¬ ∃ U V : MatrixModel A,
      IsRepresentation k U ∧ IsRepresentation k V ∧ 0 < U.1 ∧ 0 < V.1 ∧
        IsIsomorphic k M (directSum U V)

def HasFiniteRepresentationType (A : Type v) [CommRing A] [HopfAlgebra k A] : Prop :=
  ∃ representatives : Finset (MatrixModel A),
    (∀ M ∈ representatives, IsIndecomposable k M) ∧
      ∀ M, IsIndecomposable k M → ∃ N ∈ representatives, IsIsomorphic k M N

theorem main :
    ∀ (k : Type u) [Field k] (A : Type v) [CommRing A] [HopfAlgebra k A] [Module.Finite k A],
      Algebra.FiniteType ℤ (GreenRing k A) ↔ HasFiniteRepresentationType k A := by
  sorry

end OMA.S_mo_506915
