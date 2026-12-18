import Mathlib

/-!
# Smoothness of locus of triples $(B_1,B_2,i)$ in Nakajima's notes

Source: https://mathoverflow.net/questions/455351 (Rex, 26 September 2023)
Credit: @sobrien032

> Is this space, with the reduced scheme structure, smooth? If yes, is there an easy way to see this?

`main` states that for every size the reduced scheme of cyclic commuting matrix triples
is smooth over `ℂ`, expressed by smoothness of the coordinate rings of a principal affine
open cover.

* The two endomorphisms and the column vector have entries in `ℂ` and indices in `Fin n`.
  The commutator equations set every entry of the commutator to zero.
* In a chart, `s j = (t, k)` prescribes the column `(B₁ + t • B₂)^k *ᵥ i`. For each degree
  `k`, over any residue field of a complex scheme, these columns span the same subspace as
  the columns `B₁^a B₂^b i` with `a + b = k`. The binomial theorem and a Vandermonde
  matrix at `k + 1` distinct complex scalars give the change of spanning family.
  A tuple of `n` such columns with nonzero determinant is a basis, so these charts cover
  exactly the open locus where the mixed monomials applied to `i` span the vector space.
* The extra indeterminate in the polynomial chart presentation is the inverse of this
  determinant. The radical of the chart ideal gives the reduced scheme structure.
  Smoothness is local on the source, so the chartwise condition expresses smoothness of
  the entire reduced locus of triples before quotienting by `GL_n`.
* All sizes `n : ℕ` are included. The empty matrix has determinant one, and the empty
  family is a basis in dimension zero.
* The request for an easy proof is qualitative. The Artin–Hochster paragraph gives
  background about the commuting locus with the vector omitted.
-/

open Matrix BigOperators

namespace OMA.S_mo_455351

abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

def bracket {n : ℕ} {R : Type*} [Ring R] (X Y : Mat n R) : Mat n R :=
  X * Y - Y * X

def frame {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (s : Fin n → ℂ × ℕ) (X Y : Mat n R) (v : Fin n → R) : Mat n R :=
  Matrix.of fun a b ↦ (((X + algebraMap ℂ R (s b).1 • Y) ^ (s b).2) *ᵥ v) a

abbrev Indeterminate (n : ℕ) :=
  (Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ (Fin n ⊕ Unit))

abbrev Ambient (n : ℕ) := MvPolynomial (Indeterminate n) ℂ

def firstMatrix {n : ℕ} {R : Type*} (p : Indeterminate n → R) : Mat n R :=
  Matrix.of fun i j ↦ p (.inl (i, j))

def secondMatrix {n : ℕ} {R : Type*} (p : Indeterminate n → R) : Mat n R :=
  Matrix.of fun i j ↦ p (.inr (.inl (i, j)))

def vector {n : ℕ} {R : Type*} (p : Indeterminate n → R) : Fin n → R :=
  fun i ↦ p (.inr (.inr (.inl i)))

def inverseIndex {n : ℕ} : Indeterminate n := .inr (.inr (.inr ()))

noncomputable def relation {n : ℕ} (s : Fin n → ℂ × ℕ) :
    Option (Fin n × Fin n) → Ambient n
  | some (i, j) =>
    bracket (firstMatrix MvPolynomial.X) (secondMatrix MvPolynomial.X) i j
  | none =>
    (frame s (firstMatrix MvPolynomial.X) (secondMatrix MvPolynomial.X)
      (vector MvPolynomial.X)).det * MvPolynomial.X inverseIndex - 1

noncomputable def chartIdeal {n : ℕ} (s : Fin n → ℂ × ℕ) : Ideal (Ambient n) :=
  Ideal.span (Set.range (relation s))

/-- The reduced cyclic locus is smooth over the complex numbers. -/
theorem main : ∀ (n : ℕ) (s : Fin n → ℂ × ℕ),
    Algebra.Smooth ℂ (Ambient n ⧸ (chartIdeal s).radical) := by
  sorry

end OMA.S_mo_455351
