import Mathlib

/-!
# Opposite unipotent radicals: `U × U' → GL_n` is a closed immersion
Source: https://mathoverflow.net/questions/420653
The asker asks whether, for opposite Borel subgroups `B, B'` of a reductive group `G` over a base,
the multiplication map `U × U' → G` of their unipotent radicals is a closed immersion (it is known
to be an immersion, via the big cell).  Here the question is answered for `G = GL_n` over an
arbitrary commutative ring `R` (any `n`), with `U` upper and `U'` lower unitriangular.
`U × U'` is `Spec` of a polynomial ring in the strictly upper and strictly lower entries; the
coordinate ring of `GL_n` is any localization `S` of `R[x_ij]` away from the determinant.
The ring map `S → R[U × U']` corresponding to `(u, v) ↦ u v` is surjective, hence the morphism
of affine schemes is a closed immersion.
-/

namespace OMA.S_mo_420653

open MvPolynomial

/-- Coordinates of `U × U'`: strictly upper entries (left) and strictly lower entries (right). -/
abbrev Idx (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.2 < p.1}

/-- The universal upper unitriangular matrix. -/
noncomputable def uMat (R : Type) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Idx n) R) :=
  fun i j => if h : i < j then X (Sum.inl ⟨(i, j), h⟩) else if i = j then 1 else 0

/-- The universal lower unitriangular matrix. -/
noncomputable def vMat (R : Type) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Idx n) R) :=
  fun i j => if h : j < i then X (Sum.inr ⟨(i, j), h⟩) else if i = j then 1 else 0

theorem main : ∀ (R : Type) [CommRing R] (n : ℕ) (S : Type) [CommRing S]
    [Algebra (MvPolynomial (Fin n × Fin n) R) S]
    [IsLocalization.Away
      (Matrix.det (Matrix.of fun i j : Fin n => (X (i, j) : MvPolynomial (Fin n × Fin n) R))) S],
    (∃ φ : S →+* MvPolynomial (Idx n) R,
      (∀ r : R, φ (algebraMap (MvPolynomial (Fin n × Fin n) R) S (C r)) = C r) ∧
      ∀ i j, φ (algebraMap (MvPolynomial (Fin n × Fin n) R) S (X (i, j))) =
        (uMat R n * vMat R n) i j) ∧
    ∀ φ : S →+* MvPolynomial (Idx n) R,
      (∀ r : R, φ (algebraMap (MvPolynomial (Fin n × Fin n) R) S (C r)) = C r) →
      (∀ i j, φ (algebraMap (MvPolynomial (Fin n × Fin n) R) S (X (i, j))) =
        (uMat R n * vMat R n) i j) →
      Function.Surjective φ ∧
      AlgebraicGeometry.IsClosedImmersion
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ)) := by
  sorry

end OMA.S_mo_420653
