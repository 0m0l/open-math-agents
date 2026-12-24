import Mathlib

/-!
# Connectedness of the Universal Closed Subscheme over a Hilbert Scheme (MO 444406)

Source: https://mathoverflow.net/questions/444406

Hartshorne proved in his thesis (*Connectedness of the Hilbert scheme*, Publ. Math. IHÉS 29, 1966)
that if `S` is a connected scheme and `p ∈ ℚ[z]` is a valid Hilbert polynomial, then the Hilbert
scheme `Hilb^p(ℙ^n_S / S)` is connected. MO 444406 asks whether the same holds for the universal
closed subscheme `Z ⊂ ℙ^n_S ×_S Hilb^p(ℙ^n_S / S)` (and consequently whether every `k`-point of `Z`
corresponding to an abelian variety with marked section lies in the same connected component).

We formalize the affirmative answer for every nonzero valid Hilbert polynomial `p ≠ 0` (excluding
only the degenerate empty universal family `Z = ∅` when `p = 0`): given any connected scheme `S`,
`n : ℕ`, nonzero `p : Polynomial ℚ`, and a Hilbert scheme datum `(H, Z, π)` for `Hilb^p(ℙ^n_S / S)`
whose base `H` is connected (Hartshorne's theorem), the universal closed subscheme `Z` is
connected.

Conventions:
* `MvPolynomial (Fin (n + 1)) K` carries its standard total-degree `ℕ`-grading
  `MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K` via `MvPolynomial.gradedAlgebra`.
* `HasHilbertPoly I p` states that for all sufficiently large `d : ℕ`, the `K`-dimension of the
  degree-`d` homogeneous component of `K[x_0, ..., x_n] / I` equals `p.eval (d : ℚ)`.
* `projZeroLocus I` is the Zariski closed subset `V(I) ⊆ Proj(K[x_0, ..., x_n])` (given by
  `ProjectiveSpectrum.zeroLocus`) with the induced subspace topology.
* `HilbertSchemeDatum S n p` packages the scheme `H = Hilb^p(ℙ^n_S / S)` over `S`, its universal
  closed subscheme `π : Z ⟶ H` (flat, locally of finite presentation, and proper over `H`), that
  every fiber of `π` comes from a homogeneous ideal of Hilbert polynomial `p`, and
  representability on field-valued points `Spec K ⟶ S` for homogeneous ideals of Hilbert
  polynomial `p`.
-/

namespace OMA.S_mo_444406

open CategoryTheory AlgebraicGeometry

universe u

/-- Standard total-degree `ℕ`-grading on `K[x_0, ..., x_n]`. -/
abbrev polyGrading (n : ℕ) (K : Type u) [CommRing K] :
    ℕ → Submodule K (MvPolynomial (Fin (n + 1)) K) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K

/-- A homogeneous ideal of `K[x_0, ..., x_n]` with respect to the total-degree grading. -/
def IsHomogeneousIdeal {K : Type u} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) : Prop :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := K)
  I.IsHomogeneous (polyGrading n K)

/-- `I ⊆ K[x_0, ..., x_n]` has Hilbert polynomial `p ∈ ℚ[X]`, meaning `dim_K (K[x_0,...,x_n]/I)_d`
equals `p(d)` for all sufficiently large `d`. -/
def HasHilbertPoly {K : Type u} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (p : Polynomial ℚ) : Prop :=
  ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    (Module.finrank K
      (polyGrading n K d ⧸
        (I.restrictScalars K).comap (polyGrading n K d).subtype) : ℚ) =
    p.eval (d : ℚ)

/-- The Zariski closed subset `V(I) ⊆ Proj(K[x_0, ..., x_n])` of a homogeneous ideal `I`. -/
def projZeroLocus {K : Type u} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) :
    Set (@ProjectiveSpectrum (MvPolynomial (Fin (n + 1)) K) _ _ _ _
      (polyGrading n K) (MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := K))) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := K)
  ProjectiveSpectrum.zeroLocus (polyGrading n K) (I : Set (MvPolynomial (Fin (n + 1)) K))

/-- A Hilbert scheme datum `(H, Z, π)` for `Hilb^p(ℙ^n_S / S)` and its universal closed subscheme
`Z ⊂ ℙ^n_S ×_S H`. -/
structure HilbertSchemeDatum (S : Scheme.{u}) (n : ℕ) (p : Polynomial ℚ) where
  H : Scheme.{u}
  Z : Scheme.{u}
  structH : H ⟶ S
  π : Z ⟶ H
  flat_π : Flat π
  lfp_π : LocallyOfFinitePresentation π
  proper_π : IsProper π
  fiber_hasHilbertPoly : ∀ h : H,
    ∃ I : Ideal (MvPolynomial (Fin (n + 1)) (H.residueField h)),
      IsHomogeneousIdeal I ∧ HasHilbertPoly I p
  representable_on_fields : ∀ {K : Type u} [Field K]
    (s : Spec (CommRingCat.of K) ⟶ S)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
    IsHomogeneousIdeal I → HasHilbertPoly I p →
    ∃ f : Spec (CommRingCat.of K) ⟶ H,
      f ≫ structH = s ∧
      letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := K)
      Nonempty (↥(Limits.pullback π f) ≃ₜ projZeroLocus I)

/-- For any connected scheme `S`, `n : ℕ`, and nonzero Hilbert polynomial `p ≠ 0`, if the Hilbert
scheme `H = Hilb^p(ℙ^n_S / S)` is connected (Hartshorne's theorem), then its universal closed
subscheme `Z` is connected. -/
theorem main :
    ∀ (S : Scheme.{u}) [ConnectedSpace S] (n : ℕ) (p : Polynomial ℚ),
      p ≠ 0 →
      ∀ (D : HilbertSchemeDatum S n p) [ConnectedSpace D.H],
        ConnectedSpace D.Z := by
  sorry

end OMA.S_mo_444406
