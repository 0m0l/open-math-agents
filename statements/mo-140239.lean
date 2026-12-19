import Mathlib

/-!
# Is the Mumford-Tate group determined by its rational points?

Source: https://mathoverflow.net/questions/140239
Asked by Auguste Hoang Duc.
Credit: @evnsnclr

For a rational Hodge structure V, the regular functions on GL(V) that vanish at every
rational point of its Mumford-Tate group should form exactly the defining ideal of
that group. Equality of these ideals identifies the two quotients of the same
coordinate ring by the canonical map, so their induced Hopf algebra structures agree.

The sentence beginning `Let V be a ℚ-Hodge structure` uses the usual pure Hodge
decomposition of arbitrary integral weight, with conjugation interchanging the
two indices. A choice of rational basis identifies V with ℚⁿ. The embedding
`MT ⊂ GL_V` uses the full Deligne torus, whose complexification acts on the
(p, q) summand by the character (x, y) ↦ x⁻ᵖ y⁻ᑫ. The group is the smallest
closed subgroup defined over ℚ containing that image. Complex points encode
reduced closed algebraic subgroups, with equations in the rational coordinate
ring. The phrase `functions vanishing on MT(ℚ)` uses evaluation in ℚ after
pulling the complex subgroup back along the inclusion of rational matrices.

Controls used exact arithmetic. In dimension zero the constant evaluation matrix
had rank 1. On the trivial Hodge line, evaluation at the identity had rank 1 on
Laurent monomials with exponents from −3 to 3. On the Tate line the same monomials
had rank 7 at the rational scalars 1 through 7, matching the full torus. For the
weight-one CM plane, the rational matrices with rows (a, −b) and (b, a) had the
expected eigenvalues a ± bi on the two Hodge lines. Evaluations on the grid
a = 1 through 5 and b = −2 through 2 had rank 15 for the 15 monomials of total
degree at most four divided by (a² + b²)².
-/

namespace OMA.S_mo_140239

abbrev GLn (n : ℕ) (R : Type*) [CommRing R] :=
  Matrix.GeneralLinearGroup (Fin n) R

abbrev MatrixCoordinates (n : ℕ) :=
  MvPolynomial (Fin n × Fin n) ℚ

noncomputable def determinantPolynomial (n : ℕ) : MatrixCoordinates n :=
  Matrix.det (Matrix.of fun i j : Fin n =>
    (MvPolynomial.X (i, j) : MatrixCoordinates n))

abbrev CoordinateRing (n : ℕ) :=
  Localization.Away (determinantPolynomial n)

noncomputable def evalAt {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (g : GLn n R) : CoordinateRing n →ₐ[ℚ] R := by
  let matrixEval : MatrixCoordinates n →ₐ[ℚ] R :=
    MvPolynomial.aeval (fun ij : Fin n × Fin n => g.val ij.1 ij.2)
  refine IsLocalization.Away.liftAlgHom (determinantPolynomial n) (f := matrixEval) ?_
  rw [determinantPolynomial, AlgHom.map_det]
  have h : matrixEval.mapMatrix (Matrix.of fun i j : Fin n =>
      (MvPolynomial.X (i, j) : MatrixCoordinates n)) = g.val := by
    ext i j
    exact MvPolynomial.aeval_X _ _
  rw [h]
  exact (Matrix.GeneralLinearGroup.det g).isUnit

noncomputable def vanishingIdeal {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : Set (GLn n R)) : Ideal (CoordinateRing n) :=
  ⨅ g : S, RingHom.ker (evalAt g.val).toRingHom

structure RationalHodgeStructure (n : ℕ) where
  weight : ℤ
  piece : ℤ × ℤ → Submodule ℂ (Fin n → ℂ)
  decomposition : DirectSum.IsInternal piece
  of_weight : ∀ p q, p + q ≠ weight → piece (p, q) = ⊥
  conjugation : ∀ p q (v : Fin n → ℂ),
    v ∈ piece (p, q) ↔ (fun j => star (v j)) ∈ piece (q, p)

/-- The image of the complexification of the Deligne torus. -/
def hodgeImage {n : ℕ} (V : RationalHodgeStructure n) : Set (GLn n ℂ) :=
  {g | ∃ x y : ℂˣ, ∀ p q (v : Fin n → ℂ), v ∈ V.piece (p, q) →
    g.val.mulVec v = ((x ^ (-p) * y ^ (-q) : ℂˣ) : ℂ) • v}

def isQClosed {n : ℕ} (G : Subgroup (GLn n ℂ)) : Prop :=
  ∀ g, g ∈ G ↔ ∀ f ∈ vanishingIdeal (G : Set (GLn n ℂ)), evalAt g f = 0

def mumfordTate {n : ℕ} (V : RationalHodgeStructure n) : Subgroup (GLn n ℂ) :=
  ⨅ G : {G : Subgroup (GLn n ℂ) // isQClosed G ∧ hodgeImage V ⊆ G}, G.val

noncomputable def mumfordTateQPoints {n : ℕ} (V : RationalHodgeStructure n) : Subgroup (GLn n ℚ) :=
  (mumfordTate V).comap (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℂ))

theorem main : ∀ (n : ℕ) (V : RationalHodgeStructure n),
    vanishingIdeal (mumfordTateQPoints V : Set (GLn n ℚ)) =
      vanishingIdeal (mumfordTate V : Set (GLn n ℂ)) := by
  sorry

end OMA.S_mo_140239
