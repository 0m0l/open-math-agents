import Mathlib

/-!
# Deformation of transversal intersection

Credit @evnsnclr
-/

namespace OMA.S_mo_155628

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

abbrev projectiveGrading (k : Type u) [Field k] (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

noncomputable instance (k : Type u) [Field k] (n : ℕ) :
    GradedRing (projectiveGrading k n) :=
  MvPolynomial.gradedAlgebra

noncomputable abbrev projectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  Proj (projectiveGrading k n)

noncomputable def projectiveStructureMap (k : Type u) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (projectiveGrading k n) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap k (projectiveGrading k n 0)))

noncomputable def hyperplaneSupport {k : Type u} [Field k] {n : ℕ}
    (L : MvPolynomial (Fin (n + 1)) k) : Set (projectiveSpace k n) :=
  ProjectiveSpectrum.zeroLocus (projectiveGrading k n) {L}

def intersectsTransversally {X B P : Scheme.{u}} (π : X ⟶ B) (p : X ⟶ P)
    (H : Set P) (b : B) : Prop :=
  topologicalKrullDim {x : π.fiber b // p (π.fiberι b x) ∈ H} + 1 =
    topologicalKrullDim (π.fiber b)

/--
Question by user45397, https://mathoverflow.net/questions/155628.

For a flat, projective, surjective family over a reduced irreducible base, if a
fixed hyperplane meets one fiber in codimension one more than the codimension
of that fiber in projective space, does it do so on an open neighborhood?

The question's family of projective subschemes is read as a closed immersion
into the product of projective space and the base over the ground field, with
the family map given by the second projection. This is the interpretation in
https://mathoverflow.net/a/155646 and supplies projectivity. The ground field is
arbitrary since the question specifies no restriction on it. The notation
projective n-space uses the standard total-degree grading on n + 1 variables.
A hyperplane is the zero locus of a fixed nonzero homogeneous linear form.

The asker's clarification at
https://mathoverflow.net/questions/155628#comment398480_155628 defines
transversality by the increase in ambient codimension. In projective space this
is a drop of exactly one in Krull dimension. Fibers are taken over the residue
fields of points of the base. The dimension of a scheme-theoretic intersection
is computed on its support in the fiber. The empty support has dimension bottom
in Mathlib, so it does not count as an exact codimension-one cut of a nonempty
fiber.

Numerical controls over the field with two elements used kernel sizes of the
linear equations to recover projective dimensions. For the line
`x₀ - t x₁ = 0` and the hyperplane `x₀ = 0` in the projective plane, the
fiber and intersection dimensions were (1, 1) at `t = 0` and (1, 0) at `t = 1`.
For the union of the plane `x₁ = 0` and the line `x₀ = x₂ = 0` in projective
3-space, the same hyperplane gave dimensions (2, 1), including the line
component in the intersection.
-/
theorem main :
    ∀ (k : Type u) [Field k] (n : ℕ), 2 ≤ n →
    ∀ (X B : Scheme.{u}) [AlgebraicGeometry.IsReduced B] [IrreducibleSpace B]
      (s : B ⟶ Spec (CommRingCat.of k))
      (i : X ⟶ pullback (projectiveStructureMap k n) s), IsClosedImmersion i →
      let π := i ≫ pullback.snd (projectiveStructureMap k n) s
      let p := i ≫ pullback.fst (projectiveStructureMap k n) s
      Flat π → Surjective π →
      ∀ (L : MvPolynomial (Fin (n + 1)) k), L.IsHomogeneous 1 → L ≠ 0 →
        ∀ b₀ : B, intersectsTransversally π p (hyperplaneSupport L) b₀ →
          ∃ U : B.Opens, b₀ ∈ U ∧
            ∀ b : B, b ∈ U → intersectsTransversally π p (hyperplaneSupport L) b := by
  sorry

end OMA.S_mo_155628
