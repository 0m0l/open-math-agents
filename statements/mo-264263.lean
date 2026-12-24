import Mathlib

/-!
# Subset of a Hilbert scheme consisting of smooth subvarieties

Source: https://mathoverflow.net/questions/264263 (asv, 10 March 2017)
Credit: @sobrien032

> Let us consider the subset of $k$-points of the Hilbert scheme $Hilb(X)$ consisting of smooth closed subvarieties of $X$. Is this subset Zariski open in $Hilb(X)$?

`main` states the affirmative answer for every algebraically closed field and every
smooth projective variety over that field.

* The ambient variety is an integral scheme `X` with a smooth structure morphism to
  `Spec k`. Projectivity means that this morphism factors through a closed immersion
  into some projective space over `k`. The projective space is Mathlib's `Proj` of the
  polynomial ring on `n + 1` variables with their total-degree grading. Its map to
  `Spec k` uses the constants in degree zero.
* A `HilbertScheme` is a representing scheme together with its universal closed
  subscheme of the product. A family over a test scheme is a closed subscheme of the
  base change of `X` whose projection is flat and of finite presentation.
  Properness of the projection supplies quasi-compactness and quasi-separatedness,
  so the definition expresses finite presentation using its local condition.
  The universal property says each family is pulled back along a unique map of
  schemes over the base. The question takes this representing scheme as given.
* A `k`-point is a morphism from `Spec k` over `Spec k`. Its closed subscheme is the
  scheme-theoretic pullback of the universal family. In the Hilbert scheme setting
  we read smooth closed subvarieties as closed subschemes smooth over `k`. This
  includes disconnected smooth subschemes and the empty subscheme.
* Zariski openness on `k`-points is expressed by an open of the Hilbert scheme
  whose `k)-points are exactly the points with smooth fibers. The parenthetical
  example over the complex numbers is covered by the general quantifiers.
-/

open CategoryTheory Limits AlgebraicGeometry

namespace OMA.S_mo_264263

universe u

/-- The total-degree grading on the homogeneous coordinate ring. -/
noncomputable abbrev grading (k : Type u) [Field k] (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

noncomputable def constantInDegreeZero (k : Type u) [Field k] (n : ℕ) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
    k →+* grading k n 0 := by
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  exact
    { toFun := fun a => ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ _⟩
      map_one' := Subtype.ext MvPolynomial.C.map_one
      map_zero' := Subtype.ext MvPolynomial.C.map_zero
      map_add' := fun a b => Subtype.ext (MvPolynomial.C.map_add a b)
      map_mul' := fun a b => Subtype.ext (MvPolynomial.C.map_mul a b) }

noncomputable abbrev projectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj (grading k n)

noncomputable def projectiveSpaceMap (k : Type u) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (.of k) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj.toSpecZero (grading k n) ≫ Spec.map (CommRingCat.ofHom (constantInDegreeZero k n))

def IsProjectiveOver {k : Type u} [Field k] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of k)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace k n), IsClosedImmersion i ∧
    i ≫ projectiveSpaceMap k n = x

/-- A scheme representing flat families of finitely presented closed subschemes of `X` over `S`.
For projective `X` over `S`, the family projections are proper. -/
structure HilbertScheme {S X : Scheme.{u}} (x : X ⟶ S) where
  carrier : Scheme.{u}
  base : carrier ⟶ S
  family : Scheme.{u}
  embedding : family ⟶ pullback x base
  closedEmbedding : IsClosedImmersion embedding
  flatFamily : Flat (embedding ≫ pullback.snd x base)
  finitelyPresentedFamily : LocallyOfFinitePresentation (embedding ≫ pullback.snd x base)
  universal {T W : Scheme.{u}} (t : T ⟶ S) (j : W ⟶ pullback x t)
      (hj : IsClosedImmersion j) (hf : Flat (j ≫ pullback.snd x t))
      (hp : LocallyOfFinitePresentation (j ≫ pullback.snd x t)) :
    ∃! a : {a : T ⟶ carrier // a ≫ base = t},
      ∃ q : W ⟶ family,
        IsPullback j q
          (pullback.map x t x base (𝟙 X) a.1 (𝟙 S) (by simp) (by simpa using a.2.symm))
          embedding

noncomputable abbrev HilbertScheme.projection {S X : Scheme.{u}} {x : X ⟶ S}
    (H : HilbertScheme x) : H.family ⟶ H.carrier :=
  H.embedding ≫ pullback.snd x H.base

/-- The smooth closed subschemes form a Zariski-open subset of the Hilbert scheme's rational points. -/
theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u}) [IsIntegral X]
      (x : X ⟶ Spec (.of k)), Smooth x → IsProjectiveOver x →
    ∀ H : HilbertScheme x, ∃ U : H.carrier.Opens,
      ∀ a : Spec (.of k) ⟶ H.carrier, a ≫ H.base = 𝟙 _ →
        (a (IsLocalRing.closedPoint k) ∈ U ↔ Smooth (pullback.snd H.projection a)) := by
  sorry

end OMA.S_mo_264263
