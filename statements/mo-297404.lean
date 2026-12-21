import Mathlib

/-!
# Is a projective morphism of varieties with reduced and connected fibers necessarily O-connected?

Source https://mathoverflow.net/questions/297404, asked by NKP.
Credit @evnsnclr.

If a projective morphism between reduced schemes over an algebraically closed field has
reduced, nonempty, connected geometric fibers, is the canonical map from the target
structure sheaf to the pushforward of the source structure sheaf an isomorphism?

The sentence introducing a morphism of k-schemes determines the scope of the statement.
The body specifies reduced k-schemes. Their maps to Spec k commute with the morphism.
The projectivity hypothesis uses Vakil's convention. The November 18, 2017 draft
of The Rising Sea contains the cited Exercise 28.1.H. Its Definition 17.3.1 and
Hypotheses 17.2.1 give a relative Proj of a quasi-coherent graded algebra finitely
generated in degree one.
The affine-open presentations use scalar extension and compatible Proj restriction maps.
See https://math.stanford.edu/~vakil/216blog/FOAGnov1817public.pdf.
The bullet about all geometric fibers uses Mathlib's geometric reducedness and
geometric connectedness. ConnectedSpace includes nonemptiness. The opening definition
uses the underlying presheaf map, whose being an isomorphism is equivalent to the
sheaf map being an isomorphism because the forgetful functor is fully faithful.

Not stated here: The request for a reference is secondary to the implication. Flatness
and normality are discussed in the question as sufficient conditions in other settings.

The comment links to the projected quartic cone at https://mathoverflow.net/a/76872.
Blowing up its vertex gives a projective-line vertex fiber and an isomorphism off
the vertex. Writing a = x⁴ and d = y⁴, the missing section x²y² is a r² and d s²
in the two charts, with s = r⁻¹ and d = a r⁴ on the overlap. Enumerating chart
points modulo 2, 3 and 5 gave vertex fiber sizes 3, 4 and 6, respectively, and
singleton fibers at every other image point. The two formulas for the section
agreed on those overlaps. The enumerated degree-four monomials of the cone ring
are x⁴, x³y, xy³, y⁴.
-/

namespace OMA.S_mo_297404

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- A quasi-coherent graded algebra on the affine-open basis of a scheme, with
degree zero a quotient of the base and with finitely many degree-one generators
over each affine open. The pushout condition expresses extension of scalars. -/
structure ProjectiveAlgebra (Y : Scheme.{u}) where
  ring : Y.affineOpens → CommRingCat.{u}
  grade (U : Y.affineOpens) : ℕ → AddSubgroup (ring U)
  [graded (U : Y.affineOpens) : GradedRing (grade U)]
  coefficients (U : Y.affineOpens) : Γ(Y, U.1) ⟶ ring U
  coefficients_range (U : Y.affineOpens) :
    Set.range (coefficients U).hom = (grade U 0 : Set (ring U))
  finite_generators (U : Y.affineOpens) :
    ∃ (n : ℕ) (a : Fin n → ring U), (∀ i, a i ∈ grade U 1) ∧
      Algebra.adjoin (grade U 0) (Set.range a) = ⊤
  res {U V : Y.affineOpens} (h : V ≤ U) : grade U →+*ᵍ grade V
  res_id (U : Y.affineOpens) : (res (le_refl U)).toRingHom = RingHom.id (ring U)
  res_comp {U V W : Y.affineOpens} (h : V ≤ U) (g : W ≤ V) :
    (res (g.trans h)).toRingHom = (res g).toRingHom.comp (res h).toRingHom
  res_baseChange {U V : Y.affineOpens} (h : V ≤ U) :
    IsPushout (coefficients U) (Y.presheaf.map (homOfLE h).op)
      (CommRingCat.ofHom (res h).toRingHom) (coefficients V)
  irrelevant_le_map {U V : Y.affineOpens} (h : V ≤ U) :
    HomogeneousIdeal.irrelevant (grade V) ≤
      (HomogeneousIdeal.irrelevant (grade U)).map (res h)

instance {Y : Scheme.{u}} (A : ProjectiveAlgebra Y) (U : Y.affineOpens) :
    GradedRing (A.grade U) := A.graded U

/-- The structure map of the relative Proj restricted to an affine open of the base. -/
noncomputable def ProjectiveAlgebra.chartProjection {Y : Scheme.{u}}
    (A : ProjectiveAlgebra Y) (U : Y.affineOpens) : Proj (A.grade U) ⟶ U.1 :=
  Proj.toSpecZero (A.grade U) ≫
    Spec.map (CommRingCat.ofHom
      ((GradedRing.projZeroRingHom' (A.grade U)).comp (A.coefficients U).hom)) ≫
    U.2.isoSpec.inv

/-- EGA projectivity via a relative Proj. The isomorphisms over the affine opens
respect the maps to the base and the restrictions to smaller affine opens. -/
def IsProjective {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ (A : ProjectiveAlgebra Y)
    (e : ∀ U : Y.affineOpens, (f ⁻¹ᵁ U.1).toScheme ≅ Proj (A.grade U)),
    (∀ U, (e U).hom ≫ A.chartProjection U = morphismRestrict f U.1) ∧
    (∀ (U V : Y.affineOpens) (h : V ≤ U),
      (e V).hom ≫ Proj.map (A.res h) (A.irrelevant_le_map h) =
        X.homOfLE (f.preimage_mono h) ≫ (e U).hom)

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (X Y : Scheme.{u})
      (pX : X ⟶ Spec (CommRingCat.of k)) (pY : Y ⟶ Spec (CommRingCat.of k))
      (f : X ⟶ Y),
      f ≫ pY = pX →
      AlgebraicGeometry.IsReduced X → AlgebraicGeometry.IsReduced Y →
      IsProjective f →
      GeometricallyReduced f → GeometricallyConnected f →
      IsIso f.toLRSHom.toHom.c := by
  sorry

end OMA.S_mo_297404
