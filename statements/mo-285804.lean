import Mathlib

/-!
# Rational cohomology of a contractible G-space with finite stabilizers

Source: https://mathoverflow.net/questions/285804, asked by user109300.
Credit: @evnsnclr
-/

namespace OMA.S_mo_285804

open CategoryTheory Opposite AlgebraicTopology

universe u

/-- The homogeneous bar simplicial set, with n-simplices given by tuples of n + 1 elements. -/
def homogeneousBar (G : Type u) : SSet.{u} where
  obj n := (Fin (n.unop.len + 1) → G)
  map f := ↾fun a i ↦ a (f.unop.toOrderHom i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Left multiplication on all coordinates of the homogeneous bar construction. -/
def barTranslate {G : Type u} [Group G] (g : G) : homogeneousBar G ⟶ homogeneousBar G where
  app _ := ↾fun a i ↦ g * a i
  naturality _ _ _ := rfl

/-- The geometric realization of the homogeneous bar construction for G. -/
noncomputable abbrev EG (G : Type u) : TopCat.{u} := SSet.toTop.obj (homogeneousBar G)

noncomputable instance {G : Type u} [Group G] : MulAction G (EG G) where
  smul g e := SSet.toTop.map (barTranslate g) e
  one_smul e := by
    change SSet.toTop.map (barTranslate (1 : G)) e = e
    have h : barTranslate (1 : G) = 𝟙 (homogeneousBar G) := by
      ext n a
      funext i
      exact one_mul (a i)
    rw [h, CategoryTheory.Functor.map_id]
    rfl
  mul_smul g h e := by
    change SSet.toTop.map (barTranslate (g * h)) e =
      SSet.toTop.map (barTranslate g) (SSet.toTop.map (barTranslate h) e)
    have hm : barTranslate (g * h) = barTranslate h ≫ barTranslate g := by
      ext n a
      funext i
      exact mul_assoc g h (a i)
    rw [hm, CategoryTheory.Functor.map_comp]
    rfl

/-- The orbit space with the quotient topology. -/
abbrev OrbitSpace (G : Type u) [Group G] (X : Type u) [TopologicalSpace X]
    [MulAction G X] : TopCat.{u} :=
  TopCat.of (Quotient (MulAction.orbitRel G X))

/-- The Borel construction is the orbit space of the diagonal left action. -/
noncomputable abbrev Borel (G : Type u) [Group G] (X : Type u) [TopologicalSpace X]
    [MulAction G X] : TopCat.{u} :=
  OrbitSpace G (EG G × X)

/-- The projection sends the orbit of (e, x) to the orbit of x. -/
noncomputable def borelProjection (G : Type u) [Group G] (X : Type u) [TopologicalSpace X]
    [MulAction G X] : Borel G X ⟶ OrbitSpace G X := by
  let f : EG G × X → Quotient (MulAction.orbitRel G X) := fun p ↦ Quotient.mk'' p.2
  have hf : ∀ a b, MulAction.orbitRel G (EG G × X) a b → f a = f b := by
    intro a b hab
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hab)
    exact Quotient.sound' (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨g, congrArg Prod.snd hg⟩))
  exact TopCat.ofHom ⟨Quotient.lift f hf, (continuous_quotient_mk'.comp continuous_snd).quotient_lift hf⟩

/-- Rational singular cohomology via the cohomology of the ℚ-linear dual of singular chains. -/
noncomputable def rationalCohomology (n : ℕ) : TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj (ModuleCat.of ℚ (ULift.{u} ℚ))).op ⋙
    HomologicalComplex.opFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) ⋙
    (preadditiveYoneda.obj (ModuleCat.of ℚ (ULift.{u} ℚ))).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
    HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) n

/--
For a discrete group acting properly on the left on a contractible space with finite
stabilizers, the canonical projection from the Borel construction to the orbit space
induces an isomorphism in rational cohomology in every degree.

For the question's proper left action, the map (g, x) ↦ (g • x, x) is proper.
For its projection EG ×_G X → X/G, EG is modeled by the realization of the
homogeneous bar construction, and both orbit spaces have the quotient topology.
The diagonal left action gives the balanced product by using the right action
e · g = g⁻¹ • e on EG. The question writes H⁎(−; ℚ) for the cohomology of
the Teichmüller quotient and classifying space. We use ordinary singular cohomology
with coefficients in ℚ throughout. The pullback is tested in each nonnegative degree.
Its additive isomorphism is equivalent to a ℚ-linear isomorphism, since pullback
is ℚ-linear.

Control. For the order-two group reflecting an interval, equivariant contraction
to its midpoint reduces the comparison to that of the bar quotient with a point.
A rational rank computation using the normalized bar differential and the singular
chain differential of a point gave dimensions 1 in degree 0 and 0 in degrees 1
through 7 on both sides. The projection induces the unit-preserving map in degree 0.
Lean also checked by definitional equality that the projection sends the class of
(e, x) to the class of x.

Not stated here: the Teichmüller-space example and the ensuing comparison with BG,
since the general projection claim is the central question.
-/
theorem main :
    ∀ (G X : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
      [TopologicalSpace X] [MulAction G X] [ProperSMul G X] [ContractibleSpace X],
      (∀ x : X, Finite (MulAction.stabilizer G x)) → ∀ n : ℕ,
    IsIso ((rationalCohomology n).map (borelProjection G X).op) := by
  sorry

end OMA.S_mo_285804
