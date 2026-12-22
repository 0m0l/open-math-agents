import Mathlib

namespace OMA.S_mo_225468

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section

def continuousCoefficientPresheaf (E : Type (u + 1)) [Field E] [TopologicalSpace E]
    [IsTopologicalRing E] : Scheme.{u}ᵒᵖ ⥤ RingCat.{u + 1} where
  obj U := RingCat.of C(U.unop, E)
  map f := RingCat.ofHom
    { toFun := fun s => s.comp f.unop.base.hom
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id U := by ext s t; rfl
  map_comp f g := by ext s t; rfl

def continuousCoefficients (E : Type (u + 1)) [Field E] [TopologicalSpace E]
    [IsTopologicalRing E] : Sheaf Scheme.proetaleTopology RingCat.{u + 1} :=
  ⟨continuousCoefficientPresheaf E, by
    let : PreservesLimitsOfSize.{u, u + 1} (forget RingCat.{u + 1}) :=
      preservesLimitsOfSize_of_univLE.{u + 1, u + 1, u, u + 1} _
    refine (Presheaf.isSheaf_iff_isSheaf_comp Scheme.proetaleTopology
      (continuousCoefficientPresheaf E) (forget RingCat.{u + 1})).2 ?_
    exact Presheaf.IsSheaf.of_le Scheme.proetaleTopology_le_fpqcTopology
      (isSheaf_fpqcTopology_continuousMapPresheaf E)⟩

abbrev proetaleForget (X : Scheme.{u}) := Scheme.ProEt.forget X ⋙ Over.forget X

instance {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong (@WeaklyEtale : MorphismProperty Scheme.{u}) f :=
  ⟨fun _ _ => inferInstance⟩

instance {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong
      (@WeaklyEtale : MorphismProperty Scheme.{u}) f :=
  ⟨fun sq h => MorphismProperty.IsStableUnderBaseChange.of_isPullback sq h⟩

abbrev baseChange {X Y : Scheme.{u}} (f : X ⟶ Y) : Y.ProEt ⥤ X.ProEt :=
  MorphismProperty.Over.pullback (@WeaklyEtale : MorphismProperty Scheme.{u}) ⊤ f

instance {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (baseChange f).IsContinuous (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) := by
  let : MorphismProperty.IsStableUnderComposition
      (@WeaklyEtale : MorphismProperty Scheme.{u}) :=
    WeaklyEtale.instIsMultiplicativeScheme.toIsStableUnderComposition
  have htop (S : Scheme.{u}) : Scheme.ProEt.topology S =
      (Scheme.ProEt.forget S).restrictedTopology (Scheme.proetaleTopology.over S) :=
    MorphismProperty.toGrothendieck_comap_forget_eq_restrictedTopology (S := S) _
      Scheme.proetalePrecoverage_le_precoverage_weaklyEtale
  have hcomp : CoverPreserving (Scheme.ProEt.topology Y) (Scheme.proetaleTopology.over X)
      (baseChange f ⋙ Scheme.ProEt.forget X) :=
    CoverPreserving.comp _ _ (CoverPreserving.of_isContinuous (Scheme.ProEt.forget Y) _ _)
      (GrothendieckTopology.coverPreserving_overPullback Scheme.proetaleTopology f)
  let : PreservesFiniteLimits (baseChange f) := by
    constructor
    intro J _ _
    let : PreservesLimitsOfShape J (baseChange f ⋙ Scheme.ProEt.forget X) :=
      inferInstanceAs (PreservesLimitsOfShape J (Scheme.ProEt.forget Y ⋙ Over.pullback f))
    exact preservesLimitsOfShape_of_reflects_of_preserves (baseChange f) (Scheme.ProEt.forget X)
  let : RepresentablyFlat (baseChange f) := flat_of_preservesFiniteLimits _
  apply (Functor.isContinuous_iff_coverPreserving).2
  constructor
  intro U S hS
  rw [htop X]
  apply Functor.mem_restrictedTopology_of_functorPushforward_mem
  rw [← Sieve.functorPushforward_comp]
  exact hcomp.cover_preserve hS

/-- The small pro-étale site, with morphisms lifted to the module universe. -/
abbrev AdicSite (X : Scheme.{u}) := AsSmall.{u + 1} X.ProEt

abbrev adicSiteEquivalence (X : Scheme.{u}) : X.ProEt ≌ AdicSite X := AsSmall.equiv

abbrev adicSiteDown (X : Scheme.{u}) := (adicSiteEquivalence X).inverse

abbrev adicTopology (X : Scheme.{u}) :=
  (adicSiteDown X).inducedTopology (Scheme.ProEt.topology X)

abbrev adicBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y) : AdicSite Y ⥤ AdicSite X :=
  (adicSiteDown Y ⋙ baseChange f) ⋙ (adicSiteEquivalence X).functor

instance {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (adicBaseChange f).IsContinuous (adicTopology Y) (adicTopology X) := by
  have h : (adicSiteDown Y ⋙ baseChange f).IsContinuous
      (adicTopology Y) (Scheme.ProEt.topology X) :=
    Functor.isContinuous_comp _ _ _ (Scheme.ProEt.topology Y) _
  exact Functor.isContinuous_comp _ _ _ (Scheme.ProEt.topology X) _

def coefficientSheaf (E : Type (u + 1)) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    (X : Scheme.{u}) : Sheaf (adicTopology X) RingCat.{u + 1} :=
  ((adicSiteDown X).sheafPushforwardContinuous _ (adicTopology X)
      (Scheme.ProEt.topology X)).obj
    (((proetaleForget X).sheafPushforwardContinuous _ (Scheme.ProEt.topology X)
      Scheme.proetaleTopology).obj (continuousCoefficients E))

def coefficientMap (E : Type (u + 1)) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    coefficientSheaf E Y ⟶
      ((adicBaseChange f).sheafPushforwardContinuous RingCat
        (adicTopology Y) (adicTopology X)).obj (coefficientSheaf E X) where
  hom.app U := (continuousCoefficientPresheaf E).map (.op <| pullback.fst ((adicSiteDown Y).obj U.unop).hom f)
  hom.naturality := by
    intro U V g
    change (continuousCoefficientPresheaf E).map _ ≫
        (continuousCoefficientPresheaf E).map _ =
      (continuousCoefficientPresheaf E).map _ ≫
        (continuousCoefficientPresheaf E).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    apply Quiver.Hom.unop_inj
    let g' := (adicSiteDown Y).map g.unop
    change pullback.fst _ f ≫ g'.left = ((baseChange f).map g').left ≫ pullback.fst _ f
    exact (pullback.lift_fst _ _ _).symm

instance (E : Type (u + 1)) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (PresheafOfModules.pushforward.{u + 1} (coefficientMap E f).hom).IsRightAdjoint := by
  let φ : (coefficientSheaf E Y).obj ⟶
      (adicBaseChange f).op ⋙ (coefficientSheaf E X).obj := (coefficientMap E f).hom
  exact PresheafOfModules.instIsRightAdjointPushforward φ

abbrev AdicSheaf (E : Type (u + 1)) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    (X : Scheme.{u}) := SheafOfModules.{u + 1} (coefficientSheaf E X)

/-- The ordinary sheaf-of-modules pullback and pushforward. -/
abbrev adicAdjunction (E : Type (u + 1)) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (coefficientMap E f)

def AdicConstant {E : Type (u + 1)} [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {X : Scheme.{u}} (L : AdicSheaf E X) : Prop :=
  ∃ n : ℕ, Nonempty (L ≅ SheafOfModules.free (ULift.{u + 1} (Fin n)))

def IsAdicLocalSystem {E : Type (u + 1)} [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {X : Scheme.{u}} (L : AdicSheaf E X) : Prop :=
  ∃ 𝒰 : Scheme.Cover.{u, u} Scheme.proetalePrecoverage X,
    ∀ i : 𝒰.I₀,
      AdicConstant ((SheafOfModules.pullback.{u + 1} (coefficientMap E (𝒰.f i))).obj L)

abbrev spectrum (k : Type u) [Field k] : Scheme.{u} := Spec (CommRingCat.of k)

def IsSmoothVarietyOver {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ spectrum k) : Prop :=
  AlgebraicGeometry.IsIntegral X ∧ Smooth s ∧ QuasiCompact s ∧ IsSeparated s

/--
The ℓ-adic adjunction question of Yellow Pig.
https://mathoverflow.net/questions/225468

Suppose a morphism of smooth algebraic varieties has connected fibers and
an ℓ-adic local system on its source is constant on every geometric fiber.
Its ordinary pullback of its ordinary pushforward maps to the original local
system by the adjunction counit. The question asks whether this map is an
isomorphism.

In the opening sentence, a variety is taken to be an integral separated
scheme of finite type over a field, and the morphism is over the common
base field. Connectedness is tested on each residue-field fiber, as in
that sentence, with the convention that connected spaces are nonempty.
https://stacks.math.columbia.edu/tag/004S

The proper-case answer explicitly distinguishes this hypothesis from
geometric connectedness. The phrase every fiber in the
triviality hypothesis is read using the geometric fiber square in that
answer. The quantifier includes geometric points over every point of the
base, including the generic point. https://mathoverflow.net/a/225535

The phrase ℓ-adic local system is interpreted in the rational coefficient
convention. A finite extension E of the ℓ-adic field is allowed as a field of
definition, and a local system is a finite locally free module over the
sheaf of continuous E-valued functions on the small pro-étale site.
See Definition 6.8.3 of https://arxiv.org/abs/1309.1198.

Not stated here: the parenthetical Zariski locally trivial case is a
specialization of the opening question.

For the identity morphism the counit is an isomorphism. For the
multiple-fiber control over ℂ, let t = v²(1 + vw) map the basic open
D(1 + vw) in the affine plane to the affine line. Take the sign system
of the cover z² = 1 + vw. For t nonzero the fiber is the multiplicative
group with coordinate v, and its two geometric roots are ±√t/v.
The fiber at zero has equation v² = 0 and roots ±(1 + vw/2).
The fibers are connected and the sign system splits after each
geometric base change, including at the generic point. A finite-field
check compared the roots of z² = 1 + vw and (vz)² = t over F₂₅ at
the allowed F₅ pairs with v nonzero. At the remaining pairs it checked
the roots ±1. In total it tested 21 pairs.

Over the strict henselization at zero, t has odd valuation and the
generic double cover is integral. The cover is flat over the strict
henselization, so the generic fiber is dense and the cover is
connected. The sign sections vanish there, giving a zero pushforward
stalk by the stalk formula. The original system has rank one over the
special fiber. This is the multiple-fiber obstruction raised in the
answer.
https://mathoverflow.net/a/225533
https://stacks.math.columbia.edu/tag/0991
-/
theorem main : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (sX : X ⟶ spectrum k) (sY : Y ⟶ spectrum k) (f : X ⟶ Y)
    (_hf : f ≫ sY = sX) (_hX : IsSmoothVarietyOver sX) (_hY : IsSmoothVarietyOver sY)
    (_hconn : ∀ y : Y, ConnectedSpace (f.fiber y))
    (ℓ : ℕ) [Fact ℓ.Prime] (E : Type (u + 1)) [NormedField E]
    [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    (L : AdicSheaf E X) (_hL : IsAdicLocalSystem L)
    (_htriv : ∀ (K : Type u) [Field K] [IsAlgClosed K] (y : spectrum K ⟶ Y),
      AdicConstant ((SheafOfModules.pullback.{u + 1}
        (coefficientMap E (pullback.fst f y))).obj L)),
    IsIso ((adicAdjunction E f).counit.app L) := by
  sorry

end

end OMA.S_mo_225468
