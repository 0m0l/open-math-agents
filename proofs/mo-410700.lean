import OMAStatements.S_mo_410700

/-
Crux. For every type k : Type u with a field structure, every X Y : Over (FieldBase k),
every f : X ⟶ Y, and every x : H1 (additiveStructureSheaf Y.left),
pullbackOnPic (baseChangeMap f (𝟙 (DualBase k))) (infinitesimalClass Y x) =
  infinitesimalClass X (pullbackOnStructureH1 f.left x).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Opposite TopologicalSpace AlgebraicGeometry OMA.S_mo_410700
open scoped AlgebraicGeometry MonObj

universe u v
noncomputable section

-- Represent a degree-one class using the cokernel of an embedding into an injective.
private theorem mapExtOne_compare
    {C D E : Type*} [Category C] [Category D] [Category E]
    [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C]
    [HasExt.{v} C] [HasExt.{v} D] [HasExt.{v} E]
    (G : C ⥤ D) (F : D ⥤ E) (H : C ⥤ E)
    [G.Additive] [F.Additive] [H.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteLimits F] [PreservesFiniteLimits H]
    [PreservesFiniteColimits G] [PreservesFiniteColimits F] [PreservesFiniteColimits H]
    (α : H ⟶ G ⋙ F) {A B : C} (e : Ext.{v} A B 1) :
    (e.mapExactFunctor H).comp (Ext.mk₀ (α.app B)) (add_zero 1) =
      (Ext.mk₀ (α.app A)).comp ((e.mapExactFunctor G).mapExactFunctor F) (zero_add 1) := by
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι B))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  obtain ⟨r, hr⟩ := Ext.covariant_sequence_exact₁ A hS e
    (Ext.eq_zero_of_injective _) (zero_add 1)
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).surjective r
  rw [← hr]
  rw [Ext.mapExactFunctor_comp G, Ext.mapExactFunctor_comp F, Ext.mapExactFunctor_comp H]
  simp only [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass]
  erw [Ext.mapExactFunctor_extClass F (hS.map_of_exact G)]
  have hn := (hS.map_of_exact H).extClass_naturality
    ((hS.map_of_exact G).map_of_exact F) (S.mapNatTrans α)
  change (hS.map_of_exact H).extClass.comp (Ext.mk₀ (α.app B)) (add_zero 1) =
    (Ext.mk₀ (α.app S.X₃)).comp ((hS.map_of_exact G).map_of_exact F).extClass (zero_add 1) at hn
  erw [Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (H.map s)) _ _ (zero_add 1), hn,
    Ext.mk₀_comp_mk₀_assoc, α.naturality s]
  exact (Ext.mk₀_comp_mk₀_assoc _ _ _).symm

private theorem adjointUniq_mate
    {C D : Type*} [Category C] [Category D]
    {L L' : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) (b : L' ⊣ R)
    {A : C} {B : D} (w : A ⟶ R.obj B) :
    (a.homEquiv A B).symm w =
      (a.leftAdjointUniq b).hom.app A ≫ (b.homEquiv A B).symm w := by
  apply (a.homEquiv A B).injective
  rw [Equiv.apply_symm_apply, a.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app]
  rw [← b.homEquiv_unit, Equiv.apply_symm_apply]

private abbrev L {X Y : TopCat.{u}} (f : X ⟶ Y) :=
  TopCat.Sheaf.pullback AddCommGrpCat.{u} f

private abbrev R {X Y : TopCat.{u}} (f : X ⟶ Y) :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{u} f

private abbrev pullAdj {X Y : TopCat.{u}} (f : X ⟶ Y) :=
  TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f

private abbrev constAdj (X : TopCat.{u}) :=
  constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
    (isTerminalTop : IsTerminal (⊤ : Opens X))

local instance pullback_preservesFiniteLimits {X Y : TopCat.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (L f) := by
  dsimp [L, TopCat.Sheaf.pullback]
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

local instance pullback_additive {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (L f).Additive :=
  (L f).additive_of_preserves_binary_products

private def pullComp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    L (f ≫ g) ≅ L g ⋙ L f :=
  (pullAdj (f ≫ g)).leftAdjointUniq ((pullAdj g).comp (pullAdj f))

set_option maxRecDepth 1600 in
private theorem constantPullback_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (constantPullback (f ≫ g)).hom ≫ (pullComp f g).hom.app (ConstantIntegers Z) =
      (constantPullback f).hom ≫ (L f).map (constantPullback g).hom := by
  let I := AddCommGrpCat.of (ULift.{u} ℤ)
  let a := pullAdj f
  let b := pullAdj g
  let c := pullAdj (f ≫ g)
  let U := constAdj X
  let V := constAdj Y
  let W := constAdj Z
  -- Evaluating a pushforward at the top open gives global sections on the source.
  have h := Adjunction.leftAdjointCompIso_assoc W b a V c U
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (by
      apply Iso.ext
      apply NatTrans.ext
      funext A
      change (𝟙 _ ≫ 𝟙 _) = 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _)
      simp)
  have he := NatTrans.congr_app (congrArg Iso.inv h) I
  change (constantPullback (f ≫ g)).hom ≫ (pullComp f g).hom.app (ConstantIntegers Z) =
    ((constantPullback f).hom ≫ (L f).map (constantPullback g).hom) ≫ 𝟙 _ at he
  simpa only [Category.comp_id] using he

set_option maxRecDepth 1600 in
set_option maxHeartbeats 800000 in
private theorem pullH1_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {A : AbelianSheaf Z} {B : AbelianSheaf Y} {C : AbelianSheaf X}
    (v : A ⟶ (R g).obj B) (w : B ⟶ (R f).obj C) (x : H1 A) :
    pullH1 f w (pullH1 g v x) = pullH1 (f ≫ g) (v ≫ (R g).map w) x := by
  let a := pullAdj f
  let b := pullAdj g
  let c := pullAdj (f ≫ g)
  let v' := (b.homEquiv A B).symm v
  let w' := (a.homEquiv B C).symm w
  have hw : (c.homEquiv A C).symm (v ≫ (R g).map w) =
      (pullComp f g).hom.app A ≫ (L f).map v' ≫ w' := by
    rw [adjointUniq_mate c (b.comp a)]
    have he := congrFun (congrFun (Adjunction.comp_homEquiv b a) A) C
    have hs := congrArg (fun e => e.symm (v ≫ (R g).map w)) he
    erw [hs]
    change (pullComp f g).hom.app A ≫
      (a.homEquiv _ _).symm ((b.homEquiv _ _).symm (v ≫ (R g).map w)) = _
    erw [b.homEquiv_naturality_right_symm v w, a.homEquiv_naturality_left_symm v' w]
  change (Ext.mk₀ (constantPullback f).hom).comp
      ((((Ext.mk₀ (constantPullback g).hom).comp
        ((x.mapExactFunctor (L g)).comp (Ext.mk₀ v') (add_zero 1)) (zero_add 1)).mapExactFunctor
          (L f)).comp (Ext.mk₀ w') (add_zero 1)) (zero_add 1) =
    (Ext.mk₀ (constantPullback (f ≫ g)).hom).comp
      ((x.mapExactFunctor (L (f ≫ g))).comp
        (Ext.mk₀ ((c.homEquiv A C).symm (v ≫ (R g).map w))) (add_zero 1)) (zero_add 1)
  erw [hw]
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    Ext.mk₀_comp_mk₀]
  rw [← constantPullback_comp f g, ← Ext.mk₀_comp_mk₀_assoc]
  congr 1
  have he := mapExtOne_compare (L g) (L f) (L (f ≫ g)) (pullComp f g).hom x
  simpa only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀] using
    (congrArg (fun e => e.comp (Ext.mk₀ ((L f).map v' ≫ w')) (add_zero 1)) he).symm

private abbrev structureMap {X Y : Scheme.{u}} (f : X ⟶ Y) :
    additiveStructureSheaf Y ⟶ (R f.base).obj (additiveStructureSheaf X) :=
  ⟨Functor.whiskerRight f.c forgetToAdd.{u}⟩

private abbrev unitsMap {X Y : Scheme.{u}} (f : X ⟶ Y) :
    unitsSheaf Y ⟶ (R f.base).obj (unitsSheaf X) :=
  ⟨Functor.whiskerRight f.c unitsToAdd.{u}⟩

private theorem epsilonOn_comp {k : Type u} [Field k] {X Y : Scheme.{u}}
    (g : X ⟶ Y) (q : Y ⟶ (DualBase k).left) (V : Y.Opens) :
    g.app V (epsilonOn q V) = epsilonOn (g ≫ q) (g ⁻¹ᵁ V) := by
  unfold epsilonOn
  erw [g.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

private theorem epsilonUnits_comp_source {k : Type u} [Field k] {X Y W : Scheme.{u}}
    (g : X ⟶ W) (p : W ⟶ Y) (q : W ⟶ (DualBase k).left) :
    epsilonUnits p q ≫ (R p.base).map (unitsMap g) =
      epsilonUnits (g ≫ p) (g ≫ q) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext a
  apply Units.ext
  change g.app (p ⁻¹ᵁ U.unop) (1 + epsilonOn q (p ⁻¹ᵁ U.unop) * p.app U.unop a) =
    1 + epsilonOn (g ≫ q) (g ⁻¹ᵁ (p ⁻¹ᵁ U.unop)) * g.app (p ⁻¹ᵁ U.unop) (p.app U.unop a)
  rw [map_add, map_one, map_mul, epsilonOn_comp]

private theorem epsilonUnits_comp_target {k : Type u} [Field k] {X Y W : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ (DualBase k).left) (f : X ⟶ Y) :
    structureMap f ≫ (R f.base).map (epsilonUnits p q) = epsilonUnits (p ≫ f) q := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext a
  rfl

private theorem infinitesimalClass_natural {k : Type u} [Field k]
    {X Y : Over (FieldBase k)} (f : X ⟶ Y) (x : H1 (additiveStructureSheaf Y.left)) :
    pullbackOnPic (baseChangeMap f (𝟙 (DualBase k))) (infinitesimalClass Y x) =
      infinitesimalClass X (pullbackOnStructureH1 f.left x) := by
  let pX := pullback.fst X.hom (DualBase k).hom
  let pY := pullback.fst Y.hom (DualBase k).hom
  let qX := pullback.snd X.hom (DualBase k).hom
  let qY := pullback.snd Y.hom (DualBase k).hom
  let g := baseChangeMap f (𝟙 (DualBase k))
  have hp : g ≫ pY = pX ≫ f.left := pullback.lift_fst _ _ _
  have hq : g ≫ qY = qX := by
    calc
      g ≫ qY = qX ≫ Over.Hom.left (𝟙 (DualBase k)) := pullback.lift_snd _ _ _
      _ = qX := Category.comp_id _
  change pullH1 g.base (unitsMap g) (pullH1 pY.base (epsilonUnits pY qY) x) =
    pullH1 pX.base (epsilonUnits pX qX) (pullH1 f.left.base (structureMap f.left) x)
  rw [pullH1_comp g.base pY.base, pullH1_comp pX.base f.left.base]
  erw [epsilonUnits_comp_source g pY qY, epsilonUnits_comp_target pX qX f.left]
  change pullH1 (g ≫ pY).base (epsilonUnits (g ≫ pY) (g ≫ qY)) x =
    pullH1 (pX ≫ f.left).base (epsilonUnits (pX ≫ f.left) qX) x
  rw [hp, hq]

private theorem infinitesimalClass_injective {k : Type u} [Field k]
    {X : Over (FieldBase k)} [GrpObj X] (J : Jacobian X) :
    Function.Injective (infinitesimalClass X) := by
  intro x y h
  let _ : IsOpenImmersion J.inclusion.left := J.open_immersion
  have hi : Mono J.inclusion.left := inferInstance
  obtain ⟨s, rfl⟩ := J.tangentCoordinates.surjective x
  obtain ⟨t, rfl⟩ := J.tangentCoordinates.surjective y
  rw [← J.tangent_class s, ← J.tangent_class t] at h
  have ht := (J.represent (DualBase k)).injective (Subtype.ext h)
  have hl := congrArg Over.Hom.left ht
  have hst : s = t := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    exact (cancel_mono J.inclusion.left).1 hl
  rw [hst]

theorem OMA.solution : type_of% @OMA.S_mo_410700.main := by
  intro k _ _ X Y _ _ _ _ _ _ _ _ f _ _ JX JY dual _ hdual
  funext t
  change JX.tangentCoordinates (differential dual t) =
    pullbackOnStructureH1 f.left (JY.tangentCoordinates t)
  apply infinitesimalClass_injective JX
  rw [← infinitesimalClass_natural f, ← JX.tangent_class, ← JY.tangent_class]
  change (JX.represent _ ((t.val ≫ dual) ≫ JX.inclusion)).val = _
  rw [Category.assoc]
  exact hdual (DualBase k) t.val
