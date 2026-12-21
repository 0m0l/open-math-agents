import OMAStatements.S_mo_407281

/-
Crux. Let C be any small category, V its category of presheaves, M any
V-enriched category with cotensors, and F : M ⥤ V any cotensor-preserving
enriched functor. For every A in V, every T and X in M, and every cotensor
evaluation e : A ⟶ M(T,X), the map Φₑ : V(𝟙,F(T)) → V(A,F(X)) obtained
by evaluating the image of e at a global element is a bijection.
For every B in V, f : B ⟶ A, and t : 𝟙 ⟶ F(T),
Φ_{f ≫ e}(t) = f ≫ Φₑ(t). For every Y in M, B in V, g : B ⟶ M(X,Y),
and t : 𝟙 ⟶ F(T), evaluating the enriched composite of e and g at t
gives (Φₑ(t) ▷ B) followed by the transpose of F applied to g.
-/

namespace OMA.MO407281

open CategoryTheory CategoryTheory.Limits CategoryTheory.Enriched
open CategoryTheory.MonoidalClosed
open Opposite MonoidalCategory
open scoped MonoidalClosed MonoidalClosed.FunctorCategory

universe s v w u z

noncomputable section


section Cotensor

variable {V : Type v} [Category.{s} V] [MonoidalCategory V]
  [BraidedCategory V] [MonoidalClosed V]
variable {D : Type w} [Category.{s} D] [EnrichedOrdinaryCategory V D]

open OMA.S_mo_407281

private def pointEquiv (A B : V) : (𝟙_ V ⟶ (ihom A).obj B) ≃ (A ⟶ B) :=
  ((ihom.adjunction A).homEquiv (𝟙_ V) B).symm.trans (Iso.homCongr (ρ_ A) (Iso.refl B))

@[simp] private lemma pointEquiv_apply {A B : V} (f : 𝟙_ V ⟶ (ihom A).obj B) :
    pointEquiv A B f = (ρ_ A).inv ≫ uncurry f := by
  change (ρ_ A).inv ≫ uncurry f ≫ 𝟙 B = _
  simp

/-- The ordinary universal property of a specified cotensor. -/
private def cotEquiv {A : V} {P X : D} {e : A ⟶ (P ⟶[V] X)}
    (he : IsCotensor e) (Y : D) : (Y ⟶ P) ≃ (A ⟶ (Y ⟶[V] X)) :=
  haveI := he Y
  (eHomEquiv V).trans
    ((asIso (cotensorComparison e Y)).homToEquiv.trans (pointEquiv A _))

@[simp] private lemma cotEquiv_apply {A : V} {P X : D}
    {e : A ⟶ (P ⟶[V] X)} (he : IsCotensor e) {Y : D} (f : Y ⟶ P) :
    cotEquiv he Y f = e ≫ eHomWhiskerRight V f X := by
  change pointEquiv A _ (eHomEquiv V f ≫ cotensorComparison e Y) = _
  simp only [pointEquiv_apply, cotensorComparison, uncurry_natural_left, uncurry_curry,
    Category.assoc]
  rw [reassoc_of% BraidedCategory.braiding_naturality_right, rightUnitor_inv_braiding_assoc,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  rfl

private structure Powers where
  obj : V → D → D
  ev : ∀ A X, A ⟶ (obj A X ⟶[V] X)
  isCotensor : ∀ A X, IsCotensor (ev A X)

private def Powers.choose (h : HasCotensors V D) : Powers (V := V) (D := D) where
  obj A X := (h A X).choose
  ev A X := (h A X).choose_spec.choose
  isCotensor A X := (h A X).choose_spec.choose_spec

variable (P : Powers (V := V) (D := D))

private def Powers.equiv (A : V) (X Y : D) :
    (Y ⟶ P.obj A X) ≃ (A ⟶ (Y ⟶[V] X)) :=
  cotEquiv (P.isCotensor A X) Y

@[simp] private lemma Powers.equiv_apply {A : V} {X Y : D} (f : Y ⟶ P.obj A X) :
    P.equiv A X Y f = P.ev A X ≫ eHomWhiskerRight V f X :=
  cotEquiv_apply _ _

private lemma Powers.equiv_comp {A : V} {X Y Z : D}
    (f : Y ⟶ Z) (g : Z ⟶ P.obj A X) :
    P.equiv A X Y (f ≫ g) = P.equiv A X Z g ≫ eHomWhiskerRight V f X := by
  simp [eHomWhiskerRight_comp]

private def Powers.pre {A B : V} (f : A ⟶ B) (X : D) : P.obj B X ⟶ P.obj A X :=
  (P.equiv A X _).symm (f ≫ P.ev B X)

@[simp] private lemma Powers.ev_pre {A B : V} (f : A ⟶ B) (X : D) :
    P.ev A X ≫ eHomWhiskerRight V (P.pre f X) X = f ≫ P.ev B X :=
  (P.equiv_apply _).symm.trans ((P.equiv A X _).apply_symm_apply _)

@[simp] private lemma Powers.ev_pre_assoc {A B : V} (f : A ⟶ B) (X : D)
    {T : V} (k : (P.obj B X ⟶[V] X) ⟶ T) :
    P.ev A X ≫ eHomWhiskerRight V (P.pre f X) X ≫ k = f ≫ P.ev B X ≫ k :=
  (reassoc_of% Powers.ev_pre) P f X k

private def Powers.post (A : V) {X Y : D} (f : X ⟶ Y) : P.obj A X ⟶ P.obj A Y :=
  (P.equiv A Y _).symm (P.ev A X ≫ eHomWhiskerLeft V _ f)

@[simp] private lemma Powers.ev_post (A : V) {X Y : D} (f : X ⟶ Y) :
    P.ev A Y ≫ eHomWhiskerRight V (P.post A f) Y = P.ev A X ≫ eHomWhiskerLeft V _ f :=
  (P.equiv_apply _).symm.trans ((P.equiv A Y _).apply_symm_apply _)

@[simp] private lemma Powers.ev_post_assoc (A : V) {X Y : D} (f : X ⟶ Y)
    {T : V} (k : (P.obj A X ⟶[V] Y) ⟶ T) :
    P.ev A Y ≫ eHomWhiskerRight V (P.post A f) Y ≫ k =
      P.ev A X ≫ eHomWhiskerLeft V (P.obj A X) f ≫ k :=
  (reassoc_of% Powers.ev_post) P A f k

private def Powers.weight (X : D) : Vᵒᵖ ⥤ D where
  obj A := P.obj A.unop X
  map f := P.pre f.unop X
  map_id A := by
    apply (P.equiv A.unop X _).injective
    simp
  map_comp {A B C} f g := by
    apply (P.equiv C.unop X _).injective
    simp [eHomWhiskerRight_comp]

private def Powers.target (A : V) : D ⥤ D where
  obj X := P.obj A X
  map f := P.post A f
  map_id X := by
    apply (P.equiv A X _).injective
    simp
  map_comp {X Y Z} f g := by
    apply (P.equiv A Z _).injective
    simp only [Powers.equiv_apply, Powers.ev_post, eHomWhiskerRight_comp, Category.assoc,
      Powers.ev_post_assoc, eHomWhiskerLeft_comp]
    rw [eHom_whisker_exchange, Powers.ev_post_assoc]

private def Powers.weightAdj (X : D) : ((eHomFunctor V D).flip.obj X).rightOp ⊣ P.weight X :=
  Adjunction.mkOfHomEquiv
    { homEquiv Y A := (opEquiv _ _).trans (P.equiv A.unop X Y).symm
      homEquiv_naturality_left_symm f g := by
        apply Quiver.Hom.unop_inj
        change P.equiv _ _ _ (f ≫ g) = P.equiv _ _ _ g ≫ eHomWhiskerRight V f X
        exact P.equiv_comp f g
      homEquiv_naturality_right f g := by
        apply (P.equiv _ _ _).injective
        change (P.equiv _ _ _) ((P.equiv _ _ _).symm (g.unop ≫ f.unop)) =
          P.equiv _ _ _ ((P.equiv _ _ _).symm f.unop ≫ P.pre g.unop X)
        rw [Equiv.apply_symm_apply, Powers.equiv_comp, Powers.equiv_apply, Powers.ev_pre,
          Category.assoc]
        congr 1
        rw [← Powers.equiv_apply]
        exact ((P.equiv (unop _) X _).apply_symm_apply f.unop).symm }

private lemma Powers.equiv_post {A : V} {X Y Z : D}
    (f : X ⟶ Z) (g : Y ⟶ P.obj A X) :
    P.equiv A Z Y (g ≫ P.post A f) =
      P.equiv A X Y g ≫ eHomWhiskerLeft V Y f := by
  simp only [Powers.equiv_apply, eHomWhiskerRight_comp, Category.assoc, Powers.ev_post_assoc]
  rw [eHom_whisker_exchange]

private def Powers.targetHomIso (A : V) (Y : D) :
    P.target A ⋙ coyoneda.obj (op Y) ≅ eCoyoneda V Y ⋙ coyoneda.obj (op A) :=
  NatIso.ofComponents (fun X => (P.equiv A X Y).toIso) (by
    intro X Z f
    ext g
    exact P.equiv_post f g)

private lemma Powers.target_preserves [HasConicalLimitsOfSize.{s,s} V D] (A : V) :
    PreservesLimitsOfSize.{s,s} (P.target A) where
  preservesLimitsOfShape := ⟨fun {F} => ⟨fun {c} hc => ⟨by
    apply coyonedaJointlyReflectsLimits
    intro Y
    letI : PreservesLimit F (eCoyoneda V Y.unop) := inferInstance
    letI : PreservesLimit F (P.target A ⋙ coyoneda.obj Y) :=
      preservesLimit_of_natIso F (P.targetHomIso A Y.unop).symm
    exact isLimitOfPreserves (P.target A ⋙ coyoneda.obj Y) hc⟩⟩⟩

/-- Composing the cotensor evaluation with a generalized arrow. -/
private def Powers.action {A B : V} {X Y : D} (g : B ⟶ (X ⟶[V] Y)) :
    P.obj A X ⟶ P.obj (A ⊗ B) Y :=
  (P.equiv _ _ _).symm ((P.ev A X ⊗ₘ g) ≫ eComp V _ _ _)

@[simp] private lemma Powers.ev_action {A B : V} {X Y : D}
    (g : B ⟶ (X ⟶[V] Y)) :
    P.ev (A ⊗ B) Y ≫ eHomWhiskerRight V (P.action g) Y =
      (P.ev A X ⊗ₘ g) ≫ eComp V _ _ _ :=
  (P.equiv_apply _).symm.trans ((P.equiv _ _ _).apply_symm_apply _)

@[simp] private lemma Powers.ev_action_assoc {A B : V} {X Y : D}
    (g : B ⟶ (X ⟶[V] Y)) {T : V} (k : (P.obj A X ⟶[V] Y) ⟶ T) :
    P.ev (A ⊗ B) Y ≫ eHomWhiskerRight V (P.action g) Y ≫ k =
      (P.ev A X ⊗ₘ g) ≫ eComp V _ _ _ ≫ k :=
  (reassoc_of% Powers.ev_action) P g k

private lemma Powers.action_natural {A A' B B' : V} {X Y : D}
    (f : A' ⟶ A) (g : B ⟶ (X ⟶[V] Y)) (h : B' ⟶ B) :
    P.pre f X ≫ P.action (h ≫ g) =
      P.action g ≫ P.pre (f ⊗ₘ h) Y := by
  apply (P.equiv (A' ⊗ B') Y _).injective
  simp only [Powers.equiv_apply, eHomWhiskerRight_comp, Category.assoc, Powers.ev_action_assoc,
    Powers.ev_pre_assoc, eComp_eHomWhiskerRight, tensorHom_comp_whiskerRight_assoc, Powers.ev_pre,
    tensorHom_comp_tensorHom_assoc]
  rw [Powers.ev_action, tensorHom_comp_tensorHom_assoc]

private lemma Powers.action_id (A : V) (X : D) :
    P.action (eId V X) = P.pre (ρ_ A).hom X := by
  apply (P.equiv (A ⊗ 𝟙_ V) X _).injective
  simp only [Powers.equiv_apply, Powers.ev_action, Powers.ev_pre]
  rw [← cancel_epi (ρ_ A).inv, rightUnitor_inv_comp_tensorHom_assoc, e_comp_id,
    Iso.inv_hom_id_assoc, Category.comp_id]

private lemma Powers.action_unit {A : V} {X Y : D} (f : X ⟶ Y) :
    P.action (eHomEquiv V f) = P.post A f ≫ P.pre (ρ_ A).hom Y := by
  apply (P.equiv (A ⊗ 𝟙_ V) Y _).injective
  simp only [Powers.equiv_apply, Powers.ev_action, eHomWhiskerRight_comp, Category.assoc,
    Powers.ev_pre_assoc, Powers.ev_post, eHomWhiskerLeft]
  rw [← cancel_epi (ρ_ A).inv, rightUnitor_inv_comp_tensorHom_assoc, Iso.inv_hom_id_assoc]

private lemma Powers.action_assoc {A B E : V} {X Y Z : D}
    (f : B ⟶ (X ⟶[V] Y)) (g : E ⟶ (Y ⟶[V] Z)) :
    P.action (A := A) f ≫ P.action (A := A ⊗ B) g =
      P.action (A := A) ((f ⊗ₘ g) ≫ eComp V X Y Z) ≫ P.pre (α_ A B E).hom Z := by
  apply (P.equiv ((A ⊗ B) ⊗ E) Z _).injective
  simp only [Powers.equiv_apply, eHomWhiskerRight_comp, Category.assoc, Powers.ev_action_assoc,
    Powers.ev_pre_assoc, eComp_eHomWhiskerRight, tensorHom_comp_whiskerRight_assoc, Powers.ev_action]
  rw [← tensorHom_comp_whiskerRight_assoc, ← e_assoc',
    associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc]


private def Powers.unitIso : P.target (𝟙_ V) ≅ 𝟭 D := by
  let I (X : D) : X ≅ P.obj (𝟙_ V) X :=
    { hom := (P.equiv (𝟙_ V) X X).symm (eId V X)
      inv := (eHomEquiv V).symm (P.ev (𝟙_ V) X)
      hom_inv_id := by
        apply (eHomEquiv V).injective
        simp only [eHomEquiv_comp, eHomEquiv_id, Equiv.apply_symm_apply,
          leftUnitor_inv_comp_tensorHom_assoc]
        change P.ev (𝟙_ V) X ≫ eHomWhiskerRight V _ X = _
        rw [← Powers.equiv_apply, Equiv.apply_symm_apply]
      inv_hom_id := by
        apply (P.equiv (𝟙_ V) X _).injective
        rw [Powers.equiv_comp, Equiv.apply_symm_apply, Powers.equiv_apply,
          eHomWhiskerRight_id, Category.comp_id, ← eHomEquiv_id]
        rw [eHomWhiskerRight, ← leftUnitor_inv_comp_tensorHom_assoc,
          ← eHomEquiv_comp, Category.comp_id, Equiv.apply_symm_apply] }
  refine NatIso.ofComponents (fun X => (I X).symm) ?_
  intro X Y f
  change P.post (𝟙_ V) f ≫ (eHomEquiv V).symm (P.ev (𝟙_ V) Y) =
    (eHomEquiv V).symm (P.ev (𝟙_ V) X) ≫ f
  apply (eHomEquiv V).injective
  simp only [eHomEquiv_comp, Equiv.apply_symm_apply]
  rw [leftUnitor_inv_comp_tensorHom_assoc, unitors_inv_equal,
    rightUnitor_inv_comp_tensorHom_assoc]
  exact P.ev_post _ _

private lemma presheaf_representable {C : Type u} [Category.{u} C]
    (K : (OMA.S_mo_407281.Presheaves.{u,z} C)ᵒᵖ ⥤ Type (max u z))
    [PreservesLimitsOfSize.{max u z,max u z} K] : K.IsRepresentable := by
  letI : PreservesColimitsOfSize.{max u z,max u z} K.rightOp :=
    { preservesColimitsOfShape := ⟨fun {L} => preservesColimit_rightOp L K⟩ }
  letI : PreservesColimitsOfSize.{u,max u z} K.rightOp :=
    preservesColimitsOfSize_shrink K.rightOp
  letI : HasColimitsOfSize.{u,max u z} (Type (max u z))ᵒᵖ := inferInstance
  letI : (uliftYoneda.{max u z} (C := Cᵒᵖᵒᵖ)).HasPointwiseLeftKanExtension
      (uliftYoneda.{max u z} ⋙ (opOpEquivalence Cᵒᵖ).congrLeft.functor ⋙ K.rightOp) :=
    fun Y => HasColimitsOfShape.has_colimit _
  letI : K.rightOp.IsLeftAdjoint := Presheaf.isLeftAdjoint_of_preservesColimits K.rightOp
  let adj := Adjunction.ofIsLeftAdjoint K.rightOp
  let Q : (Type (max u z))ᵒᵖ := op PUnit.{max u z + 1}
  refine ⟨⟨K.rightOp.rightAdjoint.obj Q, ⟨?_⟩⟩⟩
  let eqPt (T : Type (max u z)) : (PUnit ⟶ T) ≃ T :=
    { toFun := fun f => f PUnit.unit
      invFun := fun t => ↾fun _ => t
      left_inv := by intro f; ext ⟨⟩; rfl
      right_inv := by intro t; rfl }
  refine
    { homEquiv := fun {A} => ((adj.homEquiv A Q).symm.trans (opEquiv _ _)).trans
        (eqPt _)
      homEquiv_comp := ?_ }
  intro A B f g
  change ((adj.homEquiv A Q).symm (f ≫ g)).unop PUnit.unit =
    K.map f.op (((adj.homEquiv B Q).symm g).unop PUnit.unit)
  rw [adj.homEquiv_naturality_left_symm]
  rfl

private structure Powers.Representation (H : D ⥤ Type s) where
  obj : D → V
  rep : ∀ X, (P.weight X ⋙ H).RepresentableBy (obj X)

private def Powers.Representation.toHom {H : D ⥤ Type s} {P : Powers (V := V) (D := D)}
    (R : P.Representation H) (X : D) (A : V) :
    (A ⟶ R.obj X) ≃ H.obj (P.obj A X) :=
  (R.rep X).homEquiv

private lemma Powers.Representation.toHom_comp {H : D ⥤ Type s}
    {P : Powers (V := V) (D := D)} (R : P.Representation H) (X : D)
    {A B : V} (f : A ⟶ B) (g : B ⟶ R.obj X) :
    R.toHom X A (f ≫ g) = H.map (P.pre f X) (R.toHom X B g) :=
  (R.rep X).homEquiv_comp _ _

variable {P} {H : D ⥤ Type s} (R : P.Representation H)

private def Powers.Representation.action (X Y : D) : (R.obj X ⊗ (X ⟶[V] Y)) ⟶ R.obj Y :=
  (R.toHom Y _).symm (H.map (P.action (𝟙 (X ⟶[V] Y))) (R.toHom X _ (𝟙 _)))

private lemma Powers.Representation.action_apply {A B : V} {X Y : D}
    (f : A ⟶ R.obj X) (g : B ⟶ (X ⟶[V] Y)) :
    R.toHom Y _ ((f ⊗ₘ g) ≫ R.action X Y) = H.map (P.action g) (R.toHom X _ f) := by
  rw [R.toHom_comp, Powers.Representation.action, Equiv.apply_symm_apply,
    ← Category.id_comp f, Category.id_comp, ← Category.comp_id f, R.toHom_comp]
  simp only [← comp_apply, ← H.map_comp]
  rw [← P.action_natural, Category.comp_id, Category.comp_id]

private lemma Powers.Representation.action_id (X : D) :
    (R.obj X ◁ eId V X) ≫ R.action X X = (ρ_ (R.obj X)).hom := by
  apply (R.toHom X _).injective
  rw [← id_tensorHom, R.action_apply, P.action_id, ← R.toHom_comp, Category.comp_id]

private lemma Powers.Representation.action_assoc (X Y Z : D) :
    (α_ _ _ _).hom ≫ (R.obj X ◁ eComp V X Y Z) ≫ R.action X Z =
      R.action X Y ▷ (Y ⟶[V] Z) ≫ R.action Y Z := by
  apply (R.toHom Z _).injective
  rw [R.toHom_comp, ← id_tensorHom, R.action_apply, ← tensorHom_id, R.action_apply,
    Powers.Representation.action, Equiv.apply_symm_apply]
  simp only [← comp_apply, ← H.map_comp]
  rw [P.action_assoc]
  simp only [id_tensorHom_id, Category.id_comp]

private lemma uncurry_enrichedComp {A B X Y Z : V}
    (f : A ⟶ (ihom X).obj Y) (g : B ⟶ (ihom Y).obj Z) :
    uncurry ((f ⊗ₘ g) ≫ eComp V X Y Z) =
      (α_ X A B).inv ≫ uncurry f ▷ B ≫ uncurry g := by
  rw [uncurry_natural_left, enrichedCategorySelf_comp, comp_eq, uncurry_curry,
    compTranspose_eq, ← id_tensorHom, associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc,
    MonoidalCategory.tensorHom_def]
  simp only [uncurry_eq, id_tensorHom, Functor.id_obj, Category.assoc]

private abbrev Powers.Representation.enriched : EnrichedFunctor V D V where
  obj := R.obj
  map X Y := curry (R.action X Y)
  map_id X := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, R.action_id]
    change (ρ_ _).hom = uncurry (curry (ρ_ _).hom)
    rw [uncurry_curry]
  map_comp X Y Z := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_enrichedComp]
    simp only [uncurry_curry]
    rw [← cancel_epi (α_ _ _ _).hom, Iso.hom_inv_id_assoc, R.action_assoc]


private def cotClosedEquiv (A B T : V) :
    (B ⟶ (ihom A).obj T) ≃ (B ⊗ A ⟶ T) :=
  ((ihom.adjunction A).homEquiv B T).symm.trans (Iso.homCongr (β_ A B) (Iso.refl T))

@[simp] private lemma cotClosedEquiv_apply {A B T : V} (f : B ⟶ (ihom A).obj T) :
    cotClosedEquiv A B T f = (β_ A B).inv ≫ uncurry f := by
  change (β_ A B).inv ≫ uncurry f ≫ 𝟙 T = _
  simp

private lemma cotClosedEquiv_comparison {A B : V} {T X Y : D}
    (e : A ⟶ (T ⟶[V] X)) (f : B ⟶ (Y ⟶[V] T)) :
    cotClosedEquiv A B _ (f ≫ cotensorComparison e Y) =
      (f ⊗ₘ e) ≫ eComp V Y T X := by
  simp only [cotClosedEquiv_apply, cotensorComparison, uncurry_natural_left, uncurry_curry,
    Category.assoc]
  rw [reassoc_of% BraidedCategory.braiding_naturality_right, Iso.inv_hom_id_assoc,
    MonoidalCategory.tensorHom_def, Category.assoc]

private lemma cotensor_of_tensor_bijective {A : V} {T X : D} (e : A ⟶ (T ⟶[V] X))
    (h : ∀ (Y : D) (B : V), Function.Bijective
      (fun f : B ⟶ (Y ⟶[V] T) => (f ⊗ₘ e) ≫ eComp V Y T X)) :
    IsCotensor e := by
  intro Y
  apply isIso_of_yoneda_map_bijective
  intro B
  refine ((cotClosedEquiv A B _).bijective.of_comp_iff' _).mp ?_
  simpa only [Function.comp_def, yoneda_map_app, cotClosedEquiv_comparison] using h Y B

private lemma Powers.action_iso {A B : V} {T X : D}
    {e : A ⟶ (T ⟶[V] X)} (he : IsCotensor e) :
    IsIso (P.action (A := B) e) := by
  apply isIso_of_yoneda_map_bijective
  intro Y
  haveI := he Y
  let E := (P.equiv B T Y).trans
    ((asIso (cotensorComparison e Y)).homToEquiv.trans
      ((cotClosedEquiv A B _).trans (P.equiv (B ⊗ A) X Y).symm))
  convert E.bijective using 1
  funext f
  apply (P.equiv (B ⊗ A) X Y).injective
  change P.equiv _ _ _ (f ≫ P.action e) =
    P.equiv _ _ _ ((P.equiv _ _ _).symm
      (cotClosedEquiv A B _ (P.equiv B T _ f ≫ cotensorComparison e Y)))
  simp only [Equiv.apply_symm_apply, cotClosedEquiv_comparison, Powers.equiv_apply,
    eHomWhiskerRight_comp, Category.assoc, Powers.ev_action_assoc, eComp_eHomWhiskerRight,
    tensorHom_comp_whiskerRight_assoc]
  rw [← Category.assoc (P.ev B T), cotClosedEquiv_comparison]


private abbrev ord (F : EnrichedFunctor V D V) : D ⥤ V :=
  { ForgetEnrichment.equivInverse V D ⋙ underlying V D F with obj := F.obj }

private lemma ord_map (F : EnrichedFunctor V D V) {X Y : D} (f : X ⟶ Y) :
    (ord F).map f = uncurry' (eHomEquiv V f ≫ F.map X Y) := rfl

private lemma Powers.pre_cancel (A : V) (X : D) :
    P.pre (ρ_ A).hom X ≫ P.pre (ρ_ A).inv X = 𝟙 _ := by
  change (P.weight X).map (ρ_ A).hom.op ≫ (P.weight X).map (ρ_ A).inv.op = 𝟙 _
  rw [← Functor.map_comp, ← op_comp, Iso.inv_hom_id]
  exact (P.weight X).map_id (op A)

private lemma Powers.Representation.map_apply {X Y : D} {A : V}
    (f : X ⟶ Y) (t : A ⟶ R.obj X) :
    R.toHom Y A (t ≫ (ord R.enriched).map f) =
      H.map (P.post A f) (R.toHom X A t) := by
  have eq : t ≫ uncurry' (eHomEquiv V f ≫ curry (R.action X Y)) =
      (ρ_ A).inv ≫ (t ⊗ₘ eHomEquiv V f) ≫ R.action X Y := by
    simp only [rightUnitor_inv_comp_tensorHom_assoc, uncurry', uncurry_natural_left,
      uncurry_curry, Category.assoc]
  change R.toHom Y A (t ≫ uncurry' (eHomEquiv V f ≫ curry (R.action X Y))) = _
  rw [eq, R.toHom_comp, R.action_apply, P.action_unit]
  simp only [← comp_apply, ← H.map_comp, Category.assoc, P.pre_cancel, Category.comp_id]

private def Powers.Representation.ordHomIso (A : V) :
    ord R.enriched ⋙ coyoneda.obj (op A) ≅ P.target A ⋙ H :=
  NatIso.ofComponents (fun X => (R.toHom X A).toIso) (by
    intro X Y f
    ext t
    exact R.map_apply f t)

private lemma Powers.Representation.preserves [HasConicalLimitsOfSize.{s,s} V D]
    [PreservesLimitsOfSize.{s,s} H] : PreservesLimitsOfSize.{s,s} (ord R.enriched) where
  preservesLimitsOfShape := ⟨fun {F} => ⟨fun {c} hc => ⟨by
    apply coyonedaJointlyReflectsLimits
    intro A
    letI := P.target_preserves A.unop
    letI : PreservesLimit F (ord R.enriched ⋙ coyoneda.obj A) :=
      preservesLimit_of_natIso F (R.ordHomIso A.unop).symm
    exact isLimitOfPreserves (ord R.enriched ⋙ coyoneda.obj A) hc⟩⟩⟩

private lemma Powers.Representation.action_bijective {A B : V} {T X : D}
    {e : A ⟶ (T ⟶[V] X)} (he : IsCotensor e) :
    Function.Bijective (fun f : B ⟶ R.obj T => (f ⊗ₘ e) ≫ R.action T X) := by
  letI := P.action_iso (B := B) he
  let E := (R.toHom T B).trans
    ((asIso (H.map (P.action (A := B) e))).toEquiv.trans (R.toHom X (B ⊗ A)).symm)
  convert E.bijective using 1
  funext f
  apply (R.toHom X (B ⊗ A)).injective
  exact (R.action_apply f e).trans ((R.toHom X (B ⊗ A)).apply_symm_apply _).symm

private lemma Powers.Representation.enriched_preserves {A : V} {T X : D}
    {e : A ⟶ (T ⟶[V] X)} (he : IsCotensor e) :
    IsCotensor (e ≫ R.enriched.map T X) := by
  apply cotensor_of_tensor_bijective
  intro Y B
  change Function.Bijective (fun f : B ⟶ (ihom Y).obj (R.obj T) =>
    (f ⊗ₘ (e ≫ curry (R.action T X))) ≫ eComp V Y (R.obj T) (R.obj X))
  let i := ((ihom.adjunction Y).homEquiv (B ⊗ A) (R.obj X)).symm
  apply (i.bijective.of_comp_iff' _).mp
  let j := ((ihom.adjunction Y).homEquiv B (R.obj T)).symm
  let k := Iso.homCongr (α_ Y B A) (Iso.refl (R.obj X))
  have h := k.bijective.comp ((R.action_bijective (B := Y ⊗ B) he).comp j.bijective)
  have eq : (fun f : B ⟶ (ihom Y).obj (R.obj T) =>
      i ((f ⊗ₘ (e ≫ curry (R.action T X))) ≫ eComp V Y (R.obj T) (R.obj X))) =
      k ∘ ((fun f : Y ⊗ B ⟶ R.obj T => (f ⊗ₘ e) ≫ R.action T X) ∘ j) := by
    funext f
    simp only [i, j, k, Function.comp_apply, Iso.homCongr_apply,
      homEquiv_symm_apply_eq, Iso.refl_hom, Category.comp_id]
    rw [uncurry_enrichedComp, uncurry_natural_left, uncurry_curry]
    simp only [MonoidalCategory.tensorHom_def, Category.assoc]
  rw [← eq] at h
  exact h

private def Powers.Representation.globalIso :
    ord R.enriched ⋙ globalSections V ≅ H :=
  R.ordHomIso (𝟙_ V) ≪≫ Functor.isoWhiskerRight P.unitIso H ≪≫ Functor.leftUnitor H


private lemma ord_whiskerRight (F : EnrichedFunctor V D V) {T S : D} (f : T ⟶ S) (X : D) :
    eHomWhiskerRight V f X ≫ F.map T X =
      F.map S X ≫ eHomWhiskerRight V ((ord F).map f) (F.obj X) := by
  let k : F.obj T ⟶ F.obj S := (ord F).map f
  change _ = F.map S X ≫ eHomWhiskerRight V k (F.obj X)
  have h : eHomEquiv V k = eHomEquiv V f ≫ F.map T S := by
    change curry' (uncurry' (eHomEquiv V f ≫ F.map T S)) = _
    rw [curry'_uncurry']
  simp only [eHomWhiskerRight, Category.assoc, F.map_comp, h, comp_whiskerRight]
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, leftUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    comp_whiskerRight_assoc]

private def fromGlobal (F : EnrichedFunctor V D V) {A : V} {T X : D}
    (e : A ⟶ (T ⟶[V] X)) (t : 𝟙_ V ⟶ F.obj T) : A ⟶ F.obj X :=
  (λ_ A).inv ≫ t ▷ A ≫ uncurry (e ≫ F.map T X)

private lemma fromGlobal_pre (F : EnrichedFunctor V D V) {A : V} {T S X : D}
    (e : A ⟶ (S ⟶[V] X)) (t : 𝟙_ V ⟶ F.obj T) (f : T ⟶ S) :
    fromGlobal F e (t ≫ (ord F).map f) =
      fromGlobal F (e ≫ eHomWhiskerRight V f X) t := by
  let g : F.obj T ⟶ F.obj S := (ord F).map f
  have h := ord_whiskerRight F f X
  change _ = F.map S X ≫ eHomWhiskerRight V g (F.obj X) at h
  simp only [fromGlobal, Category.assoc, h, enrichedOrdinaryCategorySelf_eHomWhiskerRight]
  change (λ_ A).inv ≫ (t ≫ g) ▷ A ≫ uncurry (e ≫ F.map S X) =
    (λ_ A).inv ≫ t ▷ A ≫ uncurry (e ≫ F.map S X ≫ (pre g).app (F.obj X))
  rw [← Category.assoc e, uncurry_pre_app, comp_whiskerRight_assoc]

private lemma fromGlobal_weight (F : EnrichedFunctor V D V) {A B : V} {T X : D}
    (e : A ⟶ (T ⟶[V] X)) (t : 𝟙_ V ⟶ F.obj T) (f : B ⟶ A) :
    fromGlobal F (f ≫ e) t = f ≫ fromGlobal F e t := by
  simp only [fromGlobal, Category.assoc, uncurry_natural_left, ← whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]

private lemma fromGlobal_comp (F : EnrichedFunctor V D V) {A B : V} {T X Y : D}
    (e : A ⟶ (T ⟶[V] X)) (g : B ⟶ (X ⟶[V] Y)) (t : 𝟙_ V ⟶ F.obj T) :
    fromGlobal F ((e ⊗ₘ g) ≫ eComp V T X Y) t =
      (fromGlobal F e t ▷ B) ≫ uncurry (g ≫ F.map X Y) := by
  simp only [fromGlobal, Category.assoc, F.map_comp, tensorHom_comp_tensorHom_assoc,
    uncurry_enrichedComp, whiskerRight_tensor, Iso.hom_inv_id_assoc, comp_whiskerRight,
    leftUnitor_tensor_inv_assoc]

private lemma fromGlobal_bijective (F : EnrichedFunctor V D V) {A : V} {T X : D}
    {e : A ⟶ (T ⟶[V] X)} (he : IsCotensor (e ≫ F.map T X)) :
    Function.Bijective (fromGlobal F e) := by
  let E := (cotEquiv he (𝟙_ V)).trans
    (((ihom.adjunction (𝟙_ V)).homEquiv A (F.obj X)).symm.trans
      (Iso.homCongr (λ_ A) (Iso.refl _)))
  convert E.bijective using 1
  funext t
  change fromGlobal F e t = (λ_ A).inv ≫ uncurry (cotEquiv he (𝟙_ V) t) ≫ 𝟙 _
  rw [Category.comp_id, cotEquiv_apply, enrichedOrdinaryCategorySelf_eHomWhiskerRight,
    uncurry_pre_app]
  rfl

variable (P)

private abbrev existingRepresentation (F : EnrichedFunctor V D V)
    (h : ∀ (A : V) (T X : D) (e : A ⟶ (T ⟶[V] X)),
      IsCotensor e → IsCotensor (e ≫ F.map T X)) :
    P.Representation (ord F ⋙ globalSections V) where
  obj := F.obj
  rep X :=
    { homEquiv {A} := (Equiv.ofBijective (fromGlobal F (P.ev A X))
        (fromGlobal_bijective F (h A _ X _ (P.isCotensor A X)))).symm
      homEquiv_comp {A B} f g := by
        let E (L : V) := Equiv.ofBijective (fromGlobal F (P.ev L X))
          (fromGlobal_bijective F (h L _ X _ (P.isCotensor L X)))
        change (E A).symm (f ≫ g) = (E B).symm g ≫ (ord F).map (P.pre f X)
        apply (Equiv.ofBijective (fromGlobal F (P.ev _ X))
          (fromGlobal_bijective F (h _ _ X _ (P.isCotensor _ X)))).injective
        change E A ((E A).symm (f ≫ g)) = fromGlobal F (P.ev A X) ((E B).symm g ≫ _)
        rw [Equiv.apply_symm_apply]
        rw [fromGlobal_pre, P.ev_pre, fromGlobal_weight]
        change f ≫ g = f ≫ E B ((E B).symm g)
        rw [Equiv.apply_symm_apply] }

private lemma existingRepresentation_symm (F : EnrichedFunctor V D V) (h)
    (A : V) (X : D) (t : 𝟙_ V ⟶ F.obj (P.obj A X)) :
    ((existingRepresentation P F h).toHom X A).symm t = fromGlobal F (P.ev A X) t := rfl

private lemma existingRepresentation_action (F : EnrichedFunctor V D V) (h)
    {A B : V} {X Y : D} (f : A ⟶ F.obj X) (g : B ⟶ (X ⟶[V] Y)) :
    (existingRepresentation P F h).toHom Y _ ((f ⊗ₘ g) ≫ uncurry (F.map X Y)) =
      (ord F ⋙ globalSections V).map (P.action g)
        ((existingRepresentation P F h).toHom X _ f) := by
  apply ((existingRepresentation P F h).toHom Y _).symm.injective
  rw [Equiv.symm_apply_apply]
  let t : 𝟙_ V ⟶ F.obj (P.obj A X) := (existingRepresentation P F h).toHom X A f
  change _ = fromGlobal F (P.ev (A ⊗ B) Y) (t ≫ (ord F).map (P.action g))
  rw [fromGlobal_pre F _ t, Powers.ev_action, fromGlobal_comp]
  have he := ((existingRepresentation P F h).toHom X A).symm_apply_apply f
  change fromGlobal F (P.ev A X) t = f at he
  rw [he, uncurry_natural_left, MonoidalCategory.tensorHom_def, Category.assoc]

private lemma fromGlobal_unit (F : EnrichedFunctor V D V) (X : D)
    (t : 𝟙_ V ⟶ F.obj (P.obj (𝟙_ V) X)) :
    fromGlobal F (P.ev (𝟙_ V) X) t = t ≫ (ord F).map (P.unitIso.hom.app X) := by
  change (λ_ (𝟙_ V)).inv ≫ t ▷ 𝟙_ V ≫ uncurry (P.ev (𝟙_ V) X ≫ F.map _ X) =
    t ≫ (ord F).map ((eHomEquiv V).symm (P.ev (𝟙_ V) X))
  rw [ord_map, Equiv.apply_symm_apply, uncurry', unitors_inv_equal]
  exact (rightUnitor_inv_naturality_assoc t _).symm


variable {F G : EnrichedFunctor V D V}
variable (hF : ∀ (A : V) (T X : D) (e : A ⟶ (T ⟶[V] X)),
  IsCotensor e → IsCotensor (e ≫ F.map T X))
variable (hG : ∀ (A : V) (T X : D) (e : A ⟶ (T ⟶[V] X)),
  IsCotensor e → IsCotensor (e ≫ G.map T X))

private def liftComponent (β : ord F ⋙ globalSections V ⟶ ord G ⋙ globalSections V) (X : D) :
    F.obj X ⟶ G.obj X :=
  ((existingRepresentation P G hG).toHom X (F.obj X)).symm
    (β.app (P.obj (F.obj X) X) ((existingRepresentation P F hF).toHom X _ (𝟙 _)))

private lemma liftComponent_apply
    (β : ord F ⋙ globalSections V ⟶ ord G ⋙ globalSections V)
    {A : V} (X : D) (f : A ⟶ F.obj X) :
    (existingRepresentation P G hG).toHom X A (f ≫ liftComponent P hF hG β X) =
      β.app (P.obj A X) ((existingRepresentation P F hF).toHom X A f) := by
  rw [Powers.Representation.toHom_comp, liftComponent, Equiv.apply_symm_apply]
  have h := ConcreteCategory.congr_hom (β.naturality (P.pre f X))
    ((existingRepresentation P F hF).toHom X _ (𝟙 _))
  rw [comp_apply, comp_apply] at h
  rw [← h]
  rw [← Powers.Representation.toHom_comp, Category.comp_id]

private lemma liftComponent_action
    (β : ord F ⋙ globalSections V ⟶ ord G ⋙ globalSections V) (X Y : D) :
    uncurry (F.map X Y) ≫ liftComponent P hF hG β Y =
      liftComponent P hF hG β X ▷ (X ⟶[V] Y) ≫ uncurry (G.map X Y) := by
  apply ((existingRepresentation P G hG).toHom Y _).injective
  rw [liftComponent_apply]
  have f := existingRepresentation_action P F hF (𝟙 (F.obj X)) (𝟙 (X ⟶[V] Y))
  rw [id_tensorHom_id, Category.id_comp] at f
  rw [f, ← tensorHom_id, existingRepresentation_action, ← Category.id_comp (liftComponent P hF hG β X),
    liftComponent_apply]
  exact ConcreteCategory.congr_hom (β.naturality (P.action (A := F.obj X) (𝟙 (X ⟶[V] Y))))
    ((existingRepresentation P F hF).toHom X _ (𝟙 _))

private lemma liftComponent_natural
    (β : ord F ⋙ globalSections V ⟶ ord G ⋙ globalSections V) {X Y : D} (f : X ⟶ Y) :
    (ord F).map f ≫ liftComponent P hF hG β Y =
      liftComponent P hF hG β X ≫ (ord G).map f := by
  change uncurry' (eHomEquiv V f ≫ F.map X Y) ≫ liftComponent P hF hG β Y =
    liftComponent P hF hG β X ≫ uncurry' (eHomEquiv V f ≫ G.map X Y)
  simp only [uncurry', uncurry_natural_left, Category.assoc, liftComponent_action,
    rightUnitor_inv_naturality_assoc, whisker_exchange_assoc]

private lemma liftComponent_enriched
    (β : ord F ⋙ globalSections V ⟶ ord G ⋙ globalSections V) (X Y : D) :
    F.map X Y ≫ eHomWhiskerLeft V (F.obj X) (liftComponent P hF hG β Y) =
      G.map X Y ≫ eHomWhiskerRight V (liftComponent P hF hG β X) (G.obj Y) := by
  apply uncurry_injective
  rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft, enrichedOrdinaryCategorySelf_eHomWhiskerRight,
    uncurry_natural_right, uncurry_pre_app, liftComponent_action]

private lemma liftComponent_global
    (β : ord F ⋙ globalSections V ⟶ ord G ⋙ globalSections V) (X : D)
    (t : 𝟙_ V ⟶ F.obj X) :
    t ≫ liftComponent P hF hG β X = β.app X t := by
  let x : 𝟙_ V ⟶ F.obj (P.obj (𝟙_ V) X) := (existingRepresentation P F hF).toHom X (𝟙_ V) t
  have hx : t = x ≫ (ord F).map (P.unitIso.hom.app X) := by
    have he := ((existingRepresentation P F hF).toHom X (𝟙_ V)).symm_apply_apply t
    change fromGlobal F (P.ev (𝟙_ V) X) x = t at he
    exact he.symm.trans (fromGlobal_unit P F X x)
  have h := congrArg ((existingRepresentation P G hG).toHom X (𝟙_ V)).symm
    (liftComponent_apply P hF hG β X t)
  rw [Equiv.symm_apply_apply] at h
  change _ = fromGlobal G (P.ev (𝟙_ V) X) (β.app (P.obj (𝟙_ V) X) x) at h
  have hn := ConcreteCategory.congr_hom (β.naturality (P.unitIso.hom.app X)) x
  change β.app X (x ≫ (ord F).map (P.unitIso.hom.app X)) =
    β.app (P.obj (𝟙_ V) X) x ≫ (ord G).map (P.unitIso.hom.app X) at hn
  exact h.trans ((fromGlobal_unit P G X _).trans (hn.symm.trans (congrArg (β.app X) hx.symm)))

private lemma liftComponent_unique
    (β : ord F ⋙ globalSections V ⟶ ord G ⋙ globalSections V)
    (a : ∀ X : D, F.obj X ⟶ G.obj X)
    (ha : ∀ X Y : D, F.map X Y ≫ eHomWhiskerLeft V (F.obj X) (a Y) =
      G.map X Y ≫ eHomWhiskerRight V (a X) (G.obj Y))
    (hb : ∀ (X : D) (t : 𝟙_ V ⟶ F.obj X), t ≫ a X = β.app X t)
    (X : D) : liftComponent P hF hG β X = a X := by
  let t : 𝟙_ V ⟶ F.obj (P.obj (F.obj X) X) :=
    (existingRepresentation P F hF).toHom X (F.obj X) (𝟙 _)
  change fromGlobal G (P.ev (F.obj X) X) (β.app (P.obj (F.obj X) X) t) = a X
  rw [← hb]
  have eq (T : D) (t : 𝟙_ V ⟶ F.obj T) (e : F.obj X ⟶ (T ⟶[V] X)) :
      fromGlobal G e (t ≫ a T) = fromGlobal F e t ≫ a X := by
    have h := congrArg (fun k => uncurry (e ≫ k)) (ha T X)
    rw [← Category.assoc, enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
      uncurry_natural_right, enrichedOrdinaryCategorySelf_eHomWhiskerRight,
      ← Category.assoc e, uncurry_pre_app] at h
    simp only [fromGlobal, comp_whiskerRight, Category.assoc, ← h]
  have ht := ((existingRepresentation P F hF).toHom X (F.obj X)).symm_apply_apply (𝟙 (F.obj X))
  change fromGlobal F (P.ev (F.obj X) X) t = 𝟙 (F.obj X) at ht
  rw [eq, ht, Category.id_comp]

end Cotensor

open OMA.S_mo_407281

private theorem reconstruct (C : Type u) [Category.{u} C] (M : Type w)
    [EnrichedCategory (Presheaves.{u,z} C) M]
    [HasConicalLimitsOfSize.{max u z,max u z}
      (Presheaves.{u,z} C) (ForgetEnrichment (Presheaves.{u,z} C) M)]
    (h : HasCotensors (Presheaves.{u,z} C) M) :
    (globalSectionsComparison (Presheaves.{u,z} C) M).IsEquivalence := by
  let V := Presheaves.{u,z} C
  let D := ForgetEnrichment V M
  let P : Powers (V := V) (D := D) := Powers.choose h
  refine { full := ?full, faithful := ?faithful, essSurj := ?essSurj }
  case full =>
    constructor
    intro F G β
    let α : underlying V M F.val ⟶ underlying V M G.val :=
      { app := liftComponent P F.property.2 G.property.2 β.hom
        naturality := fun _ _ f => liftComponent_natural P F.property.2 G.property.2 β.hom f }
    let a : F ⟶ G := ⟨α, liftComponent_enriched P F.property.2 G.property.2 β.hom⟩
    refine ⟨a, ObjectProperty.hom_ext _ ?_⟩
    ext X t
    exact liftComponent_global P F.property.2 G.property.2 β.hom X t
  case faithful =>
    constructor
    intro F G a b hab
    apply Subtype.ext
    ext X
    have unique (c : F ⟶ G) :
        liftComponent P F.property.2 G.property.2
          ((globalSectionsComparison V M).map c).hom X = c.val.app X :=
      liftComponent_unique P F.property.2 G.property.2 _ c.val.app c.property (fun _ _ => rfl) X
    rw [← unique a, ← unique b, hab]
  case essSurj =>
    constructor
    intro H
    letI : PreservesLimitsOfSize.{max u z,max u z} H.obj := H.property
    have rep (X : D) : (P.weight X ⋙ H.obj).IsRepresentable := by
      letI : PreservesLimitsOfSize.{max u z,max u z} (P.weight X) :=
        (P.weightAdj X).rightAdjoint_preservesLimits
      exact presheaf_representable _
    let R : P.Representation H.obj :=
      { obj := fun X => (rep X).has_representation.choose
        rep := fun X => (rep X).has_representation.choose_spec.some }
    let F : EnrichedLimitFunctors V M :=
      ⟨R.enriched, R.preserves, fun _ _ _ _ he => R.enriched_preserves he⟩
    exact ⟨F, ⟨ObjectProperty.isoMk _ R.globalIso⟩⟩

end

end OMA.MO407281

theorem OMA.solution : type_of% @OMA.S_mo_407281.main := by
  intro C _ M _ _ h
  exact OMA.MO407281.reconstruct C M h
