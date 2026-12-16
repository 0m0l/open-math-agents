import OMAStatements.S_mo_394098

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_394098

open OMA.S_mo_394098
open Opposite ConcreteCategory

universe v u

noncomputable section

variable {C : Type u} [Category.{v} C]

private theorem pullbacks_left_iff [HasPullbacks C] :
    LocallyCartesianClosed C ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (Over.pullback f).IsLeftAdjoint := by
  letI (Y : C) : HasBinaryProducts (Over Y) := Over.ConstructProducts.over_binaryProduct_of_pullback
  constructor
  · intro h X Y f
    letI : ChosenPullbacks C := fun f => ChosenPullbacksAlong.ofHasPullbacksAlong f
    letI : CartesianMonoidalCategory (Over Y) :=
      ChosenPullbacksAlong.cartesianMonoidalCategoryOver Y
    letI : BraidedCategory (Over Y) := .ofCartesianMonoidalCategory
    let A : Over Y := Over.mk f
    letI : (prod.functor.obj A).IsLeftAdjoint := h Y A
    letI : (MonoidalCategory.tensorLeft A).IsLeftAdjoint :=
      Functor.isLeftAdjoint_of_iso (CartesianMonoidalCategory.tensorLeftIsoProd A).symm
    letI : Closed A :=
      ⟨_, Adjunction.ofIsLeftAdjoint (MonoidalCategory.tensorLeft A)⟩
    letI : ChosenPullbacksAlong (curryRightUnitorHom A) :=
      ChosenPullbacksAlong.ofHasPullbacksAlong _
    let adj := (Over.toOverSectionsAdj A).comp A.iteratedSliceEquiv.toAdjunction
    exact (adj.ofNatIsoLeft (toOverIteratedSliceForwardIsoPullback f)).isLeftAdjoint
  · intro h Y A
    let E := A.iteratedSliceEquiv
    let adj : Over.map A.hom ⊣ Over.star A ⋙ E.functor :=
      E.symm.toAdjunction.comp (Over.forgetAdjStar A)
    letI : (Over.pullback A.hom).IsLeftAdjoint := h A.hom
    have hcomp : (Over.star A ⋙ E.functor).IsLeftAdjoint :=
      Functor.isLeftAdjoint_of_iso ((Over.mapPullbackAdj A.hom).rightAdjointUniq adj)
    letI : (Over.star A).IsLeftAdjoint := (Functor.isLeftAdjoint_comp_iff_left _ _).mp hcomp
    exact inferInstanceAs ((Over.star A ⋙ Over.forget A).IsLeftAdjoint)

private def overMapIso {X Y : C} (f : X ⟶ Y) :
    Over.map f.op ⋙ (Over.opEquivOpUnder X).functor ≅
      (Over.opEquivOpUnder Y).functor ⋙ (Under.map f).op :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B k
    apply Quiver.Hom.unop_inj
    apply Under.UnderMorphism.ext
    change 𝟙 B.left.unop ≫ k.left.unop = k.left.unop ≫ 𝟙 A.left.unop
    simp)

private theorem pushout_right_iff_pullback_left [HasPushouts C] {X Y : C} (f : X ⟶ Y) :
    (Under.pushout f).IsRightAdjoint ↔ (Over.pullback f.op).IsLeftAdjoint := by
  let EX := Over.opEquivOpUnder X
  let EY := Over.opEquivOpUnder Y
  let P := EY.inverse ⋙ Over.map f.op ⋙ EX.functor
  let Q := EX.inverse ⋙ Over.pullback f.op ⋙ EY.functor
  have adj : P ⊣ Q :=
    (EY.symm.toAdjunction.comp (Over.mapPullbackAdj f.op)).comp EX.toAdjunction
  have isoP : P ≅ (Under.map f).op :=
    Functor.isoWhiskerLeft EY.inverse (overMapIso f) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight EY.counitIso _ ≪≫ Functor.leftUnitor _
  have isoQ : Q ≅ (Under.pushout f).op :=
    (adj.ofNatIsoLeft isoP).rightAdjointUniq (Under.mapPushoutAdj f).op
  have compare : Q.IsLeftAdjoint ↔ (Over.pullback f.op).IsLeftAdjoint :=
    (Functor.isLeftAdjoint_comp_iff_right _ _).trans (Functor.isLeftAdjoint_comp_iff_left _ _)
  constructor
  · intro h
    exact compare.mp (Functor.isLeftAdjoint_of_iso isoQ.symm)
  · intro h
    letI : Q.IsLeftAdjoint := compare.mpr h
    letI : (Under.pushout f).op.IsLeftAdjoint := Functor.isLeftAdjoint_of_iso isoQ
    exact (Adjunction.ofIsLeftAdjoint (Under.pushout f).op).unop.isRightAdjoint

theorem cobase_change (C : Type u) [Category.{v} C] [HasPushouts C] :
    LocallyCartesianClosed Cᵒᵖ ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ L : Under Y ⥤ Under X,
        Nonempty (L ⊣ Under.pushout f) ∧ Nonempty (Under.pushout f ⊣ Under.map f) := by
  rw [pullbacks_left_iff]
  constructor
  · intro h X Y f
    letI := (pushout_right_iff_pullback_left f).mpr (h f.op)
    exact ⟨_, ⟨Adjunction.ofIsRightAdjoint (Under.pushout f)⟩, ⟨Under.mapPushoutAdj f⟩⟩
  · intro h X Y g
    obtain ⟨L, ⟨adj⟩, _⟩ := h g.unop
    exact (pushout_right_iff_pullback_left g.unop).mp adj.isRightAdjoint

/-- Transport the existence of exponentials across an equivalence. -/
private theorem products_left_of_equiv {D : Type*} [Category D]
    [HasFiniteLimits C] [HasFiniteLimits D] (e : C ≌ D)
    (h : ∀ A : C, (prod.functor.obj A).IsLeftAdjoint) :
    ∀ A : D, (prod.functor.obj A).IsLeftAdjoint := by
  letI : CartesianMonoidalCategory C := .ofHasFiniteProducts
  letI : CartesianMonoidalCategory D := .ofHasFiniteProducts
  letI : MonoidalClosed C := ⟨fun A => by
    letI := h A
    letI := Functor.isLeftAdjoint_of_iso (CartesianMonoidalCategory.tensorLeftIsoProd A).symm
    exact ⟨_, Adjunction.ofIsLeftAdjoint (MonoidalCategory.tensorLeft A)⟩⟩
  letI := cartesianClosedOfEquiv e
  intro A
  infer_instance

private theorem locally_closed_of_equiv {D : Type*} [Category D]
    [HasFiniteLimits C] [HasFiniteLimits D] (e : C ≌ D)
    (h : LocallyCartesianClosed C) : LocallyCartesianClosed D := by
  intro Y A
  exact products_left_of_equiv (Over.post (X := Y) e.inverse).asEquivalence.symm
    (h (e.inverse.obj Y)) A

private theorem locally_closed_over [HasFiniteLimits C]
    (h : LocallyCartesianClosed C) (B : C) : LocallyCartesianClosed (Over B) := by
  intro Y A
  exact products_left_of_equiv Y.iteratedSliceEquiv.symm (h Y.left) A

private theorem prod_snd_pullback [HasFiniteLimits C] {X Y : C} (g : X ⟶ Y) (B : C) :
    IsPullback (prod.map (𝟙 B) g) (prod.snd : B ⨯ X ⟶ X) (prod.snd : B ⨯ Y ⟶ Y) g := by
  refine IsPullback.of_iso_pullback ⟨by simp⟩ (pullbackProdSndIsoProd g B).symm ?_ ?_
  · exact prod.hom_ext (by simp) (by simp)
  · simp

/-- The classifier in the slice over B is the projection from B times the classifier. -/
private def classifierOver [HasFiniteLimits C] (c : Subobject.Classifier C) (B : C) :
    Subobject.Classifier (Over B) where
  Ω₀ := Over.mk (prod.fst : B ⨯ c.Ω₀ ⟶ B)
  Ω := Over.mk (prod.fst : B ⨯ c.Ω ⟶ B)
  truth := Over.homMk (prod.map (𝟙 B) c.truth) (by simp)
  mono_truth := by
    have : Mono (prod.map (𝟙 B) c.truth) := (prod_snd_pullback c.truth B).mono_fst_of_mono
    exact Over.mono_homMk _
  χ₀ U := Over.homMk (prod.lift U.hom (c.χ₀ U.left)) (by simp only [Over.mk_hom, prod.lift_fst])
  χ {U X} m _ := Over.homMk (prod.lift X.hom (c.χ m.left)) (by simp only [Over.mk_hom, prod.lift_fst])
  isPullback {U X} m _ := by
    apply IsPullback.of_map_of_faithful (Over.forget B)
    change IsPullback m.left (prod.lift U.hom (c.χ₀ U.left))
      (prod.lift X.hom (c.χ m.left)) (prod.map (𝟙 B) c.truth)
    refine IsPullback.of_bot ?_ ?_ (prod_snd_pullback c.truth B)
    · simpa only [prod.lift_snd] using c.isPullback m.left
    · apply prod.hom_ext
      · simp only [Category.assoc, prod.lift_fst, prod.map_fst, Category.comp_id, Over.w]
      · simpa only [Category.assoc, prod.lift_snd, prod.map_snd, prod.lift_snd_assoc] using
          (c.isPullback m.left).w
  uniq {U X} m _ χ₀' χ' sq := by
    have sq' := sq.map (Over.forget B)
    have hχ : χ'.left ≫ prod.snd = c.χ m.left :=
      c.uniq m.left (sq'.paste_vert (prod_snd_pullback c.truth B))
    apply Over.OverMorphism.ext
    apply prod.hom_ext
    · simpa only [Over.homMk_left, Over.mk_hom, prod.lift_fst] using Over.w χ'
    · simpa only [Over.homMk_left, prod.lift_snd] using hχ

theorem cotopos_coslice (C : Type u) [Category.{v} C]
    (h : ElementaryCotopos C) (B : C) : ElementaryCotopos (Under B) := by
  obtain ⟨hfin, hclosed, ⟨⟨c⟩⟩⟩ := h
  letI := hfin
  let e := Over.opEquivOpUnder B
  letI := hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits e.inverse
  exact ⟨inferInstance, locally_closed_of_equiv e (locally_closed_over hclosed (op B)),
    ⟨⟨(classifierOver c (op B)).ofEquivalence e⟩⟩⟩

private def fibers {X : Type} : Over X ⥤ (Discrete X ⥤ Type) where
  obj A := Discrete.functor fun x => {a : A.left // A.hom a = x}
  map f := Discrete.natTrans fun x => ↾fun a =>
    ⟨f.left a.1, (congr_hom f.w a.1).trans a.2⟩

private def familyTotal {X : Type} : (Discrete X ⥤ Type) ⥤ Over X where
  obj F := Over.mk (↾fun p : Σ x : X, F.obj ⟨x⟩ => p.1)
  map f := Over.homMk (↾fun p => ⟨p.1, f.app ⟨p.1⟩ p.2⟩) rfl

private def fibersEquiv (X : Type) : Over X ≌ (Discrete X ⥤ Type) where
  functor := fibers
  inverse := familyTotal
  unitIso := NatIso.ofComponents (fun A =>
    Over.isoMk (Equiv.toIso {
      toFun := fun a => ⟨A.hom a, a, rfl⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, a, h⟩ => by cases h; rfl }) rfl)
    (by
      intro A B f
      apply Over.OverMorphism.ext
      ext a
      change (⟨B.hom (f.left a), f.left a, rfl⟩ :
        Σ x : X, {b : B.left // B.hom b = x}) = ⟨A.hom a, f.left a, congr_hom f.w a⟩
      exact Sigma.subtype_ext (congr_hom f.w a) rfl)
  counitIso := NatIso.ofComponents (fun F => Discrete.natIso fun ⟨x⟩ =>
    Equiv.toIso {
      toFun := fun p => cast (congrArg (fun y : X => F.obj ⟨y⟩) (show p.1.1 = x from p.2)) p.1.2
      invFun := fun a => ⟨⟨x, a⟩, rfl⟩
      left_inv := fun ⟨⟨y, a⟩, h⟩ => by cases h; rfl
      right_inv := fun _ => rfl })
    (by
      intro F G f
      ext ⟨x⟩ ⟨⟨y, a⟩, h⟩
      cases h
      rfl)
  functor_unitIso_comp A := by
    ext ⟨x⟩ ⟨a, h⟩
    cases h
    rfl

private def typesClassifier : Subobject.Classifier Type where
  Ω₀ := PUnit
  Ω := Prop
  truth := ↾fun _ => True
  mono_truth := mono_iff_injective _ |>.mpr fun _ _ _ => Subsingleton.elim _ _
  χ₀ _ := ↾fun _ => PUnit.unit
  χ m _ := ↾fun y => ∃ x, m x = y
  isPullback m hm := by
    apply (Types.isPullback_iff _ _ _ _).mpr
    refine ⟨?_, ?_, ?_⟩
    · apply ConcreteCategory.hom_ext
      intro x
      exact propext ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩
    · intro x y h
      exact (mono_iff_injective m).mp hm h.1
    · intro y z h
      change (∃ x, m x = y) = True at h
      obtain ⟨x, hx⟩ := Eq.mpr h trivial
      exact ⟨x, hx, Subsingleton.elim _ _⟩
  uniq m _ _ χ' sq := by
    apply ConcreteCategory.hom_ext
    intro y
    change χ' y = (∃ x, m x = y)
    apply propext
    constructor
    · intro hy
      have he : χ' y = (↾fun _ : PUnit => True : PUnit ⟶ Prop) PUnit.unit :=
        propext ⟨fun _ => trivial, fun _ => hy⟩
      obtain ⟨x, hx, _⟩ := Types.exists_of_isPullback sq y PUnit.unit he
      exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      have hw := congr_hom sq.w x
      change χ' (m x) = True at hw
      exact Eq.mpr ((congrArg (fun z => χ' z) hx).symm.trans hw) trivial

private theorem locally_closed_types : LocallyCartesianClosed Type := by
  intro X A
  exact products_left_of_equiv (fibersEquiv X).symm (fun _ => inferInstance) A

private theorem strict_initial_of_locally_closed [HasFiniteLimits C]
    (h : LocallyCartesianClosed C) {I A : C} (hi : IsInitial I) (f : A ⟶ I) : IsIso f := by
  letI : CartesianMonoidalCategory C := .ofHasFiniteProducts
  letI : (prod.functor.obj A).IsLeftAdjoint :=
    products_left_of_equiv (Over.equivalenceOfIsTerminal terminalIsTerminal) (h (⊤_ C)) A
  letI : (MonoidalCategory.tensorLeft A).IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_iso (CartesianMonoidalCategory.tensorLeftIsoProd A).symm
  letI : Closed A := ⟨_, Adjunction.ofIsLeftAdjoint (MonoidalCategory.tensorLeft A)⟩
  exact CategoryTheory.strict_initial hi f

theorem cotopos_slice_counterexample :
    ElementaryCotopos (Type)ᵒᵖ ∧ ¬ ElementaryCotopos (Over (op (PUnit : Type))) := by
  let e : Type ≌ (Type)ᵒᵖᵒᵖ := (opOpEquivalence Type).symm
  letI := hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits e.inverse
  refine ⟨⟨inferInstance, locally_closed_of_equiv e locally_closed_types,
    ⟨⟨typesClassifier.ofEquivalence e⟩⟩⟩, ?_⟩
  rintro ⟨hfin, hclosed, _⟩
  letI := hfin
  let E := (Over.opEquivOpUnder (PUnit : Type)).op.trans (opOpEquivalence _)
  letI := hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits E.inverse
  have hU := locally_closed_of_equiv E hclosed
  let z : Under (PUnit : Type) := Under.mk (𝟙 (PUnit : Type))
  let A : Under (PUnit : Type) := Under.mk (↾fun _ : PUnit => false)
  let g : A ⟶ z := Under.homMk (↾fun _ : Bool => PUnit.unit) (by rfl)
  have gz : IsIso g := strict_initial_of_locally_closed hU Under.mkIdInitial g
  have hinj : Function.Injective ((Under.forget (PUnit : Type)).map g) :=
    (isIso_iff_bijective _).mp (by infer_instance) |>.1
  exact Bool.false_ne_true (hinj (a₁ := false) (a₂ := true) rfl)

/-- The category of set-valued cosheaves on a point is equivalent to the category of types. -/
theorem types_not_cotopos : ¬ ElementaryCotopos Type := by
  rintro ⟨hfin, hclosed, _⟩
  letI := hfin
  let g : (PUnit : Type) ⟶ Bool := ↾fun _ => false
  have : IsIso g.op :=
    strict_initial_of_locally_closed hclosed Types.isTerminalPUnit.op g.op
  have hsurj : Function.Surjective g :=
    (CategoryTheory.isIso_iff_bijective g).mp (isIso_of_op g) |>.2
  obtain ⟨x, hx⟩ := hsurj true
  exact Bool.false_ne_true hx

end

end OMA.P_mo_394098

theorem OMA.solution : type_of% @OMA.S_mo_394098.main :=
  ⟨OMA.P_mo_394098.cobase_change, OMA.P_mo_394098.cotopos_coslice,
    OMA.P_mo_394098.cotopos_slice_counterexample, OMA.P_mo_394098.types_not_cotopos⟩
