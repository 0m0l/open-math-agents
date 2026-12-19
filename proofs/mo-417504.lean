import OMAStatements.S_mo_417504
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

open CategoryTheory CategoryTheory.Limits OMA.S_mo_417504

namespace Sol

noncomputable section

abbrev trivialCat (T : Type) : Category.{0} T where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

def trivialIso {T : Type} (x y : T) : @Iso T (trivialCat T) x y :=
  @Iso.mk T (trivialCat T) x y () () rfl rfl

abbrev bic (C : Type 1) [Category.{0} C] : Bicategory.{0, 0} C where
  toCategoryStruct := inferInstance
  homCategory _ _ := trivialCat _
  whiskerLeft := by intros; exact ()
  whiskerRight _ _ := ()
  associator _ _ _ := trivialIso _ _
  leftUnitor _ := trivialIso _ _
  rightUnitor _ := trivialIso _ _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; rfl
  pentagon := by intros; rfl
  triangle := by intros; rfl

theorem strict (C : Type 1) [Category.{0} C] : @Bicategory.Strict C (bic C) := by
  let : Bicategory.{0, 0} C := bic C
  exact {
    id_comp := Category.id_comp
    comp_id := Category.comp_id
    assoc := Category.assoc
    leftUnitor_eqToIso := by intros; apply Iso.ext; rfl
    rightUnitor_eqToIso := by intros; apply Iso.ext; rfl
    associator_eqToIso := by intros; apply Iso.ext; rfl }

def eid (A : AbelianCat) : ExactFunctor A A :=
  ⟨𝟭 _, inferInstance, inferInstance⟩

def ecomp {A B C : AbelianCat} (F : ExactFunctor A B) (G : ExactFunctor B C) :
    ExactFunctor A C :=
  have := F.presFinLim
  have := G.presFinLim
  have := F.presFinColim
  have := G.presFinColim
  ⟨F.functor ⋙ G.functor, inferInstance, inferInstance⟩

instance ecat : Category.{0} AbelianCat where
  Hom := ExactFunctor
  id := eid
  comp := ecomp
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

def cid (A : AB3Cat) : AB3Functor A A :=
  ⟨eid _, fun _ => inferInstanceAs (PreservesColimitsOfShape _ (𝟭 A.toAbelian.obj))⟩

def ccomp {A B C : AB3Cat} (F : AB3Functor A B) (G : AB3Functor B C) :
    AB3Functor A C :=
  ⟨ecomp F.toExactFunctor G.toExactFunctor, fun J => by
    have := F.presCoprod J
    have := G.presCoprod J
    exact inferInstanceAs (PreservesColimitsOfShape (Discrete J) (F.functor ⋙ G.functor))⟩

instance ccat : Category.{0} AB3Cat where
  Hom := AB3Functor
  id := cid
  comp := ccomp
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

instance acat : Category.{0} AB4Cat where
  Hom A B := AB3Functor A.toAB3 B.toAB3
  id A := cid A.toAB3
  comp := ccomp
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

variable {I : Type} [Category.{0} I] {D : AbelianDiagram I}

theorem hext {X Y : PsLimObj D} {f g : PsLimHom X Y}
    (h : ∀ i, f.app i = g.app i) : f = g := by
  cases f; cases g; congr; funext i; exact h i

instance psCat : Category.{0} (PsLimObj D) where
  Hom := PsLimHom
  id X := ⟨fun i => 𝟙 (X.obj i), by intros; simp⟩
  comp {X Y Z} f g := ⟨fun i => f.app i ≫ g.app i, by
    intro i j u
    rw [Functor.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm,
      Category.assoc]⟩
  id_comp := by intros; apply hext; intro i; exact Category.id_comp _
  comp_id := by intros; apply hext; intro i; exact Category.comp_id _
  assoc := by intros; apply hext; intro i; exact Category.assoc _ _ _

def ev (D : AbelianDiagram I) (i : I) : PsLimObj D ⥤ (D.obj i).obj where
  obj X := X.obj i
  map f := PsLimHom.app f i
  map_id _ := rfl
  map_comp _ _ := rfl

instance mapAdd {i j : I} (u : i ⟶ j) : (D.map u).functor.Additive := by
  have := (D.map u).presFinLim
  exact Functor.additive_of_preserves_binary_products _

instance hzero (X Y : PsLimObj D) : Zero (PsLimHom X Y) where
  zero := ⟨fun _ => 0, by intros; simp⟩

instance hadd (X Y : PsLimObj D) : Add (PsLimHom X Y) where
  add f g := ⟨fun i => f.app i + g.app i, by
    intro i j u
    rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, f.comm, g.comm]⟩

instance hneg (X Y : PsLimObj D) : Neg (PsLimHom X Y) where
  neg f := ⟨fun i => -f.app i, by
    intro i j u
    rw [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, f.comm]⟩

instance homGroup (X Y : PsLimObj D) : AddCommGroup (PsLimHom X Y) where
  add_assoc := by intros; apply hext; intro; exact add_assoc _ _ _
  add_comm := by intros; apply hext; intro; exact add_comm _ _
  zero_add := by intros; apply hext; intro; exact zero_add _
  add_zero := by intros; apply hext; intro; exact add_zero _
  neg_add_cancel := by intros; apply hext; intro; exact neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance pre : Preadditive (PsLimObj D) where
  homGroup := homGroup
  add_comp := by intros; apply hext; intro; exact Preadditive.add_comp _ _ _ _ _ _
  comp_add := by intros; apply hext; intro; exact Preadditive.comp_add _ _ _ _ _ _

instance evAdd (i : I) : (ev D i).Additive where
  map_add := rfl

theorem mapEq {C E : Type} [Category.{0} C] [Category.{0} E]
    {F G : C ⥤ E} (h : F = G) {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ eqToHom (congrArg (fun H => H.obj Y) h) =
      eqToHom (congrArg (fun H => H.obj X) h) ≫ G.map f := by
  subst G
  simp

variable {J : Type} [SmallCategory J] (F : J ⥤ PsLimObj D)

def transition {i j : I} (u : i ⟶ j) :
    (F ⋙ ev D i) ⋙ (D.map u).functor ≅ F ⋙ ev D j :=
  NatIso.ofComponents (fun a => (F.obj a).iso u) (by
    intro a b f
    exact PsLimHom.comm (F.map f) u)

variable [FinCategory J]

instance mapLim {i j : I} (u : i ⟶ j) : PreservesFiniteLimits (D.map u).functor :=
  (D.map u).presFinLim

instance mapColim {i j : I} (u : i ⟶ j) : PreservesFiniteColimits (D.map u).functor :=
  (D.map u).presFinColim

def limIso {i j : I} (u : i ⟶ j) :
    (D.map u).functor.obj (limit (F ⋙ ev D i)) ≅ limit (F ⋙ ev D j) :=
  preservesLimitIso _ _ ≪≫ HasLimit.isoOfNatIso (transition F u)

lemma limIso_π {i j : I} (u : i ⟶ j) (a : J) :
    (limIso F u).hom ≫ limit.π (F ⋙ ev D j) a =
      (D.map u).functor.map (limit.π (F ⋙ ev D i) a) ≫ ((F.obj a).iso u).hom := by
  unfold limIso
  rw [Iso.trans_hom, Category.assoc, HasLimit.isoOfNatIso_hom_π,
    ← Category.assoc, preservesLimitIso_hom_π]
  rfl

def limObj : PsLimObj D where
  obj i := limit (F ⋙ ev D i)
  iso := limIso F
  iso_id i := by
    apply limit.hom_ext
    intro a
    rw [limIso_π, PsLimObj.iso_id]
    exact mapEq (D.map_id i) (limit.π (F ⋙ ev D i) a)
  iso_comp {i j k} u v := by
    apply limit.hom_ext
    intro a
    erw [limIso_π, PsLimObj.iso_comp, ← Category.assoc ((D.map (u ≫ v)).functor.map _),
      mapEq (D.map_comp u v) (limit.π (F ⋙ ev D i) a),
      Category.assoc, Category.assoc, Category.assoc, limIso_π, ← Category.assoc
        ((D.map v).functor.map (limIso F u).hom), ← Functor.map_comp
          (D.map v).functor (limIso F u).hom, limIso_π, Functor.map_comp,
      Category.assoc]
    rfl

def limitCone : Cone F where
  pt := limObj F
  π :=
    { app := fun a => (⟨fun i => limit.π (F ⋙ ev D i) a,
        fun {_ _} u => (limIso_π F u a).symm⟩ : PsLimHom (limObj F) (F.obj a))
      naturality := by
        intro a b f
        erw [Functor.const_obj_map, Category.id_comp]
        apply hext
        intro i
        exact (limit.w (F ⋙ ev D i) f).symm }

def limitIsLimit : IsLimit (limitCone F) where
  lift s := (⟨fun i => limit.lift (F ⋙ ev D i) ((ev D i).mapCone s), by
    intro i j u
    apply limit.hom_ext (F := F ⋙ ev D j)
    intro a
    change (_ ≫ (limIso F u).hom) ≫ _ = (_ ≫ _) ≫ _
    erw [Category.assoc, limIso_π, ← Category.assoc, ← Functor.map_comp, limit.lift_π,
      Category.assoc, limit.lift_π]
    exact PsLimHom.comm (s.π.app a) u⟩ : PsLimHom s.pt (limObj F))
  fac s a := by
    apply hext
    intro i
    exact limit.lift_π ((ev D i).mapCone s) a
  uniq s m h := by
    apply hext
    intro i
    apply limit.hom_ext (F := F ⋙ ev D i)
    intro a
    change _ = limit.lift (F ⋙ ev D i) ((ev D i).mapCone s) ≫ _
    rw [limit.lift_π]
    exact congrArg ((ev D i).map) (h a)

instance finiteLim : HasFiniteLimits (PsLimObj D) :=
  ⟨fun _ _ _ => ⟨fun F => ⟨⟨⟨limitCone F, limitIsLimit F⟩⟩⟩⟩⟩

instance evLim (i : I) : PreservesFiniteLimits (ev D i) :=
  ⟨fun _ _ _ => ⟨fun {F} =>
    preservesLimit_of_preserves_limit_cone (limitIsLimit F)
      (limit.isLimit (F ⋙ ev D i))⟩⟩

def colimIso {i j : I} (u : i ⟶ j) :
    (D.map u).functor.obj (colimit (F ⋙ ev D i)) ≅ colimit (F ⋙ ev D j) :=
  preservesColimitIso _ _ ≪≫ HasColimit.isoOfNatIso (transition F u)

lemma colimIso_ι {i j : I} (u : i ⟶ j) (a : J) :
    (D.map u).functor.map (colimit.ι (F ⋙ ev D i) a) ≫ (colimIso F u).hom =
      ((F.obj a).iso u).hom ≫ colimit.ι (F ⋙ ev D j) a := by
  unfold colimIso
  rw [Iso.trans_hom, ← Category.assoc, ι_preservesColimitIso_hom,
    HasColimit.isoOfNatIso_ι_hom]
  rfl

lemma colimExt {i j : I} (u : i ⟶ j) {Y : (D.obj j).obj}
    {f g : (D.map u).functor.obj (colimit (F ⋙ ev D i)) ⟶ Y}
    (h : ∀ a, (D.map u).functor.map (colimit.ι (F ⋙ ev D i) a) ≫ f =
      (D.map u).functor.map (colimit.ι (F ⋙ ev D i) a) ≫ g) : f = g :=
  (isColimitOfPreserves (D.map u).functor (colimit.isColimit (F ⋙ ev D i))).hom_ext h

def colimObj : PsLimObj D where
  obj i := colimit (F ⋙ ev D i)
  iso := colimIso F
  iso_id i := by
    apply colimExt F (𝟙 i)
    intro a
    rw [colimIso_ι, PsLimObj.iso_id]
    exact (mapEq (D.map_id i) (colimit.ι (F ⋙ ev D i) a)).symm
  iso_comp {i j k} u v := by
    apply colimExt F (u ≫ v)
    intro a
    erw [colimIso_ι, PsLimObj.iso_comp, ← Category.assoc
      ((D.map (u ≫ v)).functor.map _), mapEq (D.map_comp u v) (colimit.ι (F ⋙ ev D i) a),
      Category.assoc, Category.assoc, Category.assoc, Functor.comp_map,
      ← Category.assoc ((D.map v).functor.map ((D.map u).functor.map _)),
      ← Functor.map_comp, colimIso_ι, Functor.map_comp, Category.assoc, colimIso_ι]
    rfl

def colimitCocone : Cocone F where
  pt := colimObj F
  ι :=
    { app := fun a => (⟨fun i => colimit.ι (F ⋙ ev D i) a,
        fun {_ _} u => colimIso_ι F u a⟩ : PsLimHom (F.obj a) (colimObj F))
      naturality := by
        intro a b f
        erw [Functor.const_obj_map, Category.comp_id]
        apply hext
        intro i
        exact colimit.w (F ⋙ ev D i) f }

def colimitIsColimit : IsColimit (colimitCocone F) where
  desc s := (⟨fun i => colimit.desc (F ⋙ ev D i) ((ev D i).mapCocone s), by
    intro i j u
    apply colimExt F u
    intro a
    change _ ≫ (_ ≫ _) = _ ≫ ((colimIso F u).hom ≫ _)
    erw [← Category.assoc, ← Functor.map_comp, colimit.ι_desc,
      ← Category.assoc, colimIso_ι, Category.assoc, colimit.ι_desc]
    exact PsLimHom.comm (s.ι.app a) u⟩ : PsLimHom (colimObj F) s.pt)
  fac s a := by
    apply hext
    intro i
    exact colimit.ι_desc ((ev D i).mapCocone s) a
  uniq s m h := by
    apply hext
    intro i
    apply colimit.hom_ext (F := F ⋙ ev D i)
    intro a
    change _ = _ ≫ colimit.desc (F ⋙ ev D i) ((ev D i).mapCocone s)
    rw [colimit.ι_desc]
    exact congrArg ((ev D i).map) (h a)

instance finiteColim : HasFiniteColimits (PsLimObj D) :=
  ⟨fun _ _ _ => ⟨fun F => ⟨⟨⟨colimitCocone F, colimitIsColimit F⟩⟩⟩⟩⟩

instance evColim (i : I) : PreservesFiniteColimits (ev D i) :=
  ⟨fun _ _ _ => ⟨fun {F} =>
    preservesColimit_of_preserves_colimit_cocone (colimitIsColimit F)
      (colimit.isColimit (F ⋙ ev D i))⟩⟩

lemma joint {X Y : PsLimObj D} (f : X ⟶ Y)
    (h : ∀ i, IsIso ((ev D i).map f)) : IsIso f := by
  change PsLimHom X Y at f
  change ∀ i, IsIso (f.app i) at h
  let g : PsLimHom Y X := ⟨fun i => inv (f.app i), by
    intro i j u
    rw [Functor.map_inv, IsIso.inv_comp_eq, ← Category.assoc, f.comm,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩
  exact ⟨⟨g, hext (fun i => IsIso.hom_inv_id (f.app i)),
    hext (fun i => IsIso.inv_hom_id (f.app i))⟩⟩

instance comparison {X Y : PsLimObj D} (f : X ⟶ Y) :
    IsIso (Abelian.coimageImageComparison f) := by
  apply joint
  intro i
  rw [Arrow.isIso_iff_isIso_of_isIso
    (Abelian.PreservesCoimageImageComparison.iso (ev D i) f).hom]
  infer_instance

abbrev psAb (D : AbelianDiagram I) : Abelian (PsLimObj D) :=
  Abelian.ofCoimageImageComparisonIsIso

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_417504.main := by
  refine ⟨⟨Sol.bic AbelianCat, fun _ _ => rfl, Sol.strict AbelianCat⟩,
    ⟨Sol.bic AB3Cat, fun _ _ => rfl, Sol.strict AB3Cat⟩,
    ⟨Sol.bic AB4Cat, fun _ _ => rfl, Sol.strict AB4Cat⟩, ?_⟩
  intro I _ D
  refine ⟨Sol.psCat, fun _ _ => rfl, ⟨Sol.psAb D⟩, ?_⟩
  intro i
  exact ⟨Sol.ev D i, fun _ => rfl, Sol.evLim i, Sol.evColim i⟩
