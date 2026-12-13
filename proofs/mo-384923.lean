import OMAStatements.S_mo_384923
open CategoryTheory Category Bicategory
open scoped Bicategory
open OMA.S_mo_384923 (RightClosed StrictlyRightClosed Biequivalent homFunctor)
universe w v u s t r
namespace OMA.Aux
section
variable {U : Type s} [Bicategory.{t,r} U] {B : Type u} [Bicategory.{w,v} B]
structure Lift (_E : Pseudofunctor U B) where
  orig : U
variable (E : Pseudofunctor U B)
instance liftStruct : CategoryStruct (Lift E) where
  Hom a b := a.orig ⟶ b.orig
  id a := 𝟙 a.orig
  comp f g := f ≫ g
structure Cell {a b : Lift E} (f g : a ⟶ b) where
  raw : E.map f ⟶ E.map g
theorem Cell.ext {a b : Lift E} {f g : a ⟶ b} {η θ : Cell E f g} (h : η.raw = θ.raw) : η = θ := by
  cases η; cases θ; cases h; rfl
instance liftHom (a b : Lift E) : Category.{w} (a ⟶ b) where
  Hom f g := Cell E f g
  id f := ⟨𝟙 (E.map f)⟩
  comp η θ := ⟨η.raw ≫ θ.raw⟩
  id_comp := by intros; apply Cell.ext; dsimp; simp
  comp_id := by intros; apply Cell.ext; dsimp; simp
  assoc := by intros; apply Cell.ext; dsimp; simp
@[simp] theorem rawId {a b : Lift E} (f : a ⟶ b) : (𝟙 f : Cell E f f).raw = 𝟙 (E.map f) := rfl
@[simp] theorem rawComp {a b : Lift E} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ : Cell E f h).raw = (η : Cell E f g).raw ≫ (θ : Cell E g h).raw := rfl
@[simp] theorem raw_eqToHom {a b : Lift E} {f g : a ⟶ b} (h : f = g) :
    (eqToHom h : Cell E f g).raw = eqToHom (congrArg E.map h) := by cases h; rfl
@[local simp] theorem lift_id (a : Lift E) : (𝟙 a : a ⟶ a) = 𝟙 a.orig := rfl
@[local simp] theorem lift_comp {a b c : Lift E} (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g : a ⟶ c) = (f ≫ g : a.orig ⟶ c.orig) := rfl
@[simp] def packIso {a b : Lift E} {f g : a ⟶ b} (i : E.map f ≅ E.map g) : f ≅ g where
  hom := ⟨i.hom⟩
  inv := ⟨i.inv⟩
  hom_inv_id := by apply Cell.ext; exact i.hom_inv_id
  inv_hom_id := by apply Cell.ext; exact i.inv_hom_id
@[local simp] def wl {a b c : Lift E} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) : f ≫ g ⟶ f ≫ h :=
  ⟨(E.mapComp f g).hom ≫ E.map f ◁ (η : Cell E g h).raw ≫ (E.mapComp f h).inv⟩
@[local simp] def wr {a b c : Lift E} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) : f ≫ h ⟶ g ≫ h :=
  ⟨(E.mapComp f h).hom ≫ (η : Cell E f g).raw ▷ E.map h ≫ (E.mapComp g h).inv⟩
theorem acInv {a b c d : U} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    E.map₂ (α_ f g h).inv = (E.mapComp f (g ≫ h)).hom ≫ E.map f ◁ (E.mapComp g h).hom ≫
      (α_ (E.map f) (E.map g) (E.map h)).inv ≫ (E.mapComp f g).inv ▷ E.map h ≫ (E.mapComp (f ≫ g) h).inv := by
  apply (cancel_epi (E.map₂Iso (α_ f g h)).hom).mp
  simpa using (show (E.map₂Iso (α_ f g h)).hom ≫ E.map₂ (α_ f g h).inv = 𝟙 _ from (E.map₂Iso (α_ f g h)).hom_inv_id)
set_option maxHeartbeats 700000 in
instance liftBicat : Bicategory.{w,r} (Lift E) :=
  { liftStruct E with
    homCategory := liftHom E
    whiskerLeft := @wl _ _ _ _ E
    whiskerRight := @wr _ _ _ _ E
    associator := fun {_ _ _ _} f g h => packIso E (E.map₂Iso (α_ f g h))
    leftUnitor := fun {_ _} f => packIso E (E.map₂Iso (λ_ f))
    rightUnitor := fun {_ _} f => packIso E (E.map₂Iso (ρ_ f))
    whiskerLeft_id := by intros; apply Cell.ext; simp
    whiskerLeft_comp := by intros; apply Cell.ext; simp
    id_whiskerLeft := by
      intro a b f g η
      apply Cell.ext
      simp only [wl, packIso, rawComp, lift_id, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv]
      rw [E.mapComp_id_left_inv g, E.map₂_left_unitor f]
      simp only [Category.assoc]
      rw [whisker_exchange_assoc, leftUnitor_naturality_assoc]
    comp_whiskerLeft := by
      intro a b c d f g h k η
      apply Cell.ext
      simp [acInv]
      rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc]
      simp
    id_whiskerRight := by intros; apply Cell.ext; simp
    comp_whiskerRight := by intros; apply Cell.ext; simp
    whiskerRight_id := by
      intro a b f g η
      apply Cell.ext
      simp only [wr, packIso, rawComp, lift_id, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv]
      rw [E.mapComp_id_right_inv g, E.map₂_right_unitor f]
      simp only [Category.assoc]
      rw [← whisker_exchange_assoc, rightUnitor_naturality_assoc]
    whiskerRight_comp := by
      intro a b c d f k η g h
      apply Cell.ext
      simp [acInv, -whiskerRight_comp]
      rw [← whiskerRight_comp_assoc, whisker_exchange_assoc]
      simp
    whisker_assoc := by intros; apply Cell.ext; simp [acInv]
    whisker_exchange := by intros; apply Cell.ext; simp [whisker_exchange]
    pentagon := by
      intro a b c d e f g h i
      apply Cell.ext
      simp only [wl, wr, packIso, rawComp, PrelaxFunctor.map₂Iso_hom]
      rw [← E.map₂_whisker_right, ← E.map₂_whisker_left]
      have H := congrArg E.map₂ (pentagon (B := U) f g h i)
      simp only [PrelaxFunctor.map₂_comp] at H
      exact H
    triangle := by
      intro a b c f g
      apply Cell.ext
      simp only [wl, wr, packIso, rawComp, PrelaxFunctor.map₂Iso_hom]
      rw [← E.map₂_whisker_left, ← E.map₂_whisker_right]
      have H := congrArg E.map₂ (triangle (B := U) f g)
      simp only [PrelaxFunctor.map₂_comp] at H
      exact H }

@[local simp] theorem mapEq {a b : U} {f g : a ⟶ b} (h : f = g) :
    E.map₂ (eqToHom h) = eqToHom (congrArg E.map h) := by cases h; simp

instance liftStrict [Strict U] : Strict (Lift E) where
  id_comp := fun f => Strict.id_comp (B := U) f
  comp_id := fun f => Strict.comp_id (B := U) f
  assoc := fun f g h => Strict.assoc (B := U) f g h
  leftUnitor_eqToIso := by
    intro a b f
    apply Iso.ext; apply Cell.ext
    change E.map₂ (@leftUnitor U _ _ _ f).hom = Cell.raw (@eqToHom (a ⟶ b) (liftHom E a b).toCategoryStruct _ _ (Strict.id_comp (B := U) f))
    rw [Strict.leftUnitor_eqToIso]; simp
  rightUnitor_eqToIso := by
    intro a b f
    apply Iso.ext; apply Cell.ext
    change E.map₂ (@rightUnitor U _ _ _ f).hom = Cell.raw (@eqToHom (a ⟶ b) (liftHom E a b).toCategoryStruct _ _ (Strict.comp_id (B := U) f))
    rw [Strict.rightUnitor_eqToIso]; simp
  associator_eqToIso := by
    intro a b c d f g h
    apply Iso.ext; apply Cell.ext
    change E.map₂ (@associator U _ _ _ _ _ f g h).hom = Cell.raw (@eqToHom (a ⟶ d) (liftHom E a d).toCategoryStruct _ _ (Strict.assoc (B := U) f g h))
    rw [Strict.associator_eqToIso]; simp

def forget : Pseudofunctor (Lift E) B where
  obj a := E.obj a.orig
  map f := E.map f
  map₂ η := (Cell.raw η)
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId a := E.mapId a.orig
  mapComp f g := E.mapComp f g
  map₂_whisker_left _ _ _ _ := rfl
  map₂_whisker_right _ _ := rfl
  map₂_associator f g h := E.map₂_associator f g h
  map₂_left_unitor f := E.map₂_left_unitor f
  map₂_right_unitor f := E.map₂_right_unitor f

@[simp] theorem rawWL {a b c : Lift E} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    (Cell.raw (f ◁ η)) = (E.mapComp f g).hom ≫ E.map f ◁ Cell.raw η ≫ (E.mapComp f h).inv := rfl
@[simp] theorem rawWR {a b c : Lift E} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    Cell.raw (η ▷ h) = (E.mapComp f h).hom ≫ Cell.raw η ▷ E.map h ≫ (E.mapComp g h).inv := rfl
@[simp] theorem rawAS {a b c d : Lift E} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Cell.raw (α_ f g h).hom = E.map₂ (@associator U _ _ _ _ _ f g h).hom := rfl
@[simp] theorem rawLU {a b : Lift E} (f : a ⟶ b) : Cell.raw (λ_ f).hom = E.map₂ (@leftUnitor U _ _ _ f).hom := rfl
@[simp] theorem rawRU {a b : Lift E} (f : a ⟶ b) : Cell.raw (ρ_ f).hom = E.map₂ (@rightUnitor U _ _ _ f).hom := rfl
end

section
variable {B : Type u} [Bicategory.{w,v} B] {a b c d : B}

def horiz {f f' : a ⟶ b} {g g' : b ⟶ c} (i : f ≅ f') (j : g ≅ g') : f ≫ g ≅ f' ≫ g' :=
  whiskerRightIso i g ≪≫ whiskerLeftIso f' j

@[simp] theorem horiz_hom {f f' : a ⟶ b} {g g' : b ⟶ c} (i : f ≅ f') (j : g ≅ g') :
    (horiz i j).hom = i.hom ▷ g ≫ f' ◁ j.hom := rfl

theorem horiz_assoc {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} (i : f ≅ f') (j : g ≅ g') (k : h ≅ h') :
    (α_ f g h).hom ≫ (horiz i (horiz j k)).hom = (horiz (horiz i j) k).hom ≫ (α_ f' g' h').hom := by
  simp only [horiz_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← associator_naturality_left_assoc, ← associator_naturality_middle_assoc, ← associator_naturality_right]

theorem horiz_assoc_aux {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} {fg : a ⟶ c} {gh : b ⟶ d}
    (i : f ≅ f') (j : g ≅ g') (k : h ≅ h') (m : fg ≅ f ≫ g) (n : gh ≅ g ≫ h)
    {x : a ⟶ d} (tail : f' ≫ g' ≫ h' ⟶ x) :
    (α_ f g h).hom ≫ (horiz i n.symm).hom ≫ f' ◁ n.hom ≫ f' ◁ (horiz j k).hom ≫ tail =
      (horiz m.symm k).hom ≫ m.hom ▷ h' ≫ (horiz i j).hom ▷ h' ≫ (α_ f' g' h').hom ≫ tail := by
  have H := congrArg (fun η => η ≫ tail) (horiz_assoc i j k)
  simp only [horiz_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc] at H
  simp only [horiz_hom, Category.assoc, Iso.symm_hom, whiskerLeft_inv_hom_assoc]
  rw [whisker_exchange_assoc m.hom, inv_hom_whiskerRight_assoc, whisker_exchange_assoc (i.hom ▷ g ≫ f' ◁ j.hom)]
  simpa only [horiz_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc] using H
end

structure Node (B : Type u) where
  val : B
instance nodeCat (B : Type u) [Quiver.{v} B] : Category.{max u v} (Node B) where
  Hom a b := Quiver.Path a.val b.val
  id _ := .nil
  comp p q := p.comp q
  id_comp := Quiver.Path.nil_comp
  comp_id := fun _ => rfl
  assoc := Quiver.Path.comp_assoc
section
variable (B : Type u) [Bicategory.{w,v} B]
def toPaths : Node B ⥤ Paths B where
  obj a := (Paths.of B).obj a.val
  map p := p
  map_id _ := rfl
  map_comp _ _ := rfl

def evalAux : Pseudofunctor (LocallyDiscrete (Node B)) B :=
  (toPaths B).toPseudofunctor.comp ((FreeBicategory.inclusion B).comp (FreeBicategory.lift (Prefunctor.id B)))
def eMap {a b : LocallyDiscrete (Node B)} (f : a ⟶ b) : a.as.val ⟶ b.as.val := (evalAux B).map f
def eMap₂ {a b : LocallyDiscrete (Node B)} {f g : a ⟶ b} (η : f ⟶ g) : eMap B f ⟶ eMap B g := (evalAux B).map₂ η
def eId (a : LocallyDiscrete (Node B)) : eMap B (𝟙 a) ≅ 𝟙 a.as.val := (evalAux B).mapId a
def eComp {a b c : LocallyDiscrete (Node B)} (f : a ⟶ b) (g : b ⟶ c) : eMap B (f ≫ g) ≅ eMap B f ≫ eMap B g := (evalAux B).mapComp f g
abbrev eval : Pseudofunctor (LocallyDiscrete (Node B)) B where
  obj a := a.as.val
  map f := eMap B f
  map₂ η := eMap₂ B η
  map₂_id f := (evalAux B).map₂_id f
  map₂_comp η θ := (evalAux B).map₂_comp η θ
  mapId := eId B
  mapComp f g := eComp B f g
  map₂_whisker_left f _ _ η := (evalAux B).map₂_whisker_left f η
  map₂_whisker_right η h := (evalAux B).map₂_whisker_right η h
  map₂_associator f g h := (evalAux B).map₂_associator f g h
  map₂_left_unitor f := (evalAux B).map₂_left_unitor f
  map₂_right_unitor f := (evalAux B).map₂_right_unitor f
abbrev pp (a : B) : LocallyDiscrete (Node B) := ⟨⟨a⟩⟩
abbrev ss {a b : B} (f : a ⟶ b) : pp B a ⟶ pp B b := ⟨f.toPath⟩
abbrev T := Lift (eval B)
abbrev pt (a : B) : T B := ⟨pp B a⟩
abbrev sg {a b : B} (f : a ⟶ b) : pt B a ⟶ pt B b := ss B f

theorem eLU {a b : LocallyDiscrete (Node B)} (p : a ⟶ b) :
    eMap₂ B (λ_ p).hom = (eComp B (𝟙 a) p).hom ≫ (eId B a).hom ▷ eMap B p ≫ (λ_ (eMap B p)).hom :=
  (evalAux B).map₂_left_unitor p

theorem eRU {a b : LocallyDiscrete (Node B)} (p : a ⟶ b) :
    eMap₂ B (ρ_ p).hom = (eComp B p (𝟙 b)).hom ≫ eMap B p ◁ (eId B b).hom ≫ (ρ_ (eMap B p)).hom :=
  (evalAux B).map₂_right_unitor p

theorem eAS {a b c d : LocallyDiscrete (Node B)} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) :
    eMap₂ B (α_ p q r).hom = (eComp B (p ≫ q) r).hom ≫ (eComp B p q).hom ▷ eMap B r ≫
      (α_ (eMap B p) (eMap B q) (eMap B r)).hom ≫ eMap B p ◁ (eComp B q r).inv ≫ (eComp B p (q ≫ r)).inv :=
  (evalAux B).map₂_associator p q r

def si {a b : B} (f : a ⟶ b) : (eval B).map (ss B f) ≅ f := λ_ f

def phi {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : sg B f ⟶ sg B g :=
  ⟨(si B f).hom ≫ η ≫ (si B g).inv⟩

@[local simp] theorem phi_raw {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    Cell.raw (phi B η) = (si B f).hom ≫ η ≫ (si B g).inv := rfl

def ec {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : sg B (f ≫ g) ≅ sg B f ≫ sg B g :=
  packIso (eval B) (si B (f ≫ g) ≪≫ horiz (si B f).symm (si B g).symm ≪≫ ((eval B).mapComp (ss B f) (ss B g)).symm)

def ei (a : B) : sg B (𝟙 a) ≅ 𝟙 (pt B a) := packIso (eval B) (si B (𝟙 a) ≪≫ ((eval B).mapId (pp B a)).symm)

set_option maxHeartbeats 800000 in
def embO : OplaxFunctor B (T B) where
  obj := pt B
  map f := sg B f
  map₂ η := phi B η
  map₂_id _ := by apply Cell.ext; simp
  map₂_comp _ _ := by apply Cell.ext; simp
  mapId a := (ei B a).hom
  mapComp f g := (ec B f g).hom
  mapComp_naturality_left η g := by
    apply Cell.ext
    simp [ec, whisker_exchange_assoc, lift_comp]
  mapComp_naturality_right f _ _ η := by
    apply Cell.ext
    simp [ec, whisker_exchange_assoc, lift_comp]
  map₂_leftUnitor f := by
    apply Cell.ext
    simp [ec, ei, lift_comp, lift_id, whisker_exchange_assoc, eLU]
  map₂_rightUnitor f := by
    apply Cell.ext
    simp [ec, ei, lift_comp, lift_id, eRU]
  map₂_associator f g h := by
    apply Cell.ext
    simp [ec, lift_comp, eAS, -horiz_hom]
    exact horiz_assoc_aux (si B f).symm (si B g).symm (si B h).symm (si B (f ≫ g)) (si B (g ≫ h)) _

def emb : Pseudofunctor B (T B) := Pseudofunctor.mkOfOplax (embO B)
  { mapIdIso := ei B, mapCompIso := ec B, mapIdIso_hom := rfl, mapCompIso_hom := fun _ _ => rfl }

def localEq (a b : B) : (a ⟶ b) ≌ (pt B a ⟶ pt B b) where
  functor := homFunctor (emb B) a b
  inverse := homFunctor (forget (eval B)) (pt B a) (pt B b)
  unitIso := NatIso.ofComponents (fun f => (si B f).symm) (by
    intro f g η
    change η ≫ (si B g).inv = (si B f).inv ≫ Cell.raw (phi B η)
    simp)
  counitIso := NatIso.ofComponents (fun p => packIso (eval B) (si B (eMap B p))) (by
    intro p q η
    apply Cell.ext
    change Cell.raw (phi B (Cell.raw η)) ≫ (si B (eMap B q)).hom = (si B (eMap B p)).hom ≫ Cell.raw η
    simp; rfl)
  functor_unitIso_comp f := by
    apply Cell.ext
    change Cell.raw (phi B (si B f).inv) ≫ (si B (eMap B (sg B f))).hom = 𝟙 (eMap B (sg B f))
    simp

theorem biEq : Biequivalent B (T B) := by
  refine ⟨emb B, fun a b => (localEq B a b).isEquivalence_functor, ?_⟩
  intro c
  refine ⟨c.orig.as.val, ?_⟩
  exact ⟨Bicategory.Equivalence.id c⟩
end

abbrev P {C : Type u} [Bicategory.{w,v} C] {a b : C} (f : a ⟶ b) (z : C) := OMA.S_mo_384923.precomp f z

section
variable (B : Type u) [Bicategory.{w,v} B]
abbrev evHom (a b : B) : (pt B a ⟶ pt B b) ⥤ (a ⟶ b) := (localEq B a b).inverse

def evPre {a b : B} (f : pt B a ⟶ pt B b) (z : B) :
    P f (pt B z) ⋙ evHom B a z ≅ evHom B b z ⋙ P (eMap B f) z :=
  NatIso.ofComponents (fun g => eComp B f g) (by
    intro g h η
    change Cell.raw (f ◁ η) ≫ (eComp B f h).hom = (eComp B f g).hom ≫ eMap B f ◁ Cell.raw η
    simp; rfl)

theorem liftClosed (h : RightClosed B) : RightClosed (T B) := by
  intro a b z f
  let a₀ := a.orig.as.val
  let b₀ := b.orig.as.val
  let z₀ := z.orig.as.val
  change (P (show pt B a₀ ⟶ pt B b₀ from f) (pt B z₀)).IsLeftAdjoint
  haveI := h a₀ b₀ z₀ (eMap B f)
  let W := P (eMap B f) z₀
  let I := (localEq B b₀ z₀).symm
  let J := localEq B a₀ z₀
  let L := P (show pt B a₀ ⟶ pt B b₀ from f) (pt B z₀)
  let A := (I.toAdjunction.comp (CategoryTheory.Adjunction.ofIsLeftAdjoint W)).comp J.toAdjunction
  have j : (I.functor ⋙ W) ⋙ J.functor ≅ L :=
    Functor.isoWhiskerRight (evPre B f z₀).symm J.functor ≪≫
      Functor.associator L J.inverse J.functor ≪≫
        Functor.isoWhiskerLeft L J.counitIso ≪≫ Functor.rightUnitor L
  exact (A.ofNatIsoLeft j).isLeftAdjoint
end

structure Pair (X Y : Cat.{w,v}) where
  L : Y ⥤ X
  R : X ⥤ Y
  A : L ⊣ R

def pid (X : Cat.{w,v}) : Pair X X := ⟨𝟭 X, 𝟭 X, CategoryTheory.Adjunction.id⟩
def pcomp {X Y Z : Cat.{w,v}} (a : Pair X Y) (b : Pair Y Z) : Pair X Z :=
  ⟨b.L ⋙ a.L, a.R ⋙ b.R, b.A.comp a.A⟩

theorem pcomp_id {X Y : Cat.{w,v}} (a : Pair X Y) : pcomp a (pid Y) = a := by
  cases a with
  | mk L R A =>
    change Pair.mk L R _ = Pair.mk L R A
    congr 1
    apply CategoryTheory.Adjunction.ext
    ext x
    simp [pid, CategoryTheory.Adjunction.comp_unit_app]

theorem pcomp_assoc {X Y Z W : Cat.{w,v}} (a : Pair X Y) (b : Pair Y Z) (c : Pair Z W) :
    pcomp (pcomp a b) c = pcomp a (pcomp b c) := by
  cases a with
  | mk L₁ R₁ A₁ =>
    cases b with
    | mk L₂ R₂ A₂ =>
      cases c with
      | mk L₃ R₃ A₃ =>
        change Pair.mk (L₃ ⋙ L₂ ⋙ L₁) (R₁ ⋙ R₂ ⋙ R₃) _ = Pair.mk (L₃ ⋙ L₂ ⋙ L₁) (R₁ ⋙ R₂ ⋙ R₃) _
        congr 1
        apply CategoryTheory.Adjunction.ext
        ext x
        simp [pcomp, CategoryTheory.Adjunction.comp_unit_app]

theorem mate {X Y : Cat.{w,v}} {L L' : Y ⥤ X} {R R' : X ⥤ Y} {A : L ⊣ R} {A' : L' ⊣ R'}
    (h : (⟨L,R,A⟩ : Pair X Y) = ⟨L',R',A'⟩) (k : X) :
    A.homEquiv (R'.obj k) k ((eqToIso (congrArg Pair.L h)).hom.app (R'.obj k) ≫ A'.counit.app k) =
        (eqToIso (congrArg Pair.R h.symm)).hom.app k := by
  cases h
  apply (A.homEquiv _ _).symm.injective
  simp [CategoryTheory.Adjunction.homEquiv_counit]

def replaceL {X Y : Cat.{w,v}} (p : Pair X Y) (L : Y ⥤ X) (h : p.L = L) : Pair X Y :=
  ⟨L, p.R, h ▸ p.A⟩
theorem replaceL_eq {X Y : Cat.{w,v}} (p : Pair X Y) (L : Y ⥤ X) (h : p.L = L) : replaceL p L h = p := by
  cases p
  subst L
  rfl

section
variable {C : Type u} [Bicategory.{w,v} C] [Strict C]

theorem lunit (a z : C) : P (𝟙 a) z = 𝟭 (a ⟶ z) := by
  refine Functor.ext_of_iso (show P (𝟙 a) z ≅ 𝟭 (a ⟶ z) from leftUnitorNatIso a z) (fun k => Strict.id_comp k) ?_
  intro k
  change (λ_ k).hom = _
  rw [Strict.leftUnitor_eqToIso]; rfl

theorem lassoc {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (z : C) :
    P (f ≫ g) z = P g z ⋙ P f z := by
  refine Functor.ext_of_iso (show P (f ≫ g) z ≅ P g z ⋙ P f z from associatorNatIsoRight f g z)
    (fun k => Strict.assoc f g k) ?_
  intro k
  change (α_ f g k).hom = _
  rw [Strict.associator_eqToIso]; rfl

variable (D : ∀ {a b : C}, (a ⟶ b) → (z : C) → Pair (Cat.of (a ⟶ z)) (Cat.of (b ⟶ z)))

theorem closedOfPairs
    (dl : ∀ {a b : C} (f : a ⟶ b) (z : C), (D f z).L = P f z)
    (di : ∀ a z : C, D (𝟙 a) z = pid (Cat.of (a ⟶ z)))
    (dc : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (z : C), D (f ≫ g) z = pcomp (D f z) (D g z)) :
    StrictlyRightClosed C := by
  let Q {a b : C} (f : a ⟶ b) (z : C) := replaceL (D f z) (P f z) (dl f z)
  have he {a b : C} (f : a ⟶ b) (z : C) : Q f z = D f z := replaceL_eq ..
  refine ⟨fun f z => (Q f z).R, fun f z => (Q f z).A, ?_, ?_⟩
  · intro a z
    have h : Q (𝟙 a) z = pid (Cat.of (a ⟶ z)) := (he _ _).trans (di a z)
    refine ⟨congrArg Pair.R h.symm, fun k => ?_⟩
    have H := mate h k
    simp only [eqToIso.hom, eqToHom_app] at H
    change (Q (𝟙 a) z).A.homEquiv k k (eqToHom (Strict.id_comp k) ≫ 𝟙 k) = _ at H
    erw [Category.comp_id] at H
    rw [Strict.leftUnitor_eqToIso]
    exact H
  · intro a b c z f g
    have h : Q (f ≫ g) z = pcomp (Q f z) (Q g z) := by
      simpa only [he] using dc f g z
    refine ⟨congrArg Pair.R h.symm, fun k => ?_⟩
    have H := mate h k
    simp only [eqToIso.hom, eqToHom_app] at H
    rw [Strict.associator_eqToIso]
    exact H
end

section
variable (B : Type u) [Bicategory.{w,v} B]
variable (D : ∀ {a b : B}, (a ⟶ b) → (z : T B) → Pair (Cat.of (pt B a ⟶ z)) (Cat.of (pt B b ⟶ z)))

def foldPair (z : T B) {a : B} : ∀ {b : B}, Quiver.Path a b → Pair (Cat.of (pt B a ⟶ z)) (Cat.of (pt B b ⟶ z))
  | _, .nil => pid _
  | _, .cons p e => pcomp (foldPair z p) (D e z)

theorem fold_comp (z : T B) {a b c : B} (p : Quiver.Path a b) (q : Quiver.Path b c) :
    foldPair B D z (p.comp q) = pcomp (foldPair B D z p) (foldPair B D z q) := by
  induction q with
  | nil => exact (pcomp_id _).symm
  | cons q e ih =>
    change pcomp (foldPair B D z (p.comp q)) (D e z) = _
    rw [ih]
    apply pcomp_assoc

theorem fold_left (dl : ∀ {a b : B} (f : a ⟶ b) (z : T B), (D f z).L = P (sg B f) z)
    (z : T B) {a b : B} (p : Quiver.Path a b) : (foldPair B D z p).L = P (⟨p⟩ : pt B a ⟶ pt B b) z := by
  induction p with
  | nil => exact (lunit (pt B a) z).symm
  | cons p e ih =>
    change (D e z).L ⋙ (foldPair B D z p).L = _
    rw [ih, dl]
    exact (lassoc (⟨p⟩ : pt B a ⟶ pt B _) (sg B e) z).symm

theorem strictClosure (h : RightClosed (T B)) : StrictlyRightClosed (T B) := by
  classical
  have H : ∀ (a b : B) (f : a ⟶ b) (z : T B), ∃ R, Nonempty (P (sg B f) z ⊣ R) := by
    intro a b f z
    exact (h _ _ z (sg B f)).exists_rightAdjoint
  choose R A using H
  let D {a b : B} (f : a ⟶ b) (z : T B) : Pair (Cat.of (pt B a ⟶ z)) (Cat.of (pt B b ⟶ z)) :=
    ⟨P (sg B f) z, R a b f z, (A a b f z).some⟩
  let F {a b : T B} (p : a ⟶ b) (z : T B) : Pair (Cat.of (a ⟶ z)) (Cat.of (b ⟶ z)) :=
    foldPair B D z (show Quiver.Path a.orig.as.val b.orig.as.val from (show a.orig ⟶ b.orig from p).as)
  refine closedOfPairs F (fun p z => ?_) (fun a z => rfl) (fun p q z => ?_)
  · exact fold_left B D (fun _ _ => rfl) z _
  · apply fold_comp
end
end OMA.Aux

open OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_384923.main := by
  intro B i h
  exact ⟨T B, liftBicat (eval B), ⟨inferInstance⟩, strictClosure B (liftClosed B h), biEq B⟩