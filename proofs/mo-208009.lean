import OMAStatements.S_mo_208009

open CategoryTheory OMA.S_mo_208009

namespace OMA.P_mo_208009

inductive D
| small
| large
deriving DecidableEq

abbrev sz : D → Nat
| .small => 1
| .large => 2

instance (d : D) : NeZero (sz d) := ⟨by cases d <;> decide⟩

abbrev DH (a b : D) := (Fin (sz a) → Fin (sz b)) × Nat

instance : Category D where
  Hom := DH
  id _ := (id, 0)
  comp f g := (g.1 ∘ f.1, f.2 + g.2)
  id_comp f := Prod.ext rfl (Nat.zero_add _)
  comp_id f := Prod.ext rfl (Nat.add_zero _)
  assoc f g h := Prod.ext rfl (Nat.add_assoc ..)

structure C where
  source : Bool
  n : Nat

abbrev tag (a : C) : WithTerminal D :=
  if a.source then .of (if a.n = 1 then .large else .small) else .star

abbrev A (a : C) := Fin (a.n + 1)
abbrev Hom (a b : C) := (A a → A b) × (tag a ⟶ tag b)

abbrev base : Category C where
  Hom := Hom
  id a := (id, 𝟙 (tag a))
  comp f g := (g.1 ∘ f.1, f.2 ≫ g.2)
  id_comp f := Prod.ext rfl (Category.id_comp _)
  comp_id f := Prod.ext rfl (Category.comp_id _)
  assoc f g h := Prod.ext rfl (Category.assoc ..)

abbrev chaos (T : Type) : Category T where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

def chaosIso (T : Type) (x y : T) : @Iso T (chaos T) x y :=
  @Iso.mk T (chaos T) x y PUnit.unit PUnit.unit rfl rfl

instance : Bicategory.{0,0} C := by
  refine {
    toCategoryStruct := base.toCategoryStruct
    homCategory a b := chaos (Hom a b)
    whiskerLeft := fun {_ _ _} _ {_ _} _ => PUnit.unit
    whiskerRight := fun {_ _ _} {_ _} _ _ => PUnit.unit
    associator _ _ _ := chaosIso _ _ _
    leftUnitor _ := chaosIso _ _ _
    rightUnitor _ := chaosIso _ _ _
    whiskerLeft_id := ?_, whiskerLeft_comp := ?_, id_whiskerLeft := ?_, comp_whiskerLeft := ?_,
    id_whiskerRight := ?_, comp_whiskerRight := ?_, whiskerRight_id := ?_, whiskerRight_comp := ?_,
    whisker_assoc := ?_, whisker_exchange := ?_, pentagon := ?_, triangle := ?_ }
  all_goals intros <;> rfl

instance : Bicategory.Strict C := by
  refine {
    id_comp := base.id_comp
    comp_id := base.comp_id
    assoc := base.assoc
    leftUnitor_eqToIso := ?_, rightUnitor_eqToIso := ?_, associator_eqToIso := ?_ }
  all_goals intros <;> apply Iso.ext <;> exact @Subsingleton.elim PUnit inferInstance _ _

instance (a b : C) (f g : a ⟶ b) : Unique (f ⟶ g) := inferInstanceAs (Unique PUnit)

instance (a b : C) : Quiver.IsThin (a ⟶ b) := fun _ _ => inferInstance

instance {T : Type} [Category.{0} T] [∀ a b : T, Unique (a ⟶ b)] (a b : Cat.of T) : Unique (a ⟶ b) := by
  change Unique ((show T from a) ⟶ (show T from b))
  infer_instance

instance {T : Type} [Category.{0} T] [Quiver.IsThin T] : Quiver.IsThin (Cat.of T) := by
  change Quiver.IsThin T
  infer_instance

instance {X Y : Cat.{0,0}} [Quiver.IsThin Y] (F G : X ⟶ Y) : Subsingleton (F ⟶ G) :=
  ⟨fun f g => Cat.Hom₂.ext (Subsingleton.elim _ _)⟩

def nat (X Y : Cat.{0,0}) [Quiver.IsThin Y] [∀ a b : Y, Unique (a ⟶ b)] (F G : X ⟶ Y) : F ⟶ G :=
  ⟨{ app := fun _ => default, naturality := by intros; exact Subsingleton.elim _ _ }⟩

def ni (X Y : Cat.{0,0}) [Quiver.IsThin Y] [∀ a b : Y, Unique (a ⟶ b)] (F G : X ⟶ Y) : F ≅ G where
  hom := nat X Y F G
  inv := nat X Y G F
  hom_inv_id := by ext; exact Subsingleton.elim _ _
  inv_hom_id := by ext; exact Subsingleton.elim _ _

instance (a b : C) (F G : Weight ⥤ (a ⟶ b)) : Unique (F ⟶ G) where
  default := { app := fun _ => default, naturality := by intros; exact Subsingleton.elim _ _ }
  uniq _ := Subsingleton.elim _ _

abbrev pseudo (X : C → Cat.{0,0}) [∀ x, Quiver.IsThin (X x)]
    [∀ x (a b : X x), Unique (a ⟶ b)]
    (m : ∀ {x y : C}, (x ⟶ y) → (X x ⟶ X y)) : Pseudofunctor C Cat.{0,0} := by
  refine {
    obj := X
    map := m
    map₂ _ := nat _ _ _ _
    mapId _ := ni _ _ _ _
    mapComp _ _ := ni _ _ _ _
    map₂_id := ?_, map₂_comp := ?_, map₂_whisker_left := ?_, map₂_whisker_right := ?_,
    map₂_associator := ?_, map₂_left_unitor := ?_, map₂_right_unitor := ?_ }
  all_goals intros <;> exact Subsingleton.elim _ _

abbrev H (a : C) : Pseudofunctor C Cat.{0,0} :=
  @pseudo (fun x => Cat.of (a ⟶ x)) (fun x => by change Quiver.IsThin (a ⟶ x); infer_instance)
    (fun x f g => by change Unique ((show a ⟶ x from f) ⟶ (show a ⟶ x from g)); infer_instance)
    (fun g => (postCompose a g).toCatHom)

abbrev K (a : C) : Pseudofunctor C Cat.{0,0} :=
  @pseudo (fun x => Cat.of (Weight ⥤ (a ⟶ x))) (fun x => by change Quiver.IsThin (Weight ⥤ (a ⟶ x)); infer_instance)
    (fun x f g => by change Unique ((show Weight ⥤ (a ⟶ x) from f) ⟶ (show Weight ⥤ (a ⟶ x) from g)); infer_instance)
    (fun g => (weightedPost a g).toCatHom)

def weightEquiv (a x : C) : (Weight ⥤ (a ⟶ x)) ≃ ((a ⟶ x) × (a ⟶ x)) where
  toFun F := (F.obj ⟨false⟩, F.obj ⟨true⟩)
  invFun p := { obj := fun b => if b.as then p.2 else p.1, map := fun _ => default }
  left_inv F := by
    refine CategoryTheory.Functor.ext (fun b => ?_) ?_
    · cases b with | mk b => cases b <;> rfl
    · intros; exact Subsingleton.elim _ _
  right_inv p := rfl

def catIso (X Y : Cat.{0,0}) [Quiver.IsThin X] [Quiver.IsThin Y] [∀ a b : X, Unique (a ⟶ b)] [∀ a b : Y, Unique (a ⟶ b)]
    (e : X ≃ Y) : X ≅ Y where
  hom := ({ obj := e, map := fun _ => default } : X ⥤ Y).toCatHom
  inv := ({ obj := e.symm, map := fun _ => default } : Y ⥤ X).toCatHom
  hom_inv_id := by
    apply congrArg Functor.toCatHom
    refine CategoryTheory.Functor.ext e.left_inv ?_
    intros; exact Subsingleton.elim _ _
  inv_hom_id := by
    apply congrArg Functor.toCatHom
    refine CategoryTheory.Functor.ext e.right_inv ?_
    intros; exact Subsingleton.elim _ _

def comparison (a b : C) (e : ∀ x, (b ⟶ x) ≃ ((a ⟶ x) × (a ⟶ x))) :
    Comparison (H b) (K a) := by
  let i (x : C) : (H b).obj x ≅ (K a).obj x :=
    catIso (Cat.of (b ⟶ x)) (Cat.of (Weight ⥤ (a ⟶ x))) ((e x).trans (weightEquiv a x).symm)
  refine ⟨{ app := fun x => (i x).hom, naturality := fun _ => ni _ _ _ _,
             naturality_id := by intros; exact Subsingleton.elim _ _,
             naturality_comp := by intros; exact Subsingleton.elim _ _,
             naturality_naturality := by intros; exact Subsingleton.elim _ _ }, ?_⟩
  intro x; infer_instance

def extract (a b : C) (h : Comparison (H b) (K a)) (x : C) :
    Nonempty ((b ⟶ x) ≃ ((a ⟶ x) × (a ⟶ x))) := by
  obtain ⟨α, hα⟩ := h
  letI := hα x
  let i : Cat.of (b ⟶ x) ≅ Cat.of (Weight ⥤ (a ⟶ x)) := asIso (α.app x)
  let e : (b ⟶ x) ≃ (Weight ⥤ (a ⟶ x)) :=
    { toFun := i.hom.toFunctor.obj, invFun := i.inv.toFunctor.obj
      left_inv := fun y => congrArg (fun f : Cat.of (b ⟶ x) ⟶ Cat.of (b ⟶ x) => f.toFunctor.obj y) i.hom_inv_id
      right_inv := fun y => congrArg (fun f : Cat.of (Weight ⥤ (a ⟶ x)) ⟶ Cat.of (Weight ⥤ (a ⟶ x)) => f.toFunctor.obj y) i.inv_hom_id }
  exact ⟨e.trans (weightEquiv a x)⟩

abbrev dbl (a : C) : C := ⟨a.source, a.n + a.n + 1⟩

def finitePair (a b x : C) (h : b.n + 1 = (a.n + 1) + (a.n + 1)) :
    (A b → A x) ≃ (A a → A x) × (A a → A x) :=
  ((Equiv.arrowCongr (finCongr h |>.trans finSumFinEquiv.symm) (Equiv.refl _))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

def rows (a x : C) : Nonempty (((dbl a) ⟶ x) ≃ ((a ⟶ x) × (a ⟶ x))) := by
  classical
  have hn : (dbl a).n + 1 = (a.n + 1) + (a.n + 1) := by simp [dbl]; omega
  rcases a with ⟨s,n⟩
  rcases x with ⟨t,m⟩
  cases s <;> cases t
  · change Nonempty ((((Fin (n+n+1+1) → Fin (m+1)) × PUnit)) ≃
          (((Fin (n+1) → Fin (m+1)) × PUnit) × ((Fin (n+1) → Fin (m+1)) × PUnit)))
    exact ⟨(Equiv.prodPUnit _).trans ((finitePair ⟨false,n⟩ ⟨false,n+n+1⟩ ⟨false,m⟩ hn).trans
      (Equiv.prodCongr (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm))⟩
  · change Nonempty ((((Fin (n+n+1+1) → Fin (m+1)) × PEmpty)) ≃
          (((Fin (n+1) → Fin (m+1)) × PEmpty) × ((Fin (n+1) → Fin (m+1)) × PEmpty)))
    exact ⟨Equiv.equivOfIsEmpty _ _⟩
  · change Nonempty ((((Fin (n+n+1+1) → Fin (m+1)) × PUnit)) ≃
          (((Fin (n+1) → Fin (m+1)) × PUnit) × ((Fin (n+1) → Fin (m+1)) × PUnit)))
    exact ⟨(Equiv.prodPUnit _).trans ((finitePair ⟨true,n⟩ ⟨true,n+n+1⟩ ⟨false,m⟩ hn).trans
      (Equiv.prodCongr (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm))⟩
  · change Nonempty (((Fin (n+n+1+1) → Fin (m+1)) × DH _ _) ≃
          (((Fin (n+1) → Fin (m+1)) × DH _ _) × ((Fin (n+1) → Fin (m+1)) × DH _ _)))
    infer_instance

def targetEquiv (a : C) : (a ⟶ ⟨false,1⟩) ≃ (A a → Fin 2) := by
  rcases a with ⟨s,n⟩
  cases s <;> exact Equiv.prodPUnit _

lemma forced (a b : C) (hs : a.source = true) (h : Comparison (H b) (K a)) : b = dbl a := by
  classical
  have es := Classical.choice (extract a b h ⟨false,1⟩)
  have ec := Fintype.card_congr ((targetEquiv b).symm.trans (es.trans (Equiv.prodCongr (targetEquiv a) (targetEquiv a))))
  simp [A, ← pow_add] at ec
  have hn := ec
  have et := Classical.choice (extract a b h ⟨true,0⟩)
  rcases a with ⟨s,n⟩
  rcases b with ⟨t,m⟩
  change s = true at hs
  subst s
  cases t
  · change (((Fin (m+1) → Fin 1) × PEmpty) ≃
      (((Fin (n+1) → Fin 1) × DH _ _) × ((Fin (n+1) → Fin 1) × DH _ _))) at et
    exact (et.symm default).2.elim
  · congr 1
    change m + 1 = (n + 1) + (n + 1) at hn
    change m = n + n + 1
    omega

lemma obstruction (F : StrictPseudofunctor C C) (h : ∀ a, Comparison (H (F.obj a)) (K a)) : False := by
  let a : C := ⟨true,0⟩
  let b : C := ⟨true,2⟩
  have ha : F.obj a = dbl a := forced a _ rfl (h a)
  have hb : F.obj b = dbl b := forced b _ rfl (h b)
  let f : a ⟶ b := show Hom a b from (fun _ => 0, (id,0))
  let g : b ⟶ a := show Hom b a from (fun _ => 0, (id,0))
  have r : f ≫ g = 𝟙 a := by
    apply Prod.ext
    · funext i; exact Subsingleton.elim (show Fin 1 from _) _
    · rfl
  have rr : F.map f ≫ F.map g = 𝟙 (F.obj a) := by rw [← F.map_comp, r, F.map_id]
  have impossible (x y : C) (u : x ⟶ y) (v : y ⟶ x) (eq : u ≫ v = 𝟙 x)
      (hx : x = dbl a) (hy : y = dbl b) : False := by
    subst x; subst y
    change Hom (dbl a) (dbl b) at u
    change Hom (dbl b) (dbl a) at v
    have hh := congrArg (fun q : Hom (dbl a) (dbl a) => q.2.1) eq
    have hi : Function.Injective u.2.1 := Function.LeftInverse.injective (fun x => congrFun hh x)
    have hh := Fintype.card_le_of_injective _ hi
    change Fintype.card (Fin 2) ≤ Fintype.card (Fin 1) at hh
    simpa using hh
  exact impossible _ _ _ _ rr ha hb

end OMA.P_mo_208009

open OMA.P_mo_208009

theorem OMA.solution : type_of% @OMA.S_mo_208009.main := by
  refine ⟨C, inferInstance, inferInstance, fun _ _ _ _ => ⟨inferInstance⟩, H, K, ?_, ?_, ?_⟩
  · intro a; exact ⟨⟨fun _ => rfl, fun _ => HEq.rfl⟩, ⟨fun _ => rfl, fun _ => HEq.rfl⟩⟩
  · intro a; exact ⟨dbl a, comparison a (dbl a) (fun x => Classical.choice (rows a x))⟩
  · rintro ⟨F,h⟩; exact obstruction F h
