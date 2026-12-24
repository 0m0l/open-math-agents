import OMAStatements.S_mo_473527
import Mathlib
-- Credit: @pankajarm

namespace OMA.X473527
open OMA.S_mo_473527

theorem castHeq (C : SmallCat) {a b a' b' : C.Obj} (ha : a = a') (hb : b = b')
    (f : C.Hom a b) : HEq (C.castHom ha hb f) f := by
  subst ha; subst hb; rfl

theorem compHeq (C : SmallCat) {a b c a' b' c' : C.Obj} (ha : a = a') (hb : b = b')
    (hc : c = c') {g : C.Hom b c} {g' : C.Hom b' c'} {f : C.Hom a b} {f' : C.Hom a' b'}
    (hg : HEq g g') (hf : HEq f f') : HEq (C.comp g f) (C.comp g' f') := by
  subst ha; subst hb; subst hc; cases hg; cases hf; rfl

theorem mapHeq {C D : SmallCat} (G : SmallFunctor C D) {a b a' b' : C.Obj} (ha : a = a')
    (hb : b = b') {u : C.Hom a b} {u' : C.Hom a' b'} (h : HEq u u') :
    HEq (G.map u) (G.map u') := by
  subst ha; subst hb; cases h; rfl

theorem idHeq (C : SmallCat) {a b : C.Obj} (h : a = b) : HEq (C.id a) (C.id b) := by
  subst h; rfl

theorem strictMod_ext {K : StrictTwoCat} {F G : TwoPresheaf K} {α β : StrictNatTrans F G}
    (m₁ m₂ : StrictMod α β) (h : ∀ A x, m₁.comp A x = m₂.comp A x) : m₁ = m₂ := by
  cases m₁; cases m₂; congr 1; funext A x; exact h A x

theorem laxMod_ext {K : StrictTwoCat} {F G : TwoPresheaf K} {α β : LaxNatTrans F G}
    (m₁ m₂ : LaxMod α β) (h : ∀ A x, m₁.comp A x = m₂.comp A x) : m₁ = m₂ := by
  cases m₁; cases m₂; congr 1; funext A x; exact h A x

theorem colaxMod_ext {K : StrictTwoCat} {F G : TwoPresheaf K} {α β : ColaxNatTrans F G}
    (m₁ m₂ : ColaxMod α β) (h : ∀ A x, m₁.comp A x = m₂.comp A x) : m₁ = m₂ := by
  cases m₁; cases m₂; congr 1; funext A x; exact h A x

theorem strictComp_heq {K : StrictTwoCat} {F G : TwoPresheaf K} {α β : StrictNatTrans F G}
    (m : StrictMod α β) (A : K.Obj) {x x' : (F.obj A).Obj} (h : x = x') :
    HEq (m.comp A x) (m.comp A x') := by subst h; rfl

def strictEquiv {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K) (x y : (F.obj X).Obj) :
    StrictMod (yonStrict X F x) (yonStrict X F y) ≃ (F.obj X).Hom x y where
  toFun m := (F.obj X).castHom (F.map1_id_obj X x) (F.map1_id_obj X y) (m.comp X (K.id1 X))
  invFun u := {
    comp := fun A f => (F.map1 f).map u
    nat := fun A {f f'} θ => (F.map2_nat θ u).symm
    mod_coh := by
      intro A B f g
      apply eq_of_heq
      refine (castHeq _ _ _ _).trans ?_
      have h := F.map1_comp_map g f u
      exact (heq_of_eq h).symm.trans (castHeq _ _ _ _) }
  left_inv m := by
    apply strictMod_ext
    intro A f
    dsimp only
    apply eq_of_heq
    have h := m.mod_coh f (K.id1 X)
    refine (mapHeq (F.map1 f) (F.map1_id_obj X x).symm (F.map1_id_obj X y).symm
      (castHeq _ _ _ _)).trans ?_
    refine ((castHeq _ _ _ _).symm.trans (heq_of_eq h)).trans ?_
    exact strictComp_heq m A (K.id1_comp1 f)
  right_inv u := F.map1_id_map X u

theorem laxComp_heq {K : StrictTwoCat} {F G : TwoPresheaf K} {α β : LaxNatTrans F G}
    (m : LaxMod α β) (A : K.Obj) {x x' : (F.obj A).Obj} (h : x = x') :
    HEq (m.comp A x) (m.comp A x') := by subst h; rfl

theorem colaxComp_heq {K : StrictTwoCat} {F G : TwoPresheaf K} {α β : ColaxNatTrans F G}
    (m : ColaxMod α β) (A : K.Obj) {x x' : (F.obj A).Obj} (h : x = x') :
    HEq (m.comp A x) (m.comp A x') := by subst h; rfl

theorem laxNat_heq {K : StrictTwoCat} {F G : TwoPresheaf K} (α : LaxNatTrans F G)
    {A B : K.Obj} (f : (K.HomCat A B).Obj) {x x' : (F.obj B).Obj} (h : x = x') :
    HEq (α.nat f x) (α.nat f x') := by subst h; rfl

theorem colaxNat_heq {K : StrictTwoCat} {F G : TwoPresheaf K} (α : ColaxNatTrans F G)
    {A B : K.Obj} (f : (K.HomCat A B).Obj) {x x' : (F.obj B).Obj} (h : x = x') :
    HEq (α.nat f x) (α.nat f x') := by subst h; rfl

def laxOf {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K) (x : (F.obj X).Obj)
    (α : LaxNatTrans (yonedaObj K X) F) (u : (F.obj X).Hom x ((α.comp X).obj (K.id1 X))) :
    LaxMod (yonLax X F x) α where
  comp A f := (F.obj A).castHom rfl (congrArg (α.comp A).obj (K.id1_comp1 f))
    ((F.obj A).comp (α.nat f (K.id1 X)) ((F.map1 f).map u))
  nat := by
    intro A f f' θ
    apply eq_of_heq
    refine (compHeq (F.obj A) rfl rfl (congrArg (α.comp A).obj (K.id1_comp1 f')).symm
      (castHeq _ _ _ _) HEq.rfl).trans ?_
    refine HEq.trans (heq_of_eq ?_) (compHeq (F.obj A) rfl
      (congrArg (α.comp A).obj (K.id1_comp1 f)) (congrArg (α.comp A).obj (K.id1_comp1 f'))
      (mapHeq (α.comp A) (K.id1_comp1 f) (K.id1_comp1 f')
        ((castHeq _ _ _ _).symm.trans (heq_of_eq (K.whiskerLeft_id1 θ))))
      (castHeq _ _ _ _).symm)
    show (F.obj A).comp ((F.obj A).comp (α.nat f' (K.id1 X)) ((F.map1 f').map u))
        (F.map2 θ x) = (F.obj A).comp ((α.comp A).map (K.whiskerLeft (K.id1 X) θ))
        ((F.obj A).comp (α.nat f (K.id1 X)) ((F.map1 f).map u))
    rw [(F.obj A).assoc, ← F.map2_nat θ u, ← (F.obj A).assoc, ← (F.obj A).assoc]
    congr 1
    exact (α.nat_map2 θ (K.id1 X)).symm
  mod_coh := by
    intro A B f g
    apply eq_of_heq
    refine ((compHeq (F.obj A) (F.map1_comp_obj g f x).symm rfl
      (congrArg (α.comp A).obj (K.id1_comp1 (K.comp1 g f))).symm
      (castHeq _ _ _ _) ((castHeq _ rfl _ _).trans
        (idHeq _ (F.map1_comp_obj g f x).symm))).trans (heq_of_eq ((F.obj A).comp_id _))).trans ?_
    refine HEq.symm ?_
    refine (compHeq (F.obj A) rfl
      (congrArg (F.map1 f).obj (congrArg (α.comp B).obj (K.id1_comp1 g))).symm
      (congrArg (fun g' => (α.comp A).obj (K.comp1 g' f)) (K.id1_comp1 g)).symm
      (laxNat_heq α f (K.id1_comp1 g).symm)
      (mapHeq (F.map1 f) rfl (congrArg (α.comp B).obj (K.id1_comp1 g)).symm
        (castHeq _ _ _ _))).trans ?_
    erw [(F.map1 f).map_comp, ← (F.obj A).assoc]
    exact compHeq (F.obj A) (F.map1_comp_obj g f x).symm
      (F.map1_comp_obj g f ((α.comp X).obj (K.id1 X))).symm
      (congrArg (α.comp A).obj ((yonedaObj K X).map1_comp_obj g f (K.id1 X))).symm
      ((heq_of_eq (α.nat_comp g f (K.id1 X))).symm.trans (castHeq _ _ _ _))
      ((heq_of_eq (F.map1_comp_map g f u)).symm.trans (castHeq _ _ _ _))

def laxEquiv {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K) (x : (F.obj X).Obj)
    (α : LaxNatTrans (yonedaObj K X) F) :
    LaxMod (yonLax X F x) α ≃ (F.obj X).Hom x ((α.comp X).obj (K.id1 X)) where
  toFun m := (F.obj X).castHom (F.map1_id_obj X x) rfl (m.comp X (K.id1 X))
  invFun u := laxOf X F x α u
  left_inv m := by
    apply laxMod_ext
    intro A f
    dsimp only [laxOf]
    apply eq_of_heq
    refine (castHeq _ _ _ _).trans ?_
    refine (compHeq (F.obj A) (congrArg (F.map1 f).obj (F.map1_id_obj X x)).symm rfl rfl
      HEq.rfl (mapHeq (F.map1 f) (F.map1_id_obj X x).symm rfl (castHeq _ _ _ _))).trans ?_
    refine (heq_of_eq (m.mod_coh f (K.id1 X)).symm).trans ?_
    refine ((compHeq (F.obj A) (F.map1_comp_obj (K.id1 X) f x).symm rfl rfl HEq.rfl
      ((castHeq _ rfl _ _).trans (idHeq _ (F.map1_comp_obj (K.id1 X) f x).symm))).trans
      (heq_of_eq ((F.obj A).comp_id _))).trans ?_
    exact laxComp_heq m A (K.id1_comp1 f)
  right_inv u := by
    dsimp only [laxOf]
    apply eq_of_heq
    refine (castHeq _ _ _ _).trans ?_
    refine (castHeq _ _ _ _).trans ?_
    refine (compHeq (F.obj X) (F.map1_id_obj X x) (F.map1_id_obj X _)
      (congrArg (α.comp X).obj (K.id1_comp1 (K.id1 X)))
      ((castHeq _ _ _ _).symm.trans (heq_of_eq (α.nat_id X (K.id1 X))))
      ((castHeq _ _ _ _).symm.trans (heq_of_eq (F.map1_id_map X u)))).trans ?_
    exact heq_of_eq ((F.obj X).id_comp u)

def colaxOf {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K) (x : (F.obj X).Obj)
    (α : ColaxNatTrans (yonedaObj K X) F) (u : (F.obj X).Hom ((α.comp X).obj (K.id1 X)) x) :
    ColaxMod α (yonColax X F x) where
  comp A f := (F.obj A).castHom (congrArg (α.comp A).obj (K.id1_comp1 f)) rfl
    ((F.obj A).comp ((F.map1 f).map u) (α.nat f (K.id1 X)))
  nat := by
    intro A f f' θ
    apply eq_of_heq
    refine (compHeq (F.obj A) (congrArg (α.comp A).obj (K.id1_comp1 f)).symm
      (congrArg (α.comp A).obj (K.id1_comp1 f')).symm rfl
      (castHeq _ _ _ _) (mapHeq (α.comp A) (K.id1_comp1 f).symm (K.id1_comp1 f').symm
        ((heq_of_eq (K.whiskerLeft_id1 θ)).symm.trans (castHeq _ _ _ _)))).trans ?_
    refine HEq.trans (heq_of_eq ?_) (compHeq (F.obj A)
      (congrArg (α.comp A).obj (K.id1_comp1 f)).symm rfl rfl HEq.rfl (castHeq _ _ _ _)).symm
    show (F.obj A).comp ((F.obj A).comp ((F.map1 f').map u) (α.nat f' (K.id1 X)))
        ((α.comp A).map (K.whiskerLeft (K.id1 X) θ)) = (F.obj A).comp (F.map2 θ x)
        ((F.obj A).comp ((F.map1 f).map u) (α.nat f (K.id1 X)))
    rw [(F.obj A).assoc]
    erw [← α.nat_map2 θ (K.id1 X)]
    rw [← (F.obj A).assoc, ← (F.obj A).assoc]
    congr 1
    exact (F.map2_nat θ u).symm
  mod_coh := by
    intro A B f g
    apply eq_of_heq
    refine HEq.trans ?_ (((compHeq (F.obj A)
      (congrArg (α.comp A).obj (K.id1_comp1 (K.comp1 g f))).symm rfl
      (F.map1_comp_obj g f x).symm
      ((castHeq _ _ rfl _).trans (idHeq _ (F.map1_comp_obj g f x).symm))
      (castHeq _ _ _ _)).trans (heq_of_eq ((F.obj A).id_comp _))).symm)
    refine (compHeq (F.obj A)
      (congrArg (fun g' => (α.comp A).obj (K.comp1 g' f)) (K.id1_comp1 g)).symm
      (congrArg (F.map1 f).obj (congrArg (α.comp B).obj (K.id1_comp1 g))).symm rfl
      (mapHeq (F.map1 f) (congrArg (α.comp B).obj (K.id1_comp1 g)).symm rfl
        (castHeq _ _ _ _))
      (colaxNat_heq α f (K.id1_comp1 g).symm)).trans ?_
    erw [(F.map1 f).map_comp, (F.obj A).assoc]
    exact compHeq (F.obj A)
      (congrArg (α.comp A).obj ((yonedaObj K X).map1_comp_obj g f (K.id1 X))).symm
      (F.map1_comp_obj g f ((α.comp X).obj (K.id1 X))).symm
      (F.map1_comp_obj g f x).symm
      ((heq_of_eq (F.map1_comp_map g f u)).symm.trans (castHeq _ _ _ _))
      ((heq_of_eq (α.nat_comp g f (K.id1 X))).symm.trans (castHeq _ _ _ _))

def colaxEquiv {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K)
    (α : ColaxNatTrans (yonedaObj K X) F) (x : (F.obj X).Obj) :
    ColaxMod α (yonColax X F x) ≃ (F.obj X).Hom ((α.comp X).obj (K.id1 X)) x where
  toFun m := (F.obj X).castHom rfl (F.map1_id_obj X x) (m.comp X (K.id1 X))
  invFun u := colaxOf X F x α u
  left_inv m := by
    apply colaxMod_ext
    intro A f
    dsimp only [colaxOf]
    apply eq_of_heq
    refine (castHeq _ _ _ _).trans ?_
    refine (compHeq (F.obj A) rfl rfl (congrArg (F.map1 f).obj (F.map1_id_obj X x)).symm
      (mapHeq (F.map1 f) rfl (F.map1_id_obj X x).symm (castHeq _ _ _ _)) HEq.rfl).trans ?_
    refine (heq_of_eq (m.mod_coh f (K.id1 X))).trans ?_
    refine ((compHeq (F.obj A) rfl rfl (F.map1_comp_obj (K.id1 X) f x).symm
      ((castHeq _ _ rfl _).trans (idHeq _ (F.map1_comp_obj (K.id1 X) f x).symm)) HEq.rfl).trans
      (heq_of_eq ((F.obj A).id_comp _))).trans ?_
    exact colaxComp_heq m A (K.id1_comp1 f)
  right_inv u := by
    dsimp only [colaxOf]
    apply eq_of_heq
    refine (castHeq _ _ _ _).trans ?_
    refine (castHeq _ _ _ _).trans ?_
    refine (compHeq (F.obj X) (congrArg (α.comp X).obj (K.id1_comp1 (K.id1 X)))
      (F.map1_id_obj X _) (F.map1_id_obj X x)
      ((castHeq _ _ _ _).symm.trans (heq_of_eq (F.map1_id_map X u)))
      ((castHeq _ _ _ _).symm.trans (heq_of_eq (α.nat_id X (K.id1 X))))).trans ?_
    exact heq_of_eq ((F.obj X).comp_id u)

theorem isoConj (C : SmallCat) {a b c d : C.Obj} (n : C.Hom a b) (i : C.Hom b a)
    (n' : C.Hom c d) (i' : C.Hom d c) (m : C.Hom a c) (w : C.Hom b d)
    (h1 : C.comp n i = C.id b) (h2 : C.comp i' n' = C.id c)
    (h : C.comp w n = C.comp n' m) : C.comp i' w = C.comp m i := by
  calc C.comp i' w = C.comp (C.comp i' w) (C.comp n i) := by rw [h1, C.comp_id]
    _ = C.comp i' (C.comp (C.comp w n) i) := by simp only [C.assoc]
    _ = C.comp (C.comp i' n') (C.comp m i) := by rw [h]; simp only [C.assoc]
    _ = C.comp m i := by rw [h2, C.id_comp]

theorem monoCancel (C : SmallCat) {a b c : C.Obj} (N : C.Hom b c) (I : C.Hom c b)
    (hI : C.comp I N = C.id b) (X Y : C.Hom a b) (h : C.comp N X = C.comp N Y) : X = Y := by
  calc X = C.comp (C.comp I N) X := by rw [hI, C.id_comp]
    _ = C.comp I (C.comp N X) := C.assoc _ _ _
    _ = C.comp I (C.comp N Y) := by rw [h]
    _ = C.comp (C.comp I N) Y := (C.assoc _ _ _).symm
    _ = Y := by rw [hI, C.id_comp]

def pseudoInv {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K)
    (α : PseudoNatTrans (yonedaObj K X) F) :
    LaxMod α.toLaxNatTrans (yonPseudo X F ((α.comp X).obj (K.id1 X))).toLaxNatTrans where
  comp A f := (F.obj A).castHom (congrArg (α.comp A).obj (K.id1_comp1 f)) rfl
    (α.natInv f (K.id1 X))
  nat := by
    intro A f f' θ
    apply eq_of_heq
    refine (compHeq (F.obj A) (congrArg (α.comp A).obj (K.id1_comp1 f)).symm
      (congrArg (α.comp A).obj (K.id1_comp1 f')).symm rfl
      (castHeq _ _ _ _) (mapHeq (α.comp A) (K.id1_comp1 f).symm (K.id1_comp1 f').symm
        ((heq_of_eq (K.whiskerLeft_id1 θ)).symm.trans (castHeq _ _ _ _)))).trans ?_
    refine HEq.trans (heq_of_eq ?_) (compHeq (F.obj A)
      (congrArg (α.comp A).obj (K.id1_comp1 f)).symm rfl rfl HEq.rfl (castHeq _ _ _ _)).symm
    exact isoConj (F.obj A) _ _ _ _ _ _ (α.nat_inv_right f (K.id1 X))
      (α.nat_inv_left f' (K.id1 X)) (α.nat_map2 θ (K.id1 X))
  mod_coh := by
    intro A B f g
    refine monoCancel (F.obj A) (α.nat (K.comp1 g f) (K.id1 X))
      (α.natInv (K.comp1 g f) (K.id1 X)) (α.nat_inv_left _ _) _ _ ?_
    apply eq_of_heq
    refine HEq.trans (b := α.nat f g) ?_ ?_
    · refine (heq_of_eq ((F.obj A).assoc _ _ _).symm).trans ?_
      refine ((compHeq (F.obj A) rfl rfl
        (congrArg (α.comp A).obj (K.id1_comp1 (K.comp1 g f)))
        (((compHeq (F.obj A) (congrArg (α.comp A).obj (K.id1_comp1 (K.comp1 g f))).symm rfl rfl
          HEq.rfl (castHeq _ _ _ _)).trans (heq_of_eq (α.nat_inv_right _ _))).trans
          (idHeq _ (congrArg (α.comp A).obj (K.id1_comp1 (K.comp1 g f)))))
        HEq.rfl).trans (heq_of_eq ((F.obj A).id_comp _)))
    · refine HEq.symm ?_
      refine (heq_of_eq ((F.obj A).assoc _ _ _).symm).trans ?_
      refine (compHeq (F.obj A) (congrArg (F.map1 f).obj
          (congrArg (α.comp B).obj (K.id1_comp1 g))).symm rfl
        (congrArg (α.comp A).obj ((yonedaObj K X).map1_comp_obj g f (K.id1 X)))
        (((compHeq (F.obj A) (F.map1_comp_obj g f _).symm rfl rfl HEq.rfl
          ((castHeq _ rfl _ _).trans (idHeq _ (F.map1_comp_obj g f _).symm))).trans
          (heq_of_eq ((F.obj A).comp_id _))).trans
          ((castHeq _ _ _ _).symm.trans (heq_of_eq (α.nat_comp g f (K.id1 X)))))
        (mapHeq (F.map1 f) (congrArg (α.comp B).obj (K.id1_comp1 g)).symm rfl
          (castHeq _ _ _ _))).trans ?_
      rw [(F.obj A).assoc, ← (F.map1 f).map_comp, α.nat_inv_right, (F.map1 f).map_id,
        (F.obj A).comp_id]
      exact laxNat_heq α.toLaxNatTrans f (K.id1_comp1 g)

def pseudoIso {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K)
    (α : PseudoNatTrans (yonedaObj K X) F) :
    PseudoModIso (yonPseudo X F ((α.comp X).obj (K.id1 X))) α where
  toMod := laxOf X F ((α.comp X).obj (K.id1 X)) α.toLaxNatTrans ((F.obj X).id _)
  invMod := pseudoInv X F α
  left_inv := by
    intro A f
    dsimp only [laxOf, pseudoInv]
    apply eq_of_heq
    refine (compHeq (F.obj A) rfl (congrArg (α.comp A).obj (K.id1_comp1 f)).symm rfl
      (castHeq _ _ _ _) (castHeq _ _ _ _)).trans ?_
    erw [(F.map1 f).map_id, (F.obj A).comp_id, α.nat_inv_left]
    rfl
  right_inv := by
    intro A f
    dsimp only [laxOf, pseudoInv]
    apply eq_of_heq
    refine (compHeq (F.obj A) (congrArg (α.comp A).obj (K.id1_comp1 f)).symm rfl
      (congrArg (α.comp A).obj (K.id1_comp1 f)).symm
      (castHeq _ _ _ _) (castHeq _ _ _ _)).trans ?_
    erw [(F.map1 f).map_id, (F.obj A).comp_id, α.nat_inv_right]
    exact idHeq _ (congrArg (α.comp A).obj (K.id1_comp1 f))

theorem wsub {A B : Bool} {f g : W1 A B} (u v : W2 f g) : u = v := by
  cases A <;> cases B
  · rfl
  · cases f <;> cases g
    · rfl
    · rfl
    · exact Empty.elim u
    · rfl
  · exact Empty.elim f
  · rfl

abbrev yT : TwoPresheaf walkingTwoCell := yonedaObj walkingTwoCell true

def constFun (b : Bool) : SmallFunctor (yT.obj false) (yT.obj false) where
  obj := fun _ => b
  map := fun _ => w2Id (A := false) (B := true) b
  map_id := fun _ => wsub _ _
  map_comp := fun _ _ => wsub _ _

def idFun (A : Bool) : SmallFunctor (yT.obj A) (yT.obj A) where
  obj := fun x => x
  map := fun u => u
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def compB (b : Bool) : (A : Bool) → SmallFunctor (yT.obj A) (yT.obj A)
  | false => constFun b
  | true => idFun true

def laxBad : LaxNatTrans yT yT where
  comp := compB true
  nat := by
    intro A B f x
    cases A <;> cases B
    · exact ()
    · cases f <;> exact ()
    · exact Empty.elim f
    · exact ()
  nat_nat := by intros; exact wsub _ _
  nat_map2 := by intros; exact wsub _ _
  nat_id := by intros; exact wsub _ _
  nat_comp := by intros; exact wsub _ _

def colaxBad : ColaxNatTrans yT yT where
  comp := compB false
  nat := by
    intro A B f x
    cases A <;> cases B
    · exact ()
    · cases f <;> exact ()
    · exact Empty.elim f
    · exact ()
  nat_nat := by intros; exact wsub _ _
  nat_map2 := by intros; exact wsub _ _
  nat_id := by intros; exact wsub _ _
  nat_comp := by intros; exact wsub _ _

def walkIso (α : PseudoNatTrans yT yT) :
    PseudoModIso (strictToPseudo (idStrictNat yT)) α where
  toMod := {
    comp := fun A x => by
      cases A
      · exact (pseudoIso true yT α).toMod.comp false x
      · cases x; exact (pseudoIso (K := walkingTwoCell) true yT α).toMod.comp true (() : W1 true true)
    nat := by intros; exact wsub _ _
    mod_coh := by intros; exact wsub _ _ }
  invMod := {
    comp := fun A x => by
      cases A
      · exact (pseudoIso true yT α).invMod.comp false x
      · cases x; exact (pseudoIso (K := walkingTwoCell) true yT α).invMod.comp true (() : W1 true true)
    nat := by intros; exact wsub _ _
    mod_coh := by intros; exact wsub _ _ }
  left_inv := by intros; exact wsub _ _
  right_inv := by intros; exact wsub _ _

theorem part5 :
    ((∃ (f g : (walkingTwoCell.HomCat false true).Obj),
        f ≠ g ∧ Nonempty ((walkingTwoCell.HomCat false true).Hom f g) ∧
        IsEmpty ((walkingTwoCell.HomCat false true).Hom g f)) ∧
     (∀ (α : PseudoNatTrans (yonedaObj walkingTwoCell true) (yonedaObj walkingTwoCell true)),
        Nonempty (PseudoModIso (strictToPseudo (idStrictNat (yonedaObj walkingTwoCell true))) α)) ∧
     (∃ (α : LaxNatTrans (yonedaObj walkingTwoCell true) (yonedaObj walkingTwoCell true)),
        IsEmpty (LaxMod α (strictToLax (idStrictNat (yonedaObj walkingTwoCell true))))) ∧
     (∃ (β : ColaxNatTrans (yonedaObj walkingTwoCell true) (yonedaObj walkingTwoCell true)),
        IsEmpty (ColaxMod (strictToColax (idStrictNat (yonedaObj walkingTwoCell true))) β))) := by
  refine ⟨⟨false, true, Bool.false_ne_true, ⟨()⟩, ⟨fun e => Empty.elim e⟩⟩,
    fun α => ⟨walkIso α⟩, ⟨laxBad, ⟨fun m => Empty.elim (m.comp false false)⟩⟩,
    ⟨colaxBad, ⟨fun m => Empty.elim (m.comp false true)⟩⟩⟩

end OMA.X473527

theorem OMA.solution : type_of% @OMA.S_mo_473527.main := by
  refine ⟨fun K X F => ⟨fun x => rfl, fun α A f => ?_,
    fun x y => ⟨OMA.X473527.strictEquiv X F x y⟩⟩,
    fun K X F α => ⟨OMA.X473527.pseudoIso X F α⟩,
    fun K X F x α => ⟨OMA.X473527.laxEquiv X F x α⟩,
    fun K X F α x => ⟨OMA.X473527.colaxEquiv X F α x⟩, OMA.X473527.part5⟩
  exact (α.nat_obj f (K.id1 X)).trans (congrArg (α.comp A).obj (K.id1_comp1 f))
