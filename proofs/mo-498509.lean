import OMAStatements.S_mo_498509
import Mathlib.Tactic

-- Problem: mo-498509
-- Upstream: https://mathoverflow.net/questions/498509
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_498509

namespace OMA.P_mo_498509

def vcomp {C D : Cat} {F G H : Functor C D} (b : NatTrans G H) (a : NatTrans F G) :
    NatTrans F H where
  app X := D.comp (b.app X) (a.app X)
  naturality f := by rw [← D.comp_assoc, b.naturality, D.comp_assoc, a.naturality, ← D.comp_assoc]

def post {C D E : Cat} (H : Functor D E) {F G : Functor C D} (a : NatTrans F G) :
    NatTrans (compFunctor H F) (compFunctor H G) where
  app X := H.map (a.app X)
  naturality f := by simpa only [compFunctor, H.map_comp] using congrArg H.map (a.naturality f)

def pre {C D E : Cat} {F G : Functor D E} (a : NatTrans F G) (H : Functor C D) :
    NatTrans (compFunctor F H) (compFunctor G H) where
  app X := a.app (H.obj X)
  naturality f := a.naturality (H.map f)

def up {C D : Cat} {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
    {X : C.Obj} {Y : D.Obj} (f : D.Hom (L.obj X) Y) : C.Hom X (R.obj Y) :=
  C.comp (R.map f) (a.unit.app X)

theorem up_pre {C D : Cat} {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
    {X Z : C.Obj} {Y : D.Obj} (f : D.Hom (L.obj X) Y) (g : C.Hom Z X) :
    up a (D.comp f (L.map g)) = C.comp (up a f) g := by
  erw [up, up, R.map_comp, C.comp_assoc, C.comp_assoc, a.unit.naturality]
  rfl

theorem up_post {C D : Cat} {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
    {X : C.Obj} {Y Z : D.Obj} (g : D.Hom Y Z) (f : D.Hom (L.obj X) Y) :
    up a (D.comp g f) = C.comp (R.map g) (up a f) := by
  erw [up, up, R.map_comp, C.comp_assoc]

def down {C D : Cat} {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
    {X : C.Obj} {Y : D.Obj} (f : C.Hom X (R.obj Y)) : D.Hom (L.obj X) Y :=
  D.comp (a.counit.app Y) (L.map f)

theorem down_up {C D : Cat} {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
    {X : C.Obj} {Y : D.Obj} (f : D.Hom (L.obj X) Y) : down a (up a f) = f := by
  have h := a.counit.naturality f
  dsimp only [compFunctor, idFunctor] at h
  erw [down, up, L.map_comp, ← D.comp_assoc, ← h, D.comp_assoc, a.left_triangle, D.comp_id]

theorem up_down {C D : Cat} {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
    {X : C.Obj} {Y : D.Obj} (f : C.Hom X (R.obj Y)) : up a (down a f) = f := by
  erw [down, up_pre, up, a.right_triangle, C.id_comp]

def joinAdj {C D E : Cat} {L : Functor C D} {R : Functor D C}
    {M : Functor D E} {S : Functor E D} (a : Adjunction L R) (b : Adjunction M S) :
    Adjunction (compFunctor M L) (compFunctor R S) where
  unit := vcomp (post R (pre b.unit L)) a.unit
  counit := vcomp b.counit (post M (pre a.counit S))
  left_triangle X := by
    have h := a.counit.naturality (b.unit.app (L.obj X))
    dsimp only [vcomp, post, pre, compFunctor, idFunctor] at h ⊢
    erw [L.map_comp, E.comp_assoc, ← M.map_comp, ← D.comp_assoc, ← h,
      D.comp_assoc, a.left_triangle, D.comp_id, b.left_triangle]
  right_triangle Y := by
    have h := b.unit.naturality (a.counit.app (S.obj Y))
    dsimp only [vcomp, post, pre, compFunctor, idFunctor] at h ⊢
    erw [S.map_comp, ← C.comp_assoc, ← R.map_comp, D.comp_assoc,
      h, ← D.comp_assoc, b.right_triangle, D.id_comp, a.right_triangle]

def ks {A B C D : Cat} {L : Functor B A} {R : Functor A B} (a : Adjunction L R)
    {M : Functor D C} {S : Functor C D} (b : Adjunction M S)
    {U : Functor A C} {V : Functor B D}
    (t : NatTrans (compFunctor M V) (compFunctor U L)) :
    NatTrans (compFunctor V R) (compFunctor S U) :=
  vcomp (post S (post U a.counit)) (vcomp (post S (pre t R)) (pre b.unit (compFunctor V R)))

theorem ks_up {A B C D : Cat} {L : Functor B A} {R : Functor A B} (a : Adjunction L R)
    {M : Functor D C} {S : Functor C D} (b : Adjunction M S)
    {U : Functor A C} {V : Functor B D}
    (t : NatTrans (compFunctor M V) (compFunctor U L)) (X : A.Obj) :
    ksMorphismApp a b t X = up b (C.comp (U.map (a.counit.app X)) (t.app (R.obj X))) := by
  erw [up_post]
  rfl

def mate {C D : Cat} {L M : Functor C D} {R S : Functor D C}
    (a : Adjunction L R) (b : Adjunction M S) (t : NatTrans L M) : NatTrans S R :=
  vcomp (post R (vcomp b.counit (pre t S))) (pre a.unit S)

theorem mate_id {C D : Cat} {L M : Functor C D} {R S : Functor D C}
    (a : Adjunction L R) (b : Adjunction M S) (t : NatTrans L M) (s : NatTrans M L)
    (h : ∀ X, D.comp (s.app X) (t.app X) = D.id (L.obj X)) (Y : D.Obj) :
    C.comp ((mate a b t).app Y) ((mate b a s).app Y) = C.id (R.obj Y) := by
  change C.comp (up a (D.comp (b.counit.app Y) (t.app (S.obj Y)))) ((mate b a s).app Y) = _
  erw [← up_pre, D.comp_assoc, ← t.naturality, ← D.comp_assoc,
    show D.comp (b.counit.app Y) (M.map ((mate b a s).app Y)) = _ from down_up b _,
    D.comp_assoc, h, D.comp_id]
  exact a.right_triangle Y

end OMA.P_mo_498509

open OMA.P_mo_498509

theorem OMA.solution : type_of% @OMA.S_mo_498509.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C D L R a M S b U V t
    refine ⟨ks a b t, fun _ => rfl, fun X => ?_, fun n hn X => ?_⟩
    · exact (congrArg (down b) (ks_up a b t X)).trans (down_up b _)
    · exact ((up_down b (n.app X)).symm.trans (congrArg (up b) (hn X))).trans (ks_up a b t X).symm
  · let e : NatTrans (idFunctor AbCat) (compFunctor iUpper iShriek) :=
      ⟨fun X => ⟨fun x => ⟨x, rfl⟩, fun _ _ => rfl, rfl⟩, fun _ => rfl⟩
    let c : NatTrans (compFunctor iShriek iUpper) (idFunctor SierpCat) :=
      ⟨fun F => ⟨⟨Subtype.val, fun _ _ => rfl, rfl⟩,
        ⟨fun _ => F.stalkO.zero, fun _ _ => (F.stalkO.zero_add _).symm, rfl⟩,
        fun x => x.2⟩, fun f => by
          dsimp [compFunctor, SierpCat, AbCat, iShriek, iUpper]
          congr 2
          funext
          exact f.mapO.map_zero⟩
    let d : NatTrans (idFunctor AbCat) (idFunctor AbCat) := ⟨AbCat.id, fun _ => rfl⟩
    refine ⟨⟨e, c, fun _ => rfl, fun _ => rfl⟩, ⟨d, d, fun _ => rfl, fun _ => rfl⟩,
      ⟨d, d, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl, fun ⟨p, hp⟩ => ?_⟩
    exact Int.one_ne_zero ((congrArg (fun q : AbHom intAbGrp intAbGrp => q.toFun (1 : Int)) hp).symm.trans
      (p.toFun (1 : Int)).2)
  · intro A B C D L R a M S b P U c Q V d i
    refine ⟨vcomp (post U (post L d.counit)) (vcomp (post U (pre i.hom V)) (pre c.unit (compFunctor M V))), ⟨mate (joinAdj b c) (joinAdj d a) i.hom,
      mate (joinAdj d a) (joinAdj b c) i.inv,
      mate_id _ _ _ _ i.hom_inv, mate_id _ _ _ _ i.inv_hom⟩, fun _ => rfl, ?_, ?_⟩
    all_goals
      intro X
      simp only [joinAdj, mate, ksMorphismApp, canonicalRightMateApp, vcomp, post, pre,
        compFunctor]
      repeat first | erw [U.map_comp] | erw [S.map_comp] | erw [D.comp_assoc]
      rfl
  · intro A B E C D F L R a N T h M S b O W k U V J f g
    refine ⟨joinAdj h a, joinAdj k b, vcomp (pre f N) (post M g), fun _ => rfl, fun X => ?_⟩
    have H : ∀ {P Q} (x : C.Hom (M.obj (O.obj P)) Q), up (joinAdj k b) x = up k (up b x) := fun x => by
      erw [up, up, up, W.map_comp, F.comp_assoc]
      rfl
    erw [ks_up, ks_up, ks_up, H, ← up_post, ← up_pre]
    congr 2
    dsimp only [joinAdj, vcomp, post, pre, compFunctor]
    erw [U.map_comp, M.map_comp, C.comp_assoc, C.comp_assoc, ← C.comp_assoc (U.map (L.map _)),
      f.naturality, C.comp_assoc]
    rfl
