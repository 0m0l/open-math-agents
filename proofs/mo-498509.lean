import OMAStatements.S_mo_498509
import Mathlib.Tactic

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

def down {C D : Cat} {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
    {X : C.Obj} {Y : D.Obj} (f : C.Hom X (R.obj Y)) : D.Hom (L.obj X) Y :=
  D.comp (a.counit.app Y) (L.map f)

@[simp] theorem down_up {C D : Cat} {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
    {X : C.Obj} {Y : D.Obj} (f : D.Hom (L.obj X) Y) : down a (up a f) = f := by
  have h := a.counit.naturality f
  dsimp only [compFunctor, idFunctor] at h
  erw [down, up, L.map_comp, ← D.comp_assoc, ← h, D.comp_assoc, a.left_triangle, D.comp_id]
  all_goals rfl

@[simp] theorem up_down {C D : Cat} {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
    {X : C.Obj} {Y : D.Obj} (f : C.Hom X (R.obj Y)) : up a (down a f) = f := by
  have h := a.unit.naturality f
  dsimp only [compFunctor, idFunctor] at h
  erw [up, down, R.map_comp, C.comp_assoc, h, ← C.comp_assoc, a.right_triangle, C.id_comp]
  all_goals rfl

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
    all_goals rfl
  right_triangle Y := by
    have h := b.unit.naturality (a.counit.app (S.obj Y))
    dsimp only [vcomp, post, pre, compFunctor, idFunctor] at h ⊢
    erw [S.map_comp, ← C.comp_assoc, ← R.map_comp, D.comp_assoc,
      h, ← D.comp_assoc, b.right_triangle, D.id_comp, a.right_triangle]
    all_goals rfl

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
  dsimp only [ksMorphismApp, up]
  erw [S.map_comp, D.comp_assoc]
  all_goals rfl

def mate {C D : Cat} {L M : Functor C D} {R S : Functor D C}
    (a : Adjunction L R) (b : Adjunction M S) (t : NatTrans L M) : NatTrans S R :=
  vcomp (post R (vcomp b.counit (pre t S))) (pre a.unit S)

theorem mate_id {C D : Cat} {L M : Functor C D} {R S : Functor D C}
    (a : Adjunction L R) (b : Adjunction M S) (t : NatTrans L M) (s : NatTrans M L)
    (h : ∀ X, D.comp (s.app X) (t.app X) = D.id (L.obj X)) (Y : D.Obj) :
    C.comp ((mate a b t).app Y) ((mate b a s).app Y) = C.id (R.obj Y) := by
  have ht : ∀ X, down a ((mate a b t).app X) = D.comp (b.counit.app X) (t.app (S.obj X)) :=
    fun _ => down_up a _
  have hs : ∀ X, down b ((mate b a s).app X) = D.comp (a.counit.app X) (s.app (R.obj X)) :=
    fun _ => down_up b _
  have hn := t.naturality ((mate b a s).app Y)
  apply Function.LeftInverse.injective (fun f => up_down a (X := R.obj Y) (Y := Y) f)
  simp only [down] at ht hs ⊢
  erw [L.map_comp, ← D.comp_assoc, ht, D.comp_assoc, ← hn, ← D.comp_assoc, hs,
    D.comp_assoc, h, D.comp_id, L.map_id, D.comp_id]
  all_goals rfl

end OMA.P_mo_498509

open OMA.P_mo_498509

theorem OMA.solution : type_of% @OMA.S_mo_498509.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C D L R a M S b U V t
    refine ⟨ks a b t, fun _ => rfl, ?_, ?_⟩
    · intro X
      change down b (ksMorphismApp a b t X) = _
      erw [ks_up, down_up]
      all_goals rfl
    · intro n hn X
      have hh : down b (n.app X) = _ := hn X
      erw [← up_down b (n.app X), hh]
      exact (ks_up a b t X).symm
  · let e : NatTrans (idFunctor AbCat) (compFunctor iUpper iShriek) :=
      ⟨fun X => ⟨fun x => ⟨x, rfl⟩, fun _ _ => rfl, rfl⟩, fun _ => rfl⟩
    let c : NatTrans (compFunctor iShriek iUpper) (idFunctor SierpCat) :=
      ⟨fun F => ⟨⟨Subtype.val, fun _ _ => rfl, rfl⟩,
        ⟨fun _ => F.stalkO.zero, fun _ _ => (F.stalkO.zero_add _).symm, rfl⟩,
        fun x => x.2⟩, fun f => by
          dsimp [compFunctor, idFunctor, SierpCat, AbCat, iShriek, iUpper]
          congr 1
          congr 1
          funext x
          exact f.mapO.map_zero⟩
    let d : NatTrans (idFunctor AbCat) (idFunctor AbCat) := ⟨AbCat.id, fun _ => rfl⟩
    refine ⟨⟨e, c, fun _ => rfl, fun _ => rfl⟩, ⟨d, d, fun _ => rfl, fun _ => rfl⟩,
      ⟨d, d, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl, ?_⟩
    rintro ⟨p, hp⟩
    have h := congrArg (fun q : AbHom intAbGrp intAbGrp => q.toFun (1 : Int)) hp
    exact Int.one_ne_zero (h.symm.trans (p.toFun (1 : Int)).2)
  · intro A B C D L R a M S b P U c Q V d i
    let t := vcomp (post U (post L d.counit)) (vcomp (post U (pre i.hom V)) (pre c.unit (compFunctor M V)))
    let m := mate (joinAdj b c) (joinAdj d a) i.hom
    refine ⟨t, ⟨m, mate (joinAdj d a) (joinAdj b c) i.inv,
      mate_id _ _ _ _ i.hom_inv, mate_id _ _ _ _ i.inv_hom⟩, fun _ => rfl, ?_, ?_⟩
    all_goals
      intro X
      simp only [m, t, mate, joinAdj, ksMorphismApp, canonicalRightMateApp, vcomp, post, pre,
        compFunctor]
      repeat first | erw [U.map_comp] | erw [S.map_comp] | erw [D.comp_assoc]
      all_goals rfl
  · intro A B E C D F L R a N T h M S b O W k U V J f g
    refine ⟨joinAdj h a, joinAdj k b, vcomp (pre f N) (post M g), fun _ => rfl, ?_⟩
    intro X
    let Y := R.obj X
    let K : C.Hom (M.obj (V.obj Y)) (U.obj X) := C.comp (U.map (a.counit.app X)) (f.app Y)
    let I : D.Hom (O.obj (J.obj (T.obj Y))) (V.obj Y) := D.comp (V.map (h.counit.app Y)) (g.app (T.obj Y))
    have hf := f.naturality (h.counit.app Y)
    dsimp only [compFunctor] at hf
    have hc : C.comp (U.map ((joinAdj h a).counit.app X))
        (C.comp (f.app (N.obj (T.obj Y))) (M.map (g.app (T.obj Y)))) =
        C.comp K (M.map I) := by
      change C.comp (U.map (A.comp (a.counit.app X) (L.map (h.counit.app Y))))
        (C.comp (f.app (N.obj (T.obj Y))) (M.map (g.app (T.obj Y)))) =
        C.comp (C.comp (U.map (a.counit.app X)) (f.app Y))
          (M.map (D.comp (V.map (h.counit.app Y)) (g.app (T.obj Y))))
      erw [U.map_comp, M.map_comp, C.comp_assoc,
        ← C.comp_assoc (U.map (L.map (h.counit.app Y))), hf,
        C.comp_assoc, ← C.comp_assoc (U.map (a.counit.app X))]
      rfl
    have hb := b.unit.naturality I
    dsimp only [compFunctor, idFunctor] at hb
    simp only [ks_up, up]
    change F.comp (W.map (S.map (C.comp (U.map ((joinAdj h a).counit.app X))
        (C.comp (f.app (N.obj (T.obj Y))) (M.map (g.app (T.obj Y)))))))
        (F.comp (W.map (b.unit.app (O.obj (J.obj (T.obj Y))))) (k.unit.app (J.obj (T.obj Y)))) =
      F.comp (W.map (D.comp (S.map K) (b.unit.app (V.obj Y))))
        (F.comp (W.map I) (k.unit.app (J.obj (T.obj Y))))
    erw [hc, S.map_comp, ← F.comp_assoc, ← W.map_comp, ← F.comp_assoc, ← W.map_comp,
      D.comp_assoc (S.map K) (S.map (M.map I)), hb, ← D.comp_assoc]
    rfl
