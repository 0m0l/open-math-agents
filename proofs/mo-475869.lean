import OMAStatements.S_mo_475869

namespace OMA.S_mo_475869

universe u u1 u2 u3

-- ============================================================================
-- Part 1: Right adjoints preserve terminal objects and pullbacks
-- ============================================================================

private lemma right_adjoint_preserves_terminal {C : Cat.{u1}} {D : Cat.{u2}}
    {L : CatFunctor D C} {R : CatFunctor C D} (adj : CatAdjunction L R) :
    PreservesTerminal R := by
  intro T hT X
  obtain ⟨⟨h⟩, huniq⟩ := hT (L.obj X)
  refine ⟨⟨D.comp (adj.unit.app X) (R.map h)⟩, ?_⟩
  intro f g
  have hf : C.comp (L.map f) (adj.counit.app T) = C.comp (L.map g) (adj.counit.app T) :=
    huniq _ _
  have hrec : ∀ k : D.Hom X (R.obj T),
      D.comp (adj.unit.app X) (R.map (C.comp (L.map k) (adj.counit.app T))) = k := fun k =>
    (congrArg (D.comp (adj.unit.app X)) (R.map_comp (L.map k) (adj.counit.app T))).trans
      ((D.assoc _ _ _).symm.trans
        ((congrArg (fun m => D.comp m (R.map (adj.counit.app T))) (adj.unit.naturality k).symm).trans
          ((D.assoc _ _ _).trans
            ((congrArg (D.comp k) (adj.right_triangle T)).trans (D.comp_id k)))))
  rw [← hrec f, ← hrec g, hf]

private lemma right_adjoint_preserves_pullbacks {C : Cat.{u1}} {D : Cat.{u2}}
    {L : CatFunctor D C} {R : CatFunctor C D} (adj : CatAdjunction L R) :
    PreservesPullbacks R := by
  intro P X Y Z p1 p2 f g ⟨hsq, huniv⟩
  refine ⟨?_, ?_⟩
  · rw [← R.map_comp, ← R.map_comp, hsq]
  · intro W u v huv
    let u' : C.Hom (L.obj W) X := C.comp (L.map u) (adj.counit.app X)
    let v' : C.Hom (L.obj W) Y := C.comp (L.map v) (adj.counit.app Y)
    have hrec : ∀ {A : C.Obj} (k : D.Hom W (R.obj A)),
        D.comp (adj.unit.app W) (R.map (C.comp (L.map k) (adj.counit.app A))) = k := fun {A} k =>
      (congrArg (D.comp (adj.unit.app W)) (R.map_comp (L.map k) (adj.counit.app A))).trans
        ((D.assoc _ _ _).symm.trans
          ((congrArg (fun m => D.comp m (R.map (adj.counit.app A))) (adj.unit.naturality k).symm).trans
            ((D.assoc _ _ _).trans
              ((congrArg (D.comp k) (adj.right_triangle A)).trans (D.comp_id k)))))
    have hnat : ∀ {A B : C.Obj} (k : D.Hom W (R.obj A)) (m : C.Hom A B),
        C.comp (C.comp (L.map k) (adj.counit.app A)) m =
          C.comp (L.map (D.comp k (R.map m))) (adj.counit.app B) := fun {_ B} k m =>
      (C.assoc _ _ _).trans
        ((congrArg (C.comp (L.map k)) (adj.counit.naturality m).symm).trans
          ((C.assoc _ _ _).symm.trans
            (congrArg (fun x => C.comp x (adj.counit.app B)) (L.map_comp k (R.map m)).symm)))
    have hsq' : C.comp u' f = C.comp v' g :=
      (hnat u f).trans ((congrArg (fun k => C.comp (L.map k) (adj.counit.app Z)) huv).trans (hnat v g).symm)
    obtain ⟨⟨h', hp1', hp2'⟩, huniq'⟩ := huniv (L.obj W) u' v' hsq'
    refine ⟨⟨D.comp (adj.unit.app W) (R.map h'), ?_, ?_⟩, ?_⟩
    · exact (D.assoc _ _ _).trans
        ((congrArg (D.comp (adj.unit.app W)) ((R.map_comp h' p1).symm.trans (congrArg R.map hp1'))).trans (hrec u))
    · exact (D.assoc _ _ _).trans
        ((congrArg (D.comp (adj.unit.app W)) ((R.map_comp h' p2).symm.trans (congrArg R.map hp2'))).trans (hrec v))
    · intro h1 h2 h1p1 h1p2 h2p1 h2p2
      have h1' : C.comp (C.comp (L.map h1) (adj.counit.app P)) p1 = u' := by
        dsimp [u']; rw [hnat h1 p1, h1p1]
        rfl
      have h1'' : C.comp (C.comp (L.map h1) (adj.counit.app P)) p2 = v' := by
        dsimp [v']; rw [hnat h1 p2, h1p2]
        rfl
      have h2' : C.comp (C.comp (L.map h2) (adj.counit.app P)) p1 = u' := by
        dsimp [u']; rw [hnat h2 p1, h2p1]
        rfl
      have h2'' : C.comp (C.comp (L.map h2) (adj.counit.app P)) p2 = v' := by
        dsimp [v']; rw [hnat h2 p2, h2p2]
        rfl
      have heq := huniq' _ _ h1' h1'' h2' h2''
      rw [← hrec h1, ← hrec h2, heq]

private lemma shape_is_lex {E : Cat.{u1}} {S : Cat.{u2}} (t : GeomMorphism E S) :
    PreservesTerminal (shapeCatMonad t).endofunctor ∧
    PreservesPullbacks (shapeCatMonad t).endofunctor := by
  refine ⟨?_, ?_⟩
  · intro T hT
    exact right_adjoint_preserves_terminal t.adj (t.invImg.obj T) (t.invImg_preserves_terminal T hT)
  · intro P X Y Z p1 p2 f g hpb
    exact right_adjoint_preserves_pullbacks t.adj _ _ _ _ (t.invImg_preserves_pullbacks p1 p2 f g hpb)

-- ============================================================================
-- Part 2: Johnstone realization via Eilenberg–Moore
-- ============================================================================

private def emAdjunction {S : Cat.{u}} (M : CatMonad S) :
    CatAdjunction (emFree M) (emForget M) where
  unit := M.unit
  counit :=
    { app := fun A =>
        { hom := A.act
          comm := A.act_mult.symm }
      naturality := fun {A B} f => by
        dsimp [EMCat, emFree, emForget, compFunctor, idFunctor]
        congr 1
        exact f.comm.symm }
  left_triangle := fun X => by
    dsimp [EMCat, emFree, emForget]
    congr 1
    exact M.right_unit X
  right_triangle := fun A => A.act_unit

private lemma emFree_preserves_terminal {S : Cat.{u}} (T : LexMonad S) :
    PreservesTerminal (emFree T.monad) := by
  intro Z hZ A
  have hTZ : IsTerminal S (T.monad.endofunctor.obj Z) := T.preserves_terminal Z hZ
  obtain ⟨⟨h⟩, huniq⟩ := hTZ A.carrier
  refine ⟨⟨{ hom := h, comm := (hTZ _).2 _ _ }⟩, ?_⟩
  intro f g
  cases f; cases g
  congr 1
  exact huniq _ _

private lemma emFree_preserves_pullbacks {S : Cat.{u}} (T : LexMonad S) :
    PreservesPullbacks (emFree T.monad) := by
  intro P X Y Z p1 p2 f g hpb
  have hTpb := T.preserves_pullbacks p1 p2 f g hpb
  refine ⟨?_, ?_⟩
  · dsimp [EMCat, emFree]
    congr 1
    rw [← T.monad.endofunctor.map_comp, ← T.monad.endofunctor.map_comp, hpb.1]
  · intro (A : EMObj T.monad) u v huv
    let uh : S.Hom A.carrier (T.monad.endofunctor.obj X) := u.hom
    let vh : S.Hom A.carrier (T.monad.endofunctor.obj Y) := v.hom
    have hucomm : S.comp A.act uh = S.comp (T.monad.endofunctor.map uh) (T.monad.mult.app X) := u.comm
    have hvcomm : S.comp A.act vh = S.comp (T.monad.endofunctor.map vh) (T.monad.mult.app Y) := v.comm
    have huv' : S.comp uh (T.monad.endofunctor.map f) = S.comp vh (T.monad.endofunctor.map g) :=
      congrArg EMHom.hom huv
    obtain ⟨⟨h, hp1, hp2⟩, huniq⟩ := hTpb.2 A.carrier uh vh huv'
    have hcomm : S.comp A.act h = S.comp (T.monad.endofunctor.map h) (T.monad.mult.app P) := by
      have hcomm1 : S.comp (S.comp A.act h) (T.monad.endofunctor.map p1) =
          S.comp (S.comp (T.monad.endofunctor.map h) (T.monad.mult.app P)) (T.monad.endofunctor.map p1) :=
        (S.assoc _ _ _).trans
          ((congrArg (S.comp A.act) hp1).trans
            (hucomm.trans
              ((congrArg (fun k => S.comp (T.monad.endofunctor.map k) (T.monad.mult.app X)) hp1.symm).trans
                ((congrArg (fun k => S.comp k (T.monad.mult.app X)) (T.monad.endofunctor.map_comp h (T.monad.endofunctor.map p1))).trans
                  ((S.assoc _ _ _).trans
                    ((congrArg (S.comp (T.monad.endofunctor.map h)) (T.monad.mult.naturality p1)).trans
                      (S.assoc _ _ _).symm))))))
      have hcomm2 : S.comp (S.comp A.act h) (T.monad.endofunctor.map p2) =
          S.comp (S.comp (T.monad.endofunctor.map h) (T.monad.mult.app P)) (T.monad.endofunctor.map p2) :=
        (S.assoc _ _ _).trans
          ((congrArg (S.comp A.act) hp2).trans
            (hvcomm.trans
              ((congrArg (fun k => S.comp (T.monad.endofunctor.map k) (T.monad.mult.app Y)) hp2.symm).trans
                ((congrArg (fun k => S.comp k (T.monad.mult.app Y)) (T.monad.endofunctor.map_comp h (T.monad.endofunctor.map p2))).trans
                  ((S.assoc _ _ _).trans
                    ((congrArg (S.comp (T.monad.endofunctor.map h)) (T.monad.mult.naturality p2)).trans
                      (S.assoc _ _ _).symm))))))
      have hsqA : S.comp (S.comp A.act uh) (T.monad.endofunctor.map f) =
          S.comp (S.comp A.act vh) (T.monad.endofunctor.map g) := by
        rw [S.assoc, huv', ← S.assoc]
      exact (hTpb.2 (T.monad.endofunctor.obj A.carrier) (S.comp A.act uh) (S.comp A.act vh) hsqA).2
        _ _ (by rw [S.assoc, hp1]) (by rw [S.assoc, hp2])
        (by rw [← hcomm1, S.assoc, hp1]) (by rw [← hcomm2, S.assoc, hp2])
    refine ⟨⟨{ hom := h, comm := hcomm }, ?_, ?_⟩, ?_⟩
    · dsimp [EMCat, emFree]; cases u; congr 1
    · dsimp [EMCat, emFree]; cases v; congr 1
    · intro h1 h2 h1p1 h1p2 h2p1 h2p2
      cases h1; cases h2
      congr 1
      exact huniq _ _ (congrArg EMHom.hom h1p1) (congrArg EMHom.hom h1p2)
        (congrArg EMHom.hom h2p1) (congrArg EMHom.hom h2p2)

private lemma lex_realization {S : Cat.{u}} (T : LexMonad S) :
    ∃ g : GeomMorphism (EMCat T.monad) S,
      g.invImg = emFree T.monad ∧
      g.dirImg = emForget T.monad ∧
      shapeCatMonad g = T.monad := by
  refine ⟨{
    invImg := emFree T.monad
    dirImg := emForget T.monad
    adj := emAdjunction T.monad
    invImg_preserves_terminal := emFree_preserves_terminal T
    invImg_preserves_pullbacks := emFree_preserves_pullbacks T
  }, rfl, rfl, ?_⟩
  cases T with | mk M ht hp =>
  cases M with | mk F η μ hassoc hlu hru =>
  dsimp [shapeCatMonad, emAdjunction, emFree, emForget, compFunctor]
  cases F; rfl

-- ============================================================================
-- Part 3: Eilenberg–Moore comparison and connected geometric morphisms
-- ============================================================================

private def emComparison {E : Cat.{u1}} {S : Cat.{u2}} (t : GeomMorphism E S) :
    CatFunctor E (EMCat (shapeCatMonad t)) where
  obj := fun Y =>
    { carrier := t.dirImg.obj Y
      act := t.dirImg.map (t.adj.counit.app Y)
      act_unit := t.adj.right_triangle Y
      act_mult :=
        (t.dirImg.map_comp _ _).symm.trans
          ((congrArg t.dirImg.map (t.adj.counit.naturality (t.adj.counit.app Y))).trans
            (t.dirImg.map_comp _ _)) }
  map := fun {X Y} f =>
    { hom := t.dirImg.map f
      comm :=
        (t.dirImg.map_comp _ _).symm.trans
          ((congrArg t.dirImg.map (t.adj.counit.naturality f).symm).trans
            (t.dirImg.map_comp _ _)) }
  map_id := fun X => by
    dsimp [EMCat]
    congr 1
    exact t.dirImg.map_id X
  map_comp := fun f g => by
    dsimp [EMCat]
    congr 1
    exact t.dirImg.map_comp f g

private lemma emComparison_factor {E : Cat.{u1}} {S : Cat.{u2}} (t : GeomMorphism E S) :
    compFunctor (emForget (shapeCatMonad t)) (emComparison t) = t.dirImg ∧
    compFunctor (emComparison t) t.invImg = emFree (shapeCatMonad t) := by
  constructor
  · cases t with | mk inv dir adj h1 h2 => cases dir; rfl
  · rfl

private lemma connected_emForget_equiv {E : Cat.{u1}} {S : Cat.{u2}} (t : GeomMorphism E S)
    (hconn : IsConnected t) :
    IsCatEquivalence (emForget (shapeCatMonad t)) := by
  obtain ⟨ηInv, hηL, hηR⟩ := hconn
  let M := shapeCatMonad t
  have hact_eq : ∀ A : EMObj M, A.act = ηInv.app A.carrier := fun A =>
    (S.id_comp A.act).symm.trans
      ((congrArg (fun k => S.comp k A.act) (hηR A.carrier).symm).trans
        ((S.assoc _ _ _).trans
          ((congrArg (S.comp (ηInv.app A.carrier)) A.act_unit).trans (S.comp_id _))))
  refine ⟨emFree M, ?_, ?_, ηInv, M.unit, ?_, ?_, hηR, hηL⟩
  · exact
      { app := fun A =>
          { hom := M.unit.app A.carrier
            comm :=
              (congrArg (fun k => S.comp k (M.unit.app A.carrier)) (hact_eq A)).trans
                ((hηR A.carrier).trans (M.right_unit A.carrier).symm) }
        naturality := fun {A B} f => by
          dsimp [EMCat, emFree, emForget, compFunctor, idFunctor]
          congr 1
          exact M.unit.naturality f.hom }
  · exact (emAdjunction M).counit
  · intro A
    dsimp [EMCat, emAdjunction, emFree, emForget]
    congr 1
    exact A.act_unit
  · intro A
    dsimp [EMCat, emAdjunction, emFree, emForget]
    congr 1
    rw [hact_eq A]
    exact hηR A.carrier

-- ============================================================================
-- Part 4: Non-connected geometric morphism Set × Set → Set & Option monad
-- ============================================================================

private def diagFunctor : CatFunctor SetCat SetProdCat where
  obj := fun X => (X, X)
  map := fun f => (f, f)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def prodFunctor : CatFunctor SetProdCat SetCat where
  obj := fun X => X.1 × X.2
  map := fun f p => (f.1 p.1, f.2 p.2)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def setProdGeom : GeomMorphism SetProdCat SetCat where
  invImg := diagFunctor
  dirImg := prodFunctor
  adj :=
    { unit :=
        { app := fun _ x => (x, x)
          naturality := fun _ => rfl }
      counit :=
        { app := fun _ => (Prod.fst, Prod.snd)
          naturality := fun _ => rfl }
      left_triangle := fun _ => rfl
      right_triangle := fun _ => rfl }
  invImg_preserves_terminal := fun T hT W => by
    obtain ⟨⟨h1⟩, hu1⟩ := hT W.1
    obtain ⟨⟨h2⟩, hu2⟩ := hT W.2
    refine ⟨⟨(h1, h2)⟩, ?_⟩
    intro f g
    exact Prod.ext (hu1 f.1 g.1) (hu2 f.2 g.2)
  invImg_preserves_pullbacks := fun p1 p2 f g ⟨hsq, huniv⟩ => by
    refine ⟨Prod.ext hsq hsq, ?_⟩
    intro W u v huv
    have huv1 : SetCat.comp u.1 f = SetCat.comp v.1 g := congrArg Prod.fst huv
    have huv2 : SetCat.comp u.2 f = SetCat.comp v.2 g := congrArg Prod.snd huv
    obtain ⟨⟨h1, h1p1, h1p2⟩, hu1⟩ := huniv W.1 u.1 v.1 huv1
    obtain ⟨⟨h2, h2p1, h2p2⟩, hu2⟩ := huniv W.2 u.2 v.2 huv2
    refine ⟨⟨(h1, h2), Prod.ext h1p1 h2p1, Prod.ext h1p2 h2p2⟩, ?_⟩
    intro k1 k2 hk1p1 hk1p2 hk2p1 hk2p2
    exact Prod.ext
      (hu1 k1.1 k2.1 (congrArg Prod.fst hk1p1) (congrArg Prod.fst hk1p2)
        (congrArg Prod.fst hk2p1) (congrArg Prod.fst hk2p2))
      (hu2 k1.2 k2.2 (congrArg Prod.snd hk1p1) (congrArg Prod.snd hk1p2)
        (congrArg Prod.snd hk2p1) (congrArg Prod.snd hk2p2))

private lemma setProdGeom_not_connected : ¬ IsConnected setProdGeom := by
  rintro ⟨ηInv, _, hηR⟩
  have h := congrFun (hηR Bool) (true, false)
  dsimp [SetCat, setProdGeom, diagFunctor, prodFunctor] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Bool.noConfusion (h1.symm.trans h2)

private def optionFunctor : CatFunctor SetCat SetCat where
  obj := Option
  map := Option.map
  map_id := fun _ => funext fun o => by cases o <;> rfl
  map_comp := fun _ _ => funext fun o => by cases o <;> rfl

private def optionMonad : CatMonad SetCat where
  endofunctor := optionFunctor
  unit :=
    { app := fun _ => Option.some
      naturality := fun _ => rfl }
  mult :=
    { app := fun _ o => match o with | some (some x) => some x | _ => none
      naturality := fun f => funext fun o => by
        cases o with
        | none => rfl
        | some o' => cases o' <;> rfl }
  assoc := fun _ => funext fun o => by
    cases o with
    | none => rfl
    | some o1 =>
      cases o1 with
      | none => rfl
      | some o2 => cases o2 <;> rfl
  left_unit := fun _ => funext fun o => by cases o <;> rfl
  right_unit := fun _ => funext fun o => by cases o <;> rfl

private lemma optionMonad_not_preserves_terminal : ¬ PreservesTerminal optionMonad.endofunctor := by
  intro hpres
  have hPUnit : IsTerminal SetCat PUnit := fun _ =>
    ⟨⟨fun _ => PUnit.unit⟩, fun _ _ => funext fun _ => rfl⟩
  have hopt := (hpres PUnit hPUnit PUnit).2 (fun _ => Option.none) (fun _ => Option.some PUnit.unit)
  have h := congrFun hopt PUnit.unit
  cases h

end OMA.S_mo_475869

theorem OMA.solution : type_of% @OMA.S_mo_475869.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E S t
    exact OMA.S_mo_475869.shape_is_lex t
  · intro S T
    exact OMA.S_mo_475869.lex_realization T
  · intro E S t
    exact ⟨⟨OMA.S_mo_475869.emComparison t, OMA.S_mo_475869.emComparison_factor t⟩,
      OMA.S_mo_475869.connected_emForget_equiv t⟩
  · exact ⟨OMA.S_mo_475869.setProdGeom, OMA.S_mo_475869.setProdGeom_not_connected⟩
  · refine ⟨OMA.S_mo_475869.optionMonad, OMA.S_mo_475869.optionMonad_not_preserves_terminal, ?_⟩
    intro E t hEq
    have hlex := (OMA.S_mo_475869.shape_is_lex t).1
    rw [hEq] at hlex
    exact OMA.S_mo_475869.optionMonad_not_preserves_terminal hlex
