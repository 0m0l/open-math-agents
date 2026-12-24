import OMAStatements.S_mo_464415

open OMA.S_mo_464415

namespace GrayProof

theorem obstruction : ¬ ∃ F : OmegaFunctor graySquare graySquare,
    ∀ i j : Bool, F.mapCell 0 (sqVertex i j) = sqVertex j i := by
  rintro ⟨F, h⟩
  have edge (x : Square1) (i j k l : Bool)
      (s : sq1Src x = sqVertex i j) (t : sq1Tgt x = sqVertex k l) :
      sq1Src (F.mapCell 1 x) = sqVertex j i ∧ sq1Tgt (F.mapCell 1 x) = sqVertex l k :=
    ⟨(F.map_src 0 x).symm.trans ((congrArg (F.mapCell 0) s).trans (h i j)),
     (F.map_tgt 0 x).symm.trans ((congrArg (F.mapCell 0) t).trans (h k l))⟩
  have e0 : F.mapCell 1 Square1.e0 = Square1.f0 := by
    obtain ⟨s,t⟩ := edge .e0 false false true false rfl rfl
    generalize F.mapCell 1 Square1.e0 = z at *
    cases z <;> first | rfl | (cases s <;> cases t)
  have e1 : F.mapCell 1 Square1.e1 = Square1.f1 := by
    obtain ⟨s,t⟩ := edge .e1 false true true true rfl rfl
    generalize F.mapCell 1 Square1.e1 = z at *
    cases z <;> first | rfl | (cases s <;> cases t)
  have f0 : F.mapCell 1 Square1.f0 = Square1.e0 := by
    obtain ⟨s,t⟩ := edge .f0 false false false true rfl rfl
    generalize F.mapCell 1 Square1.f0 = z at *
    cases z <;> first | rfl | (cases s <;> cases t)
  have f1 : F.mapCell 1 Square1.f1 = Square1.e1 := by
    obtain ⟨s,t⟩ := edge .f1 true false true true rfl rfl
    generalize F.mapCell 1 Square1.f1 = z at *
    cases z <;> first | rfl | (cases s <;> cases t)
  have comp (y x : Square1) (p : sq1Tgt x = sq1Src y) :
      F.mapCell 1 (sq1Comp y x) = sq1Comp (F.mapCell 1 y) (F.mapCell 1 x) :=
    F.map_comp 1 0 (Nat.lt_succ_self 0) y x p
      ((F.map_tgt 0 x).symm.trans ((congrArg (F.mapCell 0) p).trans (F.map_src 0 y)))
  have a := comp .e1 .f0 rfl
  have b := comp .f1 .e0 rfl
  rw [e1, f0] at a
  rw [f1, e0] at b
  have s : sq2Src (F.mapCell 2 Square2.alpha) = Square1.pathBot :=
    (F.map_src 1 Square2.alpha).symm.trans a
  have t : sq2Tgt (F.mapCell 2 Square2.alpha) = Square1.pathTop :=
    (F.map_tgt 1 Square2.alpha).symm.trans b
  generalize F.mapCell 2 Square2.alpha = z at s t
  cases z with
  | alpha => cases s
  | id2 f => cases s.symm.trans t

abbrev I := walkingArrow
abbrev U := terminalOmegaCat
variable (M : LaxGrayMonoidal)

theorem swap (F : OmegaFunctor (M.tensor I I) (M.tensor I I))
    (h : ∀ i j, omegaComp F (M.tensorMap (ptArrow i) (ptArrow j)) =
      M.tensorMap (ptArrow j) (ptArrow i)) : False := by
  apply obstruction
  refine ⟨omegaComp M.squareIso.toFun (omegaComp F M.squareIso.invFun), ?_⟩
  intro i j
  let u := (M.leftUnitor U).invFun.mapCell 0 PUnit.unit
  let v := (M.tensorMap (ptArrow i) (ptArrow j)).mapCell 0 u
  rw [← M.squareIso_vertex i j]
  change M.squareIso.toFun.mapCell 0 (F.mapCell 0
    ((omegaComp M.squareIso.invFun M.squareIso.toFun).mapCell 0 v)) = _
  rw [M.squareIso.left_inv]
  change M.squareIso.toFun.mapCell 0
    ((omegaComp F (M.tensorMap (ptArrow i) (ptArrow j))).mapCell 0 u) = _
  rw [h]
  exact M.squareIso_vertex j i

variable {A B C D : StrictOmegaCat}

theorem assoc (f : OmegaFunctor C D) (g : OmegaFunctor B C) (h : OmegaFunctor A B) :
    omegaComp (omegaComp f g) h = omegaComp f (omegaComp g h) := rfl

theorem unique (f g : OmegaFunctor A U) : f = g := by
  have h : f.mapCell = g.mapCell := by
    funext n x
    exact Subsingleton.elim (α := PUnit) _ _
  cases f
  cases g
  cases h
  rfl

def lineL := M.adjL (M.rightUnitor I).toFun

theorem endL (i : Bool) : omegaComp (lineL M) (ptArrow i) =
    M.adjL (omegaComp (ptArrow i) (M.rightUnitor U).toFun) := by
  unfold lineL
  rw [M.adjL_nat_left, M.rightUnitor_nat]

theorem blockL (H : OmegaFunctor I (M.homL A (M.tensor I I)))
    (e : OmegaFunctor I A) (g : Bool → OmegaFunctor A (M.tensor I I))
    (hg : ∀ i, omegaComp (g i) e =
      omegaComp (M.tensorMap (omegaId I) (ptArrow i)) (M.rightUnitor I).invFun)
    (h : ∀ i, omegaComp H (ptArrow i) =
      M.adjL (omegaComp (g i) (M.leftUnitor A).toFun)) :
    False := by
  apply swap M (omegaComp (M.adjLInv H) (M.tensorMap (omegaId I) (e)))
  intro i j
  let p := omegaComp e (ptArrow j)
  rw [assoc, ← M.tensorMap_comp]
  change omegaComp (M.adjLInv H) (M.tensorMap (ptArrow i) (p)) = _
  have split : M.tensorMap (ptArrow i) (p) =
      omegaComp (M.tensorMap (ptArrow i) (omegaId A)) (M.tensorMap (omegaId U) (p)) :=
    M.tensorMap_comp (ptArrow i) (omegaId U) (omegaId A) p
  rw [split, ← assoc, M.adjLInv_nat_left, h, M.adjL_left_inv, assoc, M.leftUnitor_nat]
  unfold p
  rw [← assoc, ← assoc, hg, assoc, assoc, unique (M.leftUnitor U).toFun (M.rightUnitor U).toFun,
    ← M.rightUnitor_nat, ← assoc (M.rightUnitor I).invFun, (M.rightUnitor I).left_inv]
  exact (M.tensorMap_comp (omegaId I) (ptArrow j) (ptArrow i) (omegaId U)).symm

def lineR := M.adjR (M.leftUnitor I).toFun

theorem endR (i : Bool) : omegaComp (lineR M) (ptArrow i) =
    M.adjR (omegaComp (ptArrow i) (M.leftUnitor U).toFun) := by
  unfold lineR
  rw [M.adjR_nat_left, M.leftUnitor_nat]

theorem blockR (H : OmegaFunctor I (M.homR A (M.tensor I I)))
    (e : OmegaFunctor I A) (g : Bool → OmegaFunctor A (M.tensor I I))
    (hg : ∀ i, omegaComp (g i) e =
      omegaComp (M.tensorMap (ptArrow i) (omegaId I)) (M.leftUnitor I).invFun)
    (h : ∀ i, omegaComp H (ptArrow i) =
      M.adjR (omegaComp (g i) (M.rightUnitor A).toFun)) :
    False := by
  apply swap M (omegaComp (M.adjRInv H) (M.tensorMap (e) (omegaId I)))
  intro j i
  let p := omegaComp e (ptArrow j)
  rw [assoc, ← M.tensorMap_comp]
  change omegaComp (M.adjRInv H) (M.tensorMap (p) (ptArrow i)) = _
  have split : M.tensorMap (p) (ptArrow i) =
      omegaComp (M.tensorMap (omegaId A) (ptArrow i)) (M.tensorMap (p) (omegaId U)) :=
    M.tensorMap_comp (omegaId A) p (ptArrow i) (omegaId U)
  rw [split, ← assoc, M.adjRInv_nat_left, h, M.adjR_left_inv, assoc, M.rightUnitor_nat]
  unfold p
  rw [← assoc, ← assoc, hg, assoc, assoc, unique (M.rightUnitor U).toFun (M.leftUnitor U).toFun,
    ← M.leftUnitor_nat, ← assoc (M.leftUnitor I).invFun, (M.leftUnitor I).left_inv]
  exact (M.tensorMap_comp (ptArrow i) (omegaId U) (omegaId I) (ptArrow j)).symm

def discard : OmegaFunctor I U where
  mapCell _ _ := PUnit.unit
  map_src _ _ := rfl
  map_tgt _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ _ _ _ _ := rfl

theorem cart (T : OmegaFunctor (prodOmegaCat (M.homL U I) (M.homL U I))
    (M.homL (M.tensor U U) (M.tensor I I)))
    (h : ∀ i j, omegaComp T (prodOmegaPair
      (M.adjL (omegaComp (ptArrow i) (M.rightUnitor U).toFun))
      (M.adjL (omegaComp (ptArrow j) (M.rightUnitor U).toFun))) =
      M.adjL (omegaComp (M.tensorMap (ptArrow i) (ptArrow j))
        (M.leftUnitor (M.tensor U U)).toFun)) : False := by
  let Z := M.tensor I I
  let X := M.tensor U U
  let u := (M.leftUnitor U).invFun
  let a := omegaComp (M.leftUnitor I).toFun (M.tensorMap discard (omegaId I))
  let b := omegaComp (M.rightUnitor I).toFun (M.tensorMap (omegaId I) discard)
  let H := omegaComp T (prodOmegaPair (omegaComp (lineL M) a) (omegaComp (lineL M) b))
  let F := omegaComp (M.adjLInv H)
    (omegaComp (M.tensorMap (omegaId Z) u) (M.rightUnitor Z).invFun)
  apply swap M F
  intro i j
  let p := M.tensorMap (ptArrow i) (ptArrow j)
  have au : omegaComp a (omegaComp p u) = ptArrow j := by
    unfold a p u
    rw [assoc, ← assoc (M.tensorMap _ _), ← M.tensorMap_comp,
      unique (omegaComp discard (ptArrow i)) (omegaId U), ← assoc, M.leftUnitor_nat,
      assoc, (M.leftUnitor U).right_inv]
    rfl
  have bu : omegaComp b (omegaComp p u) = ptArrow i := by
    unfold b p u
    rw [assoc, ← assoc (M.tensorMap _ _), ← M.tensorMap_comp,
      unique (omegaComp discard (ptArrow j)) (omegaId U), ← assoc, M.rightUnitor_nat,
      assoc, unique (M.rightUnitor U).toFun (M.leftUnitor U).toFun, (M.leftUnitor U).right_inv]
    rfl
  have hp : omegaComp H (omegaComp p u) =
      M.adjL (omegaComp (M.tensorMap (ptArrow j) (ptArrow i)) (M.leftUnitor X).toFun) := by
    change omegaComp T (prodOmegaPair
      (omegaComp (lineL M) (omegaComp a (omegaComp p u)))
      (omegaComp (lineL M) (omegaComp b (omegaComp p u)))) = _
    rw [au, bu, endL, endL, h]
  have lift : omegaComp (M.rightUnitor Z).invFun p =
      omegaComp (M.tensorMap (omegaComp p u) (omegaId U)) (omegaId X) := by
    have q := M.rightUnitor_nat (omegaComp p u)
    rw [assoc, unique (M.rightUnitor U).toFun (M.leftUnitor U).toFun] at q
    unfold u at q
    rw [(M.leftUnitor U).left_inv] at q
    have w := congrArg (omegaComp (M.rightUnitor Z).invFun) q
    rw [← assoc, (M.rightUnitor Z).left_inv] at w
    exact w.symm
  unfold F
  change omegaComp _ p = _
  rw [assoc, assoc, lift]
  change omegaComp (M.adjLInv H) (omegaComp (M.tensorMap (omegaId Z) u)
    (M.tensorMap (omegaComp p u) (omegaId U))) = _
  rw [← M.tensorMap_comp]
  have split : M.tensorMap (omegaComp p u) u =
      omegaComp (M.tensorMap (omegaComp p u) (omegaId X)) (M.tensorMap (omegaId U) u) :=
    M.tensorMap_comp (omegaComp p u) (omegaId U) (omegaId X) u
  change omegaComp (M.adjLInv H) (M.tensorMap (omegaComp p u) u) = _
  rw [split, ← assoc, M.adjLInv_nat_left, hp, M.adjL_left_inv, assoc, M.leftUnitor_nat]
  unfold u
  rw [(M.leftUnitor U).left_inv]
  rfl

def constD (K A : StrictOmegaCat) : StrictDiagram K where
  obj _ := A
  map _ := omegaId A
  map_id x := by
    have aux (a b : K.Cell 0) (p : a = x) (q : b = x) :
        omegaId A = (Eq.rec (motive := fun _ _ => OmegaFunctor A A)
          (Eq.rec (motive := fun _ _ => OmegaFunctor A A)
            (omegaId A) q.symm) p.symm : OmegaFunctor A A) := by
      cases p
      cases q
      rfl
    exact aux _ _ (K.src_id 0 x) (K.tgt_id 0 x)
  map_comp g f h := by
    have aux (a b c d e : K.Cell 0) (p : a = c) (q : b = d) (r : e = K.src 0 g) :
        omegaId A = (Eq.rec (motive := fun _ _ => OmegaFunctor A A)
          (Eq.rec (motive := fun _ _ => OmegaFunctor A A)
            (omegaComp (omegaId A)
              (Eq.rec (motive := fun _ _ => OmegaFunctor A A) (omegaId A) r))
            q.symm) p.symm : OmegaFunctor A A) := by
      cases p
      cases q
      cases r
      rfl
    exact aux _ _ _ _ _ (K.comp_src_eq 0 g f h) (K.comp_tgt_eq 0 g f h) h

variable {F G : StrictDiagram C}

theorem extT {a b : StrictNatTrans F G} (h : ∀ x, a.app x = b.app x) : a = b := by
  cases a
  cases b
  cases funext h
  rfl

def isoT (e : ∀ x, OmegaIso (F.obj x) (G.obj x))
    (h : ∀ f, omegaComp (e (C.tgt 0 f)).toFun (F.map f) =
      omegaComp (G.map f) (e (C.src 0 f)).toFun) : StrictNatIso F G where
  toTrans := ⟨fun x => (e x).toFun, fun f => (h f).symm⟩
  invTrans := ⟨fun x => (e x).invFun, by
    intro f
    have q := congrArg (fun m => omegaComp (e (C.tgt 0 f)).invFun
      (omegaComp m (e (C.src 0 f)).invFun)) (h f)
    rw [assoc, ← assoc, (e _).left_inv, assoc (G.map f), (e _).right_inv] at q
    exact q⟩
  left_inv := extT fun x => (e x).left_inv
  right_inv := extT fun x => (e x).right_inv

def ten {F' G' : StrictDiagram C} (a : StrictNatTrans F F') (b : StrictNatTrans G G') :
    StrictNatTrans (pointwiseTensorDiagram M C F G) (pointwiseTensorDiagram M C F' G') where
  app x := M.tensorMap (a.app x) (b.app x)
  naturality f := by
    change omegaComp (M.tensorMap (F'.map f) (G'.map f)) _ =
      omegaComp _ (M.tensorMap (F.map f) (G.map f))
    rw [← M.tensorMap_comp, ← M.tensorMap_comp, a.naturality, b.naturality]

def mon (K : StrictOmegaCat) : StrictFunMonoidal K where
  tensor := pointwiseTensorDiagram M K
  unit := constD K U
  tensorTrans := ten M
  tensorTrans_id _ _ := extT fun _ => M.tensorMap_id _ _
  tensorTrans_comp b a d c := extT fun x => M.tensorMap_comp (b.app x) (a.app x) (d.app x) (c.app x)
  assoc F G H := isoT (fun x => M.assoc (F.obj x) (G.obj x) (H.obj x))
    fun f => M.assoc_nat (F.map f) (G.map f) (H.map f)
  assoc_nat a b c := extT fun x => M.assoc_nat (a.app x) (b.app x) (c.app x)
  leftUnitor F := isoT (fun x => M.leftUnitor (F.obj x)) fun f => M.leftUnitor_nat (F.map f)
  leftUnitor_nat a := extT fun x => M.leftUnitor_nat (a.app x)
  rightUnitor F := isoT (fun x => M.rightUnitor (F.obj x)) fun f => M.rightUnitor_nat (F.map f)
  rightUnitor_nat a := extT fun x => M.rightUnitor_nat (a.app x)
  pentagon F G H K := extT fun x => M.pentagon (F.obj x) (G.obj x) (H.obj x) (K.obj x)
  triangle F G := extT fun x => M.triangle (F.obj x) (G.obj x)

def fixedL : LaxTransL M (constD I I) (constD I I) where
  app _ := omegaId I
  lax := omegaComp (M.adjL (M.leftUnitor I).toFun) discard
  lax_src := by rw [assoc, unique (omegaComp discard _) (omegaId U)]; rfl
  lax_tgt := by rw [assoc, unique (omegaComp discard _) (omegaId U)]; rfl

def movingL : LaxTransL M (constD I U) (constD I I) where
  app := ptArrow
  lax := lineL M
  lax_src := by
    have q := endL M false
    rw [unique (M.rightUnitor U).toFun (M.leftUnitor U).toFun] at q
    exact q
  lax_tgt := by
    have q := endL M true
    rw [unique (M.rightUnitor U).toFun (M.leftUnitor U).toFun] at q
    exact q

def fixedR : LaxTransR M (constD I I) (constD I I) where
  app _ := omegaId I
  lax := omegaComp (M.adjR (M.rightUnitor I).toFun) discard
  lax_src := by rw [assoc, unique (omegaComp discard _) (omegaId U)]; rfl
  lax_tgt := by rw [assoc, unique (omegaComp discard _) (omegaId U)]; rfl

def movingR : LaxTransR M (constD I U) (constD I I) where
  app := ptArrow
  lax := lineR M
  lax_src := by
    have q := endR M false
    rw [unique (M.leftUnitor U).toFun (M.rightUnitor U).toFun] at q
    exact q
  lax_tgt := by
    have q := endR M true
    rw [unique (M.leftUnitor U).toFun (M.rightUnitor U).toFun] at q
    exact q

end GrayProof

open GrayProof

theorem OMA.solution : type_of% @OMA.S_mo_464415.main := by
  refine ⟨obstruction, fun M => ⟨?_, ?_, ?_, fun C => ⟨mon M C, rfl⟩, ?_, ?_⟩⟩
  · rintro ⟨P, h⟩
    apply blockL M (omegaComp P (lineL M)) (M.rightUnitor I).invFun
      (fun i => M.tensorMap (omegaId I) (ptArrow i)) (fun _ => rfl)
    intro i
    rw [GrayProof.assoc, endL, h]
  · rintro ⟨P, h⟩
    apply blockR M (omegaComp P (lineR M)) (M.leftUnitor I).invFun
      (fun i => M.tensorMap (ptArrow i) (omegaId I)) (fun _ => rfl)
    intro i
    rw [GrayProof.assoc, endR, h]
  · rintro ⟨T, h⟩
    exact cart M T h
  · rintro ⟨T, h⟩
    let a := T (fixedL M) (movingL M)
    have ha (i : Bool) : a.app i = M.tensorMap (omegaId I) (ptArrow i) :=
      h (fixedL M) (movingL M) i
    apply blockL M a.lax (M.rightUnitor I).invFun
      (fun i => M.tensorMap (omegaId I) (ptArrow i)) (fun _ => rfl)
    intro i
    cases i
    · have q := a.lax_src
      change omegaComp a.lax (ptArrow false) = M.adjL (omegaComp
        (omegaComp (M.tensorMap (omegaId I) (omegaId I)) (a.app false))
        (M.leftUnitor (M.tensor I U)).toFun) at q
      erw [ha, M.tensorMap_id] at q
      exact q
    · have q := a.lax_tgt
      change omegaComp a.lax (ptArrow true) = M.adjL (omegaComp
        (omegaComp (a.app true) (M.tensorMap (omegaId I) (omegaId U)))
        (M.leftUnitor (M.tensor I U)).toFun) at q
      erw [ha, M.tensorMap_id] at q
      exact q
  · rintro ⟨T, h⟩
    let a := T (movingR M) (fixedR M)
    have ha (i : Bool) : a.app i = M.tensorMap (ptArrow i) (omegaId I) :=
      h (movingR M) (fixedR M) i
    apply blockR M a.lax (M.leftUnitor I).invFun
      (fun i => M.tensorMap (ptArrow i) (omegaId I)) (fun _ => rfl)
    intro i
    cases i
    · have q := a.lax_src
      change omegaComp a.lax (ptArrow false) = M.adjR (omegaComp
        (omegaComp (M.tensorMap (omegaId I) (omegaId I)) (a.app false))
        (M.rightUnitor (M.tensor U I)).toFun) at q
      erw [ha, M.tensorMap_id] at q
      exact q
    · have q := a.lax_tgt
      change omegaComp a.lax (ptArrow true) = M.adjR (omegaComp
        (omegaComp (a.app true) (M.tensorMap (omegaId U) (omegaId I)))
        (M.rightUnitor (M.tensor U I)).toFun) at q
      erw [ha, M.tensorMap_id] at q
      exact q
