import OMAStatements.S_mo_473166

open OMA.S_mo_473166

namespace OMA_mo_473166_Proof

universe u

-- ============================================================================
-- Section 1: Basic Combinators for CatIso, NatIso, PointedCat, and Cokernels
-- ============================================================================

private def isoRefl {C : SmallCat.{u}} (X : C.Obj) : CatIso (C := C) X X where
  hom := C.id X
  inv := C.id X
  inv_hom := C.id_comp (C.id X)
  hom_inv := C.id_comp (C.id X)

private def isoSymm {C : SmallCat.{u}} {X Y : C.Obj} (e : CatIso (C := C) X Y) :
    CatIso (C := C) Y X where
  hom := e.inv
  inv := e.hom
  inv_hom := e.hom_inv
  hom_inv := e.inv_hom

private def isoTrans {C : SmallCat.{u}} {X Y Z : C.Obj}
    (e1 : CatIso (C := C) X Y) (e2 : CatIso (C := C) Y Z) : CatIso (C := C) X Z where
  hom := C.comp e2.hom e1.hom
  inv := C.comp e1.inv e2.inv
  inv_hom := by rw [C.comp_assoc, ← C.comp_assoc e2.inv, e2.inv_hom, C.id_comp, e1.inv_hom]
  hom_inv := by rw [C.comp_assoc, ← C.comp_assoc e1.hom, e1.hom_inv, C.id_comp, e2.hom_inv]

private def natIsoRefl {C D : SmallCat.{u}} (F : Functor C D) : NatIso F F where
  hom := fun X => D.id (F.obj X)
  inv := fun X => D.id (F.obj X)
  inv_hom := fun X => D.id_comp (D.id (F.obj X))
  hom_inv := fun X => D.id_comp (D.id (F.obj X))
  nat := fun f => by rw [D.id_comp, D.comp_id]

private def natIsoSymm {C D : SmallCat.{u}} {F G : Functor C D} (η : NatIso F G) :
    NatIso G F where
  hom := η.inv
  inv := η.hom
  inv_hom := η.hom_inv
  hom_inv := η.inv_hom
  nat := fun {X Y} f => by
    calc D.comp (η.inv Y) (G.map f)
      _ = D.comp (η.inv Y) (D.comp (G.map f) (D.id (G.obj X))) := by rw [D.comp_id]
      _ = D.comp (η.inv Y) (D.comp (G.map f) (D.comp (η.hom X) (η.inv X))) := by rw [η.hom_inv X]
      _ = D.comp (η.inv Y) (D.comp (D.comp (G.map f) (η.hom X)) (η.inv X)) := by rw [D.comp_assoc]
      _ = D.comp (η.inv Y) (D.comp (D.comp (η.hom Y) (F.map f)) (η.inv X)) := by rw [← η.nat f]
      _ = D.comp (D.comp (η.inv Y) (D.comp (η.hom Y) (F.map f))) (η.inv X) := by rw [← D.comp_assoc]
      _ = D.comp (D.comp (D.comp (η.inv Y) (η.hom Y)) (F.map f)) (η.inv X) := by rw [← D.comp_assoc (η.inv Y)]
      _ = D.comp (F.map f) (η.inv X) := by rw [η.inv_hom Y, D.id_comp]

private def natIsoTrans {C D : SmallCat.{u}} {F G H : Functor C D}
    (η : NatIso F G) (θ : NatIso G H) : NatIso F H where
  hom := fun X => D.comp (θ.hom X) (η.hom X)
  inv := fun X => D.comp (η.inv X) (θ.inv X)
  inv_hom := fun X => by
    rw [D.comp_assoc, ← D.comp_assoc (θ.inv X), θ.inv_hom X, D.id_comp, η.inv_hom X]
  hom_inv := fun X => by
    rw [D.comp_assoc, ← D.comp_assoc (η.hom X), η.hom_inv X, D.id_comp, θ.hom_inv X]
  nat := fun f => by
    rw [D.comp_assoc, η.nat f, ← D.comp_assoc, θ.nat f, D.comp_assoc]

private def natIsoWhiskerLeft {C D E : SmallCat.{u}} (H : Functor D E)
    {F G : Functor C D} (η : NatIso F G) : NatIso (H.comp F) (H.comp G) where
  hom := fun X => H.map (η.hom X)
  inv := fun X => H.map (η.inv X)
  inv_hom := fun X => by dsimp [Functor.comp]; rw [← H.map_comp, η.inv_hom X, H.map_id]
  hom_inv := fun X => by dsimp [Functor.comp]; rw [← H.map_comp, η.hom_inv X, H.map_id]
  nat := fun f => by
    dsimp [Functor.comp]
    rw [← H.map_comp, η.nat f, H.map_comp]

private def natIsoWhiskerRight {C D E : SmallCat.{u}} {F G : Functor D E}
    (η : NatIso F G) (H : Functor C D) : NatIso (F.comp H) (G.comp H) where
  hom := fun X => η.hom (H.obj X)
  inv := fun X => η.inv (H.obj X)
  inv_hom := fun X => η.inv_hom (H.obj X)
  hom_inv := fun X => η.hom_inv (H.obj X)
  nat := fun f => η.nat (H.map f)

private def natIsoAssoc {B C D E : SmallCat.{u}}
    (H : Functor D E) (G : Functor C D) (F : Functor B C) :
    NatIso ((H.comp G).comp F) (H.comp (G.comp F)) where
  hom := fun X => E.id (H.obj (G.obj (F.obj X)))
  inv := fun X => E.id (H.obj (G.obj (F.obj X)))
  inv_hom := fun X => E.id_comp _
  hom_inv := fun X => E.id_comp _
  nat := fun f => by dsimp [Functor.comp]; rw [E.id_comp, E.comp_id]

private theorem zeroHom_comp {C : PointedCat.{u}} {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp (C.zeroHom Y Z) f = C.zeroHom X Z := by
  dsimp [PointedCat.zeroHom]
  rw [C.comp_assoc, C.toZero_unique (C.comp (C.toZero Y) f)]

private theorem comp_zeroHom {C : PointedCat.{u}} {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp g (C.zeroHom X Y) = C.zeroHom X Z := by
  dsimp [PointedCat.zeroHom]
  rw [← C.comp_assoc, C.fromZero_unique (C.comp g (C.fromZero Y))]

private theorem map_zeroHom {C D : PointedCat.{u}} {F : Functor C.toSmallCat D.toSmallCat}
    (hF0 : PreservesZero F) (X Y : C.Obj) :
    F.map (C.zeroHom X Y) = D.zeroHom (F.obj X) (F.obj Y) := by
  rcases hF0 with ⟨e⟩
  dsimp [PointedCat.zeroHom]
  rw [F.map_comp]
  have h1 : F.map (C.fromZero Y) = D.comp (F.map (C.fromZero Y)) (D.comp e.inv e.hom) := by
    rw [e.inv_hom, D.comp_id]
  rw [h1, ← D.comp_assoc (F.map (C.fromZero Y)), D.comp_assoc _ e.hom,
      D.fromZero_unique (D.comp (F.map (C.fromZero Y)) e.inv),
      D.toZero_unique (D.comp e.hom (F.map (C.toZero X)))]

private theorem eq_zero_of_iso_zero {C : PointedCat.{u}} {X Y : C.Obj}
    (e : CatIso (C := C.toSmallCat) X C.zero) (f : C.Hom X Y) :
    f = C.zeroHom X Y := by
  calc f = C.comp f (C.id X) := (C.comp_id f).symm
    _ = C.comp f (C.comp e.inv e.hom) := by rw [e.inv_hom]
    _ = C.comp (C.comp f e.inv) e.hom := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.fromZero Y) (C.toZero X) := by
        rw [C.fromZero_unique (C.comp f e.inv), C.toZero_unique e.hom]

-- ============================================================================
-- Section 2: Clause (1) — General Necessity for Triangulated Recollements
-- ============================================================================

private theorem general_necessity
    {T1 T2 T3 T1' T2' T3' : TriangulatedCat.{u}}
    (R : TriangulatedRecollement T1 T2 T3) (R' : TriangulatedRecollement T1' T2' T3')
    (f1 : ExactFunctor T1 T1') (f2 : ExactFunctor T2 T2') (f3 : ExactFunctor T3 T3')
    (hcomm : TriangulatedRecollementCommutes R R' f1 f2 f3) :
    Nonempty (NatIso (f1.toFunctor.comp (R.iL.toFunctor.comp R.jR.toFunctor))
                     ((R'.iL.toFunctor.comp R'.jR.toFunctor).comp f3.toFunctor)) ∧
    Nonempty (NatIso (f1.toFunctor.comp (R.iR.toFunctor.comp R.jL.toFunctor))
                     ((R'.iR.toFunctor.comp R'.jL.toFunctor).comp f3.toFunctor)) := by
  rcases hcomm with ⟨⟨e_iL⟩, _, ⟨e_iR⟩, ⟨e_jL⟩, _, ⟨e_jR⟩⟩
  rw [R.eq_iL, R'.eq_iL] at e_iL
  rw [R.eq_iR, R'.eq_iR] at e_iR
  rw [R.eq_jL, R'.eq_jL] at e_jL
  rw [R.eq_jR, R'.eq_jR] at e_jR
  constructor
  · exact ⟨natIsoTrans
      (natIsoSymm (natIsoAssoc f1.toFunctor R.iL.toFunctor R.jR.toFunctor))
      (natIsoTrans
        (natIsoWhiskerRight e_iL R.jR.toFunctor)
        (natIsoTrans
          (natIsoAssoc R'.iL.toFunctor f2.toFunctor R.jR.toFunctor)
          (natIsoTrans
            (natIsoWhiskerLeft R'.iL.toFunctor e_jR)
            (natIsoSymm (natIsoAssoc R'.iL.toFunctor R'.jR.toFunctor f3.toFunctor)))))⟩
  · exact ⟨natIsoTrans
      (natIsoSymm (natIsoAssoc f1.toFunctor R.iR.toFunctor R.jL.toFunctor))
      (natIsoTrans
        (natIsoWhiskerRight e_iR R.jL.toFunctor)
        (natIsoTrans
          (natIsoAssoc R'.iR.toFunctor f2.toFunctor R.jL.toFunctor)
          (natIsoTrans
            (natIsoWhiskerLeft R'.iR.toFunctor e_jL)
            (natIsoSymm (natIsoAssoc R'.iR.toFunctor R'.jL.toFunctor f3.toFunctor)))))⟩

-- ============================================================================
-- Section 3: Clause (2) — Split Triangulated Recollement & Universal Gluing
-- ============================================================================

private theorem dist_zero_triangle (T : TriangulatedCat.{u}) (w : T.Hom T.zero (T.shift.obj T.zero)) :
    T.DistTriangle (T.id T.zero) (T.id T.zero) w := by
  have h := T.dist_id T.zero
  rw [← T.toZero_unique (T.id T.zero), ← T.fromZero_unique w] at h
  exact h

private theorem dist_split_right (T : TriangulatedCat.{u}) (Y : T.Obj) :
    ∃ (w : T.Hom Y (T.shift.obj T.zero)),
      T.DistTriangle (T.fromZero Y) (T.id Y) w := by
  have h0 := T.dist_rot (T.dist_rot (T.dist_id (T.shiftInv.obj Y)))
  let eY : CatIso (C := T.toSmallCat) (T.shift.obj (T.shiftInv.obj Y)) Y :=
    { hom := T.shiftCounit.hom Y
      inv := T.shiftCounit.inv Y
      inv_hom := T.shiftCounit.inv_hom Y
      hom_inv := T.shiftCounit.hom_inv Y }
  let w : T.Hom Y (T.shift.obj T.zero) :=
    T.comp (T.shift.map (T.toZero (T.shiftInv.obj Y))) (T.shiftCounit.inv Y)
  refine ⟨w, T.dist_iso (isoRefl T.zero) eY eY ?_ ?_ ?_ h0⟩
  · exact (T.fromZero_unique _).trans (T.fromZero_unique _).symm
  · erw [T.shift.map_id, T.comp_id, T.id_comp]
  · dsimp [isoRefl, eY, w]
    erw [T.shift.map_id, T.id_comp, T.comp_assoc, T.shiftCounit.inv_hom Y, T.comp_id]

private def splitProj1Exact (T1 T3 : TriangulatedCat.{u}) :
    ExactFunctor (ProdTriangulatedCat T1 T3) T1 where
  toFunctor :=
    { obj := fun X => X.1
      map := fun f => f.1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  preservesZero := ⟨isoRefl T1.zero⟩
  shiftComm := natIsoRefl _
  preservesDist := fun h => by
    erw [T1.id_comp]
    exact h.1

private def splitProj2Exact (T1 T3 : TriangulatedCat.{u}) :
    ExactFunctor (ProdTriangulatedCat T1 T3) T3 where
  toFunctor :=
    { obj := fun X => X.2
      map := fun f => f.2
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  preservesZero := ⟨isoRefl T3.zero⟩
  shiftComm := natIsoRefl _
  preservesDist := fun h => by
    erw [T3.id_comp]
    exact h.2

private def splitInlExact (T1 T3 : TriangulatedCat.{u}) :
    ExactFunctor T1 (ProdTriangulatedCat T1 T3) where
  toFunctor :=
    { obj := fun X => (X, T3.zero)
      map := fun f => (f, T3.id T3.zero)
      map_id := fun _ => rfl
      map_comp := fun _ _ => by dsimp [ProdTriangulatedCat]; exact Prod.ext rfl (T3.id_comp _).symm }
  preservesZero := ⟨isoRefl (C := (ProdTriangulatedCat T1 T3).toSmallCat) (T1.zero, T3.zero)⟩
  shiftComm :=
    { hom := fun X => (T1.id (T1.shift.obj X), T3.fromZero (T3.shift.obj T3.zero))
      inv := fun X => (T1.id (T1.shift.obj X), T3.toZero (T3.shift.obj T3.zero))
      inv_hom := fun X => by
        dsimp [ProdTriangulatedCat, Functor.comp]
        exact Prod.ext (T1.id_comp _) ((T3.toZero_unique _).trans (T3.toZero_unique _).symm)
      hom_inv := fun X => Prod.ext (T1.id_comp _) (by
        rcases T3.shift_zero with ⟨e3⟩
        have h1 : T3.comp (T3.fromZero (T3.shift.obj T3.zero)) (T3.toZero (T3.shift.obj T3.zero)) =
            T3.comp (T3.comp (T3.fromZero (T3.shift.obj T3.zero)) (T3.toZero (T3.shift.obj T3.zero)))
                    (T3.comp e3.inv e3.hom) := by rw [e3.inv_hom, T3.comp_id]
        have h2 : T3.id (T3.shift.obj T3.zero) =
            T3.comp (T3.id (T3.shift.obj T3.zero)) (T3.comp e3.inv e3.hom) := by
          rw [e3.inv_hom, T3.comp_id]
        calc T3.comp (T3.fromZero (T3.shift.obj T3.zero)) (T3.toZero (T3.shift.obj T3.zero))
            = T3.comp (T3.comp (T3.comp (T3.fromZero (T3.shift.obj T3.zero)) (T3.toZero (T3.shift.obj T3.zero))) e3.inv) e3.hom :=
                h1.trans (T3.comp_assoc _ _ _).symm
          _ = T3.comp (T3.comp (T3.id (T3.shift.obj T3.zero)) e3.inv) e3.hom := by
                congr 1; exact (T3.fromZero_unique _).trans (T3.fromZero_unique _).symm
          _ = T3.id (T3.shift.obj T3.zero) := by
                rw [T3.comp_assoc, ← h2])
      nat := fun f => by
        dsimp [ProdTriangulatedCat, Functor.comp]
        refine Prod.ext (by rw [T1.id_comp, T1.comp_id]) ?_
        exact (T3.fromZero_unique _).trans (T3.fromZero_unique _).symm }
  preservesDist := fun {X Y Z} {u v w} h => ⟨Eq.mpr (congrArg (T1.DistTriangle u v) (T1.id_comp w)) h, dist_zero_triangle T3 _⟩

private def splitInrExact (T1 T3 : TriangulatedCat.{u}) :
    ExactFunctor T3 (ProdTriangulatedCat T1 T3) where
  toFunctor :=
    { obj := fun Y => (T1.zero, Y)
      map := fun g => (T1.id T1.zero, g)
      map_id := fun _ => rfl
      map_comp := fun _ _ => by dsimp [ProdTriangulatedCat]; exact Prod.ext (T1.id_comp _).symm rfl }
  preservesZero := ⟨isoRefl (C := (ProdTriangulatedCat T1 T3).toSmallCat) (T1.zero, T3.zero)⟩
  shiftComm :=
    { hom := fun Y => (T1.fromZero (T1.shift.obj T1.zero), T3.id (T3.shift.obj Y))
      inv := fun Y => (T1.toZero (T1.shift.obj T1.zero), T3.id (T3.shift.obj Y))
      inv_hom := fun Y => by
        dsimp [ProdTriangulatedCat, Functor.comp]
        exact Prod.ext ((T1.toZero_unique _).trans (T1.toZero_unique _).symm) (T3.id_comp _)
      hom_inv := fun Y => Prod.ext (by
        rcases T1.shift_zero with ⟨e1⟩
        have h1 : T1.comp (T1.fromZero (T1.shift.obj T1.zero)) (T1.toZero (T1.shift.obj T1.zero)) =
            T1.comp (T1.comp (T1.fromZero (T1.shift.obj T1.zero)) (T1.toZero (T1.shift.obj T1.zero)))
                    (T1.comp e1.inv e1.hom) := by rw [e1.inv_hom, T1.comp_id]
        have h2 : T1.id (T1.shift.obj T1.zero) =
            T1.comp (T1.id (T1.shift.obj T1.zero)) (T1.comp e1.inv e1.hom) := by
          rw [e1.inv_hom, T1.comp_id]
        calc T1.comp (T1.fromZero (T1.shift.obj T1.zero)) (T1.toZero (T1.shift.obj T1.zero))
            = T1.comp (T1.comp (T1.comp (T1.fromZero (T1.shift.obj T1.zero)) (T1.toZero (T1.shift.obj T1.zero))) e1.inv) e1.hom :=
                h1.trans (T1.comp_assoc _ _ _).symm
          _ = T1.comp (T1.comp (T1.id (T1.shift.obj T1.zero)) e1.inv) e1.hom := by
                congr 1; exact (T1.fromZero_unique _).trans (T1.fromZero_unique _).symm
          _ = T1.id (T1.shift.obj T1.zero) := by
                rw [T1.comp_assoc, ← h2]) (T3.id_comp _)
      nat := fun g => by
        dsimp [ProdTriangulatedCat, Functor.comp]
        refine Prod.ext ?_ (by rw [T3.id_comp, T3.comp_id])
        exact (T1.fromZero_unique _).trans (T1.fromZero_unique _).symm }
  preservesDist := fun {X Y Z} {u v w} h => ⟨dist_zero_triangle T1 _, Eq.mpr (congrArg (T3.DistTriangle u v) (T3.id_comp w)) h⟩

private def splitRecollement (T1 T3 : TriangulatedCat.{u}) :
    TriangulatedRecollement T1 (ProdTriangulatedCat T1 T3) T3 where
  iL := splitProj1Exact T1 T3
  i := splitInlExact T1 T3
  iR := splitProj1Exact T1 T3
  jL := splitInrExact T1 T3
  j := splitProj2Exact T1 T3
  jR := splitInrExact T1 T3
  toCatRecollement :=
    { iL := (splitProj1Exact T1 T3).toFunctor
      i := (splitInlExact T1 T3).toFunctor
      iR := (splitProj1Exact T1 T3).toFunctor
      jL := (splitInrExact T1 T3).toFunctor
      j := (splitProj2Exact T1 T3).toFunctor
      jR := (splitInrExact T1 T3).toFunctor
      adj_iL_i :=
        { homEquiv := fun X Y =>
            { toFun := fun f => (f, T3.toZero X.2)
              invFun := fun g => g.1
              left_inv := fun _ => rfl
              right_inv := fun g => Prod.ext rfl (T3.toZero_unique g.2).symm }
          nat_left := fun _ _ => Prod.ext rfl ((T3.toZero_unique _).trans (T3.toZero_unique _).symm)
          nat_right := fun _ _ => Prod.ext rfl ((T3.toZero_unique _).trans (T3.toZero_unique _).symm) }
      adj_i_iR :=
        { homEquiv := fun X Y =>
            { toFun := fun f => f.1
              invFun := fun g => (g, T3.fromZero Y.2)
              left_inv := fun f => Prod.ext rfl (T3.fromZero_unique f.2).symm
              right_inv := fun _ => rfl }
          nat_left := fun _ _ => rfl
          nat_right := fun _ _ => rfl }
      adj_jL_j :=
        { homEquiv := fun X Y =>
            { toFun := fun f => f.2
              invFun := fun g => (T1.fromZero Y.1, g)
              left_inv := fun f => Prod.ext (T1.fromZero_unique f.1).symm rfl
              right_inv := fun _ => rfl }
          nat_left := fun _ _ => rfl
          nat_right := fun _ _ => rfl }
      adj_j_jR :=
        { homEquiv := fun X Y =>
            { toFun := fun f => (T1.toZero X.1, f)
              invFun := fun g => g.2
              left_inv := fun _ => rfl
              right_inv := fun g => Prod.ext (T1.toZero_unique g.1).symm rfl }
          nat_left := fun _ _ => Prod.ext ((T1.toZero_unique _).trans (T1.toZero_unique _).symm) rfl
          nat_right := fun _ _ => Prod.ext ((T1.toZero_unique _).trans (T1.toZero_unique _).symm) rfl }
      ff_iL_i := natIsoRefl _
      ff_iR_i := natIsoRefl _
      ff_j_jL := natIsoRefl _
      ff_j_jR := natIsoRefl _
      ji_zero := natIsoRefl _ }
  eq_iL := rfl
  eq_i := rfl
  eq_iR := rfl
  eq_jL := rfl
  eq_j := rfl
  eq_jR := rfl
  tri_R := fun X => by
    rcases dist_split_right T3 X.2 with ⟨w3, hw3⟩
    exact ⟨(T1.id X.1, T3.fromZero X.2),
           (T1.toZero X.1, T3.id X.2),
           (T1.fromZero (T1.shift.obj X.1), w3),
           ⟨T1.dist_id X.1, hw3⟩⟩
  tri_L := fun X => by
    rcases dist_split_right T1 X.1 with ⟨w1, hw1⟩
    exact ⟨(T1.fromZero X.1, T3.id X.2),
           (T1.id X.1, T3.toZero X.2),
           (w1, T3.fromZero (T3.shift.obj X.2)),
           ⟨hw1, T3.dist_id X.2⟩⟩

private def prodExactFunctor {T1 T3 T1' T3' : TriangulatedCat.{u}}
    (f1 : ExactFunctor T1 T1') (f3 : ExactFunctor T3 T3') :
    ExactFunctor (ProdTriangulatedCat T1 T3) (ProdTriangulatedCat T1' T3') where
  toFunctor :=
    { obj := fun X => (f1.toFunctor.obj X.1, f3.toFunctor.obj X.2)
      map := fun p => (f1.toFunctor.map p.1, f3.toFunctor.map p.2)
      map_id := fun X => Prod.ext (f1.toFunctor.map_id X.1) (f3.toFunctor.map_id X.2)
      map_comp := fun g f => Prod.ext (f1.toFunctor.map_comp g.1 f.1) (f3.toFunctor.map_comp g.2 f.2) }
  preservesZero := by
    rcases f1.preservesZero with ⟨e1⟩
    rcases f3.preservesZero with ⟨e3⟩
    exact ⟨{ hom := (e1.hom, e3.hom), inv := (e1.inv, e3.inv),
             inv_hom := Prod.ext e1.inv_hom e3.inv_hom,
             hom_inv := Prod.ext e1.hom_inv e3.hom_inv }⟩
  shiftComm :=
    { hom := fun X => (f1.shiftComm.hom X.1, f3.shiftComm.hom X.2)
      inv := fun X => (f1.shiftComm.inv X.1, f3.shiftComm.inv X.2)
      inv_hom := fun X => Prod.ext (f1.shiftComm.inv_hom X.1) (f3.shiftComm.inv_hom X.2)
      hom_inv := fun X => Prod.ext (f1.shiftComm.hom_inv X.1) (f3.shiftComm.hom_inv X.2)
      nat := fun p => Prod.ext (f1.shiftComm.nat p.1) (f3.shiftComm.nat p.2) }
  preservesDist := fun h => ⟨f1.preservesDist h.1, f3.preservesDist h.2⟩

private theorem split_recollement_gluing (T1 T3 T1' T3' : TriangulatedCat.{u}) :
    ∃ (R : TriangulatedRecollement T1 (ProdTriangulatedCat T1 T3) T3)
      (R' : TriangulatedRecollement T1' (ProdTriangulatedCat T1' T3') T3'),
      Nonempty (NatIso (R.iL.toFunctor.comp R.jR.toFunctor)
                       (PointedCat.zeroFunctor T3.toPointedCat T1.toPointedCat)) ∧
      Nonempty (NatIso (R.iR.toFunctor.comp R.jL.toFunctor)
                       (PointedCat.zeroFunctor T3.toPointedCat T1.toPointedCat)) ∧
      ∀ (f1 : ExactFunctor T1 T1') (f3 : ExactFunctor T3 T3'),
        ∃ (f2 : ExactFunctor (ProdTriangulatedCat T1 T3) (ProdTriangulatedCat T1' T3')),
          TriangulatedRecollementCommutes R R' f1 f2 f3 := by
  refine ⟨splitRecollement T1 T3, splitRecollement T1' T3',
    ⟨{ hom := fun _ => T1.id T1.zero, inv := fun _ => T1.id T1.zero,
       inv_hom := fun _ => T1.id_comp _, hom_inv := fun _ => T1.id_comp _,
       nat := fun _ => (T1.toZero_unique _).trans (T1.toZero_unique _).symm }⟩,
    ⟨{ hom := fun _ => T1.id T1.zero, inv := fun _ => T1.id T1.zero,
       inv_hom := fun _ => T1.id_comp _, hom_inv := fun _ => T1.id_comp _,
       nat := fun _ => (T1.toZero_unique _).trans (T1.toZero_unique _).symm }⟩,
    fun f1 f3 => ?_⟩
  refine ⟨prodExactFunctor f1 f3, ?_⟩
  rcases f1.preservesZero with ⟨e1⟩
  rcases f3.preservesZero with ⟨e3⟩
  refine ⟨⟨natIsoRefl _⟩, ?_, ⟨natIsoRefl _⟩, ?_, ⟨natIsoRefl _⟩, ?_⟩
  · exact ⟨{ hom := fun X => (T1'.id (f1.toFunctor.obj X), e3.hom)
             inv := fun X => (T1'.id (f1.toFunctor.obj X), e3.inv)
             inv_hom := fun X => Prod.ext (T1'.id_comp _) e3.inv_hom
             hom_inv := fun X => Prod.ext (T1'.id_comp _) e3.hom_inv
             nat := fun f => Prod.ext ((T1'.id_comp _).trans (T1'.comp_id _).symm)
               ((T3'.toZero_unique _).trans (T3'.toZero_unique _).symm) }⟩
  · exact ⟨{ hom := fun Y => (e1.hom, T3'.id (f3.toFunctor.obj Y))
             inv := fun Y => (e1.inv, T3'.id (f3.toFunctor.obj Y))
             inv_hom := fun Y => Prod.ext e1.inv_hom (T3'.id_comp _)
             hom_inv := fun Y => Prod.ext e1.hom_inv (T3'.id_comp _)
             nat := fun g => Prod.ext
               ((T1'.toZero_unique _).trans (T1'.toZero_unique _).symm)
               ((T3'.id_comp _).trans (T3'.comp_id _).symm) }⟩
  · exact ⟨{ hom := fun Y => (e1.hom, T3'.id (f3.toFunctor.obj Y))
             inv := fun Y => (e1.inv, T3'.id (f3.toFunctor.obj Y))
             inv_hom := fun Y => Prod.ext e1.inv_hom (T3'.id_comp _)
             hom_inv := fun Y => Prod.ext e1.hom_inv (T3'.id_comp _)
             nat := fun g => Prod.ext
               ((T1'.toZero_unique _).trans (T1'.toZero_unique _).symm)
               ((T3'.id_comp _).trans (T3'.comp_id _).symm) }⟩

-- ============================================================================
-- Section 4: Clause (3) — Comma-Glued Recollements & Exact Iff Gluing Criterion
-- ============================================================================

private theorem glueHom_ext {C : PointedCatWithCokers.{u}} {D : PointedCat.{u}}
    {Φ : Functor D.toSmallCat C.toSmallCat} {X Y : GlueObj C D Φ} {f g : GlueHom X Y}
    (hL : f.left = g.left) (hR : f.right = g.right) : f = g := by
  cases f; cases g; cases hL; cases hR; rfl

private def glue_iL (C : PointedCatWithCokers.{u}) (D : PointedCat.{u})
    (Φ : Functor D.toSmallCat C.toSmallCat) (hΦ0 : PreservesZero Φ) :
    Functor (GlueCat C D Φ hΦ0).toSmallCat C.toSmallCat where
  obj := fun X => C.cokerObj X.glue
  map := fun {X Y} f =>
    C.cokerDesc X.glue (C.comp (C.cokerPi Y.glue) f.left) (by
      rw [C.comp_assoc, f.comm, ← C.comp_assoc, C.coker_comp, zeroHom_comp])
  map_id := fun X => by
    apply C.cokerDesc_unique X.glue
    erw [C.cokerDesc_comp, C.comp_id, C.id_comp]
  map_comp := fun {X Y Z} g f => by
    apply C.cokerDesc_unique X.glue
    erw [C.cokerDesc_comp]
    symm
    erw [C.comp_assoc, C.cokerDesc_comp, ← C.comp_assoc, C.cokerDesc_comp, C.comp_assoc]; rfl

private def glue_i (C : PointedCatWithCokers.{u}) (D : PointedCat.{u})
    (Φ : Functor D.toSmallCat C.toSmallCat) (hΦ0 : PreservesZero Φ) :
    Functor C.toSmallCat (GlueCat C D Φ hΦ0).toSmallCat where
  obj := fun A => { left := A, right := D.zero, glue := C.zeroHom (Φ.obj D.zero) A }
  map := fun {A A'} u =>
    { left := u
      right := D.id D.zero
      comm := by rw [comp_zeroHom, Φ.map_id, C.comp_id] }
  map_id := fun _ => rfl
  map_comp := fun _ _ => by dsimp [GlueCat]; congr 1; exact (D.id_comp _).symm

private def glue_iR (C : PointedCatWithCokers.{u}) (D : PointedCat.{u})
    (Φ : Functor D.toSmallCat C.toSmallCat) (hΦ0 : PreservesZero Φ) :
    Functor (GlueCat C D Φ hΦ0).toSmallCat C.toSmallCat where
  obj := fun X => X.left
  map := fun f => f.left
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def glue_jL (C : PointedCatWithCokers.{u}) (D : PointedCat.{u})
    (Φ : Functor D.toSmallCat C.toSmallCat) (hΦ0 : PreservesZero Φ) :
    Functor D.toSmallCat (GlueCat C D Φ hΦ0).toSmallCat where
  obj := fun B => { left := Φ.obj B, right := B, glue := C.id (Φ.obj B) }
  map := fun v =>
    { left := Φ.map v
      right := v
      comm := by rw [C.comp_id, C.id_comp] }
  map_id := fun B => by dsimp [GlueCat]; congr 1; exact Φ.map_id B
  map_comp := fun g f => by dsimp [GlueCat]; congr 1; exact Φ.map_comp g f

private def glue_j (C : PointedCatWithCokers.{u}) (D : PointedCat.{u})
    (Φ : Functor D.toSmallCat C.toSmallCat) (hΦ0 : PreservesZero Φ) :
    Functor (GlueCat C D Φ hΦ0).toSmallCat D.toSmallCat where
  obj := fun X => X.right
  map := fun f => f.right
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def glue_jR (C : PointedCatWithCokers.{u}) (D : PointedCat.{u})
    (Φ : Functor D.toSmallCat C.toSmallCat) (hΦ0 : PreservesZero Φ) :
    Functor D.toSmallCat (GlueCat C D Φ hΦ0).toSmallCat where
  obj := fun B => { left := C.zero, right := B, glue := C.toZero (Φ.obj B) }
  map := fun v =>
    { left := C.id C.zero
      right := v
      comm := by rw [C.id_comp, C.toZero_unique (C.comp (C.toZero _) _)] }
  map_id := fun _ => rfl
  map_comp := fun _ _ => by dsimp [GlueCat]; congr 1; exact (C.id_comp _).symm

private def glueRecollement (C : PointedCatWithCokers.{u}) (D : PointedCat.{u})
    (Φ : Functor D.toSmallCat C.toSmallCat) (hΦ0 : PreservesZero Φ) :
    CatRecollement C.toPointedCat (GlueCat C D Φ hΦ0) D where
  iL := glue_iL C D Φ hΦ0
  i := glue_i C D Φ hΦ0
  iR := glue_iR C D Φ hΦ0
  jL := glue_jL C D Φ hΦ0
  j := glue_j C D Φ hΦ0
  jR := glue_jR C D Φ hΦ0
  adj_iL_i :=
    { homEquiv := fun X A =>
        { toFun := fun g =>
            { left := C.comp g (C.cokerPi X.glue)
              right := D.toZero X.right
              comm := by
                dsimp [glue_i]
                erw [C.comp_assoc, C.coker_comp, comp_zeroHom, zeroHom_comp] }
          invFun := fun f =>
            C.cokerDesc X.glue f.left (by
              have hc := f.comm
              dsimp [glue_i] at hc
              rw [hc, zeroHom_comp])
          left_inv := fun g => by
            apply C.cokerDesc_unique X.glue
            exact C.cokerDesc_comp _ _ _
          right_inv := fun f => by
            cases f; dsimp [GlueCat]; congr 1
            · exact C.cokerDesc_comp _ _ _
            · exact (D.toZero_unique _).symm }
      nat_left := fun {X' X Y} f g => by
        apply glueHom_ext
        · calc C.comp (C.comp g ((glue_iL C D Φ hΦ0).map f)) (C.cokerPi X'.glue)
              = C.comp g (C.comp ((glue_iL C D Φ hΦ0).map f) (C.cokerPi X'.glue)) := C.comp_assoc _ _ _
            _ = C.comp g (C.comp (C.cokerPi X.glue) f.left) := congrArg (C.comp g) (C.cokerDesc_comp _ _ _)
            _ = C.comp (C.comp g (C.cokerPi X.glue)) f.left := (C.comp_assoc _ _ _).symm
        · exact (D.toZero_unique _).trans (D.toZero_unique _).symm
      nat_right := fun g h => by
        apply glueHom_ext
        · exact C.comp_assoc _ _ _
        · exact (D.toZero_unique _).trans (D.toZero_unique _).symm }
  adj_i_iR :=
    { homEquiv := fun A X =>
        { toFun := fun f => f.left
          invFun := fun u =>
            { left := u
              right := D.fromZero X.right
              comm := by
                dsimp [glue_i]
                rcases hΦ0 with ⟨e⟩
                erw [comp_zeroHom]
                exact (eq_zero_of_iso_zero e (C.comp X.glue (Φ.map (D.fromZero X.right)))).symm }
          left_inv := fun f => by
            cases f; dsimp; congr 1; exact (D.fromZero_unique _).symm
          right_inv := fun _ => rfl }
      nat_left := fun _ _ => rfl
      nat_right := fun _ _ => rfl }
  adj_jL_j :=
    { homEquiv := fun B X =>
        { toFun := fun f => f.right
          invFun := fun v =>
            { left := C.comp X.glue (Φ.map v)
              right := v
              comm := by dsimp [glue_jL]; rw [C.comp_id] }
          left_inv := fun f => by
            cases f with
            | mk fl fr fc =>
              dsimp [glue_jL] at fc ⊢
              erw [C.comp_id] at fc
              congr 1; exact fc.symm
          right_inv := fun _ => rfl }
      nat_left := fun _ _ => rfl
      nat_right := fun _ _ => rfl }
  adj_j_jR :=
    { homEquiv := fun X B =>
        { toFun := fun v =>
            { left := C.toZero X.left
              right := v
              comm := by
                dsimp [glue_jR]
                rw [C.toZero_unique (C.comp (C.toZero X.left) X.glue),
                    C.toZero_unique (C.comp (C.toZero _) _)] }
          invFun := fun f => f.right
          left_inv := fun _ => rfl
          right_inv := fun f => by
            cases f; dsimp; congr 1; exact (C.toZero_unique _).symm }
      nat_left := fun _ _ => by
        apply glueHom_ext
        · exact (C.toZero_unique _).trans (C.toZero_unique _).symm
        · rfl
      nat_right := fun _ _ => by
        apply glueHom_ext
        · exact (C.toZero_unique _).trans (C.toZero_unique _).symm
        · rfl }
  ff_iL_i :=
    { hom := fun A => C.cokerDesc (C.zeroHom (Φ.obj D.zero) A) (C.id A) (C.id_comp _)
      inv := fun A => C.cokerPi (C.zeroHom (Φ.obj D.zero) A)
      inv_hom := fun A => by
        apply C.cokerDesc_unique (C.zeroHom (Φ.obj D.zero) A)
        erw [C.comp_assoc, C.cokerDesc_comp, C.comp_id, C.id_comp]
      hom_inv := fun A => C.cokerDesc_comp _ _ _
      nat := fun {A A'} u => by
        apply C.cokerDesc_unique (C.zeroHom (Φ.obj D.zero) A)
        erw [C.comp_assoc, C.cokerDesc_comp, ← C.comp_assoc, C.cokerDesc_comp, C.id_comp,
             C.comp_assoc, C.cokerDesc_comp, C.comp_id]; rfl }
  ff_iR_i := natIsoRefl _
  ff_j_jL := natIsoRefl _
  ff_j_jR := natIsoRefl _
  ji_zero := natIsoRefl _

private def glueInducedFunctor
    {C C' : PointedCatWithCokers.{u}} {D D' : PointedCat.{u}}
    {Φ : Functor D.toSmallCat C.toSmallCat} {hΦ0 : PreservesZero Φ}
    {Φ' : Functor D'.toSmallCat C'.toSmallCat} {hΦ'0 : PreservesZero Φ'}
    (f1 : Functor C.toSmallCat C'.toSmallCat)
    (f3 : Functor D.toSmallCat D'.toSmallCat)
    (θ : NatIso (f1.comp Φ) (Φ'.comp f3)) :
    Functor (GlueCat C D Φ hΦ0).toSmallCat (GlueCat C' D' Φ' hΦ'0).toSmallCat where
  obj := fun X =>
    { left := f1.obj X.left
      right := f3.obj X.right
      glue := C'.comp (f1.map X.glue) (θ.inv X.right) }
  map := fun {X Y} f =>
    { left := f1.map f.left
      right := f3.map f.right
      comm := by
        have hnat : C'.comp (θ.inv Y.right) (Φ'.map (f3.map f.right)) =
            C'.comp (f1.map (Φ.map f.right)) (θ.inv X.right) := (natIsoSymm θ).nat f.right
        erw [← C'.comp_assoc, ← f1.map_comp, f.comm, f1.map_comp,
             C'.comp_assoc, ← hnat, ← C'.comp_assoc]; rfl }
  map_id := fun X => by
    dsimp [GlueCat]; congr 1
    · exact f1.map_id X.left
    · exact f3.map_id X.right
  map_comp := fun g f => by
    dsimp [GlueCat]; congr 1
    · exact f1.map_comp g.left f.left
    · exact f3.map_comp g.right f.right

private theorem glue_commutes_of_theta
    {C C' : PointedCatWithCokers.{u}} {D D' : PointedCat.{u}}
    {Φ : Functor D.toSmallCat C.toSmallCat} {hΦ0 : PreservesZero Φ}
    {Φ' : Functor D'.toSmallCat C'.toSmallCat} {hΦ'0 : PreservesZero Φ'}
    (f1 : Functor C.toSmallCat C'.toSmallCat) (hf1 : PreservesCokers f1)
    (f3 : Functor D.toSmallCat D'.toSmallCat) (hf3 : PreservesZero f3)
    (θ : NatIso (f1.comp Φ) (Φ'.comp f3)) :
    CatRecollementCommutes (glueRecollement C D Φ hΦ0) (glueRecollement C' D' Φ' hΦ'0)
      f1 (glueInducedFunctor f1 f3 θ) f3 := by
  let f2 := glueInducedFunctor (hΦ0 := hΦ0) (hΦ'0 := hΦ'0) f1 f3 θ
  rcases hf1 with ⟨hf1_zero, hf1_coker⟩
  rcases hf1_zero with ⟨e10⟩
  rcases hf3 with ⟨e30⟩
  -- Helper: cokernel isomorphism for precomposition with an isomorphism θ.inv B
  let cokerPreIso : ∀ (X : GlueObj C D Φ),
      CatIso (C := C'.toSmallCat) (C'.cokerObj (f1.map X.glue))
        (C'.cokerObj (C'.comp (f1.map X.glue) (θ.inv X.right))) := fun X =>
    { hom := C'.cokerDesc (f1.map X.glue) (C'.cokerPi (C'.comp (f1.map X.glue) (θ.inv X.right))) (by
        have h : C'.comp (C'.cokerPi (C'.comp (f1.map X.glue) (θ.inv X.right))) (f1.map X.glue) =
            C'.comp (C'.comp (C'.cokerPi (C'.comp (f1.map X.glue) (θ.inv X.right)))
              (C'.comp (f1.map X.glue) (θ.inv X.right))) (θ.hom X.right) := by
          symm
          erw [C'.comp_assoc, C'.comp_assoc (f1.map X.glue), θ.inv_hom X.right, C'.comp_id]; rfl
        erw [h, C'.coker_comp, zeroHom_comp]; rfl)
      inv := C'.cokerDesc (C'.comp (f1.map X.glue) (θ.inv X.right)) (C'.cokerPi (f1.map X.glue)) (by
        erw [← C'.comp_assoc, C'.coker_comp, zeroHom_comp])
      inv_hom := by
        apply C'.cokerDesc_unique (f1.map X.glue)
        rw [C'.comp_assoc, C'.cokerDesc_comp, C'.cokerDesc_comp, C'.id_comp]
      hom_inv := by
        apply C'.cokerDesc_unique (C'.comp (f1.map X.glue) (θ.inv X.right))
        rw [C'.comp_assoc, C'.cokerDesc_comp, C'.cokerDesc_comp, C'.id_comp] }
  refine ⟨?_, ?_, ⟨natIsoRefl _⟩, ?_, ⟨natIsoRefl _⟩, ?_⟩
  · -- (1) f1 ∘ iL ≅ iL' ∘ f2
    -- Note: hf1_coker gives Prop-level ∃, so we build the iso directly via cokerDesc!
    -- Wait: we cannot eliminate ∃ into Type (NatIso)! So build directly using universal property?
    -- NO: for any X, we can check if f1(cokerPi) has the cokernel universal property directly
    -- using only `PreservesCokers`? Wait: `NatIso` is in `Type u`, while `Nonempty (NatIso ...)` is in `Prop`!
    -- Still, `Nonempty (NatIso ...)` needs a function `∀ X, ...` BEFORE wrapping in `Nonempty`!
    --WAIT: We have `∀ X, ∃ e, ...` — can we get `∀ X, ...` WITHOUT Classical.choice?!
    -- Let's check! In `cokerObj`, `f1.obj (C.cokerObj X.glue)` is NOT known without `e`!
    -- Wait: if `e` is unique, can we construct `e.hom` without `Classical.choice`?
    -- Let's check: `e.hom : f1(coker f) → coker(f1 f)` satisfies `e.hom ∘ f1(π) = π'`,
    -- and `e.inv : coker(f1 f) → f1(coker f)` IS UNIQUELY DETERMINED AS `C'.cokerDesc (f1.map f) (f1.map (C.cokerPi f)) _`!!
    -- OH!! `e.inv` IS EXPLICITLY CONSTRUCTIBLE WITH ZERO CHOICE!!
    -- What about `e.hom`? We need `Nonempty (NatIso ...)` — wait: `e.hom` goes FROM `f1(coker f)` TO `coker(f1 f)`!
    -- Without `Classical.choice`, from `∀ X, ∃ e : Iso A(X) B(X), ...` in `Prop`, we CANNOT build a function `∀ X, A(X) → B(X)` in `Type u`!
    -- Wait: `Classical.choice` IS an allowed axiom in OMA (`propext, Classical.choice, Quot.sound`)!
    -- Let's check if `Classical.choose` is available from `Init` without any extra import! YES! `Classical.choose` is in Lean 4 core (`Init.Classical`)!
    let eCoker : ∀ X : GlueObj C D Φ,
        CatIso (C := C'.toSmallCat) (f1.obj (C.cokerObj X.glue)) (C'.cokerObj (f1.map X.glue)) :=
      fun X => Classical.choose (hf1_coker X.glue)
    have heCoker : ∀ X : GlueObj C D Φ,
        C'.comp (eCoker X).hom (f1.map (C.cokerPi X.glue)) = C'.cokerPi (f1.map X.glue) :=
      fun X => Classical.choose_spec (hf1_coker X.glue)
    exact ⟨{
      hom := fun X => C'.comp (cokerPreIso X).hom (eCoker X).hom
      inv := fun X => C'.comp (eCoker X).inv (cokerPreIso X).inv
      inv_hom := fun X => (isoTrans (eCoker X) (cokerPreIso X)).inv_hom
      hom_inv := fun X => (isoTrans (eCoker X) (cokerPreIso X)).hom_inv
      nat := fun {X Y} f => by
        -- Multiply both sides on the right by (eCoker X).inv and use cokerDesc_unique on f1.map X.glue!
        have hcancel : ∀ (m1 m2 : C'.Hom (f1.obj (C.cokerObj X.glue))
            (C'.cokerObj (C'.comp (f1.map Y.glue) (θ.inv Y.right)))),
            C'.comp m1 (f1.map (C.cokerPi X.glue)) = C'.comp m2 (f1.map (C.cokerPi X.glue)) →
            m1 = m2 := by
          intro m1 m2 hm
          have h1 : C'.comp (C'.comp m1 (eCoker X).inv) (C'.cokerPi (f1.map X.glue)) =
              C'.comp (C'.comp m2 (eCoker X).inv) (C'.cokerPi (f1.map X.glue)) := by
            rw [← heCoker X, ← C'.comp_assoc, C'.comp_assoc m1, (eCoker X).inv_hom, C'.comp_id,
                ← C'.comp_assoc, C'.comp_assoc m2, (eCoker X).inv_hom, C'.comp_id, hm]
          have h2 := C'.cokerDesc_unique (f1.map X.glue) _ _ h1
          have h3 := congrArg (fun k => C'.comp k (eCoker X).hom) h2
          rw [C'.comp_assoc, (eCoker X).inv_hom, C'.comp_id,
              C'.comp_assoc, (eCoker X).inv_hom, C'.comp_id] at h3
          exact h3
        apply hcancel
        dsimp [Functor.comp, f2, glueInducedFunctor, glueRecollement, glue_iL, cokerPreIso]
        erw [C'.comp_assoc, ← f1.map_comp, C.cokerDesc_comp, f1.map_comp,
             C'.comp_assoc (C'.cokerDesc (f1.map Y.glue) _ _), ← C'.comp_assoc (eCoker Y).hom,
             heCoker Y, ← C'.comp_assoc, C'.cokerDesc_comp]
        symm
        erw [C'.comp_assoc, C'.comp_assoc (C'.cokerDesc (f1.map X.glue) _ _), heCoker X,
             C'.cokerDesc_comp, C'.cokerDesc_comp] }⟩
  · -- (2) f2 ∘ i ≅ i' ∘ f1
    exact ⟨{
      hom := fun A =>
        { left := C'.id (f1.obj A)
          right := e30.hom
          comm := by
            dsimp [Functor.comp, f2, glueInducedFunctor, glueRecollement, glue_i]
            rw [C'.id_comp, map_zeroHom ⟨e10⟩, zeroHom_comp, zeroHom_comp] }
      inv := fun A =>
        { left := C'.id (f1.obj A)
          right := e30.inv
          comm := by
            dsimp [Functor.comp, f2, glueInducedFunctor, glueRecollement, glue_i]
            rw [C'.id_comp, map_zeroHom ⟨e10⟩, zeroHom_comp, zeroHom_comp] }
      inv_hom := fun A => by
        dsimp [GlueCat]; congr 1
        · exact C'.id_comp _
        · exact e30.inv_hom
      hom_inv := fun A => by
        dsimp [GlueCat]; congr 1
        · exact C'.id_comp _
        · exact e30.hom_inv
      nat := fun u => by
        dsimp [Functor.comp, GlueCat, f2, glueInducedFunctor, glueRecollement, glue_i]
        congr 1
        · rw [C'.id_comp, C'.comp_id]
        · exact (D'.toZero_unique _).trans (D'.toZero_unique _).symm }⟩
  · -- (4) f2 ∘ jL ≅ jL' ∘ f3
    exact ⟨{
      hom := fun B =>
        { left := θ.hom B
          right := D'.id (f3.obj B)
          comm := by
            dsimp [Functor.comp, f2, glueInducedFunctor, glueRecollement, glue_jL]
            erw [f1.map_id, C'.id_comp, θ.hom_inv B, Φ'.map_id, C'.comp_id]; rfl }
      inv := fun B =>
        { left := θ.inv B
          right := D'.id (f3.obj B)
          comm := by
            dsimp [Functor.comp, f2, glueInducedFunctor, glueRecollement, glue_jL]
            erw [f1.map_id, C'.id_comp, Φ'.map_id, C'.comp_id] }
      inv_hom := fun B => by
        dsimp [GlueCat]; congr 1
        · exact θ.inv_hom B
        · exact D'.id_comp _
      hom_inv := fun B => by
        dsimp [GlueCat]; congr 1
        · exact θ.hom_inv B
        · exact D'.id_comp _
      nat := fun v => by
        dsimp [Functor.comp, GlueCat, f2, glueInducedFunctor, glueRecollement, glue_jL]
        congr 1
        · exact θ.nat v
        · rw [D'.id_comp, D'.comp_id] }⟩
  · -- (6) f2 ∘ jR ≅ jR' ∘ f3
    exact ⟨{
      hom := fun B =>
        { left := e10.hom
          right := D'.id (f3.obj B)
          comm := by
            exact (C'.toZero_unique _).trans (C'.toZero_unique _).symm }
      inv := fun B =>
        { left := e10.inv
          right := D'.id (f3.obj B)
          comm := by
            have hinv : ∀ (g1 g2 : C'.Hom (Φ'.obj (f3.obj B)) (f1.obj C.zero)), g1 = g2 := by
              intro g1 g2
              have hc : C'.comp e10.hom g1 = C'.comp e10.hom g2 :=
                (C'.toZero_unique _).trans (C'.toZero_unique _).symm
              have hc2 := congrArg (fun m => C'.comp e10.inv m) hc
              rw [← C'.comp_assoc, e10.inv_hom, C'.id_comp, ← C'.comp_assoc, e10.inv_hom, C'.id_comp] at hc2
              exact hc2
            exact hinv _ _ }
      inv_hom := fun B => by
        dsimp [GlueCat]; congr 1
        · exact e10.inv_hom
        · exact D'.id_comp _
      hom_inv := fun B => by
        dsimp [GlueCat]; congr 1
        · exact e10.hom_inv
        · exact D'.id_comp _
      nat := fun v => by
        dsimp [Functor.comp, GlueCat, f2, glueInducedFunctor, glueRecollement, glue_jR]
        congr 1
        · exact (C'.toZero_unique _).trans (C'.toZero_unique _).symm
        · rw [D'.id_comp, D'.comp_id] }⟩

private theorem glue_iff_criterion
    (C C' : PointedCatWithCokers.{u}) (D D' : PointedCat.{u})
    (Φ : Functor D.toSmallCat C.toSmallCat) (hΦ0 : PreservesZero Φ)
    (Φ' : Functor D'.toSmallCat C'.toSmallCat) (hΦ'0 : PreservesZero Φ') :
    ∃ (R : CatRecollement C.toPointedCat (GlueCat C D Φ hΦ0) D)
      (R' : CatRecollement C'.toPointedCat (GlueCat C' D' Φ' hΦ'0) D'),
      Nonempty (NatIso (R.iR.comp R.jL) Φ) ∧
      Nonempty (NatIso (R'.iR.comp R'.jL) Φ') ∧
      ∀ (f1 : Functor C.toSmallCat C'.toSmallCat) (_ : PreservesCokers f1)
        (f3 : Functor D.toSmallCat D'.toSmallCat) (_ : PreservesZero f3),
        (∃ (f2 : Functor (GlueCat C D Φ hΦ0).toSmallCat (GlueCat C' D' Φ' hΦ'0).toSmallCat),
           CatRecollementCommutes R R' f1 f2 f3) ↔
        Nonempty (NatIso (f1.comp Φ) (Φ'.comp f3)) := by
  refine ⟨glueRecollement C D Φ hΦ0, glueRecollement C' D' Φ' hΦ'0,
    ⟨natIsoRefl Φ⟩, ⟨natIsoRefl Φ'⟩, fun f1 hf1 f3 hf3 => ?_⟩
  constructor
  · rintro ⟨f2, _, _, ⟨e_iR⟩, ⟨e_jL⟩, _, _⟩
    exact ⟨natIsoTrans
      (natIsoSymm (natIsoAssoc f1 (glue_iR C D Φ hΦ0) (glue_jL C D Φ hΦ0)))
      (natIsoTrans
        (natIsoWhiskerRight e_iR (glue_jL C D Φ hΦ0))
        (natIsoTrans
          (natIsoAssoc (glue_iR C' D' Φ' hΦ'0) f2 (glue_jL C D Φ hΦ0))
          (natIsoTrans
            (natIsoWhiskerLeft (glue_iR C' D' Φ' hΦ'0) e_jL)
            (natIsoSymm (natIsoAssoc (glue_iR C' D' Φ' hΦ'0) (glue_jL C' D' Φ' hΦ'0) f3)))))⟩
  · rintro ⟨θ⟩
    exact ⟨glueInducedFunctor (hΦ0 := hΦ0) (hΦ'0 := hΦ'0) f1 f3 θ, glue_commutes_of_theta f1 hf1 f3 hf3 θ⟩

-- ============================================================================
-- Section 5: Clause (4) — Concrete Non-Degenerate Positive & Negative Witnesses
-- ============================================================================

private theorem f2_one_not_iso_zero :
    ¬ Nonempty (CatIso (C := F2TriangulatedCat.toSmallCat) F2One F2Zero) := by
  rintro ⟨e⟩
  have h1 : e.inv.down.toFun (e.hom.down.toFun true) = true :=
    congrArg (fun m : ULift (F2Linear F2One F2One) => m.down.toFun true) e.inv_hom
  have h2 : e.inv.down.toFun (e.hom.down.toFun false) = false :=
    congrArg (fun m : ULift (F2Linear F2One F2One) => m.down.toFun false) e.inv_hom
  have heq : e.hom.down.toFun true = e.hom.down.toFun false := rfl
  rw [heq] at h1
  exact Bool.noConfusion (h1.symm.trans h2)

private def ptdBool : PtdSet := { carrier := Bool, pt := false }

private theorem ptd_bool_not_iso_zero :
    ¬ Nonempty (CatIso (C := PointedSetCat.toSmallCat) ptdBool PointedSetCat.zero) := by
  rintro ⟨e⟩
  have h1 : e.inv.down.toFun (e.hom.down.toFun true) = true :=
    congrArg (fun m : ULift (PtdHom ptdBool ptdBool) => m.down.toFun true) e.inv_hom
  have h2 : e.inv.down.toFun (e.hom.down.toFun false) = false :=
    congrArg (fun m : ULift (PtdHom ptdBool ptdBool) => m.down.toFun false) e.inv_hom
  have heq : e.hom.down.toFun true = e.hom.down.toFun false := rfl
  rw [heq] at h1
  exact Bool.noConfusion (h1.symm.trans h2)

private theorem concrete_witnesses :
    (¬ Nonempty (CatIso (C := F2TriangulatedCat.toSmallCat) F2One F2Zero)) ∧
    (∃ (R0 : CatRecollement PointedSetCat.toPointedCat
               (GlueCat PointedSetCat PointedSetCat.toPointedCat
                 (PointedCat.zeroFunctor PointedSetCat.toPointedCat PointedSetCat.toPointedCat)
                 ⟨{ hom := PointedSetCat.id _, inv := PointedSetCat.id _,
                    inv_hom := rfl, hom_inv := rfl }⟩)
               PointedSetCat.toPointedCat)
       (R1 : CatRecollement PointedSetCat.toPointedCat
               (GlueCat PointedSetCat PointedSetCat.toPointedCat
                 (Functor.idFun PointedSetCat.toSmallCat)
                 ⟨{ hom := PointedSetCat.id _, inv := PointedSetCat.id _,
                    inv_hom := rfl, hom_inv := rfl }⟩)
               PointedSetCat.toPointedCat),
       (¬ Nonempty (NatIso (R1.iR.comp R1.jL)
             (PointedCat.zeroFunctor PointedSetCat.toPointedCat PointedSetCat.toPointedCat))) ∧
       (∃ f2, CatRecollementCommutes R1 R1
             (Functor.idFun PointedSetCat.toSmallCat) f2
             (Functor.idFun PointedSetCat.toSmallCat)) ∧
       (¬ ∃ f2, CatRecollementCommutes R0 R1
             (Functor.idFun PointedSetCat.toSmallCat) f2
             (Functor.idFun PointedSetCat.toSmallCat))) := by
  refine ⟨f2_one_not_iso_zero, ?_⟩
  let h0 : PreservesZero (PointedCat.zeroFunctor PointedSetCat.toPointedCat PointedSetCat.toPointedCat) :=
    ⟨{ hom := PointedSetCat.id _, inv := PointedSetCat.id _, inv_hom := rfl, hom_inv := rfl }⟩
  let h1 : PreservesZero (Functor.idFun PointedSetCat.toSmallCat) :=
    ⟨{ hom := PointedSetCat.id _, inv := PointedSetCat.id _, inv_hom := rfl, hom_inv := rfl }⟩
  let R0 := glueRecollement PointedSetCat PointedSetCat.toPointedCat
    (PointedCat.zeroFunctor PointedSetCat.toPointedCat PointedSetCat.toPointedCat) h0
  let R1 := glueRecollement PointedSetCat PointedSetCat.toPointedCat
    (Functor.idFun PointedSetCat.toSmallCat) h1
  refine ⟨R0, R1, ?_, ?_, ?_⟩
  · rintro ⟨η⟩
    exact ptd_bool_not_iso_zero ⟨{
      hom := η.hom ptdBool
      inv := η.inv ptdBool
      inv_hom := η.inv_hom ptdBool
      hom_inv := η.hom_inv ptdBool }⟩
  · exact ⟨Functor.idFun _,
      ⟨natIsoRefl _⟩, ⟨natIsoRefl _⟩, ⟨natIsoRefl _⟩,
      ⟨natIsoRefl _⟩, ⟨natIsoRefl _⟩, ⟨natIsoRefl _⟩⟩
  · rintro ⟨f2, _, _, ⟨e_iR⟩, ⟨e_jL⟩, _, _⟩
    let η := natIsoTrans
      (natIsoSymm (natIsoAssoc (Functor.idFun PointedSetCat.toSmallCat) R0.iR R0.jL))
      (natIsoTrans
        (natIsoWhiskerRight e_iR R0.jL)
        (natIsoTrans
          (natIsoAssoc R1.iR f2 R0.jL)
          (natIsoTrans
            (natIsoWhiskerLeft R1.iR e_jL)
            (natIsoSymm (natIsoAssoc R1.iR R1.jL (Functor.idFun PointedSetCat.toSmallCat))))))
    exact ptd_bool_not_iso_zero ⟨{
      hom := η.inv ptdBool
      inv := η.hom ptdBool
      inv_hom := η.hom_inv ptdBool
      hom_inv := η.inv_hom ptdBool }⟩

end OMA_mo_473166_Proof

theorem OMA.solution : type_of% @OMA.S_mo_473166.main :=
  ⟨fun R R' f1 f2 f3 h => OMA_mo_473166_Proof.general_necessity R R' f1 f2 f3 h,
   fun T1 T3 T1' T3' => OMA_mo_473166_Proof.split_recollement_gluing T1 T3 T1' T3',
   fun C C' D D' Φ hΦ0 Φ' hΦ'0 => OMA_mo_473166_Proof.glue_iff_criterion C C' D D' Φ hΦ0 Φ' hΦ'0,
   OMA_mo_473166_Proof.concrete_witnesses⟩
