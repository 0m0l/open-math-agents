import OMAStatements.S_mo_473166
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_473166.Hx

universe v

section NI
variable {C D E B : SmallCat.{v}}

def nrefl (F : Functor C D) : NatIso F F where
  hom X := D.id _
  inv X := D.id _
  inv_hom X := D.id_comp _
  hom_inv X := D.id_comp _
  nat f := by rw [D.id_comp, D.comp_id]

def nsymm {F G : Functor C D} (α : NatIso F G) : NatIso G F where
  hom := α.inv
  inv := α.hom
  inv_hom := α.hom_inv
  hom_inv := α.inv_hom
  nat {X Y} f := by
    calc D.comp (α.inv Y) (G.map f)
        = D.comp (α.inv Y) (D.comp (G.map f) (D.comp (α.hom X) (α.inv X))) := by
          rw [α.hom_inv, D.comp_id]
      _ = D.comp (D.comp (α.inv Y) (D.comp (G.map f) (α.hom X))) (α.inv X) := by
          simp only [D.comp_assoc]
      _ = D.comp (D.comp (D.comp (α.inv Y) (α.hom Y)) (F.map f)) (α.inv X) := by
          rw [← α.nat f]; simp only [D.comp_assoc]
      _ = D.comp (F.map f) (α.inv X) := by rw [α.inv_hom, D.id_comp]

def ntrans {F G H : Functor C D} (α : NatIso F G) (β : NatIso G H) : NatIso F H where
  hom X := D.comp (β.hom X) (α.hom X)
  inv X := D.comp (α.inv X) (β.inv X)
  inv_hom X := by
    rw [D.comp_assoc, ← D.comp_assoc (β.inv X), β.inv_hom, D.id_comp, α.inv_hom]
  hom_inv X := by
    rw [D.comp_assoc, ← D.comp_assoc (α.hom X), α.hom_inv, D.id_comp, β.hom_inv]
  nat f := by
    rw [D.comp_assoc, α.nat, ← D.comp_assoc, β.nat, D.comp_assoc]

def nwl (K : Functor D E) {F G : Functor C D} (α : NatIso F G) :
    NatIso (K.comp F) (K.comp G) where
  hom X := K.map (α.hom X)
  inv X := K.map (α.inv X)
  inv_hom X := by
    show E.comp (K.map (α.inv X)) (K.map (α.hom X)) = E.id (K.obj (F.obj X))
    rw [← K.map_comp, α.inv_hom, K.map_id]
  hom_inv X := by
    show E.comp (K.map (α.hom X)) (K.map (α.inv X)) = E.id (K.obj (G.obj X))
    rw [← K.map_comp, α.hom_inv, K.map_id]
  nat f := by
    show E.comp (K.map (α.hom _)) (K.map (F.map f)) = E.comp (K.map (G.map f)) (K.map (α.hom _))
    rw [← K.map_comp, α.nat, K.map_comp]

def nwr {F G : Functor C D} (α : NatIso F G) (K : Functor B C) :
    NatIso (F.comp K) (G.comp K) where
  hom X := α.hom (K.obj X)
  inv X := α.inv (K.obj X)
  inv_hom X := α.inv_hom _
  hom_inv X := α.hom_inv _
  nat f := α.nat (K.map f)

def nassoc (H : Functor D E) (G : Functor C D) (F : Functor B C) :
    NatIso ((H.comp G).comp F) (H.comp (G.comp F)) := nrefl (H.comp (G.comp F))

def nassoc' (H : Functor D E) (G : Functor C D) (F : Functor B C) :
    NatIso (H.comp (G.comp F)) ((H.comp G).comp F) := nrefl (H.comp (G.comp F))

/-- `f1 ∘ (a ∘ b) ≅ (a' ∘ b') ∘ f3` from `f1 ∘ a ≅ a' ∘ f2` and `f2 ∘ b ≅ b' ∘ f3`. -/
def nglue {C1 C2 C3 C1' C2' C3' : SmallCat.{v}}
    (f1 : Functor C1 C1') (f2 : Functor C2 C2') (f3 : Functor C3 C3')
    (a : Functor C2 C1) (b : Functor C3 C2) (a' : Functor C2' C1') (b' : Functor C3' C2')
    (α : NatIso (f1.comp a) (a'.comp f2)) (β : NatIso (f2.comp b) (b'.comp f3)) :
    NatIso (f1.comp (a.comp b)) ((a'.comp b').comp f3) :=
  ntrans (nassoc' f1 a b) (ntrans (nwr α b) (ntrans (nassoc a' f2 b)
    (ntrans (nwl a' β) (nassoc' a' b' f3))))

end NI

section Z
variable (P : PointedCat.{v})

theorem from_iso_zero {X Y : P.Obj} (e : CatIso (C := P.toSmallCat) X P.zero)
    (f g : P.Hom X Y) : f = g := by
  have hf : f = P.comp (P.comp f e.inv) e.hom := by rw [P.comp_assoc, e.inv_hom, P.comp_id]
  have hg : g = P.comp (P.comp g e.inv) e.hom := by rw [P.comp_assoc, e.inv_hom, P.comp_id]
  rw [hf, hg, P.fromZero_unique (P.comp f e.inv), P.fromZero_unique (P.comp g e.inv)]

theorem to_iso_zero {X Y : P.Obj} (e : CatIso (C := P.toSmallCat) X P.zero)
    (f g : P.Hom Y X) : f = g := by
  have hf : f = P.comp e.inv (P.comp e.hom f) := by rw [← P.comp_assoc, e.inv_hom, P.id_comp]
  have hg : g = P.comp e.inv (P.comp e.hom g) := by rw [← P.comp_assoc, e.inv_hom, P.id_comp]
  rw [hf, hg, P.toZero_unique (P.comp e.hom f), P.toZero_unique (P.comp e.hom g)]

def isoRefl (X : P.Obj) : CatIso (C := P.toSmallCat) X X where
  hom := P.id X
  inv := P.id X
  inv_hom := P.id_comp _
  hom_inv := P.id_comp _

def isoTrans {X Y Z : P.Obj} (e : CatIso (C := P.toSmallCat) X Y)
    (e' : CatIso (C := P.toSmallCat) Y Z) : CatIso (C := P.toSmallCat) X Z where
  hom := P.comp e'.hom e.hom
  inv := P.comp e.inv e'.inv
  inv_hom := by rw [P.comp_assoc, ← P.comp_assoc e'.inv, e'.inv_hom, P.id_comp, e.inv_hom]
  hom_inv := by rw [P.comp_assoc, ← P.comp_assoc e.hom, e.hom_inv, P.id_comp, e'.hom_inv]

end Z

def isoMap {C D : SmallCat.{v}} (F : Functor C D) {X Y : C.Obj} (e : CatIso (C := C) X Y) :
    CatIso (C := D) (F.obj X) (F.obj Y) where
  hom := F.map e.hom
  inv := F.map e.inv
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]

theorem zero_zero (P : PointedCat.{v}) : CatIso (C := P.toSmallCat) P.zero P.zero →
    True := fun _ => trivial

/-- part (1) for arbitrary recollements of pointed categories -/
theorem part1 {T1 T2 T3 T1' T2' T3' : TriangulatedCat.{v}}
    (R : TriangulatedRecollement T1 T2 T3) (R' : TriangulatedRecollement T1' T2' T3')
    (f1 : ExactFunctor T1 T1') (f2 : ExactFunctor T2 T2') (f3 : ExactFunctor T3 T3')
    (h : TriangulatedRecollementCommutes R R' f1 f2 f3) :
    Nonempty (NatIso (f1.toFunctor.comp (R.iL.toFunctor.comp R.jR.toFunctor))
                     ((R'.iL.toFunctor.comp R'.jR.toFunctor).comp f3.toFunctor)) ∧
    Nonempty (NatIso (f1.toFunctor.comp (R.iR.toFunctor.comp R.jL.toFunctor))
                     ((R'.iR.toFunctor.comp R'.jL.toFunctor).comp f3.toFunctor)) := by
  obtain ⟨⟨h1⟩, -, ⟨h3⟩, ⟨h4⟩, -, ⟨h6⟩⟩ := h
  rw [R.eq_iL, R'.eq_iL] at h1
  rw [R.eq_iR, R'.eq_iR] at h3
  rw [R.eq_jL, R'.eq_jL] at h4
  rw [R.eq_jR, R'.eq_jR] at h6
  exact ⟨⟨nglue _ _ _ _ _ _ _ h1 h6⟩, ⟨nglue _ _ _ _ _ _ _ h3 h4⟩⟩

theorem part4a : ¬ Nonempty (CatIso (C := F2TriangulatedCat.toSmallCat) F2One F2Zero) := by
  rintro ⟨e⟩
  have h := congrArg (fun m : ULift (F2Linear _ _) => m.down.toFun true) e.inv_hom
  have h2 := congrArg (fun m : ULift (F2Linear _ _) => m.down.toFun false) e.inv_hom
  change e.inv.down.toFun (e.hom.down.toFun true) = true at h
  change e.inv.down.toFun (e.hom.down.toFun false) = false at h2
  have : e.hom.down.toFun true = e.hom.down.toFun false := rfl
  rw [this, h2] at h
  exact Bool.false_ne_true h

end OMA.S_mo_473166.Hx

namespace OMA.S_mo_473166.Hx

section Prod
variable (T1 T3 : TriangulatedCat.{v})

theorem shift_zero_to (T : TriangulatedCat.{v}) {Y : T.Obj}
    (f g : T.Hom Y (T.shift.obj T.zero)) : f = g := by
  obtain ⟨e⟩ := T.shift_zero
  exact to_iso_zero T.toPointedCat e f g

theorem shift_zero_from (T : TriangulatedCat.{v}) {Y : T.Obj}
    (f g : T.Hom (T.shift.obj T.zero) Y) : f = g := by
  obtain ⟨e⟩ := T.shift_zero
  exact from_iso_zero T.toPointedCat e f g

theorem dt_idc (T : TriangulatedCat.{v}) {X Y Z : T.Obj} {u : T.Hom X Y} {v : T.Hom Y Z}
    {w : T.Hom Z (T.shift.obj X)} (h : T.DistTriangle u v w) :
    T.DistTriangle u v (T.comp (T.id _) w) := by rw [T.id_comp]; exact h

theorem tri0 (T : TriangulatedCat.{v}) (X : T.Obj) :
    ∃ w : T.Hom X (T.shift.obj T.zero), T.DistTriangle (T.fromZero X) (T.id X) w := by
  let Y := T.shiftInv.obj X
  have h := T.dist_rot (T.dist_rot (T.dist_id Y))
  let e : CatIso (C := T.toSmallCat) (T.shift.obj Y) X :=
    { hom := T.shiftCounit.hom X, inv := T.shiftCounit.inv X,
      inv_hom := T.shiftCounit.inv_hom X, hom_inv := T.shiftCounit.hom_inv X }
  refine ⟨T.comp (T.shift.map (T.toZero Y)) e.inv, T.dist_iso (isoRefl T.toPointedCat T.zero) e e
    ?_ ?_ ?_ h⟩
  · exact (T.fromZero_unique _).trans (T.fromZero_unique _).symm
  · show T.comp e.hom (T.shift.map (T.id Y)) = T.comp (T.id X) e.hom
    rw [T.shift.map_id, T.id_comp]; exact T.comp_id _
  · show T.comp (T.shift.map (T.id T.zero)) (T.shift.map (T.toZero Y)) =
      T.comp (T.comp (T.shift.map (T.toZero Y)) e.inv) e.hom
    rw [T.shift.map_id, T.id_comp, T.comp_assoc, e.inv_hom, T.comp_id]

def pr1F : Functor (ProdTriangulatedCat T1 T3).toSmallCat T1.toSmallCat where
  obj X := X.1
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

def pr2F : Functor (ProdTriangulatedCat T1 T3).toSmallCat T3.toSmallCat where
  obj X := X.2
  map f := f.2
  map_id _ := rfl
  map_comp _ _ := rfl

def pr1 : ExactFunctor (ProdTriangulatedCat T1 T3) T1 where
  toFunctor := pr1F T1 T3
  preservesZero := ⟨isoRefl T1.toPointedCat T1.zero⟩
  shiftComm := nrefl (T1.shift.comp (pr1F T1 T3))
  preservesDist h := dt_idc T1 h.1

def pr2 : ExactFunctor (ProdTriangulatedCat T1 T3) T3 where
  toFunctor := pr2F T1 T3
  preservesZero := ⟨isoRefl T3.toPointedCat T3.zero⟩
  shiftComm := nrefl (T3.shift.comp (pr2F T1 T3))
  preservesDist h := dt_idc T3 h.2

def inlF : Functor T1.toSmallCat (ProdTriangulatedCat T1 T3).toSmallCat where
  obj x := (x, T3.zero)
  map f := (f, T3.id T3.zero)
  map_id _ := rfl
  map_comp _ _ := Prod.ext rfl (T3.id_comp _).symm

def inrF : Functor T3.toSmallCat (ProdTriangulatedCat T1 T3).toSmallCat where
  obj x := (T1.zero, x)
  map f := (T1.id T1.zero, f)
  map_id _ := rfl
  map_comp _ _ := Prod.ext (T1.id_comp _).symm rfl

def inl : ExactFunctor T1 (ProdTriangulatedCat T1 T3) where
  toFunctor := inlF T1 T3
  preservesZero := ⟨isoRefl (ProdTriangulatedCat T1 T3).toPointedCat _⟩
  shiftComm :=
    { hom := fun X => (T1.id _, T3.fromZero _)
      inv := fun X => (T1.id _, T3.toZero _)
      inv_hom := fun X => Prod.ext (T1.id_comp _)
        ((T3.toZero_unique _).trans (T3.toZero_unique _).symm)
      hom_inv := fun X => Prod.ext (T1.id_comp _) (shift_zero_from T3 _ _)
      nat := fun f => Prod.ext
        ((T1.id_comp _).trans (T1.comp_id _).symm)
        ((T3.fromZero_unique _).trans (T3.fromZero_unique _).symm) }
  preservesDist {_ _ _ u v w} h := by
    refine ⟨?_, ?_⟩
    · show T1.DistTriangle u v (T1.comp (T1.id _) w)
      rw [T1.id_comp]; exact h
    · have := T3.dist_id T3.zero
      show T3.DistTriangle (T3.id _) (T3.id _) (T3.comp (T3.fromZero _) (T3.id _))
      rw [T3.comp_id, T3.toZero_unique (T3.id T3.zero)]
      rw [T3.toZero_unique (T3.id T3.zero)] at this; exact this

def inr : ExactFunctor T3 (ProdTriangulatedCat T1 T3) where
  toFunctor := inrF T1 T3
  preservesZero := ⟨isoRefl (ProdTriangulatedCat T1 T3).toPointedCat _⟩
  shiftComm :=
    { hom := fun X => (T1.fromZero _, T3.id _)
      inv := fun X => (T1.toZero _, T3.id _)
      inv_hom := fun X => Prod.ext
        ((T1.toZero_unique _).trans (T1.toZero_unique _).symm) (T3.id_comp _)
      hom_inv := fun X => Prod.ext (shift_zero_from T1 _ _) (T3.id_comp _)
      nat := fun f => Prod.ext
        ((T1.fromZero_unique _).trans (T1.fromZero_unique _).symm)
        ((T3.id_comp _).trans (T3.comp_id _).symm) }
  preservesDist {_ _ _ u v w} h := by
    refine ⟨?_, ?_⟩
    · have := T1.dist_id T1.zero
      show T1.DistTriangle (T1.id _) (T1.id _) (T1.comp (T1.fromZero _) (T1.id _))
      rw [T1.comp_id, T1.toZero_unique (T1.id T1.zero)]
      rw [T1.toZero_unique (T1.id T1.zero)] at this; exact this
    · show T3.DistTriangle u v (T3.comp (T3.id _) w)
      rw [T3.id_comp]; exact h

end Prod

end OMA.S_mo_473166.Hx

namespace OMA.S_mo_473166.Hx

section Rec
variable (T1 T3 : TriangulatedCat.{v})

def prodCatRec : CatRecollement T1.toPointedCat (ProdTriangulatedCat T1 T3).toPointedCat
    T3.toPointedCat where
  iL := pr1F T1 T3
  i := inlF T1 T3
  iR := pr1F T1 T3
  jL := inrF T1 T3
  j := pr2F T1 T3
  jR := inrF T1 T3
  adj_iL_i :=
    { homEquiv := fun X Y =>
        { toFun := fun g => (g, T3.toZero X.2)
          invFun := fun p => p.1
          left_inv := fun _ => rfl
          right_inv := fun p => Prod.ext rfl (T3.toZero_unique p.2).symm }
      nat_left := fun f g => Prod.ext rfl ((T3.toZero_unique _).trans (T3.toZero_unique _).symm)
      nat_right := fun g h => Prod.ext rfl ((T3.toZero_unique _).trans (T3.toZero_unique _).symm) }
  adj_i_iR :=
    { homEquiv := fun X Y =>
        { toFun := fun p => p.1
          invFun := fun g => (g, T3.fromZero Y.2)
          left_inv := fun p => Prod.ext rfl (T3.fromZero_unique p.2).symm
          right_inv := fun _ => rfl }
      nat_left := fun f g => rfl
      nat_right := fun g h => rfl }
  adj_jL_j :=
    { homEquiv := fun X Y =>
        { toFun := fun p => p.2
          invFun := fun g => (T1.fromZero Y.1, g)
          left_inv := fun p => Prod.ext (T1.fromZero_unique p.1).symm rfl
          right_inv := fun _ => rfl }
      nat_left := fun f g => rfl
      nat_right := fun g h => rfl }
  adj_j_jR :=
    { homEquiv := fun X Y =>
        { toFun := fun g => (T1.toZero X.1, g)
          invFun := fun p => p.2
          left_inv := fun _ => rfl
          right_inv := fun p => Prod.ext (T1.toZero_unique p.1).symm rfl }
      nat_left := fun f g => Prod.ext ((T1.toZero_unique _).trans (T1.toZero_unique _).symm) rfl
      nat_right := fun g h => Prod.ext ((T1.toZero_unique _).trans (T1.toZero_unique _).symm) rfl }
  ff_iL_i := nrefl (Functor.idFun T1.toSmallCat)
  ff_iR_i := nrefl (Functor.idFun T1.toSmallCat)
  ff_j_jL := nrefl (Functor.idFun T3.toSmallCat)
  ff_j_jR := nrefl (Functor.idFun T3.toSmallCat)
  ji_zero := nrefl (PointedCat.zeroFunctor T1.toPointedCat T3.toPointedCat)

def prodRec : TriangulatedRecollement T1 (ProdTriangulatedCat T1 T3) T3 where
  iL := pr1 T1 T3
  i := inl T1 T3
  iR := pr1 T1 T3
  jL := inr T1 T3
  j := pr2 T1 T3
  jR := inr T1 T3
  toCatRecollement := prodCatRec T1 T3
  eq_iL := rfl
  eq_i := rfl
  eq_iR := rfl
  eq_jL := rfl
  eq_j := rfl
  eq_jR := rfl
  tri_R := fun X => by
    obtain ⟨w3, hw3⟩ := tri0 T3 X.2
    exact ⟨(T1.id X.1, T3.fromZero X.2), (T1.toZero X.1, T3.id X.2),
      (T1.fromZero (T1.shift.obj X.1), w3), T1.dist_id X.1, hw3⟩
  tri_L := fun X => by
    obtain ⟨w1, hw1⟩ := tri0 T1 X.1
    exact ⟨(T1.fromZero X.1, T3.id X.2), (T1.id X.1, T3.toZero X.2),
      (w1, T3.fromZero (T3.shift.obj X.2)), hw1, T3.dist_id X.2⟩

end Rec

def prodF {T1 T3 T1' T3' : TriangulatedCat.{v}} (f1 : ExactFunctor T1 T1')
    (f3 : ExactFunctor T3 T3') :
    ExactFunctor (ProdTriangulatedCat T1 T3) (ProdTriangulatedCat T1' T3') where
  toFunctor :=
    { obj := fun X => (f1.toFunctor.obj X.1, f3.toFunctor.obj X.2)
      map := fun f => (f1.toFunctor.map f.1, f3.toFunctor.map f.2)
      map_id := fun X => Prod.ext (f1.toFunctor.map_id _) (f3.toFunctor.map_id _)
      map_comp := fun g f => Prod.ext (f1.toFunctor.map_comp _ _) (f3.toFunctor.map_comp _ _) }
  preservesZero := by
    obtain ⟨e1⟩ := f1.preservesZero
    obtain ⟨e3⟩ := f3.preservesZero
    exact ⟨{ hom := (e1.hom, e3.hom), inv := (e1.inv, e3.inv),
             inv_hom := Prod.ext e1.inv_hom e3.inv_hom,
             hom_inv := Prod.ext e1.hom_inv e3.hom_inv }⟩
  shiftComm :=
    { hom := fun X => (f1.shiftComm.hom X.1, f3.shiftComm.hom X.2)
      inv := fun X => (f1.shiftComm.inv X.1, f3.shiftComm.inv X.2)
      inv_hom := fun X => Prod.ext (f1.shiftComm.inv_hom _) (f3.shiftComm.inv_hom _)
      hom_inv := fun X => Prod.ext (f1.shiftComm.hom_inv _) (f3.shiftComm.hom_inv _)
      nat := fun f => Prod.ext (f1.shiftComm.nat f.1) (f3.shiftComm.nat f.2) }
  preservesDist h := ⟨f1.preservesDist h.1, f3.preservesDist h.2⟩

theorem part2 (T1 T3 T1' T3' : TriangulatedCat.{v}) :
    ∃ (R : TriangulatedRecollement T1 (ProdTriangulatedCat T1 T3) T3)
      (R' : TriangulatedRecollement T1' (ProdTriangulatedCat T1' T3') T3'),
      Nonempty (NatIso (R.iL.toFunctor.comp R.jR.toFunctor)
                       (PointedCat.zeroFunctor T3.toPointedCat T1.toPointedCat)) ∧
      Nonempty (NatIso (R.iR.toFunctor.comp R.jL.toFunctor)
                       (PointedCat.zeroFunctor T3.toPointedCat T1.toPointedCat)) ∧
      ∀ (f1 : ExactFunctor T1 T1') (f3 : ExactFunctor T3 T3'),
        ∃ (f2 : ExactFunctor (ProdTriangulatedCat T1 T3) (ProdTriangulatedCat T1' T3')),
          TriangulatedRecollementCommutes R R' f1 f2 f3 := by
  refine ⟨prodRec T1 T3, prodRec T1' T3',
    ⟨nrefl (PointedCat.zeroFunctor T3.toPointedCat T1.toPointedCat)⟩,
    ⟨nrefl (PointedCat.zeroFunctor T3.toPointedCat T1.toPointedCat)⟩, fun f1 f3 => ?_⟩
  obtain ⟨e1⟩ := f1.preservesZero
  obtain ⟨e3⟩ := f3.preservesZero
  have hl : Nonempty (NatIso ((prodF f1 f3).toFunctor.comp (inlF T1 T3))
      ((inlF T1' T3').comp f1.toFunctor)) :=
    ⟨{ hom := fun X => (T1'.id _, e3.hom)
       inv := fun X => (T1'.id _, e3.inv)
       inv_hom := fun X => Prod.ext (T1'.id_comp _) e3.inv_hom
       hom_inv := fun X => Prod.ext (T1'.id_comp _) e3.hom_inv
       nat := fun f => Prod.ext ((T1'.id_comp _).trans (T1'.comp_id _).symm)
         ((T3'.toZero_unique _).trans (T3'.toZero_unique _).symm) }⟩
  have hr : Nonempty (NatIso ((prodF f1 f3).toFunctor.comp (inrF T1 T3))
      ((inrF T1' T3').comp f3.toFunctor)) :=
    ⟨{ hom := fun X => (e1.hom, T3'.id _)
       inv := fun X => (e1.inv, T3'.id _)
       inv_hom := fun X => Prod.ext e1.inv_hom (T3'.id_comp _)
       hom_inv := fun X => Prod.ext e1.hom_inv (T3'.id_comp _)
       nat := fun f => Prod.ext ((T1'.toZero_unique _).trans (T1'.toZero_unique _).symm)
         ((T3'.id_comp _).trans (T3'.comp_id _).symm) }⟩
  exact ⟨prodF f1 f3, ⟨nrefl ((pr1F T1' T3').comp (prodF f1 f3).toFunctor)⟩, hl,
    ⟨nrefl ((pr1F T1' T3').comp (prodF f1 f3).toFunctor)⟩, hr,
    ⟨nrefl ((pr2F T1' T3').comp (prodF f1 f3).toFunctor)⟩, hr⟩

end OMA.S_mo_473166.Hx

namespace OMA.S_mo_473166.Hx

theorem zero_comp' (P : PointedCat.{v}) {X Y Z : P.Obj} (f : P.Hom X Y) :
    P.comp (P.zeroHom Y Z) f = P.zeroHom X Z := by
  unfold PointedCat.zeroHom
  rw [P.comp_assoc, P.toZero_unique (P.comp (P.toZero Y) f)]

theorem comp_zero' (P : PointedCat.{v}) {X Y Z : P.Obj} (g : P.Hom Y Z) :
    P.comp g (P.zeroHom X Y) = P.zeroHom X Z := by
  unfold PointedCat.zeroHom
  rw [← P.comp_assoc, P.fromZero_unique (P.comp g (P.fromZero Y))]

section Glue
variable (C : PointedCatWithCokers.{v}) (D : PointedCat.{v})
  (Φ : Functor D.toSmallCat C.toSmallCat) (hΦ0 : PreservesZero Φ)

theorem ghom_ext {C : PointedCatWithCokers.{v}} {D : PointedCat.{v}}
    {Φ : Functor D.toSmallCat C.toSmallCat} {X Y : GlueObj C D Φ} {f g : GlueHom X Y}
    (h1 : f.left = g.left) (h2 : f.right = g.right) : f = g := by
  cases f; cases g; cases h1; cases h2; rfl

theorem phi0_from (hΦ0 : PreservesZero Φ) {Y : C.Obj} (f g : C.Hom (Φ.obj D.zero) Y) : f = g := by
  obtain ⟨e⟩ := hΦ0
  exact from_iso_zero C.toPointedCat e f g

theorem desc_eq {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) (hg)
    (u : C.Hom (C.cokerObj f) Z) (hu : C.comp u (C.cokerPi f) = g) : C.cokerDesc f g hg = u :=
  C.cokerDesc_unique _ _ _ (by rw [C.cokerDesc_comp, hu])

theorem desc_ok {X Y : GlueObj C D Φ} (f : GlueHom X Y) :
    C.comp (C.comp (C.cokerPi Y.glue) f.left) X.glue =
      C.toPointedCat.zeroHom (Φ.obj X.right) (C.cokerObj Y.glue) := by
  rw [C.comp_assoc, f.comm, ← C.comp_assoc, C.coker_comp, zero_comp']

def iRF : Functor (GlueCat C D Φ hΦ0).toSmallCat C.toSmallCat where
  obj X := X.left
  map f := f.left
  map_id _ := rfl
  map_comp _ _ := rfl

def jF : Functor (GlueCat C D Φ hΦ0).toSmallCat D.toSmallCat where
  obj X := X.right
  map f := f.right
  map_id _ := rfl
  map_comp _ _ := rfl

def iF : Functor C.toSmallCat (GlueCat C D Φ hΦ0).toSmallCat where
  obj c := ⟨c, D.zero, C.toPointedCat.zeroHom _ c⟩
  map f := ⟨f, D.id _, phi0_from C D Φ hΦ0 _ _⟩
  map_id _ := rfl
  map_comp _ _ := ghom_ext rfl (D.id_comp _).symm

def jLF : Functor D.toSmallCat (GlueCat C D Φ hΦ0).toSmallCat where
  obj d := ⟨Φ.obj d, d, C.id _⟩
  map r := ⟨Φ.map r, r, by rw [C.comp_id, C.id_comp]⟩
  map_id _ := ghom_ext (Φ.map_id _) rfl
  map_comp _ _ := ghom_ext (Φ.map_comp _ _) rfl

def jRF : Functor D.toSmallCat (GlueCat C D Φ hΦ0).toSmallCat where
  obj d := ⟨C.zero, d, C.toZero _⟩
  map r := ⟨C.id _, r, (C.toZero_unique _).trans (C.toZero_unique _).symm⟩
  map_id _ := rfl
  map_comp _ _ := ghom_ext (C.id_comp _).symm rfl

theorem iL_map_id (X : GlueObj C D Φ) :
    C.cokerDesc X.glue (C.comp (C.cokerPi X.glue) (C.id X.left)) (desc_ok C D Φ
      (X := X) ⟨C.id _, D.id _, by rw [C.id_comp, Φ.map_id, C.comp_id]⟩) = C.id _ :=
  desc_eq C _ _ _ _ (by rw [C.id_comp, C.comp_id])

theorem iL_map_comp {X Y Z : GlueObj C D Φ} (g : GlueHom Y Z) (f : GlueHom X Y) :
    C.cokerDesc X.glue (C.comp (C.cokerPi Z.glue) (C.comp g.left f.left)) (desc_ok C D Φ
      (X := X) (Y := Z) ⟨C.comp g.left f.left, D.comp g.right f.right,
        by rw [C.comp_assoc, f.comm, ← C.comp_assoc, g.comm, C.comp_assoc, Φ.map_comp]⟩) =
    C.comp (C.cokerDesc Y.glue (C.comp (C.cokerPi Z.glue) g.left) (desc_ok C D Φ g))
      (C.cokerDesc X.glue (C.comp (C.cokerPi Y.glue) f.left) (desc_ok C D Φ f)) :=
  desc_eq C _ _ _ _ (by rw [C.comp_assoc, C.cokerDesc_comp, ← C.comp_assoc, C.cokerDesc_comp,
      C.comp_assoc])

def iLF : Functor (GlueCat C D Φ hΦ0).toSmallCat C.toSmallCat where
  obj X := C.cokerObj X.glue
  map {X Y} f := C.cokerDesc X.glue (C.comp (C.cokerPi Y.glue) f.left) (desc_ok C D Φ f)
  map_id X := iL_map_id C D Φ X
  map_comp g f := iL_map_comp C D Φ g f

end Glue

end OMA.S_mo_473166.Hx

namespace OMA.S_mo_473166.Hx

section GlueRec
variable (C : PointedCatWithCokers.{v}) (D : PointedCat.{v})
  (Φ : Functor D.toSmallCat C.toSmallCat) (hΦ0 : PreservesZero Φ)

theorem gh_ok1 (X : GlueObj C D Φ) (c : C.Obj) (g : C.Hom (C.cokerObj X.glue) c) :
    C.comp (C.comp g (C.cokerPi X.glue)) X.glue =
      C.comp (C.toPointedCat.zeroHom (Φ.obj D.zero) c) (Φ.map (D.toZero X.right)) := by
  rw [C.comp_assoc, C.coker_comp, comp_zero', zero_comp']

theorem gh_ok2 (X : GlueObj C D Φ) (c : C.Obj) (h : GlueHom (C := C) X ⟨c, D.zero, C.toPointedCat.zeroHom _ c⟩) :
    C.comp h.left X.glue = C.toPointedCat.zeroHom (Φ.obj X.right) c := by
  rw [h.comm, zero_comp']

theorem pi_desc_id {W c : C.Obj} (z : C.Hom W c) (h) :
    C.comp (C.cokerPi z) (C.cokerDesc z (C.id c) h) = C.id _ :=
  C.cokerDesc_unique _ _ _ (by rw [C.comp_assoc, C.cokerDesc_comp, C.comp_id, C.id_comp])

theorem ffIL_nat {W W' c c' : C.Obj} (z : C.Hom W c) (z' : C.Hom W' c') (f : C.Hom c c')
    (h1 h2 h3) :
    C.comp (C.cokerDesc z' (C.id c') h1) (C.cokerDesc z (C.comp (C.cokerPi z') f) h2) =
      C.comp f (C.cokerDesc z (C.id c) h3) :=
  C.cokerDesc_unique _ _ _ (by
    rw [C.comp_assoc, C.cokerDesc_comp, ← C.comp_assoc, C.cokerDesc_comp, C.comp_assoc,
      C.cokerDesc_comp, C.id_comp, C.comp_id])

theorem adjL_nat {P Q A B c : C.Obj} (gA : C.Hom P A) (gB : C.Hom Q B) (l : C.Hom A B)
    (g : C.Hom (C.cokerObj gB) c) (h) :
    C.comp (C.comp g (C.cokerDesc gA (C.comp (C.cokerPi gB) l) h)) (C.cokerPi gA) =
      C.comp (C.comp g (C.cokerPi gB)) l := by
  rw [C.comp_assoc, C.cokerDesc_comp, C.comp_assoc]

def ffIL : NatIso ((iLF C D Φ hΦ0).comp (iF C D Φ hΦ0)) (Functor.idFun C.toSmallCat) where
  hom c := C.cokerDesc (C.toPointedCat.zeroHom (Φ.obj D.zero) c) (C.id c) (C.id_comp _)
  inv c := C.cokerPi (C.toPointedCat.zeroHom (Φ.obj D.zero) c)
  inv_hom c := pi_desc_id C _ _
  hom_inv c := C.cokerDesc_comp _ _ _
  nat {c c'} f := ffIL_nat C _ _ f _ _ _

def glueRec : CatRecollement C.toPointedCat (GlueCat C D Φ hΦ0) D where
  iL := iLF C D Φ hΦ0
  i := iF C D Φ hΦ0
  iR := iRF C D Φ hΦ0
  jL := jLF C D Φ hΦ0
  j := jF C D Φ hΦ0
  jR := jRF C D Φ hΦ0
  adj_iL_i :=
    { homEquiv := fun X c =>
        { toFun := fun g => ⟨C.comp g (C.cokerPi X.glue), D.toZero X.right, gh_ok1 C D Φ X c g⟩
          invFun := fun h => C.cokerDesc X.glue h.left (gh_ok2 C D Φ X c h)
          left_inv := fun g => desc_eq C _ _ _ _ rfl
          right_inv := fun h => ghom_ext (C.cokerDesc_comp _ _ _) (D.toZero_unique _).symm }
      nat_left := fun {X' X c} f g => ghom_ext
        (adjL_nat C _ _ _ g _)
        ((D.toZero_unique _).trans (D.toZero_unique _).symm)
      nat_right := fun g h => ghom_ext (C.comp_assoc _ _ _)
        ((D.toZero_unique _).trans (D.toZero_unique _).symm) }
  adj_i_iR :=
    { homEquiv := fun c Y =>
        { toFun := fun h => h.left
          invFun := fun g => ⟨g, D.fromZero Y.right, phi0_from C D Φ hΦ0 _ _⟩
          left_inv := fun h => ghom_ext rfl (D.fromZero_unique _).symm
          right_inv := fun _ => rfl }
      nat_left := fun _ _ => rfl
      nat_right := fun _ _ => rfl }
  adj_jL_j :=
    { homEquiv := fun d Y =>
        { toFun := fun h => h.right
          invFun := fun r => ⟨C.comp Y.glue (Φ.map r), r, C.comp_id _⟩
          left_inv := fun h => ghom_ext ((C.comp_id _).symm.trans h.comm).symm rfl
          right_inv := fun _ => rfl }
      nat_left := fun _ _ => rfl
      nat_right := fun _ _ => rfl }
  adj_j_jR :=
    { homEquiv := fun X d =>
        { toFun := fun r => ⟨C.toZero X.left, r,
            (C.toZero_unique _).trans (C.toZero_unique _).symm⟩
          invFun := fun h => h.right
          left_inv := fun _ => rfl
          right_inv := fun h => ghom_ext (C.toZero_unique _).symm rfl }
      nat_left := fun _ _ => ghom_ext ((C.toZero_unique _).trans (C.toZero_unique _).symm) rfl
      nat_right := fun _ _ => ghom_ext ((C.toZero_unique _).trans (C.toZero_unique _).symm) rfl }
  ff_iL_i := ffIL C D Φ hΦ0
  ff_iR_i := nrefl (Functor.idFun C.toSmallCat)
  ff_j_jL := nrefl (Functor.idFun D.toSmallCat)
  ff_j_jR := nrefl (Functor.idFun D.toSmallCat)
  ji_zero := nrefl (PointedCat.zeroFunctor C.toPointedCat D)

end GlueRec

end OMA.S_mo_473166.Hx

namespace OMA.S_mo_473166.Hx

section Coker
variable (C : PointedCatWithCokers.{v})

theorem coker_ext {A L K Z : C.Obj} (a : C.Hom A L) (fπ : C.Hom L K)
    (e : CatIso (C := C.toSmallCat) K (C.cokerObj a))
    (he : C.comp e.hom fπ = C.cokerPi a) (u w : C.Hom K Z)
    (h : C.comp u fπ = C.comp w fπ) : u = w := by
  have hi : C.comp e.inv (C.cokerPi a) = fπ := by
    rw [← he, ← C.comp_assoc, e.inv_hom, C.id_comp]
  have h2 : C.comp u e.inv = C.comp w e.inv :=
    C.cokerDesc_unique _ _ _ (by rw [C.comp_assoc, hi, C.comp_assoc, hi, h])
  calc u = C.comp (C.comp u e.inv) e.hom := by rw [C.comp_assoc, e.inv_hom, C.comp_id]
    _ = C.comp (C.comp w e.inv) e.hom := by rw [h2]
    _ = w := by rw [C.comp_assoc, e.inv_hom, C.comp_id]

theorem p1_ok {A B L : C.Obj} (a : C.Hom A L) (t : C.Hom B A) (t' : C.Hom A B)
    (htt : C.comp t t' = C.id A) :
    C.comp (C.cokerPi (C.comp a t)) a = C.toPointedCat.zeroHom A (C.cokerObj (C.comp a t)) := by
  have : C.comp (C.cokerPi (C.comp a t)) a =
      C.comp (C.comp (C.cokerPi (C.comp a t)) (C.comp a t)) t' := by
    rw [C.comp_assoc, C.comp_assoc, htt, C.comp_id]
  rw [this, C.coker_comp, zero_comp']

theorem p2_ok {A B L : C.Obj} (a : C.Hom A L) (t : C.Hom B A) :
    C.comp (C.cokerPi a) (C.comp a t) = C.toPointedCat.zeroHom B (C.cokerObj a) := by
  rw [← C.comp_assoc, C.coker_comp, zero_comp']

theorem sq_gen {A B A2 B2 L1 L2 : C.Obj} (hl : C.Hom L1 L2) (g1 : C.Hom A L1) (t1 : C.Hom B A)
    (g2 : C.Hom A2 L2) (t2 : C.Hom B2 A2) (pm : C.Hom A A2) (qm : C.Hom B B2)
    (hc : C.comp hl g1 = C.comp g2 pm) (hn : C.comp t2 qm = C.comp pm t1) :
    C.comp hl (C.comp g1 t1) = C.comp (C.comp g2 t2) qm := by
  rw [← C.comp_assoc, hc, C.comp_assoc, ← hn, C.comp_assoc]

end Coker

section Fwd
variable {C C' : PointedCatWithCokers.{v}} {D D' : PointedCat.{v}}
  {Φ : Functor D.toSmallCat C.toSmallCat} (hΦ0 : PreservesZero Φ)
  {Φ' : Functor D'.toSmallCat C'.toSmallCat} (hΦ'0 : PreservesZero Φ')
  (f1 : Functor C.toSmallCat C'.toSmallCat) (f3 : Functor D.toSmallCat D'.toSmallCat)
  (θ : NatIso (f1.comp Φ) (Φ'.comp f3))

theorem f2comm {X Y : GlueObj C D Φ} (h : GlueHom X Y) :
    C'.comp (f1.map h.left) (C'.comp (f1.map X.glue) (θ.inv X.right)) =
      C'.comp (C'.comp (f1.map Y.glue) (θ.inv Y.right)) (Φ'.map (f3.map h.right)) := by
  exact sq_gen C' _ _ _ _ _ _ _ (by rw [← f1.map_comp, h.comm, f1.map_comp]; rfl)
    ((nsymm θ).nat h.right)

def f2F : Functor (GlueCat C D Φ hΦ0).toSmallCat (GlueCat C' D' Φ' hΦ'0).toSmallCat where
  obj X := ⟨f1.obj X.left, f3.obj X.right, C'.comp (f1.map X.glue) (θ.inv X.right)⟩
  map h := ⟨f1.map h.left, f3.map h.right, f2comm f1 f3 θ h⟩
  map_id _ := ghom_ext (f1.map_id _) (f3.map_id _)
  map_comp _ _ := ghom_ext (f1.map_comp _ _) (f3.map_comp _ _)

end Fwd

end OMA.S_mo_473166.Hx

namespace OMA.S_mo_473166.Hx

section Gen
variable (C : PointedCatWithCokers.{v})

theorem d21 {A B L : C.Obj} (a : C.Hom A L) (t : C.Hom B A) (h1 h2) :
    C.comp (C.cokerDesc (C.comp a t) (C.cokerPi a) h2)
      (C.cokerDesc a (C.cokerPi (C.comp a t)) h1) = C.id _ :=
  C.cokerDesc_unique _ _ _ (by rw [C.comp_assoc, C.cokerDesc_comp, C.cokerDesc_comp, C.id_comp])

theorem d12 {A B L : C.Obj} (a : C.Hom A L) (t : C.Hom B A) (h1 h2) :
    C.comp (C.cokerDesc a (C.cokerPi (C.comp a t)) h1)
      (C.cokerDesc (C.comp a t) (C.cokerPi a) h2) = C.id _ :=
  C.cokerDesc_unique _ _ _ (by rw [C.comp_assoc, C.cokerDesc_comp, C.cokerDesc_comp, C.id_comp])

theorem iso_ih {K Q R : C.Obj} (e : CatIso (C := C.toSmallCat) K Q) (p : C.Hom Q R)
    (q : C.Hom R Q) (h : C.comp q p = C.id Q) :
    C.comp (C.comp e.inv q) (C.comp p e.hom) = C.id K := by
  rw [C.comp_assoc, ← C.comp_assoc q, h, C.id_comp, e.inv_hom]

theorem iso_hi {K Q R : C.Obj} (e : CatIso (C := C.toSmallCat) K Q) (p : C.Hom Q R)
    (q : C.Hom R Q) (h : C.comp p q = C.id R) :
    C.comp (C.comp p e.hom) (C.comp e.inv q) = C.id R := by
  rw [C.comp_assoc, ← C.comp_assoc e.hom, e.hom_inv, C.id_comp, h]

theorem natIL {AX BX LX KX AY BY LY KY : C.Obj}
    (aX : C.Hom AX LX) (tX : C.Hom BX AX) (fX : C.Hom LX KX)
    (eX : CatIso (C := C.toSmallCat) KX (C.cokerObj aX)) (heX : C.comp eX.hom fX = C.cokerPi aX)
    (aY : C.Hom AY LY) (tY : C.Hom BY AY) (fY : C.Hom LY KY)
    (eY : CatIso (C := C.toSmallCat) KY (C.cokerObj aY)) (heY : C.comp eY.hom fY = C.cokerPi aY)
    (hl : C.Hom LX LY) (m : C.Hom KX KY) (hm : C.comp m fX = C.comp fY hl)
    (p1X p1Y pd) :
    C.comp (C.comp (C.cokerDesc aY (C.cokerPi (C.comp aY tY)) p1Y) eY.hom) m =
      C.comp (C.cokerDesc (C.comp aX tX) (C.comp (C.cokerPi (C.comp aY tY)) hl) pd)
        (C.comp (C.cokerDesc aX (C.cokerPi (C.comp aX tX)) p1X) eX.hom) := by
  apply coker_ext C aX fX eX heX
  rw [C.comp_assoc, hm, ← C.comp_assoc, C.comp_assoc _ eY.hom, heY, C.cokerDesc_comp,
    C.comp_assoc, C.comp_assoc, heX, C.cokerDesc_comp, C.cokerDesc_comp]

theorem gen_jl1 {A B : C.Obj} (x : C.Hom A B) (y : C.Hom B A) (hxy : C.comp x y = C.id B)
    (k : C.Hom A A) (hk : k = C.id A) (m : C.Hom B B) (hm : m = C.id B) :
    C.comp x (C.comp k y) = C.comp (C.id B) m := by
  rw [hk, hm, C.id_comp, C.id_comp, hxy]

theorem gen_jl2 {A B : C.Obj} (y : C.Hom B A)
    (k : C.Hom A A) (hk : k = C.id A) (m : C.Hom B B) (hm : m = C.id B) :
    C.comp y (C.id B) = C.comp (C.comp k y) m := by
  rw [hk, hm, C.id_comp, C.comp_id]

end Gen

section Fwd2
variable {C C' : PointedCatWithCokers.{v}} {D D' : PointedCat.{v}}
  {Φ : Functor D.toSmallCat C.toSmallCat} (hΦ0 : PreservesZero Φ)
  {Φ' : Functor D'.toSmallCat C'.toSmallCat} (hΦ'0 : PreservesZero Φ')
  (f1 : Functor C.toSmallCat C'.toSmallCat) (f3 : Functor D.toSmallCat D'.toSmallCat)
  (θ : NatIso (f1.comp Φ) (Φ'.comp f3))

theorem iL_f1_prop {X Y : GlueObj C D Φ} (h : GlueHom X Y) :
    C'.comp (f1.map (C.cokerDesc X.glue (C.comp (C.cokerPi Y.glue) h.left) (desc_ok C D Φ h)))
      (f1.map (C.cokerPi X.glue)) = C'.comp (f1.map (C.cokerPi Y.glue)) (f1.map h.left) := by
  rw [← f1.map_comp, C.cokerDesc_comp, f1.map_comp]

noncomputable def isoIL (hf1 : PreservesCokers f1) :
    NatIso (f1.comp (iLF C D Φ hΦ0)) ((iLF C' D' Φ' hΦ'0).comp (f2F hΦ0 hΦ'0 f1 f3 θ)) where
  hom X := C'.comp (C'.cokerDesc (f1.map X.glue)
      (C'.cokerPi (C'.comp (f1.map X.glue) (θ.inv X.right)))
      (p1_ok C' _ _ _ (θ.inv_hom X.right))) (Classical.choose (hf1.2 X.glue)).hom
  inv X := C'.comp (Classical.choose (hf1.2 X.glue)).inv
      (C'.cokerDesc (C'.comp (f1.map X.glue) (θ.inv X.right)) (C'.cokerPi (f1.map X.glue))
        (p2_ok C' _ _))
  inv_hom X := iso_ih C' _ _ _ (d21 C' _ _ _ _)
  hom_inv X := iso_hi C' _ _ _ (d12 C' _ _ _ _)
  nat {X Y} h := natIL C' _ _ _ _ (Classical.choose_spec (hf1.2 X.glue)) _ _ _ _
    (Classical.choose_spec (hf1.2 Y.glue)) _ _ (iL_f1_prop f1 h) _ _ _

def isoI (e3 : CatIso (C := D'.toSmallCat) (f3.obj D.zero) D'.zero) :
    NatIso ((f2F hΦ0 hΦ'0 f1 f3 θ).comp (iF C D Φ hΦ0)) ((iF C' D' Φ' hΦ'0).comp f1) where
  hom c := ⟨C'.id _, e3.hom, by
    obtain ⟨e⟩ := hΦ'0
    exact from_iso_zero C'.toPointedCat (isoTrans C'.toPointedCat (isoMap Φ' e3) e) _ _⟩
  inv c := ⟨C'.id _, e3.inv, phi0_from C' D' Φ' hΦ'0 _ _⟩
  inv_hom c := ghom_ext (C'.id_comp _) e3.inv_hom
  hom_inv c := ghom_ext (C'.id_comp _) e3.hom_inv
  nat f := ghom_ext ((C'.id_comp _).trans (C'.comp_id _).symm)
    ((D'.toZero_unique _).trans (D'.toZero_unique _).symm)

def isoJL :
    NatIso ((f2F hΦ0 hΦ'0 f1 f3 θ).comp (jLF C D Φ hΦ0)) ((jLF C' D' Φ' hΦ'0).comp f3) where
  hom d := ⟨θ.hom d, D'.id _, gen_jl1 C' _ _ (θ.hom_inv d) _ (f1.map_id _) _ (Φ'.map_id _)⟩
  inv d := ⟨θ.inv d, D'.id _, gen_jl2 C' _ _ (f1.map_id _) _ (Φ'.map_id _)⟩
  inv_hom d := ghom_ext (θ.inv_hom d) (D'.id_comp _)
  hom_inv d := ghom_ext (θ.hom_inv d) (D'.id_comp _)
  nat r := ghom_ext (θ.nat r) ((D'.id_comp _).trans (D'.comp_id _).symm)

def isoJR (e1 : CatIso (C := C'.toSmallCat) (f1.obj C.zero) C'.zero) :
    NatIso ((f2F hΦ0 hΦ'0 f1 f3 θ).comp (jRF C D Φ hΦ0)) ((jRF C' D' Φ' hΦ'0).comp f3) where
  hom d := ⟨e1.hom, D'.id _, (C'.toZero_unique _).trans (C'.toZero_unique _).symm⟩
  inv d := ⟨e1.inv, D'.id _, to_iso_zero C'.toPointedCat e1 _ _⟩
  inv_hom d := ghom_ext e1.inv_hom (D'.id_comp _)
  hom_inv d := ghom_ext e1.hom_inv (D'.id_comp _)
  nat r := ghom_ext ((C'.toZero_unique _).trans (C'.toZero_unique _).symm)
    ((D'.id_comp _).trans (D'.comp_id _).symm)

theorem glue_fwd (hf1 : PreservesCokers f1) (hf3 : PreservesZero f3)
    (θ' : NatIso (f1.comp Φ) (Φ'.comp f3)) :
    ∃ f2, CatRecollementCommutes (glueRec C D Φ hΦ0) (glueRec C' D' Φ' hΦ'0) f1 f2 f3 := by
  obtain ⟨e3⟩ := hf3
  obtain ⟨e1⟩ := hf1.1
  exact ⟨f2F hΦ0 hΦ'0 f1 f3 θ', ⟨isoIL hΦ0 hΦ'0 f1 f3 θ' hf1⟩, ⟨isoI hΦ0 hΦ'0 f1 f3 θ' e3⟩,
    ⟨nrefl ((iRF C' D' Φ' hΦ'0).comp (f2F hΦ0 hΦ'0 f1 f3 θ'))⟩, ⟨isoJL hΦ0 hΦ'0 f1 f3 θ'⟩,
    ⟨nrefl ((jF C' D' Φ' hΦ'0).comp (f2F hΦ0 hΦ'0 f1 f3 θ'))⟩, ⟨isoJR hΦ0 hΦ'0 f1 f3 θ' e1⟩⟩

end Fwd2

end OMA.S_mo_473166.Hx

namespace OMA.S_mo_473166.Hx

theorem part3 (C C' : PointedCatWithCokers.{v}) (D D' : PointedCat.{v})
    (Φ : Functor D.toSmallCat C.toSmallCat) (hΦ0 : PreservesZero Φ)
    (Φ' : Functor D'.toSmallCat C'.toSmallCat) (hΦ'0 : PreservesZero Φ') :
    ∃ (R : CatRecollement C.toPointedCat (GlueCat C D Φ hΦ0) D)
      (R' : CatRecollement C'.toPointedCat (GlueCat C' D' Φ' hΦ'0) D'),
      Nonempty (NatIso (R.iR.comp R.jL) Φ) ∧
      Nonempty (NatIso (R'.iR.comp R'.jL) Φ') ∧
      ∀ (f1 : Functor C.toSmallCat C'.toSmallCat) (hf1 : PreservesCokers f1)
        (f3 : Functor D.toSmallCat D'.toSmallCat) (hf3 : PreservesZero f3),
        (∃ (f2 : Functor (GlueCat C D Φ hΦ0).toSmallCat (GlueCat C' D' Φ' hΦ'0).toSmallCat),
           CatRecollementCommutes R R' f1 f2 f3) ↔
        Nonempty (NatIso (f1.comp Φ) (Φ'.comp f3)) := by
  refine ⟨glueRec C D Φ hΦ0, glueRec C' D' Φ' hΦ'0, ⟨nrefl Φ⟩, ⟨nrefl Φ'⟩,
    fun f1 hf1 f3 hf3 => ⟨?_, ?_⟩⟩
  · rintro ⟨f2, -, -, ⟨h3⟩, ⟨h4⟩, -, -⟩
    exact ⟨nglue f1 f2 f3 _ _ _ _ h3 h4⟩
  · rintro ⟨θ⟩
    exact glue_fwd hΦ0 hΦ'0 f1 f3 hf1 hf3 θ

def B2 : PtdSet := ⟨Bool, false⟩

theorem ps_noiso (a : PointedSetCat.Hom B2 PointedSetCat.zero)
    (b : PointedSetCat.Hom PointedSetCat.zero B2) :
    PointedSetCat.comp b a ≠ PointedSetCat.id B2 := by
  intro h
  have h1 := congrArg (fun m : ULift (PtdHom _ _) => m.down.toFun true) h
  change b.down.toFun (a.down.toFun true) = true at h1
  have hp : a.down.toFun true = PointedSetCat.zero.pt := rfl
  rw [hp, b.down.map_pt] at h1
  exact Bool.false_ne_true h1

theorem idPC : PreservesCokers (Functor.idFun PointedSetCat.toSmallCat) :=
  ⟨⟨isoRefl PointedSetCat.toPointedCat _⟩,
    fun _ => ⟨isoRefl PointedSetCat.toPointedCat _, PointedSetCat.id_comp _⟩⟩

theorem part4bc :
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
  refine ⟨glueRec _ _ _ _, glueRec _ _ _ _, ?_, ?_, ?_⟩
  · rintro ⟨α⟩
    exact ps_noiso (α.hom B2) (α.inv B2) (α.inv_hom B2)
  · exact glue_fwd _ _ _ _ idPC ⟨isoRefl PointedSetCat.toPointedCat _⟩
      (nrefl (Functor.idFun PointedSetCat.toSmallCat))
  · rintro ⟨f2, -, -, ⟨h3⟩, ⟨h4⟩, -, -⟩
    have β := nglue _ f2 _ _ _ _ _ h3 h4
    exact ps_noiso (β.inv B2) (β.hom B2) (β.hom_inv B2)

theorem solAux : type_of% @OMA.S_mo_473166.main.{v} :=
  ⟨fun R R' f1 f2 f3 h => part1 R R' f1 f2 f3 h, part2, part3, part4a, part4bc⟩

end OMA.S_mo_473166.Hx

theorem OMA.solution : type_of% @OMA.S_mo_473166.main := OMA.S_mo_473166.Hx.solAux
