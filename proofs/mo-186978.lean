import OMAStatements.S_mo_186978

namespace OMA

open OMA.S_mo_186978

/-! ### Helper lemmas for `CRing` algebra -/

private lemma cring_mul_zero (A : CRing) (a : A.carrier) : A.mul a A.zero = A.zero := by
  have h1 := A.left_distrib a A.zero A.zero
  rw [A.zero_add] at h1
  have h2 := congrArg (fun z => A.add z (A.neg (A.mul a A.zero))) h1
  rw [A.add_neg, A.add_assoc, A.add_neg, A.add_zero] at h2
  exact h2.symm

private lemma cring_zero_mul (A : CRing) (a : A.carrier) : A.mul A.zero a = A.zero := by
  rw [A.mul_comm]; exact cring_mul_zero A a

private lemma cring_neg_zero (A : CRing) : A.neg A.zero = A.zero := by
  have h := A.add_neg A.zero
  rw [A.zero_add] at h
  exact h

private lemma cring_mul_neg (A : CRing) (a b : A.carrier) :
    A.mul a (A.neg b) = A.neg (A.mul a b) := by
  have h0 : A.add (A.mul a b) (A.mul a (A.neg b)) = A.zero := by
    rw [← A.left_distrib, A.add_neg, cring_mul_zero]
  have h1 := congrArg (fun z => A.add (A.neg (A.mul a b)) z) h0
  rw [A.add_zero, ← A.add_assoc, A.add_comm (A.neg (A.mul a b)),
    A.add_neg, A.zero_add] at h1
  exact h1

private lemma cring_neg_mul (A : CRing) (a b : A.carrier) :
    A.mul (A.neg a) b = A.neg (A.mul a b) := by
  rw [A.mul_comm, cring_mul_neg, A.mul_comm]

private lemma cring_neg_neg (A : CRing) (a : A.carrier) : A.neg (A.neg a) = a := by
  have h0 := A.add_neg (A.neg a)
  have h1 := congrArg (fun z => A.add a z) h0
  rw [A.add_zero, ← A.add_assoc, A.add_neg, A.zero_add] at h1
  exact h1

private lemma cring_hom_neg {A B : CRing} (f : CRingHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h0 : B.add (f.toFun a) (f.toFun (A.neg a)) = B.zero := by
    rw [← f.map_add, A.add_neg, f.map_zero]
  have h1 := congrArg (fun z => B.add (B.neg (f.toFun a)) z) h0
  rw [← B.add_assoc, B.add_comm (B.neg _), B.add_neg, B.zero_add, B.add_zero] at h1
  exact h1

private lemma cring_right_distrib (A : CRing) (a b c : A.carrier) :
    A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm c a, A.mul_comm c b]

/-! ### Part 1: Slice–Tangent Equivalences -/

private def sliceSliceIso (C : Cat) (X : C.Obj) (u : SliceObj C X) :
    CatIso (SliceCat (SliceCat C X) u) (SliceCat C u.dom) where
  toFun :=
    { obj := fun w => ⟨w.dom.dom, w.proj.hom⟩
      map := fun f => ⟨f.hom.hom, congrArg SliceHom.hom f.comm⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  invFun :=
    { obj := fun v => ⟨⟨v.dom, C.comp v.proj u.proj⟩, ⟨v.proj, rfl⟩⟩
      map := fun {v w} g =>
        ⟨⟨g.hom, by rw [← C.comp_assoc, g.comm]⟩,
          by
            change SliceHom.mk (C := C) (X := X) (u := ⟨v.dom, C.comp v.proj u.proj⟩) (v := u)
              (C.comp g.hom w.proj) _ = SliceHom.mk v.proj rfl
            congr 1; exact g.comm⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  left_inv_obj := fun w => by
    cases w with
    | mk wd wp =>
      cases wd with
      | mk wdd wdp =>
        cases wp with
        | mk wph wpc =>
          dsimp only at wph wpc; subst wdp; rfl
  right_inv_obj := fun _ => rfl
  left_inv_map := fun {w1 w2} f => by
    cases w1 with | mk w1d w1p =>
    cases w1d with | mk w1dd w1dp =>
    cases w1p with | mk w1ph w1pc =>
    cases w2 with | mk w2d w2p =>
    cases w2d with | mk w2dd w2dp =>
    cases w2p with | mk w2ph w2pc =>
    cases f with | mk fh fc =>
    cases fh with | mk fhh fhc =>
    dsimp only at w1ph w1pc w2ph w2pc fhh fhc fc; subst w1dp; subst w2dp; rfl
  right_inv_map := fun g => by cases g; rfl

/-- Transport an abelian group structure from `(C / X) / u` to `C / u.dom`. -/
private def abFromDoubleSlice (C : Cat) (L : HasFinLim C) (X : C.Obj) (u : SliceObj C X)
    (A : AbObj (SliceCat (SliceCat C X) u) (sliceFinLim (SliceCat C X) (sliceFinLim C L X) u)) :
    AbObj (SliceCat C u.dom) (sliceFinLim C L u.dom) where
  carrier := ⟨A.carrier.dom.dom, A.carrier.proj.hom⟩
  struct :=
    { zero := ⟨A.struct.zero.hom.hom, congrArg SliceHom.hom A.struct.zero.comm⟩
      add := ⟨A.struct.add.hom.hom, congrArg SliceHom.hom A.struct.add.comm⟩
      neg := ⟨A.struct.neg.hom.hom, congrArg SliceHom.hom A.struct.neg.comm⟩
      add_assoc := by
        have h := congrArg (fun k => k.hom.hom) A.struct.add_assoc
        change SliceHom.mk (C := C) (X := u.dom) _ _ = SliceHom.mk (C := C) (X := u.dom) _ _
        congr 1
      zero_add := by
        have h := congrArg (fun k => k.hom.hom) A.struct.zero_add
        change SliceHom.mk (C := C) (X := u.dom) _ _ = SliceHom.mk (C := C) (X := u.dom) _ _
        congr 1
      add_zero := by
        have h := congrArg (fun k => k.hom.hom) A.struct.add_zero
        change SliceHom.mk (C := C) (X := u.dom) _ _ = SliceHom.mk (C := C) (X := u.dom) _ _
        congr 1
      add_comm := by
        have h := congrArg (fun k => k.hom.hom) A.struct.add_comm
        change SliceHom.mk (C := C) (X := u.dom) _ _ = SliceHom.mk (C := C) (X := u.dom) _ _
        congr 1
      add_neg := by
        have h := congrArg (fun k => k.hom.hom) A.struct.add_neg
        change SliceHom.mk (C := C) (X := u.dom) _ _ = SliceHom.mk (C := C) (X := u.dom) _ _
        congr 1 }

/-- Transport an abelian group structure from `C / u.dom` to `(C / X) / u`. -/
private def abToDoubleSlice (C : Cat) (L : HasFinLim C) (X : C.Obj) (u : SliceObj C X)
    (B : AbObj (SliceCat C u.dom) (sliceFinLim C L u.dom)) :
    AbObj (SliceCat (SliceCat C X) u) (sliceFinLim (SliceCat C X) (sliceFinLim C L X) u) where
  carrier := ⟨⟨B.carrier.dom, C.comp B.carrier.proj u.proj⟩, ⟨B.carrier.proj, rfl⟩⟩
  struct :=
    { zero :=
        ⟨⟨B.struct.zero.hom,
          (C.comp_assoc B.struct.zero.hom B.carrier.proj u.proj).symm.trans
            ((congrArg (fun k => C.comp k u.proj) B.struct.zero.comm).trans (C.id_comp u.proj))⟩,
          by
            change SliceHom.mk (C := C) (X := X) (u := u) (v := u)
              (C.comp B.struct.zero.hom B.carrier.proj) _ =
              SliceHom.mk (C := C) (X := X) (u := u) (v := u) (C.id u.dom) _
            congr 1; exact B.struct.zero.comm⟩
      add :=
        ⟨⟨B.struct.add.hom,
          (C.comp_assoc B.struct.add.hom B.carrier.proj u.proj).symm.trans
            ((congrArg (fun k => C.comp k u.proj) B.struct.add.comm).trans
              (C.comp_assoc (L.pbFst B.carrier.proj B.carrier.proj) B.carrier.proj u.proj))⟩,
          by
            let domP : SliceObj C X :=
              ⟨L.pb B.carrier.proj B.carrier.proj,
                C.comp (L.pbFst B.carrier.proj B.carrier.proj) (C.comp B.carrier.proj u.proj)⟩
            change SliceHom.mk (C := C) (X := X) (u := domP) (v := u)
              (C.comp B.struct.add.hom B.carrier.proj) _ =
              SliceHom.mk (C := C) (X := X) (u := domP) (v := u)
                (C.comp (L.pbFst B.carrier.proj B.carrier.proj) B.carrier.proj) _
            congr 1; exact B.struct.add.comm⟩
      neg :=
        ⟨⟨B.struct.neg.hom,
          (C.comp_assoc B.struct.neg.hom B.carrier.proj u.proj).symm.trans
            (congrArg (fun k => C.comp k u.proj) B.struct.neg.comm)⟩,
          by
            let domN : SliceObj C X := ⟨B.carrier.dom, C.comp B.carrier.proj u.proj⟩
            change SliceHom.mk (C := C) (X := X) (u := domN) (v := u)
              (C.comp B.struct.neg.hom B.carrier.proj) _ =
              SliceHom.mk (C := C) (X := X) (u := domN) (v := u) B.carrier.proj rfl
            congr 1; exact B.struct.neg.comm⟩
      add_assoc := by
        have h := congrArg SliceHom.hom B.struct.add_assoc
        change SliceHom.mk (C := SliceCat C X) (X := u) (SliceHom.mk _ _) _ =
          SliceHom.mk (C := SliceCat C X) (X := u) (SliceHom.mk _ _) _
        congr 1; congr 1
      zero_add := by
        have h := congrArg SliceHom.hom B.struct.zero_add
        change SliceHom.mk (C := SliceCat C X) (X := u) (SliceHom.mk _ _) _ =
          SliceHom.mk (C := SliceCat C X) (X := u) (SliceHom.mk _ _) _
        congr 1; congr 1
      add_zero := by
        have h := congrArg SliceHom.hom B.struct.add_zero
        change SliceHom.mk (C := SliceCat C X) (X := u) (SliceHom.mk _ _) _ =
          SliceHom.mk (C := SliceCat C X) (X := u) (SliceHom.mk _ _) _
        congr 1; congr 1
      add_comm := by
        have h := congrArg SliceHom.hom B.struct.add_comm
        change SliceHom.mk (C := SliceCat C X) (X := u) (SliceHom.mk _ _) _ =
          SliceHom.mk (C := SliceCat C X) (X := u) (SliceHom.mk _ _) _
        congr 1; congr 1
      add_neg := by
        have h := congrArg SliceHom.hom B.struct.add_neg
        change SliceHom.mk (C := SliceCat C X) (X := u) (SliceHom.mk _ _) _ =
          SliceHom.mk (C := SliceCat C X) (X := u) (SliceHom.mk _ _) _
        congr 1; congr 1 }

private lemma abToFromDoubleSlice (C : Cat) (L : HasFinLim C) (X : C.Obj) (u : SliceObj C X)
    (A : AbObj (SliceCat (SliceCat C X) u) (sliceFinLim (SliceCat C X) (sliceFinLim C L X) u)) :
    abToDoubleSlice C L X u (abFromDoubleSlice C L X u A) = A := by
  cases A with
  | mk Ac As =>
    cases Ac with
    | mk Acd Acp =>
      cases Acd with
      | mk Acdd Acdp =>
        cases Acp with
        | mk Acph Acpc =>
          dsimp only at Acph Acpc As; subst Acdp
          cases As with
          | mk Az Aa An _ _ _ _ _ =>
            cases Az with | mk Azh Azc =>
            cases Azh with | mk Azhh Azhc =>
            cases Aa with | mk Aah Aac =>
            cases Aah with | mk Aahh Aahc =>
            cases An with | mk Anh Anc =>
            cases Anh with | mk Anhh Anhc =>
            rfl

private lemma abFromToDoubleSlice (C : Cat) (L : HasFinLim C) (X : C.Obj) (u : SliceObj C X)
    (B : AbObj (SliceCat C u.dom) (sliceFinLim C L u.dom)) :
    abFromDoubleSlice C L X u (abToDoubleSlice C L X u B) = B := by
  cases B with
  | mk Bc Bs =>
    cases Bc with | mk Bcd Bcp =>
    cases Bs with | mk Bz Ba Bn _ _ _ _ _ =>
    cases Bz with | mk Bzh Bzc =>
    cases Ba with | mk Bah Bac =>
    cases Bn with | mk Bnh Bnc =>
    rfl

private def abDoubleSliceIso (C : Cat) (L : HasFinLim C) (X : C.Obj) (u : SliceObj C X) :
    CatIso
      (AbCat (SliceCat (SliceCat C X) u) (sliceFinLim (SliceCat C X) (sliceFinLim C L X) u))
      (AbCat (SliceCat C u.dom) (sliceFinLim C L u.dom)) where
  toFun :=
    { obj := abFromDoubleSlice C L X u
      map := fun f =>
        { hom := ⟨f.hom.hom.hom, congrArg SliceHom.hom f.hom.comm⟩
          hom_zero := by
            have h := congrArg (fun k => k.hom.hom) f.hom_zero
            change SliceHom.mk (C := C) (X := u.dom) _ _ = SliceHom.mk (C := C) (X := u.dom) _ _
            congr 1
          hom_add := by
            have h := congrArg (fun k => k.hom.hom) f.hom_add
            change SliceHom.mk (C := C) (X := u.dom) _ _ = SliceHom.mk (C := C) (X := u.dom) _ _
            congr 1 }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  invFun :=
    { obj := abToDoubleSlice C L X u
      map := fun {B1 B2} g =>
        { hom :=
            ⟨⟨g.hom.hom,
              (C.comp_assoc g.hom.hom B2.carrier.proj u.proj).symm.trans
                (congrArg (fun k => C.comp k u.proj) g.hom.comm)⟩,
              by
                let dom1 : SliceObj C X := ⟨B1.carrier.dom, C.comp B1.carrier.proj u.proj⟩
                change SliceHom.mk (C := C) (X := X) (u := dom1) (v := u)
                  (C.comp g.hom.hom B2.carrier.proj) _ =
                  SliceHom.mk (C := C) (X := X) (u := dom1) (v := u) B1.carrier.proj rfl
                congr 1; exact g.hom.comm⟩
          hom_zero := by
            have h := congrArg SliceHom.hom g.hom_zero
            change SliceHom.mk (C := SliceCat C X) (X := u) (SliceHom.mk _ _) _ =
              SliceHom.mk (C := SliceCat C X) (X := u) (SliceHom.mk _ _) _
            congr 1; congr 1
          hom_add := by
            have h := congrArg SliceHom.hom g.hom_add
            change SliceHom.mk (C := SliceCat C X) (X := u) (SliceHom.mk _ _) _ =
              SliceHom.mk (C := SliceCat C X) (X := u) (SliceHom.mk _ _) _
            congr 1; congr 1 }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  left_inv_obj := abToFromDoubleSlice C L X u
  right_inv_obj := abFromToDoubleSlice C L X u
  left_inv_map := fun {A1 A2} f => by
    cases A1 with | mk Ac1 As1 =>
    cases Ac1 with | mk Acd1 Acp1 =>
    cases Acd1 with | mk Acdd1 Acdp1 =>
    cases Acp1 with | mk Acph1 Acpc1 =>
    cases A2 with | mk Ac2 As2 =>
    cases Ac2 with | mk Acd2 Acp2 =>
    cases Acd2 with | mk Acdd2 Acdp2 =>
    cases Acp2 with | mk Acph2 Acpc2 =>
    dsimp only at Acph1 Acpc1 Acph2 Acpc2 As1 As2 f; subst Acdp1; subst Acdp2
    cases f with | mk fh _ _ =>
    cases fh with | mk fhh _ =>
    cases fhh with | mk fhhh _ =>
    cases As1 with | mk Az1 Aa1 An1 _ _ _ _ _ =>
    cases Az1 with | mk Azh1 _ => cases Azh1 with | mk _ _ =>
    cases Aa1 with | mk Aah1 _ => cases Aah1 with | mk _ _ =>
    cases An1 with | mk Anh1 _ => cases Anh1 with | mk _ _ =>
    cases As2 with | mk Az2 Aa2 An2 _ _ _ _ _ =>
    cases Az2 with | mk Azh2 _ => cases Azh2 with | mk _ _ =>
    cases Aa2 with | mk Aah2 _ => cases Aah2 with | mk _ _ =>
    cases An2 with | mk Anh2 _ => cases Anh2 with | mk _ _ =>
    rfl
  right_inv_map := fun {B1 B2} g => by
    cases B1 with | mk Bc1 Bs1 => cases Bc1 with | mk _ _ =>
    cases Bs1 with | mk Bz1 Ba1 Bn1 _ _ _ _ _ =>
    cases Bz1 with | mk _ _ => cases Ba1 with | mk _ _ => cases Bn1 with | mk _ _ =>
    cases B2 with | mk Bc2 Bs2 => cases Bc2 with | mk _ _ =>
    cases Bs2 with | mk Bz2 Ba2 Bn2 _ _ _ _ _ =>
    cases Bz2 with | mk _ _ => cases Ba2 with | mk _ _ => cases Bn2 with | mk _ _ =>
    cases g with | mk gh _ _ => cases gh with | mk _ _ =>
    rfl

private def tangentSliceOverIso (C : Cat) (L : HasFinLim C) (X : C.Obj) :
    CatIso (TangentSliceCat C L X) (TangentOverCat C L X) where
  toFun :=
    { obj := fun P => ⟨P.base.dom, P.base.proj, abFromDoubleSlice C L X P.base P.fiber⟩
      map := fun f =>
        { tanHom :=
            { baseMap := f.baseMap.hom
              totalMap := f.totalMap.hom
              proj_comm := congrArg SliceHom.hom f.proj_comm
              zero_comm := congrArg SliceHom.hom f.zero_comm
              add_comm := congrArg SliceHom.hom f.add_comm }
          over_comm := f.baseMap.comm }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  invFun :=
    { obj := fun P => ⟨⟨P.base, P.overX⟩, abToDoubleSlice C L X ⟨P.base, P.overX⟩ P.fiber⟩
      map := fun {P Q} g =>
        { baseMap := ⟨g.tanHom.baseMap, g.over_comm⟩
          totalMap :=
            ⟨g.tanHom.totalMap, by
              change C.comp g.tanHom.totalMap (C.comp Q.fiber.carrier.proj Q.overX) =
                C.comp P.fiber.carrier.proj P.overX
              rw [← C.comp_assoc, g.tanHom.proj_comm, C.comp_assoc, g.over_comm]⟩
          proj_comm := by
            let domP : SliceObj C X := ⟨P.fiber.carrier.dom, C.comp P.fiber.carrier.proj P.overX⟩
            let domQ : SliceObj C X := ⟨Q.base, Q.overX⟩
            change SliceHom.mk (C := C) (X := X) (u := domP) (v := domQ)
              (C.comp g.tanHom.totalMap Q.fiber.carrier.proj) _ =
              SliceHom.mk (C := C) (X := X) (u := domP) (v := domQ)
                (C.comp P.fiber.carrier.proj g.tanHom.baseMap) _
            congr 1; exact g.tanHom.proj_comm
          zero_comm := by
            let domP : SliceObj C X := ⟨P.base, P.overX⟩
            let domQ : SliceObj C X := ⟨Q.fiber.carrier.dom, C.comp Q.fiber.carrier.proj Q.overX⟩
            change SliceHom.mk (C := C) (X := X) (u := domP) (v := domQ)
              (C.comp P.fiber.struct.zero.hom g.tanHom.totalMap) _ =
              SliceHom.mk (C := C) (X := X) (u := domP) (v := domQ)
                (C.comp g.tanHom.baseMap Q.fiber.struct.zero.hom) _
            congr 1; exact g.tanHom.zero_comm
          add_comm := by
            have h := g.tanHom.add_comm
            change SliceHom.mk (C := C) (X := X) _ _ = SliceHom.mk (C := C) (X := X) _ _
            congr 1 }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  left_inv_obj := fun P => by
    cases P with
    | mk Pb Pf =>
      have h := abToFromDoubleSlice C L X Pb Pf
      cases Pb with | mk Pbd Pbp =>
      exact congrArg (TangentObj.mk (C := SliceCat C X) (L := sliceFinLim C L X)
        (SliceObj.mk Pbd Pbp)) h
  right_inv_obj := fun P => by
    cases P with
    | mk Pb Po Pf =>
      have h := abFromToDoubleSlice C L X ⟨Pb, Po⟩ Pf
      exact congrArg (TangentOverObj.mk Pb Po) h
  left_inv_map := fun {P Q} f => by
    cases P with | mk Pb Pf =>
    cases Pb with | mk Pbd Pbp =>
    cases Pf with | mk Pfc Pfs =>
    cases Pfc with | mk Pfcd Pfcp =>
    cases Pfcd with | mk Pfcdd Pfcdp =>
    cases Pfcp with | mk Pfcph Pfcpc =>
    cases Q with | mk Qb Qf =>
    cases Qb with | mk Qbd Qbp =>
    cases Qf with | mk Qfc Qfs =>
    cases Qfc with | mk Qfcd Qfcp =>
    cases Qfcd with | mk Qfcdd Qfcdp =>
    cases Qfcp with | mk Qfcph Qfcpc =>
    dsimp only at Pfcph Pfcpc Qfcph Qfcpc Pfs Qfs f; subst Pfcdp; subst Qfcdp
    cases f with | mk fb ft _ _ _ =>
    cases fb with | mk _ _ => cases ft with | mk _ _ =>
    cases Pfs with | mk Pz Pa Pn _ _ _ _ _ =>
    cases Pz with | mk Pzh _ => cases Pzh with | mk _ _ =>
    cases Pa with | mk Pah _ => cases Pah with | mk _ _ =>
    cases Pn with | mk Pnh _ => cases Pnh with | mk _ _ =>
    cases Qfs with | mk Qz Qa Qn _ _ _ _ _ =>
    cases Qz with | mk Qzh _ => cases Qzh with | mk _ _ =>
    cases Qa with | mk Qah _ => cases Qah with | mk _ _ =>
    cases Qn with | mk Qnh _ => cases Qnh with | mk _ _ =>
    rfl
  right_inv_map := fun {P Q} g => by
    cases P with | mk Pb Po Pf =>
    cases Pf with | mk Pfc Pfs => cases Pfc with | mk _ _ =>
    cases Pfs with | mk Pz Pa Pn _ _ _ _ _ =>
    cases Pz with | mk _ _ => cases Pa with | mk _ _ => cases Pn with | mk _ _ =>
    cases Q with | mk Qb Qo Qf =>
    cases Qf with | mk Qfc Qfs => cases Qfc with | mk _ _ =>
    cases Qfs with | mk Qz Qa Qn _ _ _ _ _ =>
    cases Qz with | mk _ _ => cases Qa with | mk _ _ => cases Qn with | mk _ _ =>
    cases g with | mk gt _ => cases gt with | mk _ _ _ _ _ =>
    rfl

/-! ### Part 2: Infinitesimal Linearity ⇒ Canonical Abelian Group Object Structure on `TX` -/

private lemma prodMap_comp {C : Cat} (L : HasFinLim C) {A₁ A₂ B₁ B₂ D₁ D₂ : C.Obj}
    (f₁ : C.Hom A₁ B₁) (f₂ : C.Hom A₂ B₂) (g₁ : C.Hom B₁ D₁) (g₂ : C.Hom B₂ D₂) :
    C.comp (prodMap L f₁ f₂) (prodMap L g₁ g₂) = prodMap L (C.comp f₁ g₁) (C.comp f₂ g₂) := by
  apply L.pair_unique
  · dsimp only [prodMap]; rw [C.comp_assoc, L.pair_fst, ← C.comp_assoc, L.pair_fst, C.comp_assoc]
  · dsimp only [prodMap]; rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc, L.pair_snd, C.comp_assoc]

private lemma prodMap_id {C : Cat} (L : HasFinLim C) (A B : C.Obj) :
    prodMap L (C.id A) (C.id B) = C.id (L.prod A B) := by
  symm; apply L.pair_unique
  · rw [C.id_comp, C.comp_id]
  · rw [C.id_comp, C.comp_id]

private lemma expPrecomp_id {C : Cat} (L : HasFinLim C) {A X : C.Obj}
    (eA : ExpObj C L A X) : expPrecomp L eA eA (C.id A) = C.id eA.obj := by
  symm; apply eA.curry_unique
  rw [prodMap_id, C.id_comp]

private lemma expPrecomp_comp {C : Cat} (L : HasFinLim C) {A B D X : C.Obj}
    (eA : ExpObj C L A X) (eB : ExpObj C L B X) (eD : ExpObj C L D X)
    (α : C.Hom A B) (β : C.Hom B D) :
    C.comp (expPrecomp L eB eD β) (expPrecomp L eA eB α) =
      expPrecomp L eA eD (C.comp α β) := by
  apply eA.curry_unique
  calc
    C.comp (prodMap L (C.comp (expPrecomp L eB eD β) (expPrecomp L eA eB α)) (C.id A)) eA.ev
      = C.comp (C.comp (prodMap L (expPrecomp L eB eD β) (C.id A))
          (prodMap L (expPrecomp L eA eB α) (C.id A))) eA.ev := by
        rw [prodMap_comp, C.id_comp]
    _ = C.comp (prodMap L (expPrecomp L eB eD β) (C.id A))
          (C.comp (prodMap L (expPrecomp L eA eB α) (C.id A)) eA.ev) := C.comp_assoc _ _ _
    _ = C.comp (prodMap L (expPrecomp L eB eD β) (C.id A))
          (C.comp (prodMap L (C.id eB.obj) α) eB.ev) := by dsimp only [expPrecomp]; rw [eA.ev_curry]
    _ = C.comp (C.comp (prodMap L (expPrecomp L eB eD β) (C.id A))
          (prodMap L (C.id eB.obj) α)) eB.ev := (C.comp_assoc _ _ _).symm
    _ = C.comp (prodMap L (expPrecomp L eB eD β) α) eB.ev := by
        rw [prodMap_comp, C.comp_id, C.id_comp]
    _ = C.comp (C.comp (prodMap L (C.id eD.obj) α)
          (prodMap L (expPrecomp L eB eD β) (C.id B))) eB.ev := by
        rw [prodMap_comp, C.id_comp, C.comp_id]
    _ = C.comp (prodMap L (C.id eD.obj) α)
          (C.comp (prodMap L (expPrecomp L eB eD β) (C.id B)) eB.ev) := C.comp_assoc _ _ _
    _ = C.comp (prodMap L (C.id eD.obj) α)
          (C.comp (prodMap L (C.id eD.obj) β) eD.ev) := by dsimp only [expPrecomp]; rw [eB.ev_curry]
    _ = C.comp (C.comp (prodMap L (C.id eD.obj) α) (prodMap L (C.id eD.obj) β)) eD.ev :=
        (C.comp_assoc _ _ _).symm
    _ = C.comp (prodMap L (C.id eD.obj) (C.comp α β)) eD.ev := by
        rw [prodMap_comp, C.id_comp]

private lemma expPrecomp_evalPt_aux {C : Cat} (L : HasFinLim C) {A B X : C.Obj}
    (eA : ExpObj C L A X) (eB : ExpObj C L B X)
    (α : C.Hom A B) (ptA : C.Hom L.term A) (ptB : C.Hom L.term B)
    (hpt : C.comp ptA α = ptB) :
    C.comp (expPrecomp L eA eB α) (expEvalPt L eA ptA) = expEvalPt L eB ptB := by
  unfold expPrecomp expEvalPt
  rw [← C.comp_assoc]
  let g := eA.curry (C.comp (prodMap L (C.id eB.obj) α) eB.ev)
  have h1L : C.comp g (L.pair (C.id eA.obj) (C.comp (L.toTerm eA.obj) ptA)) =
      L.pair g (C.comp (L.toTerm eB.obj) ptA) := by
    apply L.pair_unique
    · rw [C.comp_assoc, L.pair_fst, C.comp_id]
    · rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc,
        L.toTerm_unique (C.comp g (L.toTerm eA.obj))]
  have h1R : C.comp (L.pair (C.id eB.obj) (C.comp (L.toTerm eB.obj) ptA))
        (prodMap L g (C.id A)) =
      L.pair g (C.comp (L.toTerm eB.obj) ptA) := by
    apply L.pair_unique
    · dsimp only [prodMap]
      rw [C.comp_assoc, L.pair_fst, ← C.comp_assoc, L.pair_fst, C.id_comp]
    · dsimp only [prodMap]
      rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc, L.pair_snd, C.comp_id]
  rw [h1L, ← h1R, C.comp_assoc, eA.ev_curry, ← C.comp_assoc]
  have h2 :
      C.comp (L.pair (C.id eB.obj) (C.comp (L.toTerm eB.obj) ptA))
        (prodMap L (C.id eB.obj) α) =
      L.pair (C.id eB.obj) (C.comp (L.toTerm eB.obj) ptB) := by
    apply L.pair_unique
    · dsimp only [prodMap]
      rw [C.comp_assoc, L.pair_fst, ← C.comp_assoc, L.pair_fst, C.id_comp]
    · dsimp only [prodMap]
      rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc, L.pair_snd, C.comp_assoc, hpt]
  rw [h2]

private lemma expPrecomp_const {C : Cat} (L : HasFinLim C) {A X : C.Obj}
    (eA : ExpObj C L A X) (ptA : C.Hom L.term A) :
    expPrecomp L eA eA (C.comp (L.toTerm A) ptA) =
      C.comp (expEvalPt L eA ptA) (eA.curry L.fst) := by
  symm; apply eA.curry_unique
  calc
    C.comp (prodMap L (C.comp (expEvalPt L eA ptA) (eA.curry L.fst)) (C.id A)) eA.ev
      = C.comp (C.comp (prodMap L (expEvalPt L eA ptA) (C.id A))
          (prodMap L (eA.curry L.fst) (C.id A))) eA.ev := by
        rw [prodMap_comp, C.id_comp]
    _ = C.comp (prodMap L (expEvalPt L eA ptA) (C.id A))
          (C.comp (prodMap L (eA.curry L.fst) (C.id A)) eA.ev) := C.comp_assoc _ _ _
    _ = C.comp (prodMap L (expEvalPt L eA ptA) (C.id A)) L.fst := by rw [eA.ev_curry]
    _ = C.comp L.fst (expEvalPt L eA ptA) := L.pair_fst _ _
    _ = C.comp (C.comp L.fst (L.pair (C.id eA.obj) (C.comp (L.toTerm eA.obj) ptA))) eA.ev := by
        unfold expEvalPt; rw [← C.comp_assoc]
    _ = C.comp (prodMap L (C.id eA.obj) (C.comp (L.toTerm A) ptA)) eA.ev := by
        congr 1
        apply L.pair_unique
        · rw [C.comp_assoc, L.pair_fst, C.comp_id]
        · rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc, ← C.comp_assoc,
            L.toTerm_unique (C.comp L.fst (L.toTerm eA.obj)),
            L.toTerm_unique (C.comp L.snd (L.toTerm A))]

private lemma tanZero_proj {C : Cat} (L : HasFinLim C) (S : InfinitesimalSite C L)
    (X : C.Obj) (eD : ExpObj C L S.D X) :
    C.comp (tanZero L S X eD) (tanProj L S X eD) = C.id X := by
  unfold tanZero tanProj expEvalPt
  rw [← C.comp_assoc]
  have h1L : C.comp (eD.curry L.fst) (L.pair (C.id eD.obj) (C.comp (L.toTerm eD.obj) S.pt)) =
      L.pair (eD.curry L.fst) (C.comp (L.toTerm X) S.pt) := by
    apply L.pair_unique
    · rw [C.comp_assoc, L.pair_fst, C.comp_id]
    · rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc,
        L.toTerm_unique (C.comp (eD.curry L.fst) (L.toTerm eD.obj))]
  have h1R : C.comp (L.pair (C.id X) (C.comp (L.toTerm X) S.pt))
        (prodMap L (eD.curry L.fst) (C.id S.D)) =
      L.pair (eD.curry L.fst) (C.comp (L.toTerm X) S.pt) := by
    apply L.pair_unique
    · dsimp only [prodMap]; rw [C.comp_assoc, L.pair_fst, ← C.comp_assoc, L.pair_fst, C.id_comp]
    · dsimp only [prodMap]; rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc, L.pair_snd, C.comp_id]
  rw [h1L, ← h1R, C.comp_assoc, eD.ev_curry, L.pair_fst]

private lemma expPrecomp_postcomp_comm {C : Cat} (L : HasFinLim C) {A B Y X : C.Obj}
    (eAY : ExpObj C L A Y) (eBY : ExpObj C L B Y)
    (eAX : ExpObj C L A X) (eBX : ExpObj C L B X)
    (α : C.Hom A B) (f : C.Hom Y X) :
    C.comp (expPrecomp L eAY eBY α) (expPostcomp L eAY eAX f) =
      C.comp (expPostcomp L eBY eBX f) (expPrecomp L eAX eBX α) := by
  have hL : C.comp (expPrecomp L eAY eBY α) (expPostcomp L eAY eAX f) =
      eAX.curry (C.comp (prodMap L (C.id eBY.obj) α) (C.comp eBY.ev f)) := by
    apply eAX.curry_unique
    calc
      C.comp (prodMap L (C.comp (expPrecomp L eAY eBY α) (expPostcomp L eAY eAX f)) (C.id A)) eAX.ev
        = C.comp (prodMap L (expPrecomp L eAY eBY α) (C.id A))
            (C.comp (prodMap L (expPostcomp L eAY eAX f) (C.id A)) eAX.ev) := by
          rw [← C.comp_assoc, prodMap_comp, C.id_comp]
      _ = C.comp (prodMap L (expPrecomp L eAY eBY α) (C.id A)) (C.comp eAY.ev f) := by
          dsimp only [expPostcomp]; rw [eAX.ev_curry]
      _ = C.comp (C.comp (prodMap L (expPrecomp L eAY eBY α) (C.id A)) eAY.ev) f :=
          (C.comp_assoc _ _ _).symm
      _ = C.comp (C.comp (prodMap L (C.id eBY.obj) α) eBY.ev) f := by
          dsimp only [expPrecomp]; rw [eAY.ev_curry]
      _ = C.comp (prodMap L (C.id eBY.obj) α) (C.comp eBY.ev f) := C.comp_assoc _ _ _
  have hR : C.comp (expPostcomp L eBY eBX f) (expPrecomp L eAX eBX α) =
      eAX.curry (C.comp (prodMap L (C.id eBY.obj) α) (C.comp eBY.ev f)) := by
    apply eAX.curry_unique
    calc
      C.comp (prodMap L (C.comp (expPostcomp L eBY eBX f) (expPrecomp L eAX eBX α)) (C.id A)) eAX.ev
        = C.comp (prodMap L (expPostcomp L eBY eBX f) (C.id A))
            (C.comp (prodMap L (expPrecomp L eAX eBX α) (C.id A)) eAX.ev) := by
          rw [← C.comp_assoc, prodMap_comp, C.id_comp]
      _ = C.comp (prodMap L (expPostcomp L eBY eBX f) (C.id A))
            (C.comp (prodMap L (C.id eBX.obj) α) eBX.ev) := by
          dsimp only [expPrecomp]; rw [eAX.ev_curry]
      _ = C.comp (C.comp (prodMap L (expPostcomp L eBY eBX f) (C.id A))
            (prodMap L (C.id eBX.obj) α)) eBX.ev := (C.comp_assoc _ _ _).symm
      _ = C.comp (C.comp (prodMap L (C.id eBY.obj) α)
            (prodMap L (expPostcomp L eBY eBX f) (C.id B))) eBX.ev := by
          rw [prodMap_comp, prodMap_comp, C.comp_id, C.id_comp, C.id_comp, C.comp_id]
      _ = C.comp (prodMap L (C.id eBY.obj) α)
            (C.comp (prodMap L (expPostcomp L eBY eBX f) (C.id B)) eBX.ev) := C.comp_assoc _ _ _
      _ = C.comp (prodMap L (C.id eBY.obj) α) (C.comp eBY.ev f) := by
          dsimp only [expPostcomp]; rw [eBX.ev_curry]
  exact hL.trans hR.symm

/-- Canonical abelian group object structure on `TX = X^D → X` for any infinitesimally linear `X`. -/
private def infLinearAbStruct {C : Cat} (L : HasFinLim C) (S : InfinitesimalSite C L)
    (X : C.Obj) (IL : InfLinear C L S X) :
    AbStruct (SliceCat C X) (sliceFinLim C L X) ⟨IL.expD.obj, tanProj L S X IL.expD⟩ :=
  let π := tanProj L S X IL.expD
  let addHom : C.Hom (L.pb π π) IL.expD.obj :=
    C.comp IL.iso2.inv (expPrecomp L IL.expD IL.expD2 S.diag)
  have hIso2Fst : C.comp IL.iso2.hom (L.pbFst π π) = expPrecomp L IL.expD IL.expD2 S.i1 := by
    rw [IL.iso2_hom]; exact L.pbLift_fst _ _ _
  have hIso2Snd : C.comp IL.iso2.hom (L.pbSnd π π) = expPrecomp L IL.expD IL.expD2 S.i2 := by
    rw [IL.iso2_hom]; exact L.pbLift_snd _ _ _
  have hIso2Inv : ∀ {W : C.Obj} (u : C.Hom W (L.pb π π)) (v : C.Hom W IL.expD2.obj),
      C.comp v (expPrecomp L IL.expD IL.expD2 S.i1) = C.comp u (L.pbFst π π) →
      C.comp v (expPrecomp L IL.expD IL.expD2 S.i2) = C.comp u (L.pbSnd π π) →
      C.comp u IL.iso2.inv = v := by
    intro W u v h1 h2
    have hcomp : C.comp v IL.iso2.hom = u := by
      have hu : u = L.pbLift (C.comp u (L.pbFst π π)) (C.comp u (L.pbSnd π π))
          (by rw [C.comp_assoc, C.comp_assoc, L.pbComm]) :=
        L.pbLift_unique _ rfl rfl
      rw [hu]
      apply L.pbLift_unique
      · rw [C.comp_assoc, hIso2Fst, h1]
      · rw [C.comp_assoc, hIso2Snd, h2]
    rw [← hcomp, C.comp_assoc, IL.iso2.hom_inv, C.comp_id]
  have hAddComm : C.comp addHom π = C.comp (L.pbFst π π) π := by
    calc
      C.comp addHom π
        = C.comp IL.iso2.inv (C.comp (expPrecomp L IL.expD IL.expD2 S.diag) π) := C.comp_assoc _ _ _
      _ = C.comp IL.iso2.inv (expEvalPt L IL.expD2 S.pt2) := by
          dsimp only [π, tanProj]
          rw [expPrecomp_evalPt_aux L IL.expD IL.expD2 S.diag S.pt S.pt2 S.pt_diag]
      _ = C.comp IL.iso2.inv (C.comp (expPrecomp L IL.expD IL.expD2 S.i1) π) := by
          dsimp only [π, tanProj]
          rw [expPrecomp_evalPt_aux L IL.expD IL.expD2 S.i1 S.pt S.pt2 S.pt_i1]
      _ = C.comp IL.iso2.inv (C.comp (C.comp IL.iso2.hom (L.pbFst π π)) π) := by rw [hIso2Fst]
      _ = C.comp (C.comp (C.comp IL.iso2.inv IL.iso2.hom) (L.pbFst π π)) π := by
          rw [← C.comp_assoc, ← C.comp_assoc]
      _ = C.comp (L.pbFst π π) π := by rw [IL.iso2.inv_hom, C.id_comp]
  have hNegComm : C.comp (tanNeg L S X IL.expD) π = π :=
    expPrecomp_evalPt_aux L IL.expD IL.expD S.neg S.pt S.pt S.pt_neg
  { zero := ⟨tanZero L S X IL.expD, tanZero_proj L S X IL.expD⟩
    add := ⟨addHom, hAddComm⟩
    neg := ⟨tanNeg L S X IL.expD, hNegComm⟩
    zero_add := by
      change SliceHom.mk (C := C) (X := X) _ _ = SliceHom.mk (C := C) (X := X) _ _
      congr 1
      have hLift : C.comp
          (L.pbLift (C.comp π (tanZero L S X IL.expD)) (C.id IL.expD.obj)
            (by rw [C.comp_assoc, tanZero_proj, C.comp_id, C.id_comp]))
          IL.iso2.inv = expPrecomp L IL.expD2 IL.expD S.p2 := by
        apply hIso2Inv
        · rw [L.pbLift_fst, expPrecomp_comp, S.i1_p2, expPrecomp_const]; rfl
        · rw [L.pbLift_snd, expPrecomp_comp, S.i2_p2, expPrecomp_id]
      calc
        C.comp (L.pbLift (C.comp π (tanZero L S X IL.expD)) (C.id IL.expD.obj) _) addHom
          = C.comp (C.comp (L.pbLift _ _ _) IL.iso2.inv)
              (expPrecomp L IL.expD IL.expD2 S.diag) := (C.comp_assoc _ _ _).symm
        _ = C.comp (expPrecomp L IL.expD2 IL.expD S.p2)
              (expPrecomp L IL.expD IL.expD2 S.diag) := by rw [hLift]
        _ = expPrecomp L IL.expD IL.expD (C.comp S.diag S.p2) := expPrecomp_comp _ _ _ _ _ _
        _ = C.id IL.expD.obj := by rw [S.diag_p2, expPrecomp_id]
    add_zero := by
      change SliceHom.mk (C := C) (X := X) _ _ = SliceHom.mk (C := C) (X := X) _ _
      congr 1
      have hLift : C.comp
          (L.pbLift (C.id IL.expD.obj) (C.comp π (tanZero L S X IL.expD))
            (by rw [C.comp_assoc, tanZero_proj, C.comp_id, C.id_comp]))
          IL.iso2.inv = expPrecomp L IL.expD2 IL.expD S.p1 := by
        apply hIso2Inv
        · rw [L.pbLift_fst, expPrecomp_comp, S.i1_p1, expPrecomp_id]
        · rw [L.pbLift_snd, expPrecomp_comp, S.i2_p1, expPrecomp_const]; rfl
      calc
        C.comp (L.pbLift (C.id IL.expD.obj) (C.comp π (tanZero L S X IL.expD)) _) addHom
          = C.comp (C.comp (L.pbLift _ _ _) IL.iso2.inv)
              (expPrecomp L IL.expD IL.expD2 S.diag) := (C.comp_assoc _ _ _).symm
        _ = C.comp (expPrecomp L IL.expD2 IL.expD S.p1)
              (expPrecomp L IL.expD IL.expD2 S.diag) := by rw [hLift]
        _ = expPrecomp L IL.expD IL.expD (C.comp S.diag S.p1) := expPrecomp_comp _ _ _ _ _ _
        _ = C.id IL.expD.obj := by rw [S.diag_p1, expPrecomp_id]
    add_comm := by
      change SliceHom.mk (C := C) (X := X) _ _ = SliceHom.mk (C := C) (X := X) _ _
      congr 1
      have hLift : C.comp (L.pbLift (L.pbSnd π π) (L.pbFst π π) (L.pbComm π π).symm) IL.iso2.inv =
          C.comp IL.iso2.inv (expPrecomp L IL.expD2 IL.expD2 S.swap) := by
        apply hIso2Inv
        · rw [L.pbLift_fst, C.comp_assoc, expPrecomp_comp, S.i1_swap, ← hIso2Snd,
            ← C.comp_assoc, IL.iso2.inv_hom, C.id_comp]
        · rw [L.pbLift_snd, C.comp_assoc, expPrecomp_comp, S.i2_swap, ← hIso2Fst,
            ← C.comp_assoc, IL.iso2.inv_hom, C.id_comp]
      calc
        C.comp (L.pbLift (L.pbSnd π π) (L.pbFst π π) _) addHom
          = C.comp (C.comp (L.pbLift (L.pbSnd π π) (L.pbFst π π) _) IL.iso2.inv)
              (expPrecomp L IL.expD IL.expD2 S.diag) := (C.comp_assoc _ _ _).symm
        _ = C.comp (C.comp IL.iso2.inv (expPrecomp L IL.expD2 IL.expD2 S.swap))
              (expPrecomp L IL.expD IL.expD2 S.diag) := by rw [hLift]
        _ = C.comp IL.iso2.inv (C.comp (expPrecomp L IL.expD2 IL.expD2 S.swap)
              (expPrecomp L IL.expD IL.expD2 S.diag)) := C.comp_assoc _ _ _
        _ = C.comp IL.iso2.inv (expPrecomp L IL.expD IL.expD2 (C.comp S.diag S.swap)) := by
            rw [expPrecomp_comp]
        _ = addHom := by rw [S.diag_swap]
    add_neg := by
      change SliceHom.mk (C := C) (X := X) _ _ = SliceHom.mk (C := C) (X := X) _ _
      congr 1
      have hLift : C.comp
          (L.pbLift (C.id IL.expD.obj) (tanNeg L S X IL.expD)
            (by rw [C.id_comp, hNegComm]))
          IL.iso2.inv = expPrecomp L IL.expD2 IL.expD S.sub := by
        apply hIso2Inv
        · rw [L.pbLift_fst, expPrecomp_comp, S.i1_sub, expPrecomp_id]
        · rw [L.pbLift_snd, expPrecomp_comp, S.i2_sub]; rfl
      calc
        C.comp (L.pbLift (C.id IL.expD.obj) (tanNeg L S X IL.expD) _) addHom
          = C.comp (C.comp (L.pbLift _ _ _) IL.iso2.inv)
              (expPrecomp L IL.expD IL.expD2 S.diag) := (C.comp_assoc _ _ _).symm
        _ = C.comp (expPrecomp L IL.expD2 IL.expD S.sub)
              (expPrecomp L IL.expD IL.expD2 S.diag) := by rw [hLift]
        _ = expPrecomp L IL.expD IL.expD (C.comp S.diag S.sub) := expPrecomp_comp _ _ _ _ _ _
        _ = C.comp π (tanZero L S X IL.expD) := by rw [S.diag_sub, expPrecomp_const]; rfl
    add_assoc := by
      change SliceHom.mk (C := C) (X := X) _ _ = SliceHom.mk (C := C) (X := X) _ _
      congr 1
      let π2 := C.comp (L.pbFst π π) π
      have hIso3Fst : C.comp IL.iso3.hom (L.pbFst π2 π) =
          L.pbLift (expPrecomp L IL.expD IL.expD3 S.j1) (expPrecomp L IL.expD IL.expD3 S.j2)
            (by
              dsimp only [π, tanProj]
              rw [expPrecomp_evalPt_aux L IL.expD IL.expD3 S.j1 S.pt S.pt3 S.pt_j1,
                expPrecomp_evalPt_aux L IL.expD IL.expD3 S.j2 S.pt S.pt3 S.pt_j2]) := by
        rw [IL.iso3_hom]; exact L.pbLift_fst _ _ _
      have hIso3Snd : C.comp IL.iso3.hom (L.pbSnd π2 π) = expPrecomp L IL.expD IL.expD3 S.j3 := by
        rw [IL.iso3_hom]; exact L.pbLift_snd _ _ _
      have hJ1 : C.comp (L.pbFst π2 π) (L.pbFst π π) =
          C.comp IL.iso3.inv (expPrecomp L IL.expD IL.expD3 S.j1) := by
        calc
          C.comp (L.pbFst π2 π) (L.pbFst π π)
            = C.comp (C.comp (C.comp IL.iso3.inv IL.iso3.hom) (L.pbFst π2 π)) (L.pbFst π π) := by
              rw [IL.iso3.inv_hom, C.id_comp]
          _ = C.comp IL.iso3.inv (C.comp (C.comp IL.iso3.hom (L.pbFst π2 π)) (L.pbFst π π)) := by
              rw [C.comp_assoc, C.comp_assoc, C.comp_assoc]
          _ = C.comp IL.iso3.inv (expPrecomp L IL.expD IL.expD3 S.j1) := by
              rw [hIso3Fst, L.pbLift_fst]
      have hJ2 : C.comp (L.pbFst π2 π) (L.pbSnd π π) =
          C.comp IL.iso3.inv (expPrecomp L IL.expD IL.expD3 S.j2) := by
        calc
          C.comp (L.pbFst π2 π) (L.pbSnd π π)
            = C.comp (C.comp (C.comp IL.iso3.inv IL.iso3.hom) (L.pbFst π2 π)) (L.pbSnd π π) := by
              rw [IL.iso3.inv_hom, C.id_comp]
          _ = C.comp IL.iso3.inv (C.comp (C.comp IL.iso3.hom (L.pbFst π2 π)) (L.pbSnd π π)) := by
              rw [C.comp_assoc, C.comp_assoc, C.comp_assoc]
          _ = C.comp IL.iso3.inv (expPrecomp L IL.expD IL.expD3 S.j2) := by
              rw [hIso3Fst, L.pbLift_snd]
      have hJ3 : L.pbSnd π2 π = C.comp IL.iso3.inv (expPrecomp L IL.expD IL.expD3 S.j3) := by
        calc
          L.pbSnd π2 π
            = C.comp (C.comp IL.iso3.inv IL.iso3.hom) (L.pbSnd π2 π) := by
              rw [IL.iso3.inv_hom, C.id_comp]
          _ = C.comp IL.iso3.inv (C.comp IL.iso3.hom (L.pbSnd π2 π)) := C.comp_assoc _ _ _
          _ = C.comp IL.iso3.inv (expPrecomp L IL.expD IL.expD3 S.j3) := by rw [hIso3Snd]
      -- LHS = (u + v) + w = iso3.inv ≫ diag3^*
      have hK12 : C.comp (L.pbFst π2 π) IL.iso2.inv =
          C.comp IL.iso3.inv (expPrecomp L IL.expD2 IL.expD3 S.k12) := by
        apply hIso2Inv
        · rw [C.comp_assoc, expPrecomp_comp, S.i1_k12, hJ1]
        · rw [C.comp_assoc, expPrecomp_comp, S.i2_k12, hJ2]
      have hS12 : C.comp
          (L.pbLift (C.comp (L.pbFst π2 π) addHom) (C.comp (L.pbSnd π2 π) (C.id IL.expD.obj))
            (by
              rw [C.comp_assoc, hAddComm, C.comp_id, ← C.comp_assoc]
              exact (C.comp_assoc (L.pbFst π2 π) (L.pbFst π π) π).trans (L.pbComm π2 π)))
          IL.iso2.inv = C.comp IL.iso3.inv (expPrecomp L IL.expD2 IL.expD3 S.s12) := by
        apply hIso2Inv
        · rw [L.pbLift_fst, C.comp_assoc, expPrecomp_comp, ← S.diag_k12, ← expPrecomp_comp,
            ← C.comp_assoc, ← hK12, C.comp_assoc]
        · rw [L.pbLift_snd, C.comp_id, C.comp_assoc, expPrecomp_comp, S.i2_s12, hJ3]
      have hLHS : C.comp
          (L.pbLift (C.comp (L.pbFst π2 π) addHom) (C.comp (L.pbSnd π2 π) (C.id IL.expD.obj))
            (by
              rw [C.comp_assoc, hAddComm, C.comp_id, ← C.comp_assoc]
              exact (C.comp_assoc (L.pbFst π2 π) (L.pbFst π π) π).trans (L.pbComm π2 π)))
          addHom = C.comp IL.iso3.inv (expPrecomp L IL.expD IL.expD3 S.diag3) := by
        calc
          C.comp (L.pbLift _ _ _) addHom
            = C.comp (C.comp (L.pbLift _ _ _) IL.iso2.inv)
                (expPrecomp L IL.expD IL.expD2 S.diag) := (C.comp_assoc _ _ _).symm
          _ = C.comp (C.comp IL.iso3.inv (expPrecomp L IL.expD2 IL.expD3 S.s12))
                (expPrecomp L IL.expD IL.expD2 S.diag) := by rw [hS12]
          _ = C.comp IL.iso3.inv (C.comp (expPrecomp L IL.expD2 IL.expD3 S.s12)
                (expPrecomp L IL.expD IL.expD2 S.diag)) := C.comp_assoc _ _ _
          _ = C.comp IL.iso3.inv (expPrecomp L IL.expD IL.expD3 S.diag3) := by
              rw [expPrecomp_comp, S.diag_s12]
      -- RHS = u + (v + w) = iso3.inv ≫ diag3^*
      have hComm23 : C.comp (C.comp (L.pbFst π2 π) (L.pbSnd π π)) π = C.comp (L.pbSnd π2 π) π := by
        calc
          C.comp (C.comp (L.pbFst π2 π) (L.pbSnd π π)) π
            = C.comp (L.pbFst π2 π) (C.comp (L.pbSnd π π) π) := C.comp_assoc _ _ _
          _ = C.comp (L.pbFst π2 π) (C.comp (L.pbFst π π) π) := by rw [← L.pbComm π π]
          _ = C.comp (L.pbSnd π2 π) π := L.pbComm π2 π
      have hK23 : C.comp
          (L.pbLift (C.comp (L.pbFst π2 π) (L.pbSnd π π)) (L.pbSnd π2 π) hComm23)
          IL.iso2.inv = C.comp IL.iso3.inv (expPrecomp L IL.expD2 IL.expD3 S.k23) := by
        apply hIso2Inv
        · rw [L.pbLift_fst, C.comp_assoc, expPrecomp_comp, S.i1_k23, hJ2]
        · rw [L.pbLift_snd, C.comp_assoc, expPrecomp_comp, S.i2_k23, hJ3]
      have hComm123 : C.comp (C.comp (L.pbFst π2 π) (L.pbFst π π)) π =
          C.comp (L.pbLift (C.comp (L.pbFst π2 π) (L.pbSnd π π)) (L.pbSnd π2 π) hComm23) π2 := by
        calc
          C.comp (C.comp (L.pbFst π2 π) (L.pbFst π π)) π
            = C.comp (L.pbFst π2 π) (C.comp (L.pbFst π π) π) := C.comp_assoc _ _ _
          _ = C.comp (L.pbFst π2 π) (C.comp (L.pbSnd π π) π) := by rw [L.pbComm π π]
          _ = C.comp (C.comp (L.pbFst π2 π) (L.pbSnd π π)) π := (C.comp_assoc _ _ _).symm
          _ = C.comp (C.comp (L.pbLift (C.comp (L.pbFst π2 π) (L.pbSnd π π)) (L.pbSnd π2 π) hComm23)
                (L.pbFst π π)) π := by rw [L.pbLift_fst]
          _ = C.comp (L.pbLift (C.comp (L.pbFst π2 π) (L.pbSnd π π)) (L.pbSnd π2 π) hComm23) π2 :=
                C.comp_assoc _ _ _
      have hCommR : C.comp (C.comp (L.pbFst π π2) (C.id IL.expD.obj)) π =
          C.comp (C.comp (L.pbSnd π π2) addHom) π := by
        calc
          C.comp (C.comp (L.pbFst π π2) (C.id IL.expD.obj)) π
            = C.comp (L.pbFst π π2) π := by rw [C.comp_id]
          _ = C.comp (L.pbSnd π π2) π2 := L.pbComm π π2
          _ = C.comp (L.pbSnd π π2) (C.comp addHom π) := by rw [hAddComm]
          _ = C.comp (C.comp (L.pbSnd π π2) addHom) π := (C.comp_assoc _ _ _).symm
      let rhsPair :=
        C.comp
          (L.pbLift (f := π) (g := π2) (C.comp (L.pbFst π2 π) (L.pbFst π π))
            (L.pbLift (f := π) (g := π) (C.comp (L.pbFst π2 π) (L.pbSnd π π)) (L.pbSnd π2 π) hComm23)
            hComm123)
          (L.pbLift (f := π) (g := π) (C.comp (L.pbFst π π2) (C.id IL.expD.obj))
            (C.comp (L.pbSnd π π2) addHom) hCommR)
      have hS23 : C.comp rhsPair IL.iso2.inv =
          C.comp IL.iso3.inv (expPrecomp L IL.expD2 IL.expD3 S.s23) := by
        apply hIso2Inv
        · calc
            C.comp (C.comp IL.iso3.inv (expPrecomp L IL.expD2 IL.expD3 S.s23))
                (expPrecomp L IL.expD IL.expD2 S.i1)
              = C.comp IL.iso3.inv (expPrecomp L IL.expD IL.expD3 S.j1) := by
                  rw [C.comp_assoc, expPrecomp_comp, S.i1_s23]
            _ = C.comp (L.pbFst π2 π) (L.pbFst π π) := hJ1.symm
            _ = C.comp rhsPair (L.pbFst π π) := by
                  dsimp only [rhsPair]
                  rw [C.comp_assoc, L.pbLift_fst, C.comp_id, L.pbLift_fst]
        · calc
            C.comp (C.comp IL.iso3.inv (expPrecomp L IL.expD2 IL.expD3 S.s23))
                (expPrecomp L IL.expD IL.expD2 S.i2)
              = C.comp IL.iso3.inv (expPrecomp L IL.expD IL.expD3 (C.comp S.diag S.k23)) := by
                  rw [C.comp_assoc, expPrecomp_comp, ← S.diag_k23]
            _ = C.comp (C.comp IL.iso3.inv (expPrecomp L IL.expD2 IL.expD3 S.k23))
                  (expPrecomp L IL.expD IL.expD2 S.diag) := by
                  rw [← expPrecomp_comp, C.comp_assoc]
            _ = C.comp (L.pbLift (C.comp (L.pbFst π2 π) (L.pbSnd π π)) (L.pbSnd π2 π) hComm23)
                  addHom := by
                  rw [← hK23, C.comp_assoc]
            _ = C.comp rhsPair (L.pbSnd π π) := by
                  symm; dsimp only [rhsPair]
                  rw [C.comp_assoc, L.pbLift_snd, ← C.comp_assoc, L.pbLift_snd]
      have hRHS : C.comp rhsPair addHom =
          C.comp IL.iso3.inv (expPrecomp L IL.expD IL.expD3 S.diag3) := by
        calc
          C.comp rhsPair addHom
            = C.comp (C.comp rhsPair IL.iso2.inv)
                (expPrecomp L IL.expD IL.expD2 S.diag) := (C.comp_assoc _ _ _).symm
          _ = C.comp (C.comp IL.iso3.inv (expPrecomp L IL.expD2 IL.expD3 S.s23))
                (expPrecomp L IL.expD IL.expD2 S.diag) := by rw [hS23]
          _ = C.comp IL.iso3.inv (C.comp (expPrecomp L IL.expD2 IL.expD3 S.s23)
                (expPrecomp L IL.expD IL.expD2 S.diag)) := C.comp_assoc _ _ _
          _ = C.comp IL.iso3.inv (expPrecomp L IL.expD IL.expD3 S.diag3) := by
              rw [expPrecomp_comp, S.diag_s23]
      calc
        _ = C.comp (L.pbLift (C.comp (L.pbFst π2 π) addHom)
              (C.comp (L.pbSnd π2 π) (C.id IL.expD.obj))
              (by
              rw [C.comp_assoc, hAddComm, C.comp_id, ← C.comp_assoc]
              exact (C.comp_assoc (L.pbFst π2 π) (L.pbFst π π) π).trans (L.pbComm π2 π))) addHom := rfl
        _ = C.comp IL.iso3.inv (expPrecomp L IL.expD IL.expD3 S.diag3) := hLHS
        _ = C.comp rhsPair addHom := hRHS.symm
        _ = _ := by
          dsimp only [rhsPair]
          exact C.comp_assoc _ _ _ }

/-- Functoriality of `TX` into `T(C)` on infinitesimally linear objects. -/
private def infLinearTanHom {C : Cat} (L : HasFinLim C) (S : InfinitesimalSite C L)
    {Y X : C.Obj} (ILY : InfLinear C L S Y) (ILX : InfLinear C L S X) (f : C.Hom Y X) :
    TangentHom C L
      ⟨Y, ⟨⟨ILY.expD.obj, tanProj L S Y ILY.expD⟩, infLinearAbStruct L S Y ILY⟩⟩
      ⟨X, ⟨⟨ILX.expD.obj, tanProj L S X ILX.expD⟩, infLinearAbStruct L S X ILX⟩⟩ :=
  let Tf := expPostcomp L ILY.expD ILX.expD f
  let Tf2 := expPostcomp L ILY.expD2 ILX.expD2 f
  have hProj : C.comp Tf (tanProj L S X ILX.expD) = C.comp (tanProj L S Y ILY.expD) f := by
    unfold tanProj expEvalPt Tf expPostcomp
    rw [← C.comp_assoc]
    have h1L : C.comp (ILX.expD.curry (C.comp ILY.expD.ev f))
        (L.pair (C.id ILX.expD.obj) (C.comp (L.toTerm ILX.expD.obj) S.pt)) =
        L.pair (ILX.expD.curry (C.comp ILY.expD.ev f)) (C.comp (L.toTerm ILY.expD.obj) S.pt) := by
      apply L.pair_unique
      · rw [C.comp_assoc, L.pair_fst, C.comp_id]
      · rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc,
          L.toTerm_unique (C.comp _ (L.toTerm ILX.expD.obj))]
    have h1R : C.comp (L.pair (C.id ILY.expD.obj) (C.comp (L.toTerm ILY.expD.obj) S.pt))
        (prodMap L (ILX.expD.curry (C.comp ILY.expD.ev f)) (C.id S.D)) =
        L.pair (ILX.expD.curry (C.comp ILY.expD.ev f)) (C.comp (L.toTerm ILY.expD.obj) S.pt) := by
      apply L.pair_unique
      · dsimp only [prodMap]; rw [C.comp_assoc, L.pair_fst, ← C.comp_assoc, L.pair_fst, C.id_comp]
      · dsimp only [prodMap]; rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc, L.pair_snd, C.comp_id]
    rw [h1L, ← h1R, C.comp_assoc, ILX.expD.ev_curry, ← C.comp_assoc]
  have hZero : C.comp (tanZero L S Y ILY.expD) Tf = C.comp f (tanZero L S X ILX.expD) := by
    unfold tanZero Tf expPostcomp
    have hZL : C.comp (ILY.expD.curry L.fst) (ILX.expD.curry (C.comp ILY.expD.ev f)) =
        ILX.expD.curry (C.comp L.fst f) := by
      apply ILX.expD.curry_unique
      calc
        C.comp (prodMap L (C.comp (ILY.expD.curry L.fst) (ILX.expD.curry (C.comp ILY.expD.ev f)))
            (C.id S.D)) ILX.expD.ev
          = C.comp (prodMap L (ILY.expD.curry L.fst) (C.id S.D))
              (C.comp (prodMap L (ILX.expD.curry (C.comp ILY.expD.ev f)) (C.id S.D)) ILX.expD.ev) := by
            rw [← C.comp_assoc, prodMap_comp, C.id_comp]
        _ = C.comp (prodMap L (ILY.expD.curry L.fst) (C.id S.D)) (C.comp ILY.expD.ev f) := by
            rw [ILX.expD.ev_curry]
        _ = C.comp (C.comp (prodMap L (ILY.expD.curry L.fst) (C.id S.D)) ILY.expD.ev) f :=
            (C.comp_assoc _ _ _).symm
        _ = C.comp L.fst f := by rw [ILY.expD.ev_curry]
    have hZR : C.comp f (ILX.expD.curry L.fst) = ILX.expD.curry (C.comp L.fst f) := by
      apply ILX.expD.curry_unique
      calc
        C.comp (prodMap L (C.comp f (ILX.expD.curry L.fst)) (C.id S.D)) ILX.expD.ev
          = C.comp (prodMap L f (C.id S.D))
              (C.comp (prodMap L (ILX.expD.curry L.fst) (C.id S.D)) ILX.expD.ev) := by
            rw [← C.comp_assoc, prodMap_comp, C.id_comp]
        _ = C.comp (prodMap L f (C.id S.D)) L.fst := by rw [ILX.expD.ev_curry]
        _ = C.comp L.fst f := L.pair_fst _ _
    exact hZL.trans hZR.symm
  { baseMap := f
    totalMap := Tf
    proj_comm := hProj
    zero_comm := hZero
    add_comm := by
      let πY := tanProj L S Y ILY.expD
      let πX := tanProj L S X ILX.expD
      let lf := L.pbLift (C.comp (L.pbFst πY πY) Tf) (C.comp (L.pbSnd πY πY) Tf)
        (by rw [C.comp_assoc, hProj, C.comp_assoc, hProj, ← C.comp_assoc, ← C.comp_assoc, L.pbComm])
      have hLift : C.comp lf ILX.iso2.inv = C.comp ILY.iso2.inv Tf2 := by
        have hcomp : C.comp (C.comp ILY.iso2.inv Tf2) ILX.iso2.hom = lf := by
          apply L.pbLift_unique
          · rw [C.comp_assoc, C.comp_assoc, ILX.iso2_hom]; dsimp only [comp2Map]; rw [L.pbLift_fst,
              ← expPrecomp_postcomp_comm L ILY.expD ILY.expD2 ILX.expD ILX.expD2 S.i1 f,
              ← C.comp_assoc]
            have hF : C.comp ILY.iso2.inv (expPrecomp L ILY.expD ILY.expD2 S.i1) = L.pbFst πY πY := by
              have h1 : expPrecomp L ILY.expD ILY.expD2 S.i1 = C.comp ILY.iso2.hom (L.pbFst πY πY) := by
                rw [ILY.iso2_hom]; exact (L.pbLift_fst _ _ _).symm
              rw [h1, ← C.comp_assoc, ILY.iso2.inv_hom, C.id_comp]
            rw [hF]
          · rw [C.comp_assoc, C.comp_assoc, ILX.iso2_hom]; dsimp only [comp2Map]; rw [L.pbLift_snd,
              ← expPrecomp_postcomp_comm L ILY.expD ILY.expD2 ILX.expD ILX.expD2 S.i2 f,
              ← C.comp_assoc]
            have hS : C.comp ILY.iso2.inv (expPrecomp L ILY.expD ILY.expD2 S.i2) = L.pbSnd πY πY := by
              have h2 : expPrecomp L ILY.expD ILY.expD2 S.i2 = C.comp ILY.iso2.hom (L.pbSnd πY πY) := by
                rw [ILY.iso2_hom]; exact (L.pbLift_snd _ _ _).symm
              rw [h2, ← C.comp_assoc, ILY.iso2.inv_hom, C.id_comp]
            rw [hS]
        rw [← hcomp, C.comp_assoc, ILX.iso2.hom_inv, C.comp_id]
      change C.comp (C.comp ILY.iso2.inv (expPrecomp L ILY.expD ILY.expD2 S.diag)) Tf =
        C.comp lf (C.comp ILX.iso2.inv (expPrecomp L ILX.expD ILX.expD2 S.diag))
      rw [C.comp_assoc, expPrecomp_postcomp_comm L ILY.expD ILY.expD2 ILX.expD ILX.expD2 S.diag f,
        ← C.comp_assoc, ← hLift, C.comp_assoc] }


/-! ### Part 3: Standard SDG Model `AlgTopos` — Infinitesimal Site and Dual-Numbers Exponentials -/

private lemma algNatTrans_ext {P Q : AlgPresheaf} {f g : AlgNatTrans P Q}
    (h : ∀ (A : CRing) (x : P.obj A), f.app A x = g.app A x) : f = g := by
  cases f with
  | mk fa fn =>
    cases g with
    | mk ga gn =>
      have heq : fa = ga := by funext A x; exact h A x
      subst heq; rfl

private lemma cringHom_ext {A B : CRing} {f g : CRingHom A B}
    (h : ∀ x : A.carrier, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk ff fz fo fa fm =>
    cases g with
    | mk gf gz go ga gm =>
      have heq : ff = gf := by funext x; exact h x
      subst heq; rfl

private def algInfSite : InfinitesimalSite AlgTopos algFinLim where
  D := infD
  D2 := infD2
  D3 := infD3
  pt :=
    { app := fun A _ => ⟨A.zero, cring_mul_zero A A.zero⟩
      naturality := fun f _ => Subtype.ext f.map_zero.symm }
  pt2 :=
    { app := fun A _ =>
        ⟨(A.zero, A.zero), ⟨cring_mul_zero A A.zero, cring_mul_zero A A.zero, cring_mul_zero A A.zero⟩⟩
      naturality := fun f _ => Subtype.ext (Prod.ext f.map_zero.symm f.map_zero.symm) }
  pt3 :=
    { app := fun A _ =>
        ⟨(A.zero, A.zero, A.zero),
          ⟨cring_mul_zero A A.zero, cring_mul_zero A A.zero, cring_mul_zero A A.zero,
           cring_mul_zero A A.zero, cring_mul_zero A A.zero, cring_mul_zero A A.zero⟩⟩
      naturality := fun f _ =>
        Subtype.ext (Prod.ext f.map_zero.symm (Prod.ext f.map_zero.symm f.map_zero.symm)) }
  i1 :=
    { app := fun A d =>
        ⟨(d.1, A.zero), ⟨d.2, cring_mul_zero A A.zero, cring_mul_zero A d.1⟩⟩
      naturality := fun f d => Subtype.ext (Prod.ext rfl f.map_zero.symm) }
  i2 :=
    { app := fun A d =>
        ⟨(A.zero, d.1), ⟨cring_mul_zero A A.zero, d.2, cring_zero_mul A d.1⟩⟩
      naturality := fun f d => Subtype.ext (Prod.ext f.map_zero.symm rfl) }
  diag :=
    { app := fun A d => ⟨(d.1, d.1), ⟨d.2, d.2, d.2⟩⟩
      naturality := fun _ _ => rfl }
  p1 :=
    { app := fun _ p => ⟨p.1.1, p.2.1⟩
      naturality := fun _ _ => rfl }
  p2 :=
    { app := fun _ p => ⟨p.1.2, p.2.2.1⟩
      naturality := fun _ _ => rfl }
  swap :=
    { app := fun A p =>
        ⟨(p.1.2, p.1.1), ⟨p.2.2.1, p.2.1, by rw [A.mul_comm]; exact p.2.2.2⟩⟩
      naturality := fun _ _ => rfl }
  neg :=
    { app := fun A d =>
        ⟨A.neg d.1, by rw [cring_neg_mul, cring_mul_neg, cring_neg_neg, d.2]⟩
      naturality := fun f d => Subtype.ext (cring_hom_neg f d.1).symm }
  sub :=
    { app := fun A p =>
        ⟨A.add p.1.1 (A.neg p.1.2), by
          rw [A.left_distrib, cring_right_distrib, cring_right_distrib,
            p.2.1, cring_mul_neg, p.2.2.2, cring_neg_zero, A.zero_add,
            cring_neg_mul, A.mul_comm p.1.2 p.1.1, p.2.2.2, cring_neg_zero,
            cring_neg_mul, cring_mul_neg, cring_neg_neg, p.2.2.1, A.zero_add, A.add_zero]⟩
      naturality := fun {A B} f p =>
        Subtype.ext (by
          change B.add (f.toFun p.1.1) (B.neg (f.toFun p.1.2)) = f.toFun (A.add p.1.1 (A.neg p.1.2))
          rw [f.map_add, cring_hom_neg]) }
  j1 :=
    { app := fun A d =>
        ⟨(d.1, A.zero, A.zero),
          ⟨d.2, cring_mul_zero A A.zero, cring_mul_zero A A.zero,
           cring_mul_zero A d.1, cring_mul_zero A d.1, cring_mul_zero A A.zero⟩⟩
      naturality := fun f d => Subtype.ext (Prod.ext rfl (Prod.ext f.map_zero.symm f.map_zero.symm)) }
  j2 :=
    { app := fun A d =>
        ⟨(A.zero, d.1, A.zero),
          ⟨cring_mul_zero A A.zero, d.2, cring_mul_zero A A.zero,
           cring_zero_mul A d.1, cring_mul_zero A A.zero, cring_mul_zero A d.1⟩⟩
      naturality := fun f d => Subtype.ext (Prod.ext f.map_zero.symm (Prod.ext rfl f.map_zero.symm)) }
  j3 :=
    { app := fun A d =>
        ⟨(A.zero, A.zero, d.1),
          ⟨cring_mul_zero A A.zero, cring_mul_zero A A.zero, d.2,
           cring_mul_zero A A.zero, cring_zero_mul A d.1, cring_zero_mul A d.1⟩⟩
      naturality := fun f d => Subtype.ext (Prod.ext f.map_zero.symm (Prod.ext f.map_zero.symm rfl)) }
  diag3 :=
    { app := fun _ d => ⟨(d.1, d.1, d.1), ⟨d.2, d.2, d.2, d.2, d.2, d.2⟩⟩
      naturality := fun _ _ => rfl }
  s12 :=
    { app := fun _ p =>
        ⟨(p.1.1, p.1.1, p.1.2),
          ⟨p.2.1, p.2.1, p.2.2.1, p.2.1, p.2.2.2, p.2.2.2⟩⟩
      naturality := fun _ _ => rfl }
  k12 :=
    { app := fun A p =>
        ⟨(p.1.1, p.1.2, A.zero),
          ⟨p.2.1, p.2.2.1, cring_mul_zero A A.zero,
           p.2.2.2, cring_mul_zero A p.1.1, cring_mul_zero A p.1.2⟩⟩
      naturality := fun f p => Subtype.ext (Prod.ext rfl (Prod.ext rfl f.map_zero.symm)) }
  s23 :=
    { app := fun _ p =>
        ⟨(p.1.1, p.1.2, p.1.2),
          ⟨p.2.1, p.2.2.1, p.2.2.1, p.2.2.2, p.2.2.2, p.2.2.1⟩⟩
      naturality := fun _ _ => rfl }
  k23 :=
    { app := fun A p =>
        ⟨(A.zero, p.1.1, p.1.2),
          ⟨cring_mul_zero A A.zero, p.2.1, p.2.2.1,
           cring_zero_mul A p.1.1, cring_zero_mul A p.1.2, p.2.2.2⟩⟩
      naturality := fun f p => Subtype.ext (Prod.ext f.map_zero.symm (Prod.ext rfl rfl)) }
  pt_i1 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  pt_i2 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  pt_diag := algNatTrans_ext fun _ _ => Subtype.ext rfl
  pt_neg := algNatTrans_ext fun A _ => Subtype.ext (cring_neg_zero A)
  pt_j1 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  pt_j2 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  pt_j3 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  i1_p1 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  i2_p1 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  diag_p1 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  i1_p2 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  i2_p2 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  diag_p2 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  i1_swap := algNatTrans_ext fun _ _ => Subtype.ext rfl
  i2_swap := algNatTrans_ext fun _ _ => Subtype.ext rfl
  diag_swap := algNatTrans_ext fun _ _ => Subtype.ext rfl
  i1_sub := algNatTrans_ext fun A d => Subtype.ext (by
    change A.add d.1 (A.neg A.zero) = d.1
    rw [cring_neg_zero, A.add_zero])
  i2_sub := algNatTrans_ext fun A d => Subtype.ext (A.zero_add (A.neg d.1))
  diag_sub := algNatTrans_ext fun A d => Subtype.ext (A.add_neg d.1)
  i1_k12 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  i2_k12 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  diag_k12 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  i2_s12 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  diag_s12 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  i1_k23 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  i2_k23 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  diag_k23 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  i1_s23 := algNatTrans_ext fun _ _ => Subtype.ext rfl
  diag_s23 := algNatTrans_ext fun _ _ => Subtype.ext rfl

/-- Evaluation homomorphism `A[ε]/(ε^2) → A` sending `ε ↦ d`. -/
private def evalDual {A : CRing} (d : infD.obj A) : CRingHom (dualNumbers A) A where
  toFun p := A.add p.1 (A.mul p.2 d.1)
  map_zero := by change A.add A.zero (A.mul A.zero d.1) = A.zero; rw [cring_zero_mul, A.add_zero]
  map_one := by change A.add A.one (A.mul A.zero d.1) = A.one; rw [cring_zero_mul, A.add_zero]
  map_add x y := by
    change A.add (A.add x.1 y.1) (A.mul (A.add x.2 y.2) d.1) =
      A.add (A.add x.1 (A.mul x.2 d.1)) (A.add y.1 (A.mul y.2 d.1))
    rw [cring_right_distrib, A.add_assoc, ← A.add_assoc y.1 (A.mul x.2 d.1),
      A.add_comm y.1 (A.mul x.2 d.1), A.add_assoc, ← A.add_assoc]
  map_mul x y := by
    change A.add (A.mul x.1 y.1) (A.mul (A.add (A.mul x.1 y.2) (A.mul x.2 y.1)) d.1) =
      A.mul (A.add x.1 (A.mul x.2 d.1)) (A.add y.1 (A.mul y.2 d.1))
    have h0 : A.mul (A.mul x.2 d.1) (A.mul y.2 d.1) = A.zero := by
      calc
        A.mul (A.mul x.2 d.1) (A.mul y.2 d.1)
          = A.mul x.2 (A.mul d.1 (A.mul y.2 d.1)) := A.mul_assoc _ _ _
        _ = A.mul x.2 (A.mul y.2 (A.mul d.1 d.1)) := by
            rw [← A.mul_assoc d.1 y.2 d.1, A.mul_comm d.1 y.2, A.mul_assoc]
        _ = A.zero := by rw [d.2, cring_mul_zero, cring_mul_zero]
    symm
    rw [A.left_distrib, cring_right_distrib, cring_right_distrib, h0, A.add_zero,
      cring_right_distrib, A.mul_assoc, A.mul_comm d.1 y.1,
      ← A.mul_assoc x.2 y.1 d.1, ← A.mul_assoc x.1 y.2 d.1, A.add_assoc,
      A.add_comm (A.mul (A.mul x.2 y.1) d.1)]

/-- Inclusion `A → A[ε]/(ε^2)`. -/
private def inclDual (A : CRing) : CRingHom A (dualNumbers A) where
  toFun a := (a, A.zero)
  map_zero := rfl
  map_one := rfl
  map_add _ _ := Prod.ext rfl (A.zero_add A.zero).symm
  map_mul x y := Prod.ext rfl (by
    change A.zero = A.add (A.mul x A.zero) (A.mul A.zero y)
    rw [cring_mul_zero, cring_zero_mul, A.add_zero])

/-- Universal infinitesimal element `ε ∈ D(A[ε]/(ε^2))`. -/
private def epsDual (A : CRing) : infD.obj (dualNumbers A) :=
  ⟨(A.zero, A.one), Prod.ext (cring_mul_zero A A.zero) (by
    change A.add (A.mul A.zero A.one) (A.mul A.one A.zero) = A.zero
    rw [cring_zero_mul, cring_mul_zero, A.add_zero])⟩

/-- Exponential `X^D = algTan X` in `AlgTopos`. -/
private def algExpD (X : AlgPresheaf) : ExpObj AlgTopos algFinLim algInfSite.D X where
  obj := algTan X
  ev :=
    { app := fun _ p => X.map (evalDual p.2) p.1
      naturality := fun {A B} f p => by
        dsimp only [algFinLim, algTan, infD]
        rw [← X.map_comp, ← X.map_comp]
        congr 1
        apply cringHom_ext
        intro x
        change B.add (f.toFun x.1) (B.mul (f.toFun x.2) (f.toFun p.2.1)) =
          f.toFun (A.add x.1 (A.mul x.2 p.2.1))
        rw [f.map_add, f.map_mul] }
  curry {W} f :=
    { app := fun A w => f.app (dualNumbers A) (W.map (inclDual A) w, epsDual A)
      naturality := fun {A B} g w => by
        have hNat := f.naturality (dualNumbersMap g) (W.map (inclDual A) w, epsDual A)
        refine Eq.trans ?_ hNat
        congr 1
        dsimp only [algFinLim]
        apply Prod.ext
        · rw [← W.map_comp, ← W.map_comp]
          have hc : CRingHom.comp g (inclDual B) = CRingHom.comp (inclDual A) (dualNumbersMap g) :=
            cringHom_ext fun _ => Prod.ext rfl g.map_zero.symm
          rw [hc]
        · apply Subtype.ext; exact Prod.ext g.map_zero.symm g.map_one.symm }
  ev_curry {W} f := by
    apply algNatTrans_ext
    intro A p
    dsimp only [AlgTopos, algFinLim, prodMap]
    have hNat := f.naturality (evalDual p.2) (W.map (inclDual A) p.1, epsDual A)
    refine Eq.trans hNat.symm ?_
    congr 1
    dsimp only [algFinLim]
    apply Prod.ext
    · rw [← W.map_comp]
      have hId : CRingHom.comp (inclDual A) (evalDual p.2) = CRingHom.id A := by
        apply cringHom_ext; intro a
        change A.add a (A.mul A.zero p.2.1) = a
        rw [cring_zero_mul, A.add_zero]
      rw [hId, W.map_id]
    · apply Subtype.ext
      change A.add A.zero (A.mul A.one p.2.1) = p.2.1
      rw [A.one_mul, A.zero_add]
  curry_unique {W} f g hg := by
    apply algNatTrans_ext
    intro A w
    have hAt := congrFun (congrFun (congrArg AlgNatTrans.app hg) (dualNumbers A))
      (W.map (inclDual A) w, epsDual A)
    dsimp only [AlgTopos, algFinLim, prodMap] at hAt
    rw [← hAt, g.naturality (inclDual A)]
    dsimp only [algTan]
    rw [← X.map_comp]
    have hId : CRingHom.comp (dualNumbersMap (inclDual A)) (evalDual (epsDual A)) =
        CRingHom.id (dualNumbers A) := by
      apply cringHom_ext; intro p
      apply Prod.ext
      · change A.add p.1 (A.mul p.2 A.zero) = p.1; rw [cring_mul_zero, A.add_zero]
      · change A.add A.zero (A.add (A.mul p.2 A.one) (A.mul A.zero A.zero)) = p.2
        rw [A.mul_one, cring_mul_zero, A.add_zero, A.zero_add]
    rw [hId, X.map_id]

/-- Ring `A[ε_1, ε_2]/(ε_i ε_j)`. -/
private def dual2 (A : CRing) : CRing where
  carrier := A.carrier × A.carrier × A.carrier
  zero := (A.zero, A.zero, A.zero)
  one := (A.one, A.zero, A.zero)
  add x y := (A.add x.1 y.1, A.add x.2.1 y.2.1, A.add x.2.2 y.2.2)
  neg x := (A.neg x.1, A.neg x.2.1, A.neg x.2.2)
  mul x y :=
    (A.mul x.1 y.1,
     A.add (A.mul x.1 y.2.1) (A.mul x.2.1 y.1),
     A.add (A.mul x.1 y.2.2) (A.mul x.2.2 y.1))
  add_assoc _ _ _ := Prod.ext (A.add_assoc _ _ _) (Prod.ext (A.add_assoc _ _ _) (A.add_assoc _ _ _))
  zero_add _ := Prod.ext (A.zero_add _) (Prod.ext (A.zero_add _) (A.zero_add _))
  add_zero _ := Prod.ext (A.add_zero _) (Prod.ext (A.add_zero _) (A.add_zero _))
  add_comm _ _ := Prod.ext (A.add_comm _ _) (Prod.ext (A.add_comm _ _) (A.add_comm _ _))
  add_neg _ := Prod.ext (A.add_neg _) (Prod.ext (A.add_neg _) (A.add_neg _))
  mul_assoc a b c := by
    apply Prod.ext
    · exact A.mul_assoc _ _ _
    · apply Prod.ext <;> dsimp only <;>
      rw [A.left_distrib, cring_right_distrib, A.mul_assoc, A.mul_assoc, A.mul_assoc, A.add_assoc]
  one_mul a := Prod.ext (A.one_mul _) (Prod.ext
    (by dsimp only; rw [A.one_mul, cring_zero_mul, A.add_zero])
    (by dsimp only; rw [A.one_mul, cring_zero_mul, A.add_zero]))
  mul_one a := Prod.ext (A.mul_one _) (Prod.ext
    (by dsimp only; rw [cring_mul_zero, A.mul_one, A.zero_add])
    (by dsimp only; rw [cring_mul_zero, A.mul_one, A.zero_add]))
  mul_comm a b := Prod.ext (A.mul_comm _ _) (Prod.ext
    (by dsimp only; rw [A.mul_comm a.1 b.2.1, A.mul_comm a.2.1 b.1, A.add_comm])
    (by dsimp only; rw [A.mul_comm a.1 b.2.2, A.mul_comm a.2.2 b.1, A.add_comm]))
  left_distrib a b c := Prod.ext (A.left_distrib _ _ _) (Prod.ext
    (by
      dsimp only; rw [A.left_distrib, A.left_distrib, A.add_assoc,
        ← A.add_assoc (A.mul a.1 c.2.1) (A.mul a.2.1 b.1),
        A.add_comm (A.mul a.1 c.2.1) (A.mul a.2.1 b.1), A.add_assoc, ← A.add_assoc])
    (by
      dsimp only; rw [A.left_distrib, A.left_distrib, A.add_assoc,
        ← A.add_assoc (A.mul a.1 c.2.2) (A.mul a.2.2 b.1),
        A.add_comm (A.mul a.1 c.2.2) (A.mul a.2.2 b.1), A.add_assoc, ← A.add_assoc]))

private def dual2Map {A B : CRing} (f : CRingHom A B) : CRingHom (dual2 A) (dual2 B) where
  toFun x := (f.toFun x.1, f.toFun x.2.1, f.toFun x.2.2)
  map_zero := Prod.ext f.map_zero (Prod.ext f.map_zero f.map_zero)
  map_one := Prod.ext f.map_one (Prod.ext f.map_zero f.map_zero)
  map_add _ _ := Prod.ext (f.map_add _ _) (Prod.ext (f.map_add _ _) (f.map_add _ _))
  map_mul x y := Prod.ext (f.map_mul _ _) (Prod.ext
    (by change f.toFun (A.add _ _) = B.add _ _; rw [f.map_add, f.map_mul, f.map_mul])
    (by change f.toFun (A.add _ _) = B.add _ _; rw [f.map_add, f.map_mul, f.map_mul]))

private def evalDual2 {A : CRing} (d : infD2.obj A) : CRingHom (dual2 A) A where
  toFun p := A.add p.1 (A.add (A.mul p.2.1 d.1.1) (A.mul p.2.2 d.1.2))
  map_zero := by
    change A.add A.zero (A.add (A.mul A.zero d.1.1) (A.mul A.zero d.1.2)) = A.zero
    rw [cring_zero_mul, cring_zero_mul, A.add_zero, A.add_zero]
  map_one := by
    change A.add A.one (A.add (A.mul A.zero d.1.1) (A.mul A.zero d.1.2)) = A.one
    rw [cring_zero_mul, cring_zero_mul, A.add_zero, A.add_zero]
  map_add x y := by
    change A.add (A.add x.1 y.1)
        (A.add (A.mul (A.add x.2.1 y.2.1) d.1.1) (A.mul (A.add x.2.2 y.2.2) d.1.2)) =
      A.add (A.add x.1 (A.add (A.mul x.2.1 d.1.1) (A.mul x.2.2 d.1.2)))
        (A.add y.1 (A.add (A.mul y.2.1 d.1.1) (A.mul y.2.2 d.1.2)))
    rw [cring_right_distrib, cring_right_distrib]
    have hmid : A.add (A.add (A.mul x.2.1 d.1.1) (A.mul y.2.1 d.1.1))
        (A.add (A.mul x.2.2 d.1.2) (A.mul y.2.2 d.1.2)) =
      A.add (A.add (A.mul x.2.1 d.1.1) (A.mul x.2.2 d.1.2))
        (A.add (A.mul y.2.1 d.1.1) (A.mul y.2.2 d.1.2)) := by
      rw [A.add_assoc, ← A.add_assoc (A.mul y.2.1 d.1.1),
        A.add_comm (A.mul y.2.1 d.1.1) (A.mul x.2.2 d.1.2), A.add_assoc, ← A.add_assoc]
    rw [hmid, A.add_assoc, ← A.add_assoc y.1,
      A.add_comm y.1 (A.add (A.mul x.2.1 d.1.1) (A.mul x.2.2 d.1.2)), A.add_assoc, ← A.add_assoc]
  map_mul x y := by
    change A.add (A.mul x.1 y.1)
        (A.add (A.mul (A.add (A.mul x.1 y.2.1) (A.mul x.2.1 y.1)) d.1.1)
          (A.mul (A.add (A.mul x.1 y.2.2) (A.mul x.2.2 y.1)) d.1.2)) =
      A.mul (A.add x.1 (A.add (A.mul x.2.1 d.1.1) (A.mul x.2.2 d.1.2)))
        (A.add y.1 (A.add (A.mul y.2.1 d.1.1) (A.mul y.2.2 d.1.2)))
    have hkill : ∀ u v a b : A.carrier, A.mul a b = A.zero →
        A.mul (A.mul u a) (A.mul v b) = A.zero := fun u v a b hab => by
      calc
        A.mul (A.mul u a) (A.mul v b) = A.mul u (A.mul a (A.mul v b)) := A.mul_assoc _ _ _
        _ = A.mul u (A.mul v (A.mul a b)) := by rw [← A.mul_assoc a v b, A.mul_comm a v, A.mul_assoc]
        _ = A.zero := by rw [hab, cring_mul_zero, cring_mul_zero]
    have hquad : A.mul (A.add (A.mul x.2.1 d.1.1) (A.mul x.2.2 d.1.2))
        (A.add (A.mul y.2.1 d.1.1) (A.mul y.2.2 d.1.2)) = A.zero := by
      rw [A.left_distrib, cring_right_distrib, cring_right_distrib,
        hkill _ _ _ _ d.2.1, hkill _ _ _ _ d.2.2.2,
        hkill _ _ _ _ (by rw [A.mul_comm]; exact d.2.2.2), hkill _ _ _ _ d.2.2.1,
        A.add_zero, A.add_zero]
    symm
    rw [A.left_distrib (A.add x.1 _), cring_right_distrib A x.1, cring_right_distrib A x.1, hquad, A.add_zero,
      A.left_distrib x.1, cring_right_distrib A (A.mul x.2.1 d.1.1),
      cring_right_distrib A (A.mul x.1 y.2.1), cring_right_distrib A (A.mul x.1 y.2.2),
      A.mul_assoc x.2.1 d.1.1 y.1, A.mul_assoc x.2.2 d.1.2 y.1,
      A.mul_comm d.1.1 y.1, A.mul_comm d.1.2 y.1,
      ← A.mul_assoc x.2.1 y.1 d.1.1, ← A.mul_assoc x.2.2 y.1 d.1.2,
      ← A.mul_assoc x.1 y.2.1 d.1.1, ← A.mul_assoc x.1 y.2.2 d.1.2, A.add_assoc]
    congr 1
    rw [A.add_comm (A.add (A.mul (A.mul x.2.1 y.1) d.1.1) (A.mul (A.mul x.2.2 y.1) d.1.2)),
      A.add_assoc, ← A.add_assoc (A.mul (A.mul x.1 y.2.2) d.1.2),
      A.add_comm (A.mul (A.mul x.1 y.2.2) d.1.2) (A.mul (A.mul x.2.1 y.1) d.1.1),
      A.add_assoc, ← A.add_assoc]

private def inclDual2 (A : CRing) : CRingHom A (dual2 A) where
  toFun a := (a, A.zero, A.zero)
  map_zero := rfl
  map_one := rfl
  map_add _ _ := Prod.ext rfl (Prod.ext (A.zero_add A.zero).symm (A.zero_add A.zero).symm)
  map_mul x y := Prod.ext rfl (Prod.ext
    (by change A.zero = A.add (A.mul x A.zero) (A.mul A.zero y); rw [cring_mul_zero, cring_zero_mul, A.add_zero])
    (by change A.zero = A.add (A.mul x A.zero) (A.mul A.zero y); rw [cring_mul_zero, cring_zero_mul, A.add_zero]))

private def epsDual2 (A : CRing) : infD2.obj (dual2 A) :=
  ⟨((A.zero, A.one, A.zero), (A.zero, A.zero, A.one)),
    ⟨Prod.ext (cring_mul_zero A A.zero) (Prod.ext
        (by change A.add (A.mul A.zero A.one) (A.mul A.one A.zero) = A.zero; rw [cring_zero_mul, cring_mul_zero, A.add_zero])
        (by change A.add (A.mul A.zero A.zero) (A.mul A.zero A.zero) = A.zero; rw [cring_mul_zero, A.add_zero])),
     Prod.ext (cring_mul_zero A A.zero) (Prod.ext
        (by change A.add (A.mul A.zero A.zero) (A.mul A.zero A.zero) = A.zero; rw [cring_mul_zero, A.add_zero])
        (by change A.add (A.mul A.zero A.one) (A.mul A.one A.zero) = A.zero; rw [cring_zero_mul, cring_mul_zero, A.add_zero])),
     Prod.ext (cring_mul_zero A A.zero) (Prod.ext
        (by change A.add (A.mul A.zero A.zero) (A.mul A.one A.zero) = A.zero; rw [cring_mul_zero, cring_mul_zero, A.add_zero])
        (by change A.add (A.mul A.zero A.one) (A.mul A.zero A.zero) = A.zero; rw [cring_zero_mul, cring_mul_zero, A.add_zero]))⟩⟩

private def algTan2 (X : AlgPresheaf) : AlgPresheaf where
  obj A := X.obj (dual2 A)
  map f x := X.map (dual2Map f) x
  map_id A x := by
    have h : dual2Map (CRingHom.id A) = CRingHom.id (dual2 A) := rfl
    rw [h, X.map_id]
  map_comp f g x := by
    have h : dual2Map (CRingHom.comp f g) = CRingHom.comp (dual2Map f) (dual2Map g) := rfl
    rw [h, X.map_comp]

private def algExpD2 (X : AlgPresheaf) : ExpObj AlgTopos algFinLim algInfSite.D2 X where
  obj := algTan2 X
  ev :=
    { app := fun _ p => X.map (evalDual2 p.2) p.1
      naturality := fun {A B} f p => by
        dsimp only [algFinLim, algTan2, infD2]
        rw [← X.map_comp, ← X.map_comp]; congr 1
        apply cringHom_ext; intro x
        change B.add (f.toFun x.1) (B.add (B.mul (f.toFun x.2.1) (f.toFun p.2.1.1))
            (B.mul (f.toFun x.2.2) (f.toFun p.2.1.2))) =
          f.toFun (A.add x.1 (A.add (A.mul x.2.1 p.2.1.1) (A.mul x.2.2 p.2.1.2)))
        rw [f.map_add, f.map_add, f.map_mul, f.map_mul] }
  curry {W} f :=
    { app := fun A w => f.app (dual2 A) (W.map (inclDual2 A) w, epsDual2 A)
      naturality := fun {A B} g w => by
        have hNat := f.naturality (dual2Map g) (W.map (inclDual2 A) w, epsDual2 A)
        refine Eq.trans ?_ hNat; congr 1
        dsimp only [algFinLim]
        apply Prod.ext
        · rw [← W.map_comp, ← W.map_comp]
          have hc : CRingHom.comp g (inclDual2 B) = CRingHom.comp (inclDual2 A) (dual2Map g) :=
            cringHom_ext fun _ => Prod.ext rfl (Prod.ext g.map_zero.symm g.map_zero.symm)
          rw [hc]
        · apply Subtype.ext; exact Prod.ext
            (Prod.ext g.map_zero.symm (Prod.ext g.map_one.symm g.map_zero.symm))
            (Prod.ext g.map_zero.symm (Prod.ext g.map_zero.symm g.map_one.symm)) }
  ev_curry {W} f := by
    apply algNatTrans_ext; intro A p
    dsimp only [AlgTopos, algFinLim, prodMap]
    have hNat := f.naturality (evalDual2 p.2) (W.map (inclDual2 A) p.1, epsDual2 A)
    refine Eq.trans hNat.symm ?_; congr 1
    dsimp only [algFinLim]
    apply Prod.ext
    · rw [← W.map_comp]
      have hId : CRingHom.comp (inclDual2 A) (evalDual2 p.2) = CRingHom.id A := by
        apply cringHom_ext; intro a
        change A.add a (A.add (A.mul A.zero p.2.1.1) (A.mul A.zero p.2.1.2)) = a
        rw [cring_zero_mul, cring_zero_mul, A.add_zero, A.add_zero]
      rw [hId, W.map_id]
    · apply Subtype.ext; apply Prod.ext
      · change A.add A.zero (A.add (A.mul A.one p.2.1.1) (A.mul A.zero p.2.1.2)) = p.2.1.1
        rw [A.one_mul, cring_zero_mul, A.add_zero, A.zero_add]
      · change A.add A.zero (A.add (A.mul A.zero p.2.1.1) (A.mul A.one p.2.1.2)) = p.2.1.2
        rw [cring_zero_mul, A.one_mul, A.zero_add, A.zero_add]
  curry_unique {W} f g hg := by
    apply algNatTrans_ext; intro A w
    have hAt := congrFun (congrFun (congrArg AlgNatTrans.app hg) (dual2 A))
      (W.map (inclDual2 A) w, epsDual2 A)
    dsimp only [AlgTopos, algFinLim, prodMap] at hAt
    rw [← hAt, g.naturality (inclDual2 A)]
    dsimp only [algTan2]
    rw [← X.map_comp]
    have hId : CRingHom.comp (dual2Map (inclDual2 A)) (evalDual2 (epsDual2 A)) =
        CRingHom.id (dual2 A) := by
      apply cringHom_ext; intro p
      apply Prod.ext
      · change A.add p.1 (A.add (A.mul p.2.1 A.zero) (A.mul p.2.2 A.zero)) = p.1
        rw [cring_mul_zero, cring_mul_zero, A.add_zero, A.add_zero]
      · apply Prod.ext
        · change A.add A.zero (A.add (A.add (A.mul p.2.1 A.one) (A.mul A.zero A.zero))
              (A.add (A.mul p.2.2 A.zero) (A.mul A.zero A.zero))) = p.2.1
          rw [A.mul_one, cring_mul_zero, cring_mul_zero, A.add_zero, A.add_zero, A.add_zero, A.zero_add]
        · change A.add A.zero (A.add (A.add (A.mul p.2.1 A.zero) (A.mul A.zero A.zero))
              (A.add (A.mul p.2.2 A.one) (A.mul A.zero A.zero))) = p.2.2
          rw [A.mul_one, cring_mul_zero, cring_mul_zero, A.add_zero, A.add_zero, A.zero_add, A.zero_add]
    rw [hId, X.map_id]

/-- Ring `A[ε_1, ε_2, ε_3]/(ε_i ε_j)`. -/
private def dual3 (A : CRing) : CRing where
  carrier := A.carrier × A.carrier × A.carrier × A.carrier
  zero := (A.zero, A.zero, A.zero, A.zero)
  one := (A.one, A.zero, A.zero, A.zero)
  add x y := (A.add x.1 y.1, A.add x.2.1 y.2.1, A.add x.2.2.1 y.2.2.1, A.add x.2.2.2 y.2.2.2)
  neg x := (A.neg x.1, A.neg x.2.1, A.neg x.2.2.1, A.neg x.2.2.2)
  mul x y :=
    (A.mul x.1 y.1,
     A.add (A.mul x.1 y.2.1) (A.mul x.2.1 y.1),
     A.add (A.mul x.1 y.2.2.1) (A.mul x.2.2.1 y.1),
     A.add (A.mul x.1 y.2.2.2) (A.mul x.2.2.2 y.1))
  add_assoc _ _ _ := Prod.ext (A.add_assoc _ _ _)
    (Prod.ext (A.add_assoc _ _ _) (Prod.ext (A.add_assoc _ _ _) (A.add_assoc _ _ _)))
  zero_add _ := Prod.ext (A.zero_add _)
    (Prod.ext (A.zero_add _) (Prod.ext (A.zero_add _) (A.zero_add _)))
  add_zero _ := Prod.ext (A.add_zero _)
    (Prod.ext (A.add_zero _) (Prod.ext (A.add_zero _) (A.add_zero _)))
  add_comm _ _ := Prod.ext (A.add_comm _ _)
    (Prod.ext (A.add_comm _ _) (Prod.ext (A.add_comm _ _) (A.add_comm _ _)))
  add_neg _ := Prod.ext (A.add_neg _)
    (Prod.ext (A.add_neg _) (Prod.ext (A.add_neg _) (A.add_neg _)))
  mul_assoc a b c := by
    apply Prod.ext
    · exact A.mul_assoc _ _ _
    · apply Prod.ext
      · dsimp only; rw [A.left_distrib, cring_right_distrib, A.mul_assoc, A.mul_assoc, A.mul_assoc, A.add_assoc]
      · apply Prod.ext <;> dsimp only <;>
        rw [A.left_distrib, cring_right_distrib, A.mul_assoc, A.mul_assoc, A.mul_assoc, A.add_assoc]
  one_mul a := Prod.ext (A.one_mul _) (Prod.ext
    (by dsimp only; rw [A.one_mul, cring_zero_mul, A.add_zero])
    (Prod.ext (by dsimp only; rw [A.one_mul, cring_zero_mul, A.add_zero])
      (by dsimp only; rw [A.one_mul, cring_zero_mul, A.add_zero])))
  mul_one a := Prod.ext (A.mul_one _) (Prod.ext
    (by dsimp only; rw [cring_mul_zero, A.mul_one, A.zero_add])
    (Prod.ext (by dsimp only; rw [cring_mul_zero, A.mul_one, A.zero_add])
      (by dsimp only; rw [cring_mul_zero, A.mul_one, A.zero_add])))
  mul_comm a b := Prod.ext (A.mul_comm _ _) (Prod.ext
    (by dsimp only; rw [A.mul_comm a.1 b.2.1, A.mul_comm a.2.1 b.1, A.add_comm])
    (Prod.ext (by dsimp only; rw [A.mul_comm a.1 b.2.2.1, A.mul_comm a.2.2.1 b.1, A.add_comm])
      (by dsimp only; rw [A.mul_comm a.1 b.2.2.2, A.mul_comm a.2.2.2 b.1, A.add_comm])))
  left_distrib a b c := Prod.ext (A.left_distrib _ _ _) (Prod.ext
    (by
      dsimp only; rw [A.left_distrib, A.left_distrib, A.add_assoc,
        ← A.add_assoc (A.mul a.1 c.2.1) (A.mul a.2.1 b.1),
        A.add_comm (A.mul a.1 c.2.1) (A.mul a.2.1 b.1), A.add_assoc, ← A.add_assoc])
    (Prod.ext
      (by
        dsimp only; rw [A.left_distrib, A.left_distrib, A.add_assoc,
          ← A.add_assoc (A.mul a.1 c.2.2.1) (A.mul a.2.2.1 b.1),
          A.add_comm (A.mul a.1 c.2.2.1) (A.mul a.2.2.1 b.1), A.add_assoc, ← A.add_assoc])
      (by
        dsimp only; rw [A.left_distrib, A.left_distrib, A.add_assoc,
          ← A.add_assoc (A.mul a.1 c.2.2.2) (A.mul a.2.2.2 b.1),
          A.add_comm (A.mul a.1 c.2.2.2) (A.mul a.2.2.2 b.1), A.add_assoc, ← A.add_assoc])))

private def dual3Map {A B : CRing} (f : CRingHom A B) : CRingHom (dual3 A) (dual3 B) where
  toFun x := (f.toFun x.1, f.toFun x.2.1, f.toFun x.2.2.1, f.toFun x.2.2.2)
  map_zero := Prod.ext f.map_zero (Prod.ext f.map_zero (Prod.ext f.map_zero f.map_zero))
  map_one := Prod.ext f.map_one (Prod.ext f.map_zero (Prod.ext f.map_zero f.map_zero))
  map_add _ _ := Prod.ext (f.map_add _ _) (Prod.ext (f.map_add _ _) (Prod.ext (f.map_add _ _) (f.map_add _ _)))
  map_mul x y := Prod.ext (f.map_mul _ _) (Prod.ext
    (by change f.toFun (A.add _ _) = B.add _ _; rw [f.map_add, f.map_mul, f.map_mul])
    (Prod.ext (by change f.toFun (A.add _ _) = B.add _ _; rw [f.map_add, f.map_mul, f.map_mul])
      (by change f.toFun (A.add _ _) = B.add _ _; rw [f.map_add, f.map_mul, f.map_mul])))

private def evalDual3 {A : CRing} (d : infD3.obj A) : CRingHom (dual3 A) A where
  toFun p := A.add p.1 (A.add (A.mul p.2.1 d.1.1) (A.add (A.mul p.2.2.1 d.1.2.1) (A.mul p.2.2.2 d.1.2.2)))
  map_zero := by
    change A.add A.zero (A.add (A.mul A.zero d.1.1)
      (A.add (A.mul A.zero d.1.2.1) (A.mul A.zero d.1.2.2))) = A.zero
    rw [cring_zero_mul, cring_zero_mul, cring_zero_mul, A.add_zero, A.add_zero, A.add_zero]
  map_one := by
    change A.add A.one (A.add (A.mul A.zero d.1.1)
      (A.add (A.mul A.zero d.1.2.1) (A.mul A.zero d.1.2.2))) = A.one
    rw [cring_zero_mul, cring_zero_mul, cring_zero_mul, A.add_zero, A.add_zero, A.add_zero]
  map_add x y := by
    change A.add (A.add x.1 y.1)
        (A.add (A.mul (A.add x.2.1 y.2.1) d.1.1)
          (A.add (A.mul (A.add x.2.2.1 y.2.2.1) d.1.2.1) (A.mul (A.add x.2.2.2 y.2.2.2) d.1.2.2))) =
      A.add (A.add x.1 (A.add (A.mul x.2.1 d.1.1) (A.add (A.mul x.2.2.1 d.1.2.1) (A.mul x.2.2.2 d.1.2.2))))
        (A.add y.1 (A.add (A.mul y.2.1 d.1.1) (A.add (A.mul y.2.2.1 d.1.2.1) (A.mul y.2.2.2 d.1.2.2))))
    have hswap4 : ∀ a b c e : A.carrier,
        A.add (A.add a b) (A.add c e) = A.add (A.add a c) (A.add b e) := fun a b c e => by
      rw [A.add_assoc, ← A.add_assoc b c e, A.add_comm b c, A.add_assoc, ← A.add_assoc]
    rw [cring_right_distrib, cring_right_distrib, cring_right_distrib,
      hswap4 (A.mul x.2.2.1 d.1.2.1), hswap4 (A.mul x.2.1 d.1.1), hswap4 x.1]
  map_mul x y := by
    change A.add (A.mul x.1 y.1)
        (A.add (A.mul (A.add (A.mul x.1 y.2.1) (A.mul x.2.1 y.1)) d.1.1)
          (A.add (A.mul (A.add (A.mul x.1 y.2.2.1) (A.mul x.2.2.1 y.1)) d.1.2.1)
            (A.mul (A.add (A.mul x.1 y.2.2.2) (A.mul x.2.2.2 y.1)) d.1.2.2))) =
      A.mul (A.add x.1 (A.add (A.mul x.2.1 d.1.1) (A.add (A.mul x.2.2.1 d.1.2.1) (A.mul x.2.2.2 d.1.2.2))))
        (A.add y.1 (A.add (A.mul y.2.1 d.1.1) (A.add (A.mul y.2.2.1 d.1.2.1) (A.mul y.2.2.2 d.1.2.2))))
    have hkill : ∀ u v a b : A.carrier, A.mul a b = A.zero →
        A.mul (A.mul u a) (A.mul v b) = A.zero := fun u v a b hab => by
      calc
        A.mul (A.mul u a) (A.mul v b) = A.mul u (A.mul a (A.mul v b)) := A.mul_assoc _ _ _
        _ = A.mul u (A.mul v (A.mul a b)) := by rw [← A.mul_assoc a v b, A.mul_comm a v, A.mul_assoc]
        _ = A.zero := by rw [hab, cring_mul_zero, cring_mul_zero]
    have hmul_zero_sum : ∀ u a : A.carrier,
        A.mul a d.1.1 = A.zero → A.mul a d.1.2.1 = A.zero → A.mul a d.1.2.2 = A.zero →
        A.mul (A.mul u a) (A.add (A.mul y.2.1 d.1.1) (A.add (A.mul y.2.2.1 d.1.2.1) (A.mul y.2.2.2 d.1.2.2))) =
          A.zero := fun u a h1 h2 h3 => by
      rw [A.left_distrib, A.left_distrib, hkill _ _ _ _ h1, hkill _ _ _ _ h2, hkill _ _ _ _ h3,
        A.add_zero, A.add_zero]
    have hquad : A.mul (A.add (A.mul x.2.1 d.1.1) (A.add (A.mul x.2.2.1 d.1.2.1) (A.mul x.2.2.2 d.1.2.2)))
        (A.add (A.mul y.2.1 d.1.1) (A.add (A.mul y.2.2.1 d.1.2.1) (A.mul y.2.2.2 d.1.2.2))) = A.zero := by
      rw [cring_right_distrib, cring_right_distrib,
        hmul_zero_sum _ _ d.2.1 d.2.2.2.2.1 d.2.2.2.2.2.1,
        hmul_zero_sum _ _ (by rw [A.mul_comm]; exact d.2.2.2.2.1) d.2.2.1 d.2.2.2.2.2.2,
        hmul_zero_sum _ _ (by rw [A.mul_comm]; exact d.2.2.2.2.2.1) (by rw [A.mul_comm]; exact d.2.2.2.2.2.2) d.2.2.2.1,
        A.add_zero, A.add_zero]
    have hswap4 : ∀ a b c e : A.carrier,
        A.add (A.add a b) (A.add c e) = A.add (A.add a c) (A.add b e) := fun a b c e => by
      rw [A.add_assoc, ← A.add_assoc b c e, A.add_comm b c, A.add_assoc, ← A.add_assoc]
    symm
    rw [A.left_distrib (A.add x.1 _), cring_right_distrib A x.1, cring_right_distrib A x.1, hquad, A.add_zero,
      A.left_distrib x.1, A.left_distrib x.1,
      cring_right_distrib A (A.mul x.2.1 d.1.1), cring_right_distrib A (A.mul x.2.2.1 d.1.2.1),
      cring_right_distrib A (A.mul x.1 y.2.1), cring_right_distrib A (A.mul x.1 y.2.2.1),
      cring_right_distrib A (A.mul x.1 y.2.2.2),
      A.mul_assoc x.2.1 d.1.1 y.1, A.mul_assoc x.2.2.1 d.1.2.1 y.1, A.mul_assoc x.2.2.2 d.1.2.2 y.1,
      A.mul_comm d.1.1 y.1, A.mul_comm d.1.2.1 y.1, A.mul_comm d.1.2.2 y.1,
      ← A.mul_assoc x.2.1 y.1 d.1.1, ← A.mul_assoc x.2.2.1 y.1 d.1.2.1, ← A.mul_assoc x.2.2.2 y.1 d.1.2.2,
      ← A.mul_assoc x.1 y.2.1 d.1.1, ← A.mul_assoc x.1 y.2.2.1 d.1.2.1, ← A.mul_assoc x.1 y.2.2.2 d.1.2.2,
      A.add_assoc]
    congr 1
    rw [A.add_comm (A.add (A.mul (A.mul x.2.1 y.1) d.1.1) _),
      hswap4 (A.mul (A.mul x.1 y.2.1) d.1.1), hswap4 (A.mul (A.mul x.1 y.2.2.1) d.1.2.1)]

private def inclDual3 (A : CRing) : CRingHom A (dual3 A) where
  toFun a := (a, A.zero, A.zero, A.zero)
  map_zero := rfl
  map_one := rfl
  map_add _ _ := Prod.ext rfl (Prod.ext (A.zero_add A.zero).symm
    (Prod.ext (A.zero_add A.zero).symm (A.zero_add A.zero).symm))
  map_mul x y := Prod.ext rfl (Prod.ext
    (by change A.zero = A.add (A.mul x A.zero) (A.mul A.zero y); rw [cring_mul_zero, cring_zero_mul, A.add_zero])
    (Prod.ext
      (by change A.zero = A.add (A.mul x A.zero) (A.mul A.zero y); rw [cring_mul_zero, cring_zero_mul, A.add_zero])
      (by change A.zero = A.add (A.mul x A.zero) (A.mul A.zero y); rw [cring_mul_zero, cring_zero_mul, A.add_zero])))

private def epsDual3 (A : CRing) : infD3.obj (dual3 A) :=
  ⟨((A.zero, A.one, A.zero, A.zero),
    (A.zero, A.zero, A.one, A.zero),
    (A.zero, A.zero, A.zero, A.one)),
    ⟨Prod.ext (cring_mul_zero A A.zero) (Prod.ext
        (by change A.add (A.mul A.zero A.one) (A.mul A.one A.zero) = A.zero; rw [cring_zero_mul, cring_mul_zero, A.add_zero])
        (Prod.ext (by change A.add (A.mul A.zero A.zero) (A.mul A.zero A.zero) = A.zero; rw [cring_mul_zero, A.add_zero])
          (by change A.add (A.mul A.zero A.zero) (A.mul A.zero A.zero) = A.zero; rw [cring_mul_zero, A.add_zero]))),
     Prod.ext (cring_mul_zero A A.zero) (Prod.ext
        (by change A.add (A.mul A.zero A.zero) (A.mul A.zero A.zero) = A.zero; rw [cring_mul_zero, A.add_zero])
        (Prod.ext (by change A.add (A.mul A.zero A.one) (A.mul A.one A.zero) = A.zero; rw [cring_zero_mul, cring_mul_zero, A.add_zero])
          (by change A.add (A.mul A.zero A.zero) (A.mul A.zero A.zero) = A.zero; rw [cring_mul_zero, A.add_zero]))),
     Prod.ext (cring_mul_zero A A.zero) (Prod.ext
        (by change A.add (A.mul A.zero A.zero) (A.mul A.zero A.zero) = A.zero; rw [cring_mul_zero, A.add_zero])
        (Prod.ext (by change A.add (A.mul A.zero A.zero) (A.mul A.zero A.zero) = A.zero; rw [cring_mul_zero, A.add_zero])
          (by change A.add (A.mul A.zero A.one) (A.mul A.one A.zero) = A.zero; rw [cring_zero_mul, cring_mul_zero, A.add_zero]))),
     Prod.ext (cring_mul_zero A A.zero) (Prod.ext
        (by change A.add (A.mul A.zero A.zero) (A.mul A.one A.zero) = A.zero; rw [cring_mul_zero, cring_mul_zero, A.add_zero])
        (Prod.ext (by change A.add (A.mul A.zero A.one) (A.mul A.zero A.zero) = A.zero; rw [cring_zero_mul, cring_mul_zero, A.add_zero])
          (by change A.add (A.mul A.zero A.zero) (A.mul A.zero A.zero) = A.zero; rw [cring_mul_zero, A.add_zero]))),
     Prod.ext (cring_mul_zero A A.zero) (Prod.ext
        (by change A.add (A.mul A.zero A.zero) (A.mul A.one A.zero) = A.zero; rw [cring_mul_zero, cring_mul_zero, A.add_zero])
        (Prod.ext (by change A.add (A.mul A.zero A.zero) (A.mul A.zero A.zero) = A.zero; rw [cring_mul_zero, A.add_zero])
          (by change A.add (A.mul A.zero A.one) (A.mul A.zero A.zero) = A.zero; rw [cring_zero_mul, cring_mul_zero, A.add_zero]))),
     Prod.ext (cring_mul_zero A A.zero) (Prod.ext
        (by change A.add (A.mul A.zero A.zero) (A.mul A.zero A.zero) = A.zero; rw [cring_mul_zero, A.add_zero])
        (Prod.ext (by change A.add (A.mul A.zero A.zero) (A.mul A.one A.zero) = A.zero; rw [cring_mul_zero, cring_mul_zero, A.add_zero])
          (by change A.add (A.mul A.zero A.one) (A.mul A.zero A.zero) = A.zero; rw [cring_zero_mul, cring_mul_zero, A.add_zero])))⟩⟩

private def algTan3 (X : AlgPresheaf) : AlgPresheaf where
  obj A := X.obj (dual3 A)
  map f x := X.map (dual3Map f) x
  map_id A x := by
    have h : dual3Map (CRingHom.id A) = CRingHom.id (dual3 A) := rfl
    rw [h, X.map_id]
  map_comp f g x := by
    have h : dual3Map (CRingHom.comp f g) = CRingHom.comp (dual3Map f) (dual3Map g) := rfl
    rw [h, X.map_comp]

private def algExpD3 (X : AlgPresheaf) : ExpObj AlgTopos algFinLim algInfSite.D3 X where
  obj := algTan3 X
  ev :=
    { app := fun _ p => X.map (evalDual3 p.2) p.1
      naturality := fun {A B} f p => by
        dsimp only [algFinLim, algTan3, infD3]
        rw [← X.map_comp, ← X.map_comp]; congr 1
        apply cringHom_ext; intro x
        change B.add (f.toFun x.1) (B.add (B.mul (f.toFun x.2.1) (f.toFun p.2.1.1))
            (B.add (B.mul (f.toFun x.2.2.1) (f.toFun p.2.1.2.1))
              (B.mul (f.toFun x.2.2.2) (f.toFun p.2.1.2.2)))) =
          f.toFun (A.add x.1 (A.add (A.mul x.2.1 p.2.1.1)
            (A.add (A.mul x.2.2.1 p.2.1.2.1) (A.mul x.2.2.2 p.2.1.2.2))))
        rw [f.map_add, f.map_add, f.map_add, f.map_mul, f.map_mul, f.map_mul] }
  curry {W} f :=
    { app := fun A w => f.app (dual3 A) (W.map (inclDual3 A) w, epsDual3 A)
      naturality := fun {A B} g w => by
        have hNat := f.naturality (dual3Map g) (W.map (inclDual3 A) w, epsDual3 A)
        refine Eq.trans ?_ hNat; congr 1
        dsimp only [algFinLim]
        apply Prod.ext
        · rw [← W.map_comp, ← W.map_comp]
          have hc : CRingHom.comp g (inclDual3 B) = CRingHom.comp (inclDual3 A) (dual3Map g) :=
            cringHom_ext fun _ => Prod.ext rfl (Prod.ext g.map_zero.symm (Prod.ext g.map_zero.symm g.map_zero.symm))
          rw [hc]
        · apply Subtype.ext; exact Prod.ext
            (Prod.ext g.map_zero.symm (Prod.ext g.map_one.symm (Prod.ext g.map_zero.symm g.map_zero.symm)))
            (Prod.ext
              (Prod.ext g.map_zero.symm (Prod.ext g.map_zero.symm (Prod.ext g.map_one.symm g.map_zero.symm)))
              (Prod.ext g.map_zero.symm (Prod.ext g.map_zero.symm (Prod.ext g.map_zero.symm g.map_one.symm)))) }
  ev_curry {W} f := by
    apply algNatTrans_ext; intro A p
    dsimp only [AlgTopos, algFinLim, prodMap]
    have hNat := f.naturality (evalDual3 p.2) (W.map (inclDual3 A) p.1, epsDual3 A)
    refine Eq.trans hNat.symm ?_; congr 1
    dsimp only [algFinLim]
    apply Prod.ext
    · rw [← W.map_comp]
      have hId : CRingHom.comp (inclDual3 A) (evalDual3 p.2) = CRingHom.id A := by
        apply cringHom_ext; intro a
        change A.add a (A.add (A.mul A.zero p.2.1.1)
          (A.add (A.mul A.zero p.2.1.2.1) (A.mul A.zero p.2.1.2.2))) = a
        rw [cring_zero_mul, cring_zero_mul, cring_zero_mul, A.add_zero, A.add_zero, A.add_zero]
      rw [hId, W.map_id]
    · apply Subtype.ext; apply Prod.ext
      · change A.add A.zero (A.add (A.mul A.one p.2.1.1)
          (A.add (A.mul A.zero p.2.1.2.1) (A.mul A.zero p.2.1.2.2))) = p.2.1.1
        rw [A.one_mul, cring_zero_mul, cring_zero_mul, A.add_zero, A.add_zero, A.zero_add]
      · apply Prod.ext
        · change A.add A.zero (A.add (A.mul A.zero p.2.1.1)
            (A.add (A.mul A.one p.2.1.2.1) (A.mul A.zero p.2.1.2.2))) = p.2.1.2.1
          rw [cring_zero_mul, A.one_mul, cring_zero_mul, A.add_zero, A.zero_add, A.zero_add]
        · change A.add A.zero (A.add (A.mul A.zero p.2.1.1)
            (A.add (A.mul A.zero p.2.1.2.1) (A.mul A.one p.2.1.2.2))) = p.2.1.2.2
          rw [cring_zero_mul, cring_zero_mul, A.one_mul, A.zero_add, A.zero_add, A.zero_add]
  curry_unique {W} f g hg := by
    apply algNatTrans_ext; intro A w
    have hAt := congrFun (congrFun (congrArg AlgNatTrans.app hg) (dual3 A))
      (W.map (inclDual3 A) w, epsDual3 A)
    dsimp only [AlgTopos, algFinLim, prodMap] at hAt
    rw [← hAt, g.naturality (inclDual3 A)]
    dsimp only [algTan3]
    rw [← X.map_comp]
    have hId : CRingHom.comp (dual3Map (inclDual3 A)) (evalDual3 (epsDual3 A)) =
        CRingHom.id (dual3 A) := by
      apply cringHom_ext; intro p
      apply Prod.ext
      · change A.add p.1 (A.add (A.mul p.2.1 A.zero)
          (A.add (A.mul p.2.2.1 A.zero) (A.mul p.2.2.2 A.zero))) = p.1
        rw [cring_mul_zero, cring_mul_zero, cring_mul_zero, A.add_zero, A.add_zero, A.add_zero]
      · apply Prod.ext
        · change A.add A.zero (A.add (A.add (A.mul p.2.1 A.one) (A.mul A.zero A.zero))
            (A.add (A.add (A.mul p.2.2.1 A.zero) (A.mul A.zero A.zero))
              (A.add (A.mul p.2.2.2 A.zero) (A.mul A.zero A.zero)))) = p.2.1
          simp only [A.mul_one, cring_mul_zero, A.add_zero, A.zero_add]
        · apply Prod.ext
          · change A.add A.zero (A.add (A.add (A.mul p.2.1 A.zero) (A.mul A.zero A.zero))
              (A.add (A.add (A.mul p.2.2.1 A.one) (A.mul A.zero A.zero))
                (A.add (A.mul p.2.2.2 A.zero) (A.mul A.zero A.zero)))) = p.2.2.1
            simp only [A.mul_one, cring_mul_zero, A.add_zero, A.zero_add]
          · change A.add A.zero (A.add (A.add (A.mul p.2.1 A.zero) (A.mul A.zero A.zero))
              (A.add (A.add (A.mul p.2.2.1 A.zero) (A.mul A.zero A.zero))
                (A.add (A.mul p.2.2.2 A.one) (A.mul A.zero A.zero)))) = p.2.2.2
            simp only [A.mul_one, cring_mul_zero, A.add_zero, A.zero_add]
    rw [hId, X.map_id]

/-! ### Part 4: Affine Schemes `Spec(B)` are Infinitesimally Linear and `T(Spec B) ≅ Der(B, -)` -/

private def dnFst {A : CRing} (p : (dualNumbers A).carrier) : A.carrier := p.1
private def dnSnd {A : CRing} (p : (dualNumbers A).carrier) : A.carrier := p.2

private lemma evalDual_zero_app {A : CRing} (p : (dualNumbers A).carrier) :
    (evalDual (algInfSite.pt.app A PUnit.unit)).toFun p = p.1 := by
  change A.add p.1 (A.mul p.2 A.zero) = p.1
  rw [cring_mul_zero, A.add_zero]

private lemma expPrecomp_i1_spec {B A : CRing} (h : CRingHom B (dual2 A)) (b : B.carrier) :
    ((expPrecomp algFinLim (algExpD (specObj B)) (algExpD2 (specObj B)) algInfSite.i1).app A h).toFun b =
      ((h.toFun b).1, (h.toFun b).2.1) := by
  dsimp only [expPrecomp, algExpD, algExpD2, algInfSite, AlgTopos, algFinLim, prodMap, specObj,
    CRingHom.comp, evalDual2, dual2Map, inclDual, epsDual]
  apply Prod.ext
  · change A.add (h.toFun b).1 (A.add (A.mul (h.toFun b).2.1 A.zero) (A.mul (h.toFun b).2.2 A.zero)) =
      (h.toFun b).1
    rw [cring_mul_zero, cring_mul_zero, A.add_zero, A.add_zero]
  · change A.add A.zero (A.add (A.add (A.mul (h.toFun b).2.1 A.one) (A.mul A.zero A.zero))
      (A.add (A.mul (h.toFun b).2.2 A.zero) (A.mul A.zero A.zero))) = (h.toFun b).2.1
    rw [A.mul_one, cring_mul_zero, cring_mul_zero, A.add_zero, A.add_zero, A.add_zero, A.zero_add]

private lemma expPrecomp_i2_spec {B A : CRing} (h : CRingHom B (dual2 A)) (b : B.carrier) :
    ((expPrecomp algFinLim (algExpD (specObj B)) (algExpD2 (specObj B)) algInfSite.i2).app A h).toFun b =
      ((h.toFun b).1, (h.toFun b).2.2) := by
  dsimp only [expPrecomp, algExpD, algExpD2, algInfSite, AlgTopos, algFinLim, prodMap, specObj,
    CRingHom.comp, evalDual2, dual2Map, inclDual, epsDual]
  apply Prod.ext
  · change A.add (h.toFun b).1 (A.add (A.mul (h.toFun b).2.1 A.zero) (A.mul (h.toFun b).2.2 A.zero)) =
      (h.toFun b).1
    rw [cring_mul_zero, cring_mul_zero, A.add_zero, A.add_zero]
  · change A.add A.zero (A.add (A.add (A.mul (h.toFun b).2.1 A.zero) (A.mul A.zero A.zero))
      (A.add (A.mul (h.toFun b).2.2 A.one) (A.mul A.zero A.zero))) = (h.toFun b).2.2
    rw [A.mul_one, cring_mul_zero, cring_mul_zero, A.add_zero, A.add_zero, A.zero_add, A.zero_add]

private lemma expPrecomp_diag_spec {B A : CRing} (h : CRingHom B (dual2 A)) (b : B.carrier) :
    ((expPrecomp algFinLim (algExpD (specObj B)) (algExpD2 (specObj B)) algInfSite.diag).app A h).toFun b =
      ((h.toFun b).1, A.add (h.toFun b).2.1 (h.toFun b).2.2) := by
  dsimp only [expPrecomp, algExpD, algExpD2, algInfSite, AlgTopos, algFinLim, prodMap, specObj,
    CRingHom.comp, evalDual2, dual2Map, inclDual, epsDual]
  apply Prod.ext
  · change A.add (h.toFun b).1 (A.add (A.mul (h.toFun b).2.1 A.zero) (A.mul (h.toFun b).2.2 A.zero)) =
      (h.toFun b).1
    rw [cring_mul_zero, cring_mul_zero, A.add_zero, A.add_zero]
  · change A.add A.zero (A.add (A.add (A.mul (h.toFun b).2.1 A.one) (A.mul A.zero A.zero))
      (A.add (A.mul (h.toFun b).2.2 A.one) (A.mul A.zero A.zero))) = A.add (h.toFun b).2.1 (h.toFun b).2.2
    rw [A.mul_one, A.mul_one, cring_mul_zero, A.add_zero, A.add_zero, A.zero_add]

private lemma expPrecomp_j1_spec {B A : CRing} (h : CRingHom B (dual3 A)) (b : B.carrier) :
    ((expPrecomp algFinLim (algExpD (specObj B)) (algExpD3 (specObj B)) algInfSite.j1).app A h).toFun b =
      ((h.toFun b).1, (h.toFun b).2.1) := by
  dsimp only [expPrecomp, algExpD, algExpD3, algInfSite, AlgTopos, algFinLim, prodMap, specObj,
    CRingHom.comp, evalDual3, dual3Map, inclDual, epsDual]
  apply Prod.ext
  · change A.add (h.toFun b).1 (A.add (A.mul (h.toFun b).2.1 A.zero)
      (A.add (A.mul (h.toFun b).2.2.1 A.zero) (A.mul (h.toFun b).2.2.2 A.zero))) = (h.toFun b).1
    rw [cring_mul_zero, cring_mul_zero, cring_mul_zero, A.add_zero, A.add_zero, A.add_zero]
  · change A.add A.zero (A.add (A.add (A.mul (h.toFun b).2.1 A.one) (A.mul A.zero A.zero))
      (A.add (A.add (A.mul (h.toFun b).2.2.1 A.zero) (A.mul A.zero A.zero))
        (A.add (A.mul (h.toFun b).2.2.2 A.zero) (A.mul A.zero A.zero)))) = (h.toFun b).2.1
    simp only [A.mul_one, cring_mul_zero, A.add_zero, A.zero_add]

private lemma expPrecomp_j2_spec {B A : CRing} (h : CRingHom B (dual3 A)) (b : B.carrier) :
    ((expPrecomp algFinLim (algExpD (specObj B)) (algExpD3 (specObj B)) algInfSite.j2).app A h).toFun b =
      ((h.toFun b).1, (h.toFun b).2.2.1) := by
  dsimp only [expPrecomp, algExpD, algExpD3, algInfSite, AlgTopos, algFinLim, prodMap, specObj,
    CRingHom.comp, evalDual3, dual3Map, inclDual, epsDual]
  apply Prod.ext
  · change A.add (h.toFun b).1 (A.add (A.mul (h.toFun b).2.1 A.zero)
      (A.add (A.mul (h.toFun b).2.2.1 A.zero) (A.mul (h.toFun b).2.2.2 A.zero))) = (h.toFun b).1
    rw [cring_mul_zero, cring_mul_zero, cring_mul_zero, A.add_zero, A.add_zero, A.add_zero]
  · change A.add A.zero (A.add (A.add (A.mul (h.toFun b).2.1 A.zero) (A.mul A.zero A.zero))
      (A.add (A.add (A.mul (h.toFun b).2.2.1 A.one) (A.mul A.zero A.zero))
        (A.add (A.mul (h.toFun b).2.2.2 A.zero) (A.mul A.zero A.zero)))) = (h.toFun b).2.2.1
    simp only [A.mul_one, cring_mul_zero, A.add_zero, A.zero_add]

private lemma expPrecomp_j3_spec {B A : CRing} (h : CRingHom B (dual3 A)) (b : B.carrier) :
    ((expPrecomp algFinLim (algExpD (specObj B)) (algExpD3 (specObj B)) algInfSite.j3).app A h).toFun b =
      ((h.toFun b).1, (h.toFun b).2.2.2) := by
  dsimp only [expPrecomp, algExpD, algExpD3, algInfSite, AlgTopos, algFinLim, prodMap, specObj,
    CRingHom.comp, evalDual3, dual3Map, inclDual, epsDual]
  apply Prod.ext
  · change A.add (h.toFun b).1 (A.add (A.mul (h.toFun b).2.1 A.zero)
      (A.add (A.mul (h.toFun b).2.2.1 A.zero) (A.mul (h.toFun b).2.2.2 A.zero))) = (h.toFun b).1
    rw [cring_mul_zero, cring_mul_zero, cring_mul_zero, A.add_zero, A.add_zero, A.add_zero]
  · change A.add A.zero (A.add (A.add (A.mul (h.toFun b).2.1 A.zero) (A.mul A.zero A.zero))
      (A.add (A.add (A.mul (h.toFun b).2.2.1 A.zero) (A.mul A.zero A.zero))
        (A.add (A.mul (h.toFun b).2.2.2 A.one) (A.mul A.zero A.zero)))) = (h.toFun b).2.2.2
    simp only [A.mul_one, cring_mul_zero, A.add_zero, A.zero_add]

private def specInfLinear (B : CRing) :
    InfLinear AlgTopos algFinLim algInfSite (specObj B) where
  expD := algExpD (specObj B)
  expD2 := algExpD2 (specObj B)
  expD3 := algExpD3 (specObj B)
  iso2 :=
    { hom := comp2Map algFinLim algInfSite (specObj B) (algExpD (specObj B)) (algExpD2 (specObj B))
      inv :=
        { app := fun A p =>
            have hBase : ∀ b : B.carrier, (p.1.1.toFun b).1 = (p.1.2.toFun b).1 := fun b => by
              have hb := congrFun (congrArg CRingHom.toFun p.2) b
              dsimp only [tanProj, expEvalPt, algExpD, AlgTopos, algFinLim, specObj, CRingHom.comp] at hb
              rw [evalDual_zero_app, evalDual_zero_app] at hb
              exact hb
            { toFun := fun b => ((p.1.1.toFun b).1, (p.1.1.toFun b).2, (p.1.2.toFun b).2)
              map_zero := by
                have hz1 := congrArg dnFst p.1.1.map_zero
                have hz2 := congrArg dnSnd p.1.1.map_zero
                have hz3 := congrArg dnSnd p.1.2.map_zero
                exact Prod.ext hz1 (Prod.ext hz2 hz3)
              map_one := by
                have ho1 := congrArg dnFst p.1.1.map_one
                have ho2 := congrArg dnSnd p.1.1.map_one
                have ho3 := congrArg dnSnd p.1.2.map_one
                exact Prod.ext ho1 (Prod.ext ho2 ho3)
              map_add := fun x y => by
                have ha1 := congrArg dnFst (p.1.1.map_add x y)
                have ha2 := congrArg dnSnd (p.1.1.map_add x y)
                have ha3 := congrArg dnSnd (p.1.2.map_add x y)
                exact Prod.ext ha1 (Prod.ext ha2 ha3)
              map_mul := fun x y => by
                have hm1 := congrArg dnFst (p.1.1.map_mul x y)
                have hm2 := congrArg dnSnd (p.1.1.map_mul x y)
                have hm3 := congrArg dnSnd (p.1.2.map_mul x y)
                dsimp only [dnSnd, dualNumbers] at hm3
                rw [← hBase x, ← hBase y] at hm3
                exact Prod.ext hm1 (Prod.ext hm2 hm3) }
          naturality := fun _ _ => cringHom_ext fun _ => rfl }
      hom_inv := algNatTrans_ext fun A h => cringHom_ext fun b => by
        have h1' := congrArg dnFst (expPrecomp_i1_spec h b)
        have h2' := congrArg dnSnd (expPrecomp_i1_spec h b)
        have h3' := congrArg dnSnd (expPrecomp_i2_spec h b)
        exact Prod.ext h1' (Prod.ext h2' h3')
      inv_hom := algNatTrans_ext fun A p => Subtype.ext (Prod.ext
        (cringHom_ext fun b => by
          change ((expPrecomp algFinLim (algExpD (specObj B)) (algExpD2 (specObj B)) algInfSite.i1).app A _).toFun b =
            p.1.1.toFun b
          rw [expPrecomp_i1_spec]; rfl)
        (cringHom_ext fun b => by
          have hBase : (p.1.1.toFun b).1 = (p.1.2.toFun b).1 := by
            have hb := congrFun (congrArg CRingHom.toFun p.2) b
            dsimp only [tanProj, expEvalPt, algExpD, AlgTopos, algFinLim, specObj, CRingHom.comp] at hb
            rw [evalDual_zero_app, evalDual_zero_app] at hb
            exact hb
          change ((expPrecomp algFinLim (algExpD (specObj B)) (algExpD2 (specObj B)) algInfSite.i2).app A _).toFun b =
            p.1.2.toFun b
          rw [expPrecomp_i2_spec]
          exact Prod.ext hBase rfl)) }
  iso2_hom := rfl
  iso3 :=
    { hom := comp3Map algFinLim algInfSite (specObj B) (algExpD (specObj B)) (algExpD3 (specObj B))
      inv :=
        { app := fun A p =>
            have hBase12 : ∀ b : B.carrier, (p.1.1.1.1.toFun b).1 = (p.1.1.1.2.toFun b).1 := fun b => by
              have hb := congrFun (congrArg CRingHom.toFun p.1.1.2) b
              dsimp only [tanProj, expEvalPt, algExpD, AlgTopos, algFinLim, specObj, CRingHom.comp] at hb
              rw [evalDual_zero_app, evalDual_zero_app] at hb
              exact hb
            have hBase13 : ∀ b : B.carrier, (p.1.1.1.1.toFun b).1 = (p.1.2.toFun b).1 := fun b => by
              have hb := congrFun (congrArg CRingHom.toFun p.2) b
              dsimp only [tanProj, expEvalPt, algExpD, AlgTopos, algFinLim, specObj, CRingHom.comp] at hb
              rw [evalDual_zero_app, evalDual_zero_app] at hb
              exact hb
            { toFun := fun b =>
                ((p.1.1.1.1.toFun b).1, (p.1.1.1.1.toFun b).2,
                 (p.1.1.1.2.toFun b).2, (p.1.2.toFun b).2)
              map_zero := by
                have hz1 := congrArg dnFst p.1.1.1.1.map_zero
                have hz2 := congrArg dnSnd p.1.1.1.1.map_zero
                have hz3 := congrArg dnSnd p.1.1.1.2.map_zero
                have hz4 := congrArg dnSnd p.1.2.map_zero
                exact Prod.ext hz1 (Prod.ext hz2 (Prod.ext hz3 hz4))
              map_one := by
                have ho1 := congrArg dnFst p.1.1.1.1.map_one
                have ho2 := congrArg dnSnd p.1.1.1.1.map_one
                have ho3 := congrArg dnSnd p.1.1.1.2.map_one
                have ho4 := congrArg dnSnd p.1.2.map_one
                exact Prod.ext ho1 (Prod.ext ho2 (Prod.ext ho3 ho4))
              map_add := fun x y => by
                have ha1 := congrArg dnFst (p.1.1.1.1.map_add x y)
                have ha2 := congrArg dnSnd (p.1.1.1.1.map_add x y)
                have ha3 := congrArg dnSnd (p.1.1.1.2.map_add x y)
                have ha4 := congrArg dnSnd (p.1.2.map_add x y)
                exact Prod.ext ha1 (Prod.ext ha2 (Prod.ext ha3 ha4))
              map_mul := fun x y => by
                have hm1 := congrArg dnFst (p.1.1.1.1.map_mul x y)
                have hm2 := congrArg dnSnd (p.1.1.1.1.map_mul x y)
                have hm3 := congrArg dnSnd (p.1.1.1.2.map_mul x y)
                have hm4 := congrArg dnSnd (p.1.2.map_mul x y)
                dsimp only [dnSnd, dualNumbers] at hm3 hm4
                rw [← hBase12 x, ← hBase12 y] at hm3
                rw [← hBase13 x, ← hBase13 y] at hm4
                exact Prod.ext hm1 (Prod.ext hm2 (Prod.ext hm3 hm4)) }
          naturality := fun _ _ => cringHom_ext fun _ => rfl }
      hom_inv := algNatTrans_ext fun A h => cringHom_ext fun b => by
        have h1' := congrArg dnFst (expPrecomp_j1_spec h b)
        have h2' := congrArg dnSnd (expPrecomp_j1_spec h b)
        have h3' := congrArg dnSnd (expPrecomp_j2_spec h b)
        have h4' := congrArg dnSnd (expPrecomp_j3_spec h b)
        exact Prod.ext h1' (Prod.ext h2' (Prod.ext h3' h4'))
      inv_hom := algNatTrans_ext fun A p => Subtype.ext (Prod.ext
        (Subtype.ext (Prod.ext
          (cringHom_ext fun b => by
            change ((expPrecomp algFinLim (algExpD (specObj B)) (algExpD3 (specObj B)) algInfSite.j1).app A _).toFun b =
              p.1.1.1.1.toFun b
            rw [expPrecomp_j1_spec]; rfl)
          (cringHom_ext fun b => by
            have hBase12 : (p.1.1.1.1.toFun b).1 = (p.1.1.1.2.toFun b).1 := by
              have hb := congrFun (congrArg CRingHom.toFun p.1.1.2) b
              dsimp only [tanProj, expEvalPt, algExpD, AlgTopos, algFinLim, specObj, CRingHom.comp] at hb
              rw [evalDual_zero_app, evalDual_zero_app] at hb
              exact hb
            change ((expPrecomp algFinLim (algExpD (specObj B)) (algExpD3 (specObj B)) algInfSite.j2).app A _).toFun b =
              p.1.1.1.2.toFun b
            rw [expPrecomp_j2_spec]
            exact Prod.ext hBase12 rfl)))
        (cringHom_ext fun b => by
          have hBase13 : (p.1.1.1.1.toFun b).1 = (p.1.2.toFun b).1 := by
            have hb := congrFun (congrArg CRingHom.toFun p.2) b
            dsimp only [tanProj, expEvalPt, algExpD, AlgTopos, algFinLim, specObj, CRingHom.comp] at hb
            rw [evalDual_zero_app, evalDual_zero_app] at hb
            exact hb
          change ((expPrecomp algFinLim (algExpD (specObj B)) (algExpD3 (specObj B)) algInfSite.j3).app A _).toFun b =
            p.1.2.toFun b
          rw [expPrecomp_j3_spec]
          exact Prod.ext hBase13 rfl)) }
  iso3_hom := rfl

private lemma der_map_zero {B A : CRing} {f : CRingHom B A} (d : Derivation B A f) :
    d.toFun B.zero = A.zero := by
  have h1 := d.map_add B.zero B.zero
  rw [B.zero_add] at h1
  have h2 := congrArg (fun z => A.add z (A.neg (d.toFun B.zero))) h1
  rw [A.add_neg, A.add_assoc, A.add_neg, A.add_zero] at h2
  exact h2.symm

private lemma der_map_one {B A : CRing} {f : CRingHom B A} (d : Derivation B A f) :
    d.toFun B.one = A.zero := by
  have h1 := d.leibniz B.one B.one
  rw [B.one_mul, f.map_one, A.one_mul, A.mul_one] at h1
  have h2 := congrArg (fun z => A.add z (A.neg (d.toFun B.one))) h1
  rw [A.add_neg, A.add_assoc, A.add_neg, A.add_zero] at h2
  exact h2.symm

private def specTanToDerIso (B : CRing) :
    Iso (AbCat (SliceCat AlgTopos (specObj B)) (sliceFinLim AlgTopos algFinLim (specObj B)))
      ⟨⟨(specInfLinear B).expD.obj, tanProj algFinLim algInfSite (specObj B) (specInfLinear B).expD⟩,
        infLinearAbStruct algFinLim algInfSite (specObj B) (specInfLinear B)⟩
      (derBundleAb B) where
  hom :=
    { hom :=
        { hom :=
            { app := fun A g =>
                ⟨CRingHom.comp g (evalDual (algInfSite.pt.app A PUnit.unit)),
                  { toFun := fun b => (g.toFun b).2
                    map_add := fun x y => congrArg dnSnd (g.map_add x y)
                    leibniz := fun x y => by
                      have hm := congrArg dnSnd (g.map_mul x y)
                      dsimp only [dnSnd, dualNumbers] at hm
                      change (g.toFun (B.mul x y)).2 =
                        A.add (A.mul ((evalDual (algInfSite.pt.app A PUnit.unit)).toFun (g.toFun x)) (g.toFun y).2)
                          (A.mul (g.toFun x).2 ((evalDual (algInfSite.pt.app A PUnit.unit)).toFun (g.toFun y)))
                      rw [evalDual_zero_app, evalDual_zero_app]
                      exact hm }⟩
              naturality := fun {A A'} φ g => by
                have hf : CRingHom.comp (CRingHom.comp g (dualNumbersMap φ))
                    (evalDual (algInfSite.pt.app A' PUnit.unit)) =
                    CRingHom.comp (CRingHom.comp g (evalDual (algInfSite.pt.app A PUnit.unit))) φ := by
                  apply cringHom_ext; intro b
                  change (evalDual (algInfSite.pt.app A' PUnit.unit)).toFun
                      ((dualNumbersMap φ).toFun (g.toFun b)) =
                    φ.toFun ((evalDual (algInfSite.pt.app A PUnit.unit)).toFun (g.toFun b))
                  rw [evalDual_zero_app, evalDual_zero_app]; rfl
                refine Sigma.ext hf ?_
                have hd : ∀ (h1 h2 : CRingHom B A') (hh : h1 = h2)
                    (d1 : Derivation B A' h1) (d2 : Derivation B A' h2),
                    (∀ b, d1.toFun b = d2.toFun b) → HEq d1 d2 := by
                  intro h1 h2 hh d1 d2 hfun
                  subst hh
                  apply heq_of_eq
                  cases d1; cases d2; congr 1; funext b; exact hfun b
                exact hd _ _ hf _ _ (fun _ => rfl) }
          comm := rfl }
      hom_zero := by
        change SliceHom.mk (C := AlgTopos) _ _ = SliceHom.mk (C := AlgTopos) _ _
        congr 1; apply algNatTrans_ext; intro A f
        have hf : CRingHom.comp (CRingHom.comp f (inclDual A))
            (evalDual (algInfSite.pt.app A PUnit.unit)) = f := by
          apply cringHom_ext; intro b
          change (evalDual (algInfSite.pt.app A PUnit.unit)).toFun (f.toFun b, A.zero) = f.toFun b
          exact evalDual_zero_app (f.toFun b, A.zero)
        refine Sigma.ext hf ?_
        have hd : ∀ (h1 h2 : CRingHom B A) (hh : h1 = h2)
            (d1 : Derivation B A h1) (d2 : Derivation B A h2),
            (∀ b, d1.toFun b = d2.toFun b) → HEq d1 d2 := by
          intro h1 h2 hh d1 d2 hfun
          subst hh; apply heq_of_eq; cases d1; cases d2; congr 1; funext b; exact hfun b
        exact hd _ _ hf _ _ (fun _ => rfl)
      hom_add := by
        change SliceHom.mk (C := AlgTopos) _ _ = SliceHom.mk (C := AlgTopos) _ _
        congr 1; apply algNatTrans_ext; intro A p
        have hf : CRingHom.comp
            ((expPrecomp algFinLim (algExpD (specObj B)) (algExpD2 (specObj B)) algInfSite.diag).app A
              ((specInfLinear B).iso2.inv.app A p))
            (evalDual (algInfSite.pt.app A PUnit.unit)) =
            CRingHom.comp p.1.1 (evalDual (algInfSite.pt.app A PUnit.unit)) := by
          apply cringHom_ext; intro b
          have hd := expPrecomp_diag_spec ((specInfLinear B).iso2.inv.app A p) b
          have he1 := evalDual_zero_app
            (((expPrecomp algFinLim (algExpD (specObj B)) (algExpD2 (specObj B)) algInfSite.diag).app A
              ((specInfLinear B).iso2.inv.app A p)).toFun b)
          have he2 := evalDual_zero_app (p.1.1.toFun b)
          exact he1.trans ((congrArg dnFst hd).trans he2.symm)
        refine Sigma.ext hf ?_
        have hd : ∀ (h1 h2 : CRingHom B A) (hh : h1 = h2)
            (d1 : Derivation B A h1) (d2 : Derivation B A h2),
            (∀ b, d1.toFun b = d2.toFun b) → HEq d1 d2 := by
          intro h1 h2 hh d1 d2 hfun
          subst hh; apply heq_of_eq; cases d1; cases d2; congr 1; funext b; exact hfun b
        refine hd _ _ hf _ _ (fun b => ?_)
        exact congrArg dnSnd (expPrecomp_diag_spec ((specInfLinear B).iso2.inv.app A p) b) }
  inv :=
    { hom :=
        { hom :=
            { app := fun A p =>
                { toFun := fun b => (p.1.toFun b, p.2.toFun b)
                  map_zero := Prod.ext p.1.map_zero (der_map_zero p.2)
                  map_one := Prod.ext p.1.map_one (der_map_one p.2)
                  map_add := fun x y => Prod.ext (p.1.map_add x y) (p.2.map_add x y)
                  map_mul := fun x y => Prod.ext (p.1.map_mul x y) (p.2.leibniz x y) }
              naturality := fun _ _ => cringHom_ext fun _ => rfl }
          comm := algNatTrans_ext fun A p => cringHom_ext fun b => by
            dsimp only [tanProj, expEvalPt, specInfLinear, algExpD, AlgTopos, algFinLim, specObj,
              CRingHom.comp, derBundleProj]
            exact evalDual_zero_app (p.1.toFun b, p.2.toFun b) }
      hom_zero := rfl
      hom_add := by
        change SliceHom.mk (C := AlgTopos) _ _ = SliceHom.mk (C := AlgTopos) _ _
        congr 1; apply algNatTrans_ext; intro A p
        apply cringHom_ext; intro b
        exact (expPrecomp_diag_spec ((specInfLinear B).iso2.inv.app A
          ⟨({ toFun := fun x => (p.1.1.1.toFun x, p.1.1.2.toFun x)
              map_zero := Prod.ext p.1.1.1.map_zero (der_map_zero p.1.1.2)
              map_one := Prod.ext p.1.1.1.map_one (der_map_one p.1.1.2)
              map_add := fun x y => Prod.ext (p.1.1.1.map_add x y) (p.1.1.2.map_add x y)
              map_mul := fun x y => Prod.ext (p.1.1.1.map_mul x y) (p.1.1.2.leibniz x y) },
            { toFun := fun x => (p.1.2.1.toFun x, p.1.2.2.toFun x)
              map_zero := Prod.ext p.1.2.1.map_zero (der_map_zero p.1.2.2)
              map_one := Prod.ext p.1.2.1.map_one (der_map_one p.1.2.2)
              map_add := fun x y => Prod.ext (p.1.2.1.map_add x y) (p.1.2.2.map_add x y)
              map_mul := fun x y => Prod.ext (p.1.2.1.map_mul x y) (p.1.2.2.leibniz x y) }),
            by
              apply cringHom_ext; intro x
              exact (evalDual_zero_app (p.1.1.1.toFun x, p.1.1.2.toFun x)).trans
                ((congrFun (congrArg CRingHom.toFun p.2) x).trans
                  (evalDual_zero_app (p.1.2.1.toFun x, p.1.2.2.toFun x)).symm)⟩) b).symm }
  hom_inv := by
    change AbHom.mk (C := SliceCat AlgTopos (specObj B)) (SliceHom.mk (C := AlgTopos) _ _) _ _ =
      AbHom.mk (C := SliceCat AlgTopos (specObj B)) (SliceHom.mk (C := AlgTopos) _ _) _ _
    congr 1; congr 1; apply algNatTrans_ext; intro A g; apply cringHom_ext; intro b
    dsimp only [AlgTopos, CRingHom.comp]
    exact Prod.ext (evalDual_zero_app (g.toFun b)) rfl
  inv_hom := by
    change AbHom.mk (C := SliceCat AlgTopos (specObj B)) (SliceHom.mk (C := AlgTopos) _ _) _ _ =
      AbHom.mk (C := SliceCat AlgTopos (specObj B)) (SliceHom.mk (C := AlgTopos) _ _) _ _
    congr 1; congr 1; apply algNatTrans_ext; intro A p
    have hf : CRingHom.comp
        ({ toFun := fun b => (p.1.toFun b, p.2.toFun b)
           map_zero := Prod.ext p.1.map_zero (der_map_zero p.2)
           map_one := Prod.ext p.1.map_one (der_map_one p.2)
           map_add := fun x y => Prod.ext (p.1.map_add x y) (p.2.map_add x y)
           map_mul := fun x y => Prod.ext (p.1.map_mul x y) (p.2.leibniz x y) } :
          CRingHom B (dualNumbers A))
        (evalDual (algInfSite.pt.app A PUnit.unit)) = p.1 := by
      apply cringHom_ext; intro b
      exact evalDual_zero_app (p.1.toFun b, p.2.toFun b)
    refine Sigma.ext hf ?_
    have hd : ∀ (h1 h2 : CRingHom B A) (hh : h1 = h2)
        (d1 : Derivation B A h1) (d2 : Derivation B A h2),
        (∀ b, d1.toFun b = d2.toFun b) → HEq d1 d2 := by
      intro h1 h2 hh d1 d2 hfun
      subst hh; apply heq_of_eq; cases d1; cases d2; congr 1; funext b; exact hfun b
    exact hd _ _ hf _ _ (fun _ => rfl)

/-! ### Part 5: Strict Non-Equivalence I — `TX` is a Single Object in `Ab(AlgTopos / X)` -/

private def ringF2 : CRing where
  carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_neg a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

private def termTanAb :
    AbStruct (SliceCat AlgTopos algFinLim.term) (sliceFinLim AlgTopos algFinLim algFinLim.term)
      ⟨(algExpD algFinLim.term).obj, tanProj algFinLim algInfSite algFinLim.term (algExpD algFinLim.term)⟩ where
  zero := { hom := { app := fun _ _ => PUnit.unit, naturality := fun _ _ => rfl }, comm := rfl }
  add := { hom := { app := fun _ _ => PUnit.unit, naturality := fun _ _ => rfl }, comm := rfl }
  neg := { hom := { app := fun _ _ => PUnit.unit, naturality := fun _ _ => rfl }, comm := rfl }
  add_assoc := rfl
  zero_add := rfl
  add_zero := rfl
  add_comm := rfl
  add_neg := rfl

private lemma termTan_not_iso_line :
    ¬ Nonempty (Iso (AbCat (SliceCat AlgTopos algFinLim.term)
      (sliceFinLim AlgTopos algFinLim algFinLim.term))
      ⟨⟨(algExpD algFinLim.term).obj, tanProj algFinLim algInfSite algFinLim.term (algExpD algFinLim.term)⟩,
        termTanAb⟩
      lineAbOverTerm) := by
  rintro ⟨e⟩
  have hInvHom := congrArg (fun k => k.hom.hom.app ringF2) e.inv_hom
  have hF : e.hom.hom.hom.app ringF2 (e.inv.hom.hom.app ringF2 false) = false := congrFun hInvHom false
  have hT : e.hom.hom.hom.app ringF2 (e.inv.hom.hom.app ringF2 true) = true := congrFun hInvHom true
  have hUnit : e.inv.hom.hom.app ringF2 false = e.inv.hom.hom.app ringF2 true := rfl
  rw [hUnit, hT] at hF
  exact Bool.noConfusion hF

private def lineTanAb :
    AbStruct (SliceCat AlgTopos lineObj) (sliceFinLim AlgTopos algFinLim lineObj)
      ⟨(algExpD lineObj).obj, tanProj algFinLim algInfSite lineObj (algExpD lineObj)⟩ where
  zero :=
    { hom :=
        { app := fun A a => (a, A.zero)
          naturality := fun f a => Prod.ext rfl f.map_zero.symm }
      comm := algNatTrans_ext fun A a => by
        dsimp only [tanProj, expEvalPt, algExpD, AlgTopos, algFinLim, lineObj]
        exact evalDual_zero_app (a, A.zero) }
  add :=
    { hom :=
        { app := fun A p => (p.1.1.1, A.add p.1.1.2 p.1.2.2)
          naturality := fun f p => Prod.ext rfl (f.map_add _ _).symm }
      comm := algNatTrans_ext fun A p =>
        (evalDual_zero_app (p.1.1.1, A.add p.1.1.2 p.1.2.2)).trans (evalDual_zero_app p.1.1).symm }
  neg :=
    { hom :=
        { app := fun A p => (p.1, A.neg p.2)
          naturality := fun f p => Prod.ext rfl (cring_hom_neg f p.2).symm }
      comm := algNatTrans_ext fun A p =>
        (evalDual_zero_app (p.1, A.neg p.2)).trans (evalDual_zero_app p).symm }
  add_assoc := by
    change SliceHom.mk (C := AlgTopos) _ _ = SliceHom.mk (C := AlgTopos) _ _
    congr 1; apply algNatTrans_ext; intro A p
    dsimp only [SliceCat, AlgTopos, sliceFinLim, algFinLim, prodMap, prodAssoc]
    exact Prod.ext rfl (A.add_assoc _ _ _)
  zero_add := by
    change SliceHom.mk (C := AlgTopos) _ _ = SliceHom.mk (C := AlgTopos) _ _
    congr 1; apply algNatTrans_ext; intro A p
    dsimp only [SliceCat, AlgTopos, sliceFinLim, algFinLim]
    exact Prod.ext (evalDual_zero_app p) (A.zero_add _)
  add_zero := by
    change SliceHom.mk (C := AlgTopos) _ _ = SliceHom.mk (C := AlgTopos) _ _
    congr 1; apply algNatTrans_ext; intro A p
    dsimp only [SliceCat, AlgTopos, sliceFinLim, algFinLim]
    exact Prod.ext rfl (A.add_zero _)
  add_comm := by
    change SliceHom.mk (C := AlgTopos) _ _ = SliceHom.mk (C := AlgTopos) _ _
    congr 1; apply algNatTrans_ext; intro A p
    dsimp only [SliceCat, AlgTopos, sliceFinLim, algFinLim, prodSwap]
    have hp : p.1.1.1 = p.1.2.1 :=
      (evalDual_zero_app p.1.1).symm.trans (p.2.trans (evalDual_zero_app p.1.2))
    exact Prod.ext hp.symm (A.add_comm _ _)
  add_neg := by
    change SliceHom.mk (C := AlgTopos) _ _ = SliceHom.mk (C := AlgTopos) _ _
    congr 1; apply algNatTrans_ext; intro A p
    dsimp only [SliceCat, AlgTopos, sliceFinLim, algFinLim]
    exact Prod.ext (evalDual_zero_app p).symm (A.add_neg _)

private lemma lineTan_not_iso_zero :
    ¬ Nonempty (Iso (AbCat (SliceCat AlgTopos lineObj)
      (sliceFinLim AlgTopos algFinLim lineObj))
      ⟨⟨(algExpD lineObj).obj, tanProj algFinLim algInfSite lineObj (algExpD lineObj)⟩, lineTanAb⟩
      zeroBundleOverLine) := by
  rintro ⟨e⟩
  have hComm := congrArg (fun k => k.app ringF2) e.hom.hom.comm
  have hFF : e.hom.hom.hom.app ringF2 (false, false) = false := by
    have h := congrFun hComm (false, false)
    exact h
  have hFT : e.hom.hom.hom.app ringF2 (false, true) = false := by
    have h := congrFun hComm (false, true)
    exact h
  have hHomInv := congrArg (fun k => k.hom.hom.app ringF2) e.hom_inv
  have h1 : e.inv.hom.hom.app ringF2 (e.hom.hom.hom.app ringF2 (false, false)) = (false, false) :=
    congrFun hHomInv (false, false)
  have h2 : e.inv.hom.hom.app ringF2 (e.hom.hom.hom.app ringF2 (false, true)) = (false, true) :=
    congrFun hHomInv (false, true)
  rw [hFF] at h1
  rw [hFT] at h2
  have heq : ((false, false) : Bool × Bool) = (false, true) := h1.symm.trans h2
  exact Bool.noConfusion (congrArg Prod.snd heq)

private lemma lineTan_not_iso_rank2 :
    ¬ Nonempty (Iso (AbCat (SliceCat AlgTopos lineObj)
      (sliceFinLim AlgTopos algFinLim lineObj))
      ⟨⟨(algExpD lineObj).obj, tanProj algFinLim algInfSite lineObj (algExpD lineObj)⟩, lineTanAb⟩
      rank2BundleOverLine) := by
  rintro ⟨e⟩
  have hComm := congrArg (fun k => k.app ringF2) e.inv.hom.comm
  have hInvHom := congrArg (fun k => k.hom.hom.app ringF2) e.inv_hom
  let g := e.inv.hom.hom.app ringF2
  let f := e.hom.hom.hom.app ringF2
  let x0 : Bool × (Bool × Bool) := (false, (false, false))
  let x1 : Bool × (Bool × Bool) := (false, (false, true))
  let x2 : Bool × (Bool × Bool) := (false, (true, false))
  have hFst : ∀ x : Bool × (Bool × Bool), x.1 = false → (g x).1 = false := fun x hx =>
    (evalDual_zero_app (g x)).symm.trans ((congrFun hComm x).trans hx)
  have hf0 : (g x0).1 = false := hFst x0 rfl
  have hf1 : (g x1).1 = false := hFst x1 rfl
  have hf2 : (g x2).1 = false := hFst x2 rfl
  have hfg0 : f (g x0) = x0 := congrFun hInvHom x0
  have hfg1 : f (g x1) = x1 := congrFun hInvHom x1
  have hfg2 : f (g x2) = x2 := congrFun hInvHom x2
  cases hs0 : (g x0).2 <;> cases hs1 : (g x1).2 <;> cases hs2 : (g x2).2
  · have heq : g x0 = g x1 := Prod.ext (hf0.trans hf1.symm) (hs0.trans hs1.symm)
    have h01 : x0 = x1 := hfg0.symm.trans ((congrArg f heq).trans hfg1)
    exact Bool.noConfusion (congrArg (fun p => p.2.2) h01)
  · have heq : g x0 = g x1 := Prod.ext (hf0.trans hf1.symm) (hs0.trans hs1.symm)
    have h01 : x0 = x1 := hfg0.symm.trans ((congrArg f heq).trans hfg1)
    exact Bool.noConfusion (congrArg (fun p => p.2.2) h01)
  · have heq : g x0 = g x2 := Prod.ext (hf0.trans hf2.symm) (hs0.trans hs2.symm)
    have h02 : x0 = x2 := hfg0.symm.trans ((congrArg f heq).trans hfg2)
    exact Bool.noConfusion (congrArg (fun p => p.2.1) h02)
  · have heq : g x1 = g x2 := Prod.ext (hf1.trans hf2.symm) (hs1.trans hs2.symm)
    have h12 : x1 = x2 := hfg1.symm.trans ((congrArg f heq).trans hfg2)
    exact Bool.noConfusion (congrArg (fun p => p.2.1) h12)
  · have heq : g x1 = g x2 := Prod.ext (hf1.trans hf2.symm) (hs1.trans hs2.symm)
    have h12 : x1 = x2 := hfg1.symm.trans ((congrArg f heq).trans hfg2)
    exact Bool.noConfusion (congrArg (fun p => p.2.1) h12)
  · have heq : g x0 = g x2 := Prod.ext (hf0.trans hf2.symm) (hs0.trans hs2.symm)
    have h02 : x0 = x2 := hfg0.symm.trans ((congrArg f heq).trans hfg2)
    exact Bool.noConfusion (congrArg (fun p => p.2.1) h02)
  · have heq : g x0 = g x1 := Prod.ext (hf0.trans hf1.symm) (hs0.trans hs1.symm)
    have h01 : x0 = x1 := hfg0.symm.trans ((congrArg f heq).trans hfg1)
    exact Bool.noConfusion (congrArg (fun p => p.2.2) h01)
  · have heq : g x0 = g x1 := Prod.ext (hf0.trans hf1.symm) (hs0.trans hs1.symm)
    have h01 : x0 = x1 := hfg0.symm.trans ((congrArg f heq).trans hfg1)
    exact Bool.noConfusion (congrArg (fun p => p.2.2) h01)

/-! ### Part 6: Strict Non-Equivalence II — `twoLines` Fails Infinitesimal Linearity and Abelian Group Structure -/

private def twoLinesToPair (A : CRing) : twoLines.obj A → A.carrier × A.carrier :=
  Quot.lift (fun p => if p.1 then (A.zero, p.2) else (p.2, A.zero)) (by
    intro a b h
    cases h
    rfl)

private lemma twoLinesToPair_zero_or (A : CRing) (x : twoLines.obj A) :
    (twoLinesToPair A x).1 = A.zero ∨ (twoLinesToPair A x).2 = A.zero := by
  refine @Quot.ind _ _ (fun q => (twoLinesToPair A q).1 = A.zero ∨ (twoLinesToPair A q).2 = A.zero) (fun p => ?_) x
  cases p with
  | mk b a =>
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl

private lemma twoLinesToPair_nat {A B : CRing} (f : CRingHom A B) (x : twoLines.obj A) :
    twoLinesToPair B (twoLines.map f x) =
      (f.toFun (twoLinesToPair A x).1, f.toFun (twoLinesToPair A x).2) := by
  refine @Quot.ind _ _ (fun q => twoLinesToPair B (twoLines.map f q) =
      (f.toFun (twoLinesToPair A q).1, f.toFun (twoLinesToPair A q).2)) (fun p => ?_) x
  cases p with
  | mk b a =>
    cases b
    · exact Prod.ext rfl f.map_zero.symm
    · exact Prod.ext f.map_zero.symm rfl

private def expObjIso {C : Cat} (L : HasFinLim C) {A X : C.Obj}
    (e1 e2 : ExpObj C L A X) : Iso C e1.obj e2.obj where
  hom := e2.curry e1.ev
  inv := e1.curry e2.ev
  hom_inv := by
    have h1 : C.comp (e2.curry e1.ev) (e1.curry e2.ev) = e1.curry e1.ev := by
      apply e1.curry_unique
      calc
        C.comp (prodMap L (C.comp (e2.curry e1.ev) (e1.curry e2.ev)) (C.id A)) e1.ev
          = C.comp (prodMap L (e2.curry e1.ev) (C.id A))
              (C.comp (prodMap L (e1.curry e2.ev) (C.id A)) e1.ev) := by
              rw [← C.comp_assoc, prodMap_comp, C.id_comp]
        _ = C.comp (prodMap L (e2.curry e1.ev) (C.id A)) e2.ev := by rw [e1.ev_curry]
        _ = e1.ev := e2.ev_curry e1.ev
    have h2 : C.id e1.obj = e1.curry e1.ev := by
      apply e1.curry_unique
      rw [prodMap_id, C.id_comp]
    exact h1.trans h2.symm
  inv_hom := by
    have h1 : C.comp (e1.curry e2.ev) (e2.curry e1.ev) = e2.curry e2.ev := by
      apply e2.curry_unique
      calc
        C.comp (prodMap L (C.comp (e1.curry e2.ev) (e2.curry e1.ev)) (C.id A)) e2.ev
          = C.comp (prodMap L (e1.curry e2.ev) (C.id A))
              (C.comp (prodMap L (e2.curry e1.ev) (C.id A)) e2.ev) := by
              rw [← C.comp_assoc, prodMap_comp, C.id_comp]
        _ = C.comp (prodMap L (e1.curry e2.ev) (C.id A)) e1.ev := by rw [e2.ev_curry]
        _ = e2.ev := e1.ev_curry e2.ev
    have h2 : C.id e2.obj = e2.curry e2.ev := by
      apply e2.curry_unique
      rw [prodMap_id, C.id_comp]
    exact h1.trans h2.symm

private lemma expObjIso_precomp {C : Cat} (L : HasFinLim C) {A B X : C.Obj}
    (eA1 eA2 : ExpObj C L A X) (eB1 eB2 : ExpObj C L B X) (α : C.Hom A B) :
    C.comp (expObjIso L eB1 eB2).hom (expPrecomp L eA2 eB2 α) =
    C.comp (expPrecomp L eA1 eB1 α) (expObjIso L eA1 eA2).hom := by
  dsimp only [expObjIso, expPrecomp]
  have h1 : C.comp (eB2.curry eB1.ev) (eA2.curry (C.comp (prodMap L (C.id eB2.obj) α) eB2.ev)) =
      eA2.curry (C.comp (prodMap L (C.id eB1.obj) α) eB1.ev) := by
    apply eA2.curry_unique
    calc
      C.comp (prodMap L (C.comp (eB2.curry eB1.ev)
          (eA2.curry (C.comp (prodMap L (C.id eB2.obj) α) eB2.ev))) (C.id A)) eA2.ev
        = C.comp (prodMap L (eB2.curry eB1.ev) (C.id A))
            (C.comp (prodMap L (eA2.curry (C.comp (prodMap L (C.id eB2.obj) α) eB2.ev)) (C.id A)) eA2.ev) := by
            rw [← C.comp_assoc, prodMap_comp, C.id_comp]
      _ = C.comp (prodMap L (eB2.curry eB1.ev) (C.id A))
            (C.comp (prodMap L (C.id eB2.obj) α) eB2.ev) := by rw [eA2.ev_curry]
      _ = C.comp (prodMap L (C.id eB1.obj) α) (C.comp (prodMap L (eB2.curry eB1.ev) (C.id B)) eB2.ev) := by
            rw [← C.comp_assoc, prodMap_comp, C.comp_id, C.id_comp, ← C.comp_assoc, prodMap_comp,
              C.id_comp, C.comp_id]
      _ = C.comp (prodMap L (C.id eB1.obj) α) eB1.ev := by rw [eB2.ev_curry]
  have h2 : C.comp (eA1.curry (C.comp (prodMap L (C.id eB1.obj) α) eB1.ev)) (eA2.curry eA1.ev) =
      eA2.curry (C.comp (prodMap L (C.id eB1.obj) α) eB1.ev) := by
    apply eA2.curry_unique
    calc
      C.comp (prodMap L (C.comp (eA1.curry (C.comp (prodMap L (C.id eB1.obj) α) eB1.ev))
          (eA2.curry eA1.ev)) (C.id A)) eA2.ev
        = C.comp (prodMap L (eA1.curry (C.comp (prodMap L (C.id eB1.obj) α) eB1.ev)) (C.id A))
            (C.comp (prodMap L (eA2.curry eA1.ev) (C.id A)) eA2.ev) := by
            rw [← C.comp_assoc, prodMap_comp, C.id_comp]
      _ = C.comp (prodMap L (eA1.curry (C.comp (prodMap L (C.id eB1.obj) α) eB1.ev)) (C.id A)) eA1.ev := by
            rw [eA2.ev_curry]
      _ = C.comp (prodMap L (C.id eB1.obj) α) eB1.ev := by rw [eA1.ev_curry]
  exact h1.trans h2.symm

private lemma expObjIso_tanProj {C : Cat} (L : HasFinLim C) (S : InfinitesimalSite C L) {X : C.Obj}
    (e1 e2 : ExpObj C L S.D X) :
    C.comp (expObjIso L e1 e2).hom (tanProj L S X e2) = tanProj L S X e1 := by
  dsimp only [expObjIso, tanProj, expEvalPt]
  rw [← C.comp_assoc]
  have h1L : C.comp (e2.curry e1.ev) (L.pair (C.id e2.obj) (C.comp (L.toTerm e2.obj) S.pt)) =
      L.pair (e2.curry e1.ev) (C.comp (L.toTerm e1.obj) S.pt) := by
    apply L.pair_unique
    · rw [C.comp_assoc, L.pair_fst, C.comp_id]
    · rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc, L.toTerm_unique (C.comp (e2.curry e1.ev) (L.toTerm e2.obj))]
  have h1R : C.comp (L.pair (C.id e1.obj) (C.comp (L.toTerm e1.obj) S.pt))
      (prodMap L (e2.curry e1.ev) (C.id S.D)) =
      L.pair (e2.curry e1.ev) (C.comp (L.toTerm e1.obj) S.pt) := by
    apply L.pair_unique
    · dsimp only [prodMap]; rw [C.comp_assoc, L.pair_fst, ← C.comp_assoc, L.pair_fst, C.id_comp]
    · dsimp only [prodMap]; rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc, L.pair_snd, C.comp_id]
  rw [h1L, ← h1R, C.comp_assoc, e2.ev_curry]

private lemma twoLines_not_infLinear :
    ¬ Nonempty (InfLinear AlgTopos algFinLim algInfSite twoLines) := by
  rintro ⟨IL⟩
  let eD := algExpD twoLines
  let eD2 := algExpD2 twoLines
  let φD := expObjIso algFinLim IL.expD eD
  let φD2 := expObjIso algFinLim IL.expD2 eD2
  -- Construct (v, w) ∈ (algTan twoLines ×_{twoLines} algTan twoLines)(ringF2)
  let v : twoLines.obj (dualNumbers ringF2) :=
    Quot.mk (TwoLinesRel (dualNumbers ringF2)) (false, (false, true))
  let w : twoLines.obj (dualNumbers ringF2) :=
    Quot.mk (TwoLinesRel (dualNumbers ringF2)) (true, (false, true))
  have hProjVW : (tanProj algFinLim algInfSite twoLines eD).app ringF2 v =
      (tanProj algFinLim algInfSite twoLines eD).app ringF2 w := by
    exact Quot.sound TwoLinesRel.origin
  let vw : (algFinLim.pb (tanProj algFinLim algInfSite twoLines eD)
      (tanProj algFinLim algInfSite twoLines eD)).obj ringF2 := ⟨(v, w), hProjVW⟩
  -- Pull back (v, w) along φD.inv into IL's pullback, then along IL.iso2.inv, then push forward via φD2.hom
  have hProjInv : (tanProj algFinLim algInfSite twoLines IL.expD).app ringF2 (φD.inv.app ringF2 v) =
      (tanProj algFinLim algInfSite twoLines IL.expD).app ringF2 (φD.inv.app ringF2 w) := by
    have hcomm := expObjIso_tanProj algFinLim algInfSite eD IL.expD
    have hv := congrFun (congrFun (congrArg AlgNatTrans.app hcomm) ringF2) v
    have hw := congrFun (congrFun (congrArg AlgNatTrans.app hcomm) ringF2) w
    exact hv.trans (hProjVW.trans hw.symm)
  let vwIL : (algFinLim.pb (tanProj algFinLim algInfSite twoLines IL.expD)
      (tanProj algFinLim algInfSite twoLines IL.expD)).obj ringF2 :=
    ⟨(φD.inv.app ringF2 v, φD.inv.app ringF2 w), hProjInv⟩
  let zIL : IL.expD2.obj.obj ringF2 := IL.iso2.inv.app ringF2 vwIL
  let z : twoLines.obj (dual2 ringF2) := φD2.hom.app ringF2 zIL
  -- Show expPrecomp i1 z = v and expPrecomp i2 z = w
  have hz1 : (expPrecomp algFinLim eD eD2 algInfSite.i1).app ringF2 z = v := by
    have hPre := congrFun (congrFun (congrArg AlgNatTrans.app
      (expObjIso_precomp algFinLim IL.expD eD IL.expD2 eD2 algInfSite.i1)) ringF2) zIL
    have hIso := congrFun (congrFun (congrArg AlgNatTrans.app IL.iso2.inv_hom) ringF2) vwIL
    have hIso1 := congrArg (fun p => p.1.1) hIso
    rw [IL.iso2_hom] at hIso1
    have hFst : (expPrecomp algFinLim IL.expD IL.expD2 algInfSite.i1).app ringF2 zIL = φD.inv.app ringF2 v := hIso1
    have hInv := congrFun (congrFun (congrArg AlgNatTrans.app φD.inv_hom) ringF2) v
    exact hPre.trans ((congrArg (φD.hom.app ringF2) hFst).trans hInv)
  have hz2 : (expPrecomp algFinLim eD eD2 algInfSite.i2).app ringF2 z = w := by
    have hPre := congrFun (congrFun (congrArg AlgNatTrans.app
      (expObjIso_precomp algFinLim IL.expD eD IL.expD2 eD2 algInfSite.i2)) ringF2) zIL
    have hIso := congrFun (congrFun (congrArg AlgNatTrans.app IL.iso2.inv_hom) ringF2) vwIL
    have hIso2 := congrArg (fun p => p.1.2) hIso
    rw [IL.iso2_hom] at hIso2
    have hSnd : (expPrecomp algFinLim IL.expD IL.expD2 algInfSite.i2).app ringF2 zIL = φD.inv.app ringF2 w := hIso2
    have hInv := congrFun (congrFun (congrArg AlgNatTrans.app φD.inv_hom) ringF2) w
    exact hPre.trans ((congrArg (φD.hom.app ringF2) hSnd).trans hInv)
  -- Apply twoLinesToPair to z
  let u := twoLinesToPair (dual2 ringF2) z
  have hu := twoLinesToPair_zero_or (dual2 ringF2) z
  -- Compute twoLinesToPair on expPrecomp i1 z and expPrecomp i2 z via naturality
  let proj1 : CRingHom (dual2 ringF2) (dualNumbers ringF2) :=
    CRingHom.comp (dual2Map (inclDual ringF2)) (evalDual2 (algInfSite.i1.app (dualNumbers ringF2) (epsDual ringF2)))
  let proj2 : CRingHom (dual2 ringF2) (dualNumbers ringF2) :=
    CRingHom.comp (dual2Map (inclDual ringF2)) (evalDual2 (algInfSite.i2.app (dualNumbers ringF2) (epsDual ringF2)))
  have hNat1 : twoLinesToPair (dualNumbers ringF2) v = (proj1.toFun u.1, proj1.toFun u.2) := by
    have h := twoLinesToPair_nat proj1 z
    have hz1' : twoLines.map proj1 z = v := by
      rw [← hz1]
      dsimp only [expPrecomp, eD, eD2, algExpD, algExpD2, AlgTopos, algFinLim, prodMap, algTan2, proj1]
      rw [← twoLines.map_comp]
    rw [hz1'] at h
    exact h
  have hNat2 : twoLinesToPair (dualNumbers ringF2) w = (proj2.toFun u.1, proj2.toFun u.2) := by
    have h := twoLinesToPair_nat proj2 z
    have hz2' : twoLines.map proj2 z = w := by
      rw [← hz2]
      dsimp only [expPrecomp, eD, eD2, algExpD, algExpD2, AlgTopos, algFinLim, prodMap, algTan2, proj2]
      rw [← twoLines.map_comp]
    rw [hz2'] at h
    exact h
  cases hu with
  | inl hu1 =>
    have h1 := congrArg Prod.fst hNat1
    dsimp only [v, twoLinesToPair] at h1
    rw [hu1, proj1.map_zero] at h1
    exact Bool.noConfusion (congrArg Prod.snd h1)
  | inr hu2 =>
    have h2 := congrArg Prod.snd hNat2
    dsimp only [w, twoLinesToPair] at h2
    rw [hu2, proj2.map_zero] at h2
    exact Bool.noConfusion (congrArg Prod.snd h2)

private def ringF2Prod : CRing where
  carrier := Bool × Bool
  zero := (false, false)
  one := (true, true)
  add x y := (xor x.1 y.1, xor x.2 y.2)
  neg x := x
  mul x y := (and x.1 y.1, and x.2 y.2)
  add_assoc a b c := Prod.ext (ringF2.add_assoc a.1 b.1 c.1) (ringF2.add_assoc a.2 b.2 c.2)
  zero_add a := Prod.ext (ringF2.zero_add a.1) (ringF2.zero_add a.2)
  add_zero a := Prod.ext (ringF2.add_zero a.1) (ringF2.add_zero a.2)
  add_comm a b := Prod.ext (ringF2.add_comm a.1 b.1) (ringF2.add_comm a.2 b.2)
  add_neg a := Prod.ext (ringF2.add_neg a.1) (ringF2.add_neg a.2)
  mul_assoc a b c := Prod.ext (ringF2.mul_assoc a.1 b.1 c.1) (ringF2.mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (ringF2.one_mul a.1) (ringF2.one_mul a.2)
  mul_one a := Prod.ext (ringF2.mul_one a.1) (ringF2.mul_one a.2)
  mul_comm a b := Prod.ext (ringF2.mul_comm a.1 b.1) (ringF2.mul_comm a.2 b.2)
  left_distrib a b c := Prod.ext (ringF2.left_distrib a.1 b.1 c.1) (ringF2.left_distrib a.2 b.2 c.2)

private def pr1F2 : CRingHom ringF2Prod ringF2 where
  toFun p := p.1
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

private def pr2F2 : CRingHom ringF2Prod ringF2 where
  toFun p := p.2
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

private lemma twoLines_no_abStruct
    (A : AbStruct (SliceCat AlgTopos twoLines) (sliceFinLim AlgTopos algFinLim twoLines)
      ⟨(algExpD twoLines).obj, tanProj algFinLim algInfSite twoLines (algExpD twoLines)⟩) :
    A.zero.hom ≠ tanZero algFinLim algInfSite twoLines (algExpD twoLines) := by
  intro hZero
  let v' : twoLines.obj (dualNumbers ringF2Prod) :=
    Quot.mk (TwoLinesRel (dualNumbers ringF2Prod)) (false, ((false, false), (true, false)))
  let w' : twoLines.obj (dualNumbers ringF2Prod) :=
    Quot.mk (TwoLinesRel (dualNumbers ringF2Prod)) (true, ((false, false), (false, true)))
  have hProjVW : (tanProj algFinLim algInfSite twoLines (algExpD twoLines)).app ringF2Prod v' =
      (tanProj algFinLim algInfSite twoLines (algExpD twoLines)).app ringF2Prod w' :=
    Quot.sound TwoLinesRel.origin
  let p : (algFinLim.pb (tanProj algFinLim algInfSite twoLines (algExpD twoLines))
      (tanProj algFinLim algInfSite twoLines (algExpD twoLines))).obj ringF2Prod := ⟨(v', w'), hProjVW⟩
  let s : twoLines.obj (dualNumbers ringF2Prod) := A.add.hom.app ringF2Prod p
  -- Project along pr1F2: w' maps to zero section, so s maps to pr1*(v') by add_zero
  let v1 : twoLines.obj (dualNumbers ringF2) :=
    Quot.mk (TwoLinesRel (dualNumbers ringF2)) (false, (false, true))
  let w2 : twoLines.obj (dualNumbers ringF2) :=
    Quot.mk (TwoLinesRel (dualNumbers ringF2)) (true, (false, true))
  have hs1 : twoLines.map (dualNumbersMap pr1F2) s = v1 := by
    have hNat := A.add.hom.naturality pr1F2 p
    have hAZ := congrFun (congrFun (congrArg (fun k => k.hom.app) A.add_zero) ringF2) v1
    have hW1 : twoLines.map (dualNumbersMap pr1F2) w' =
        A.zero.hom.app ringF2 ((tanProj algFinLim algInfSite twoLines (algExpD twoLines)).app ringF2 v1) := by
      rw [hZero]
      exact (Quot.sound TwoLinesRel.origin).symm
    have hP1 : (algFinLim.pb (tanProj algFinLim algInfSite twoLines (algExpD twoLines))
        (tanProj algFinLim algInfSite twoLines (algExpD twoLines))).map pr1F2 p =
        ⟨(v1, A.zero.hom.app ringF2
          ((tanProj algFinLim algInfSite twoLines (algExpD twoLines)).app ringF2 v1)),
          by
            have hc := congrFun (congrFun (congrArg AlgNatTrans.app A.zero.comm) ringF2)
              ((tanProj algFinLim algInfSite twoLines (algExpD twoLines)).app ringF2 v1)
            exact hc.symm⟩ := by
      apply Subtype.ext
      exact Prod.ext rfl hW1
    exact hNat.symm.trans ((congrArg (A.add.hom.app ringF2) hP1).trans hAZ)
  have hs2 : twoLines.map (dualNumbersMap pr2F2) s = w2 := by
    have hNat := A.add.hom.naturality pr2F2 p
    have hZA := congrFun (congrFun (congrArg (fun k => k.hom.app) A.zero_add) ringF2) w2
    have hV2 : twoLines.map (dualNumbersMap pr2F2) v' =
        A.zero.hom.app ringF2 ((tanProj algFinLim algInfSite twoLines (algExpD twoLines)).app ringF2 w2) := by
      rw [hZero]
      exact Quot.sound TwoLinesRel.origin
    have hP2 : (algFinLim.pb (tanProj algFinLim algInfSite twoLines (algExpD twoLines))
        (tanProj algFinLim algInfSite twoLines (algExpD twoLines))).map pr2F2 p =
        ⟨(A.zero.hom.app ringF2
            ((tanProj algFinLim algInfSite twoLines (algExpD twoLines)).app ringF2 w2), w2),
          by
            have hc := congrFun (congrFun (congrArg AlgNatTrans.app A.zero.comm) ringF2)
              ((tanProj algFinLim algInfSite twoLines (algExpD twoLines)).app ringF2 w2)
            exact hc⟩ := by
      apply Subtype.ext
      exact Prod.ext hV2 rfl
    exact hNat.symm.trans ((congrArg (A.add.hom.app ringF2) hP2).trans hZA)
  let u := twoLinesToPair (dualNumbers ringF2Prod) s
  have hu := twoLinesToPair_zero_or (dualNumbers ringF2Prod) s
  have hNat1 : twoLinesToPair (dualNumbers ringF2) v1 =
      ((dualNumbersMap pr1F2).toFun u.1, (dualNumbersMap pr1F2).toFun u.2) := by
    have h := twoLinesToPair_nat (dualNumbersMap pr1F2) s
    rw [hs1] at h
    exact h
  have hNat2 : twoLinesToPair (dualNumbers ringF2) w2 =
      ((dualNumbersMap pr2F2).toFun u.1, (dualNumbersMap pr2F2).toFun u.2) := by
    have h := twoLinesToPair_nat (dualNumbersMap pr2F2) s
    rw [hs2] at h
    exact h
  cases hu with
  | inl hu1 =>
    have h1 := congrArg Prod.fst hNat1
    dsimp only [v1, twoLinesToPair] at h1
    rw [hu1, (dualNumbersMap pr1F2).map_zero] at h1
    exact Bool.noConfusion (congrArg Prod.snd h1)
  | inr hu2 =>
    have h2 := congrArg Prod.snd hNat2
    dsimp only [w2, twoLinesToPair] at h2
    rw [hu2, (dualNumbersMap pr2F2).map_zero] at h2
    exact Bool.noConfusion (congrArg Prod.snd h2)

/-! ### Main Theorem Assembly -/

private theorem main_proof : type_of% @OMA.S_mo_186978.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Slice–Tangent Equivalences
    intro C L X
    exact ⟨fun u => ⟨sliceSliceIso C X u⟩,
      ⟨abDoubleSliceIso C L X (idSliceObj C X)⟩,
      ⟨tangentSliceOverIso C L X⟩⟩
  · -- (2) Abstract Infinitesimal Linearity ⇒ Abelian Group Structure & Functoriality
    intro C L S
    refine ⟨fun X IL => infLinearAbStruct L S X IL, ?_, ?_⟩
    · intro X IL
      exact ⟨rfl, rfl⟩
    · intro Y X ILY ILX f
      exact ⟨infLinearTanHom L S ILY ILX f, rfl, rfl⟩
  · -- (3)–(6) Standard SDG Model AlgTopos
    refine ⟨algInfSite, algExpD, rfl, rfl, rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · -- Kock–Lawvere IsIso for R × R → TR
      exact ⟨{ app := fun _ p => p, naturality := fun _ _ => rfl }, rfl, rfl⟩
    · -- (4) Affine Schemes Spec(B)
      intro B
      exact ⟨specInfLinear B, rfl,
        infLinearAbStruct algFinLim algInfSite (specObj B) (specInfLinear B),
        rfl, rfl, ⟨specTanToDerIso B⟩⟩
    · -- (5a) T(1) ≠ R in Ab(AlgTopos / 1)
      exact ⟨termTanAb, termTan_not_iso_line⟩
    · -- (5b) TR ≠ 0 and TR ≠ R^2 in Ab(AlgTopos / R)
      exact ⟨lineTanAb, lineTan_not_iso_zero, lineTan_not_iso_rank2⟩
    · -- (6) twoLines fails InfLinear and admits no AbStruct with zero = tanZero
      exact ⟨twoLines_not_infLinear, twoLines_no_abStruct⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_186978.main :=
  OMA.main_proof
