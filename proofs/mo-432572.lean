import OMAStatements.S_mo_432572

open OMA.S_mo_432572

namespace OMA.P_mo_432572

theorem sh_ext {C : Cat} {B : C.Obj} {X Y : SliceObj C B} {f g : SliceHom X Y}
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

section gen
variable (C : LexCat)

theorem pp1 {W X Y : C.toCat.Obj} (p : C.toCat.Hom W X) (q : C.toCat.Hom W Y) :
    C.toCat.comp (prodPair C p q) (prodProj1 C X Y) = p := C.pbLift_proj1 _ _ _ _ _

theorem pp2 {W X Y : C.toCat.Obj} (p : C.toCat.Hom W X) (q : C.toCat.Hom W Y) :
    C.toCat.comp (prodPair C p q) (prodProj2 C X Y) = q := C.pbLift_proj2 _ _ _ _ _

theorem pp1' {W X Y V : C.toCat.Obj} (p : C.toCat.Hom W X) (q : C.toCat.Hom W Y)
    (r : C.toCat.Hom X V) :
    C.toCat.comp (prodPair C p q) (C.toCat.comp (prodProj1 C X Y) r) = C.toCat.comp p r := by
  rw [← C.toCat.comp_assoc, pp1]

theorem pp2' {W X Y V : C.toCat.Obj} (p : C.toCat.Hom W X) (q : C.toCat.Hom W Y)
    (r : C.toCat.Hom Y V) :
    C.toCat.comp (prodPair C p q) (C.toCat.comp (prodProj2 C X Y) r) = C.toCat.comp q r := by
  rw [← C.toCat.comp_assoc, pp2]

theorem pext {W X Y : C.toCat.Obj} (u v : C.toCat.Hom W (binProd C X Y))
    (h1 : C.toCat.comp u (prodProj1 C X Y) = C.toCat.comp v (prodProj1 C X Y))
    (h2 : C.toCat.comp u (prodProj2 C X Y) = C.toCat.comp v (prodProj2 C X Y)) : u = v :=
  C.pbLift_unique _ _ u v h1 h2

theorem pcomp {V W X Y : C.toCat.Obj} (h : C.toCat.Hom V W) (p : C.toCat.Hom W X)
    (q : C.toCat.Hom W Y) :
    C.toCat.comp h (prodPair C p q) = prodPair C (C.toCat.comp h p) (C.toCat.comp h q) :=
  pext C _ _ (by rw [C.toCat.comp_assoc, pp1, pp1]) (by rw [C.toCat.comp_assoc, pp2, pp2])

theorem pcomp' {T V W X Y : C.toCat.Obj} (h : C.toCat.Hom T V) (p : C.toCat.Hom V W)
    (q : C.toCat.Hom V X) (r : C.toCat.Hom (binProd C W X) Y) :
    C.toCat.comp h (C.toCat.comp (prodPair C p q) r) =
      C.toCat.comp (prodPair C (C.toCat.comp h p) (C.toCat.comp h q)) r := by
  rw [← C.toCat.comp_assoc, pcomp]

end gen

/-- A functor that preserves the terminal object and binary products. -/
structure PP (C D : LexCat) : Type where
  obj : C.toCat.Obj → D.toCat.Obj
  map : {A B : C.toCat.Obj} → C.toCat.Hom A B → D.toCat.Hom (obj A) (obj B)
  map_id : ∀ A, map (C.toCat.id A) = D.toCat.id (obj A)
  map_comp : ∀ {A B E : C.toCat.Obj} (f : C.toCat.Hom A B) (g : C.toCat.Hom B E),
    map (C.toCat.comp f g) = D.toCat.comp (map f) (map g)
  tm : D.toCat.Hom D.term (obj C.term)
  tm_unique : ∀ {W : D.toCat.Obj} (u v : D.toCat.Hom W (obj C.term)), u = v
  cmp : (X Y : C.toCat.Obj) → D.toCat.Hom (binProd D (obj X) (obj Y)) (obj (binProd C X Y))
  cmp_p1 : ∀ X Y, D.toCat.comp (cmp X Y) (map (prodProj1 C X Y)) = prodProj1 D (obj X) (obj Y)
  cmp_p2 : ∀ X Y, D.toCat.comp (cmp X Y) (map (prodProj2 C X Y)) = prodProj2 D (obj X) (obj Y)
  mono : ∀ {X Y W} (u v : D.toCat.Hom W (obj (binProd C X Y))),
    D.toCat.comp u (map (prodProj1 C X Y)) = D.toCat.comp v (map (prodProj1 C X Y)) →
    D.toCat.comp u (map (prodProj2 C X Y)) = D.toCat.comp v (map (prodProj2 C X Y)) → u = v

namespace PP
variable {C D : LexCat} (Φ : PP C D)

theorem map_pair {W X Y : C.toCat.Obj} (a : C.toCat.Hom W X) (b : C.toCat.Hom W Y) :
    Φ.map (prodPair C a b) = D.toCat.comp (prodPair D (Φ.map a) (Φ.map b)) (Φ.cmp X Y) :=
  Φ.mono _ _ (by rw [← Φ.map_comp, pp1, D.toCat.comp_assoc, Φ.cmp_p1, pp1])
    (by rw [← Φ.map_comp, pp2, D.toCat.comp_assoc, Φ.cmp_p2, pp2])

theorem cmp_p1' {X Y : C.toCat.Obj} {V : D.toCat.Obj} (r : D.toCat.Hom (Φ.obj X) V) :
    D.toCat.comp (Φ.cmp X Y) (D.toCat.comp (Φ.map (prodProj1 C X Y)) r) =
      D.toCat.comp (prodProj1 D (Φ.obj X) (Φ.obj Y)) r := by
  rw [← D.toCat.comp_assoc, Φ.cmp_p1]

theorem cmp_p2' {X Y : C.toCat.Obj} {V : D.toCat.Obj} (r : D.toCat.Hom (Φ.obj Y) V) :
    D.toCat.comp (Φ.cmp X Y) (D.toCat.comp (Φ.map (prodProj2 C X Y)) r) =
      D.toCat.comp (prodProj2 D (Φ.obj X) (Φ.obj Y)) r := by
  rw [← D.toCat.comp_assoc, Φ.cmp_p2]

theorem tt' (c : C.toCat.Obj) {V : D.toCat.Obj} (r : D.toCat.Hom (Φ.obj C.term) V) :
    D.toCat.comp (D.toTerm (Φ.obj c)) (D.toCat.comp Φ.tm r) =
      D.toCat.comp (Φ.map (C.toTerm c)) r := by
  rw [← D.toCat.comp_assoc, Φ.tm_unique (D.toCat.comp (D.toTerm (Φ.obj c)) Φ.tm) (Φ.map (C.toTerm c))]

abbrev ag (E : AbGroupObj C) : AbGroupObj D where
  carrier := Φ.obj E.carrier
  zero := D.toCat.comp Φ.tm (Φ.map E.zero)
  add := D.toCat.comp (Φ.cmp E.carrier E.carrier) (Φ.map E.add)
  inv := Φ.map E.inv
  add_assoc := by
    have h := congrArg (fun k => D.toCat.comp (D.toCat.comp (prodPair D
      (D.toCat.comp (prodProj1 D (binProd D (Φ.obj E.carrier) (Φ.obj E.carrier)) (Φ.obj E.carrier))
        (Φ.cmp E.carrier E.carrier))
      (prodProj2 D (binProd D (Φ.obj E.carrier) (Φ.obj E.carrier)) (Φ.obj E.carrier)))
      (Φ.cmp (binProd C E.carrier E.carrier) E.carrier)) (Φ.map k)) E.add_assoc
    simp only [Φ.map_comp, Φ.map_pair, D.toCat.comp_assoc, pcomp', pcomp, pp1, pp2, pp1', pp2',
      Φ.cmp_p1, Φ.cmp_p2, Φ.cmp_p1', Φ.cmp_p2'] at h ⊢
    exact h
  add_zero_left := by
    have h := congrArg Φ.map E.add_zero_left
    simp only [Φ.map_comp, Φ.map_pair, Φ.map_id, D.toCat.comp_assoc, pcomp', pcomp, pp1, pp2,
      pp1', pp2', Φ.cmp_p1, Φ.cmp_p2, Φ.cmp_p1', Φ.cmp_p2', Φ.tt'] at h ⊢
    exact h
  add_zero_right := by
    have h := congrArg Φ.map E.add_zero_right
    simp only [Φ.map_comp, Φ.map_pair, Φ.map_id, D.toCat.comp_assoc, pcomp', pcomp, pp1, pp2,
      pp1', pp2', Φ.cmp_p1, Φ.cmp_p2, Φ.cmp_p1', Φ.cmp_p2', Φ.tt'] at h ⊢
    exact h
  add_inv_left := by
    have h := congrArg Φ.map E.add_inv_left
    simp only [Φ.map_comp, Φ.map_pair, Φ.map_id, D.toCat.comp_assoc, pcomp', pcomp, pp1, pp2,
      pp1', pp2', Φ.cmp_p1, Φ.cmp_p2, Φ.cmp_p1', Φ.cmp_p2', Φ.tt'] at h ⊢
    exact h
  add_comm := by
    have h := congrArg (fun k => D.toCat.comp (Φ.cmp E.carrier E.carrier) (Φ.map k)) E.add_comm
    simp only [Φ.map_comp, Φ.map_pair, D.toCat.comp_assoc, pcomp', pcomp, pp1, pp2, pp1', pp2',
      Φ.cmp_p1, Φ.cmp_p2, Φ.cmp_p1', Φ.cmp_p2'] at h ⊢
    exact h

def hm {G H : AbGroupObj C} (f : AbGroupHom G H) : AbGroupHom (Φ.ag G) (Φ.ag H) where
  hom := Φ.map f.hom
  map_zero := by
    show D.toCat.comp (D.toCat.comp Φ.tm (Φ.map G.zero)) (Φ.map f.hom) =
      D.toCat.comp Φ.tm (Φ.map H.zero)
    rw [D.toCat.comp_assoc, ← Φ.map_comp, f.map_zero]
  map_add := by
    have h := congrArg (fun k => D.toCat.comp (Φ.cmp G.carrier G.carrier) (Φ.map k)) f.map_add
    simp only [prodMap, Φ.map_comp, Φ.map_pair, D.toCat.comp_assoc, pcomp', pcomp, pp1, pp2,
      pp1', pp2', Φ.cmp_p1, Φ.cmp_p2, Φ.cmp_p1', Φ.cmp_p2'] at h ⊢
    exact h
  map_inv := by
    show D.toCat.comp (Φ.map G.inv) (Φ.map f.hom) = D.toCat.comp (Φ.map f.hom) (Φ.map H.inv)
    rw [← Φ.map_comp, ← Φ.map_comp, f.map_inv]

def hi {G H : AbGroupObj C} (I : AbGroupIso G H) : AbGroupIso (Φ.ag G) (Φ.ag H) where
  toHom := Φ.hm I.toHom
  invHom := Φ.hm I.invHom
  left_inv := by
    show D.toCat.comp (Φ.map I.toHom.hom) (Φ.map I.invHom.hom) = D.toCat.id _
    rw [← Φ.map_comp, I.left_inv, Φ.map_id]
  right_inv := by
    show D.toCat.comp (Φ.map I.invHom.hom) (Φ.map I.toHom.hom) = D.toCat.id _
    rw [← Φ.map_comp, I.right_inv, Φ.map_id]

def zi : AbGroupIso (Φ.ag (ZeroAbGroup C)) (ZeroAbGroup D) where
  toHom := { hom := D.toTerm _, map_zero := D.toTerm_unique _ _,
             map_add := D.toTerm_unique _ _, map_inv := D.toTerm_unique _ _ }
  invHom := { hom := Φ.tm, map_zero := Φ.tm_unique _ _,
              map_add := Φ.tm_unique _ _, map_inv := Φ.tm_unique _ _ }
  left_inv := Φ.tm_unique _ _
  right_inv := D.toTerm_unique _ _

end PP

/-! Pushforward along a lex functor, on slices. -/
section secA
variable {C D : LexCat} (F : LexFunctor C D) (B : C.toCat.Obj)

abbrev aObj (X : (sliceLexCat C B).toCat.Obj) : (sliceLexCat D (F.obj B)).toCat.Obj :=
  SliceObj.mk (F.obj X.dom) (F.map X.proj)

def aMap {X Y : (sliceLexCat C B).toCat.Obj} (h : (sliceLexCat C B).toCat.Hom X Y) :
    (sliceLexCat D (F.obj B)).toCat.Hom (aObj F B X) (aObj F B Y) :=
  SliceHom.mk (F.map h.hom) (by
    show D.toCat.comp (F.map h.hom) (F.map Y.proj) = F.map X.proj
    rw [← F.map_comp, h.comm])

theorem pa_tmu {W : SliceObj D.toCat (F.obj B)}
    (u v : SliceHom W (SliceObj.mk (F.obj B) (F.map (C.toCat.id B)))) : u.hom = v.hom := by
  have hu : D.toCat.comp u.hom (F.map (C.toCat.id B)) = W.proj := u.comm
  have hv : D.toCat.comp v.hom (F.map (C.toCat.id B)) = W.proj := v.comm
  have e : ∀ k : D.toCat.Hom W.dom (F.obj B), D.toCat.comp k (F.map (C.toCat.id B)) = k :=
    fun k => by rw [F.map_id, D.toCat.id_right]
  exact ((e _).symm.trans hu).trans ((e _).symm.trans hv).symm

theorem pa_cc (X Y : SliceObj C.toCat B) :
    D.toCat.comp (F.presPbLift X.proj Y.proj (D.pbProj1 (F.map X.proj) (F.map Y.proj))
      (D.pbProj2 (F.map X.proj) (F.map Y.proj)) (D.pbComm _ _))
      (F.map (C.toCat.comp (C.pbProj1 X.proj Y.proj) X.proj)) =
    D.toCat.comp (D.pbProj1 (F.map X.proj) (F.map Y.proj)) (F.map X.proj) := by
  rw [F.map_comp, ← D.toCat.comp_assoc, F.presPbLift_proj1]

def PA : PP (sliceLexCat C B) (sliceLexCat D (F.obj B)) where
  obj := aObj F B
  map := aMap F B
  map_id X := sh_ext (F.map_id X.dom)
  map_comp f g := sh_ext (F.map_comp f.hom g.hom)
  tm := SliceHom.mk (D.toCat.id (F.obj B)) (by
    show D.toCat.comp (D.toCat.id (F.obj B)) (F.map (C.toCat.id B)) = D.toCat.id (F.obj B)
    rw [D.toCat.id_left, F.map_id])
  tm_unique u v := sh_ext (pa_tmu F B u v)
  cmp X Y := SliceHom.mk (F.presPbLift X.proj Y.proj (D.pbProj1 (F.map X.proj) (F.map Y.proj))
      (D.pbProj2 (F.map X.proj) (F.map Y.proj)) (D.pbComm _ _)) (pa_cc F B X Y)
  cmp_p1 X Y := sh_ext (F.presPbLift_proj1 X.proj Y.proj _ _ _)
  cmp_p2 X Y := sh_ext (F.presPbLift_proj2 X.proj Y.proj _ _ _)
  mono u v h1 h2 := sh_ext (F.presPbLift_unique _ _ u.hom v.hom
    (congrArg SliceHom.hom h1) (congrArg SliceHom.hom h2))

end secA

/-! Base change along `f : A → B`. -/
section secB
variable (C : LexCat) {A B : C.toCat.Obj} (f : C.toCat.Hom A B)

abbrev bObj (X : (sliceLexCat C B).toCat.Obj) : (sliceLexCat C A).toCat.Obj :=
  SliceObj.mk (C.pb X.proj f) (C.pbProj2 X.proj f)

theorem bsq {X Y : SliceObj C.toCat B} (h : SliceHom X Y) :
    C.toCat.comp (C.toCat.comp (C.pbProj1 X.proj f) h.hom) Y.proj =
      C.toCat.comp (C.pbProj2 X.proj f) f := by
  rw [C.toCat.comp_assoc, h.comm, C.pbComm]

def bMapH {X Y : SliceObj C.toCat B} (h : SliceHom X Y) :
    C.toCat.Hom (C.pb X.proj f) (C.pb Y.proj f) :=
  C.pbLift Y.proj f (C.toCat.comp (C.pbProj1 X.proj f) h.hom) (C.pbProj2 X.proj f) (bsq C f h)

theorem bMapH_p1 {X Y : SliceObj C.toCat B} (h : SliceHom X Y) :
    C.toCat.comp (bMapH C f h) (C.pbProj1 Y.proj f) = C.toCat.comp (C.pbProj1 X.proj f) h.hom :=
  C.pbLift_proj1 _ _ _ _ _

theorem bMapH_p2 {X Y : SliceObj C.toCat B} (h : SliceHom X Y) :
    C.toCat.comp (bMapH C f h) (C.pbProj2 Y.proj f) = C.pbProj2 X.proj f :=
  C.pbLift_proj2 _ _ _ _ _

def bMap {X Y : (sliceLexCat C B).toCat.Obj} (h : (sliceLexCat C B).toCat.Hom X Y) :
    (sliceLexCat C A).toCat.Hom (bObj C f X) (bObj C f Y) :=
  SliceHom.mk (bMapH C f h) (bMapH_p2 C f h)

theorem bMap_id_h (X : SliceObj C.toCat B) :
    bMapH C f (SliceHom.mk (C.toCat.id X.dom) (C.toCat.id_left X.proj) : SliceHom X X) =
      C.toCat.id (C.pb X.proj f) :=
  C.pbLift_unique _ _ _ _
    (by rw [bMapH_p1, C.toCat.id_left]; exact C.toCat.id_right _)
    (by rw [bMapH_p2, C.toCat.id_left])

theorem bMap_comp_h {X Y Z : SliceObj C.toCat B} (g : SliceHom X Y) (h : SliceHom Y Z) :
    bMapH C f (SliceHom.mk (C.toCat.comp g.hom h.hom)
        (by rw [C.toCat.comp_assoc, h.comm, g.comm]) : SliceHom X Z) =
      C.toCat.comp (bMapH C f g) (bMapH C f h) :=
  C.pbLift_unique _ _ _ _
    (by
      rw [bMapH_p1, C.toCat.comp_assoc (bMapH C f g), bMapH_p1,
        ← C.toCat.comp_assoc (bMapH C f g), bMapH_p1, C.toCat.comp_assoc (C.pbProj1 X.proj f)])
    (by rw [bMapH_p2, C.toCat.comp_assoc, bMapH_p2, bMapH_p2])

theorem hin (X Y : SliceObj C.toCat B) :
    C.toCat.comp (C.toCat.comp (C.pbProj1 (C.pbProj2 X.proj f) (C.pbProj2 Y.proj f))
      (C.pbProj1 X.proj f)) X.proj =
    C.toCat.comp (C.toCat.comp (C.pbProj2 (C.pbProj2 X.proj f) (C.pbProj2 Y.proj f))
      (C.pbProj1 Y.proj f)) Y.proj := by
  rw [C.toCat.comp_assoc, C.toCat.comp_assoc, C.pbComm X.proj f, C.pbComm Y.proj f,
    ← C.toCat.comp_assoc, ← C.toCat.comp_assoc, C.pbComm (C.pbProj2 X.proj f) (C.pbProj2 Y.proj f)]

def innr (X Y : SliceObj C.toCat B) :
    C.toCat.Hom (C.pb (C.pbProj2 X.proj f) (C.pbProj2 Y.proj f)) (C.pb X.proj Y.proj) :=
  C.pbLift X.proj Y.proj _ _ (hin C f X Y)

theorem hout (X Y : SliceObj C.toCat B) :
    C.toCat.comp (innr C f X Y) (C.toCat.comp (C.pbProj1 X.proj Y.proj) X.proj) =
    C.toCat.comp (C.toCat.comp (C.pbProj1 (C.pbProj2 X.proj f) (C.pbProj2 Y.proj f))
      (C.pbProj2 X.proj f)) f := by
  rw [← C.toCat.comp_assoc, innr, C.pbLift_proj1, C.toCat.comp_assoc, C.pbComm X.proj f,
    C.toCat.comp_assoc]

def cmpH (X Y : SliceObj C.toCat B) :
    C.toCat.Hom (C.pb (C.pbProj2 X.proj f) (C.pbProj2 Y.proj f))
      (C.pb (C.toCat.comp (C.pbProj1 X.proj Y.proj) X.proj) f) :=
  C.pbLift _ f (innr C f X Y) _ (hout C f X Y)

abbrev PrO (X Y : SliceObj C.toCat B) : SliceObj C.toCat B :=
  SliceObj.mk (C.pb X.proj Y.proj) (C.toCat.comp (C.pbProj1 X.proj Y.proj) X.proj)

abbrev P1h (X Y : SliceObj C.toCat B) : SliceHom (PrO C X Y) X :=
  SliceHom.mk (C.pbProj1 X.proj Y.proj) rfl

abbrev P2h (X Y : SliceObj C.toCat B) : SliceHom (PrO C X Y) Y :=
  SliceHom.mk (C.pbProj2 X.proj Y.proj) (C.pbComm _ _).symm

theorem pb_tmu {W : SliceObj C.toCat A}
    (u v : SliceHom W (SliceObj.mk (C.pb (C.toCat.id B) f) (C.pbProj2 (C.toCat.id B) f))) :
    u.hom = v.hom := by
  have k2 : C.toCat.comp u.hom (C.pbProj2 (C.toCat.id B) f) =
      C.toCat.comp v.hom (C.pbProj2 (C.toCat.id B) f) := u.comm.trans v.comm.symm
  have hP : C.pbProj1 (C.toCat.id B) f = C.toCat.comp (C.pbProj2 (C.toCat.id B) f) f :=
    (C.toCat.id_right _).symm.trans (C.pbComm _ _)
  exact C.pbLift_unique _ _ _ _
    (by rw [hP, ← C.toCat.comp_assoc, ← C.toCat.comp_assoc, k2]) k2

theorem pb_c1 (X Y : SliceObj C.toCat B) :
    C.toCat.comp (cmpH C f X Y) (bMapH C f (P1h C X Y)) =
      C.pbProj1 (C.pbProj2 X.proj f) (C.pbProj2 Y.proj f) :=
  C.pbLift_unique _ _ _ _
    (by
      rw [C.toCat.comp_assoc, bMapH_p1, ← C.toCat.comp_assoc, cmpH, C.pbLift_proj1]
      exact C.pbLift_proj1 _ _ _ _ _)
    (by rw [C.toCat.comp_assoc, bMapH_p2, cmpH, C.pbLift_proj2])

theorem pb_c2 (X Y : SliceObj C.toCat B) :
    C.toCat.comp (cmpH C f X Y) (bMapH C f (P2h C X Y)) =
      C.pbProj2 (C.pbProj2 X.proj f) (C.pbProj2 Y.proj f) :=
  C.pbLift_unique _ _ _ _
    (by
      rw [C.toCat.comp_assoc, bMapH_p1, ← C.toCat.comp_assoc, cmpH, C.pbLift_proj1]
      exact C.pbLift_proj2 _ _ _ _ _)
    (by
      rw [C.toCat.comp_assoc, bMapH_p2, cmpH, C.pbLift_proj2]
      exact C.pbComm _ _)

theorem pb_mono (X Y : SliceObj C.toCat B) {W : SliceObj C.toCat A}
    (u v : SliceHom W (SliceObj.mk (C.pb (C.toCat.comp (C.pbProj1 X.proj Y.proj) X.proj) f)
      (C.pbProj2 (C.toCat.comp (C.pbProj1 X.proj Y.proj) X.proj) f)))
    (e1 : C.toCat.comp u.hom (bMapH C f (P1h C X Y)) = C.toCat.comp v.hom (bMapH C f (P1h C X Y)))
    (e2 : C.toCat.comp u.hom (bMapH C f (P2h C X Y)) = C.toCat.comp v.hom (bMapH C f (P2h C X Y))) :
    u.hom = v.hom := by
  have a1 := congrArg (fun k => C.toCat.comp k (C.pbProj1 X.proj f)) e1
  have a2 := congrArg (fun k => C.toCat.comp k (C.pbProj2 X.proj f)) e1
  have a3 := congrArg (fun k => C.toCat.comp k (C.pbProj1 Y.proj f)) e2
  simp only [C.toCat.comp_assoc, bMapH_p1, bMapH_p2] at a1 a2 a3
  refine C.pbLift_unique _ _ _ _ ?_ a2
  refine C.pbLift_unique _ _ _ _ ?_ ?_
  · rw [C.toCat.comp_assoc, C.toCat.comp_assoc]; exact a1
  · rw [C.toCat.comp_assoc, C.toCat.comp_assoc]; exact a3

def PB : PP (sliceLexCat C B) (sliceLexCat C A) where
  obj := bObj C f
  map := bMap C f
  map_id X := sh_ext (bMap_id_h C f X)
  map_comp g h := sh_ext (bMap_comp_h C f g h)
  tm := SliceHom.mk (C.pbLift (C.toCat.id B) f f (C.toCat.id A)
      ((C.toCat.id_right f).trans (C.toCat.id_left f).symm)) (C.pbLift_proj2 _ _ _ _ _)
  tm_unique u v := sh_ext (pb_tmu C f u v)
  cmp X Y := SliceHom.mk (cmpH C f X Y) (C.pbLift_proj2 _ _ _ _ _)
  cmp_p1 X Y := sh_ext (pb_c1 C f X Y)
  cmp_p2 X Y := sh_ext (pb_c2 C f X Y)
  mono {X Y W} u v h1 h2 := sh_ext (pb_mono C f X Y u v (congrArg SliceHom.hom h1)
    (congrArg SliceHom.hom h2))

end secB

/-! Groupoid slices: every hom set is a subsingleton. -/
theorem gu (G : Groupoid) (M : G.toCat.Obj) {X Y : (groupoidSliceLexCat G M).toCat.Obj}
    (u v : (groupoidSliceLexCat G M).toCat.Hom X Y) : u = v := by
  apply sh_ext
  have hu : G.toCat.comp u.hom Y.proj = X.proj := u.comm
  have hv : G.toCat.comp v.hom Y.proj = X.proj := v.comm
  have k : G.toCat.comp (G.toCat.comp u.hom Y.proj) (G.inv Y.proj) =
      G.toCat.comp (G.toCat.comp v.hom Y.proj) (G.inv Y.proj) := by rw [hu, hv]
  rwa [G.toCat.comp_assoc, G.toCat.comp_assoc, G.comp_inv_right, G.toCat.id_right,
    G.toCat.id_right] at k

theorem part2 (G : Groupoid) (M : G.toCat.Obj) (E : AbGroupObj (groupoidSliceLexCat G M)) :
    Nonempty (AbGroupIso E (ZeroAbGroup (groupoidSliceLexCat G M))) :=
  ⟨{ toHom := ⟨(groupoidSliceLexCat G M).toTerm _, gu _ _ _ _, gu _ _ _ _, gu _ _ _ _⟩,
     invHom := ⟨E.zero, gu _ _ _ _, gu _ _ _ _, gu _ _ _ _⟩,
     left_inv := gu _ _ _ _, right_inv := gu _ _ _ _ }⟩

/-! A concrete set-like lex category. -/
inductive UU : Type
  | leaf : Bool → UU
  | node : UU → UU → UU

def UU.fst : UU → UU
  | .node a _ => a
  | u => u

def UU.snd : UU → UU
  | .node _ b => b
  | u => u

def UU.bit : UU → Bool
  | .leaf b => b
  | _ => false

def bx : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

theorem bx_assoc : ∀ a b c : Bool, bx (bx a b) c = bx a (bx b c) := by decide
theorem bx_comm : ∀ a b : Bool, bx a b = bx b a := by decide
theorem bx_self : ∀ a : Bool, bx a a = false := by decide
theorem bx_false : ∀ a : Bool, bx a false = a := by decide

abbrev SH (A B : UU → Prop) : Type := {x // A x} → {y // B y}

abbrev SC : Cat where
  Obj := UU → Prop
  Hom := SH
  id _ := fun x => x
  comp f g := fun x => g (f x)
  id_left _ := rfl
  id_right _ := rfl
  comp_assoc _ _ _ := rfl

def SPB {X Y Z : UU → Prop} (f : SH X Z) (g : SH Y Z) : UU → Prop := fun z =>
  X z.fst ∧ Y z.snd ∧ z = UU.node z.fst z.snd ∧
    ∀ (ha : X z.fst) (hb : Y z.snd), f ⟨z.fst, ha⟩ = g ⟨z.snd, hb⟩

def SS : LexCat where
  toCat := SC
  term := fun x => x = UU.leaf false
  toTerm _ := fun _ => ⟨UU.leaf false, rfl⟩
  toTerm_unique f g := funext fun x => Subtype.ext ((f x).2.trans (g x).2.symm)
  pb f g := SPB f g
  pbProj1 _ _ := fun z => ⟨z.1.fst, z.2.1⟩
  pbProj2 _ _ := fun z => ⟨z.1.snd, z.2.2.1⟩
  pbComm _ _ := funext fun z => z.2.2.2.2 z.2.1 z.2.2.1
  pbLift _ _ p q h := fun w =>
    ⟨UU.node (p w).1 (q w).1, (p w).2, (q w).2, rfl, fun _ _ => congrFun h w⟩
  pbLift_proj1 _ _ _ _ _ := rfl
  pbLift_proj2 _ _ _ _ _ := rfl
  pbLift_unique _ _ u v h1 h2 := funext fun w => Subtype.ext (by
    have e1 := congrArg Subtype.val (congrFun h1 w)
    have e2 := congrArg Subtype.val (congrFun h2 w)
    exact ((u w).2.2.2.1).trans ((congr (congrArg UU.node e1) e2).trans (v w).2.2.2.1.symm))

def Lf : UU → Prop := fun x => x = UU.leaf (UU.bit x)

abbrev ST : LexCat := sliceLexCat SS SS.term

def car : ST.toCat.Obj := SliceObj.mk Lf (SS.toTerm Lf)

def EE : AbGroupObj ST where
  carrier := car
  zero := SliceHom.mk (fun _ => ⟨UU.leaf false, rfl⟩) (SS.toTerm_unique _ _)
  add := SliceHom.mk (fun z => ⟨UU.leaf (bx (UU.bit z.1.fst) (UU.bit z.1.snd)), rfl⟩)
    (SS.toTerm_unique _ _)
  inv := ST.toCat.id car
  add_assoc := sh_ext (funext fun _ => Subtype.ext (congrArg UU.leaf (bx_assoc _ _ _)))
  add_zero_left := sh_ext (funext fun z => Subtype.ext z.2.symm)
  add_zero_right := sh_ext (funext fun z =>
    Subtype.ext ((congrArg UU.leaf (bx_false _)).trans z.2.symm))
  add_inv_left := sh_ext (funext fun _ => Subtype.ext (congrArg UU.leaf (bx_self _)))
  add_comm := sh_ext (funext fun _ => Subtype.ext (congrArg UU.leaf (bx_comm _ _)))

theorem e_noniso : ¬ Nonempty (AbGroupIso EE (ZeroAbGroup ST)) := by
  rintro ⟨I⟩
  have h := congrArg SliceHom.hom I.left_inv
  have h0 := congrFun h ⟨UU.leaf false, rfl⟩
  have h1 := congrFun h ⟨UU.leaf true, rfl⟩
  have k : I.toHom.hom.hom ⟨UU.leaf false, rfl⟩ = I.toHom.hom.hom ⟨UU.leaf true, rfl⟩ :=
    Subtype.ext ((I.toHom.hom.hom _).2.trans (I.toHom.hom.hom _).2.symm)
  have key := h0.symm.trans ((congrArg I.invHom.hom.hom k).trans h1)
  have v := congrArg Subtype.val key
  exact absurd (UU.leaf.inj v) (by decide)

def sig : SS.toCat.Hom Lf Lf := fun x => ⟨UU.leaf (!UU.bit x.1), rfl⟩

theorem sig_ne : sig ≠ SS.toCat.id Lf := fun h => by
  have v := congrArg Subtype.val (congrFun h ⟨UU.leaf false, rfl⟩)
  exact absurd (UU.leaf.inj v) (by decide)

def Z2C : Cat where
  Obj := Unit
  Hom _ _ := Bool
  id _ := false
  comp a b := bx a b
  id_left _ := rfl
  id_right f := bx_false f
  comp_assoc f g h := bx_assoc f g h

def Z2G : Groupoid where
  toCat := Z2C
  inv f := f
  comp_inv_right f := bx_self f
  comp_inv_left f := bx_self f

end OMA.P_mo_432572

open OMA.P_mo_432572

theorem OMA.solution : type_of% @OMA.S_mo_432572.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C D F B
    exact ⟨(PA F B).ag, fun _ => rfl, ⟨(PA F B).zi⟩, fun _ _ ⟨I⟩ => ⟨(PA F B).hi I⟩⟩
  · intro C A B f
    exact ⟨(PB C f).ag, fun _ => rfl, ⟨(PB C f).zi⟩, fun _ _ ⟨I⟩ => ⟨(PB C f).hi I⟩⟩
  · exact part2
  · refine ⟨SS, Z2G, ⟨(), true, fun h => absurd (show true = false from h) (by decide)⟩, part2 Z2G,
      EE, ⟨sig, sig_ne⟩, e_noniso⟩
  · refine ⟨SS, ⟨fun _ => False, SS.term, SS.toTerm _, ?_⟩, EE, e_noniso⟩
    rintro ⟨g, _, _⟩
    exact (g ⟨UU.leaf false, rfl⟩).2
