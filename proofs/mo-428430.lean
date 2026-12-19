import OMAStatements.S_mo_428430

open OMA.S_mo_428430

namespace Transport

universe u
variable {C D : Cat.{u}} {A : CatFunctor C D} {B : CatFunctor D C}
  {a : Adjunction A B} {M : SymMonoidalStruct C}

def one (X : C.Obj) : Iso C X X :=
  ⟨C.id X, C.id X, C.id_comp _, C.id_comp _⟩

def rev {X Y : C.Obj} (e : Iso C X Y) : Iso C Y X :=
  ⟨e.inv, e.hom, e.hom_inv, e.inv_hom⟩

def seq {X Y Z : C.Obj} (e : Iso C X Y) (f : Iso C Y Z) : Iso C X Z :=
  ⟨C.comp f.hom e.hom, C.comp e.inv f.inv, by
    rw [C.comp_assoc, ← C.comp_assoc f.inv, f.inv_hom, C.id_comp, e.inv_hom], by
    rw [C.comp_assoc, ← C.comp_assoc e.hom, e.hom_inv, C.id_comp, f.hom_inv]⟩

def fm (F : CatFunctor C D) {X Y : C.Obj} (e : Iso C X Y) :
    Iso D (F.obj X) (F.obj Y) :=
  ⟨F.map e.hom, F.map e.inv, by rw [← F.map_comp, e.inv_hom, F.map_id],
    by rw [← F.map_comp, e.hom_inv, F.map_id]⟩

def tm (m : SymMonoidalStruct C) {X Y U V : C.Obj} (e : Iso C X Y) (f : Iso C U V) :
    Iso C (m.tensorObj X U) (m.tensorObj Y V) :=
  ⟨m.tensorMap e.hom f.hom, m.tensorMap e.inv f.inv, by
    rw [← m.tensor_comp, e.inv_hom, f.inv_hom, m.tensor_id], by
    rw [← m.tensor_comp, e.hom_inv, f.hom_inv, m.tensor_id]⟩

def fixHom {X Y : C.Obj} (e : Iso C X Y) (f : C.Hom X Y) (h : e.hom = f) :
    Iso C X Y := ⟨f, e.inv, h ▸ e.inv_hom, h ▸ e.hom_inv⟩

structure Setup (M : SymMonoidalStruct C) {A : CatFunctor C D} {B : CatFunctor D C}
    (a : Adjunction A B) where
  r : IsReflective a
  mode : DayCompat M a ⊕ TensorClosed M a

variable (s : Setup M a)

structure Pair (s : Setup M a) where
  x : C.Obj
  y : D.Obj
  p : C.Hom x (B.obj y)
  e : Iso D (A.obj x) y
  eqn : C.comp (B.map e.hom) (a.unit x) = p
  closed : ∀ t, s.mode = .inr t → {i : Iso C x (B.obj y) // i.hom = p}

def base (Y : D.Obj) : Pair s where
  x := B.obj Y
  y := Y
  p := C.id _
  e := ⟨a.counit Y, s.r.counitInv Y, s.r.inv_counit Y, s.r.counit_inv Y⟩
  eqn := a.right_triangle Y
  closed := fun _ _ => ⟨one _, rfl⟩

def unit : Pair s where
  x := M.unitObj
  y := A.obj M.unitObj
  p := a.unit _
  e := one _
  eqn := by simp only [one, B.map_id, C.id_comp]
  closed := fun t _ => ⟨⟨_, t.unitInv, t.unit_inv_comp, t.unit_comp_inv⟩, rfl⟩

variable {s} (P Q R S : Pair s)

def dayIso (d : DayCompat M a) (X Y : C.Obj) :
    Iso D (A.obj (M.tensorObj X Y)) (A.obj (M.tensorObj (B.obj (A.obj X)) (B.obj (A.obj Y)))) :=
  let l : Iso D _ _ := ⟨_, d.leftInv X Y, d.left_inv_comp X Y, d.left_comp_inv X Y⟩
  let r : Iso D _ _ := ⟨_, d.rightInv (B.obj (A.obj X)) Y,
    d.right_inv_comp _ _, d.right_comp_inv _ _⟩
  fixHom (seq l r) (A.map (M.tensorMap (a.unit X) (a.unit Y))) (by
    simp only [seq, l, r, ← A.map_comp, ← M.tensor_comp, C.id_comp, C.comp_id])

def rawIso : {i : Iso D (A.obj (M.tensorObj P.x Q.x))
    (A.obj (M.tensorObj (B.obj P.y) (B.obj Q.y))) // i.hom = A.map (M.tensorMap P.p Q.p)} := by
  cases h : s.mode with
  | inl d =>
    exact ⟨fixHom (seq (dayIso d P.x Q.x) (fm A (tm M (fm B P.e) (fm B Q.e))))
      (A.map (M.tensorMap P.p Q.p)) (by
        simp only [seq, dayIso, fixHom, fm, tm, ← A.map_comp, ← M.tensor_comp, P.eqn, Q.eqn]), rfl⟩
  | inr t =>
    exact ⟨fixHom (fm A (tm M (P.closed t h).val (Q.closed t h).val))
      (A.map (M.tensorMap P.p Q.p)) (by
        simp only [fm, tm, (P.closed t h).property, (Q.closed t h).property]), rfl⟩

def prod : Pair s where
  x := M.tensorObj P.x Q.x
  y := A.obj (M.tensorObj (B.obj P.y) (B.obj Q.y))
  p := C.comp (a.unit _) (M.tensorMap P.p Q.p)
  e := fixHom (rawIso P Q).val (A.map (M.tensorMap P.p Q.p)) (rawIso P Q).property
  eqn := a.unit_nat _
  closed := fun t h =>
    let i : Iso C _ _ := ⟨_, t.tensorInv P.y Q.y, t.tensor_inv_comp _ _, t.tensor_comp_inv _ _⟩
    ⟨seq (tm M (P.closed t h).val (Q.closed t h).val) i, by
      simp only [seq, tm, (P.closed t h).property, (Q.closed t h).property, i]⟩

def Rel (f : C.Hom P.x Q.x) (g : D.Hom P.y Q.y) :=
  C.comp (B.map g) P.p = C.comp Q.p f

def liftIso (i : Iso C P.x Q.x) := seq (seq (rev P.e) (fm A i)) Q.e

lemma liftR (i : Iso C P.x Q.x) : Rel P Q i.hom (liftIso P Q i).hom := by
  unfold Rel
  rw [← P.eqn, ← Q.eqn, ← C.comp_assoc, ← B.map_comp]
  simp only [liftIso, seq, rev, fm, D.comp_assoc, P.e.inv_hom, D.comp_id,
    B.map_comp, C.comp_assoc, a.unit_nat]

lemma uniq {f f' : C.Hom P.x Q.x} {g g' : D.Hom P.y Q.y}
    (h : Rel P Q f g) (k : Rel P Q f' g') (w : f = f') : g = g' := by
  subst f'
  have aux (b : D.Hom P.y Q.y) :
      D.comp (a.counit Q.y) (A.map (C.comp (B.map b) P.p)) = D.comp b P.e.hom := by
    rw [← P.eqn, ← C.comp_assoc, ← B.map_comp, A.map_comp, ← D.comp_assoc,
      a.counit_nat, D.comp_assoc, a.left_triangle, D.comp_id]
  have z := congrArg (fun m => D.comp (a.counit Q.y) (A.map m)) (h.trans k.symm)
  rw [aux, aux] at z
  simpa only [D.comp_assoc, P.e.hom_inv, D.comp_id] using
    congrArg (fun m => D.comp m P.e.inv) z

variable {P Q R S}

lemma cr {f : C.Hom P.x Q.x} {g : D.Hom P.y Q.y}
    {i : C.Hom Q.x R.x} {j : D.Hom Q.y R.y}
    (b : Rel Q R i j) (c : Rel P Q f g) : Rel P R (C.comp i f) (D.comp j g) := by
  unfold Rel at *
  rw [B.map_comp, C.comp_assoc, c, ← C.comp_assoc, b, C.comp_assoc]

lemma tr {f : C.Hom P.x Q.x} {g : D.Hom P.y Q.y}
    {i : C.Hom R.x S.x} {j : D.Hom R.y S.y}
    (b : Rel P Q f g) (c : Rel R S i j) :
    Rel (prod P R) (prod Q S) (M.tensorMap f i) (A.map (M.tensorMap (B.map g) (B.map j))) := by
  unfold Rel at *
  simp only [prod, ← C.comp_assoc, a.unit_nat]
  rw [C.comp_assoc, C.comp_assoc, ← M.tensor_comp, ← M.tensor_comp, b, c]

lemma ir (P : Pair s) : Rel P P (C.id _) (D.id _) := by
  simp only [Rel, B.map_id, C.id_comp, C.comp_id]

lemma br (s : Setup M a) {X Y : D.Obj} (g : D.Hom X Y) :
    Rel (base s X) (base s Y) (B.map g) g := by
  simp only [Rel, base, C.id_comp, C.comp_id]

lemma invR {i : Iso C P.x Q.x} {j : Iso D P.y Q.y}
    (h : Rel P Q i.hom j.hom) : Rel Q P i.inv j.inv := by
  unfold Rel at *
  rw [← C.comp_id Q.p, ← i.hom_inv, ← C.comp_assoc Q.p, ← h,
    ← C.comp_assoc, ← C.comp_assoc, ← B.map_comp, j.inv_hom, B.map_id, C.id_comp]

lemma extendR {X Y U V : C.Obj} {J K : D.Obj}
    {p : C.Hom X (B.obj J)} {q : C.Hom Y (B.obj K)}
    {g : D.Hom J K} {f : C.Hom X Y} {k : C.Hom U V}
    (l : C.Hom U X) (r : C.Hom V Y)
    (h : C.comp (B.map g) p = C.comp q f)
    (w : C.comp f l = C.comp r k) :
    C.comp (B.map g) (C.comp p l) = C.comp (C.comp q r) k := by
  rw [← C.comp_assoc, h, C.comp_assoc, w, C.comp_assoc]

variable (s)

def ass (X Y Z : D.Obj) :=
  liftIso (prod (prod (base s X) (base s Y)) (base s Z))
    (prod (base s X) (prod (base s Y) (base s Z))) (M.assoc _ _ _)

def lu (X : D.Obj) := liftIso (prod (unit s) (base s X)) (base s X) (M.leftUnitor _)
def ru (X : D.Obj) := liftIso (prod (base s X) (unit s)) (base s X) (M.rightUnitor _)
def braid (X Y : D.Obj) :=
  liftIso (prod (base s X) (base s Y)) (prod (base s Y) (base s X)) (M.braiding _ _)

variable {s} (P Q R : Pair s)

lemma ar : Rel (prod (prod P Q) R) (prod P (prod Q R))
    (M.assoc P.x Q.x R.x).hom (ass s P.y Q.y R.y).hom := by
  have h := liftR (prod (prod (base s P.y) (base s Q.y)) (base s R.y))
    (prod (base s P.y) (prod (base s Q.y) (base s R.y))) (M.assoc _ _ _)
  unfold Rel at *
  simpa only [ass, prod, base, unit, C.comp_assoc, ← M.tensor_comp, C.id_comp] using
    extendR _ _ h (M.assoc_nat P.p Q.p R.p)

lemma lr : Rel (prod (unit s) P) P (M.leftUnitor P.x).hom (lu s P.y).hom := by
  have h := liftR (prod (unit s) (base s P.y)) (base s P.y) (M.leftUnitor _)
  unfold Rel at *
  simpa only [lu, prod, base, unit, C.comp_assoc, ← M.tensor_comp, C.id_comp, C.comp_id] using
    extendR _ _ h (M.leftUnitor_nat P.p)

lemma rr : Rel (prod P (unit s)) P (M.rightUnitor P.x).hom (ru s P.y).hom := by
  have h := liftR (prod (base s P.y) (unit s)) (base s P.y) (M.rightUnitor _)
  unfold Rel at *
  simpa only [ru, prod, base, unit, C.comp_assoc, ← M.tensor_comp, C.id_comp, C.comp_id] using
    extendR _ _ h (M.rightUnitor_nat P.p)

lemma sr : Rel (prod P Q) (prod Q P) (M.braiding P.x Q.x).hom (braid s P.y Q.y).hom := by
  have h := liftR (prod (base s P.y) (base s Q.y)) (prod (base s Q.y) (base s P.y))
    (M.braiding _ _)
  unfold Rel at *
  simpa only [braid, prod, base, unit, C.comp_assoc, ← M.tensor_comp, C.id_comp] using
    extendR _ _ h (M.braiding_nat P.p Q.p)

variable {P Q R}

lemma same {f f' : C.Hom P.x Q.x} {g g' : D.Hom P.y Q.y}
    (h : Rel P Q f g) (k : Rel P Q f' g') (w : f = f') : g = g' := uniq P Q h k w

def mon (s : Setup M a) : SymMonoidalStruct D where
  tensorObj X Y := A.obj (M.tensorObj (B.obj X) (B.obj Y))
  tensorMap f g := A.map (M.tensorMap (B.map f) (B.map g))
  tensor_id X Y := by rw [B.map_id, B.map_id, M.tensor_id, A.map_id]
  tensor_comp f i g j := by rw [B.map_comp, B.map_comp, M.tensor_comp, A.map_comp]
  unitObj := A.obj M.unitObj
  assoc := ass s
  assoc_nat f g h := same (cr (ar _ _ _) (tr (tr (br s f) (br s g)) (br s h)))
    (cr (tr (br s f) (tr (br s g) (br s h))) (ar _ _ _)) (M.assoc_nat _ _ _)
  leftUnitor := lu s
  leftUnitor_nat f := same (cr (lr _) (tr (ir (unit s)) (br s f)))
    (cr (br s f) (lr _)) (M.leftUnitor_nat _)
  rightUnitor := ru s
  rightUnitor_nat f := same (cr (rr _) (tr (br s f) (ir (unit s))))
    (cr (br s f) (rr _)) (M.rightUnitor_nat _)
  pentagon W X Y Z := by
    let w := base s W
    let x := base s X
    let y := base s Y
    let z := base s Z
    have h := same (cr (tr (ir w) (ar x y z)) (cr (ar w (prod x y) z) (tr (ar w x y) (ir z))))
      (cr (ar w x (prod y z)) (ar (prod w x) y z)) (M.pentagon _ _ _ _)
    exact h
  triangle X Y := same (cr (tr (ir (base s X)) (lr (base s Y))) (ar _ _ _))
    (tr (rr _) (ir _)) (M.triangle _ _)
  braiding := braid s
  braiding_nat f g := same (cr (sr _ _) (tr (br s f) (br s g)))
    (cr (tr (br s g) (br s f)) (sr _ _)) (M.braiding_nat _ _)
  hexagon1 X Y Z := by
    let x := base s X
    let y := base s Y
    let z := base s Z
    exact same (cr (ar y z x) (cr (sr x (prod y z)) (ar x y z)))
      (cr (tr (ir y) (sr x z)) (cr (ar y x z) (tr (sr x y) (ir z)))) (M.hexagon1 _ _ _)
  hexagon2 X Y Z := by
    let x := base s X
    let y := base s Y
    let z := base s Z
    exact same (cr (invR (ar z x y)) (cr (sr (prod x y) z) (invR (ar x y z))))
      (cr (tr (sr x z) (ir y)) (cr (invR (ar x z y)) (tr (ir x) (sr y z)))) (M.hexagon2 _ _ _)
  braiding_symm X Y := same (cr (sr (base s Y) (base s X)) (sr _ _)) (ir _) (M.braiding_symm _ _)

variable (r : IsReflective a) (d : DayCompat M a)

def free (X : C.Obj) : Pair (Setup.mk r (.inl d)) where
  x := X
  y := A.obj X
  p := a.unit X
  e := one _
  eqn := by simp only [one, B.map_id, C.id_comp]
  closed := by intro t h; cases h

lemma fr {X Y : C.Obj} (f : C.Hom X Y) :
    Rel (free r d X) (free r d Y) f (A.map f) := a.unit_nat f

lemma mr (X Y : C.Obj) :
    Rel (prod (free r d X) (free r d Y)) (free r d (M.tensorObj X Y))
      (C.id _) (dayIso d X Y).inv := by
  have h : Rel (free r d (M.tensorObj X Y)) (prod (free r d X) (free r d Y))
      (one (M.tensorObj X Y)).hom (dayIso d X Y).hom := by
    simp only [Rel, free, prod, one, dayIso, fixHom, C.comp_id, a.unit_nat]
  exact invR h

def dayStrong : StrongSymMonoidalFunctor M (mon ⟨r, .inl d⟩) A where
  mulIso X Y := rev (dayIso d X Y)
  mulIso_nat f g := by
    have h := same (cr (mr r d _ _) (tr (fr r d f) (fr r d g)))
      (cr (fr r d (M.tensorMap f g)) (mr r d _ _)) (by simp only [prod, free, C.id_comp, C.comp_id])
    exact h
  unitIso := one _
  assoc_coh X Y Z := by
    let x := free r d X
    let y := free r d Y
    let z := free r d Z
    have h := same (cr (fr r d (M.assoc X Y Z).hom)
      (cr (mr r d _ _) (tr (mr r d X Y) (ir z))))
      (cr (mr r d _ _) (cr (tr (ir x) (mr r d Y Z)) (ar x y z)))
      (by simp only [x, y, z, prod, free, M.tensor_id, C.id_comp, C.comp_id])
    exact h
  leftUnitor_coh X := by
    have h := same (cr (fr r d (M.leftUnitor X).hom)
      (cr (mr r d _ _) (tr (ir (free r d M.unitObj)) (ir (free r d X)))))
      (lr (free r d X)) (by simp only [prod, free, M.tensor_id, C.id_comp, C.comp_id])
    exact h
  rightUnitor_coh X := by
    have h := same (cr (fr r d (M.rightUnitor X).hom)
      (cr (mr r d _ _) (tr (ir (free r d X)) (ir (free r d M.unitObj)))))
      (rr (free r d X)) (by simp only [prod, free, M.tensor_id, C.id_comp, C.comp_id])
    exact h
  braiding_coh X Y := by
    have h := same (cr (fr r d (M.braiding X Y).hom) (mr r d X Y))
      (cr (mr r d Y X) (sr (free r d X) (free r d Y))) (by simp only [prod, free, C.id_comp, C.comp_id])
    exact h

def closedStrong (t : TensorClosed M a) :
    StrongSymMonoidalFunctor (mon ⟨r, .inr t⟩) M B where
  mulIso X Y := ⟨_, t.tensorInv X Y, t.tensor_inv_comp _ _, t.tensor_comp_inv _ _⟩
  mulIso_nat f g := (a.unit_nat (M.tensorMap (B.map f) (B.map g))).symm
  unitIso := ⟨_, t.unitInv, t.unit_inv_comp, t.unit_comp_inv⟩
  assoc_coh X Y Z := by
    let b := base (Setup.mk r (.inr t))
    simpa only [mon, Rel, b, prod, base, M.tensor_id, C.comp_id, C.comp_assoc] using
      ar (b X) (b Y) (b Z)
  leftUnitor_coh X := by
    simpa only [mon, Rel, prod, base, unit, C.id_comp] using lr (base (Setup.mk r (.inr t)) X)
  rightUnitor_coh X := by
    simpa only [mon, Rel, prod, base, unit, C.id_comp] using rr (base (Setup.mk r (.inr t)) X)
  braiding_coh X Y := by
    let b := base (Setup.mk r (.inr t))
    simpa only [mon, Rel, b, prod, base, M.tensor_id, C.comp_id] using sr (b X) (b Y)

lemma retract (k : Fin 3) : retractA.obj (retractB.obj k) = k := by
  refine Fin.cases rfl (fun i => ?_) k
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun z => Fin.elim0 z) j

lemma discreteHEq {i j k l : Fin 3} (a : i = k) (b : j = l)
    (f : fin3Cat.Hom i j) (g : fin3Cat.Hom k l) : HEq f g := by
  subst k l
  exact heq_of_eq (congrArg PLift.up (Subsingleton.elim f.down g.down))

end Transport

open Transport

theorem OMA.solution : type_of% @OMA.S_mo_428430.main := by
  refine ⟨?_, ?_, retract, ?_, ?_⟩
  · intro C D M A B a r d
    exact ⟨mon ⟨r, .inl d⟩, fun _ _ => rfl, fun _ _ => HEq.rfl, rfl, ⟨dayStrong r d⟩⟩
  · intro C D M A B a r t
    exact ⟨mon ⟨r, .inr t⟩, fun _ _ => rfl, fun _ _ => HEq.rfl, rfl, ⟨closedStrong r t⟩⟩
  · intro i j h
    exact discreteHEq (retract i) (retract j) _ h
  · intro ⟨e⟩
    exact (by decide : (2 : Fin 3) ≠ 0) e.hom.down
