import OMAStatements.S_mo_195719
import Mathlib

-- Problem: mo-195719
-- Upstream: https://mathoverflow.net/questions/195719
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_195719
open OMA.S_mo_195719
variable {k : FieldK} {A B C : KtMod k}

lemma mz (f : KtHom A B) : f.toFun A.zero = B.zero := (KerSubmod f).zero_mem

lemma az (M : KtMod k) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

lemma cancel (M : KtMod k) (x y : M.Carrier) :
    M.add (M.add x (M.neg y)) y = x := by
  rw [M.add_assoc, M.add_left_neg, az]

lemma diff (M : KtMod k) (x y : M.Carrier) :
    M.add x (M.neg y) = M.zero ↔ x = y := by
  constructor
  · intro h
    simpa only [h, M.zero_add] using (cancel M x y).symm
  · rintro rfl
    rw [M.add_comm, M.add_left_neg]

lemma dz (M : KtMod k) (x : M.Carrier) : M.add x (M.neg M.zero) = x := by
  simpa only [az] using cancel M x M.zero

lemma mn (f : KtHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h := f.map_add (A.neg x) x
  rw [A.add_left_neg, mz] at h
  have e := congrArg (fun u => B.add u (B.neg (f.toFun x))) h
  rw [B.zero_add, B.add_assoc, (diff B _ _).mpr rfl, az] at e
  exact e.symm

lemma sz (M : KtMod k) (c : k.Carrier) : M.smul c M.zero = M.zero := by
  have h := M.smul_add c M.zero M.zero
  rw [M.zero_add] at h
  have e := congrArg (M.add (M.neg (M.smul c M.zero))) h
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at e
  exact e.symm

lemma tz (M : KtMod k) : M.tAct M.zero = M.zero :=
  mz (A := M) (B := M) ⟨M.tAct, M.tAct_add, M.tAct_smul, fun _ => rfl⟩

noncomputable def iso (f : KtHom A B) (hi : Function.Injective f.toFun)
    (hs : Function.Surjective f.toFun) : KtIso A B :=
  let g := Function.surjInv hs
  have e : ∀ b, f.toFun (g b) = b := Function.surjInv_eq hs
  ⟨f, ⟨g, fun x y => hi (by rw [e, f.map_add, e, e]),
    fun c x => hi (by rw [e, f.map_smul, e]),
    fun x => hi (by rw [e, f.map_tAct, e])⟩, fun x => hi (e _), e⟩

variable (E : TwoColDoubleComplex k)
abbrev L := {z : E.E10.Carrier // E.dv10.toFun z = E.E11.zero}
abbrev R := {y : E.E01.Carrier // E.dv01.toFun y = E.E02.zero ∧
  ∃ z, E.dv10.toFun z = E.dh1.toFun y}
abbrev T := {p : E.E01.Carrier × E.E10.Carrier //
  E.dv01.toFun p.1 = E.E02.zero ∧ E.dv10.toFun p.2 = E.dh1.toFun p.1}

def ql (z : L E) : (EInf10 E).Carrier := Quotient.mk _ z
def qr (y : R E) : (EInf01 E).Carrier := Quotient.mk _ y
def qt (p : T E) : (H1Tot E).Carrier := Quotient.mk _ p

lemma leq (z w : L E) : ql E z = ql E w ↔
    ∃ x, E.dv00.toFun x = E.E01.zero ∧ E.dh0.toFun x = E.E10.add z.val (E.E10.neg w.val) :=
  ⟨Quotient.exact, by intro h; apply Quotient.sound; exact h⟩

lemma req (y w : R E) : qr E y = qr E w ↔
    ∃ x, E.dv00.toFun x = E.E01.add y.val (E.E01.neg w.val) :=
  ⟨Quotient.exact, by intro h; apply Quotient.sound; exact h⟩

lemma teq (p w : T E) : qt E p = qt E w ↔
    ∃ x, E.dv00.toFun x = E.E01.add p.val.1 (E.E01.neg w.val.1) ∧
      E.dh0.toFun x = E.E10.add p.val.2 (E.E10.neg w.val.2) :=
  ⟨Quotient.exact, by intro h; apply Quotient.sound; exact h⟩

def inc (z : L E) : T E :=
  ⟨(E.E01.zero, z.val), mz E.dv01, z.property.trans (mz E.dh1).symm⟩
def proj (p : T E) : R E := ⟨p.val.1, p.property.1, p.val.2, p.property.2⟩

lemma ieq (z w : L E) : qt E (inc E z) = qt E (inc E w) ↔ ql E z = ql E w := by
  rw [teq, leq]
  simp only [inc, dz]

def incl : KtHom (EInf10 E) (H1Tot E) where
  toFun a := Quotient.lift (fun z => qt E (inc E z))
    (fun z w h => (ieq E z w).mpr (by apply Quotient.sound; exact h)) a
  map_add a b := by
    refine Quotient.inductionOn₂ a b fun z w => ?_
    apply congrArg (qt E)
    exact Subtype.ext (Prod.ext (E.E01.zero_add _).symm rfl)
  map_smul c a := by
    refine Quotient.inductionOn a fun z => ?_
    apply congrArg (qt E)
    exact Subtype.ext (Prod.ext (sz E.E01 c).symm rfl)
  map_tAct a := by
    refine Quotient.inductionOn a fun z => ?_
    apply congrArg (qt E)
    exact Subtype.ext (Prod.ext (tz E.E01).symm rfl)

def project : KtHom (H1Tot E) (EInf01 E) where
  toFun a := Quotient.lift (fun p => qr E (proj E p)) (by
    intro p w h
    obtain ⟨x,hx,_⟩ := (teq E p w).mp (by apply Quotient.sound; exact h)
    exact (req E _ _).mpr ⟨x,hx⟩) a
  map_add a b := Quotient.inductionOn₂ a b fun _ _ => rfl
  map_smul _ a := Quotient.inductionOn a fun _ => rfl
  map_tAct a := Quotient.inductionOn a fun _ => rfl

lemma exactness : IsShortExact (incl E) (project E) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b (fun z w => (ieq E z w).mp), ?_, ?_⟩
  · intro a
    refine Quotient.inductionOn a fun (y : R E) => ?_
    obtain ⟨z,hz⟩ := y.property.2
    exact ⟨qt E ⟨(y.val,z), y.property.1,hz⟩, rfl⟩
  · intro a
    constructor
    · refine Quotient.inductionOn a fun (p : T E) => ?_
      change qr E (proj E p) = qr E ⟨E.E01.zero, mz E.dv01, E.E10.zero,
        (mz E.dv10).trans (mz E.dh1).symm⟩ → _
      rw [req]
      simp only [proj, dz]
      rintro ⟨x,hx⟩
      have hz : E.dv10.toFun (E.E10.add p.val.2 (E.E10.neg (E.dh0.toFun x))) = E.E11.zero := by
        rw [E.dv10.map_add, mn, p.property.2, ← E.comm0, hx, diff]
      refine ⟨ql E ⟨_,hz⟩, Eq.symm ((teq E p (inc E ⟨_,hz⟩)).mpr ⟨x, ?_, ?_⟩)⟩
      · exact hx.trans (dz _ _).symm
      · dsimp only [inc]
        symm
        apply (diff E.E10 _ _).mp
        rw [E.E10.add_assoc, E.E10.add_comm (E.E10.neg _), ← E.E10.add_assoc, diff]
    · rintro ⟨b,rfl⟩
      refine Quotient.inductionOn b fun (z : L E) => ?_
      rfl

lemma splitting (i : KtHom A B) (p : KtHom B C) (h : IsShortExact i p)
    (s : KtHom C B) (hs : ∀ c, p.toFun (s.toFun c) = c) :
    Nonempty (KtIso B (DirectSum A C)) := by
  let f : KtHom (DirectSum A C) B :=
    { toFun := fun x => B.add (i.toFun x.1) (s.toFun x.2)
      map_add := by
        intro x y
        dsimp only [S_mo_195719.DirectSum]
        rw [i.map_add, s.map_add, B.add_assoc, ← B.add_assoc (i.toFun y.1),
          B.add_comm (i.toFun y.1), B.add_assoc, B.add_assoc]
      map_smul := by
        intro c x
        dsimp only [S_mo_195719.DirectSum]
        rw [i.map_smul, s.map_smul, B.smul_add]
      map_tAct := by
        intro x
        dsimp only [S_mo_195719.DirectSum]
        rw [i.map_tAct, s.map_tAct, B.tAct_add] }
  have pf (x : A.Carrier × C.Carrier) : p.toFun (f.toFun x) = x.2 := by
    dsimp only [f]
    rw [p.map_add, hs, (h.2.2 _).mpr ⟨x.1,rfl⟩, C.zero_add]
  have hi : Function.Injective f.toFun := by
    rintro ⟨a,c⟩ ⟨b,d⟩ e
    have eq : c = d := (pf (a,c)).symm.trans ((congrArg p.toFun e).trans (pf (b,d)))
    subst d
    have e' := congrArg (fun u => B.add u (B.neg (s.toFun c))) e
    simp only [f, B.add_assoc, (diff B _ _).mpr rfl, az] at e'
    exact Prod.ext (h.1 a b e') rfl
  have he : Function.Surjective f.toFun := by
    intro b
    obtain ⟨a,ha⟩ := (h.2.2 (B.add b (B.neg (s.toFun (p.toFun b))))).mp (by
      rw [p.map_add, mn, hs, diff])
    refine ⟨(a,p.toFun b), ?_⟩
    dsimp only [f]
    rw [ha, cancel]
  let e := iso f hi he
  exact ⟨⟨e.invHom,e.toHom,e.right_inv,e.left_inv⟩⟩

lemma mpow (f : KtHom A B) (n : Nat) (x : A.Carrier) :
    f.toFun (tPow A n x) = tPow B n (f.toFun x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tPow, f.map_tAct, ih, tPow]

lemma torsion (i : KtHom A B) (p : KtHom B C) (h : IsShortExact i p)
    (m n : Nat) (ha : ∀ a, tPow A m a = A.zero) (hc : ∀ c, tPow C n c = C.zero)
    (b : B.Carrier) : tPow B (m+n) b = B.zero := by
  obtain ⟨a,e⟩ := (h.2.2 (tPow B n b)).mp (by rw [mpow, hc])
  have add (l : Nat) : tPow B (l+n) b = tPow B l (tPow B n b) := by
    induction l with
    | zero => rw [Nat.zero_add, tPow]
    | succ l ih => rw [Nat.succ_add, tPow, ih, tPow]
  rw [add, ← e, ← mpow, ha, mz]

def zeroMap (A B : KtMod k) : KtHom A B :=
  ⟨fun _ => B.zero, fun _ _ => (B.zero_add _).symm,
    fun c _ => (sz B c).symm, fun _ => (tz B).symm⟩

def model (p : KtHom B C) : TwoColDoubleComplex k where
  E00 := C
  E01 := C
  E02 := C
  E10 := B
  E11 := C
  E12 := C
  dv00 := zeroMap C C
  dv01 := zeroMap C C
  dv10 := p
  dv11 := zeroMap C C
  dh0 := zeroMap C B
  dh1 := ⟨id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  dh2 := zeroMap C C
  dv0_sq _ := rfl
  dv1_sq _ := rfl
  comm0 _ := (mz p).symm
  comm1 _ := rfl

lemma reverseIso (f : KtHom A B) (hi : Function.Injective f.toFun)
    (hs : Function.Surjective f.toFun) : Nonempty (KtIso B A) :=
  let e := iso f hi hs
  ⟨⟨e.invHom,e.toHom,e.right_inv,e.left_inv⟩⟩

lemma leftModel (i : KtHom A B) (p : KtHom B C) (h : IsShortExact i p) :
    Nonempty (KtIso (EInf10 (model p)) A) := by
  let f : KtHom A (EInf10 (model p)) :=
    { toFun := fun a => ql (model p) ⟨i.toFun a, (h.2.2 _).mpr ⟨a,rfl⟩⟩
      map_add := fun x y => congrArg (ql (model p)) (Subtype.ext (i.map_add x y))
      map_smul := fun c x => congrArg (ql (model p)) (Subtype.ext (i.map_smul c x))
      map_tAct := fun x => congrArg (ql (model p)) (Subtype.ext (i.map_tAct x)) }
  apply reverseIso f
  · intro a b e
    obtain ⟨_,_,he⟩ := (leq (model p) _ _).mp e
    exact h.1 a b ((diff B _ _).mp he.symm)
  · intro a
    refine Quotient.inductionOn a fun (z : L (model p)) => ?_
    obtain ⟨x,hx⟩ := (h.2.2 z.val).mp z.property
    exact ⟨x, congrArg (ql (model p)) (Subtype.ext hx)⟩

lemma rightModel (p : KtHom B C) (hs : Function.Surjective p.toFun) :
    Nonempty (KtIso (EInf01 (model p)) C) := by
  let f : KtHom C (EInf01 (model p)) :=
    { toFun := fun c => qr (model p) ⟨c,rfl,hs c⟩
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_tAct := fun _ => rfl }
  apply reverseIso f
  · intro a b e
    obtain ⟨_,he⟩ := (req (model p) _ _).mp e
    exact (diff C _ _).mp he.symm
  · intro a
    exact Quotient.inductionOn a fun (y : R (model p)) => ⟨y.val,rfl⟩

lemma totalModel (p : KtHom B C) : Nonempty (KtIso (H1Tot (model p)) B) := by
  let f : KtHom B (H1Tot (model p)) :=
    { toFun := fun b => qt (model p) ⟨(p.toFun b,b),rfl,rfl⟩
      map_add := fun x y => congrArg (qt (model p))
        (Subtype.ext (Prod.ext (p.map_add x y) rfl))
      map_smul := fun c x => congrArg (qt (model p))
        (Subtype.ext (Prod.ext (p.map_smul c x) rfl))
      map_tAct := fun x => congrArg (qt (model p))
        (Subtype.ext (Prod.ext (p.map_tAct x) rfl)) }
  apply reverseIso f
  · intro a b e
    obtain ⟨_,_,he⟩ := (teq (model p) _ _).mp e
    exact (diff B _ _).mp he.symm
  · intro a
    refine Quotient.inductionOn a fun (y : T (model p)) => ?_
    exact ⟨y.val.2, congrArg (qt (model p)) (Subtype.ext (Prod.ext y.property.2 rfl))⟩

def i0 (k : FieldK) : KtHom (ModKt1 k) (ModKt2 k) where
  toFun x := (k.zero,x)
  map_add _ _ := Prod.ext (k.zero_add _).symm rfl
  map_smul c _ := Prod.ext (sz (ModKt1 k) c).symm rfl
  map_tAct _ := rfl

def p0 (k : FieldK) : KtHom (ModKt2 k) (ModKt1 k) :=
  ⟨fun x => x.1, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

lemma seq0 (k : FieldK) : IsShortExact (i0 k) (p0 k) := by
  refine ⟨fun _ _ h => congrArg Prod.snd h, fun z => ⟨(z,k.zero),rfl⟩, ?_⟩
  intro y
  constructor
  · intro h
    exact ⟨y.2, Prod.ext h.symm rfl⟩
  · rintro ⟨x,rfl⟩
    rfl

def i1 (k : FieldK) : KtHom (ModKt1 k) (S_mo_195719.DirectSum (ModKt1 k) (ModKt1 k)) where
  toFun x := (k.zero,x)
  map_add _ _ := Prod.ext (k.zero_add _).symm rfl
  map_smul c _ := Prod.ext (sz (ModKt1 k) c).symm rfl
  map_tAct _ := rfl

def p1 (k : FieldK) : KtHom (S_mo_195719.DirectSum (ModKt1 k) (ModKt1 k)) (ModKt1 k) :=
  ⟨fun x => x.1, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

lemma seq1 (k : FieldK) : IsShortExact (i1 k) (p1 k) := by
  refine ⟨fun _ _ h => congrArg Prod.snd h, fun z => ⟨(z,k.zero),rfl⟩, ?_⟩
  intro y
  constructor
  · intro h
    exact ⟨y.2, Prod.ext h.symm rfl⟩
  · rintro ⟨x,rfl⟩
    rfl

lemma distinct (u : KtIso A (ModKt2 k))
    (v : KtIso B (S_mo_195719.DirectSum (ModKt1 k) (ModKt1 k))) :
    ¬ Nonempty (KtIso A B) := by
  rintro ⟨e⟩
  have hb (b : B.Carrier) : B.tAct b = B.zero := by
    apply Function.LeftInverse.injective v.left_inv
    rw [v.toHom.map_tAct, mz]
    rfl
  have ha (a : A.Carrier) : A.tAct a = A.zero := by
    apply Function.LeftInverse.injective e.left_inv
    rw [e.toHom.map_tAct, hb, mz]
  let x : (ModKt2 k).Carrier := (k.one,k.zero)
  have eq := u.toHom.map_tAct (u.invHom.toFun x)
  rw [ha, mz, u.right_inv] at eq
  exact k.one_ne_zero (congrArg Prod.snd eq.symm)

end OMA.Aux_mo_195719

open OMA.Aux_mo_195719

theorem OMA.solution : type_of% @OMA.S_mo_195719.main := by
  intro k
  refine ⟨fun E => ⟨incl E, project E, exactness E⟩,
    fun _ _ _ i p h => ⟨splitting i p h, torsion i p h⟩, ?_⟩
  obtain ⟨u⟩ := totalModel (p0 k)
  obtain ⟨v⟩ := totalModel (p1 k)
  exact ⟨model (p0 k), model (p1 k),
    leftModel _ _ (seq0 k), rightModel _ (seq0 k).2.1,
    leftModel _ _ (seq1 k), rightModel _ (seq1 k).2.1,
    ⟨u⟩, ⟨v⟩, distinct u v⟩
