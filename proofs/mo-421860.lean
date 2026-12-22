import OMAStatements.S_mo_421860
import Mathlib

-- Problem: mo-421860
-- Upstream: https://mathoverflow.net/questions/421860
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_421860
open OMA.S_mo_421860

lemma collapse (C : Cat) (Z : C.Obj) (z : IsZero C Z) :
    IsPointed C ∧ (HasUniversalInitial C ↔ IsTrivialCat C) ∧
    (HasStrictInitial C ↔ IsTrivialCat C) ∧ (IsCartesianClosed C ↔ IsTrivialCat C) := by
  have allI (h : ∀ X, IsInitial C X) : IsTrivialCat C := by
    refine ⟨⟨Z,trivial⟩, fun X Y => ?_⟩
    obtain ⟨f,hf⟩ := h X Y
    obtain ⟨g,_⟩ := h Y X
    obtain ⟨_,a⟩ := h X X
    obtain ⟨_,b⟩ := h Y Y
    exact ⟨f,⟨g,(a _).trans (a _).symm,(b _).trans (b _).symm⟩,hf⟩
  have ti (h : IsTrivialCat C) (X : C.Obj) : IsInitial C X := by
    intro Y
    obtain ⟨f,_,a⟩ := h.2 X Y
    exact ⟨f,a⟩
  have arr (I : C.Obj) (X : C.Obj) : Nonempty (C.Hom X I) := by
    exact ⟨C.comp (z.1 I).choose (z.2 X).choose⟩
  refine ⟨⟨Z,z⟩,⟨?_,fun h => ⟨Z,z.1,fun _ _ P _ _ _ _ _ => ti h P⟩⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨I,_,a⟩
    apply allI
    intro X
    obtain ⟨f⟩ := arr I X
    apply a X I X f (C.id I) (C.id X) f
    refine ⟨by rw [C.comp_id,C.id_comp],fun W u v e => ⟨u,C.id_comp _,?_,?_⟩⟩
    · rwa [C.id_comp] at e
    · intro t ht _
      rwa [C.id_comp] at ht
  · rintro ⟨I,i,a⟩
    apply allI
    intro X Y
    obtain ⟨f⟩ := arr I X
    obtain ⟨g,b,_⟩ := a X f
    obtain ⟨k,hk⟩ := i Y
    refine ⟨C.comp k f,fun t => ?_⟩
    rw [← hk (C.comp t g),C.comp_assoc,b,C.comp_id]
  · refine fun h => ⟨Z,z.1,fun X f => ?_⟩
    obtain ⟨g,a,b⟩ := h.2 X Z
    rwa [b f]
  · intro h
    apply allI
    intro X Y
    obtain ⟨E,P,r,s,v,b,e⟩ := h.2 X Y
    obtain ⟨q,hq⟩ := z.2 X
    obtain ⟨k,hk⟩ := z.1 E
    obtain ⟨t,t₁,t₂,_⟩ := b X (C.comp k q) (C.id X)
    refine ⟨C.comp v t,fun f => ?_⟩
    have pr : IsBinaryProduct q (C.id X) := by
      intro W u w
      obtain ⟨_,a⟩ := z.2 W
      exact ⟨w,(a _).trans (a _).symm,C.id_comp _,fun l _ hl => (C.id_comp l).symm.trans hl⟩
    obtain ⟨g,hg,_⟩ := e Z X q (C.id X) f pr
    rw [hk g] at hg
    exact (hg t t₁ t₂).symm
  · intro h
    have eq {X Y} (f g : C.Hom X Y) : f = g :=
      ((ti h X Y).choose_spec f).trans ((ti h X Y).choose_spec g).symm
    have pr {X Y P} (r : C.Hom P X) (s : C.Hom P Y) : IsBinaryProduct r s :=
      fun W _ _ => ⟨(ti h W P).choose,eq _ _,eq _ _,fun _ _ _ => eq _ _⟩
    exact ⟨fun X Y => ⟨Z,(z.1 X).choose,(z.1 Y).choose,pr _ _⟩,
      fun X Y => ⟨Z,Z,C.id Z,(z.1 X).choose,(z.1 Y).choose,pr _ _,
        fun A _ _ _ _ _ => ⟨(z.2 A).choose,fun _ _ _ => eq _ _,fun _ _ => eq _ _⟩⟩⟩

variable {C : PointedCat} {S : AutoEquiv C.toCat} (T : TStructure C S)

lemma fullF (S : AutoEquiv C.toCat) (X Y : C.Obj) :
    (∀ f g : C.Hom X Y, S.mapF f = S.mapF g → f = g) ∧
    (∀ h : C.Hom (S.F X) (S.F Y), ∃ f : C.Hom X Y, S.mapF f = h) := by
  constructor
  · intro f g e
    have a := S.unit_nat f
    rw [e,← S.unit_nat g] at a
    have b := congrArg (C.comp (S.unit Y).inv) a
    simpa only [← C.comp_assoc,Iso.inv_hom,C.id_comp] using b
  · intro h
    let f := C.comp (S.unit Y).inv (C.comp (S.mapG h) (S.unit X).hom)
    refine ⟨f,?_⟩
    have a : S.mapG (S.mapF f) = S.mapG h := by
      have b := congrArg (fun t => C.comp t (S.unit X).inv) (S.unit_nat f)
      dsimp [f] at b ⊢
      simpa only [C.comp_assoc,Iso.hom_inv,C.comp_id,← C.comp_assoc (S.unit Y).hom
        (S.unit Y).inv,Iso.hom_inv,C.id_comp] using b.symm
    have b := S.counit_nat (S.mapF f)
    rw [a,← S.counit_nat h] at b
    have d := congrArg (fun t => C.comp t (S.counit (S.F X)).inv) b
    simpa only [C.comp_assoc,Iso.hom_inv,C.comp_id] using d

lemma joint {K : Cat} {D : SeqDiag K} {L M : K.Obj} {c : SeqCocone D L}
    (hc : IsSeqColimit c) (u v : K.Hom L M)
    (e : ∀ n, K.comp u (c.leg n) = K.comp v (c.leg n)) : u = v := by
  obtain ⟨_,_,a⟩ := hc M ⟨fun n => K.comp v (c.leg n),fun n => by rw [K.comp_assoc,c.comm]⟩
  exact (a u e).trans (a v (fun _ => rfl)).symm

lemma closed {D : SeqDiag C.toCat} {L} (c : SeqCocone D L)
    (h : ∀ n, T.isConn (D.obj n)) (hc : IsSeqColimit c) : T.isConn L := by
  obtain ⟨A,B,i,p,a,b,_,_,hp,hi⟩ := T.trunc_decomp L
  let Y := S.G B
  have eq (f g : C.Hom Y Y) : f = g := by
    have e : C.comp f p = C.comp g p := by
      apply joint hc
      intro n
      exact (T.orthog _ B (h n) b _).trans (T.orthog _ B (h n) b _).symm
    obtain ⟨_,_,u⟩ := hp B b (C.comp g p)
    exact (u _ e).trans (u _ rfl).symm
  have z : IsZero C.toCat Y := by
    constructor
    · intro X
      refine ⟨C.zeroMor Y X,fun f => ?_⟩
      calc
        f = C.comp f (C.zeroMor Y Y) := by rw [← eq (C.id Y) (C.zeroMor Y Y),C.comp_id]
        _ = _ := by unfold PointedCat.zeroMor; rw [← C.comp_assoc,C.fromZero_uniq (C.comp f _)]
    · intro X
      refine ⟨C.zeroMor X Y,fun f => ?_⟩
      calc
        f = C.comp (C.zeroMor Y Y) f := by rw [← eq (C.id Y) (C.zeroMor Y Y),C.id_comp]
        _ = _ := by unfold PointedCat.zeroMor; rw [C.comp_assoc,C.toZero_uniq (C.comp _ f)]
  obtain ⟨j,l,r⟩ := hi z
  exact T.conn_iso ⟨i,j,l,r⟩ a

lemma shifted (compat : SeqColimitCompatible T) {D : SeqDiag C.toCat} {L}
    (c : SeqCocone D L) (hc : IsSeqColimit c)
    (h : ∀ n, T.isTrunc (S.F (D.obj n))) : T.isTrunc (S.F L) := by
  let E : SeqDiag C.toCat := ⟨fun n => S.F (D.obj n),fun n => S.mapF (D.step n)⟩
  let k : SeqCocone E (S.F L) := ⟨fun n => S.mapF (c.leg n),fun n => by
    rw [← S.mapF_comp,c.comm]⟩
  apply compat E _ k h
  intro M d
  let i := S.counit M
  choose t ht using fun n => (fullF (C := C) S (D.obj n) (S.G M)).2 (C.comp i.inv (d.leg n))
  have a (n) : C.comp (t (n+1)) (D.step n) = t n := by
    apply (fullF (C := C) S _ _).1
    rw [S.mapF_comp,ht,ht,C.comp_assoc]
    exact congrArg (C.comp i.inv) (d.comm n)
  obtain ⟨u,hu,un⟩ := hc _ ⟨t,a⟩
  change ∀ n, C.comp u (c.leg n) = t n at hu
  refine ⟨C.comp i.hom (S.mapF u),?_,?_⟩
  · intro n
    change C.comp _ (S.mapF (c.leg n)) = _
    rw [C.comp_assoc,← S.mapF_comp,hu,ht,← C.comp_assoc,i.hom_inv,C.id_comp]
  · intro v hv
    obtain ⟨w,hw⟩ := (fullF (C := C) S L (S.G M)).2 (C.comp i.inv v)
    have e : w = u := by
      apply un
      intro n
      apply (fullF (C := C) S _ _).1
      change S.mapF _ = S.mapF (t n)
      rw [S.mapF_comp,hw,C.comp_assoc,ht]
      exact congrArg (C.comp i.inv) (hv n)
    rw [← e,hw,← C.comp_assoc,i.hom_inv,C.id_comp]

lemma preserve (compat : SeqColimitCompatible T) (D E : SeqDiag C.toCat)
    (p : SeqNat D E) (L M : C.Obj) (c : SeqCocone D L) (d : SeqCocone E M)
    (q : C.Hom L M) (h : ∀ n, IsTruncM1 T (D.obj n) (E.obj n) (p.comp n))
    (hc : IsSeqColimit c) (hd : IsSeqColimit d)
    (comm : ∀ n, C.comp q (c.leg n) = C.comp (d.leg n) (p.comp n)) :
    IsTruncM1 T L M q := by
  constructor
  · refine ⟨S.F M,shifted T compat d hd ?_,⟨S.unit M⟩⟩
    intro n
    obtain ⟨B,hb,⟨i⟩⟩ := (h n).1
    let j := S.counit B
    refine T.trunc_iso ⟨C.comp (S.mapF i.inv) j.inv,C.comp j.hom (S.mapF i.hom),?_,?_⟩ hb
    · rw [C.comp_assoc,← C.comp_assoc (S.mapF i.hom),← S.mapF_comp,i.hom_inv,
        S.mapF_id,C.id_comp,j.hom_inv]
    · rw [C.comp_assoc,← C.comp_assoc j.inv,j.inv_hom,C.id_comp,← S.mapF_comp,
        i.inv_hom,S.mapF_id]
  · intro Z hz f
    choose t ht ut using fun n => (h n).2 Z hz (C.comp f (c.leg n))
    have a (n) : C.comp (t (n+1)) (E.step n) = t n := by
      apply ut
      rw [C.comp_assoc,p.nat,← C.comp_assoc,ht,C.comp_assoc,c.comm]
    obtain ⟨u,hu,un⟩ := hd _ ⟨t,a⟩
    change ∀ n, C.comp u (d.leg n) = t n at hu
    refine ⟨u,joint hc _ _ ?_,?_⟩
    · intro n
      rw [C.comp_assoc,comm,← C.comp_assoc,hu,ht]
    · intro v hv
      apply un
      intro n
      apply ut
      rw [C.comp_assoc,← comm,← C.comp_assoc,hv]

structure Pt where
  ty : Type
  pt : ty

structure Map (X Y : Pt) where
  val : X.ty → Y.ty
  fix : val X.pt = Y.pt

lemma ext {X Y} {f g : Map X Y} (h : ∀ x, f.val x = g.val x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

abbrev K : PointedCat where
  Obj := Pt
  Hom := Map
  id := fun _ => ⟨id,rfl⟩
  comp := fun g f => ⟨g.val ∘ f.val,by simp [f.fix,g.fix]⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  zero := ⟨Unit,()⟩
  toZero := fun _ => ⟨fun _ => (),rfl⟩
  fromZero := fun X => ⟨fun _ => X.pt,rfl⟩
  toZero_uniq := fun _ => ext fun _ => rfl
  fromZero_uniq := fun f => ext fun _ => f.fix

def shift : AutoEquiv K.toCat where
  F := id
  G := id
  mapF := id
  mapG := id
  mapF_id := fun _ => rfl
  mapG_id := fun _ => rfl
  mapF_comp := fun _ _ => rfl
  mapG_comp := fun _ _ => rfl
  unit := fun X => ⟨K.id X,K.id X,rfl,rfl⟩
  counit := fun X => ⟨K.id X,K.id X,rfl,rfl⟩
  unit_nat := fun _ => rfl
  counit_nat := fun _ => rfl

def ts : TStructure K shift where
  isConn := fun _ => True
  isTrunc := IsTerminal K.toCat
  zero_conn := trivial
  zero_trunc := fun X => ⟨K.toZero X,K.toZero_uniq⟩
  conn_iso := fun _ _ => trivial
  trunc_iso := by
    intro X Y i h W
    obtain ⟨f,hf⟩ := h W
    refine ⟨K.comp i.hom f,fun g => ?_⟩
    rw [← hf (K.comp i.inv g),← K.comp_assoc,i.hom_inv,K.id_comp]
  susp_conn := fun _ h => h
  loop_trunc := fun _ h => h
  orthog := fun X _ _ h f => ((h X).choose_spec f).trans ((h X).choose_spec _).symm
  trunc_decomp := by
    intro X
    refine ⟨X,K.zero,K.id X,K.toZero X,trivial,fun W => ⟨K.toZero W,K.toZero_uniq⟩,
      rfl,fun _ _ f => ⟨f,rfl,fun _ e => e⟩,?_,fun _ => ⟨K.id X,rfl,rfl⟩⟩
    intro Z h f
    exact ⟨(h K.zero).choose,((h X).choose_spec _).trans ((h X).choose_spec f).symm,
      fun g _ => (h K.zero).choose_spec g⟩

abbrev Di := SeqDiag K.toCat
abbrev At (D : Di) (n : ℕ) := Pt.ty (D.obj n)
abbrev step (D : Di) (n : ℕ) : At D n → At D (n+1) := Map.val (D.step n)
abbrev leg {D : Di} {L} (c : SeqCocone D L) (n : ℕ) : At D n → Pt.ty L :=
  Map.val (c.leg n)

lemma ap {X Y : Pt} {f g : Map X Y} (e : f = g) (x : X.ty) :
    f.val x = g.val x := by rw [e]

def adv (D : Di) {n m : ℕ} (h : n ≤ m) (x : At D n) : At D m :=
  Nat.leRecOn (C := At D) h (fun {k} y => step D k y) x

variable {D E : Di} {n m k : ℕ}

lemma chain (a : n ≤ m) (b : m ≤ k) (x : At D n) :
    adv D b (adv D a x) = adv D (a.trans b) x := by
  exact (Nat.leRecOn_trans (C := At D) a b x).symm

lemma along {L} (c : SeqCocone D L) (a : n ≤ m) (x : At D n) :
    leg c m (adv D a x) = leg c n x := by
  induction a with
  | refl => simp only [adv,Nat.leRecOn_self]
  | @step l h ih =>
    unfold adv
    rw [Nat.leRecOn_succ h]
    exact (ap (c.comm l) (adv D h x)).trans ih

def rel (D : Di) : Setoid (Σ n, At D n) where
  r x y := ∃ (k : ℕ) (a : x.1 ≤ k) (b : y.1 ≤ k), adv D a x.2 = adv D b y.2
  iseqv := by
    constructor
    · exact fun x => ⟨_,le_rfl,le_rfl,rfl⟩
    · rintro x y ⟨k,a,b,e⟩
      exact ⟨k,b,a,e.symm⟩
    · rintro x y z ⟨k,a,b,e⟩ ⟨l,c,d,f⟩
      have u := congrArg (adv D (le_max_left k l)) e
      have v := congrArg (adv D (le_max_right k l)) f
      rw [chain,chain] at u v
      exact ⟨_,_,_,u.trans v⟩

def cls (D : Di) (n) (x : At D n) := Quotient.mk (rel D) ⟨n,x⟩
def lim (D : Di) : Pt := ⟨Quotient (rel D),cls D 0 (Pt.pt _)⟩

lemma next (D : Di) (n) (x : At D n) : cls D (n+1) (step D n x) = cls D n x :=
  Quotient.sound (show (rel D).r _ _ from ⟨n+1,le_rfl,Nat.le_succ n,by simp only [adv,Nat.leRecOn_self,Nat.leRecOn_succ']⟩)

def cone (D : Di) : SeqCocone D (lim D) where
  leg n := ⟨cls D n,by
    induction n with
    | zero => rfl
    | succ n ih =>
      change cls D (n+1) (Pt.pt (D.obj (n+1))) = _
      rw [← Map.fix (D.step n)]
      exact (next D n _).trans ih⟩
  comm n := ext (next D n)

lemma col (D : Di) : IsSeqColimit (cone D) := by
  intro M d
  let f : Quotient (rel D) → Pt.ty M := Quotient.lift (fun x => leg d x.1 x.2) (by
    rintro x y ⟨k,a,b,e⟩
    exact (along d a x.2).symm.trans ((congrArg (leg d k) e).trans (along d b y.2)))
  refine ⟨⟨f,Map.fix (d.leg 0)⟩,fun _ => rfl,fun g hg => ext ?_⟩
  intro x
  exact Quotient.inductionOn x (fun y => ap (hg y.1) y.2)

variable {L : K.Obj} {c : SeqCocone D L}

lemma rep (hc : IsSeqColimit c) (x : Pt.ty L) : ∃ n y, leg c n y = x := by
  obtain ⟨u,hu,_⟩ := hc _ (cone D)
  obtain ⟨v,hv,_⟩ := col D _ c
  have e : K.comp v u = K.id L := by
    apply joint hc
    intro n
    rw [K.comp_assoc,hu,hv,K.id_comp]
  suffices ∀ z : Quotient (rel D), ∃ n y, leg c n y = Map.val v z by
    rw [← show Map.val v (Map.val u x) = x from ap e x]
    exact this _
  intro z
  induction z using Quotient.inductionOn with
  | _ y => exact ⟨y.1,y.2,(ap (hv y.1) y.2).symm⟩

lemma eventual (hc : IsSeqColimit c) {x y : At D n} (e : leg c n x = leg c n y) :
    ∃ (k : ℕ) (a : n ≤ k), adv D a x = adv D a y := by
  obtain ⟨u,hu,_⟩ := hc _ (cone D)
  have f : cls D n x = cls D n y :=
    (ap (hu n) x).symm.trans ((congrArg (Map.val u) e).trans (ap (hu n) y))
  obtain ⟨k,a,b,h⟩ := Quotient.exact f
  exact ⟨k,a,h⟩

lemma sync {M} {d : SeqCocone E M} (hc : IsSeqColimit c) (hd : IsSeqColimit d)
    (x : Pt.ty L) (y : Pt.ty M) :
    ∃ (n : ℕ) (u : At D n) (v : At E n), leg c n u = x ∧ leg d n v = y := by
  obtain ⟨i,u,rfl⟩ := rep hc x
  obtain ⟨j,v,rfl⟩ := rep hd y
  exact ⟨max i j,_,_,along c (le_max_left i j) u,along d (le_max_right i j) v⟩

abbrev val {D E : Di} (p : SeqNat D E) (n) : At D n → At E n := Map.val (p.comp n)

lemma commute (p : SeqNat D E) (a : n ≤ m) (x : At D n) :
    val p m (adv D a x) = adv E a (val p n x) := by
  induction a with
  | refl => simp only [adv,Nat.leRecOn_self]
  | @step l h ih =>
    unfold adv
    rw [Nat.leRecOn_succ h,Nat.leRecOn_succ h]
    exact (ap (p.nat l) (adv D h x)).symm.trans (congrArg (step E l) ih)

abbrev B := ConnectiveCat ts
abbrev obj (X : Pt) : B.Obj := ⟨X,trivial⟩
abbrev ty (X : B.Obj) := Pt.ty X.1
abbrev fn {X Y : B.Obj} (f : B.Hom X Y) : ty X → ty Y := Map.val f

def test : B.Obj := obj ⟨Bool,false⟩
def probe {X : B.Obj} (x : ty X) : B.Hom test X :=
  ⟨fun (b : Bool) => Bool.rec (motive := fun _ => ty X) (Pt.pt X.1) x b,rfl⟩

lemma px {X : B.Obj} {u v : B.Hom test X} (e : fn u true = fn v true) : u = v := by
  apply ext
  intro b
  cases b
  · exact (Map.fix u).trans (Map.fix v).symm
  · exact e

variable {P X Y Z : B.Obj} {r : B.Hom P X} {s : B.Hom P Y}
  {f : B.Hom X Z} {g : B.Hom Y Z}

lemma pair (h : IsPullback (C := B) r s f g) (x : ty X) (y : ty Y)
    (e : fn f x = fn g y) : ∃ t : ty P, fn r t = x ∧ fn s t = y := by
  obtain ⟨t,a,b,_⟩ := h.2 test (probe x) (probe y) (px e)
  exact ⟨fn t true,ap a true,ap b true⟩

lemma inj (h : IsPullback (C := B) r s f g) (x y : ty P)
    (a : fn r x = fn r y) (b : fn s x = fn s y) : x = y := by
  obtain ⟨_,_,_,u⟩ := h.2 test (B.comp r (probe y)) (B.comp s (probe y))
    (by rw [← B.comp_assoc,← B.comp_assoc,h.1])
  exact ap ((u (probe x) (px a) (px b)).trans (u (probe y) rfl rfl).symm) true

lemma mkpb (comm : B.comp f r = B.comp g s)
    (sur : ∀ x y, fn f x = fn g y → ∃ t, fn r t = x ∧ fn s t = y)
    (mon : ∀ x y, fn r x = fn r y → fn s x = fn s y → x = y) :
    IsPullback (C := B) r s f g := by
  refine ⟨comm,?_⟩
  intro W u v h
  choose t a b using fun x => sur (fn u x) (fn v x) (ap h x)
  exact ⟨⟨t,mon _ _ ((a _).trans ((Map.fix u).trans (Map.fix r).symm))
    ((b _).trans ((Map.fix v).trans (Map.fix s).symm))⟩,ext a,ext b,
    fun _ e d => ext fun x => mon _ _ ((ap e x).trans (a x).symm)
      ((ap d x).trans (b x).symm)⟩

abbrev forget (D : SeqDiag B) : Di := ⟨fun n => (D.obj n).1,D.step⟩
abbrev trans {D E : SeqDiag B} (p : SeqNat D E) : SeqNat (forget D) (forget E) :=
  ⟨p.comp,p.nat⟩
abbrev fc {D : SeqDiag B} {L} (c : SeqCocone D L) : SeqCocone (forget D) L.1 :=
  ⟨c.leg,c.comm⟩
lemma forgetCol {D : SeqDiag B} {L} {c : SeqCocone D L} (h : IsSeqColimit c) :
    IsSeqColimit (fc c) := fun M d => h (obj M) ⟨d.leg,d.comm⟩

lemma pb : SeqColimitsPreservePullbacks B := by
  intro A U V W p q i j h P X Y Z a b c d ha hb hc hd r s f g hr hs hf hg
  have ar (n) (x) : fn r (leg (fc a) n x) = leg (fc b) n (val (trans p) n x) := ap (hr n) x
  have as' (n) (x) : fn s (leg (fc a) n x) = leg (fc c) n (val (trans q) n x) := ap (hs n) x
  have af (n) (x) : fn f (leg (fc b) n x) = leg (fc d) n (val (trans i) n x) := ap (hf n) x
  have ag (n) (x) : fn g (leg (fc c) n x) = leg (fc d) n (val (trans j) n x) := ap (hg n) x
  apply mkpb
  · apply joint ha
    intro n
    rw [B.comp_assoc,hr,← B.comp_assoc,hf,B.comp_assoc,(h n).1,
      B.comp_assoc g,hs,← B.comp_assoc g,hg,B.comp_assoc]
  · intro x y e
    obtain ⟨n,u,v,rfl,rfl⟩ := sync (forgetCol hb) (forgetCol hc) x y
    rw [af,ag] at e
    obtain ⟨m,l,t⟩ := eventual (forgetCol hd) e
    obtain ⟨z,z₁,z₂⟩ := pair (h m) (adv (forget U) l u) (adv (forget V) l v)
      (((commute (trans i) l u).trans t).trans (commute (trans j) l v).symm)
    exact ⟨leg (fc a) m z,(ar m z).trans ((congrArg (leg (fc b) m) z₁).trans (along (fc b) l u)),
      (as' m z).trans ((congrArg (leg (fc c) m) z₂).trans (along (fc c) l v))⟩
  · intro x y e t
    obtain ⟨n,u,v,rfl,rfl⟩ := sync (forgetCol ha) (forgetCol ha) x y
    rw [ar,ar] at e
    rw [as',as'] at t
    obtain ⟨k,l,ek⟩ := eventual (forgetCol hb) e
    obtain ⟨m,o,em⟩ := eventual (forgetCol hc) t
    have α := congrArg (adv (forget U) (le_max_left k m)) ek
    have β := congrArg (adv (forget V) (le_max_right k m)) em
    rw [chain,chain,← commute,← commute] at α β
    have w := inj (h (max k m)) _ _ α β
    exact (along (fc a) (l.trans (le_max_left k m)) u).symm.trans
      ((congrArg (leg (fc a) (max k m)) w).trans (along (fc a) _ v))

lemma compatible : SeqColimitCompatible ts := by
  intro D L c h hc
  have eq (n) (x y : At D n) : x = y := by
    obtain ⟨_,u⟩ := h n test.1
    exact ap ((u (probe (X := obj (D.obj n)) x)).trans
      (u (probe (X := obj (D.obj n)) y)).symm) true
  intro W
  refine ⟨K.zeroMor W L,fun f => ext fun x => ?_⟩
  obtain ⟨n,u,v,a,b⟩ := sync hc hc (Map.val f x) (Map.val (K.zeroMor W L) x)
  exact a.symm.trans ((congrArg (leg c n) (eq n u v)).trans b)

lemma nontriv : ¬ IsTrivialCat B := by
  intro h
  obtain ⟨_,_,u⟩ := h.2 test test
  have e : true = false := ap ((u (B.id test)).trans (u (probe (X := test) false)).symm) true
  contradiction

lemma characterization (C : PointedCat) (S : AutoEquiv C.toCat) (T : TStructure C S) :
    IsPointed (ConnectiveCat T) ∧
    (HasUniversalInitial (ConnectiveCat T) ↔ IsTrivialCat (ConnectiveCat T)) ∧
    (HasStrictInitial (ConnectiveCat T) ↔ IsTrivialCat (ConnectiveCat T)) ∧
    (IsCartesianClosed (ConnectiveCat T) ↔ IsTrivialCat (ConnectiveCat T)) :=
  collapse (ConnectiveCat T) ⟨C.zero,T.zero_conn⟩
    ⟨fun X => ⟨C.fromZero X.1,C.fromZero_uniq⟩,fun X => ⟨C.toZero X.1,C.toZero_uniq⟩⟩

end OMA.Aux_mo_421860

open OMA.S_mo_421860 OMA.Aux_mo_421860

theorem OMA.solution : type_of% @OMA.S_mo_421860.main := by
  have h := characterization K shift ts
  exact ⟨characterization,fun C S T => ⟨fun X Y => fullF (C := C) S X.1 Y.1,
    fun _ _ c => closed T c,preserve T⟩,K,shift,ts,nontriv,
    fun a => nontriv (h.2.1.mp a),fun a => nontriv (h.2.2.1.mp a),
    fun a => nontriv (h.2.2.2.mp a),fun D => ⟨lim D,cone D,col D⟩,compatible,pb⟩
