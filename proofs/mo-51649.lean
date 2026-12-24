import OMAStatements.S_mo_51649
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Abel

open OMA.S_mo_51649

namespace OMA.P_mo_51649

/-! ## Groupoids -/

theorem pi0_exact {G : Grpd} {x y : G.Obj}
    (h : (Quot.mk _ x : Pi0 G) = Quot.mk _ y) : Nonempty (G.Hom x y) := by
  let P : Pi0 G → Prop := Quot.lift (fun z => Nonempty (G.Hom x z))
    (fun a b hab => by
      obtain ⟨u⟩ := hab
      exact propext ⟨fun ⟨v⟩ => ⟨G.comp u v⟩, fun ⟨v⟩ => ⟨G.comp (G.inv u) v⟩⟩)
  have h1 : P (Quot.mk _ x) := ⟨G.id x⟩
  exact cast (congrArg P h) h1

theorem pi0Map_inj_iff {G H : Grpd} (F : GrpdFun G H) :
    Function.Injective (pi0Map F) ↔
      ∀ x y : G.Obj, Nonempty (H.Hom (F.obj x) (F.obj y)) → Nonempty (G.Hom x y) := by
  constructor
  · intro hinj x y hxy
    apply pi0_exact
    apply hinj
    show (Quot.mk _ (F.obj x) : Pi0 H) = Quot.mk _ (F.obj y)
    exact Quot.sound hxy
  · intro h a b hab
    obtain ⟨x, rfl⟩ := Quot.exists_rep a
    obtain ⟨y, rfl⟩ := Quot.exists_rep b
    exact Quot.sound (h x y (pi0_exact (G := H) (x := F.obj x) (y := F.obj y) hab))

theorem g_cancel_left (K : Grpd) {x y z : K.Obj} (a : K.Hom y z) (u v : K.Hom x y)
    (h : K.comp a u = K.comp a v) : u = v := by
  have hu : u = K.comp (K.inv a) (K.comp a u) := by
    rw [← K.assoc (K.inv a) a u, K.inv_comp, K.id_comp]
  rw [hu, h, ← K.assoc (K.inv a) a v, K.inv_comp, K.id_comp]

theorem full_of_trunc {G K : Grpd} {F : GrpdFun G K} (hF : IsGrpdNegOneTrunc F)
    {x y : G.Obj} (φ : K.Hom (F.obj x) (F.obj y)) : ∃ γ : G.Hom x y, F.map γ = φ := by
  obtain ⟨δ⟩ := (pi0Map_inj_iff F).1 hF.1 x y ⟨φ⟩
  obtain ⟨a, ha⟩ := (hF.2 x).2 (K.comp (K.inv (F.map δ)) φ)
  refine ⟨G.comp δ a, ?_⟩
  have ha' : F.map a = K.comp (K.inv (F.map δ)) φ := ha
  rw [F.map_comp, ha', ← K.assoc (F.map δ) (K.inv (F.map δ)) φ, K.comp_inv, K.id_comp]

theorem liftHom {G H K : Grpd} {F : GrpdFun G K} (J : GrpdFun H K) (hF : IsGrpdNegOneTrunc F)
    (p q : TwoFiberObj F J) (β : H.Hom p.snd q.snd) : ∃ m : TwoFiberHom p q, m.snd = β := by
  obtain ⟨γ, hγ⟩ := full_of_trunc hF (K.comp (K.inv q.iso) (K.comp (J.map β) p.iso))
  refine ⟨⟨γ, β, ?_⟩, rfl⟩
  rw [hγ, ← K.assoc q.iso (K.inv q.iso), K.comp_inv, K.id_comp]

theorem tfh_ext {G H K : Grpd} {F : GrpdFun G K} {J : GrpdFun H K} {p q : TwoFiberObj F J}
    (m m' : TwoFiberHom p q) (h1 : m.fst = m'.fst) (h2 : m.snd = m'.snd) : m = m' := by
  cases m; cases m'; cases h1; cases h2; rfl

theorem proj2_trunc {G H K : Grpd} {F : GrpdFun G K} (J : GrpdFun H K)
    (hF : IsGrpdNegOneTrunc F) : IsGrpdNegOneTrunc (twoFiberProj2 F J) := by
  refine ⟨?_, fun p => ⟨?_, ?_⟩⟩
  · rw [pi0Map_inj_iff]
    intro p q hpq
    obtain ⟨β⟩ := hpq
    obtain ⟨m, -⟩ := liftHom J hF p q β
    exact ⟨m⟩
  · intro m m' hmm
    have hs : m.snd = m'.snd := hmm
    have c1 : K.comp (J.map m.snd) p.iso = K.comp p.iso (F.map m.fst) := m.comm
    have c2 : K.comp (J.map m'.snd) p.iso = K.comp p.iso (F.map m'.fst) := m'.comm
    rw [hs] at c1
    rw [c1] at c2
    have hf : m.fst = m'.fst := (hF.2 p.fst).1 (g_cancel_left K p.iso _ _ c2)
    exact tfh_ext (p := p) (q := p) m m' hf hs
  · intro β
    obtain ⟨m, hm⟩ := liftHom J hF p p β
    exact ⟨m, hm⟩

/-! ### Image factorization -/

def subGrpd (G : Grpd) (P : G.Obj → Prop) : Grpd where
  Obj := {x // P x}
  Hom := fun x y => G.Hom x.1 y.1
  id := fun x => G.id x.1
  comp := fun g f => G.comp g f
  inv := fun f => G.inv f
  id_comp := fun f => G.id_comp f
  comp_id := fun f => G.comp_id f
  assoc := fun h g f => G.assoc h g f
  inv_comp := fun f => G.inv_comp f
  comp_inv := fun f => G.comp_inv f

def subFun {G H : Grpd} (F : GrpdFun G H) (P : G.Obj → Prop) (Q : H.Obj → Prop)
    (h : ∀ x, P x → Q (F.obj x)) : GrpdFun (subGrpd G P) (subGrpd H Q) where
  obj := fun x => ⟨F.obj x.1, h x.1 x.2⟩
  map := fun f => F.map f
  map_id := fun x => F.map_id x.1
  map_comp := fun g f => F.map_comp g f

def coFun {G H : Grpd} (F : GrpdFun G H) (Q : H.Obj → Prop) (h : ∀ x, Q (F.obj x)) :
    GrpdFun G (subGrpd H Q) where
  obj := fun x => ⟨F.obj x, h x⟩
  map := fun f => F.map f
  map_id := fun x => F.map_id x
  map_comp := fun g f => F.map_comp g f

def valFun (G : Grpd) (P : G.Obj → Prop) : GrpdFun (subGrpd G P) G where
  obj := fun x => x.1
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

theorem subFun_eq_id {G : Grpd} {F : GrpdFun G G} (e : F = GrpdFun.id G) (P : G.Obj → Prop)
    (h : ∀ x, P x → P (F.obj x)) : subFun F P P h = GrpdFun.id (subGrpd G P) := by
  subst e; rfl

theorem subFun_eq_comp {G H K : Grpd} {F : GrpdFun G K} {F1 : GrpdFun G H} {F2 : GrpdFun H K}
    (e : F = F2.comp F1) (P : G.Obj → Prop) (Q : H.Obj → Prop) (R : K.Obj → Prop)
    (h : ∀ x, P x → R (F.obj x)) (h1 : ∀ x, P x → Q (F1.obj x)) (h2 : ∀ x, Q x → R (F2.obj x)) :
    subFun F P R h = (subFun F2 Q R h2).comp (subFun F1 P Q h1) := by
  subst e; rfl

theorem coFun_nat {G H G' H' : Grpd} (A : GrpdFun G H) (B : GrpdFun G' G) (A' : GrpdFun G' H')
    (B' : GrpdFun H' H) (e : A.comp B = B'.comp A') (Q : H.Obj → Prop) (Q' : H'.Obj → Prop)
    (hA : ∀ x, Q (A.obj x)) (hA' : ∀ x, Q' (A'.obj x)) (hB' : ∀ y, Q' y → Q (B'.obj y)) :
    (coFun A Q hA).comp B = (subFun B' Q' Q hB').comp (coFun A' Q' hA') := by
  have key : ∀ (Z : GrpdFun G' H) (e' : A.comp B = Z) (hZ : ∀ x, Q (Z.obj x)),
      (coFun A Q hA).comp B = coFun Z Q hZ := by
    intro Z e' hZ; subst e'; rfl
  exact key (B'.comp A') e (fun x => hB' _ (hA' x))

def imgPred {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) (U : C.Obj) :
    (Y.sec U).Obj → Prop := fun y => ∃ x, (F.app U).obj x = y

theorem img_res {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) {U V : C.Obj}
    (f : C.Hom U V) : ∀ y, imgPred F V y → imgPred F U ((Y.res f).obj y) := by
  rintro y ⟨x, rfl⟩
  exact ⟨(X.res f).obj x,
    congrArg (fun H : GrpdFun (X.sec V) (Y.sec U) => H.obj x) (F.nat f)⟩

def imgPrestack {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) :
    GrpdPrestack C where
  sec := fun U => subGrpd (Y.sec U) (imgPred F U)
  res := fun {U V} f => subFun (Y.res f) (imgPred F V) (imgPred F U) (img_res F f)
  res_id := fun U => subFun_eq_id (Y.res_id U) _ _
  res_comp := fun g f => subFun_eq_comp (Y.res_comp g f) _ _ _ _ _ _

def imgE {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) :
    GrpdPrestackMor X (imgPrestack F) where
  app := fun U => coFun (F.app U) (imgPred F U) (fun x => ⟨x, rfl⟩)
  nat := fun {U V} f => coFun_nat (F.app U) (X.res f) (F.app V) (Y.res f) (F.nat f) _ _ _ _ (img_res F f)

def imgM {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) :
    GrpdPrestackMor (imgPrestack F) Y where
  app := fun U => valFun (Y.sec U) (imgPred F U)
  nat := fun _ => rfl

theorem img_comp_eq {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) :
    (imgM F).comp (imgE F) = F := by
  cases F; rfl

theorem part1a {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) :
    ∃ (I : GrpdPrestack C) (E : GrpdPrestackMor X I) (M : GrpdPrestackMor I Y),
      IsPrestackZeroConn E ∧ IsPrestackNegOneTrunc M ∧ M.comp E = F := by
  refine ⟨imgPrestack F, imgE F, imgM F, ?_, ?_, img_comp_eq F⟩
  · intro U b
    obtain ⟨⟨y, x, rfl⟩, rfl⟩ := Quot.exists_rep b
    exact ⟨Quot.mk _ x, rfl⟩
  · intro U
    refine ⟨?_, fun p => ⟨fun a b h => h, fun b => ⟨b, rfl⟩⟩⟩
    rw [pi0Map_inj_iff]
    intro p q h
    exact h

theorem part1b {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) :
    (IsPrestackZeroConn F ∧ IsPrestackNegOneTrunc F ↔ IsPrestackEquiv F) := by
  constructor
  · rintro ⟨h0, h1⟩ U
    exact ⟨⟨(h1 U).1, h0 U⟩, fun x => (h1 U).2 x⟩
  · intro h
    exact ⟨fun U => (h U).1.2, fun U => ⟨(h U).1.1, fun x => (h U).2 x⟩⟩

def idMor {C : SmallCat} (Y : GrpdPrestack C) : GrpdPrestackMor Y Y where
  app := fun U => GrpdFun.id (Y.sec U)
  nat := fun _ => rfl

theorem part2 {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) :
    (∀ (Z : GrpdPrestack C) (J : GrpdPrestackMor Z Y) (U : C.Obj),
      IsGrpdPiMono (twoFiberProj2 (F.app U) (J.app U))) ↔ IsPrestackNegOneTrunc F := by
  constructor
  · intro h U
    have h1 := h Y (idMor Y) U
    have h2 := h X F U
    refine ⟨?_, fun x => ⟨?_, ?_⟩⟩
    · rw [pi0Map_inj_iff]
      intro x y hxy
      obtain ⟨φ⟩ := hxy
      obtain ⟨m⟩ := (pi0Map_inj_iff _).1 h1.1
        (⟨x, (F.app U).obj x, (Y.sec U).id _⟩ : TwoFiberObj (F.app U) ((idMor Y).app U))
        (⟨y, (F.app U).obj y, (Y.sec U).id _⟩ : TwoFiberObj (F.app U) ((idMor Y).app U)) ⟨φ⟩
      exact ⟨m.fst⟩
    · intro a a' haa
      have hfa : (F.app U).map a = (F.app U).map a' := haa
      let p : TwoFiberObj (F.app U) ((idMor Y).app U) := ⟨x, (F.app U).obj x, (Y.sec U).id _⟩
      let m : TwoFiberHom p p := ⟨a, (F.app U).map a, by
        show (Y.sec U).comp ((F.app U).map a) ((Y.sec U).id _) =
          (Y.sec U).comp ((Y.sec U).id _) ((F.app U).map a)
        rw [(Y.sec U).comp_id, (Y.sec U).id_comp]⟩
      let m' : TwoFiberHom p p := ⟨a', (F.app U).map a', by
        show (Y.sec U).comp ((F.app U).map a') ((Y.sec U).id _) =
          (Y.sec U).comp ((Y.sec U).id _) ((F.app U).map a')
        rw [(Y.sec U).comp_id, (Y.sec U).id_comp]⟩
      have hmm : m = m' := (h1.2 p) (show m.snd = m'.snd from hfa)
      exact congrArg TwoFiberHom.fst hmm
    · intro φ
      let p : TwoFiberObj (F.app U) (F.app U) := ⟨x, x, φ⟩
      let q : TwoFiberObj (F.app U) (F.app U) := ⟨x, x, (Y.sec U).id _⟩
      obtain ⟨m⟩ := (pi0Map_inj_iff _).1 h2.1 p q ⟨(X.sec U).id x⟩
      refine ⟨(X.sec U).comp ((X.sec U).inv m.snd) m.fst, ?_⟩
      have hc : (Y.sec U).comp ((F.app U).map m.snd) φ =
          (Y.sec U).comp ((Y.sec U).id _) ((F.app U).map m.fst) := m.comm
      rw [(Y.sec U).id_comp] at hc
      show (F.app U).map ((X.sec U).comp ((X.sec U).inv m.snd) m.fst) = φ
      rw [(F.app U).map_comp, ← hc, ← (Y.sec U).assoc, ← (F.app U).map_comp,
        (X.sec U).inv_comp, (F.app U).map_id, (Y.sec U).id_comp]
  · intro hT Z J U
    have h := proj2_trunc (J.app U) (hT U)
    exact ⟨h.1, fun x => (h.2 x).1⟩

/-! ### The counterexample `* → B(ℤ/2)` -/

def unitGrpd : Grpd where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  inv := fun _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl

def bZ2Grpd : Grpd where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun g f => cond g (!f) f
  inv := fun f => f
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl
  inv_comp := fun f => by cases f <;> rfl
  comp_inv := fun f => by cases f <;> rfl

def constPrestack (C : SmallCat) (G : Grpd) : GrpdPrestack C where
  sec := fun _ => G
  res := fun _ => GrpdFun.id G
  res_id := fun _ => rfl
  res_comp := fun _ _ => rfl

def baseFun : GrpdFun unitGrpd bZ2Grpd where
  obj := fun _ => ()
  map := fun _ => false
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def iMor (C : SmallCat) : GrpdPrestackMor (constPrestack C unitGrpd) (constPrestack C bZ2Grpd) where
  app := fun _ => baseFun
  nat := fun _ => rfl

theorem part3 : ∀ (C : SmallCat), Nonempty C.Obj →
      ∃ (X Y : GrpdPrestack C) (i : GrpdPrestackMor X Y),
        IsPrestackZeroConn i ∧
        IsPrestackPiMono i ∧
        ¬ IsPrestackEquiv i ∧
        ¬ IsPrestackNegOneTrunc i ∧
        ∃ U : C.Obj, ¬ IsGrpdPiMono (twoFiberProj2 (i.app U) (i.app U)) := by
  intro C hC
  obtain ⟨U⟩ := hC
  refine ⟨_, _, iMor C, ?_, ?_, ?_, ?_, U, ?_⟩
  · intro V b
    obtain ⟨y, rfl⟩ := Quot.exists_rep b
    exact ⟨Quot.mk _ (), rfl⟩
  · intro V
    refine ⟨?_, fun x => ?_⟩
    · intro a b _
      obtain ⟨x, rfl⟩ := Quot.exists_rep a
      obtain ⟨y, rfl⟩ := Quot.exists_rep b
      rfl
    · intro a b _
      rfl
  · intro h
    obtain ⟨a, ha⟩ := ((h U).2 ()).2 true
    exact Bool.false_ne_true ha
  · intro h
    obtain ⟨a, ha⟩ := ((h U).2 ()).2 true
    exact Bool.false_ne_true ha
  · intro h
    obtain ⟨m⟩ := (pi0Map_inj_iff _).1 h.1
      (⟨(), (), false⟩ : TwoFiberObj ((iMor C).app U) ((iMor C).app U))
      (⟨(), (), true⟩ : TwoFiberObj ((iMor C).app U) ((iMor C).app U)) ⟨()⟩
    exact Bool.false_ne_true m.comm

/-! ## Chain complexes -/

instance abACG (A : AbGroup) : AddCommGroup A.G :=
  { @AddGroup.ofLeftAxioms A.G ⟨A.add⟩ ⟨A.neg⟩ ⟨A.zero⟩ A.add_assoc A.zero_add A.add_left_neg with
    add_comm := A.add_comm }

@[simp] theorem ab_add (A : AbGroup) (a b : A.G) : A.add a b = a + b := rfl
@[simp] theorem ab_neg (A : AbGroup) (a : A.G) : A.neg a = -a := rfl
@[simp] theorem ab_zero (A : AbGroup) : A.zero = 0 := rfl

@[simp] theorem hom_zero {A B : AbGroup} (h : AbHom A B) : h.toFun 0 = 0 := h.map_zero
@[simp] theorem hom_add {A B : AbGroup} (h : AbHom A B) (x y : A.G) :
    h.toFun (x + y) = h.toFun x + h.toFun y := h.map_add x y
@[simp] theorem hom_neg {A B : AbGroup} (h : AbHom A B) (x : A.G) :
    h.toFun (-x) = -h.toFun x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hom_add, neg_add_cancel, hom_zero]

@[simp] theorem z_apply (D : ChainCpx) (n : Nat) (x : (zeroChainCpx.obj n).G) :
    ((zeroToChainMap D).map n).toFun x = 0 := rfl

@[simp] theorem z_apply_unit (D : ChainCpx) (n : Nat) :
    ((zeroToChainMap D).map n).toFun PUnit.unit = 0 := rfl

theorem homol_eq {C : ChainCpx} {n : Nat} (a b : Cycle C n) :
    (Quot.mk _ a : Homology C n) = Quot.mk _ b ↔ ∃ z, (C.d n).toFun z = a.1 + -b.1 := by
  constructor
  · intro h
    let P : Homology C n → Prop :=
      Quot.lift (fun b' : Cycle C n => ∃ z, (C.d n).toFun z = a.1 + -b'.1)
        (fun u v huv => by
          obtain ⟨w, hw⟩ := huv
          have hw' : (C.d n).toFun w = u.1 + -v.1 := hw
          apply propext
          constructor
          · rintro ⟨z, hz⟩
            exact ⟨z + w, by rw [hom_add, hz, hw']; abel⟩
          · rintro ⟨z, hz⟩
            exact ⟨z + -w, by rw [hom_add, hom_neg, hz, hw']; abel⟩)
    have h1 : P (Quot.mk _ a) := ⟨0, by
      show (C.d n).toFun 0 = a.1 + -a.1
      rw [hom_zero, add_neg_cancel]⟩
    exact cast (congrArg P h) h1
  · rintro ⟨z, hz⟩
    exact Quot.sound ⟨z, hz⟩

theorem cyc_zero (C : ChainCpx) (n : Nat) : IsCycle C n 0 := by
  cases n with
  | zero => trivial
  | succ m => exact hom_zero (C.d m)

theorem cyc_unit (n : Nat) : IsCycle zeroChainCpx n PUnit.unit := by
  cases n with
  | zero => trivial
  | succ m => rfl

theorem cyc_sub (C : ChainCpx) (n : Nat) (a b : (C.obj n).G) (ha : IsCycle C n a)
    (hb : IsCycle C n b) : IsCycle C n (a + -b) := by
  cases n with
  | zero => trivial
  | succ m =>
    have ha' : (C.d m).toFun a = 0 := ha
    have hb' : (C.d m).toFun b = 0 := hb
    show (C.d m).toFun (a + -b) = 0
    rw [hom_add, hom_neg, ha', hb', neg_zero, add_zero]

theorem homZeroSub (n : Nat) : Subsingleton (Homology zeroChainCpx n) :=
  ⟨fun x y => by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    exact congrArg (Quot.mk _) (Subtype.ext (Subsingleton.elim (α := PUnit.{1}) _ _))⟩

section PB
variable {C D E : ChainCpx} (f : ChainMap C D) (g : ChainMap E D)

def pfst : (n : Nat) → ((HomotopyPullback f g).obj n).G → (C.obj n).G
  | 0, t => t.1.1
  | _ + 1, t => t.1

def psnd : (n : Nat) → ((HomotopyPullback f g).obj n).G → (E.obj n).G
  | 0, t => t.1.2.1
  | _ + 1, t => t.2.1

def pthd : (n : Nat) → ((HomotopyPullback f g).obj n).G → (D.obj (n + 1)).G
  | 0, t => t.1.2.2
  | _ + 1, t => t.2.2

@[simp] theorem pfst_succ (n : Nat) (z : ((HomotopyPullback f g).obj (n + 1)).G) :
    pfst f g (n + 1) z = z.1 := rfl
@[simp] theorem psnd_succ (n : Nat) (z : ((HomotopyPullback f g).obj (n + 1)).G) :
    psnd f g (n + 1) z = z.2.1 := rfl
@[simp] theorem pthd_succ (n : Nat) (z : ((HomotopyPullback f g).obj (n + 1)).G) :
    pthd f g (n + 1) z = z.2.2 := rfl

@[simp] theorem pfst_add (n : Nat) (a b : ((HomotopyPullback f g).obj n).G) :
    pfst f g n (a + b) = pfst f g n a + pfst f g n b := by cases n <;> rfl
@[simp] theorem psnd_add (n : Nat) (a b : ((HomotopyPullback f g).obj n).G) :
    psnd f g n (a + b) = psnd f g n a + psnd f g n b := by cases n <;> rfl
@[simp] theorem pthd_add (n : Nat) (a b : ((HomotopyPullback f g).obj n).G) :
    pthd f g n (a + b) = pthd f g n a + pthd f g n b := by cases n <;> rfl
@[simp] theorem pfst_neg (n : Nat) (a : ((HomotopyPullback f g).obj n).G) :
    pfst f g n (-a) = -pfst f g n a := by cases n <;> rfl
@[simp] theorem psnd_neg (n : Nat) (a : ((HomotopyPullback f g).obj n).G) :
    psnd f g n (-a) = -psnd f g n a := by cases n <;> rfl
@[simp] theorem pthd_neg (n : Nat) (a : ((HomotopyPullback f g).obj n).G) :
    pthd f g n (-a) = -pthd f g n a := by cases n <;> rfl
@[simp] theorem pfst_zero (n : Nat) : pfst f g n 0 = 0 := by cases n <;> rfl
@[simp] theorem psnd_zero (n : Nat) : psnd f g n 0 = 0 := by cases n <;> rfl
@[simp] theorem pthd_zero (n : Nat) : pthd f g n 0 = 0 := by cases n <;> rfl

@[simp] theorem pfst_d (n : Nat) (z : ((HomotopyPullback f g).obj (n + 1)).G) :
    pfst f g n (((HomotopyPullback f g).d n).toFun z) = (C.d n).toFun (pfst f g (n + 1) z) := by
  cases n <;> rfl
@[simp] theorem psnd_d (n : Nat) (z : ((HomotopyPullback f g).obj (n + 1)).G) :
    psnd f g n (((HomotopyPullback f g).d n).toFun z) = (E.d n).toFun (psnd f g (n + 1) z) := by
  cases n <;> rfl
@[simp] theorem pthd_d (n : Nat) (z : ((HomotopyPullback f g).obj (n + 1)).G) :
    pthd f g n (((HomotopyPullback f g).d n).toFun z) =
      (f.map (n + 1)).toFun (pfst f g (n + 1) z) + -(g.map (n + 1)).toFun (psnd f g (n + 1) z) +
        -(D.d (n + 1)).toFun (pthd f g (n + 1) z) := by
  cases n <;> rfl

theorem pext (n : Nat) (a b : ((HomotopyPullback f g).obj n).G)
    (h1 : pfst f g n a = pfst f g n b) (h2 : psnd f g n a = psnd f g n b)
    (h3 : pthd f g n a = pthd f g n b) : a = b := by
  cases n with
  | zero => exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
  | succ m => exact Prod.ext h1 (Prod.ext h2 h3)

theorem pcyc_iff (n : Nat) (t : ((HomotopyPullback f g).obj n).G) :
    IsCycle (HomotopyPullback f g) n t ↔
      IsCycle C n (pfst f g n t) ∧ IsCycle E n (psnd f g n t) ∧
      (f.map n).toFun (pfst f g n t) + -(g.map n).toFun (psnd f g n t) =
        (D.d n).toFun (pthd f g n t) := by
  cases n with
  | zero => exact ⟨fun _ => ⟨trivial, trivial, t.2⟩, fun _ => trivial⟩
  | succ m =>
    constructor
    · intro h
      have h' : ((HomotopyPullback f g).d m).toFun t = 0 := h
      have h1 := congrArg (pfst f g m) h'
      have h2 := congrArg (psnd f g m) h'
      have h3 := congrArg (pthd f g m) h'
      rw [pfst_d, pfst_zero] at h1
      rw [psnd_d, psnd_zero] at h2
      rw [pthd_d, pthd_zero] at h3
      exact ⟨h1, h2, (add_neg_eq_zero).1 h3⟩
    · rintro ⟨h1, h2, h3⟩
      have h1' : (C.d m).toFun (pfst f g (m + 1) t) = 0 := h1
      have h2' : (E.d m).toFun (psnd f g (m + 1) t) = 0 := h2
      show ((HomotopyPullback f g).d m).toFun t = 0
      apply pext f g m
      · rw [pfst_d, pfst_zero]; exact h1'
      · rw [psnd_d, psnd_zero]; exact h2'
      · rw [pthd_d, pthd_zero]; exact (add_neg_eq_zero).2 h3

def pmk : (n : Nat) → (c : (C.obj n).G) → (e : (E.obj n).G) → (y : (D.obj (n + 1)).G) →
    (f.map n).toFun c + -(g.map n).toFun e = (D.d n).toFun y → ((HomotopyPullback f g).obj n).G
  | 0, c, e, y, h => ⟨(c, e, y), h⟩
  | _ + 1, c, e, y, _ => (c, e, y)

theorem pmk_fst (n : Nat) (c e y h) : pfst f g n (pmk f g n c e y h) = c := by cases n <;> rfl
theorem pmk_snd (n : Nat) (c e y h) : psnd f g n (pmk f g n c e y h) = e := by cases n <;> rfl
theorem pmk_thd (n : Nat) (c e y h) : pthd f g n (pmk f g n c e y h) = y := by cases n <;> rfl

theorem exists_pcyc (n : Nat) (c : (C.obj n).G) (e : (E.obj n).G) (y : (D.obj (n + 1)).G)
    (hc : IsCycle C n c) (he : IsCycle E n e)
    (h : (f.map n).toFun c + -(g.map n).toFun e = (D.d n).toFun y) :
    ∃ t : Cycle (HomotopyPullback f g) n,
      pfst f g n t.1 = c ∧ psnd f g n t.1 = e ∧ pthd f g n t.1 = y := by
  refine ⟨⟨pmk f g n c e y h, (pcyc_iff f g n _).2 ⟨?_, ?_, ?_⟩⟩,
    pmk_fst f g n c e y h, pmk_snd f g n c e y h, pmk_thd f g n c e y h⟩
  · rw [pmk_fst]; exact hc
  · rw [pmk_snd]; exact he
  · rw [pmk_fst, pmk_snd, pmk_thd]; exact h

def ptrip (n : Nat) (c : (C.obj (n + 1)).G) (e : (E.obj (n + 1)).G) (y : (D.obj (n + 1 + 1)).G) :
    ((HomotopyPullback f g).obj (n + 1)).G := (c, e, y)

@[simp] theorem ptrip_fst (n : Nat) (c e y) : pfst f g (n + 1) (ptrip f g n c e y) = c := rfl
@[simp] theorem ptrip_snd (n : Nat) (c e y) : psnd f g (n + 1) (ptrip f g n c e y) = e := rfl
@[simp] theorem ptrip_thd (n : Nat) (c e y) : pthd f g (n + 1) (ptrip f g n c e y) = y := rfl

theorem proj2_apply (n : Nat) (t : ((HomotopyPullback f g).obj n).G) :
    ((homotopyPullbackProj2 f g).map n).toFun t = psnd f g n t := by cases n <;> rfl

end PB

theorem conn_mk {C D : ChainCpx} (f : ChainMap C D) (n : Nat) (w : Cycle D (n + 1)) :
    ∃ s : Cycle (HomotopyPullback f (zeroToChainMap D)) n,
      connectingMap f n (Quot.mk _ w) = Quot.mk _ s ∧
      pfst f (zeroToChainMap D) n s.1 = 0 ∧ pthd f (zeroToChainMap D) n s.1 = w.1 := by
  obtain ⟨yv, hy⟩ := w
  cases n with
  | zero => exact ⟨_, rfl, rfl, rfl⟩
  | succ m => exact ⟨_, rfl, rfl, rfl⟩

theorem fib_fst_bd {C D : ChainCpx} (f : ChainMap C D)
    (hinj : ∀ n, Function.Injective (homologyMap f n))
    (n : Nat) (t : Cycle (HomotopyPullback f (zeroToChainMap D)) n) :
    ∃ c' : (C.obj (n + 1)).G, (C.d n).toFun c' = pfst f (zeroToChainMap D) n t.1 := by
  obtain ⟨hc, -, h⟩ := (pcyc_iff f (zeroToChainMap D) n t.1).1 t.2
  rw [z_apply, neg_zero, add_zero] at h
  have key : (Quot.mk _ ⟨_, hc⟩ : Homology C n) = Quot.mk _ ⟨0, cyc_zero C n⟩ := by
    apply hinj n
    exact (homol_eq (C := D) _ _).2 ⟨pthd f (zeroToChainMap D) n t.1, by simpa using h.symm⟩
  obtain ⟨c', hc'⟩ := (homol_eq _ _).1 key
  exact ⟨c', by simpa using hc'⟩

theorem fib_y_cyc {C D : ChainCpx} (f : ChainMap C D) (n : Nat)
    (t : Cycle (HomotopyPullback f (zeroToChainMap D)) n) (c' : (C.obj (n + 1)).G)
    (hc' : (C.d n).toFun c' = pfst f (zeroToChainMap D) n t.1) :
    IsCycle D (n + 1) (pthd f (zeroToChainMap D) n t.1 + -(f.map (n + 1)).toFun c') := by
  obtain ⟨-, -, h⟩ := (pcyc_iff f (zeroToChainMap D) n t.1).1 t.2
  rw [z_apply, neg_zero, add_zero] at h
  show (D.d n).toFun _ = 0
  rw [hom_add, hom_neg, f.comm n c', hc', h, add_neg_cancel]

theorem L4a {C D : ChainCpx} (f : ChainMap C D) :
    IsChainPiMono f ↔ ∀ n : Nat, Function.Surjective (connectingMap f n) := by
  constructor
  · intro hinj n X
    obtain ⟨t, rfl⟩ := Quot.exists_rep X
    obtain ⟨c', hc'⟩ := fib_fst_bd f hinj n t
    have hy' := fib_y_cyc f n t c' hc'
    obtain ⟨s, hs, hs1, hs3⟩ := conn_mk f n ⟨_, hy'⟩
    refine ⟨Quot.mk _ ⟨_, hy'⟩, ?_⟩
    rw [hs]
    apply (homol_eq (C := HomotopyPullback f (zeroToChainMap D)) _ _).2
    refine ⟨ptrip f (zeroToChainMap D) n (-c') 0 0, ?_⟩
    apply pext f (zeroToChainMap D) n
    · simp only [pfst_d, ptrip_fst, pfst_add, pfst_neg, hs1, hom_neg, hc', zero_add]
    · rfl
    · simp only [pthd_d, ptrip_fst, ptrip_snd, ptrip_thd, pthd_add, pthd_neg, hs3, z_apply,
        hom_neg, hom_zero, neg_zero, add_zero]
      abel
  · intro hsurj n X Y hXY
    obtain ⟨a, rfl⟩ := Quot.exists_rep X
    obtain ⟨b, rfl⟩ := Quot.exists_rep Y
    obtain ⟨y, hy⟩ := (homol_eq (C := D) _ _).1 hXY
    dsimp only at hy
    obtain ⟨t, ht1, -, -⟩ := exists_pcyc f (zeroToChainMap D) n (a.1 + -b.1) PUnit.unit y
      (cyc_sub _ _ _ _ a.2 b.2) (cyc_unit n)
      (by rw [z_apply_unit, neg_zero, add_zero, hom_add, hom_neg]; exact hy.symm)
    obtain ⟨W, hW⟩ := hsurj n (Quot.mk _ t)
    obtain ⟨w, rfl⟩ := Quot.exists_rep W
    obtain ⟨s, hs, hs1, -⟩ := conn_mk f n w
    rw [hs] at hW
    obtain ⟨z, hz⟩ := (homol_eq (C := HomotopyPullback f (zeroToChainMap D)) _ _).1 hW
    have e1 := congrArg (pfst f (zeroToChainMap D) n) hz
    simp only [pfst_d, pfst_succ, pfst_add, pfst_neg, hs1, ht1, zero_add] at e1
    apply (homol_eq (C := C) _ _).2
    exact ⟨-z.1, by rw [hom_neg, e1]; abel⟩

theorem L4b_to {C D : ChainCpx} (f : ChainMap C D) (hT : IsChainNegOneTrunc f) (n : Nat) :
    Subsingleton (Homology (HomotopyFiber f) n) := by
  have hinj : ∀ n, Function.Injective (homologyMap f n) := fun n => by
    cases n with
    | zero => exact hT.1
    | succ m => exact (hT.2 m).1
  have key : ∀ t : Cycle (HomotopyPullback f (zeroToChainMap D)) n,
      (Quot.mk _ t : Homology (HomotopyPullback f (zeroToChainMap D)) n) =
        Quot.mk _ (⟨0, cyc_zero _ n⟩ : Cycle (HomotopyPullback f (zeroToChainMap D)) n) := by
    intro t
    obtain ⟨c', hc'⟩ := fib_fst_bd f hinj n t
    have hy' := fib_y_cyc f n t c' hc'
    obtain ⟨X, hX⟩ := (hT.2 n).2 (Quot.mk _ ⟨_, hy'⟩)
    obtain ⟨c'', rfl⟩ := Quot.exists_rep X
    obtain ⟨w, hw⟩ := (homol_eq (C := D) _ _).1 hX
    dsimp only at hw
    have hc'' : (C.d n).toFun c''.1 = 0 := c''.2
    apply (homol_eq (C := HomotopyPullback f (zeroToChainMap D)) _ _).2
    refine ⟨ptrip f (zeroToChainMap D) n (c' + c''.1) 0 w, ?_⟩
    apply pext f (zeroToChainMap D) n
    · simp only [pfst_d, ptrip_fst, hom_add, hc', hc'', pfst_add, pfst_neg, pfst_zero,
        neg_zero, add_zero]
    · rfl
    · simp only [pthd_d, ptrip_fst, ptrip_snd, ptrip_thd, z_apply, hom_add, hw, pthd_add,
        pthd_neg, pthd_zero, neg_zero, add_zero]
      abel
  show Subsingleton (Homology (HomotopyPullback f (zeroToChainMap D)) n)
  exact ⟨fun x y => by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    rw [key a, key b]⟩

theorem L4b_from {C D : ChainCpx} (f : ChainMap C D)
    (hS : ∀ n, Subsingleton (Homology (HomotopyFiber f) n)) : IsChainNegOneTrunc f := by
  have hinj : ∀ n, Function.Injective (homologyMap f n) := by
    intro n X Y hXY
    obtain ⟨a, rfl⟩ := Quot.exists_rep X
    obtain ⟨b, rfl⟩ := Quot.exists_rep Y
    obtain ⟨y, hy⟩ := (homol_eq (C := D) _ _).1 hXY
    dsimp only at hy
    obtain ⟨t, ht1, -, -⟩ := exists_pcyc f (zeroToChainMap D) n (a.1 + -b.1) PUnit.unit y
      (cyc_sub _ _ _ _ a.2 b.2) (cyc_unit n)
      (by rw [z_apply_unit, neg_zero, add_zero, hom_add, hom_neg]; exact hy.symm)
    have h0 : (Quot.mk _ t : Homology (HomotopyPullback f (zeroToChainMap D)) n) =
        Quot.mk _ (⟨0, cyc_zero _ n⟩ : Cycle (HomotopyPullback f (zeroToChainMap D)) n) :=
      @Subsingleton.elim _ (hS n) _ _
    obtain ⟨z, hz⟩ := (homol_eq (C := HomotopyPullback f (zeroToChainMap D)) _ _).1 h0
    have e1 := congrArg (pfst f (zeroToChainMap D) n) hz
    simp only [pfst_d, pfst_succ, pfst_add, pfst_neg, pfst_zero, ht1, neg_zero,
      add_zero] at e1
    exact (homol_eq (C := C) _ _).2 ⟨_, e1⟩
  refine ⟨hinj 0, fun n => ⟨hinj (n + 1), ?_⟩⟩
  intro Y
  obtain ⟨y, rfl⟩ := Quot.exists_rep Y
  have hy : (D.d n).toFun y.1 = 0 := y.2
  obtain ⟨t, ht1, -, ht3⟩ := exists_pcyc f (zeroToChainMap D) n 0 PUnit.unit y.1
    (cyc_zero _ n) (cyc_unit n) (by rw [hom_zero, z_apply_unit, neg_zero, add_zero, hy])
  have h0 : (Quot.mk _ t : Homology (HomotopyPullback f (zeroToChainMap D)) n) =
      Quot.mk _ (⟨0, cyc_zero _ n⟩ : Cycle (HomotopyPullback f (zeroToChainMap D)) n) :=
    @Subsingleton.elim _ (hS n) _ _
  obtain ⟨z, hz⟩ := (homol_eq (C := HomotopyPullback f (zeroToChainMap D)) _ _).1 h0
  have e1 := congrArg (pfst f (zeroToChainMap D) n) hz
  have e3 := congrArg (pthd f (zeroToChainMap D) n) hz
  simp only [pfst_d, pfst_succ, pfst_add, pfst_neg, pfst_zero, ht1, neg_zero, add_zero] at e1
  simp only [pthd_d, pfst_succ, psnd_succ, pthd_succ, pthd_add, pthd_neg, pthd_zero, ht3,
    z_apply, neg_zero, add_zero] at e3
  refine ⟨Quot.mk _ ⟨z.1, e1⟩, ?_⟩
  apply (homol_eq (C := D) _ _).2
  refine ⟨z.2.2, ?_⟩
  dsimp only
  rw [← e3]
  abel

theorem L4c_from {C D : ChainCpx} (f : ChainMap C D) (hT : IsChainNegOneTrunc f)
    (E : ChainCpx) (g : ChainMap E D) : IsChainPiMono (homotopyPullbackProj2 f g) := by
  intro n X Y hXY
  obtain ⟨a, rfl⟩ := Quot.exists_rep X
  obtain ⟨b, rfl⟩ := Quot.exists_rep Y
  obtain ⟨z, hz⟩ := (homol_eq (C := E) _ _).1 hXY
  simp only [proj2_apply] at hz
  obtain ⟨ha1, -, ha3⟩ := (pcyc_iff f g n a.1).1 a.2
  obtain ⟨hb1, -, hb3⟩ := (pcyc_iff f g n b.1).1 b.2
  have hS := L4b_to f hT n
  obtain ⟨s, hs1, -, hs3⟩ := exists_pcyc f (zeroToChainMap D) n
    (pfst f g n a.1 + -pfst f g n b.1) PUnit.unit
    (pthd f g n a.1 + -pthd f g n b.1 + (g.map (n + 1)).toFun z)
    (cyc_sub _ _ _ _ ha1 hb1) (cyc_unit n) (by
      simp only [z_apply_unit, neg_zero, add_zero, hom_add, hom_neg]
      rw [← ha3, ← hb3, g.comm n z, hz]
      simp only [hom_add, hom_neg]
      abel)
  have h0 : (Quot.mk _ s : Homology (HomotopyPullback f (zeroToChainMap D)) n) =
      Quot.mk _ (⟨0, cyc_zero _ n⟩ : Cycle (HomotopyPullback f (zeroToChainMap D)) n) :=
    @Subsingleton.elim _ hS _ _
  obtain ⟨Z, hZ⟩ := (homol_eq (C := HomotopyPullback f (zeroToChainMap D)) _ _).1 h0
  have e1 := congrArg (pfst f (zeroToChainMap D) n) hZ
  have e3 := congrArg (pthd f (zeroToChainMap D) n) hZ
  simp only [pfst_d, pfst_succ, pfst_add, pfst_neg, pfst_zero, hs1, neg_zero, add_zero] at e1
  simp only [pthd_d, pfst_succ, psnd_succ, pthd_succ, pthd_add, pthd_neg, pthd_zero, hs3,
    z_apply, neg_zero, add_zero] at e3
  apply (homol_eq (C := HomotopyPullback f g) _ _).2
  refine ⟨ptrip f g n Z.1 z Z.2.2, ?_⟩
  apply pext f g n
  · simp only [pfst_d, ptrip_fst, pfst_add, pfst_neg]
    exact e1
  · simp only [psnd_d, ptrip_snd, psnd_add, psnd_neg]
    exact hz
  · simp only [pthd_d, ptrip_fst, ptrip_snd, ptrip_thd, pthd_add, pthd_neg]
    calc (f.map (n + 1)).toFun Z.1 + -(g.map (n + 1)).toFun z + -(D.d (n + 1)).toFun Z.2.2
        = ((f.map (n + 1)).toFun Z.1 + -(D.d (n + 1)).toFun Z.2.2) +
            -(g.map (n + 1)).toFun z := by abel
      _ = pthd f g n a.1 + -pthd f g n b.1 := by rw [e3]; abel

theorem L4c_to {C D : ChainCpx} (f : ChainMap C D)
    (h : ∀ (E : ChainCpx) (g : ChainMap E D), IsChainPiMono (homotopyPullbackProj2 f g)) :
    IsChainNegOneTrunc f := by
  apply L4b_from f
  intro n
  have hi := h zeroChainCpx (zeroToChainMap D) n
  exact ⟨fun x y => hi (@Subsingleton.elim _ (homZeroSub n) _ _)⟩

/-! ### The counterexample `0 → K(ℤ/2, ·)` -/

def boolAb : AbGroup where
  G := Bool
  zero := false
  add := fun a b => cond a (!b) b
  neg := fun a => a
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl

def boolCpx : ChainCpx where
  obj := fun _ => boolAb
  d := fun _ => { toFun := fun _ => false, map_zero := rfl, map_add := fun _ _ => rfl }
  dd := fun _ _ => rfl

theorem part5 : ∀ m : Nat, ∃ D : ChainCpx,
      IsChainPiMono (zeroToChainMap D) ∧
      ¬ IsChainNegOneTrunc (zeroToChainMap D) ∧
      ¬ Subsingleton (Homology (HomotopyFiber (zeroToChainMap D)) m) ∧
      ¬ IsChainPiMono (homotopyPullbackProj2 (zeroToChainMap D) (zeroToChainMap D)) := by
  intro m
  have hns : ¬ Subsingleton (Homology (HomotopyFiber (zeroToChainMap boolCpx)) m) := by
    intro hS
    obtain ⟨t, -, -, ht3⟩ := exists_pcyc (zeroToChainMap boolCpx) (zeroToChainMap boolCpx) m
      PUnit.unit PUnit.unit true (cyc_unit m) (cyc_unit m) rfl
    have h0 : (Quot.mk _ t : Homology (HomotopyPullback (zeroToChainMap boolCpx)
        (zeroToChainMap boolCpx)) m) =
        Quot.mk _ (⟨0, cyc_zero _ m⟩ : Cycle (HomotopyPullback (zeroToChainMap boolCpx)
          (zeroToChainMap boolCpx)) m) := @Subsingleton.elim _ hS _ _
    obtain ⟨z, hz⟩ := (homol_eq (C := HomotopyPullback (zeroToChainMap boolCpx)
      (zeroToChainMap boolCpx)) _ _).1 h0
    have e3 := congrArg (pthd (zeroToChainMap boolCpx) (zeroToChainMap boolCpx) m) hz
    rw [pthd_d, pthd_add, pthd_neg, pthd_zero, ht3] at e3
    exact Bool.false_ne_true e3
  refine ⟨boolCpx, ?_, fun h => hns (L4b_to _ h m), hns, ?_⟩
  · intro n X Y _
    exact @Subsingleton.elim _ (homZeroSub n) X Y
  · intro h
    apply hns
    exact ⟨fun x y => h m (@Subsingleton.elim _ (homZeroSub m) _ _)⟩

end OMA.P_mo_51649

open OMA.P_mo_51649

theorem OMA.solution : type_of% @OMA.S_mo_51649.main := by
  refine ⟨fun C X Y F => ⟨part1a F, part1b F, fun hF Z J U => proj2_trunc (J.app U) (hF U)⟩,
    fun C X Y F => part2 F, part3,
    fun C D f => ⟨L4a f, ⟨L4b_to f, L4b_from f⟩, ⟨L4c_to f, fun h E g => L4c_from f h E g⟩⟩,
    part5⟩
