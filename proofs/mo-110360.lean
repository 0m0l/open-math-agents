import OMAStatements.S_mo_110360
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_110360

namespace OMA.P_mo_110360

instance instAdd (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance instZero (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance instNeg (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩

instance instACG (A : AbGroup) : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma ag_add (A : AbGroup) (a b : A.Carrier) : A.add a b = a + b := rfl
@[simp] lemma ag_neg (A : AbGroup) (a : A.Carrier) : A.neg a = -a := rfl
@[simp] lemma ag_zero (A : AbGroup) : A.zero = (0 : A.Carrier) := rfl

def hom' {A B : AbGroup} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

@[simp] lemma hom_add {A B : AbGroup} (f : AbHom A B) (a b : A.Carrier) :
    f.toFun (a + b) = f.toFun a + f.toFun b := f.map_add a b
@[simp] lemma hom_neg {A B : AbGroup} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (-a) = -f.toFun a := (hom' f).map_neg a
@[simp] lemma hom_zero {A B : AbGroup} (f : AbHom A B) :
    f.toFun 0 = 0 := (hom' f).map_zero

lemma p2_add (A B : AbGroup) (p q : (prodAb2 A B).Carrier) :
    (prodAb2 A B).add p q = (A.add p.1 q.1, B.add p.2 q.2) := rfl
lemma p2_neg (A B : AbGroup) (p : (prodAb2 A B).Carrier) :
    (prodAb2 A B).neg p = (A.neg p.1, B.neg p.2) := rfl
lemma p2_zero (A B : AbGroup) :
    (prodAb2 A B).zero = (A.zero, B.zero) := rfl
@[simp] lemma p2_fst (A B : AbGroup) (p q : (prodAb2 A B).Carrier) : (p + q).1 = p.1 + q.1 := rfl
@[simp] lemma p2_snd (A B : AbGroup) (p q : (prodAb2 A B).Carrier) : (p + q).2 = p.2 + q.2 := rfl
@[simp] lemma p2_nfst (A B : AbGroup) (p : (prodAb2 A B).Carrier) : (-p).1 = -p.1 := rfl
@[simp] lemma p2_nsnd (A B : AbGroup) (p : (prodAb2 A B).Carrier) : (-p).2 = -p.2 := rfl
@[simp] lemma p2_zfst (A B : AbGroup) : (0 : (prodAb2 A B).Carrier).1 = 0 := rfl
@[simp] lemma p2_zsnd (A B : AbGroup) : (0 : (prodAb2 A B).Carrier).2 = 0 := rfl
@[simp] lemma cp_add (F : Nat → AbGroup) (x y : (coprodAb F).Carrier) (n : Nat) :
    (x + y).1 n = x.1 n + y.1 n := rfl
@[simp] lemma cp_neg (F : Nat → AbGroup) (x : (coprodAb F).Carrier) (n : Nat) :
    (-x).1 n = -x.1 n := rfl
@[simp] lemma cp_zero (F : Nat → AbGroup) (n : Nat) :
    (0 : (coprodAb F).Carrier).1 n = 0 := rfl
@[simp] lemma pp_add (F : Nat → AbGroup) (x y : (prodAb F).Carrier) (n : Nat) :
    (x + y) n = x n + y n := rfl
@[simp] lemma pp_neg (F : Nat → AbGroup) (x : (prodAb F).Carrier) (n : Nat) :
    (-x) n = -x n := rfl
@[simp] lemma pp_zero (F : Nat → AbGroup) (n : Nat) :
    (0 : (prodAb F).Carrier) n = 0 := rfl

@[simp] lemma cast_self (X : ChainComplex) {k : Int} (h : k = k) (a : (X.obj k).Carrier) :
    castDeg X h a = a := rfl
@[simp] lemma cast_cast (X : ChainComplex) {k1 k2 k3 : Int} (h1 : k1 = k2) (h2 : k2 = k3)
    (a : (X.obj k1).Carrier) : castDeg X h2 (castDeg X h1 a) = castDeg X (h1.trans h2) a := by
  cases h1; cases h2; rfl
@[simp] lemma cast_add (X : ChainComplex) {k1 k2 : Int} (h : k1 = k2) (a b : (X.obj k1).Carrier) :
    castDeg X h (a + b) = castDeg X h a + castDeg X h b := by cases h; rfl
@[simp] lemma cast_neg (X : ChainComplex) {k1 k2 : Int} (h : k1 = k2) (a : (X.obj k1).Carrier) :
    castDeg X h (-a) = -castDeg X h a := by cases h; rfl
@[simp] lemma cast_zero (X : ChainComplex) {k1 k2 : Int} (h : k1 = k2) :
    castDeg X h (0 : (X.obj k1).Carrier) = 0 := by cases h; rfl
@[simp] lemma cast_d (X : ChainComplex) {k1 k2 : Int} (h : k1 = k2) (a : (X.obj k1).Carrier) :
    (X.d k2).toFun (castDeg X h a) = castDeg X (congrArg (· + 1) h) ((X.d k1).toFun a) := by
  cases h; rfl
@[simp] lemma cast_map {X Y : ChainComplex} (f : ChainMap X Y) {k1 k2 : Int} (h : k1 = k2)
    (a : (X.obj k1).Carrier) :
    (f.f k2).toFun (castDeg X h a) = castDeg Y h ((f.f k1).toFun a) := by
  cases h; rfl
lemma cast_cone {X Y : ChainComplex} (f : ChainMap X Y) {k1 k2 : Int} (h : k1 = k2)
    (p : ((cone f).obj k1).Carrier) :
    castDeg (cone f) h p = (castDeg X (congrArg (· + 1) h) p.1, castDeg Y h p.2) := by
  cases h; rfl
lemma cast_fib {X Y : ChainComplex} (f : ChainMap X Y) {k1 k2 : Int} (h : k1 = k2)
    (p : ((fib f).obj k1).Carrier) :
    castDeg (fib f) h p = (castDeg X h p.1, castDeg Y (congrArg (· - 1) h) p.2) := by
  cases h; rfl
lemma cast_prodC (F : Nat → ChainComplex) {k1 k2 : Int} (h : k1 = k2)
    (x : ((prodComplex F).obj k1).Carrier) (n : Nat) :
    castDeg (prodComplex F) h x n = castDeg (F n) h (x n) := by
  cases h; rfl

lemma cast_prodC' (F : Nat → ChainComplex) {k1 k2 : Int} (h : k1 = k2)
    (x : ((prodComplex F).obj k1).Carrier) :
    castDeg (prodComplex F) h x = fun n => castDeg (F n) h (x n) := by
  cases h; rfl

lemma pc_add (F : Nat → ChainComplex) (k : Int) (x y : ((prodComplex F).obj k).Carrier) (n : Nat) :
    ((prodComplex F).obj k).add x y n = ((F n).obj k).add (x n) (y n) := rfl
lemma pc_neg (F : Nat → ChainComplex) (k : Int) (x : ((prodComplex F).obj k).Carrier) (n : Nat) :
    ((prodComplex F).obj k).neg x n = ((F n).obj k).neg (x n) := rfl
lemma pc_d (F : Nat → ChainComplex) (k : Int) (x : ((prodComplex F).obj k).Carrier) (n : Nat) :
    ((prodComplex F).d k).toFun x n = ((F n).d k).toFun (x n) := rfl
lemma hs_apply (X : InverseTower) (k : Int) (x : ((prodComplex X.obj).obj k).Carrier) (n : Nat) :
    ((holimShiftMap X).f k).toFun x n =
      ((X.obj n).obj k).add (x n) (((X.obj n).obj k).neg (((X.trans n).f k).toFun (x (n + 1)))) := rfl
lemma pcm_apply {F G : Nat → ChainComplex} (u : ∀ n : Nat, ChainMap (F n) (G n)) (k : Int)
    (x : ((prodComplex F).obj k).Carrier) (n : Nat) :
    ((prodChainMap u).f k).toFun x n = ((u n).f k).toFun (x n) := rfl

/-! Part 1a -/
def fubCone {A B C D : ChainComplex} (f : ChainMap A B) (g : ChainMap C D)
    (α : ChainMap A C) (β : ChainMap B D)
    (hsq : ∀ (k : Int) (a : (A.obj k).Carrier),
      (g.f k).toFun ((α.f k).toFun a) = (β.f k).toFun ((f.f k).toFun a)) :
    ChainIso (cone (coneMap f g α β hsq)) (cone (coneMap α β f g (fun k a => (hsq k a).symm))) where
  toMap :=
    { f := fun k => ⟨fun p => ((-p.1.1, p.2.1), (p.1.2, p.2.2)), fun p q => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only [cone, prodAb2] <;> simp only [ag_add, ag_neg, ag_zero, neg_neg] <;> abel⟩
      comm := fun k p => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
          dsimp only [cone, coneMap, prodAb2] <;> simp only [ag_add, ag_neg, ag_zero, hom_add, hom_neg, hom_zero, hsq] <;> abel }
  invMap :=
    { f := fun k => ⟨fun p => ((-p.1.1, p.2.1), (p.1.2, p.2.2)), fun p q => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only [cone, prodAb2] <;> simp only [ag_add, ag_neg, ag_zero, neg_neg] <;> abel⟩
      comm := fun k p => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
          dsimp only [cone, coneMap, prodAb2] <;> simp only [ag_add, ag_neg, ag_zero, hom_add, hom_neg, hom_zero, hsq] <;> abel }
  left_inv := fun k p => by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only [cone, prodAb2] <;> simp only [ag_add, ag_neg, ag_zero, neg_neg]
  right_inv := fun k p => by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only [cone, prodAb2] <;> simp only [ag_add, ag_neg, ag_zero, neg_neg]

/-! Part 1b -/
def fubFib {A B C D : ChainComplex} (f : ChainMap A B) (g : ChainMap C D)
    (α : ChainMap A C) (β : ChainMap B D)
    (hsq : ∀ (k : Int) (a : (A.obj k).Carrier),
      (g.f k).toFun ((α.f k).toFun a) = (β.f k).toFun ((f.f k).toFun a)) :
    ChainIso (cone (fibMap f g α β hsq)) (fib (coneMap α β f g (fun k a => (hsq k a).symm))) where
  toMap :=
    { f := fun k => ⟨fun p => ((p.1.1, p.2.1),
          (-(castDeg B (by omega : k + 1 - 1 = k - 1 + 1) p.1.2), p.2.2)), fun p q => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
          dsimp only [cone, fib, prodAb2] <;> simp only [ag_add, ag_neg, ag_zero, cast_add, cast_neg] <;> abel⟩
      comm := fun k p => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
          simp only [fib, cast_cone] <;>
          dsimp only [cone, coneMap, fibMap, prodAb2] <;>
          simp only [ag_add, ag_neg, ag_zero, hom_add, hom_neg, hom_zero, hsq, cast_add, cast_neg,
            cast_zero, cast_cast, cast_self, cast_d, cast_map, neg_neg, neg_add_rev] <;> abel }
  invMap :=
    { f := fun k => ⟨fun q => ((q.1.1, -(castDeg B (by omega : k - 1 + 1 = k + 1 - 1) q.2.1)),
          (q.1.2, q.2.2)), fun p q => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
          dsimp only [cone, fib, prodAb2] <;> simp only [ag_add, ag_neg, ag_zero, cast_add, cast_neg] <;> abel⟩
      comm := fun k p => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
          simp only [fib, cast_cone] <;>
          dsimp only [cone, coneMap, fibMap, prodAb2] <;>
          simp only [ag_add, ag_neg, ag_zero, hom_add, hom_neg, hom_zero, hsq, cast_add, cast_neg,
            cast_zero, cast_cast, cast_self, cast_d, cast_map, neg_neg, neg_add_rev] <;> abel }
  left_inv := fun k p => by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only [cone, fib, prodAb2] <;>
      simp only [ag_neg, cast_neg, cast_cast, cast_self, neg_neg]
  right_inv := fun k p => by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only [cone, fib, prodAb2] <;>
      simp only [ag_neg, cast_neg, cast_cast, cast_self, neg_neg]

/-! Part 2a -/
def idIso (X : ChainComplex) : ChainIso X X where
  toMap := ChainMap.id X
  invMap := ChainMap.id X
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

def cmap {F G : Nat → AbGroup} (φ : ∀ n, (F n).Carrier → (G n).Carrier)
    (h0 : ∀ n, φ n (F n).zero = (G n).zero) (x : (coprodAb F).Carrier) : (coprodAb G).Carrier :=
  ⟨fun n => φ n (x.1 n), by
    obtain ⟨N, hN⟩ := x.2
    exact ⟨N, fun n hn => (congrArg (φ n) (hN n hn)).trans (h0 n)⟩⟩

def cpair {F G : Nat → AbGroup} (x : (coprodAb F).Carrier) (y : (coprodAb G).Carrier) :
    (coprodAb (fun n => prodAb2 (F n) (G n))).Carrier :=
  ⟨fun n => (x.1 n, y.1 n), by
    obtain ⟨N, hN⟩ := x.2
    obtain ⟨M, hM⟩ := y.2
    exact ⟨max N M, fun n hn => Prod.ext (hN n (le_trans (le_max_left N M) hn))
      (hM n (le_trans (le_max_right N M) hn))⟩⟩

def hocoZ {X Y : DirectTower} (U : DirectTowerMap X Y) :
    ChainIso (hocolim (coneDirectTower U)) (cone (hocolimMap U)) where
  toMap :=
    { f := fun k => ⟨fun z =>
          ((((coprodComplex X.obj).obj (k + 1 + 1)).neg
              (cmap (fun n (p : ((cone (U.u n)).obj (k + 1)).Carrier) => p.1) (fun _ => rfl) z.1),
            cmap (fun n (p : ((cone (U.u n)).obj k).Carrier) => p.1) (fun _ => rfl) z.2),
           (cmap (fun n (p : ((cone (U.u n)).obj (k + 1)).Carrier) => p.2) (fun _ => rfl) z.1,
            cmap (fun n (p : ((cone (U.u n)).obj k).Carrier) => p.2) (fun _ => rfl) z.2)),
        fun p q => by
          refine Prod.ext (Prod.ext (Subtype.ext (funext fun n => ?_)) (Subtype.ext (funext fun n => ?_)))
            (Prod.ext (Subtype.ext (funext fun n => ?_)) (Subtype.ext (funext fun n => ?_))) <;>
          dsimp only [instNeg, instAdd, instZero, hocolim, coneDirectTower, cone, coprodComplex, coprodAb, prodAb2, cmap] <;>
          simp only [ag_add, ag_neg, ag_zero] <;> abel⟩
      comm := fun k z => by
        refine Prod.ext (Prod.ext (Subtype.ext (funext fun n => ?_)) (Subtype.ext (funext fun n => ?_)))
            (Prod.ext (Subtype.ext (funext fun n => ?_)) (Subtype.ext (funext fun n => ?_))) <;>
        cases n <;>
        dsimp only [instNeg, instAdd, instZero, hocolim, hocolimMap, hocolimShiftMap, coprodChainMap, coneDirectTower, cone,
          coneMap, coprodComplex, coprodAb, prodAb2, cmap] <;>
        simp only [ag_add, ag_neg, ag_zero, hom_add, hom_neg, hom_zero, neg_neg, neg_add_rev] <;> abel }
  invMap :=
    { f := fun k => ⟨fun w =>
          (cpair (((coprodComplex X.obj).obj (k + 1 + 1)).neg w.1.1) w.2.1, cpair w.1.2 w.2.2),
        fun p q => by
          refine Prod.ext (Subtype.ext (funext fun n => ?_)) (Subtype.ext (funext fun n => ?_)) <;>
          dsimp only [instNeg, instAdd, instZero, hocolim, coneDirectTower, cone, coprodComplex, coprodAb, prodAb2, cpair] <;>
          refine Prod.ext ?_ ?_ <;>
          simp only [ag_add, ag_neg, ag_zero] <;> abel⟩
      comm := fun k z => by
        refine Prod.ext (Subtype.ext (funext fun n => ?_)) (Subtype.ext (funext fun n => ?_)) <;>
        cases n <;>
        dsimp only [instNeg, instAdd, instZero, hocolim, hocolimMap, hocolimShiftMap, coprodChainMap, coneDirectTower, cone,
          coneMap, coprodComplex, coprodAb, prodAb2, cpair] <;>
        refine Prod.ext ?_ ?_ <;>
        simp only [ag_add, ag_neg, ag_zero, hom_add, hom_neg, hom_zero, neg_neg, neg_add_rev] <;> abel }
  left_inv := fun k z => by
    refine Prod.ext (Subtype.ext (funext fun n => ?_)) (Subtype.ext (funext fun n => ?_)) <;>
    dsimp only [instNeg, instAdd, instZero, hocolim, coneDirectTower, cone, coprodComplex, coprodAb, prodAb2, cpair, cmap] <;>
    simp only [ag_neg, neg_neg]
  right_inv := fun k z => by
    refine Prod.ext (Prod.ext (Subtype.ext (funext fun n => ?_)) (Subtype.ext (funext fun n => ?_)))
            (Prod.ext (Subtype.ext (funext fun n => ?_)) (Subtype.ext (funext fun n => ?_))) <;>
    dsimp only [instNeg, instAdd, instZero, hocolim, coneDirectTower, cone, coprodComplex, coprodAb, prodAb2, cpair, cmap] <;>
    simp only [ag_neg, neg_neg]

def hocoTri {X Y : DirectTower} (U : DirectTowerMap X Y) :
    TriangleIso (hocolimTowerTriangle U) (standardTriangle (hocolimMap U)) where
  eX := idIso _
  eY := idIso _
  eZ := hocoZ U
  comm_u := fun _ _ => rfl
  comm_v := fun k y => by
    refine Prod.ext (Prod.ext (Subtype.ext (funext fun n => ?_)) (Subtype.ext (funext fun n => ?_)))
            (Prod.ext (Subtype.ext (funext fun n => ?_)) (Subtype.ext (funext fun n => ?_))) <;>
    dsimp only [instNeg, instAdd, instZero, hocolimTowerTriangle, standardTriangle, idIso, ChainMap.id, hocoZ, hocolim, hocolimMap,
      coprodChainMap, coneIncl, cone, coneMap, coprodComplex, coprodAb, prodAb2, cmap] <;>
    simp only [ag_neg, ag_zero, neg_zero]
  comm_w := fun _ _ => rfl

/-! Part 3a -/
def holZ {X Y : InverseTower} (U : InverseTowerMap X Y) :
    ChainIso (holim (coneInverseTower U)) (cone (holimMap U)) where
  toMap :=
    { f := fun k => ⟨fun z =>
          ((fun n => (z.1 n).1, fun n => castDeg (X.obj n) (by omega)
              (((X.obj n).obj (k - 1 + 1)).neg ((z.2 n).1))),
           (fun n => (z.1 n).2, fun n => (z.2 n).2)),
        fun p q => by
          refine Prod.ext (Prod.ext (funext fun n => ?_) (funext fun n => ?_))
            (Prod.ext (funext fun n => ?_) (funext fun n => ?_)) <;>
          dsimp only [instNeg, instAdd, instZero, holim, fib, coneInverseTower, cone, prodComplex,
            prodAb, prodAb2] <;>
          simp only [ag_add, ag_neg, ag_zero, cast_add, cast_neg] <;> abel⟩
      comm := fun k z => by
        refine Prod.ext (Prod.ext (funext fun n => ?_) (funext fun n => ?_))
            (Prod.ext (funext fun n => ?_) (funext fun n => ?_)) <;>
        simp only [holim, cone, fib, cast_prodC'] <;>
        simp only [coneInverseTower, cast_cone] <;>
        dsimp only [instNeg, instAdd, instZero, holimMap, fibMap, holimShiftMap, prodChainMap,
          cone, coneMap, prodComplex, prodAb, prodAb2] <;>
        simp only [ag_add, ag_neg, ag_zero, hom_add, hom_neg, hom_zero, cast_add, cast_neg,
            cast_zero, cast_cast, cast_self, cast_d, cast_map, neg_neg, neg_add_rev] <;> abel }
  invMap :=
    { f := fun k => ⟨fun w =>
          (fun n => (w.1.1 n, w.2.1 n), fun n => (castDeg (X.obj n) (by omega)
              (((X.obj n).obj (k + 1 - 1)).neg (w.1.2 n)), w.2.2 n)),
        fun p q => by
          refine Prod.ext (funext fun n => ?_) (funext fun n => ?_) <;>
          dsimp only [instNeg, instAdd, instZero, holim, fib, coneInverseTower, cone, prodComplex,
            prodAb, prodAb2] <;>
          refine Prod.ext ?_ ?_ <;>
          simp only [ag_add, ag_neg, ag_zero, cast_add, cast_neg] <;> abel⟩
      comm := fun k z => by
        refine Prod.ext (funext fun n => ?_) (funext fun n => ?_) <;>
        simp only [holim, cone, fib, cast_prodC'] <;>
        simp only [coneInverseTower, cast_cone] <;>
        dsimp only [instNeg, instAdd, instZero, holimMap, fibMap, holimShiftMap, prodChainMap,
          cone, coneMap, prodComplex, prodAb, prodAb2] <;>
        refine Prod.ext ?_ ?_ <;>
        simp only [ag_add, ag_neg, ag_zero, hom_add, hom_neg, hom_zero, cast_add, cast_neg,
            cast_zero, cast_cast, cast_self, cast_d, cast_map, neg_neg, neg_add_rev] <;> abel }
  left_inv := fun k z => by
    refine Prod.ext (funext fun n => ?_) (funext fun n => ?_) <;>
    dsimp only [instNeg, instAdd, instZero, holim, fib, coneInverseTower, cone, prodComplex,
      prodAb, prodAb2] <;>
    (try simp only [ag_neg, cast_neg, cast_cast, cast_self, neg_neg]) <;> rfl
  right_inv := fun k z => by
    refine Prod.ext (Prod.ext (funext fun n => ?_) (funext fun n => ?_))
            (Prod.ext (funext fun n => ?_) (funext fun n => ?_)) <;>
    dsimp only [instNeg, instAdd, instZero, holim, fib, coneInverseTower, cone, prodComplex,
      prodAb, prodAb2] <;>
    (try simp only [ag_neg, cast_neg, cast_cast, cast_self, neg_neg]) <;> rfl

def holTri {X Y : InverseTower} (U : InverseTowerMap X Y) :
    TriangleIso (holimTowerTriangle U) (standardTriangle (holimMap U)) where
  eX := idIso _
  eY := idIso _
  eZ := holZ U
  comm_u := fun _ _ => rfl
  comm_v := fun k y => by
    refine Prod.ext (Prod.ext (funext fun n => ?_) (funext fun n => ?_))
            (Prod.ext (funext fun n => ?_) (funext fun n => ?_)) <;>
    dsimp only [instNeg, instAdd, instZero, holimTowerTriangle, standardTriangle, idIso, ChainMap.id,
      holZ, holim, holimMap, fibMap, prodChainMap, coneIncl, cone, coneMap, prodComplex, prodAb,
      prodAb2, fib] <;>
    simp only [ag_neg, ag_zero, neg_zero, cast_zero]
  comm_w := fun _ _ => rfl

/-! Part 3c -/
lemma two_adic (c : ℕ → ℤ) (q : ℤ) (hq : 2 ≤ q) (h : ∀ j, c j = q * c (j + 1)) : c 0 = 0 := by
  have hm : ∀ m, c 0 = q ^ m * c m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [ih, h m, pow_succ]; ring
  by_contra hc
  have e := congrArg Int.natAbs (hm (c 0).natAbs)
  rw [Int.natAbs_mul, Int.natAbs_pow] at e
  have h1 : (c (c 0).natAbs).natAbs ≠ 0 := by
    intro h0; rw [h0, mul_zero] at e; exact hc (Int.natAbs_eq_zero.mp e)
  have h2 : 2 ^ (c 0).natAbs ≤ q.natAbs ^ (c 0).natAbs := Nat.pow_le_pow_left (by omega) _
  have h3 : (c 0).natAbs < 2 ^ (c 0).natAbs := Nat.lt_two_pow_self
  have h4 : q.natAbs ^ (c 0).natAbs ≤ q.natAbs ^ (c 0).natAbs * (c (c 0).natAbs).natAbs :=
    Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h1)
  omega

lemma h0_part : HasZeroH0 (holim timesTwoTower) := by
  intro z hz
  have key : ∀ n, (@id Int (z.1 n)) = 2 * @id Int (z.1 (n + 1)) := by
    intro n
    have h2 := congrArg (fun p => p.2 n) hz
    simp only [holim, fib, cast_prodC'] at h2
    have h3 : -(((@id Int (z.1 n)) + -((@id Int (z.1 (n + 1))) + @id Int (z.1 (n + 1)))) + 0) = (0 : Int) := h2
    omega
  refine ⟨((holim timesTwoTower).obj (-1)).zero, ?_⟩
  rw [ag_zero, hom_zero, cast_zero]
  refine Prod.ext (funext fun n => ?_) (funext fun n => rfl)
  have := two_adic (fun j => @id Int (z.1 (n + j))) 2 le_rfl (fun j => key (n + j))
  exact this.symm

lemma h1_part : HasNonzeroH1 (holim timesTwoTower) := by
  refine ⟨((fun _ => (show (intDeg0.obj 1).Carrier from ())),
    (fun n => (show (intDeg0.obj (1 - 1)).Carrier from (if n % 2 = 1 then (1 : Int) else 0)))), ?_, ?_⟩
  · exact Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
  · intro y hy
    have key : ∀ n, -(((@id Int (y.1 n)) + -((@id Int (y.1 (n + 1))) + @id Int (y.1 (n + 1)))) + 0) =
        (if n % 2 = 1 then (1 : Int) else 0) := by
      intro n
      have h2 := congrArg (fun p => p.2 n) hy
      simp only [holim, fib, cast_prodC'] at h2
      exact h2
    have hc := two_adic (fun j => 3 * (@id Int (y.1 (2 * j))) - 2) 4 (by norm_num) (fun j => by
      have e0 := key (2 * j)
      have e1 := key (2 * j + 1)
      rw [if_neg (by omega)] at e0
      rw [if_pos (by omega)] at e1
      have : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
      rw [this] at e1
      show 3 * @id Int (y.1 (2 * j)) - 2 = 4 * (3 * @id Int (y.1 (2 * (j + 1))) - 2)
      omega)
    have hc' : 3 * @id Int (y.1 (2 * 0)) - 2 = 0 := hc
    omega

/-! Part 3b -/
lemma hom_sum {A B : AbGroup} (f : AbHom A B) (s : Finset Nat) (v : Nat → A.Carrier) :
    f.toFun (∑ i ∈ s, v i) = ∑ i ∈ s, f.toFun (v i) := map_sum (hom' f) v s
lemma cast_sum (X : ChainComplex) {k1 k2 : Int} (h : k1 = k2) (s : Finset Nat)
    (v : Nat → (X.obj k1).Carrier) :
    castDeg X h (∑ i ∈ s, v i) = ∑ i ∈ s, castDeg X h (v i) := by cases h; rfl
lemma tele {G : Type} [AddCommGroup G] (v : Nat → G) (n : Nat) :
    ∑ i ∈ Finset.range n, v (i + 1) = ∑ i ∈ Finset.range n, v i + v n - v 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; abel

lemma cast_holim (T : InverseTower) {k1 k2 : Int} (h : k1 = k2)
    (p : ((holim T).obj k1).Carrier) :
    castDeg (holim T) h p = (castDeg (prodComplex T.obj) h p.1,
      castDeg (prodComplex T.obj) (congrArg (· - 1) h) p.2) := by
  cases h; rfl

def holToX (X : ChainComplex) : ChainMap (holim (constInverseTower X)) X where
  f := fun k => ⟨fun p => p.1 0, fun _ _ => rfl⟩
  comm := fun _ _ => rfl

def xToHol (X : ChainComplex) : ChainMap X (holim (constInverseTower X)) where
  f := fun k => ⟨fun x => (fun _ => x, ((prodComplex (constInverseTower X).obj).obj (k - 1)).zero),
    fun x y => by
      refine Prod.ext (funext fun n => ?_) (funext fun n => ?_) <;>
      dsimp only [instNeg, instAdd, instZero, holim, fib, prodComplex, prodAb, prodAb2,
        constInverseTower] <;>
      simp only [ag_add, ag_zero, add_zero]⟩
  comm := fun k x => by
    refine Prod.ext (funext fun n => ?_) (funext fun n => ?_) <;>
    simp only [holim, fib, cast_prodC'] <;>
    dsimp only [instNeg, instAdd, instZero, holimShiftMap, prodComplex, prodAb, prodAb2,
      constInverseTower, ChainMap.id] <;>
    simp only [ag_add, ag_neg, ag_zero, hom_add, hom_neg, hom_zero, cast_add, cast_neg,
      cast_zero, cast_cast, cast_self, add_neg_cancel, add_zero, neg_zero]

def holH (X : ChainComplex) (k : Int) (p : ((holim (constInverseTower X)).obj k).Carrier) :
    ((holim (constInverseTower X)).obj (k - 1)).Carrier :=
  (fun n => -(Finset.sum (M := (X.obj (k - 1)).Carrier) (Finset.range n) (fun i => (p.2 i : (X.obj (k - 1)).Carrier))),
      ((prodComplex (constInverseTower X).obj).obj (k - 1 - 1)).zero)

def holHtpy (X : ChainComplex) :
    ChainHomotopy (ChainMap.comp (xToHol X) (holToX X)) (ChainMap.id (holim (constInverseTower X))) where
  h := fun k => ⟨fun p => holH X k p,
    fun p q => by
      refine Prod.ext (funext fun n => ?_) (funext fun n => ?_) <;>
      dsimp only [holH, instNeg, instAdd, instZero, holim, fib, prodComplex, prodAb, prodAb2,
        constInverseTower] <;>
      simp only [ag_add, ag_neg, ag_zero, add_zero, Finset.sum_add_distrib] <;> abel⟩
  homotopy_eq := fun k p => by
    refine Prod.ext (funext fun n => ?_) (funext fun n => ?_) <;>
    simp only [cast_holim, cast_prodC'] <;>
    simp only [holim, fib, cast_prodC'] <;>
    dsimp only [holH, instNeg, instAdd, instZero, holimShiftMap, prodComplex, prodAb, prodAb2,
      constInverseTower, ChainMap.id, ChainMap.comp, xToHol, holToX] <;>
    simp only [ag_add, ag_neg, ag_zero, hom_add, hom_neg, hom_zero, cast_add, cast_neg,
      cast_zero, cast_cast, cast_self, hom_sum, cast_sum, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, neg_add_rev, neg_neg, Finset.sum_range_succ, tele, add_zero,
      neg_zero, zero_add] <;> abel

def holHtpy2 (X : ChainComplex) :
    ChainHomotopy (ChainMap.comp (holToX X) (xToHol X)) (ChainMap.id X) where
  h := fun k => ⟨fun _ => (X.obj (k - 1)).zero, fun _ _ => ((X.obj (k - 1)).add_zero _).symm⟩
  homotopy_eq := fun k x => by
    dsimp only [ChainMap.comp, ChainMap.id, xToHol, holToX]
    simp only [ag_add, ag_neg, ag_zero, hom_zero, cast_zero, add_zero, add_neg_cancel]

def holEquiv (X : ChainComplex) : ChainHomotopyEquiv (holim (constInverseTower X)) X where
  toMap := holToX X
  invMap := xToHol X
  left_homotopy := holHtpy X
  right_homotopy := holHtpy2 X

/-! Part 2b -/
lemma sum_stable {G : Type} [AddCommGroup G] (v : Nat → G) (N M : Nat)
    (hN : ∀ n, N ≤ n → v n = 0) (hM : ∀ n, M ≤ n → v n = 0) :
    ∑ n ∈ Finset.range N, v n = ∑ n ∈ Finset.range M, v n := by
  rcases le_total N M with h | h
  · apply Finset.sum_subset (Finset.range_subset_range.2 h)
    intro n _ hn
    exact hN n (by simpa using hn)
  · symm
    apply Finset.sum_subset (Finset.range_subset_range.2 h)
    intro n _ hn
    exact hM n (by simpa using hn)

abbrev CT (X : ChainComplex) : DirectTower := constDirectTower X

noncomputable def csum (X : ChainComplex) (k : Int) (x : ((coprodComplex (CT X).obj).obj k).Carrier) :
    (X.obj k).Carrier :=
  Finset.sum (M := (X.obj k).Carrier) (Finset.range (Classical.choose x.2))
    (fun n => (x.1 n : (X.obj k).Carrier))

lemma csum_eq (X : ChainComplex) (k : Int) (x : ((coprodComplex (CT X).obj).obj k).Carrier) (N : Nat)
    (hN : ∀ n, N ≤ n → x.1 n = (X.obj k).zero) :
    csum X k x = Finset.sum (M := (X.obj k).Carrier) (Finset.range N)
      (fun n => (x.1 n : (X.obj k).Carrier)) :=
  sum_stable (G := (X.obj k).Carrier) _ _ _ (Classical.choose_spec x.2) hN

lemma shsum_gen {G : Type} [AddCommGroup G] (v w : Nat → G) (h0 : v 0 = w 0)
    (hs : ∀ m, v (m + 1) = w (m + 1) + -(w m)) (n : Nat) :
    ∑ i ∈ Finset.range (n + 1), v i = w n := by
  induction n with
  | zero => rw [Finset.sum_range_one, h0]
  | succ n ih => rw [Finset.sum_range_succ, ih, hs]; abel

lemma shsum (X : ChainComplex) (k : Int) (a : ((coprodComplex (CT X).obj).obj k).Carrier) (n : Nat) :
    Finset.sum (M := (X.obj k).Carrier) (Finset.range (n + 1))
      (fun i => ((((hocolimShiftMap (CT X)).f k).toFun a).1 i : (X.obj k).Carrier)) = a.1 n :=
  shsum_gen (G := (X.obj k).Carrier)
    (fun i => ((((hocolimShiftMap (CT X)).f k).toFun a).1 i : (X.obj k).Carrier))
    (fun i => (a.1 i : (X.obj k).Carrier)) rfl (fun _ => rfl) n

lemma csum_shift (X : ChainComplex) (k : Int) (a : ((coprodComplex (CT X).obj).obj k).Carrier) :
    csum X k (((hocolimShiftMap (CT X)).f k).toFun a) = 0 := by
  obtain ⟨N, hN⟩ := a.2
  obtain ⟨M, hM⟩ := (((hocolimShiftMap (CT X)).f k).toFun a).2
  rw [csum_eq X k _ (max (N + 1) M) (fun n hn => hM n (le_trans (le_max_right _ _) hn))]
  rw [sum_stable (G := (X.obj k).Carrier) _ (max (N + 1) M) (N + 1)
    (fun n hn => hM n (le_trans (le_max_right _ _) hn))
    (fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      show (X.obj k).add (a.1 (m + 1)) ((X.obj k).neg (a.1 m)) = 0
      rw [hN (m + 1) (by omega), hN m (by omega)]
      show (X.obj k).add (X.obj k).zero ((X.obj k).neg (X.obj k).zero) = (X.obj k).zero
      rw [(X.obj k).add_comm]
      exact (X.obj k).add_left_neg _)]
  rw [shsum]
  exact hN N le_rfl

lemma csum_add (X : ChainComplex) (k : Int) (x y : ((coprodComplex (CT X).obj).obj k).Carrier) :
    csum X k (((coprodComplex (CT X).obj).obj k).add x y) = csum X k x + csum X k y := by
  obtain ⟨N, hN⟩ := x.2
  obtain ⟨M, hM⟩ := y.2
  have hb : ∀ n, max N M ≤ n → x.1 n = (X.obj k).zero := fun n hn => hN n (le_trans (le_max_left _ _) hn)
  have hc : ∀ n, max N M ≤ n → y.1 n = (X.obj k).zero := fun n hn => hM n (le_trans (le_max_right _ _) hn)
  rw [csum_eq X k x _ hb, csum_eq X k y _ hc, csum_eq X k _ (max N M) (fun n hn => by
    show (X.obj k).add (x.1 n) (y.1 n) = (X.obj k).zero
    rw [hb n hn, hc n hn]; exact (X.obj k).add_zero _)]
  exact Finset.sum_add_distrib

lemma csum_d (X : ChainComplex) (k : Int) (b : ((coprodComplex (CT X).obj).obj k).Carrier) :
    csum X (k + 1) (((coprodComplex (CT X).obj).d k).toFun b) = (X.d k).toFun (csum X k b) := by
  obtain ⟨N, hN⟩ := b.2
  rw [csum_eq X k b N hN, csum_eq X (k + 1) _ N (fun n hn => by
    show (X.d k).toFun (b.1 n) = _
    rw [hN n hn]; exact hom_zero _)]
  exact (hom_sum (X.d k) (Finset.range N) (fun n => (b.1 n : (X.obj k).Carrier))).symm

noncomputable def hocToX (X : ChainComplex) : ChainMap (hocolim (CT X)) X where
  f := fun k => ⟨fun p => csum X k p.2, fun p q => csum_add X k p.2 q.2⟩
  comm := fun k p => by
    show (X.d k).toFun (csum X k p.2) = csum X (k + 1)
      (((coprodComplex (CT X).obj).obj (k + 1)).add (((hocolimShiftMap (CT X)).f (k + 1)).toFun p.1)
        (((coprodComplex (CT X).obj).d k).toFun p.2))
    rw [csum_add, csum_shift, csum_d, zero_add]

def dlt (X : ChainComplex) (k : Int) (x : (X.obj k).Carrier) :
    ((coprodComplex (CT X).obj).obj k).Carrier :=
  ⟨fun n => match n with
    | 0 => x
    | _ + 1 => (X.obj k).zero, ⟨1, fun n hn => by
      cases n with
      | zero => omega
      | succ m => rfl⟩⟩

def xToHoc (X : ChainComplex) : ChainMap X (hocolim (CT X)) where
  f := fun k => ⟨fun x => (((coprodComplex (CT X).obj).obj (k + 1)).zero, dlt X k x), fun x y => by
    refine Prod.ext (Subtype.ext (funext fun n => ?_)) (Subtype.ext (funext fun n => ?_)) <;>
    cases n <;>
    dsimp only [dlt, instNeg, instAdd, instZero, hocolim, cone, coprodComplex, coprodAb, prodAb2, CT,
      constDirectTower] <;>
    simp only [ag_add, ag_zero, add_zero]⟩
  comm := fun k x => by
    refine Prod.ext (Subtype.ext (funext fun n => ?_)) (Subtype.ext (funext fun n => ?_)) <;>
    cases n <;>
    dsimp only [dlt, instNeg, instAdd, instZero, hocolim, cone, coprodComplex, coprodAb, prodAb2, CT,
      constDirectTower, hocolimShiftMap, ChainMap.id] <;>
    simp only [ag_add, ag_neg, ag_zero, hom_zero, add_zero, neg_zero, zero_add, add_neg_cancel]

lemma cast_hoc (T : DirectTower) {k1 k2 : Int} (h : k1 = k2) (p : ((hocolim T).obj k1).Carrier) :
    castDeg (hocolim T) h p = (castDeg (coprodComplex T.obj) (congrArg (· + 1) h) p.1,
      castDeg (coprodComplex T.obj) h p.2) := by
  cases h; rfl

lemma cast_cop' (F : Nat → ChainComplex) {k1 k2 : Int} (h : k1 = k2)
    (x : ((coprodComplex F).obj k1).Carrier) :
    castDeg (coprodComplex F) h x =
      cmap (G := fun n => (F n).obj k2) (fun n => castDeg (F n) h) (fun n => cast_zero (F n) h) x := by
  cases h; rfl

lemma csum_dlt (X : ChainComplex) (k : Int) (x : (X.obj k).Carrier) : csum X k (dlt X k x) = x := by
  rw [csum_eq X k _ 1 (fun n hn => by
    cases n with
    | zero => omega
    | succ m => rfl)]
  exact Finset.sum_range_one (M := (X.obj k).Carrier) (fun n => (dlt X k x).1 n)

lemma csum_dH (X : ChainComplex) (k : Int) (p : ((hocolim (CT X)).obj k).Carrier) :
    csum X (k + 1) (((hocolim (CT X)).d k).toFun p).2 = (X.d k).toFun (csum X k p.2) :=
  ((hocToX X).comm k p).symm

lemma sum_dH (X : ChainComplex) (k : Int) (p : ((hocolim (CT X)).obj k).Carrier) (n : Nat) :
    Finset.sum (M := (X.obj (k + 1)).Carrier) (Finset.range (n + 1))
      (fun i => ((((hocolim (CT X)).d k).toFun p).2.1 i : (X.obj (k + 1)).Carrier)) =
    (X.obj (k + 1)).add (p.1.1 n) ((X.d k).toFun (Finset.sum (M := (X.obj k).Carrier) (Finset.range (n + 1))
      (fun i => (p.2.1 i : (X.obj k).Carrier)))) := by
  calc _ = Finset.sum (M := (X.obj (k + 1)).Carrier) (Finset.range (n + 1))
        (fun i => (X.obj (k + 1)).add ((((hocolimShiftMap (CT X)).f (k + 1)).toFun p.1).1 i)
          ((X.d k).toFun (p.2.1 i))) := rfl
    _ = (X.obj (k + 1)).add (Finset.sum (M := (X.obj (k + 1)).Carrier) (Finset.range (n + 1))
          (fun i => ((((hocolimShiftMap (CT X)).f (k + 1)).toFun p.1).1 i)))
        (Finset.sum (M := (X.obj (k + 1)).Carrier) (Finset.range (n + 1))
          (fun i => (X.d k).toFun (p.2.1 i))) := Finset.sum_add_distrib
    _ = _ := congrArg₂ (X.obj (k + 1)).add (shsum X (k + 1) p.1 n)
          (hom_sum (X.d k) (Finset.range (n + 1)) (fun i => p.2.1 i)).symm

noncomputable def tv (X : ChainComplex) (k : Int) (p : ((hocolim (CT X)).obj k).Carrier) :
    ((coprodComplex (CT X).obj).obj (k - 1 + 1)).Carrier :=
  ⟨fun n => castDeg X (by omega : k = k - 1 + 1) (csum X k p.2 +
      -(Finset.sum (M := (X.obj k).Carrier) (Finset.range (n + 1)) (fun i => (p.2.1 i : (X.obj k).Carrier)))), by
    obtain ⟨N, hN⟩ := p.2.2
    refine ⟨N, fun n hn => ?_⟩
    show castDeg X _ _ = (X.obj (k - 1 + 1)).zero
    rw [csum_eq X k p.2 (n + 1) (fun m hm => hN m (by omega)), add_neg_cancel]
    exact cast_zero X _⟩

noncomputable def hocH (X : ChainComplex) (k : Int) (p : ((hocolim (CT X)).obj k).Carrier) :
    ((hocolim (CT X)).obj (k - 1)).Carrier :=
  (tv X k p, ((coprodComplex (CT X).obj).obj (k - 1)).zero)

noncomputable def hocHtpy (X : ChainComplex) :
    ChainHomotopy (ChainMap.comp (xToHoc X) (hocToX X)) (ChainMap.id (hocolim (CT X))) where
  h := fun k => ⟨fun p => hocH X k p, fun p q => by
    refine Prod.ext (Subtype.ext (funext fun n => ?_)) (Subtype.ext (funext fun n => ?_))
    · dsimp only [hocH, tv]
      dsimp only [hocolim, cone, prodAb2]
      rw [csum_add]
      dsimp only [instNeg, instAdd, instZero, coprodComplex, coprodAb, CT, constDirectTower]
      simp only [ag_add, ag_neg, cast_add, cast_neg, Finset.sum_add_distrib]
      abel
    · dsimp only [hocH, instNeg, instAdd, instZero, hocolim, cone, coprodComplex, coprodAb, prodAb2]
      simp only [ag_add, ag_zero, add_zero]⟩
  homotopy_eq := fun k p => by
    refine Prod.ext (Subtype.ext (funext fun n => ?_)) (Subtype.ext (funext fun n => ?_)) <;>
    simp only [cast_hoc, cast_cop'] <;>
    dsimp only [hocH, tv] <;>
    simp only [csum_dH, sum_dH] <;>
    cases n <;>
    dsimp only [instNeg, instAdd, instZero, hocolim, cone, coprodComplex, coprodAb, prodAb2, cmap,
      CT, constDirectTower, hocolimShiftMap, ChainMap.comp, ChainMap.id, xToHoc, hocToX, dlt] <;>
    simp only [ag_add, ag_neg, ag_zero, hom_add, hom_neg, hom_zero, cast_add, cast_neg,
      cast_zero, cast_cast, cast_self, cast_d, hom_sum, Finset.sum_range_succ, Finset.sum_range_zero,
      neg_add_rev, neg_neg, add_zero, zero_add, neg_zero] <;> abel

def hocHtpy2 (X : ChainComplex) :
    ChainHomotopy (ChainMap.comp (hocToX X) (xToHoc X)) (ChainMap.id X) where
  h := fun k => ⟨fun _ => (X.obj (k - 1)).zero, fun _ _ => ((X.obj (k - 1)).add_zero _).symm⟩
  homotopy_eq := fun k x => by
    dsimp only [ChainMap.comp, ChainMap.id, xToHoc, hocToX]
    rw [csum_dlt]
    simp only [ag_add, ag_neg, ag_zero, hom_zero, cast_zero, add_zero, add_neg_cancel]

noncomputable def hocEquiv (X : ChainComplex) : ChainHomotopyEquiv (hocolim (constDirectTower X)) X where
  toMap := hocToX X
  invMap := xToHoc X
  left_homotopy := hocHtpy X
  right_homotopy := hocHtpy2 X

end OMA.P_mo_110360

theorem OMA.solution : type_of% @OMA.S_mo_110360.main := by
  refine ⟨fun f g α β hsq => ⟨⟨OMA.P_mo_110360.fubCone f g α β hsq⟩,
      ⟨OMA.P_mo_110360.fubFib f g α β hsq⟩⟩,
    ⟨fun U => ⟨⟨OMA.P_mo_110360.hocoTri U⟩, ⟨_, _, hocolimMap U, ⟨OMA.P_mo_110360.hocoTri U⟩⟩⟩,
      fun X => ⟨OMA.P_mo_110360.hocEquiv X⟩⟩,
    ⟨fun U => ⟨⟨OMA.P_mo_110360.holTri U⟩, ⟨_, _, holimMap U, ⟨OMA.P_mo_110360.holTri U⟩⟩⟩,
      fun X => ⟨OMA.P_mo_110360.holEquiv X⟩,
      OMA.P_mo_110360.h0_part, OMA.P_mo_110360.h1_part⟩⟩

