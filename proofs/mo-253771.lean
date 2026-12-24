import OMAStatements.S_mo_253771
import Mathlib

open OMA.S_mo_253771
namespace MO
noncomputable section
open Classical
variable {A B C : Type}
abbrev L (A : Type) := List (ℤ × A)
def v (l : L A) (f : A → ℤ) := (l.map fun t => t.1 * f t.2).sum
@[simp] lemma vn (f : A → ℤ) : v [] f = 0 := rfl
@[simp] lemma vc (a : ℤ × A) (l : L A) (f : A → ℤ) :
    v (a::l) f = a.1 * f a.2 + v l f := by simp [v]
@[simp] lemma va (l r : L A) (f : A → ℤ) : v (l ++ r) f = v l f + v r f := by simp [v]
lemma plus (l : L A) (f g : A → ℤ) :
    v l (fun x => f x + g x) = v l f + v l g := by
  induction l <;> simp_all; ring
lemma times (l : L A) (k : ℤ) (f : A → ℤ) :
    v l (fun x => k * f x) = k * v l f := by
  induction l <;> simp_all; ring
@[simp] lemma vz (l : L A) : v l (fun _ => 0) = 0 := by induction l <;> simp_all
lemma minus (l : L A) (f g : A → ℤ) :
    v l (fun x => f x - g x) = v l f - v l g := by
  induction l <;> simp_all; ring
lemma konst (l : L A) (k : ℤ) : v l (fun _ => k) = k * v l (fun _ => 1) := by
  simpa using times l k (fun _ => 1)
def mp (p : A → B) (l : L A) : L B := l.map fun t => (t.1,p t.2)
def sc (k : ℤ) (l : L A) : L A := l.map fun t => (k*t.1,t.2)
@[simp] lemma vm (p : A → B) (l : L A) (f : B → ℤ) :
    v (mp p l) f = v l (fun x => f (p x)) := by simp [mp,v,Function.comp_def]
@[simp] lemma vs (k : ℤ) (l : L A) (f : A → ℤ) :
    v (sc k l) f = k * v l f := by induction l <;> simp_all [sc]; ring
lemma swap (l : L A) (r : L B) (f : A → B → ℤ) :
    v l (fun x => v r (f x)) = v r (fun y => v l (fun x => f x y)) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [vc, ih, plus, times]
lemma aug (l : Chain A B) : augment l = v l (fun _ => 1) := by
  suffices ∀ k : ℤ, l.foldl (fun a t => a + t.1) k = k + v l (fun _ => 1) by
    simpa [augment] using this 0
  induction l <;> simp_all [add_assoc]
lemma cf [DecidableEq A] [DecidableEq B] (l : Chain A B) (x : A) (y : B) :
    coeff l x y = v l (fun t => if t.1 = x ∧ t.2 = y then 1 else 0) := by
  suffices ∀ k : ℤ, l.foldl (fun a t => if t.2.1 = x ∧ t.2.2 = y then a+t.1 else a) k =
      k + v l (fun t => if t.1 = x ∧ t.2 = y then 1 else 0) by simpa [coeff] using this 0
  induction l with
  | nil => simp
  | cons a l ih => intro k; simp only [List.foldl_cons,ih,vc]; split <;> simp [add_assoc]
lemma eqv [DecidableEq A] [DecidableEq B] {l r : Chain A B} :
    chainEq l r ↔ ∀ f, v l f = v r f := by
  refine ⟨fun h f => ?_, fun h x y => by rw [cf,cf,h]⟩
  let s := (l ++ r).map Prod.snd |>.toFinset
  have aux (c : Chain A B) (hc : ∀ a ∈ c, a.2 ∈ s) :
      v c f = ∑ t ∈ s, coeff c t.1 t.2 * f t := by
    induction c with
    | nil => simp [cf]
    | cons a c ih =>
      rw [vc, ih (fun b hb => hc b (by simp [hb]))]
      simp only [cf,vc,add_mul,Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single_of_mem a.2 (hc a (by simp))]
      · simp
      · intro b _ hb
        simp [show ¬ (a.2.1 = b.1 ∧ a.2.2 = b.2) from fun e => hb (Prod.ext e.1 e.2).symm]
  rw [aux l (by intro a ha; simp [s]; aesop),aux r (by intro a ha; simp [s]; aesop)]
  simp only [h _ _]
variable {G H : Grp}
def act (G : Grp) (g : G.carrier) (x : G.carrier × A) := (G.mul g x.1,x.2)
@[simp] lemma vg (G : Grp) (g : G.carrier) (l : Chain G.carrier A) (f : G.carrier × A → ℤ) :
    v (gAct G g l) f = v l (fun x => f (act G g x)) := vm (act G g) l f
lemma ve (G : Grp) (b : A → Chain G.carrier B) (l : Chain G.carrier A) (f) :
    v (extendG G b l) f = v l (fun x => v (b x.2) (fun y => f (act G x.1 y))) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [extendG,List.flatMap_cons] at *
    have he : sc a.1 (mp (act G a.2.1) (b a.2.2)) =
        (b a.2.2).map (fun u => (a.1*u.1,G.mul a.2.1 u.2.1,u.2.2)) := by
      simp [sc,mp,act,Function.comp_def]
    rw [← he,va,vs,vm,ih,vc]
lemma vh (b : A → B → Chain A C) (l : Chain A B) (f) :
    v (extendZ b l) f = v l (fun x => v (b x.1 x.2) f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change v (sc a.1 (b a.2.1 a.2.2) ++ extendZ b l) f = _
    rw [va,vs,ih,vc]

lemma cong {l : L A} {f g : A → ℤ} (h : ∀ t ∈ l, f t.2 = g t.2) : v l f = v l g := by
  unfold v
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [h t ht]
lemma liftEq (E : FreeGCW G) (n) {l r : Chain G.carrier (E.cells n)}
    (h : @chainEq _ _ G.decEq (E.cellDec n) l r) (f) : v l f = v r f :=
  (@eqv _ _ G.decEq (E.cellDec n) _ _).mp h f
lemma fin : IsFiniteType A ↔ Finite A := by
  constructor
  · rintro ⟨l,h⟩
    exact Finite.of_surjective (fun i : Fin l.length => l.get i)
      (fun a => List.mem_iff_get.mp (h a))
  · intro h
    let := Fintype.ofFinite A
    exact ⟨Finset.univ.toList,by simp⟩

def On (p : A → Prop) (l : L A) := ∀ t ∈ l, p t.2
@[simp] lemma onM (p : B → Prop) (u : A → B) (l : L A) :
    On p (mp u l) ↔ On (fun x => p (u x)) l := by simp only [On,mp,List.forall_mem_map]
@[simp] lemma onS (p : A → Prop) (k : ℤ) (l : L A) :
    On p (sc k l) ↔ On p l := by simp only [On,sc,List.forall_mem_map]
@[simp] lemma onA (p : A → Prop) (l r : L A) :
    On p (l ++ r) ↔ On p l ∧ On p r := by simp [On,or_imp,forall_and]
structure R (G : Grp) where
  X : Type
  w : X → ℕ
  d : G.carrier × X → Chain G.carrier X
  h : G.carrier × X → Chain G.carrier X
  e : Chain G.carrier X
  de : On (fun x => w x.2 = 0) e
  dd : ∀ x, On (fun y => w y.2 + 1 = w x.2) (d x)
  dh : ∀ x, On (fun y => w y.2 = w x.2 + 1) (h x)
  equiv : ∀ g x f, v (d (act G g x)) f = v (d x) (fun y => f (act G g y))
  unit : v e (fun _ => 1) = 1
  zero : ∀ x, w x.2 = 1 → v (d x) (fun _ => 1) = 0
  sq : ∀ x f, v (d x) (fun y => v (d y) f) = 0
  con : ∀ x f, v (h x) (fun y => v (d y) f) + v (d x) (fun y => v (h y) f) +
      (if w x.2 = 0 then v e f else 0) = f x

def cut (p : A → Prop) (l : Chain B A) : Chain B (Subtype p) :=
  l.filterMap fun t => if h : p t.2.2 then some (t.1,t.2.1,⟨t.2.2,h⟩) else none
lemma cutV (p : A → Prop) (l : Chain B A) (hl : On (fun x => p x.2) l)
    (f : B × A → ℤ) :
    v (cut p l) (fun x => f (x.1,x.2.val)) = v l f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := hl a (by simp)
    rw [vc,← ih (fun b hb => hl b (by simp [hb]))]
    simp [cut,ha]
lemma emptyV {w : A → ℕ} {l : Chain B A} (h : On (fun y => w y.2 + 1 = 0) l)
    (f : B × A → ℤ) : v l f = 0 := by
  cases l with
  | nil => rfl
  | cons a l => exact False.elim (Nat.succ_ne_zero _ (h a (by simp)))
lemma test {p : A → Prop} [DecidableEq B] [DecidableEq (Subtype p)]
    {l r : Chain B (Subtype p)}
    (h : ∀ f : B × A → ℤ, v l (fun x => f (x.1,x.2.val)) =
      v r (fun x => f (x.1,x.2.val))) : chainEq l r := by
  apply eqv.mpr
  intro f
  simpa [Subtype.property] using h (fun x => if e : p x.2 then f (x.1,⟨x.2,e⟩) else 0)
namespace R
variable (T : R G)
abbrev F (n : ℕ) := {a // T.w a = n}
def b (n : ℕ) (a : T.F (n+1)) := cut (fun x => T.w x = n) (T.d (G.one,a.val))
def s (n : ℕ) (g : G.carrier) (a : T.F n) :=
  cut (fun x => T.w x = n+1) (T.h (g,a.val))
def res (n : ℕ) (f : G.carrier × T.X → ℤ) (x : G.carrier × T.F n) := f (x.1,x.2.val)
lemma bv (n) (a : T.F (n+1)) (f) :
    v (T.b n a) (T.res n f) = v (T.d (G.one,a.val)) f := by
  apply cutV
  intro y hy
  exact Nat.succ.inj ((T.dd _ y hy).trans a.property)
lemma sv (n) (g) (a : T.F n) (f) :
    v (T.s n g a) (T.res (n+1) f) = v (T.h (g,a.val)) f := by
  apply cutV
  intro y hy
  exact (T.dh _ y hy).trans (congrArg Nat.succ a.property)
lemma ev (n) (l : Chain G.carrier (T.F (n+1))) (f) :
    v (extendG G (T.b n) l) (T.res n f) =
    v l (T.res (n+1) (fun y => v (T.d y) f)) := by
  rw [ve]
  congr 1
  funext x
  rw [show (fun y => T.res n f (act G x.1 y)) =
    T.res n (fun y => f (act G x.1 y)) from rfl, bv, ← T.equiv]
  simp [act,G.mul_one,res]
def build : FreeGCW G where
  cells := T.F
  cellDec _ := Classical.typeDecidableEq _
  bdry := T.b
  eta := cut _ T.e
  homotopy := T.s
  aug_eta := by rw [aug]; exact (cutV _ _ T.de (fun _ => 1)).trans T.unit
  aug_bdry0 a := by rw [aug]; exact (T.bv 0 a (fun _ => 1)).trans (T.zero _ a.property)
  bdry_bdry n a := by
    refine @test _ _ _ G.decEq (Classical.typeDecidableEq _) _ _ ?_
    intro f
    change v _ (T.res n f) = 0
    rw [ev,bv,T.sq]
  homotopy_zero g a := by
    refine @test _ _ _ G.decEq (Classical.typeDecidableEq _) _ _ ?_
    intro f
    have q := T.con (g,a.val) f
    have z := T.dd (g,a.val)
    simp only [a.property] at z q
    rw [emptyV z,add_zero,if_true] at q
    change v (chainAdd _ _) (T.res 0 f) = _
    rw [chainAdd, va, ev, sv]
    have u := cutV (fun x => T.w x = 0) T.e T.de f
    simp only [vc,vn,one_mul,add_zero]
    unfold res
    rw [u]; exact q
  homotopy_succ n g a := by
    refine @test _ _ _ G.decEq (Classical.typeDecidableEq _) _ _ ?_
    intro f
    have q := T.con (g,a.val) f
    simp only [a.property,Nat.succ_ne_zero,if_false,add_zero] at q
    change v (chainAdd _ _) (T.res (n+1) f) = _
    rw [chainAdd,va,ev,sv,vh,vg]
    simp only [act,sv]
    have u := T.bv n a (fun y => (fun z => v (T.h z) f) (act G g y))
    rw [← T.equiv g _ (fun z => v (T.h z) f)] at u
    simp only [act,G.mul_one] at u
    unfold res at u
    rw [u]
    simpa using q
end R

def inc (E : FreeGCW G) (n) (x : G.carrier × E.cells n) :
    G.carrier × Sigma E.cells := (x.1,⟨n,x.2⟩)
def D (E : FreeGCW G) : G.carrier × Sigma E.cells → Chain G.carrier (Sigma E.cells)
  | (_,⟨0,_⟩) => []
  | (g,⟨n+1,a⟩) => mp (inc E n) (gAct G g (E.bdry n a))
def S (E : FreeGCW G) (x : G.carrier × Sigma E.cells) :=
  mp (inc E (x.2.1+1)) (E.homotopy x.2.1 x.1 x.2.2)
def raw (E : FreeGCW G) : R G where
  X := Sigma E.cells
  w := Sigma.fst
  d := D E
  h := S E
  e := mp (inc E 0) E.eta
  de := by rw [onM]; intro _ _; rfl
  dd := by
    rintro ⟨g,⟨_|n,a⟩⟩
    · simp [D,On]
    · rw [D,onM]; intro _ _; rfl
  dh := by intro x; rw [S,onM]; intro _ _; rfl
  equiv := by
    rintro g ⟨k,⟨_|n,a⟩⟩ f <;> simp [act,D,vg,inc,G.mul_assoc]
  unit := by rw [vm,← aug,E.aug_eta]
  zero := by
    rintro ⟨g,⟨_|n,a⟩⟩ hn
    · contradiction
    · cases Nat.succ.inj hn
      rw [D,vm,vg,← aug,E.aug_bdry0]
  sq := by
    rintro ⟨g,⟨_|_|n,a⟩⟩ f
    · rfl
    · simp [D,inc]
    · have h := liftEq E n (E.bdry_bdry n a) (fun y => f (act G g (inc E n y)))
      simp only [ve,vn,act,inc] at h
      simpa only [D,vm,vg,act,inc,G.mul_assoc] using h
  con := by
    rintro ⟨g,⟨_|n,a⟩⟩ f
    · have h := liftEq E 0 (E.homotopy_zero g a) (fun y => f (inc E 0 y))
      simpa [chainAdd,ve,S,D,inc] using h
    · have h := liftEq E _ (E.homotopy_succ n g a) (fun y => f (inc E _ y))
      simpa [chainAdd,ve,vh,S,D,inc] using h

def cross (l : L A) (r : L B) : L (A × B) :=
  l.flatMap fun a => sc a.1 (mp (Prod.mk a.2) r)
@[simp] lemma vx (l : L A) (r : L B) (f) :
    v (cross l r) f = v l (fun x => v r (fun y => f (x,y))) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change v (sc a.1 (mp (Prod.mk a.2) r) ++ cross l r) f = _
    rw [va,vs,vm,ih,vc]
lemma ox {l : L A} {r : L B} {p : A × B → Prop}
    (h : ∀ a ∈ l, ∀ b ∈ r, p (a.2,b.2)) : On p (cross l r) := by
  intro t ht
  obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp ht
  have u : On p (sc a.1 (mp (Prod.mk a.2) r)) := by rw [onS,onM]; exact h a ha
  exact u t ht

namespace R
variable (T : R G) (U : R H)
abbrev Y := G.carrier × T.X
def P (x : T.Y) := if T.w x.2 = 0 then T.e else []
def sign (x : T.Y) : ℤ := (-1)^T.w x.2
lemma pc (x : T.Y) (f) :
    v (T.h x) (fun y => v (T.d y) f) + v (T.d x) (fun y => v (T.h y) f) +
      v (T.P x) f = f x := by
  simpa [P, apply_ite (fun l => v l f)] using T.con x f
lemma pd (x : T.Y) (f) : v (T.P x) (fun y => v (T.d y) f) = 0 := by
  unfold P
  split
  · rw [← vz T.e]
    apply cong
    intro t ht
    have dd := T.dd t.2
    rw [T.de t ht] at dd
    exact emptyV dd _
  · rfl
lemma dp (x : T.Y) (f) : v (T.d x) (fun y => v (T.P y) f) = 0 := by
  by_cases hx : T.w x.2 = 1
  · rw [← mul_zero (v T.e f), ← T.zero x hx, ← times]
    apply cong
    intro t ht
    simp [P,Nat.succ.inj ((T.dd x t ht).trans hx)]
  · rw [← vz (T.d x)]
    apply cong
    intro t ht
    simp [P,show T.w t.2.2 ≠ 0 from fun e => hx (by rw [← T.dd x t ht,e])]
lemma sp (x : T.Y) (f) : v (T.P x) (fun y => T.sign y * f y) = v (T.P x) f := by
  unfold P
  split
  · apply cong
    intro t ht
    simp [sign,T.de t ht]
  · rfl
lemma sd (x : T.Y) (f) : v (T.d x) (fun y => T.sign y * f y) =
    -T.sign x * v (T.d x) f := by
  rw [← times]
  apply cong
  intro t ht
  simp [sign,← T.dd x t ht,pow_succ]
lemma sh (x : T.Y) (f) : v (T.h x) (fun y => T.sign y * f y) =
    -T.sign x * v (T.h x) f := by
  rw [← times]
  apply cong
  intro t ht
  simp [sign,T.dh x t ht,pow_succ]
lemma small (x : T.Y) (hx : T.w x.2 ≤ 1) : v (T.d x) (fun _ => 1) = 0 := by
  rcases hx.eq_or_lt with h|h
  · exact T.zero x h
  · have u := T.dd x
    rw [show T.w x.2 = 0 by omega] at u
    exact emptyV u _
abbrev Z := (prodGrp G H).carrier × (T.X × U.X)
def pair (x : T.Y) (y : U.Y) : T.Z U := ((x.1,y.1),x.2,y.2)
def dx (z : T.Z U) : L (T.Z U) :=
  let x : T.Y := (z.1.1,z.2.1)
  let y : U.Y := (z.1.2,z.2.2)
  mp (fun a => T.pair U a y) (T.d x) ++
    sc (T.sign x) (mp (T.pair U x) (U.d y))
def hx (z : T.Z U) : L (T.Z U) :=
  let x : T.Y := (z.1.1,z.2.1)
  let y : U.Y := (z.1.2,z.2.2)
  mp (fun a => T.pair U a y) (T.h x) ++
    mp (fun p => T.pair U p.1 p.2) (cross (T.P x) (U.h y))
lemma dxv (x : T.Y) (y : U.Y) f :
    v (T.dx U (T.pair U x y)) f = v (T.d x) (fun a => f (T.pair U a y)) +
      T.sign x * v (U.d y) (fun b => f (T.pair U x b)) := by simp [dx,pair]
lemma hxv (x : T.Y) (y : U.Y) f :
    v (T.hx U (T.pair U x y)) f = v (T.h x) (fun a => f (T.pair U a y)) +
      v (T.P x) (fun a => v (U.h y) (fun b => f (T.pair U a b))) := by simp [hx,pair]
lemma ds (x : T.Y) (y : U.Y) f :
    v (T.dx U (T.pair U x y)) (fun z => v (T.dx U z) f) = 0 := by
  simp only [dxv,plus,times,T.sq,U.sq,sd,mul_zero,add_zero,zero_add]
  rw [swap (U.d y) (T.d x) (fun b a => f (T.pair U a b))]
  ring
lemma hc (x : T.Y) (y : U.Y) f :
    v (T.hx U (T.pair U x y)) (fun z => v (T.dx U z) f) +
    v (T.dx U (T.pair U x y)) (fun z => v (T.hx U z) f) +
    v (T.P x) (fun a => v (U.P y) (fun b => f (T.pair U a b))) = f (T.pair U x y) := by
  simp only [hxv,dxv,plus,times,sh,sp,dp]
  let F := fun a b => f (T.pair U a b)
  have m : v (T.P x) (fun a => v (U.h y) (fun b => v (T.d a) (fun c => F c b))) = 0 := by
    rw [swap (T.P x) (U.h y) (fun a b => v (T.d a) (fun c => F c b))]
    simp only [pd,vz]
  have k := T.pc x (fun a => F a y)
  have j := congrArg (v (T.P x)) (funext fun a => U.pc y (F a))
  simp only [plus] at j
  rw [swap (U.d y) (T.h x) (fun b a => F a b),
      swap (U.d y) (T.P x) (fun b a => v (U.h b) (F a))]
  by_cases e : T.w x.2 = 0
  · have s : T.sign x = 1 := by simp [sign,e]
    rw [s]
    dsimp [F] at *
    linarith
  · simp [P,e] at k ⊢
    dsimp [F] at *
    linarith

def tensor : R (prodGrp G H) where
  X := T.X × U.X
  w z := T.w z.1 + U.w z.2
  d := T.dx U
  h := T.hx U
  e := mp (fun p => T.pair U p.1 p.2) (cross T.e U.e)
  de := by
    rw [onM]
    apply ox
    intro a ha b hb
    simp [pair,T.de a ha,U.de b hb]
  dd := by
    rintro ⟨⟨g,k⟩,a,b⟩
    simp only [dx,onA,onM,onS,pair]
    constructor
    · intro t ht
      have u := T.dd (g,a) t ht
      dsimp at u
      omega
    · intro t ht
      rw [add_assoc,U.dd (k,b) t ht]
  dh := by
    rintro ⟨⟨g,k⟩,a,b⟩
    simp only [hx,onA,onM,pair]
    constructor
    · intro t ht
      rw [T.dh (g,a) t ht]
      dsimp
      omega
    · apply ox
      intro r hr s hs
      simp only [P] at hr
      split at hr
      · rename_i h
        rw [T.de r hr,U.dh (k,b) s hs]
        simp [h]
      · contradiction
  equiv := by
    rintro ⟨g,k⟩ ⟨⟨i,j⟩,a,b⟩ f
    simp only [dx,va,vm,vs]
    change v (T.d (act G g (i,a))) _ + _ * v (U.d (act H k (j,b))) _ = _
    rw [T.equiv,U.equiv]
    rfl
  unit := by simp [U.unit,T.unit]
  zero := by
    rintro ⟨⟨i,j⟩,a,b⟩ h
    dsimp at h
    simp [dx,T.small (i,a) (by dsimp; omega),U.small (j,b) (by dsimp; omega)]
  sq := by
    rintro ⟨⟨i,j⟩,a,b⟩ f
    exact T.ds U (i,a) (j,b) f
  con := by
    rintro ⟨⟨i,j⟩,a,b⟩ f
    have q := T.hc U (i,a) (j,b) f
    simp only [P] at q
    split_ifs at q <;> simp_all [pair]
end R
def bounded (E : FreeGCW G) (n : ℕ) :=
  Σ i : Fin (n+1), E.cells i.val
lemma ft (E : FreeGCW G) (F : FreeGCW H) (h : IsFiniteTypeBG E) (k : IsFiniteTypeBG F) :
    IsFiniteTypeBG ((raw E).tensor (raw F)).build := by
  intro n
  have : ∀ i, Finite (E.cells i) := fun i => fin.mp (h i)
  have : ∀ i, Finite (F.cells i) := fun i => fin.mp (k i)
  apply fin.mpr
  let m : ((raw E).tensor (raw F)).F n → bounded E n × bounded F n :=
    fun z => by
      obtain ⟨⟨⟨i,a⟩,⟨j,b⟩⟩,hz⟩ := z
      change i+j = n at hz
      exact (⟨⟨i,by omega⟩,a⟩,⟨⟨j,by omega⟩,b⟩)
  let r : bounded E n × bounded F n → Sigma E.cells × Sigma F.cells :=
    fun z => (⟨z.1.1.val,z.1.2⟩,⟨z.2.1.val,z.2.2⟩)
  have : Finite (bounded E n × bounded F n) := by unfold bounded; infer_instance
  exact Finite.of_injective m (fun x y e => Subtype.ext (congrArg r e))
lemma prod (G H) : HasFiniteBG G → HasFiniteBG H → HasFiniteBG (prodGrp G H) := by
  rintro ⟨E,h,m,u⟩ ⟨F,k,n,w⟩
  refine ⟨_,ft E F h k,m+n,?_⟩
  intro l hl z
  change ((raw E).tensor (raw F)).F l at z
  obtain ⟨⟨⟨i,a⟩,⟨j,b⟩⟩,hz⟩ := z
  change i+j = l at hz
  by_cases e : m < i
  · exact u i e a
  · exact w j (by omega) b

namespace Bar
variable (G : Grp)
abbrev W := G.carrier × List G.carrier
def pre (x : W G) : W G := (G.one,x.1::x.2)
def d (g : G.carrier) : List G.carrier → L (W G)
  | [] => []
  | a::l => mp (act G g) ((1,a,l)::sc (-1) (mp (pre G) (d a l) ++
      if l = [] then [(1,G.one,[])] else []))
lemma eq (g : G.carrier) (x : W G) (f) :
    v (d G (G.mul g x.1) x.2) f = v (d G x.1 x.2) (fun y => f (act G g y)) := by
  rcases x with ⟨i,_|l⟩ <;> simp only [d,vm,act,G.mul_assoc,vn]
lemma con (x : W G) (f) :
    v (d G G.one (x.1::x.2)) f =
    f x - v (d G x.1 x.2) (fun y => f (pre G y)) -
      (if x.2 = [] then f (G.one,[]) else 0) := by
  rw [d,vm]
  simp only [act,G.one_mul,Prod.mk.eta,vc,vs,va,vm]
  split <;> simp <;> ring
lemma deg (l : List G.carrier) (g) :
    On (fun y : W G => y.2.length + 1 = l.length) (d G g l) := by
  induction l generalizing g with
  | nil => simp [d,On]
  | cons a l ih =>
    rw [d,onM]
    intro t ht
    replace ht := List.mem_cons.mp ht
    rcases ht with rfl|ht
    · rfl
    · revert t
      change On (fun y : W G => y.2.length + 1 = (a::l).length) _
      rw [onS,onA,onM]
      refine ⟨fun t ht => congrArg Nat.succ (ih a t ht),?_⟩
      cases l <;> simp [On]
lemma zero (a g : G.carrier) : v (d G g [a]) (fun _ => 1) = 0 := by simp [d]
lemma sq (l : List G.carrier) (g) (f : W G → ℤ) :
    v (d G g l) (fun y => v (d G y.1 y.2) f) = 0 := by
  induction l generalizing g f with
  | nil => rfl
  | cons a l ih =>
    let F := fun y => f (act G g y)
    have h := eq G g (G.one,a::l) (fun y => v (d G y.1 y.2) f)
    simp only [G.mul_one,act,eq G g] at h
    rw [h]
    refine (con G (a,l) (fun y => v (d G y.1 y.2) F)).trans ?_
    dsimp only
    have z : v (d G a l) (fun y => if y.2 = [] then F (G.one,[]) else 0) = 0 := by
      by_cases hl : l.length = 1
      · obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hl
        simp [d,act]
      · rw [← vz (d G a l)]
        apply cong
        intro t ht
        have u := deg G l a t ht
        simp [show t.2.2 ≠ [] from fun e => hl (by simp [e] at u; exact u.symm)]
    have cc (y : W G) := con G y F
    simp only [pre,cc,minus,z,show d G G.one [] = [] from rfl,vn,ite_self,sub_zero]
    rw [ih a (fun y => F (G.one,y.1::y.2))]
    ring
def bar : R G where
  X := List G.carrier
  w := List.length
  d x := d G x.1 x.2
  h x := [(1,pre G x)]
  e := [(1,G.one,[])]
  de := by simp [On]
  dd x := deg G x.2 x.1
  dh := by simp [On,pre]
  equiv := eq G
  unit := by simp
  zero := by
    rintro ⟨g,l⟩ h
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 from h)
    exact zero G a g
  sq x := sq G x.2 x.1
  con := by
    intro x f
    simp only [vc,vn,one_mul,add_zero]
    change v (d G G.one (x.1::x.2)) f + _ + _ = _
    rw [con]
    simp only [List.length_eq_zero_iff]
    ring
lemma finite (h : IsFiniteType G.carrier) : HasFiniteTypeBG G := by
  have := fin.mp h
  exact ⟨(bar G).build, fun n => fin.mpr (List.finite_length_eq G.carrier n)⟩
end Bar

def walk : ℤ → L ℤ
  | .ofNat n => (List.range n).map fun (i : ℕ) => (1,(i : ℤ))
  | .negSucc n => (List.range (n+1)).map fun (i : ℕ) => (-1,-(i : ℤ)-1)
lemma step (i : ℤ) (f : ℤ → ℤ) : v (walk (i+1)) f - v (walk i) f = f i := by
  cases i with
  | ofNat n =>
    change v (walk (.ofNat (n+1))) f - _ = _
    simp [walk,List.range_succ]
  | negSucc n =>
    cases n with
    | zero => change v (walk 0) f - _ = _; simp [walk,Int.negSucc_eq]
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      simp only [walk,List.range_succ,List.map_append,va,List.map_cons,List.map_nil,vc,vn]
      rw [show Int.negSucc (n+1) = -((↑(n+1 : ℕ)) : ℤ)-1 by omega]
      ring
lemma tel (i : ℤ) (f : ℤ → ℤ) :
    v (walk i) (fun j => f (j+1) - f j) + f 0 = f i := by
  induction i using Int.induction_on with
  | zero => simp [walk]
  | succ i ih =>
    have h := step (i : ℤ) (fun j => f (j+1) - f j)
    linarith
  | pred i ih =>
    have h := step (-(i : ℤ)-1) (fun j => f (j+1) - f j)
    rw [sub_add_cancel] at h
    linarith
def ld (x : ℤ × Bool) : L (ℤ × Bool) := if x.2 then [(1,x.1+1,false),(-1,x.1,false)] else []
def lh (x : ℤ × Bool) : L (ℤ × Bool) := if x.2 then [] else mp (fun i => (i,true)) (walk x.1)
def line : R grpZ where
  X := Bool
  w a := if a then 1 else 0
  d := ld
  h := lh
  e := [(1,(0 : ℤ),false)]
  de := by simp [On]
  dd := by unfold grpZ; rintro ⟨i,_|_⟩ <;> simp [On,ld]
  dh := by
    unfold grpZ
    rintro ⟨i,_|_⟩
    · simp only [lh,Bool.false_eq_true,if_false,onM]; intro _ _; rfl
    · simp [On,lh]
  equiv := by
    change ∀ (g : ℤ) (x : ℤ × Bool) (f : ℤ × Bool → ℤ), _
    rintro g ⟨i,_|_⟩ f <;> simp [ld,act,grpZ,Int.add_def,add_assoc]
  unit := by simp
  zero := by unfold grpZ; rintro ⟨i,_|_⟩ h <;> simp [ld]
  sq := by unfold grpZ; rintro ⟨i,_|_⟩ f <;> simp [ld]
  con := by
    unfold grpZ
    rintro ⟨i,_|_⟩ f
    · simpa [ld,lh,sub_eq_add_neg] using tel i (fun j => f (j,false))
    · simpa [ld,lh,sub_eq_add_neg] using step i (fun j => f (j,true))
lemma zfin : HasFiniteBG grpZ := by
  refine ⟨line.build, fun n => fin.mpr (@Finite.of_injective _ Bool _ (fun x : line.F n => x.val) (fun _ _ h => Subtype.ext h)),1,?_⟩
  intro n hn x
  change line.F n at x
  have h := x.property
  simp only [line] at h
  split at h <;> omega

variable (E : FreeGCW G)
abbrev Co (n) := G.carrier × E.cells n → ℤ
def cob (n) (f : Co E n) : Co E (n+1) :=
  fun x => v (E.bdry n x.2) (fun y => f (act G x.1 y))
lemma csub (n) (f g : Co E n) : cob E n (f-g) = cob E n f - cob E n g := by
  funext x
  simp [cob,minus]
lemma cc (n) (f : Co E n) : cob E _ (cob E n f) = 0 := by
  funext x
  have h := liftEq E n (E.bdry_bdry n x.2) (fun y => f (act G x.1 y))
  simpa [cob,ve,act,G.mul_assoc] using h
lemma c0 (k : ℤ) : cob E 0 (fun _ => k) = 0 := by
  funext x
  unfold cob
  rw [konst,← aug,E.aug_bdry0,mul_zero]
  rfl
lemma cx (n) (f : Co E (n+1)) (h : cob E _ f = 0) :
    ∃ g, cob E n g = f := by
  refine ⟨fun x => v (E.homotopy n x.1 x.2) f,?_⟩
  funext x
  have q := liftEq E _ (E.homotopy_succ n x.1 x.2) f
  rw [chainAdd,va,ve,vh,vg] at q
  change v _ (cob E _ f) + _ = _ at q
  rw [h] at q
  simpa [Pi.zero_def,cob] using q
lemma const (f : Co E 0) (h : cob E 0 f = 0) : ∀ x, f x = v E.eta f := by
  intro x
  have q := liftEq E _ (E.homotopy_zero x.1 x.2) f
  rw [chainAdd,va,ve] at q
  change v _ (cob E 0 f) + _ = _ at q
  rw [h] at q
  simpa [Pi.zero_def] using q.symm
lemma vertex : Nonempty (E.cells 0) := by
  have h := E.aug_eta
  cases e : E.eta with
  | nil => rw [e,aug,vn] at h; contradiction
  | cons a l => exact ⟨a.2.2⟩
lemma fg (G) : HasFiniteTypeBG G → IsFinGen G := by
  rintro ⟨E,h⟩
  obtain ⟨l,hl⟩ := h 1
  let s := (l.flatMap (E.bdry 0)).map (fun t => t.2.1)
  let p := InSubgrpGen G s
  let f : Co E 0 := fun x => if p x.1 then 1 else 0
  have z : cob E 0 f = 0 := by
    funext x
    refine (cong (l := E.bdry 0 x.2) (f := fun y => f (act G x.1 y))
      (g := fun _ => if p x.1 then 1 else 0) ?_).trans ?_
    · intro t ht
      have u : p t.2.1 := .gen _ (List.mem_map.mpr ⟨t,List.mem_flatMap.mpr ⟨_,hl _,ht⟩,rfl⟩)
      have e : p (G.mul x.1 t.2.1) ↔ p x.1 := by
        refine ⟨fun v => ?_,fun v => .mul _ _ v u⟩
        have w := InSubgrpGen.mul _ _ v (.inv _ u)
        rwa [G.mul_assoc,G.mul_right_inv,G.mul_one] at w
      simp [f,act,e]
    · rw [konst,← aug,E.aug_bdry0,mul_zero]; rfl
  obtain ⟨a⟩ := vertex E
  refine ⟨s,fun g => ?_⟩
  have q := (const E f z (g,a)).trans (const E f z (G.one,a)).symm
  simpa [f,show p G.one from .one,p] using q

local instance group (K : Grp) : Group K.carrier where
  mul := K.mul
  one := K.one
  inv := K.inv
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := K.mul_one
  inv_mul_cancel := K.mul_left_inv
lemma gp (g : G.carrier) (n) : gPow G g n = g ^ n := by
  induction n with
  | zero => exact (pow_zero g).symm
  | succ n ih => rw [gPow,ih,pow_succ']; rfl
namespace Cyc
variable (g : G.carrier)
def orb (x : G.carrier) := Set.range fun i : ℕ => g^i*x
def rep (x : G.carrier) := Classical.choose (show ∃ y, y ∈ orb g x from ⟨_,0,rfl⟩)
lemma same (hp : 0 < orderOf g) (x : G.carrier) : rep g (g*x) = rep g x := by
  have e : orb g (g*x) = orb g x := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨i+1,?_⟩
      change g^(i+1)*x = g^i*(g*x)
      rw [pow_succ,mul_assoc]
    · rintro ⟨i,rfl⟩
      refine ⟨i+(orderOf g-1),?_⟩
      change g^(i+(orderOf g-1))*(g*x) = g^i*x
      rw [← mul_assoc,← pow_succ,add_assoc,Nat.sub_add_cancel hp,pow_add,pow_orderOf_eq_one,mul_one]
  unfold rep
  exact congrArg (fun s : {s : Set G.carrier // s.Nonempty} => Classical.choose s.property)
    (show (⟨orb g (g*x),⟨_,0,rfl⟩⟩ : {s : Set G.carrier // s.Nonempty}) =
      ⟨orb g x,⟨_,0,rfl⟩⟩ from Subtype.ext e)
def tr (i : ℕ) (x : G.carrier × A) := (g^i*x.1,x.2)
def N (n : ℕ) (f : G.carrier × A → ℤ) (x : G.carrier × A) :=
  ∑ i ∈ Finset.range n, f (tr g i x)
def cutOff (x : G.carrier × A) : ℤ := if rep g x.1 = x.1 then 1 else 0
lemma norm (hp : 0 < orderOf g) (x : G.carrier × A) :
    N g (orderOf g) (cutOff g) x = 1 := by
  have e (i : ℕ) : rep g (g^i*x.1) = rep g x.1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',mul_assoc,same g hp,ih]
  have u : rep g x.1 ∈ orb g x.1 :=
    Classical.choose_spec (show ∃ y, y ∈ orb g x.1 from ⟨_,0,rfl⟩)
  obtain ⟨j,hj⟩ := u
  let k := j % orderOf g
  have hk : k < orderOf g := Nat.mod_lt _ hp
  have q : g^k*x.1 = rep g x.1 := by rw [show g^k = g^j from pow_mod_orderOf g j]; exact hj
  unfold N
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
  · simp [cutOff,tr,e,← q]
  · intro i hi h
    simp only [cutOff,tr,e]
    exact if_neg fun a => h (pow_injOn_Iio_orderOf (x := g)
      (Finset.mem_range.mp hi) hk (mul_right_cancel (a.symm.trans q.symm)))

abbrev FunC (G : Grp) (A : Type) := G.carrier × A → ℤ
def op (b : Bool) (f : FunC G A) : FunC G A :=
  if b then N g (orderOf g) f else fun x => f (tr g 1 x) - f x

lemma trL (i : ℕ) (x : G.carrier × A) : tr g 1 (tr g i x) = tr g (i+1) x := by
  simp [tr,pow_succ',mul_assoc]
lemma trR (i : ℕ) (x : G.carrier × A) : tr g i (tr g 1 x) = tr g (i+1) x := by
  simp [tr,pow_succ,mul_assoc]
lemma cyclic (F : ℕ → ℤ) (n : ℕ) (h : F n = F 0) :
    ∑ i ∈ Finset.range n, F (i+1) = ∑ i ∈ Finset.range n, F i := by
  have e := Finset.sum_range_succ' F n
  rw [Finset.sum_range_succ,h] at e
  exact (add_right_cancel e).symm
lemma shift (f : FunC G A) (x) :
    ∑ i ∈ Finset.range (orderOf g), f (tr g (i+1) x) = N g (orderOf g) f x :=
  cyclic (fun i => f (tr g i x)) _ (by simp [tr])
lemma comp (b : Bool) (f : FunC G A) : op g b (op g (!b) f) = 0 := by
  funext x
  cases b <;> simp only [op,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true,
    N,trR,trL,Finset.sum_sub_distrib,shift,Pi.zero_apply]
  all_goals exact sub_self _
lemma osub (b : Bool) (f k : FunC G A) : op g b (f-k) = op g b f - op g b k := by
  funext x
  cases b <;> simp [op,N,Finset.sum_sub_distrib]
  ring
lemma exactOp (hp : 0 < orderOf g) (b : Bool) (f : FunC G A) (h : op g b f = 0) :
    ∃ k, op g (!b) k = f := by
  cases b
  · have inv (x) (i : ℕ) : f (tr g i x) = f x := by
      induction i with
      | zero => simp [tr]
      | succ i ih =>
        rw [← trL]
        exact (sub_eq_zero.mp (show f (tr g 1 (tr g i x)) - f (tr g i x) = 0
          from congrFun h (tr g i x))).trans ih
    refine ⟨fun x => cutOff g x * f x,?_⟩
    funext x
    simp only [Bool.not_false,op,if_true]
    simp only [N,inv,← Finset.sum_mul]
    exact (congrArg (· * f x) (norm g hp x)).trans (one_mul _)
  · let F := fun (x : G.carrier × A) (i : ℕ) => cutOff g (tr g i x) * N g i f x
    let k := fun x => ∑ i ∈ Finset.range (orderOf g), F x i
    refine ⟨fun x => -k x,?_⟩
    funext x
    change -k (tr g 1 x) - -k x = f x
    have e (i : ℕ) : F (tr g 1 x) i = F x (i+1) - cutOff g (tr g (i+1) x) * f x := by
      unfold F N
      rw [Finset.sum_range_succ']
      simp only [trR]
      have z : tr g 0 x = x := by simp [tr]
      rw [z]
      ring
    have z : N g (orderOf g) f x = 0 := congrFun h x
    have u : F x (orderOf g) = F x 0 := by
      unfold F
      rw [z]
      simp [N]
    have w : k (tr g 1 x) = k x - 1 * f x := by
      unfold k
      simp only [e,Finset.sum_sub_distrib,cyclic _ _ u,← Finset.sum_mul,shift,norm g hp]
    rw [w]
    ring

lemma vsum (l : L A) (n : ℕ) (f : ℕ → A → ℤ) :
    v l (fun x => ∑ i ∈ Finset.range n, f i x) = ∑ i ∈ Finset.range n, v l (f i) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ,plus,ih]
lemma comm (n) (b : Bool) (f : Co E n) :
    cob E n (op g b f) = op g b (cob E n f) := by
  funext x
  have e (i) (y : G.carrier × E.cells n) :
      tr g i (act G x.1 y) = act G (tr g i x).1 y := by
    change (g^i*(x.1*y.1),y.2) = (g^i*x.1*y.1,y.2)
    rw [mul_assoc]
  cases b <;> simp [op,cob,N,e,minus,vsum] <;> rfl

def Good (n : ℕ) := ∀ (b : Bool) (f : Co E n), cob E n f = 0 → op g b f = 0 →
    ∃ k : Co E n, cob E n k = 0 ∧ op g (!b) k = f
lemma down (hp : 0 < orderOf g) (n : ℕ) (ih : Good E g (n+1)) : Good E g n := by
  intro b f hf h
  obtain ⟨k,hk⟩ := exactOp g hp b f h
  have u : op g (!b) (cob E n k) = 0 := by rw [← comm,hk,hf]
  obtain ⟨z,hz,w⟩ := ih (!b) _ (cc E n k) u
  rw [Bool.not_not] at w
  obtain ⟨t,rfl⟩ := cx E n z hz
  refine ⟨k - op g b t,?_,?_⟩
  · rw [csub,comm,w,sub_self]
  · have a := comp g (!b) t
    rw [Bool.not_not] at a
    rw [osub,a,sub_zero,hk]
lemma tf (G : Grp) : HasFiniteBG G → IsTorsionFree G := by
  rintro ⟨E,_,m,hm⟩ g k hk he
  rw [gp] at he
  have hp := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one (show g^k = 1 from he))
    (show 0 < k by omega)
  have aux (i n : ℕ) (hi : m < n+i) : Good E g n := by
    induction i generalizing n with
    | zero =>
      intro b f hf _
      exact ⟨f,hf,by funext x; exact (hm _ hi x.2).elim⟩
    | succ i ih => exact down E g hp n (ih _ (by omega))
  obtain ⟨f,hf,w⟩ := aux (m+1) 0 (by omega) false (fun _ => 1) (c0 E 1)
    (by funext x; simp [op])
  obtain ⟨a⟩ := vertex E
  have u : N g (orderOf g) f (G.one,a) = 1 := congrFun w (G.one,a)
  simp only [N,const E f hf,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at u
  apply orderOf_eq_one_iff.mp
  have d : (orderOf g : ℤ) ∣ 1 := ⟨_,u.symm⟩
  have p := Int.le_of_dvd (by decide : (0 : ℤ) < 1) d
  omega
end Cyc

lemma trivialOf (h : IsFiniteType G.carrier) (k : HasFiniteBG G) : IsTrivialGrp G := by
  have := fin.mp h
  have e (x : G.carrier) : x = G.one := by
    apply Cyc.tf G k x (orderOf x + orderOf x) (by have := orderOf_pos x; omega)
    rw [gp,pow_add,pow_orderOf_eq_one,one_mul]
    rfl
  exact fun x y => (e x).trans (e y).symm

def point (h : IsTrivialGrp G) : R G where
  X := Unit
  w _ := 0
  d _ := []
  h _ := []
  e := [(1,G.one,())]
  de := by simp [On]
  dd := by simp [On]
  dh := by simp [On]
  equiv := by intros; rfl
  unit := by simp
  zero := by intros; rfl
  sq := by intros; rfl
  con := by
    rintro ⟨g,⟨⟩⟩ f
    simp [h g G.one]
lemma pt (h : IsTrivialGrp G) : HasFiniteEG G := by
  refine ⟨(point h).build,⟨fun n => fin.mpr ?_,0,?_⟩,[G.one],fun x => ?_⟩
  · exact @Finite.of_injective _ Unit _ (fun x : (point h).F n => x.val)
      (fun _ _ e => Subtype.ext e)
  · intro n hn x
    change (point h).F n at x
    exact hn.ne x.property
  · simp [h x G.one]
end
end MO

open MO
theorem OMA.solution : type_of% @OMA.S_mo_253771.main := by
  have b : IsFiniteType grpZ2.carrier := fin.mpr (inferInstance : Finite Bool)
  refine ⟨fg,Cyc.tf,fun G => ⟨?_,pt⟩,Bar.finite,fun G h => ⟨trivialOf h,?_⟩,
    ?_,MO.prod,Bar.finite _ b,?_,zfin,MO.prod _ _ zfin zfin⟩
  · rintro ⟨E,k,h⟩
    exact trivialOf h ⟨E,k⟩
  · intro t
    obtain ⟨E,k,_⟩ := pt t
    exact ⟨E,k⟩
  · rintro G H ⟨E,h⟩ ⟨F,k⟩
    exact ⟨_,ft E F h k⟩
  · intro h
    exact Bool.false_ne_true (trivialOf b h false true)
