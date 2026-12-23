import OMAReductions.R_oeis_a288247_R1_H2_R1_H2_R1
import Mathlib

/-!
# Minimum-area permutation polygons in two arithmetic progressions

Based on the strip construction and coefficient method of @winsid96
in Left to Solve board notes 2549749 and 2549908. The integer test is
due to @Deldor14. The team developed new strip variants and the Lean
verification below.

In sheared coordinates a point has ordinary coordinates (t,t+h).
Each table gives affine functions of a size parameter k and a repetition
index p. A fixed row contributes one edge. A repeated row contributes
one for each p from 0 to k. Edge indices specify the cyclic order.

For ordered indices p < q put p=x, q=x+y+1, k=x+y+z+1. The other cases
use similar changes of variables. Positive constant and nonnegative
remaining coefficients prove strict positivity on the whole orthant.
The area sum is cubic at most, so four exact evaluations suffice.
-/

namespace RookTable

open OMA.S_oeis_a288247

def Good (n : ℕ) : Prop :=
  ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

end RookTable
namespace Strip
structure L where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def L.ev (u : L) (x y z : ℤ) := u.a + u.b*x + u.c*y + u.d*z
def L.add (u v : L) : L := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩
def L.sub (u v : L) : L := ⟨u.a-v.a,u.b-v.b,u.c-v.c,u.d-v.d⟩
def L.nonneg (u : L) : Bool := decide (0≤u.a ∧ 0≤u.b ∧ 0≤u.c ∧ 0≤u.d)
def L.ne (u v : L) : Bool :=
  if u.a<v.a then (v.sub u).nonneg else decide (v.a<u.a) && (u.sub v).nonneg

structure Pt (α : Type) where
  t : α
  h : α
  deriving DecidableEq
structure Ed (α : Type) where
  i : α
  j : α
  p : Pt α
  q : Pt α
def Pt.ev (a : Pt L) (x y z : ℤ) : Pt ℤ := ⟨a.t.ev x y z,a.h.ev x y z⟩
def Ed.ev (u : Ed L) (x y z : ℤ) : Ed ℤ :=
  ⟨u.i.ev x y z,u.j.ev x y z,u.p.ev x y z,u.q.ev x y z⟩
def Pt.minus (a b : Pt L) : Pt L := ⟨a.t.sub b.t,a.h.sub b.h⟩
def Pt.diff (a b : Pt ℤ) : Pt ℤ := ⟨a.t-b.t,a.h-b.h⟩
def cross (a b : Pt ℤ) := a.t*b.h-a.h*b.t

@[simp] theorem evalSub (a b : L) (x y z : ℤ) :
    (a.sub b).ev x y z=a.ev x y z-b.ev x y z := by unfold L.sub L.ev;dsimp;ring

@[simp] theorem evalAdd (a b : L) (x y z : ℤ) :
    (a.add b).ev x y z=a.ev x y z+b.ev x y z := by unfold L.add L.ev;dsimp;ring

@[simp] theorem evalMinus (a b : Pt L) (x y z : ℤ) :
    (a.minus b).ev x y z=(a.ev x y z).diff (b.ev x y z) := by
  simp [Pt.ev,Pt.minus,Pt.diff]

theorem L.bound {u : L} {x y z : ℤ} (h : u.nonneg=true)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : u.a≤u.ev x y z := by
  obtain ⟨_,b,c,d⟩:=of_decide_eq_true h
  unfold ev
  linarith only [mul_nonneg b hx,mul_nonneg c hy,mul_nonneg d hz]

theorem L.zero {u : L} {x y z : ℤ} (h : u.nonneg=true)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0≤u.ev x y z :=
  (show 0≤u.a from (of_decide_eq_true h).1).trans (bound h hx hy hz)

theorem L.distinct {u v : L} {x y z : ℤ} (h : u.ne v=true)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : u.ev x y z ≠ v.ev x y z := by
  unfold ne at h
  split at h
  · have j:=bound h hx hy hz
    rw [evalSub] at j
    simp only [sub] at j
    omega
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have j:=bound h.2 hx hy hz
  rw [evalSub] at j
  simp only [sub] at j
  omega

def posCross (u v : Pt L) : Bool :=
  decide (0<u.t.a*v.h.a-u.h.a*v.t.a ∧
          0≤u.t.a*v.h.b-u.h.a*v.t.b+u.t.b*v.h.a-u.h.b*v.t.a ∧
          0≤u.t.a*v.h.c-u.h.a*v.t.c+u.t.c*v.h.a-u.h.c*v.t.a ∧
          0≤u.t.a*v.h.d-u.h.a*v.t.d+u.t.d*v.h.a-u.h.d*v.t.a ∧
          0≤u.t.b*v.h.b-u.h.b*v.t.b ∧
          0≤u.t.b*v.h.c-u.h.b*v.t.c+u.t.c*v.h.b-u.h.c*v.t.b ∧
          0≤u.t.b*v.h.d-u.h.b*v.t.d+u.t.d*v.h.b-u.h.d*v.t.b ∧
          0≤u.t.c*v.h.c-u.h.c*v.t.c ∧
          0≤u.t.c*v.h.d-u.h.c*v.t.d+u.t.d*v.h.c-u.h.d*v.t.c ∧
          0≤u.t.d*v.h.d-u.h.d*v.t.d)

theorem posCross_sound {u v : Pt L} {x y z : ℤ} (h : posCross u v=true)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0<cross (u.ev x y z) (v.ev x y z) := by
  unfold posCross at h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩:=of_decide_eq_true h
  unfold cross Pt.ev L.ev
  dsimp
  linarith only [h0,mul_nonneg h1 (show 0≤x by positivity),
    mul_nonneg h2 (show 0≤y by positivity),
    mul_nonneg h3 (show 0≤z by positivity),
    mul_nonneg h4 (show 0≤x*x by positivity),
    mul_nonneg h5 (show 0≤x*y by positivity),
    mul_nonneg h6 (show 0≤x*z by positivity),
    mul_nonneg h7 (show 0≤y*y by positivity),
    mul_nonneg h8 (show 0≤y*z by positivity),
    mul_nonneg h9 (show 0≤z*z by positivity)]

structure Aff where
  a : ℤ
  b : ℤ
  c : ℤ
structure Frame where
  many : Bool
  ed : Ed Aff

def Aff.val (u : Aff) (k p : ℕ) : ℤ := u.a + u.b*k + u.c*p
def Frame.val (f : Frame) (k p : ℕ) : Ed ℤ :=
  ⟨f.ed.i.val k p,f.ed.j.val k p,
    ⟨f.ed.p.t.val k p,f.ed.p.h.val k p⟩,⟨f.ed.q.t.val k p,f.ed.q.h.val k p⟩⟩
def Frame.size (f : Frame) (k : ℕ) := if f.many then k+1 else 1
def Frame.rows (f : Frame) (k : ℕ) : List (Ed ℤ) := (List.range (f.size k)).map (f.val k)
def edges (fs : List Frame) (k : ℕ) : List (Ed ℤ) := fs.flatMap fun f => f.rows k
def area (fs : List Frame) (k : ℕ) : ℤ := ((edges fs k).map fun e => cross e.p e.q).sum

def Bounds (n : ℕ) (u : Ed ℤ) : Prop :=
  0≤u.i ∧ u.i<n ∧ (u.j=u.i+1 ∨ (u.i+1=n ∧ u.j=0)) ∧ u.j<n ∧
  1≤u.p.t ∧ u.p.t≤n ∧ 1≤u.p.t+u.p.h ∧ u.p.t+u.p.h≤n

def Side (a b : Ed ℤ) : Prop :=
  0 < cross (a.q.diff a.p) (b.p.diff a.p) * cross (a.q.diff a.p) (b.q.diff a.p)

def Pair (a b : Ed ℤ) : Prop :=
  a.i ≠ b.i ∧ a.p.t ≠ b.p.t ∧ a.p.t+a.p.h ≠ b.p.t+b.p.h ∧
  cross (a.q.diff a.p) (b.q.diff b.p) ≠ 0 ∧
  (a.j=b.i → a.q=b.p) ∧ (b.j=a.i → b.q=a.p) ∧
  (a.j=b.i ∨ b.j=a.i ∨ Side a b ∨ Side b a)

def sideTest (a b : Ed L) : Bool :=
  let u := a.q.minus a.p
  let v := b.p.minus a.p
  let w := b.q.minus a.p
  (posCross u v && posCross u w) || (posCross v u && posCross w u)

theorem swap (u v : Pt ℤ) : cross u v = -cross v u := by unfold cross; ring

theorem side_sound {a b : Ed L} {x y z : ℤ} (h : sideTest a b=true)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : Side (a.ev x y z) (b.ev x y z) := by
  simp only [sideTest,Bool.or_eq_true,Bool.and_eq_true] at h
  simp only [Side,Ed.ev]
  rcases h with ⟨s,t⟩|⟨s,t⟩
  · simpa only [evalMinus] using mul_pos (posCross_sound s hx hy hz) (posCross_sound t hx hy hz)
  have e:=mul_pos (posCross_sound s hx hy hz) (posCross_sound t hx hy hz)
  rw [swap,swap _ ((a.q.minus a.p).ev x y z),neg_mul_neg] at e
  simpa only [evalMinus] using e

def pairTest (a b : Ed L) : Bool :=
  let u := a.q.minus a.p
  let v := b.q.minus b.p
  a.i.ne b.i && (a.p.t.ne b.p.t && ((a.p.t.add a.p.h).ne (b.p.t.add b.p.h) &&
    ((posCross u v || posCross v u) &&
     ((a.j.ne b.i || decide (a.j=b.i ∧ a.q=b.p)) &&
     ((b.j.ne a.i || decide (b.j=a.i ∧ b.q=a.p)) &&
     (decide (a.j=b.i) || decide (b.j=a.i) || sideTest a b || sideTest b a))))))

theorem pair_sound {a b : Ed L} {x y z : ℤ} (h : pairTest a b=true)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : Pair (a.ev x y z) (b.ev x y z) := by
  simp only [pairTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨i,t,s,d,e,f,g⟩:=h
  refine ⟨L.distinct i hx hy hz,L.distinct t hx hy hz,?_,?_,?_,?_,?_⟩
  · simpa only [Ed.ev,Pt.ev,evalAdd] using L.distinct s hx hy hz
  · simp only [Ed.ev]
    rcases d with d|d
    · simpa only [evalMinus] using (posCross_sound d hx hy hz).ne'
    rw [swap]
    exact neg_ne_zero.mpr (by simpa only [evalMinus] using (posCross_sound d hx hy hz).ne')
  · rcases e with e|e
    · exact fun he => (L.distinct e hx hy hz he).elim
    simp only [Ed.ev,e.2,implies_true]
  · rcases f with f|f
    · exact fun he => (L.distinct f hx hy hz he).elim
    simp only [Ed.ev,f.2,implies_true]
  rcases g with ((g|g)|g)|g
  · exact .inl (congrArg (fun u : L => u.ev x y z) g)
  · exact .inr (.inl (congrArg (fun u : L => u.ev x y z) g))
  · exact .inr (.inr (.inl (side_sound g hx hy hz)))
  exact .inr (.inr (.inr (side_sound g hx hy hz)))

def Aff.lin (a : Aff) (k p : L) : L :=
  ⟨a.a+a.b*k.a+a.c*p.a,a.b*k.b+a.c*p.b,a.b*k.c+a.c*p.c,a.b*k.d+a.c*p.d⟩

def Frame.lin (f : Frame) (k p : L) : Ed L :=
  ⟨f.ed.i.lin k p,f.ed.j.lin k p,
    ⟨f.ed.p.t.lin k p,f.ed.p.h.lin k p⟩,⟨f.ed.q.t.lin k p,f.ed.q.h.lin k p⟩⟩

theorem eval_lin {k p : L} {x y z : ℤ} {K P : ℕ} (a : Aff)
    (hk : k.ev x y z = K) (hp : p.ev x y z = P) :
    (a.lin k p).ev x y z = a.val K P := by
  unfold Aff.val
  rw [← hk,← hp]
  simp only [Aff.lin,L.ev]
  ring

theorem eval_frame {k p : L} {x y z : ℤ} {K P : ℕ} (a : Frame)
    (hk : k.ev x y z = K) (hp : p.ev x y z = P) :
    (a.lin k p).ev x y z = a.val K P := by
  simp only [Frame.lin,Ed.ev,Pt.ev,Frame.val,eval_lin _ hk hp]


def O : L := ⟨0,0,0,0⟩
def X : L := ⟨0,1,0,0⟩
def XY : L := ⟨0,1,1,0⟩
def XY1 : L := ⟨1,1,1,0⟩
def XYZ1 : L := ⟨1,1,1,1⟩


def quick (a b : Frame) (k p q : L) : Bool :=
  pairTest (a.lin k p) (b.lin k q)

def L.xLo (u : L) : L := ⟨u.a,0,u.c,u.d⟩
def L.xHi (u : L) : L := ⟨u.a+u.b,u.b,u.c,u.d⟩
def L.yLo (u : L) : L := ⟨u.a,u.b,0,u.d⟩
def L.yHi (u : L) : L := ⟨u.a+u.c,u.b,u.c,u.d⟩

def cone (a b : Frame) (k p q : L) : Bool :=
  quick a b k p q ||
  (quick a b k.xLo p.xLo q.xLo && quick a b k.xHi p.xHi q.xHi) ||
  (quick a b k.yLo p.yLo q.yLo && quick a b k.yHi p.yHi q.yHi)

theorem quick_sound {a b : Frame} {k p q : L} {x y z : ℤ} {K P Q : ℕ}
    (h : quick a b k p q=true) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hk : k.ev x y z=K) (hp : p.ev x y z=P) (hq : q.ev x y z=Q) :
    Pair (a.val K P) (b.val K Q) := by
  have u:=pair_sound h hx hy hz
  rw [eval_frame a hk hp,eval_frame b hk hq] at u
  exact u

theorem cone_sound {a b : Frame} {k p q : L} {x y z : ℤ} {K P Q : ℕ}
    (h : cone a b k p q=true) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hk : k.ev x y z=K) (hp : p.ev x y z=P) (hq : q.ev x y z=Q) :
    Pair (a.val K P) (b.val K Q) := by
  simp only [cone,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with (h|⟨lo,hi⟩)|⟨lo,hi⟩
  · exact quick_sound h hx hy hz hk hp hq
  · by_cases e : x=0
    · subst x
      exact quick_sound lo hx hy hz (by simpa [L.xLo,L.ev] using hk)
        (by simpa [L.xLo,L.ev] using hp) (by simpa [L.xLo,L.ev] using hq)
    apply quick_sound hi (show 0≤x-1 by omega) hy hz
    all_goals simp only [L.ev,L.xHi] at hk hp hq ⊢;linarith
  by_cases e : y=0
  · subst y
    exact quick_sound lo hx hy hz (by simpa [L.yLo,L.ev] using hk)
      (by simpa [L.yLo,L.ev] using hp) (by simpa [L.yLo,L.ev] using hq)
  apply quick_sound hi hx (show 0≤y-1 by omega) hz
  all_goals simp only [L.ev,L.yHi] at hk hp hq ⊢;linarith

def posThin (u v : Pt L) : Bool :=
  decide (0<u.t.a*v.h.a-u.h.a*v.t.a ∧
          0≤u.t.a*v.h.b-u.h.a*v.t.b+u.t.b*v.h.a-u.h.b*v.t.a ∧
          0≤u.t.b*v.h.b-u.h.b*v.t.b)

theorem posThin_sound {u v : Pt L} {x : ℤ} (h : posThin u v=true)
    (hx : 0≤x) : 0<cross (u.ev x 0 0) (v.ev x 0 0) := by
  obtain ⟨h0,h1,h2⟩:=of_decide_eq_true h
  simp [cross,Pt.ev,L.ev]
  linarith only [h0,mul_nonneg h1 hx,mul_nonneg h2 (show 0≤x*x by positivity)]

def L.uneq (u v : L) : Bool :=
  if u.a<v.a then decide (u.b≤v.b) else decide (v.a<u.a ∧ v.b≤u.b)

theorem L.apart {u v : L} {x : ℤ} (h : u.uneq v=true)
    (hx : 0≤x) : u.ev x 0 0 ≠ v.ev x 0 0 := by
  unfold uneq at h
  simp [L.ev]
  split at h
  · have H : u.b≤v.b:=of_decide_eq_true h
    linarith [mul_le_mul_of_nonneg_right H hx]
  have H : v.a<u.a ∧ v.b≤u.b:=of_decide_eq_true h
  linarith [mul_le_mul_of_nonneg_right H.2 hx]
def sideThin (a b : Ed L) : Bool :=
  let u := a.q.minus a.p
  let v := b.p.minus a.p
  let w := b.q.minus a.p
  (posThin u v && posThin u w) || (posThin v u && posThin w u)


theorem sideThin_sound {a b : Ed L} {x : ℤ} (h : sideThin a b=true)
    (hx : 0≤x) : Side (a.ev x 0 0) (b.ev x 0 0) := by
  simp only [sideThin,Bool.or_eq_true,Bool.and_eq_true] at h
  simp only [Side,Ed.ev]
  rcases h with ⟨s,t⟩|⟨s,t⟩
  · simpa only [evalMinus] using mul_pos (posThin_sound s hx) (posThin_sound t hx)
  have e:=mul_pos (posThin_sound s hx) (posThin_sound t hx)
  rw [swap,swap _ ((a.q.minus a.p).ev x 0 0),neg_mul_neg] at e
  simpa only [evalMinus] using e

def pairThin (a b : Ed L) : Bool :=
  let u := a.q.minus a.p
  let v := b.q.minus b.p
  a.i.uneq b.i && (a.p.t.uneq b.p.t && ((a.p.t.add a.p.h).uneq (b.p.t.add b.p.h) &&
    ((posThin u v || posThin v u) &&
     ((a.j.uneq b.i || decide (a.j=b.i ∧ a.q=b.p)) &&
     ((b.j.uneq a.i || decide (b.j=a.i ∧ b.q=a.p)) &&
     (decide (a.j=b.i) || decide (b.j=a.i) || sideThin a b || sideThin b a))))))

theorem pairThin_sound {a b : Ed L} {x : ℤ} (h : pairThin a b=true)
    (hx : 0≤x) : Pair (a.ev x 0 0) (b.ev x 0 0) := by
  simp only [pairThin,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨i,t,s,d,e,f,g⟩:=h
  refine ⟨L.apart i hx,L.apart t hx,?_,?_,?_,?_,?_⟩
  · simpa only [Ed.ev,Pt.ev,evalAdd] using L.apart s hx
  · simp only [Ed.ev]
    rcases d with d|d
    · simpa only [evalMinus] using (posThin_sound d hx).ne'
    rw [swap]
    exact neg_ne_zero.mpr (by simpa only [evalMinus] using (posThin_sound d hx).ne')
  · rcases e with e|e
    · exact fun he => (L.apart e hx he).elim
    simp only [Ed.ev,e.2,implies_true]
  · rcases f with f|f
    · exact fun he => (L.apart f hx he).elim
    simp only [Ed.ev,f.2,implies_true]
  rcases g with ((g|g)|g)|g
  · exact .inl (congrArg (fun u : L => u.ev x 0 0) g)
  · exact .inr (.inl (congrArg (fun u : L => u.ev x 0 0) g))
  · exact .inr (.inr (.inl (sideThin_sound g hx)))
  exact .inr (.inr (.inr (sideThin_sound g hx)))


def Aff.simple (a : Aff) (g : ℕ) : L :=
  ⟨if g=0 then a.a else a.a+a.b*g,a.b,0,0⟩
def Frame.simple (a : Frame) (g : ℕ) : Ed L :=
  ⟨a.ed.i.simple g,a.ed.j.simple g,
  ⟨a.ed.p.t.simple g,a.ed.p.h.simple g⟩,⟨a.ed.q.t.simple g,a.ed.q.h.simple g⟩⟩
theorem eval_simple (a : Frame) {g K : ℕ} (_h : g≤K) :
    (a.simple g).ev (K-g) 0 0 = a.val K 0 := by
  have E : ∀ f : Aff, (f.simple g).ev (K-g) 0 0 = f.val K 0 := by
    intro f
    by_cases u : g=0
    · simp [Aff.simple,L.ev,Aff.val,u]
    simp [Aff.simple,L.ev,Aff.val,u]
    ring
  simp only [Frame.simple,Ed.ev,Pt.ev,Frame.val,E]

def across (a b : Frame) (guard : ℕ) : Bool :=
  if a.many then
    if b.many then cone a b XY X X &&
      (cone a b XYZ1 X XY1 && cone a b XYZ1 XY1 X)
    else cone a b XY X O
  else if b.many then cone a b XY O X
  else pairThin (a.simple guard) (b.simple guard)

theorem across_sound {a b : Frame} {G K P Q : ℕ}
    (h : across a b G=true) (hg : G≤K) (hp : P<a.size K) (hq : Q<b.size K) :
    Pair (a.val K P) (b.val K Q) := by
  simp only [across,Frame.size] at h hp hq
  split at h <;> rename_i ha <;> simp only [ha,↓reduceIte,Bool.false_eq_true] at hp
  · split at h <;> rename_i hb <;> simp only [hb,↓reduceIte,Bool.false_eq_true] at hq
    · simp only [Bool.and_eq_true] at h
      rcases lt_trichotomy P Q with l|l|l
      · apply cone_sound h.2.1 (Int.natCast_nonneg P) (show (0:ℤ)≤Q-P-1 by omega)
          (show (0:ℤ)≤K-Q by omega)
        all_goals simp [XYZ1,XY1,X,L.ev] <;> omega
      · apply cone_sound h.1 (Int.natCast_nonneg P) (show (0:ℤ)≤K-P by omega) (le_refl 0)
        all_goals simp [XY,X,L.ev] <;> omega
      apply cone_sound h.2.2 (Int.natCast_nonneg Q) (show (0:ℤ)≤P-Q-1 by omega)
          (show (0:ℤ)≤K-P by omega)
      all_goals simp [XYZ1,XY1,X,L.ev] <;> omega
    apply cone_sound h (Int.natCast_nonneg P) (show (0:ℤ)≤K-P by omega) (le_refl 0)
    all_goals simp [XY,X,O,L.ev] <;> omega
  split at h <;> rename_i hb <;> simp only [hb,↓reduceIte,Bool.false_eq_true] at hq
  · apply cone_sound h (Int.natCast_nonneg Q) (show (0:ℤ)≤K-Q by omega) (le_refl 0)
    all_goals simp [XY,X,O,L.ev] <;> omega

  have e:=pairThin_sound h (show (0:ℤ)≤K-G by omega)
  rw [eval_simple a hg,eval_simple b hg] at e
  have p : P=0:=by omega
  have q : Q=0:=by omega
  rwa [p,q]

def oneL : L := ⟨1,0,0,0⟩
def boundsTest (n : L) (u : Ed L) : Bool :=
  let v := u.p.t.add u.p.h
  u.i.nonneg && ((n.sub (u.i.add oneL)).nonneg &&
    (decide (u.j=u.i.add oneL ∨ (u.i.add oneL=n ∧ u.j=O)) &&
    ((n.sub (u.j.add oneL)).nonneg &&
    ((u.p.t.sub oneL).nonneg && ((n.sub u.p.t).nonneg &&
    ((v.sub oneL).nonneg && (n.sub v).nonneg))))))

theorem bounds_sound {n : L} {u : Ed L} {x y z : ℤ} {N : ℕ} (h : boundsTest n u=true)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (e : n.ev x y z=N) :
    Bounds N (u.ev x y z) := by
  simp only [boundsTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨i,j,d,l,a,b,c,f⟩:=h
  have E : oneL.ev x y z=1 := by simp [oneL,L.ev]
  have F : O.ev x y z=0 := by simp [O,L.ev]
  have H := fun {v : L} (t : v.nonneg=true) => L.zero t hx hy hz
  have J:=H j
  have Lb:=H l
  have A:=H a
  have B:=H b
  have C:=H c
  have D:=H f
  simp only [evalAdd,evalSub,E,e] at J Lb A B C D
  simp only [Bounds,Ed.ev,Pt.ev]
  refine ⟨H i,by omega,?_,by omega,by omega,by omega,by omega,by omega⟩
  rcases d with d|⟨d,r⟩
  · left;rw [d,evalAdd,E]
  right
  rw [← E,← evalAdd,d,e,r,F]
  exact ⟨rfl,rfl⟩

def single (a : Frame) (base step : ℕ) : Bool :=
  if a.many then boundsTest ⟨base,step,step,0⟩ (a.lin XY X) &&
    cone a a XYZ1 X XY1
  else boundsTest ⟨base,step,0,0⟩ (a.lin X O)

theorem single_bounds {a : Frame} {B S K P : ℕ}
    (h : single a B S=true) (hp : P<a.size K) :
    Bounds (B+S*K) (a.val K P) := by
  unfold single at h
  unfold Frame.size at hp
  split at h <;> rename_i ha <;> simp only [ha,↓reduceIte,Bool.false_eq_true] at hp
  · have D := bounds_sound (Bool.and_eq_true _ _ |>.mp h).1 (Int.natCast_nonneg P)
      (show (0:ℤ)≤K-P by omega) (le_refl 0)
      (N:=B+S*K) (by simp [L.ev];ring)
    rwa [eval_frame a (K:=K) (P:=P) (by simp [XY,L.ev]) (by simp [X,L.ev])] at D
  have D := bounds_sound h (Int.natCast_nonneg K) (le_refl 0) (le_refl 0)
    (N:=B+S*K) (by simp [L.ev])
  rwa [eval_frame a (K:=K) (P:=P) (by simp [X,L.ev]) (by simp [O,L.ev];omega)] at D

theorem pw_range {R : ℕ → ℕ → Prop} (n : ℕ)
    (h : ∀ i j : ℕ, i<j → j<n → R i j) : (List.range n).Pairwise R := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.pairwise_append]
    refine ⟨ih (fun i j l e => h i j l (by omega)),by simp,?_⟩
    simp only [List.mem_range,List.mem_singleton]
    rintro a l b rfl
    exact h a _ l (by omega)

theorem one_group {a : Frame} {B S : ℕ}
    (h : single a B S=true) (K : ℕ) : (a.rows K).Pairwise Pair := by
  rw [Frame.rows,List.pairwise_map]
  apply pw_range
  intro P Q l r
  unfold single at h
  unfold Frame.size at r
  split at h <;> rename_i ha <;> simp only [ha,↓reduceIte,Bool.false_eq_true] at r
  · have c := (Bool.and_eq_true _ _ |>.mp h).2
    apply cone_sound c (Int.natCast_nonneg P) (show (0:ℤ)≤Q-P-1 by omega)
      (show (0:ℤ)≤K-Q by omega)
    all_goals simp [XYZ1,XY1,X,L.ev] <;> omega
  omega

def scan (G : ℕ) : ℕ → List Frame → Bool
  | 0,_ => true
  | _+1,[] => true
  | n+1,a::t => (t.all fun b => across a b G) && scan G n t

def Whole (G : ℕ) (fs : List Frame) : Prop :=
  fs.Pairwise fun a b => across a b G=true

theorem join {G : ℕ} {fs : List Frame} (n : ℕ) (t : scan G n fs=true)
    (h : Whole G (fs.drop n)) : Whole G fs := by
  induction n generalizing fs with
  | zero => simpa using h
  | succ n ih =>
    cases fs with
    | nil => simp [Whole]
    | cons a fs =>
      simp only [scan,Bool.and_eq_true,List.all_eq_true] at t
      exact List.pairwise_cons.mpr ⟨t.1,ih t.2 h⟩

theorem joinAt {G : ℕ} {fs : List Frame} (offset n : ℕ)
    (t : scan G n (fs.drop offset)=true)
    (h : Whole G (fs.drop (offset+n))) : Whole G (fs.drop offset) := by
  apply join n t
  rwa [List.drop_drop]

theorem checked_pairs {G B S K : ℕ} {fs : List Frame}
    (w : Whole G fs) (h : (fs.all fun a => single a B S)=true) (g : G≤K) :
    (edges fs K).Pairwise Pair := by
  refine List.pairwise_flatMap.mpr ⟨fun a ha =>
    one_group (List.all_eq_true.mp h a ha) K,?_⟩
  apply List.Pairwise.imp _ w
  intro a b d u hu v hv
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hu
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hv
  exact across_sound d g (List.mem_range.mp hp) (List.mem_range.mp hq)

theorem checked_bounds {B S K : ℕ} {fs : List Frame}
    (h : (fs.all fun a => single a B S)=true) :
    ∀ u ∈ edges fs K, Bounds (B+S*K) u := by
  intro u hu
  obtain ⟨a,ha,hu⟩:=List.mem_flatMap.mp hu
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hu
  exact single_bounds (List.all_eq_true.mp h a ha) (List.mem_range.mp hp)

theorem edge_length (fs : List Frame) (K : ℕ) :
    (edges fs K).length=fs.length+(fs.filter Frame.many).length*K := by
  induction fs with
  | nil => simp [edges]
  | cons a fs ih =>
    change (a.rows K ++ edges fs K).length = _
    rw [List.length_append,ih]
    by_cases h : a.many <;>
      simp [Frame.rows,Frame.size,h,add_mul] <;> omega

end Strip

namespace Strip


-- The determinant in (t,h) is also the determinant in (x,y)=(t,t+h).
-- A sum of products of affine terms over p=0,...,n-1, multiplied by six.
private def areaProd (u v : Aff) (k n : ℕ) : ℤ :=
  let m := (n : ℤ)
  let a := (u.a + u.b*k)
  let b := (v.a + v.b*k)
  6*m*a*b + 3*m*(m-1)*(a*v.c + b*u.c) + m*(m-1)*(2*m-1)*u.c*v.c

private theorem areaProd_succ (u v : Aff) (k n : ℕ) :
    areaProd u v k (n+1) = areaProd u v k n + 6*u.val k n*v.val k n := by
  simp only [areaProd, Aff.val, Nat.cast_add, Nat.cast_one]
  ring

private theorem area_row (f : Frame) (k n : ℕ) :
    6 * (((List.range n).map (f.val k)).map (fun e => cross e.p e.q)).sum =
      areaProd f.ed.p.t f.ed.q.h k n - areaProd f.ed.p.h f.ed.q.t k n := by
  induction n with
  | zero => simp [areaProd]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, mul_add, ih,
      areaProd_succ, areaProd_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Frame.val, cross]
    ring

private def areaTerm (f : Frame) (u v : Aff) (k : ℕ) :=
  areaProd u v k (f.size k)

private theorem area_cons_six (f : Frame) (fs : List Frame) (k : ℕ) :
    6 * area (f::fs) k =
      areaTerm f f.ed.p.t f.ed.q.h k - areaTerm f f.ed.p.h f.ed.q.t k + 6 * area fs k := by
  simp only [area, edges, List.flatMap_cons, List.map_append, List.sum_append,
    mul_add, Frame.rows, area_row, areaTerm]

-- Six times the cubic interpolating u,v,w,z at 0,1,2,3.
private def areaBlend (k u v w z : ℤ) : ℤ :=
  -(k-1)*(k-2)*(k-3)*u + 3*k*(k-2)*(k-3)*v - 3*k*(k-1)*(k-3)*w + k*(k-1)*(k-2)*z

set_option maxHeartbeats 800000 in
private theorem areaTerm_interp (f : Frame) (u v : Aff) (k : ℕ) :
    6 * areaTerm f u v k =
      areaBlend k (areaTerm f u v 0) (areaTerm f u v 1)
        (areaTerm f u v 2) (areaTerm f u v 3) := by
  cases h : f.many <;> simp [areaTerm, areaProd, Frame.size, h, areaBlend] <;> ring

private theorem area_interp (fs : List Frame) (k : ℕ) :
    6 * (6 * area fs k) =
      areaBlend k (6 * area fs 0) (6 * area fs 1) (6 * area fs 2) (6 * area fs 3) := by
  induction fs with
  | nil => simp [area, edges, areaBlend]
  | cons f fs ih =>
    simp only [area_cons_six]
    rw [mul_add, mul_sub, ih, areaTerm_interp, areaTerm_interp]
    unfold areaBlend
    ring

def areaTest (fs : List Frame) (base step : ℕ) : Bool :=
  decide (area fs 0 = (base:ℤ)-2 ∧ area fs 1 = (base:ℤ)+step-2 ∧
    area fs 2 = (base:ℤ)+step*2-2 ∧ area fs 3 = (base:ℤ)+step*3-2)

theorem area_sound {fs : List Frame} {base step : ℕ}
    (h : areaTest fs base step = true) (k : ℕ) :
    area fs k = (base:ℤ)+step*k-2 := by
  unfold areaTest at h
  obtain ⟨h0,h1,h2,h3⟩ := of_decide_eq_true h
  have hs := area_interp fs k
  rw [h0,h1,h2,h3] at hs
  unfold areaBlend at hs
  apply mul_left_cancel₀ (by decide : (36:ℤ) ≠ 0)
  linear_combination hs

end Strip


namespace Strip

open OMA.S_oeis_a288247

private theorem pair_flip {a b : Ed ℤ} (h : Pair a b) : Pair b a := by
  obtain ⟨i,x,y,d,p,q,u⟩ := h
  refine ⟨i.symm,x.symm,y.symm,?_,q,p,?_⟩
  · have eq : cross (b.q.diff b.p) (a.q.diff a.p) = -cross (a.q.diff a.p) (b.q.diff b.p) := by
      unfold cross
      ring
    rw [eq]
    exact neg_ne_zero.mpr d
  · tauto

private def xy (p : Pt ℤ) : ℤ × ℤ := (p.t,p.t+p.h)

private theorem xy_det (p q : Pt ℤ) : det (xy p) (xy q) = cross p q := by
  simp only [det, xy, cross]
  ring

private theorem xy_diff (p q : Pt ℤ) : xy p - xy q = xy (p.diff q) := by
  apply Prod.ext
  · rfl
  · simp only [Prod.snd_sub, xy, Pt.diff]
    ring

private theorem pair_integer (a b : Ed ℤ) (h : Pair a b) :
    let u := xy a.q - xy a.p
    let z := xy b.q - xy b.p
    let w := xy b.p - xy a.p
    let D := det u z
    let T := det w z
    let S := det w u
    D ≠ 0 ∧ (a.j ≠ b.i → b.j ≠ a.i → 0 < T*(T-D) ∨ 0 < S*(S-D)) := by
  simp only [xy_diff, xy_det]
  obtain ⟨_,_,_,d,_,_,cases⟩ := h
  refine ⟨d, ?_⟩
  intro hij hji
  rcases cases with hab|hba|f|g
  · exact (hij hab).elim
  · exact (hji hba).elim
  · right
    unfold Side cross Pt.diff at f
    unfold cross Pt.diff
    convert f using 1
    ring
  · left
    unfold Side cross Pt.diff at g
    unfold cross Pt.diff
    convert g using 1
    ring

private theorem row_ends {n : ℕ} (a : Ed ℤ) (h : Bounds n a) (i : Fin n)
    (hi : a.i = i.val) : a.j = (nextVertex i).val := by
  change a.j = (↑((i.val+1)%n) : ℤ)
  obtain ⟨_,_,c,hj,_⟩ := h
  rcases c with c|⟨c,d⟩
  · rw [Nat.mod_eq_of_lt (by omega : i.val+1<n)]
    omega
  · rw [show i.val+1=n by omega, Nat.mod_self]
    omega

private theorem make_perm {n : ℕ} (f : Fin n → ℤ)
    (bd : ∀ i, 1 ≤ f i ∧ f i ≤ n) (sep : ∀ i j, i ≠ j → f i ≠ f j) :
    ∃ x : Equiv.Perm (Fin n), ∀ i, (↑(x i).val : ℤ)+1 = f i := by
  let g : Fin n → Fin n := fun i => ⟨(f i - 1).toNat, by have := bd i; omega⟩
  have hg (i) : (↑(g i).val : ℤ)+1 = f i := by
    have := bd i
    dsimp [g]
    omega
  have hi : Function.Injective g := by
    intro i j h
    by_contra hn
    apply sep i j hn
    rw [← hg i, ← hg j, h]
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi),hg⟩

private theorem assemble_ordered {n : ℕ} (hn : 20<n) (g : Fin n → Ed ℤ)
    (bd : ∀ i, Bounds n (g i)) (ord : ∀ i, (g i).i = i.val)
    (pr : ∀ i j, i ≠ j → Pair (g i) (g j))
    (ar : ∑ i, cross (g i).p (g i).q = (n:ℤ)-2) : RookTable.Good n := by
  have finish (i) : (g i).j = (nextVertex i).val := row_ends (g i) (bd i) i (ord i)
  have link (i) : (g i).q = (g (nextVertex i)).p := by
    have hi : i ≠ nextVertex i := by
      intro h
      have hh := congrArg Fin.val h
      change i.val = (i.val+1)%n at hh
      by_cases hlt : i.val+1<n
      · rw [Nat.mod_eq_of_lt hlt] at hh
        omega
      · rw [show i.val+1=n by omega, Nat.mod_self] at hh
        omega
    apply (pr i _ hi).2.2.2.2.1
    rw [finish,ord]
  obtain ⟨x,hx⟩ := make_perm (fun i => (g i).p.t)
    (fun i => ⟨(bd i).2.2.2.2.1,(bd i).2.2.2.2.2.1⟩)
    (fun i j h => (pr i j h).2.1)
  obtain ⟨y,hy⟩ := make_perm (fun i => (g i).p.t+(g i).p.h)
    (fun i => (bd i).2.2.2.2.2.2)
    (fun i j h => (pr i j h).2.2.1)
  have hp (i) : point x y i = xy (g i).p := Prod.ext (hx i) (hy i)
  have hq (i) : point x y (nextVertex i) = xy (g i).q := by rw [hp,link]
  refine ⟨x,y,?_,?_⟩
  · intro i j h
    have hit := pair_integer _ _ (pr i j h)
    rw [finish,finish,ord,ord] at hit
    simp only [hq,hp] at *
    exact ⟨hit.1,fun u v => hit.2 (by exact_mod_cast (Fin.val_inj.not.mpr u))
      (by exact_mod_cast (Fin.val_inj.not.mpr v))⟩
  · unfold twiceArea
    have eq (i) : det (point x y i) (point x y (nextVertex i)) =
        cross (g i).p (g i).q := by rw [hq,hp,xy_det]
    simp only [eq,ar]
    omega

private theorem assemble_unordered {n : ℕ} (hn : 20<n) (g : Fin n → Ed ℤ)
    (bd : ∀ i, Bounds n (g i))
    (pr : ∀ i j, i ≠ j → Pair (g i) (g j))
    (ar : ∑ i, cross (g i).p (g i).q = (n:ℤ)-2) : RookTable.Good n := by
  let f : Fin n → Fin n := fun i => ⟨(g i).i.toNat,by have := (bd i).2.1; omega⟩
  have hf (i) : (↑(f i).val : ℤ) = (g i).i := Int.toNat_of_nonneg (bd i).1
  have inj : Function.Injective f := by
    intro i j h
    by_contra hij
    apply (pr i j hij).1
    rw [← hf i, ← hf j, h]
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine assemble_ordered hn (fun i => g (e.symm i)) (fun i => bd _) ?_
    (fun i j h => pr _ _ (e.symm.injective.ne h)) ?_
  · intro i
    rw [← hf]
    change (↑(e (e.symm i)).val : ℤ) = _
    rw [e.apply_symm_apply]
  · exact (e.symm.sum_comp (fun i => cross (g i).p (g i).q)).trans ar

theorem assemble {n : ℕ} (hn : 20<n) (es : List (Ed ℤ))
    (len : es.length=n) (bd : ∀ u ∈ es, Bounds n u) (pr : es.Pairwise Pair)
    (ar : (es.map fun e => cross e.p e.q).sum=(n:ℤ)-2) : RookTable.Good n := by
  subst n
  refine assemble_unordered hn es.get (fun i => bd _ (es.get_mem i)) ?_ ?_
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact List.pairwise_iff_get.mp pr i j h
    · exact pair_flip (List.pairwise_iff_get.mp pr j i h)
  · have eq := List.map_ofFn (f:=es.get) (g:=fun e => cross e.p e.q)
    rw [List.ofFn_get] at eq
    rw [eq,List.sum_ofFn] at ar
    exact ar

end Strip

namespace Strip
theorem realize {fs : List Frame} {G B S : ℕ}
    (c : Whole G fs)
    (len : fs.length=B) (step : (fs.filter Frame.many).length=S)
    (h : (fs.all fun a => single a B S)=true) (ha : areaTest fs B S=true)
    (hb : 20<B) (K : ℕ) (g : G≤K) :
    RookTable.Good (B+S*K) := by
  apply assemble (n:=B+S*K) (by omega) (edges fs K)
  · rw [edge_length,len,step]
  · exact checked_bounds h
  · exact checked_pairs c h g
  · simpa only [area,Nat.cast_add,Nat.cast_mul] using area_sound ha K

theorem doneAt {G N : ℕ} {fs : List Frame} (e : fs.length=N) :
    Whole G (fs.drop N) := by
  simp [Whole,← e]
def f225x0 : List Frame := [
  ⟨false,⟨⟨0,0,0⟩,⟨1,0,0⟩,⟨⟨23,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨9,0,0⟩,⟨4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨1,0,0⟩,⟨2,0,0⟩,⟨⟨9,0,0⟩,⟨4,0,0⟩⟩,⟨⟨17,0,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨2,0,0⟩,⟨3,0,0⟩,⟨⟨17,0,0⟩,⟨1,0,0⟩⟩,⟨⟨2,0,0⟩,⟨5,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨3,0,0⟩,⟨4,0,0⟩,⟨⟨2,0,0⟩,⟨5,0,0⟩⟩,⟨⟨13,0,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨4,0,0⟩,⟨5,0,0⟩,⟨⟨13,0,0⟩,⟨2,0,0⟩⟩,⟨⟨20,0,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨5,0,0⟩,⟨6,0,0⟩,⟨⟨20,0,0⟩,⟨0,0,0⟩⟩,⟨⟨1,0,0⟩,⟨4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨6,0,0⟩,⟨7,0,0⟩,⟨⟨1,0,0⟩,⟨4,0,0⟩⟩,⟨⟨15,0,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨7,0,0⟩,⟨8,0,0⟩,⟨⟨15,0,0⟩,⟨1,0,0⟩⟩,⟨⟨10,0,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨8,0,0⟩,⟨9,0,0⟩,⟨⟨10,0,0⟩,⟨2,0,0⟩⟩,⟨⟨19,0,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨9,0,0⟩,⟨10,0,0⟩,⟨⟨19,0,0⟩,⟨0,0,0⟩⟩,⟨⟨22,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨10,0,0⟩,⟨11,0,0⟩,⟨⟨22,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨5,0,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨11,0,0⟩,⟨12,0,0⟩,⟨⟨5,0,0⟩,⟨-2,0,0⟩⟩,⟨⟨18,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨12,0,0⟩,⟨13,0,0⟩,⟨⟨18,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨4,0,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨13,0,0⟩,⟨14,0,0⟩,⟨⟨4,0,0⟩,⟨-2,0,0⟩⟩,⟨⟨7,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨14,0,0⟩,⟨15,0,0⟩,⟨⟨7,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨3,0,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨15,0,0⟩,⟨16,0,0⟩,⟨⟨3,0,0⟩,⟨-2,0,0⟩⟩,⟨⟨11,0,0⟩,⟨-3,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨16,0,0⟩,⟨17,0,0⟩,⟨⟨11,0,0⟩,⟨-3,0,0⟩⟩,⟨⟨16,0,0⟩,⟨-5,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨17,0,0⟩,⟨18,0,0⟩,⟨⟨16,0,0⟩,⟨-5,0,0⟩⟩,⟨⟨14,0,0⟩,⟨-4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨18,0,0⟩,⟨19,0,0⟩,⟨⟨14,0,0⟩,⟨-4,0,0⟩⟩,⟨⟨21,0,0⟩,⟨-7,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨19,0,0⟩,⟨20,0,0⟩,⟨⟨21,0,0⟩,⟨-7,0,0⟩⟩,⟨⟨12,0,0⟩,⟨-3,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨20,0,0⟩,⟨21,0,0⟩,⟨⟨12,0,0⟩,⟨-3,0,0⟩⟩,⟨⟨6,0,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨21,0,0⟩,⟨22,0,0⟩,⟨⟨6,0,0⟩,⟨-2,0,0⟩⟩,⟨⟨24,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨22,0,0⟩,⟨23,0,0⟩,⟨⟨24,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨123,6,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨23,0,0⟩,⟨24,0,0⟩,⟨⟨123,6,0⟩,⟨-2,0,0⟩⟩,⟨⟨52,2,0⟩,⟨-1,0,0⟩⟩⟩⟩]

def f225x24 : List Frame := [
  ⟨false,⟨⟨24,0,0⟩,⟨25,0,0⟩,⟨⟨52,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨126,6,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨25,0,0⟩,⟨26,0,0⟩,⟨⟨126,6,0⟩,⟨-2,0,0⟩⟩,⟨⟨53,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨26,0,0⟩,⟨27,0,0⟩,⟨⟨53,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨129,6,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨27,0,0⟩,⟨28,0,0⟩,⟨⟨129,6,0⟩,⟨-2,0,0⟩⟩,⟨⟨54,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨28,0,0⟩,⟨29,0,0⟩,⟨⟨54,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨132,6,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨29,0,0⟩,⟨30,0,0⟩,⟨⟨132,6,0⟩,⟨-2,0,0⟩⟩,⟨⟨55,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨30,0,0⟩,⟨31,0,0⟩,⟨⟨55,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨135,6,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨31,0,0⟩,⟨32,0,0⟩,⟨⟨135,6,0⟩,⟨-2,0,0⟩⟩,⟨⟨56,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨32,0,0⟩,⟨33,0,0⟩,⟨⟨56,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨139,6,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨33,0,0⟩,⟨34,0,0⟩,⟨⟨139,6,0⟩,⟨-2,0,0⟩⟩,⟨⟨57,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨34,0,0⟩,⟨35,0,0⟩,⟨⟨57,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨142,6,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨35,0,0⟩,⟨36,0,0⟩,⟨⟨142,6,0⟩,⟨-2,0,0⟩⟩,⟨⟨58,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨36,0,2⟩,⟨37,0,2⟩,⟨⟨58,2,1⟩,⟨-1,0,0⟩⟩,⟨⟨146,6,3⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨37,0,2⟩,⟨38,0,2⟩,⟨⟨146,6,3⟩,⟨-2,0,0⟩⟩,⟨⟨59,2,1⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨38,2,0⟩,⟨39,2,0⟩,⟨⟨59,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨149,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨39,2,0⟩,⟨40,2,0⟩,⟨⟨149,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨60,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨40,2,0⟩,⟨41,2,0⟩,⟨⟨60,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨152,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨41,2,0⟩,⟨42,2,0⟩,⟨⟨152,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨61,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨42,2,0⟩,⟨43,2,0⟩,⟨⟨61,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨155,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨43,2,0⟩,⟨44,2,0⟩,⟨⟨155,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨62,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨44,2,0⟩,⟨45,2,0⟩,⟨⟨62,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨158,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨45,2,0⟩,⟨46,2,0⟩,⟨⟨158,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨63,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨46,2,0⟩,⟨47,2,0⟩,⟨⟨63,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨161,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨47,2,0⟩,⟨48,2,0⟩,⟨⟨161,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨64,3,0⟩,⟨-1,0,0⟩⟩⟩⟩]

def f225x48 : List Frame := [
  ⟨false,⟨⟨48,2,0⟩,⟨49,2,0⟩,⟨⟨64,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨167,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨49,2,0⟩,⟨50,2,0⟩,⟨⟨167,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨65,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨50,2,0⟩,⟨51,2,0⟩,⟨⟨65,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨170,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨51,2,0⟩,⟨52,2,0⟩,⟨⟨170,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨66,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨52,2,0⟩,⟨53,2,0⟩,⟨⟨66,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨176,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨53,2,0⟩,⟨54,2,0⟩,⟨⟨176,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨67,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨54,2,0⟩,⟨55,2,0⟩,⟨⟨67,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨179,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨55,2,0⟩,⟨56,2,0⟩,⟨⟨179,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨68,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨56,2,0⟩,⟨57,2,0⟩,⟨⟨68,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨182,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨57,2,0⟩,⟨58,2,0⟩,⟨⟨182,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨69,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨58,2,0⟩,⟨59,2,0⟩,⟨⟨69,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨185,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨59,2,0⟩,⟨60,2,0⟩,⟨⟨185,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨70,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨60,2,0⟩,⟨61,2,0⟩,⟨⟨70,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨188,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨61,2,0⟩,⟨62,2,0⟩,⟨⟨188,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨71,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨62,2,0⟩,⟨63,2,0⟩,⟨⟨71,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨191,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨63,2,0⟩,⟨64,2,0⟩,⟨⟨191,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨72,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨64,2,0⟩,⟨65,2,0⟩,⟨⟨72,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨194,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨65,2,0⟩,⟨66,2,0⟩,⟨⟨194,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨73,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨66,2,2⟩,⟨67,2,2⟩,⟨⟨73,3,1⟩,⟨-1,0,0⟩⟩,⟨⟨197,9,3⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨67,2,2⟩,⟨68,2,2⟩,⟨⟨197,9,3⟩,⟨-2,0,0⟩⟩,⟨⟨74,3,1⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨68,4,0⟩,⟨69,4,0⟩,⟨⟨74,4,0⟩,⟨-1,0,0⟩⟩,⟨⟨200,12,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨69,4,0⟩,⟨70,4,0⟩,⟨⟨200,12,0⟩,⟨-2,0,0⟩⟩,⟨⟨209,12,0⟩,⟨-3,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨70,4,0⟩,⟨71,4,0⟩,⟨⟨209,12,0⟩,⟨-3,0,0⟩⟩,⟨⟨216,12,0⟩,⟨-4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨71,4,0⟩,⟨72,4,0⟩,⟨⟨216,12,0⟩,⟨-4,0,0⟩⟩,⟨⟨207,12,0⟩,⟨-5,0,0⟩⟩⟩⟩]

def f225x72 : List Frame := [
  ⟨false,⟨⟨72,4,0⟩,⟨73,4,0⟩,⟨⟨207,12,0⟩,⟨-5,0,0⟩⟩,⟨⟨217,12,0⟩,⟨-4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨73,4,0⟩,⟨74,4,0⟩,⟨⟨217,12,0⟩,⟨-4,0,0⟩⟩,⟨⟨215,12,0⟩,⟨-5,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨74,4,0⟩,⟨75,4,0⟩,⟨⟨215,12,0⟩,⟨-5,0,0⟩⟩,⟨⟨117,6,0⟩,⟨-38,-2,0⟩⟩⟩⟩,
  ⟨false,⟨⟨75,4,0⟩,⟨76,4,0⟩,⟨⟨117,6,0⟩,⟨-38,-2,0⟩⟩,⟨⟨218,12,0⟩,⟨-4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨76,4,0⟩,⟨77,4,0⟩,⟨⟨218,12,0⟩,⟨-4,0,0⟩⟩,⟨⟨201,12,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨77,4,0⟩,⟨78,4,0⟩,⟨⟨201,12,0⟩,⟨-2,0,0⟩⟩,⟨⟨76,4,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨78,4,0⟩,⟨79,4,0⟩,⟨⟨76,4,0⟩,⟨-1,0,0⟩⟩,⟨⟨205,12,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨79,4,0⟩,⟨80,4,0⟩,⟨⟨205,12,0⟩,⟨-2,0,0⟩⟩,⟨⟨77,4,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨80,4,0⟩,⟨81,4,0⟩,⟨⟨77,4,0⟩,⟨-1,0,0⟩⟩,⟨⟨224,12,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨81,4,0⟩,⟨82,4,0⟩,⟨⟨224,12,0⟩,⟨-2,0,0⟩⟩,⟨⟨79,4,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨82,4,0⟩,⟨83,4,0⟩,⟨⟨79,4,0⟩,⟨-1,0,0⟩⟩,⟨⟨225,12,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨83,4,0⟩,⟨84,4,0⟩,⟨⟨225,12,0⟩,⟨0,0,0⟩⟩,⟨⟨78,4,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨84,4,0⟩,⟨85,4,0⟩,⟨⟨78,4,0⟩,⟨-1,0,0⟩⟩,⟨⟨221,12,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨85,4,0⟩,⟨86,4,0⟩,⟨⟨221,12,0⟩,⟨0,0,0⟩⟩,⟨⟨220,12,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨86,4,0⟩,⟨87,4,0⟩,⟨⟨220,12,0⟩,⟨0,0,0⟩⟩,⟨⟨75,4,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨87,4,0⟩,⟨88,4,0⟩,⟨⟨75,4,0⟩,⟨-1,0,0⟩⟩,⟨⟨219,12,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨88,4,0⟩,⟨89,4,0⟩,⟨⟨219,12,0⟩,⟨0,0,0⟩⟩,⟨⟨51,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨89,4,0⟩,⟨90,4,0⟩,⟨⟨51,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨211,12,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨90,4,0⟩,⟨91,4,0⟩,⟨⟨211,12,0⟩,⟨0,0,0⟩⟩,⟨⟨50,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨91,4,0⟩,⟨92,4,0⟩,⟨⟨50,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨208,12,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨92,4,0⟩,⟨93,4,0⟩,⟨⟨208,12,0⟩,⟨0,0,0⟩⟩,⟨⟨49,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨93,4,0⟩,⟨94,4,0⟩,⟨⟨49,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨204,12,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨94,4,0⟩,⟨95,4,0⟩,⟨⟨204,12,0⟩,⟨0,0,0⟩⟩,⟨⟨48,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨95,6,-2⟩,⟨96,6,-2⟩,⟨⟨48,1,1⟩,⟨-1,0,0⟩⟩,⟨⟨196,9,3⟩,⟨0,0,0⟩⟩⟩⟩]

def f225x96 : List Frame := [
  ⟨true,⟨⟨96,6,-2⟩,⟨97,6,-2⟩,⟨⟨196,9,3⟩,⟨0,0,0⟩⟩,⟨⟨47,1,1⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨97,6,0⟩,⟨98,6,0⟩,⟨⟨47,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨187,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨98,6,0⟩,⟨99,6,0⟩,⟨⟨187,9,0⟩,⟨0,0,0⟩⟩,⟨⟨46,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨99,6,0⟩,⟨100,6,0⟩,⟨⟨46,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨184,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨100,6,0⟩,⟨101,6,0⟩,⟨⟨184,9,0⟩,⟨0,0,0⟩⟩,⟨⟨45,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨101,6,0⟩,⟨102,6,0⟩,⟨⟨45,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨181,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨102,6,0⟩,⟨103,6,0⟩,⟨⟨181,9,0⟩,⟨0,0,0⟩⟩,⟨⟨44,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨103,6,0⟩,⟨104,6,0⟩,⟨⟨44,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨178,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨104,6,0⟩,⟨105,6,0⟩,⟨⟨178,9,0⟩,⟨0,0,0⟩⟩,⟨⟨43,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨105,6,0⟩,⟨106,6,0⟩,⟨⟨43,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨175,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨106,6,0⟩,⟨107,6,0⟩,⟨⟨175,9,0⟩,⟨0,0,0⟩⟩,⟨⟨42,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨107,6,0⟩,⟨108,6,0⟩,⟨⟨42,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨172,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨108,6,0⟩,⟨109,6,0⟩,⟨⟨172,9,0⟩,⟨0,0,0⟩⟩,⟨⟨41,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨109,6,0⟩,⟨110,6,0⟩,⟨⟨41,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨169,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨110,6,0⟩,⟨111,6,0⟩,⟨⟨169,9,0⟩,⟨0,0,0⟩⟩,⟨⟨40,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨111,6,0⟩,⟨112,6,0⟩,⟨⟨40,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨166,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨112,6,0⟩,⟨113,6,0⟩,⟨⟨166,9,0⟩,⟨0,0,0⟩⟩,⟨⟨39,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨113,6,0⟩,⟨114,6,0⟩,⟨⟨39,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨163,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨114,6,0⟩,⟨115,6,0⟩,⟨⟨163,9,0⟩,⟨0,0,0⟩⟩,⟨⟨38,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨115,6,0⟩,⟨116,6,0⟩,⟨⟨38,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨160,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨116,6,0⟩,⟨117,6,0⟩,⟨⟨160,9,0⟩,⟨0,0,0⟩⟩,⟨⟨37,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨117,6,0⟩,⟨118,6,0⟩,⟨⟨37,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨157,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨118,6,0⟩,⟨119,6,0⟩,⟨⟨157,9,0⟩,⟨0,0,0⟩⟩,⟨⟨36,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨119,6,0⟩,⟨120,6,0⟩,⟨⟨36,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨154,9,0⟩,⟨0,0,0⟩⟩⟩⟩]

def f225x120 : List Frame := [
  ⟨false,⟨⟨120,6,0⟩,⟨121,6,0⟩,⟨⟨154,9,0⟩,⟨0,0,0⟩⟩,⟨⟨35,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨121,6,0⟩,⟨122,6,0⟩,⟨⟨35,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨151,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨122,6,0⟩,⟨123,6,0⟩,⟨⟨151,9,0⟩,⟨0,0,0⟩⟩,⟨⟨34,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨123,6,0⟩,⟨124,6,0⟩,⟨⟨34,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨148,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨124,6,0⟩,⟨125,6,0⟩,⟨⟨148,9,0⟩,⟨0,0,0⟩⟩,⟨⟨33,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨125,8,-2⟩,⟨126,8,-2⟩,⟨⟨33,0,1⟩,⟨-1,0,0⟩⟩,⟨⟨145,6,3⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨126,8,-2⟩,⟨127,8,-2⟩,⟨⟨145,6,3⟩,⟨0,0,0⟩⟩,⟨⟨32,0,1⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨127,8,0⟩,⟨128,8,0⟩,⟨⟨32,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨141,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨128,8,0⟩,⟨129,8,0⟩,⟨⟨141,6,0⟩,⟨0,0,0⟩⟩,⟨⟨31,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨129,8,0⟩,⟨130,8,0⟩,⟨⟨31,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨138,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨130,8,0⟩,⟨131,8,0⟩,⟨⟨138,6,0⟩,⟨0,0,0⟩⟩,⟨⟨30,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨131,8,0⟩,⟨132,8,0⟩,⟨⟨30,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨134,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨132,8,0⟩,⟨133,8,0⟩,⟨⟨134,6,0⟩,⟨0,0,0⟩⟩,⟨⟨29,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨133,8,0⟩,⟨134,8,0⟩,⟨⟨29,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨131,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨134,8,0⟩,⟨135,8,0⟩,⟨⟨131,6,0⟩,⟨0,0,0⟩⟩,⟨⟨28,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨135,8,0⟩,⟨136,8,0⟩,⟨⟨28,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨128,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨136,8,0⟩,⟨137,8,0⟩,⟨⟨128,6,0⟩,⟨0,0,0⟩⟩,⟨⟨27,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨137,8,0⟩,⟨138,8,0⟩,⟨⟨27,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨125,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨138,8,0⟩,⟨139,8,0⟩,⟨⟨125,6,0⟩,⟨0,0,0⟩⟩,⟨⟨26,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨139,8,0⟩,⟨140,8,0⟩,⟨⟨26,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨122,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨140,8,0⟩,⟨141,8,0⟩,⟨⟨122,6,0⟩,⟨0,0,0⟩⟩,⟨⟨25,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨141,8,0⟩,⟨142,8,0⟩,⟨⟨25,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨119,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨142,8,0⟩,⟨143,8,0⟩,⟨⟨119,6,0⟩,⟨0,0,0⟩⟩,⟨⟨86,4,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨143,8,0⟩,⟨144,8,0⟩,⟨⟨86,4,0⟩,⟨1,0,0⟩⟩,⟨⟨120,6,0⟩,⟨0,0,0⟩⟩⟩⟩]

def f225x144 : List Frame := [
  ⟨false,⟨⟨144,8,0⟩,⟨145,8,0⟩,⟨⟨120,6,0⟩,⟨0,0,0⟩⟩,⟨⟨88,4,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨145,8,0⟩,⟨146,8,0⟩,⟨⟨88,4,0⟩,⟨1,0,0⟩⟩,⟨⟨136,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨146,8,0⟩,⟨147,8,0⟩,⟨⟨136,6,0⟩,⟨0,0,0⟩⟩,⟨⟨97,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨147,8,0⟩,⟨148,8,0⟩,⟨⟨97,5,0⟩,⟨1,0,0⟩⟩,⟨⟨143,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨148,8,0⟩,⟨149,8,0⟩,⟨⟨143,6,0⟩,⟨0,0,0⟩⟩,⟨⟨98,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨149,8,0⟩,⟨150,8,0⟩,⟨⟨98,5,0⟩,⟨1,0,0⟩⟩,⟨⟨162,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨150,8,0⟩,⟨151,8,0⟩,⟨⟨162,9,0⟩,⟨0,0,0⟩⟩,⟨⟨99,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨151,8,0⟩,⟨152,8,0⟩,⟨⟨99,5,0⟩,⟨1,0,0⟩⟩,⟨⟨164,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨152,8,0⟩,⟨153,8,0⟩,⟨⟨164,9,0⟩,⟨0,0,0⟩⟩,⟨⟨109,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨153,8,0⟩,⟨154,8,0⟩,⟨⟨109,6,0⟩,⟨1,0,0⟩⟩,⟨⟨171,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨154,8,0⟩,⟨155,8,0⟩,⟨⟨171,9,0⟩,⟨0,0,0⟩⟩,⟨⟨112,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨155,8,0⟩,⟨156,8,0⟩,⟨⟨112,6,0⟩,⟨1,0,0⟩⟩,⟨⟨173,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨156,8,0⟩,⟨157,8,0⟩,⟨⟨173,9,0⟩,⟨0,0,0⟩⟩,⟨⟨113,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨157,8,0⟩,⟨158,8,0⟩,⟨⟨113,6,0⟩,⟨1,0,0⟩⟩,⟨⟨190,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨158,8,0⟩,⟨159,8,0⟩,⟨⟨190,9,0⟩,⟨0,0,0⟩⟩,⟨⟨114,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨159,8,0⟩,⟨160,8,0⟩,⟨⟨114,6,0⟩,⟨1,0,0⟩⟩,⟨⟨193,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨160,8,0⟩,⟨161,8,0⟩,⟨⟨193,9,0⟩,⟨0,0,0⟩⟩,⟨⟨115,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨161,8,0⟩,⟨162,8,0⟩,⟨⟨115,6,0⟩,⟨1,0,0⟩⟩,⟨⟨223,12,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨162,8,0⟩,⟨163,8,0⟩,⟨⟨223,12,0⟩,⟨0,0,0⟩⟩,⟨⟨116,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨163,8,0⟩,⟨164,8,0⟩,⟨⟨116,6,0⟩,⟨1,0,0⟩⟩,⟨⟨222,12,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨164,8,0⟩,⟨165,8,0⟩,⟨⟨222,12,0⟩,⟨2,0,0⟩⟩,⟨⟨111,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨165,8,0⟩,⟨166,8,0⟩,⟨⟨111,6,0⟩,⟨1,0,0⟩⟩,⟨⟨203,12,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨166,8,0⟩,⟨167,8,0⟩,⟨⟨203,12,0⟩,⟨2,0,0⟩⟩,⟨⟨110,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨167,8,0⟩,⟨168,8,0⟩,⟨⟨110,6,0⟩,⟨1,0,0⟩⟩,⟨⟨199,12,0⟩,⟨2,0,0⟩⟩⟩⟩]

def f225x168 : List Frame := [
  ⟨false,⟨⟨168,8,0⟩,⟨169,8,0⟩,⟨⟨199,12,0⟩,⟨2,0,0⟩⟩,⟨⟨214,12,0⟩,⟨4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨169,8,0⟩,⟨170,8,0⟩,⟨⟨214,12,0⟩,⟨4,0,0⟩⟩,⟨⟨210,12,0⟩,⟨5,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨170,8,0⟩,⟨171,8,0⟩,⟨⟨210,12,0⟩,⟨5,0,0⟩⟩,⟨⟨8,0,0⟩,⟨72,4,0⟩⟩⟩⟩,
  ⟨false,⟨⟨171,8,0⟩,⟨172,8,0⟩,⟨⟨8,0,0⟩,⟨72,4,0⟩⟩,⟨⟨213,12,0⟩,⟨4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨172,8,0⟩,⟨173,8,0⟩,⟨⟨213,12,0⟩,⟨4,0,0⟩⟩,⟨⟨202,12,0⟩,⟨5,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨173,8,0⟩,⟨174,8,0⟩,⟨⟨202,12,0⟩,⟨5,0,0⟩⟩,⟨⟨212,12,0⟩,⟨4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨174,8,0⟩,⟨175,8,0⟩,⟨⟨212,12,0⟩,⟨4,0,0⟩⟩,⟨⟨206,12,0⟩,⟨3,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨175,8,0⟩,⟨176,8,0⟩,⟨⟨206,12,0⟩,⟨3,0,0⟩⟩,⟨⟨198,12,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨176,8,0⟩,⟨177,8,0⟩,⟨⟨198,12,0⟩,⟨2,0,0⟩⟩,⟨⟨108,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨177,10,-2⟩,⟨178,10,-2⟩,⟨⟨108,5,1⟩,⟨1,0,0⟩⟩,⟨⟨195,9,3⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨178,10,-2⟩,⟨179,10,-2⟩,⟨⟨195,9,3⟩,⟨2,0,0⟩⟩,⟨⟨107,5,1⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨179,10,0⟩,⟨180,10,0⟩,⟨⟨107,5,0⟩,⟨1,0,0⟩⟩,⟨⟨192,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨180,10,0⟩,⟨181,10,0⟩,⟨⟨192,9,0⟩,⟨2,0,0⟩⟩,⟨⟨106,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨181,10,0⟩,⟨182,10,0⟩,⟨⟨106,5,0⟩,⟨1,0,0⟩⟩,⟨⟨189,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨182,10,0⟩,⟨183,10,0⟩,⟨⟨189,9,0⟩,⟨2,0,0⟩⟩,⟨⟨105,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨183,10,0⟩,⟨184,10,0⟩,⟨⟨105,5,0⟩,⟨1,0,0⟩⟩,⟨⟨186,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨184,10,0⟩,⟨185,10,0⟩,⟨⟨186,9,0⟩,⟨2,0,0⟩⟩,⟨⟨104,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨185,10,0⟩,⟨186,10,0⟩,⟨⟨104,5,0⟩,⟨1,0,0⟩⟩,⟨⟨183,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨186,10,0⟩,⟨187,10,0⟩,⟨⟨183,9,0⟩,⟨2,0,0⟩⟩,⟨⟨103,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨187,10,0⟩,⟨188,10,0⟩,⟨⟨103,5,0⟩,⟨1,0,0⟩⟩,⟨⟨180,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨188,10,0⟩,⟨189,10,0⟩,⟨⟨180,9,0⟩,⟨2,0,0⟩⟩,⟨⟨102,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨189,10,0⟩,⟨190,10,0⟩,⟨⟨102,5,0⟩,⟨1,0,0⟩⟩,⟨⟨177,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨190,10,0⟩,⟨191,10,0⟩,⟨⟨177,9,0⟩,⟨2,0,0⟩⟩,⟨⟨101,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨191,10,0⟩,⟨192,10,0⟩,⟨⟨101,5,0⟩,⟨1,0,0⟩⟩,⟨⟨174,9,0⟩,⟨2,0,0⟩⟩⟩⟩]

def f225x192 : List Frame := [
  ⟨false,⟨⟨192,10,0⟩,⟨193,10,0⟩,⟨⟨174,9,0⟩,⟨2,0,0⟩⟩,⟨⟨100,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨193,10,0⟩,⟨194,10,0⟩,⟨⟨100,5,0⟩,⟨1,0,0⟩⟩,⟨⟨168,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨194,10,0⟩,⟨195,10,0⟩,⟨⟨168,9,0⟩,⟨2,0,0⟩⟩,⟨⟨96,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨195,10,0⟩,⟨196,10,0⟩,⟨⟨96,5,0⟩,⟨1,0,0⟩⟩,⟨⟨165,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨196,10,0⟩,⟨197,10,0⟩,⟨⟨165,9,0⟩,⟨2,0,0⟩⟩,⟨⟨95,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨197,10,0⟩,⟨198,10,0⟩,⟨⟨95,5,0⟩,⟨1,0,0⟩⟩,⟨⟨159,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨198,10,0⟩,⟨199,10,0⟩,⟨⟨159,9,0⟩,⟨2,0,0⟩⟩,⟨⟨94,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨199,10,0⟩,⟨200,10,0⟩,⟨⟨94,5,0⟩,⟨1,0,0⟩⟩,⟨⟨156,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨200,10,0⟩,⟨201,10,0⟩,⟨⟨156,9,0⟩,⟨2,0,0⟩⟩,⟨⟨93,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨201,10,0⟩,⟨202,10,0⟩,⟨⟨93,5,0⟩,⟨1,0,0⟩⟩,⟨⟨153,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨202,10,0⟩,⟨203,10,0⟩,⟨⟨153,9,0⟩,⟨2,0,0⟩⟩,⟨⟨92,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨203,10,0⟩,⟨204,10,0⟩,⟨⟨92,5,0⟩,⟨1,0,0⟩⟩,⟨⟨150,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨204,10,0⟩,⟨205,10,0⟩,⟨⟨150,9,0⟩,⟨2,0,0⟩⟩,⟨⟨91,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨205,10,0⟩,⟨206,10,0⟩,⟨⟨91,5,0⟩,⟨1,0,0⟩⟩,⟨⟨147,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨206,10,0⟩,⟨207,10,0⟩,⟨⟨147,9,0⟩,⟨2,0,0⟩⟩,⟨⟨90,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨207,12,-2⟩,⟨208,12,-2⟩,⟨⟨90,4,1⟩,⟨1,0,0⟩⟩,⟨⟨144,6,3⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨208,12,-2⟩,⟨209,12,-2⟩,⟨⟨144,6,3⟩,⟨2,0,0⟩⟩,⟨⟨89,4,1⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨209,12,0⟩,⟨210,12,0⟩,⟨⟨89,4,0⟩,⟨1,0,0⟩⟩,⟨⟨140,6,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨210,12,0⟩,⟨211,12,0⟩,⟨⟨140,6,0⟩,⟨2,0,0⟩⟩,⟨⟨87,4,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨211,12,0⟩,⟨212,12,0⟩,⟨⟨87,4,0⟩,⟨1,0,0⟩⟩,⟨⟨137,6,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨212,12,0⟩,⟨213,12,0⟩,⟨⟨137,6,0⟩,⟨2,0,0⟩⟩,⟨⟨85,4,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨213,12,0⟩,⟨214,12,0⟩,⟨⟨85,4,0⟩,⟨1,0,0⟩⟩,⟨⟨133,6,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨214,12,0⟩,⟨215,12,0⟩,⟨⟨133,6,0⟩,⟨2,0,0⟩⟩,⟨⟨84,4,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨215,12,0⟩,⟨216,12,0⟩,⟨⟨84,4,0⟩,⟨1,0,0⟩⟩,⟨⟨130,6,0⟩,⟨2,0,0⟩⟩⟩⟩]

def f225x216 : List Frame := [
  ⟨false,⟨⟨216,12,0⟩,⟨217,12,0⟩,⟨⟨130,6,0⟩,⟨2,0,0⟩⟩,⟨⟨83,4,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨217,12,0⟩,⟨218,12,0⟩,⟨⟨83,4,0⟩,⟨1,0,0⟩⟩,⟨⟨127,6,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨218,12,0⟩,⟨219,12,0⟩,⟨⟨127,6,0⟩,⟨2,0,0⟩⟩,⟨⟨82,4,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨219,12,0⟩,⟨220,12,0⟩,⟨⟨82,4,0⟩,⟨1,0,0⟩⟩,⟨⟨124,6,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨220,12,0⟩,⟨221,12,0⟩,⟨⟨124,6,0⟩,⟨2,0,0⟩⟩,⟨⟨81,4,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨221,12,0⟩,⟨222,12,0⟩,⟨⟨81,4,0⟩,⟨1,0,0⟩⟩,⟨⟨121,6,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨222,12,0⟩,⟨223,12,0⟩,⟨⟨121,6,0⟩,⟨2,0,0⟩⟩,⟨⟨80,4,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨223,12,0⟩,⟨224,12,0⟩,⟨⟨80,4,0⟩,⟨1,0,0⟩⟩,⟨⟨118,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨224,12,0⟩,⟨0,0,0⟩,⟨⟨118,6,0⟩,⟨0,0,0⟩⟩,⟨⟨23,0,0⟩,⟨-1,0,0⟩⟩⟩⟩]

def f225 : List Frame := f225x0 ++ f225x24 ++ f225x48 ++ f225x72 ++ f225x96 ++ f225x120 ++ f225x144 ++ f225x168 ++ f225x192 ++ f225x216

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem check225 : Whole 17 f225 := by
  change Whole 17 (f225.drop 0)
  apply joinAt 0 6
  · decide +kernel
  apply joinAt 6 6
  · decide +kernel
  apply joinAt 12 6
  · decide +kernel
  apply joinAt 18 6
  · decide +kernel
  apply joinAt 24 6
  · decide +kernel
  apply joinAt 30 6
  · decide +kernel
  apply joinAt 36 3
  · decide +kernel
  apply joinAt 39 7
  · decide +kernel
  apply joinAt 46 7
  · decide +kernel
  apply joinAt 53 8
  · decide +kernel
  apply joinAt 61 6
  · decide +kernel
  apply joinAt 67 7
  · decide +kernel
  apply joinAt 74 9
  · decide +kernel
  apply joinAt 83 9
  · decide +kernel
  apply joinAt 92 7
  · decide +kernel
  apply joinAt 99 11
  · decide +kernel
  apply joinAt 110 12
  · decide +kernel
  apply joinAt 122 10
  · decide +kernel
  apply joinAt 132 15
  · decide +kernel
  apply joinAt 147 19
  · decide +kernel
  apply joinAt 166 25
  · decide +kernel
  apply joinAt 191 34
  · decide +kernel
  exact doneAt (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem family225 (k : ℕ) (hg : 17≤k) : RookTable.Good (225+12*k) := by
  refine realize check225 ?_ ?_ ?_ ?_ ?_ k hg
  all_goals decide +kernel

def f231x0 : List Frame := [
  ⟨false,⟨⟨0,0,0⟩,⟨1,0,0⟩,⟨⟨23,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨9,0,0⟩,⟨4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨1,0,0⟩,⟨2,0,0⟩,⟨⟨9,0,0⟩,⟨4,0,0⟩⟩,⟨⟨17,0,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨2,0,0⟩,⟨3,0,0⟩,⟨⟨17,0,0⟩,⟨1,0,0⟩⟩,⟨⟨2,0,0⟩,⟨5,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨3,0,0⟩,⟨4,0,0⟩,⟨⟨2,0,0⟩,⟨5,0,0⟩⟩,⟨⟨13,0,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨4,0,0⟩,⟨5,0,0⟩,⟨⟨13,0,0⟩,⟨2,0,0⟩⟩,⟨⟨20,0,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨5,0,0⟩,⟨6,0,0⟩,⟨⟨20,0,0⟩,⟨0,0,0⟩⟩,⟨⟨1,0,0⟩,⟨4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨6,0,0⟩,⟨7,0,0⟩,⟨⟨1,0,0⟩,⟨4,0,0⟩⟩,⟨⟨15,0,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨7,0,0⟩,⟨8,0,0⟩,⟨⟨15,0,0⟩,⟨1,0,0⟩⟩,⟨⟨10,0,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨8,0,0⟩,⟨9,0,0⟩,⟨⟨10,0,0⟩,⟨2,0,0⟩⟩,⟨⟨19,0,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨9,0,0⟩,⟨10,0,0⟩,⟨⟨19,0,0⟩,⟨0,0,0⟩⟩,⟨⟨22,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨10,0,0⟩,⟨11,0,0⟩,⟨⟨22,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨5,0,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨11,0,0⟩,⟨12,0,0⟩,⟨⟨5,0,0⟩,⟨-2,0,0⟩⟩,⟨⟨18,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨12,0,0⟩,⟨13,0,0⟩,⟨⟨18,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨4,0,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨13,0,0⟩,⟨14,0,0⟩,⟨⟨4,0,0⟩,⟨-2,0,0⟩⟩,⟨⟨7,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨14,0,0⟩,⟨15,0,0⟩,⟨⟨7,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨3,0,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨15,0,0⟩,⟨16,0,0⟩,⟨⟨3,0,0⟩,⟨-2,0,0⟩⟩,⟨⟨11,0,0⟩,⟨-3,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨16,0,0⟩,⟨17,0,0⟩,⟨⟨11,0,0⟩,⟨-3,0,0⟩⟩,⟨⟨16,0,0⟩,⟨-5,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨17,0,0⟩,⟨18,0,0⟩,⟨⟨16,0,0⟩,⟨-5,0,0⟩⟩,⟨⟨14,0,0⟩,⟨-4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨18,0,0⟩,⟨19,0,0⟩,⟨⟨14,0,0⟩,⟨-4,0,0⟩⟩,⟨⟨21,0,0⟩,⟨-7,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨19,0,0⟩,⟨20,0,0⟩,⟨⟨21,0,0⟩,⟨-7,0,0⟩⟩,⟨⟨12,0,0⟩,⟨-3,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨20,0,0⟩,⟨21,0,0⟩,⟨⟨12,0,0⟩,⟨-3,0,0⟩⟩,⟨⟨6,0,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨21,0,0⟩,⟨22,0,0⟩,⟨⟨6,0,0⟩,⟨-2,0,0⟩⟩,⟨⟨24,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨22,0,0⟩,⟨23,0,0⟩,⟨⟨24,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨125,6,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨23,0,0⟩,⟨24,0,0⟩,⟨⟨125,6,0⟩,⟨-2,0,0⟩⟩,⟨⟨54,2,0⟩,⟨-1,0,0⟩⟩⟩⟩]

def f231x24 : List Frame := [
  ⟨false,⟨⟨24,0,0⟩,⟨25,0,0⟩,⟨⟨54,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨130,6,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨25,0,0⟩,⟨26,0,0⟩,⟨⟨130,6,0⟩,⟨-2,0,0⟩⟩,⟨⟨55,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨26,0,0⟩,⟨27,0,0⟩,⟨⟨55,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨133,6,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨27,0,0⟩,⟨28,0,0⟩,⟨⟨133,6,0⟩,⟨-2,0,0⟩⟩,⟨⟨56,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨28,0,0⟩,⟨29,0,0⟩,⟨⟨56,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨137,6,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨29,0,0⟩,⟨30,0,0⟩,⟨⟨137,6,0⟩,⟨-2,0,0⟩⟩,⟨⟨57,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨30,0,0⟩,⟨31,0,0⟩,⟨⟨57,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨140,6,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨31,0,0⟩,⟨32,0,0⟩,⟨⟨140,6,0⟩,⟨-2,0,0⟩⟩,⟨⟨58,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨32,0,2⟩,⟨33,0,2⟩,⟨⟨58,2,1⟩,⟨-1,0,0⟩⟩,⟨⟨143,6,3⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨33,0,2⟩,⟨34,0,2⟩,⟨⟨143,6,3⟩,⟨-2,0,0⟩⟩,⟨⟨59,2,1⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨34,2,0⟩,⟨35,2,0⟩,⟨⟨59,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨146,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨35,2,0⟩,⟨36,2,0⟩,⟨⟨146,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨60,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨36,2,0⟩,⟨37,2,0⟩,⟨⟨60,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨149,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨37,2,0⟩,⟨38,2,0⟩,⟨⟨149,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨61,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨38,2,0⟩,⟨39,2,0⟩,⟨⟨61,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨152,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨39,2,0⟩,⟨40,2,0⟩,⟨⟨152,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨62,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨40,2,0⟩,⟨41,2,0⟩,⟨⟨62,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨155,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨41,2,0⟩,⟨42,2,0⟩,⟨⟨155,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨63,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨42,2,0⟩,⟨43,2,0⟩,⟨⟨63,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨158,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨43,2,0⟩,⟨44,2,0⟩,⟨⟨158,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨64,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨44,2,0⟩,⟨45,2,0⟩,⟨⟨64,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨161,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨45,2,0⟩,⟨46,2,0⟩,⟨⟨161,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨65,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨46,2,0⟩,⟨47,2,0⟩,⟨⟨65,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨164,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨47,2,0⟩,⟨48,2,0⟩,⟨⟨164,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨66,3,0⟩,⟨-1,0,0⟩⟩⟩⟩]

def f231x48 : List Frame := [
  ⟨false,⟨⟨48,2,0⟩,⟨49,2,0⟩,⟨⟨66,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨170,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨49,2,0⟩,⟨50,2,0⟩,⟨⟨170,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨67,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨50,2,0⟩,⟨51,2,0⟩,⟨⟨67,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨173,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨51,2,0⟩,⟨52,2,0⟩,⟨⟨173,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨68,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨52,2,0⟩,⟨53,2,0⟩,⟨⟨68,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨176,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨53,2,0⟩,⟨54,2,0⟩,⟨⟨176,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨69,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨54,2,0⟩,⟨55,2,0⟩,⟨⟨69,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨182,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨55,2,0⟩,⟨56,2,0⟩,⟨⟨182,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨70,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨56,2,0⟩,⟨57,2,0⟩,⟨⟨70,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨185,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨57,2,0⟩,⟨58,2,0⟩,⟨⟨185,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨71,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨58,2,0⟩,⟨59,2,0⟩,⟨⟨71,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨188,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨59,2,0⟩,⟨60,2,0⟩,⟨⟨188,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨72,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨60,2,0⟩,⟨61,2,0⟩,⟨⟨72,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨191,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨61,2,0⟩,⟨62,2,0⟩,⟨⟨191,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨73,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨62,2,0⟩,⟨63,2,0⟩,⟨⟨73,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨194,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨63,2,0⟩,⟨64,2,0⟩,⟨⟨194,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨74,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨64,2,0⟩,⟨65,2,0⟩,⟨⟨74,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨197,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨65,2,0⟩,⟨66,2,0⟩,⟨⟨197,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨75,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨66,2,0⟩,⟨67,2,0⟩,⟨⟨75,3,0⟩,⟨-1,0,0⟩⟩,⟨⟨200,9,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨67,2,0⟩,⟨68,2,0⟩,⟨⟨200,9,0⟩,⟨-2,0,0⟩⟩,⟨⟨76,3,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨68,2,2⟩,⟨69,2,2⟩,⟨⟨76,3,1⟩,⟨-1,0,0⟩⟩,⟨⟨203,9,3⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨69,2,2⟩,⟨70,2,2⟩,⟨⟨203,9,3⟩,⟨-2,0,0⟩⟩,⟨⟨77,3,1⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨70,4,0⟩,⟨71,4,0⟩,⟨⟨77,4,0⟩,⟨-1,0,0⟩⟩,⟨⟨206,12,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨71,4,0⟩,⟨72,4,0⟩,⟨⟨206,12,0⟩,⟨-2,0,0⟩⟩,⟨⟨215,12,0⟩,⟨-3,0,0⟩⟩⟩⟩]

def f231x72 : List Frame := [
  ⟨false,⟨⟨72,4,0⟩,⟨73,4,0⟩,⟨⟨215,12,0⟩,⟨-3,0,0⟩⟩,⟨⟨222,12,0⟩,⟨-4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨73,4,0⟩,⟨74,4,0⟩,⟨⟨222,12,0⟩,⟨-4,0,0⟩⟩,⟨⟨213,12,0⟩,⟨-5,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨74,4,0⟩,⟨75,4,0⟩,⟨⟨213,12,0⟩,⟨-5,0,0⟩⟩,⟨⟨223,12,0⟩,⟨-4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨75,4,0⟩,⟨76,4,0⟩,⟨⟨223,12,0⟩,⟨-4,0,0⟩⟩,⟨⟨221,12,0⟩,⟨-5,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨76,4,0⟩,⟨77,4,0⟩,⟨⟨221,12,0⟩,⟨-5,0,0⟩⟩,⟨⟨120,6,0⟩,⟨-39,-2,0⟩⟩⟩⟩,
  ⟨false,⟨⟨77,4,0⟩,⟨78,4,0⟩,⟨⟨120,6,0⟩,⟨-39,-2,0⟩⟩,⟨⟨224,12,0⟩,⟨-4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨78,4,0⟩,⟨79,4,0⟩,⟨⟨224,12,0⟩,⟨-4,0,0⟩⟩,⟨⟨207,12,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨79,4,0⟩,⟨80,4,0⟩,⟨⟨207,12,0⟩,⟨-2,0,0⟩⟩,⟨⟨79,4,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨80,4,0⟩,⟨81,4,0⟩,⟨⟨79,4,0⟩,⟨-1,0,0⟩⟩,⟨⟨211,12,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨81,4,0⟩,⟨82,4,0⟩,⟨⟨211,12,0⟩,⟨-2,0,0⟩⟩,⟨⟨80,4,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨82,4,0⟩,⟨83,4,0⟩,⟨⟨80,4,0⟩,⟨-1,0,0⟩⟩,⟨⟨227,12,0⟩,⟨-2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨83,4,0⟩,⟨84,4,0⟩,⟨⟨227,12,0⟩,⟨-2,0,0⟩⟩,⟨⟨81,4,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨84,4,0⟩,⟨85,4,0⟩,⟨⟨81,4,0⟩,⟨-1,0,0⟩⟩,⟨⟨231,12,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨85,4,0⟩,⟨86,4,0⟩,⟨⟨231,12,0⟩,⟨0,0,0⟩⟩,⟨⟨230,12,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨86,4,0⟩,⟨87,4,0⟩,⟨⟨230,12,0⟩,⟨0,0,0⟩⟩,⟨⟨78,4,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨87,4,0⟩,⟨88,4,0⟩,⟨⟨78,4,0⟩,⟨-1,0,0⟩⟩,⟨⟨229,12,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨88,4,0⟩,⟨89,4,0⟩,⟨⟨229,12,0⟩,⟨0,0,0⟩⟩,⟨⟨53,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨89,4,0⟩,⟨90,4,0⟩,⟨⟨53,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨226,12,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨90,4,0⟩,⟨91,4,0⟩,⟨⟨226,12,0⟩,⟨0,0,0⟩⟩,⟨⟨52,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨91,4,0⟩,⟨92,4,0⟩,⟨⟨52,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨217,12,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨92,4,0⟩,⟨93,4,0⟩,⟨⟨217,12,0⟩,⟨0,0,0⟩⟩,⟨⟨51,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨93,4,0⟩,⟨94,4,0⟩,⟨⟨51,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨214,12,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨94,4,0⟩,⟨95,4,0⟩,⟨⟨214,12,0⟩,⟨0,0,0⟩⟩,⟨⟨50,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨95,4,0⟩,⟨96,4,0⟩,⟨⟨50,2,0⟩,⟨-1,0,0⟩⟩,⟨⟨210,12,0⟩,⟨0,0,0⟩⟩⟩⟩]

def f231x96 : List Frame := [
  ⟨false,⟨⟨96,4,0⟩,⟨97,4,0⟩,⟨⟨210,12,0⟩,⟨0,0,0⟩⟩,⟨⟨49,2,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨97,6,-2⟩,⟨98,6,-2⟩,⟨⟨49,1,1⟩,⟨-1,0,0⟩⟩,⟨⟨202,9,3⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨98,6,-2⟩,⟨99,6,-2⟩,⟨⟨202,9,3⟩,⟨0,0,0⟩⟩,⟨⟨48,1,1⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨99,6,0⟩,⟨100,6,0⟩,⟨⟨48,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨196,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨100,6,0⟩,⟨101,6,0⟩,⟨⟨196,9,0⟩,⟨0,0,0⟩⟩,⟨⟨47,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨101,6,0⟩,⟨102,6,0⟩,⟨⟨47,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨193,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨102,6,0⟩,⟨103,6,0⟩,⟨⟨193,9,0⟩,⟨0,0,0⟩⟩,⟨⟨46,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨103,6,0⟩,⟨104,6,0⟩,⟨⟨46,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨190,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨104,6,0⟩,⟨105,6,0⟩,⟨⟨190,9,0⟩,⟨0,0,0⟩⟩,⟨⟨45,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨105,6,0⟩,⟨106,6,0⟩,⟨⟨45,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨187,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨106,6,0⟩,⟨107,6,0⟩,⟨⟨187,9,0⟩,⟨0,0,0⟩⟩,⟨⟨44,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨107,6,0⟩,⟨108,6,0⟩,⟨⟨44,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨184,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨108,6,0⟩,⟨109,6,0⟩,⟨⟨184,9,0⟩,⟨0,0,0⟩⟩,⟨⟨43,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨109,6,0⟩,⟨110,6,0⟩,⟨⟨43,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨181,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨110,6,0⟩,⟨111,6,0⟩,⟨⟨181,9,0⟩,⟨0,0,0⟩⟩,⟨⟨42,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨111,6,0⟩,⟨112,6,0⟩,⟨⟨42,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨178,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨112,6,0⟩,⟨113,6,0⟩,⟨⟨178,9,0⟩,⟨0,0,0⟩⟩,⟨⟨41,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨113,6,0⟩,⟨114,6,0⟩,⟨⟨41,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨175,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨114,6,0⟩,⟨115,6,0⟩,⟨⟨175,9,0⟩,⟨0,0,0⟩⟩,⟨⟨40,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨115,6,0⟩,⟨116,6,0⟩,⟨⟨40,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨172,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨116,6,0⟩,⟨117,6,0⟩,⟨⟨172,9,0⟩,⟨0,0,0⟩⟩,⟨⟨39,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨117,6,0⟩,⟨118,6,0⟩,⟨⟨39,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨169,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨118,6,0⟩,⟨119,6,0⟩,⟨⟨169,9,0⟩,⟨0,0,0⟩⟩,⟨⟨38,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨119,6,0⟩,⟨120,6,0⟩,⟨⟨38,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨166,9,0⟩,⟨0,0,0⟩⟩⟩⟩]

def f231x120 : List Frame := [
  ⟨false,⟨⟨120,6,0⟩,⟨121,6,0⟩,⟨⟨166,9,0⟩,⟨0,0,0⟩⟩,⟨⟨37,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨121,6,0⟩,⟨122,6,0⟩,⟨⟨37,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨163,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨122,6,0⟩,⟨123,6,0⟩,⟨⟨163,9,0⟩,⟨0,0,0⟩⟩,⟨⟨36,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨123,6,0⟩,⟨124,6,0⟩,⟨⟨36,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨160,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨124,6,0⟩,⟨125,6,0⟩,⟨⟨160,9,0⟩,⟨0,0,0⟩⟩,⟨⟨35,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨125,6,0⟩,⟨126,6,0⟩,⟨⟨35,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨157,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨126,6,0⟩,⟨127,6,0⟩,⟨⟨157,9,0⟩,⟨0,0,0⟩⟩,⟨⟨34,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨127,6,0⟩,⟨128,6,0⟩,⟨⟨34,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨154,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨128,6,0⟩,⟨129,6,0⟩,⟨⟨154,9,0⟩,⟨0,0,0⟩⟩,⟨⟨33,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨129,6,0⟩,⟨130,6,0⟩,⟨⟨33,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨151,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨130,6,0⟩,⟨131,6,0⟩,⟨⟨151,9,0⟩,⟨0,0,0⟩⟩,⟨⟨32,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨131,6,0⟩,⟨132,6,0⟩,⟨⟨32,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨148,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨132,6,0⟩,⟨133,6,0⟩,⟨⟨148,9,0⟩,⟨0,0,0⟩⟩,⟨⟨31,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨133,6,0⟩,⟨134,6,0⟩,⟨⟨31,1,0⟩,⟨-1,0,0⟩⟩,⟨⟨145,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨134,6,0⟩,⟨135,6,0⟩,⟨⟨145,9,0⟩,⟨0,0,0⟩⟩,⟨⟨30,1,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨135,8,-2⟩,⟨136,8,-2⟩,⟨⟨30,0,1⟩,⟨-1,0,0⟩⟩,⟨⟨142,6,3⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨136,8,-2⟩,⟨137,8,-2⟩,⟨⟨142,6,3⟩,⟨0,0,0⟩⟩,⟨⟨29,0,1⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨137,8,0⟩,⟨138,8,0⟩,⟨⟨29,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨136,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨138,8,0⟩,⟨139,8,0⟩,⟨⟨136,6,0⟩,⟨0,0,0⟩⟩,⟨⟨28,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨139,8,0⟩,⟨140,8,0⟩,⟨⟨28,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨132,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨140,8,0⟩,⟨141,8,0⟩,⟨⟨132,6,0⟩,⟨0,0,0⟩⟩,⟨⟨27,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨141,8,0⟩,⟨142,8,0⟩,⟨⟨27,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨129,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨142,8,0⟩,⟨143,8,0⟩,⟨⟨129,6,0⟩,⟨0,0,0⟩⟩,⟨⟨26,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨143,8,0⟩,⟨144,8,0⟩,⟨⟨26,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨126,6,0⟩,⟨0,0,0⟩⟩⟩⟩]

def f231x144 : List Frame := [
  ⟨false,⟨⟨144,8,0⟩,⟨145,8,0⟩,⟨⟨126,6,0⟩,⟨0,0,0⟩⟩,⟨⟨25,0,0⟩,⟨-1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨145,8,0⟩,⟨146,8,0⟩,⟨⟨25,0,0⟩,⟨-1,0,0⟩⟩,⟨⟨122,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨146,8,0⟩,⟨147,8,0⟩,⟨⟨122,6,0⟩,⟨0,0,0⟩⟩,⟨⟨96,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨147,8,0⟩,⟨148,8,0⟩,⟨⟨96,5,0⟩,⟨1,0,0⟩⟩,⟨⟨124,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨148,8,0⟩,⟨149,8,0⟩,⟨⟨124,6,0⟩,⟨0,0,0⟩⟩,⟨⟨97,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨149,8,0⟩,⟨150,8,0⟩,⟨⟨97,5,0⟩,⟨1,0,0⟩⟩,⟨⟨127,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨150,8,0⟩,⟨151,8,0⟩,⟨⟨127,6,0⟩,⟨0,0,0⟩⟩,⟨⟨98,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨151,8,0⟩,⟨152,8,0⟩,⟨⟨98,5,0⟩,⟨1,0,0⟩⟩,⟨⟨134,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨152,8,0⟩,⟨153,8,0⟩,⟨⟨134,6,0⟩,⟨0,0,0⟩⟩,⟨⟨101,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨153,8,0⟩,⟨154,8,0⟩,⟨⟨101,5,0⟩,⟨1,0,0⟩⟩,⟨⟨139,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨154,8,0⟩,⟨155,8,0⟩,⟨⟨139,6,0⟩,⟨0,0,0⟩⟩,⟨⟨102,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨155,8,0⟩,⟨156,8,0⟩,⟨⟨102,5,0⟩,⟨1,0,0⟩⟩,⟨⟨165,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨156,8,0⟩,⟨157,8,0⟩,⟨⟨165,9,0⟩,⟨0,0,0⟩⟩,⟨⟨103,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨157,8,0⟩,⟨158,8,0⟩,⟨⟨103,5,0⟩,⟨1,0,0⟩⟩,⟨⟨167,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨158,8,0⟩,⟨159,8,0⟩,⟨⟨167,9,0⟩,⟨0,0,0⟩⟩,⟨⟨113,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨159,8,0⟩,⟨160,8,0⟩,⟨⟨113,6,0⟩,⟨1,0,0⟩⟩,⟨⟨177,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨160,8,0⟩,⟨161,8,0⟩,⟨⟨177,9,0⟩,⟨0,0,0⟩⟩,⟨⟨116,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨161,8,0⟩,⟨162,8,0⟩,⟨⟨116,6,0⟩,⟨1,0,0⟩⟩,⟨⟨179,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨162,8,0⟩,⟨163,8,0⟩,⟨⟨179,9,0⟩,⟨0,0,0⟩⟩,⟨⟨117,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨163,8,0⟩,⟨164,8,0⟩,⟨⟨117,6,0⟩,⟨1,0,0⟩⟩,⟨⟨199,9,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨164,8,0⟩,⟨165,8,0⟩,⟨⟨199,9,0⟩,⟨0,0,0⟩⟩,⟨⟨118,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨165,8,0⟩,⟨166,8,0⟩,⟨⟨118,6,0⟩,⟨1,0,0⟩⟩,⟨⟨228,12,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨166,8,0⟩,⟨167,8,0⟩,⟨⟨228,12,0⟩,⟨0,0,0⟩⟩,⟨⟨119,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨167,8,0⟩,⟨168,8,0⟩,⟨⟨119,6,0⟩,⟨1,0,0⟩⟩,⟨⟨225,12,0⟩,⟨2,0,0⟩⟩⟩⟩]

def f231x168 : List Frame := [
  ⟨false,⟨⟨168,8,0⟩,⟨169,8,0⟩,⟨⟨225,12,0⟩,⟨2,0,0⟩⟩,⟨⟨115,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨169,8,0⟩,⟨170,8,0⟩,⟨⟨115,6,0⟩,⟨1,0,0⟩⟩,⟨⟨209,12,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨170,8,0⟩,⟨171,8,0⟩,⟨⟨209,12,0⟩,⟨2,0,0⟩⟩,⟨⟨114,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨171,8,0⟩,⟨172,8,0⟩,⟨⟨114,6,0⟩,⟨1,0,0⟩⟩,⟨⟨205,12,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨172,8,0⟩,⟨173,8,0⟩,⟨⟨205,12,0⟩,⟨2,0,0⟩⟩,⟨⟨220,12,0⟩,⟨4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨173,8,0⟩,⟨174,8,0⟩,⟨⟨220,12,0⟩,⟨4,0,0⟩⟩,⟨⟨216,12,0⟩,⟨5,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨174,8,0⟩,⟨175,8,0⟩,⟨⟨216,12,0⟩,⟨5,0,0⟩⟩,⟨⟨8,0,0⟩,⟨74,4,0⟩⟩⟩⟩,
  ⟨false,⟨⟨175,8,0⟩,⟨176,8,0⟩,⟨⟨8,0,0⟩,⟨74,4,0⟩⟩,⟨⟨219,12,0⟩,⟨4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨176,8,0⟩,⟨177,8,0⟩,⟨⟨219,12,0⟩,⟨4,0,0⟩⟩,⟨⟨208,12,0⟩,⟨5,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨177,8,0⟩,⟨178,8,0⟩,⟨⟨208,12,0⟩,⟨5,0,0⟩⟩,⟨⟨218,12,0⟩,⟨4,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨178,8,0⟩,⟨179,8,0⟩,⟨⟨218,12,0⟩,⟨4,0,0⟩⟩,⟨⟨212,12,0⟩,⟨3,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨179,8,0⟩,⟨180,8,0⟩,⟨⟨212,12,0⟩,⟨3,0,0⟩⟩,⟨⟨204,12,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨180,8,0⟩,⟨181,8,0⟩,⟨⟨204,12,0⟩,⟨2,0,0⟩⟩,⟨⟨112,6,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨181,10,-2⟩,⟨182,10,-2⟩,⟨⟨112,5,1⟩,⟨1,0,0⟩⟩,⟨⟨201,9,3⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨182,10,-2⟩,⟨183,10,-2⟩,⟨⟨201,9,3⟩,⟨2,0,0⟩⟩,⟨⟨111,5,1⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨183,10,0⟩,⟨184,10,0⟩,⟨⟨111,5,0⟩,⟨1,0,0⟩⟩,⟨⟨198,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨184,10,0⟩,⟨185,10,0⟩,⟨⟨198,9,0⟩,⟨2,0,0⟩⟩,⟨⟨110,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨185,10,0⟩,⟨186,10,0⟩,⟨⟨110,5,0⟩,⟨1,0,0⟩⟩,⟨⟨195,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨186,10,0⟩,⟨187,10,0⟩,⟨⟨195,9,0⟩,⟨2,0,0⟩⟩,⟨⟨109,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨187,10,0⟩,⟨188,10,0⟩,⟨⟨109,5,0⟩,⟨1,0,0⟩⟩,⟨⟨192,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨188,10,0⟩,⟨189,10,0⟩,⟨⟨192,9,0⟩,⟨2,0,0⟩⟩,⟨⟨108,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨189,10,0⟩,⟨190,10,0⟩,⟨⟨108,5,0⟩,⟨1,0,0⟩⟩,⟨⟨189,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨190,10,0⟩,⟨191,10,0⟩,⟨⟨189,9,0⟩,⟨2,0,0⟩⟩,⟨⟨107,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨191,10,0⟩,⟨192,10,0⟩,⟨⟨107,5,0⟩,⟨1,0,0⟩⟩,⟨⟨186,9,0⟩,⟨2,0,0⟩⟩⟩⟩]

def f231x192 : List Frame := [
  ⟨false,⟨⟨192,10,0⟩,⟨193,10,0⟩,⟨⟨186,9,0⟩,⟨2,0,0⟩⟩,⟨⟨106,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨193,10,0⟩,⟨194,10,0⟩,⟨⟨106,5,0⟩,⟨1,0,0⟩⟩,⟨⟨183,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨194,10,0⟩,⟨195,10,0⟩,⟨⟨183,9,0⟩,⟨2,0,0⟩⟩,⟨⟨105,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨195,10,0⟩,⟨196,10,0⟩,⟨⟨105,5,0⟩,⟨1,0,0⟩⟩,⟨⟨180,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨196,10,0⟩,⟨197,10,0⟩,⟨⟨180,9,0⟩,⟨2,0,0⟩⟩,⟨⟨104,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨197,10,0⟩,⟨198,10,0⟩,⟨⟨104,5,0⟩,⟨1,0,0⟩⟩,⟨⟨174,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨198,10,0⟩,⟨199,10,0⟩,⟨⟨174,9,0⟩,⟨2,0,0⟩⟩,⟨⟨100,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨199,10,0⟩,⟨200,10,0⟩,⟨⟨100,5,0⟩,⟨1,0,0⟩⟩,⟨⟨171,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨200,10,0⟩,⟨201,10,0⟩,⟨⟨171,9,0⟩,⟨2,0,0⟩⟩,⟨⟨99,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨201,10,0⟩,⟨202,10,0⟩,⟨⟨99,5,0⟩,⟨1,0,0⟩⟩,⟨⟨168,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨202,10,0⟩,⟨203,10,0⟩,⟨⟨168,9,0⟩,⟨2,0,0⟩⟩,⟨⟨95,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨203,10,0⟩,⟨204,10,0⟩,⟨⟨95,5,0⟩,⟨1,0,0⟩⟩,⟨⟨162,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨204,10,0⟩,⟨205,10,0⟩,⟨⟨162,9,0⟩,⟨2,0,0⟩⟩,⟨⟨94,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨205,10,0⟩,⟨206,10,0⟩,⟨⟨94,5,0⟩,⟨1,0,0⟩⟩,⟨⟨159,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨206,10,0⟩,⟨207,10,0⟩,⟨⟨159,9,0⟩,⟨2,0,0⟩⟩,⟨⟨93,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨207,10,0⟩,⟨208,10,0⟩,⟨⟨93,5,0⟩,⟨1,0,0⟩⟩,⟨⟨156,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨208,10,0⟩,⟨209,10,0⟩,⟨⟨156,9,0⟩,⟨2,0,0⟩⟩,⟨⟨92,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨209,10,0⟩,⟨210,10,0⟩,⟨⟨92,5,0⟩,⟨1,0,0⟩⟩,⟨⟨153,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨210,10,0⟩,⟨211,10,0⟩,⟨⟨153,9,0⟩,⟨2,0,0⟩⟩,⟨⟨91,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨211,10,0⟩,⟨212,10,0⟩,⟨⟨91,5,0⟩,⟨1,0,0⟩⟩,⟨⟨150,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨212,10,0⟩,⟨213,10,0⟩,⟨⟨150,9,0⟩,⟨2,0,0⟩⟩,⟨⟨90,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨213,10,0⟩,⟨214,10,0⟩,⟨⟨90,5,0⟩,⟨1,0,0⟩⟩,⟨⟨147,9,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨214,10,0⟩,⟨215,10,0⟩,⟨⟨147,9,0⟩,⟨2,0,0⟩⟩,⟨⟨89,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨215,10,0⟩,⟨216,10,0⟩,⟨⟨89,5,0⟩,⟨1,0,0⟩⟩,⟨⟨144,9,0⟩,⟨2,0,0⟩⟩⟩⟩]

def f231x216 : List Frame := [
  ⟨false,⟨⟨216,10,0⟩,⟨217,10,0⟩,⟨⟨144,9,0⟩,⟨2,0,0⟩⟩,⟨⟨88,5,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨217,12,-2⟩,⟨218,12,-2⟩,⟨⟨88,4,1⟩,⟨1,0,0⟩⟩,⟨⟨141,6,3⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨true,⟨⟨218,12,-2⟩,⟨219,12,-2⟩,⟨⟨141,6,3⟩,⟨2,0,0⟩⟩,⟨⟨87,4,1⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨219,12,0⟩,⟨220,12,0⟩,⟨⟨87,4,0⟩,⟨1,0,0⟩⟩,⟨⟨138,6,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨220,12,0⟩,⟨221,12,0⟩,⟨⟨138,6,0⟩,⟨2,0,0⟩⟩,⟨⟨86,4,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨221,12,0⟩,⟨222,12,0⟩,⟨⟨86,4,0⟩,⟨1,0,0⟩⟩,⟨⟨135,6,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨222,12,0⟩,⟨223,12,0⟩,⟨⟨135,6,0⟩,⟨2,0,0⟩⟩,⟨⟨85,4,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨223,12,0⟩,⟨224,12,0⟩,⟨⟨85,4,0⟩,⟨1,0,0⟩⟩,⟨⟨131,6,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨224,12,0⟩,⟨225,12,0⟩,⟨⟨131,6,0⟩,⟨2,0,0⟩⟩,⟨⟨84,4,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨225,12,0⟩,⟨226,12,0⟩,⟨⟨84,4,0⟩,⟨1,0,0⟩⟩,⟨⟨128,6,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨226,12,0⟩,⟨227,12,0⟩,⟨⟨128,6,0⟩,⟨2,0,0⟩⟩,⟨⟨83,4,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨227,12,0⟩,⟨228,12,0⟩,⟨⟨83,4,0⟩,⟨1,0,0⟩⟩,⟨⟨123,6,0⟩,⟨2,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨228,12,0⟩,⟨229,12,0⟩,⟨⟨123,6,0⟩,⟨2,0,0⟩⟩,⟨⟨82,4,0⟩,⟨1,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨229,12,0⟩,⟨230,12,0⟩,⟨⟨82,4,0⟩,⟨1,0,0⟩⟩,⟨⟨121,6,0⟩,⟨0,0,0⟩⟩⟩⟩,
  ⟨false,⟨⟨230,12,0⟩,⟨0,0,0⟩,⟨⟨121,6,0⟩,⟨0,0,0⟩⟩,⟨⟨23,0,0⟩,⟨-1,0,0⟩⟩⟩⟩]

def f231 : List Frame := f231x0 ++ f231x24 ++ f231x48 ++ f231x72 ++ f231x96 ++ f231x120 ++ f231x144 ++ f231x168 ++ f231x192 ++ f231x216

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem check231 : Whole 21 f231 := by
  change Whole 21 (f231.drop 0)
  apply joinAt 0 5
  · decide +kernel
  apply joinAt 5 6
  · decide +kernel
  apply joinAt 11 6
  · decide +kernel
  apply joinAt 17 6
  · decide +kernel
  apply joinAt 23 6
  · decide +kernel
  apply joinAt 29 4
  · decide +kernel
  apply joinAt 33 5
  · decide +kernel
  apply joinAt 38 7
  · decide +kernel
  apply joinAt 45 7
  · decide +kernel
  apply joinAt 52 7
  · decide +kernel
  apply joinAt 59 8
  · decide +kernel
  apply joinAt 67 5
  · decide +kernel
  apply joinAt 72 8
  · decide +kernel
  apply joinAt 80 9
  · decide +kernel
  apply joinAt 89 8
  · decide +kernel
  apply joinAt 97 7
  · decide +kernel
  apply joinAt 104 11
  · decide +kernel
  apply joinAt 115 12
  · decide +kernel
  apply joinAt 127 10
  · decide +kernel
  apply joinAt 137 15
  · decide +kernel
  apply joinAt 152 19
  · decide +kernel
  apply joinAt 171 24
  · decide +kernel
  apply joinAt 195 36
  · decide +kernel
  exact doneAt (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem family231 (k : ℕ) (hg : 21≤k) : RookTable.Good (231+12*k) := by
  refine realize check231 ?_ ?_ ?_ ?_ ?_ k hg
  all_goals decide +kernel


theorem oddSeries (n : ℕ) (h : (n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) : RookTable.Good n := by
  rcases h with h|h
  · obtain ⟨k,g,e⟩ : ∃ k : ℕ, 17≤k ∧ n=225+12*k := ⟨(n-225)/12,by omega⟩
    rw [e]
    exact family225 k g
  · obtain ⟨k,g,e⟩ : ∃ k : ℕ, 21≤k ∧ n=231+12*k := ⟨(n-231)/12,by omega⟩
    rw [e]
    exact family231 k g

end Strip

theorem OMA.solution : OMA.R_oeis_a288247_R1_H2_R1_H2_R1.H2 := by
  intro n h
  exact Strip.oddSeries n h
