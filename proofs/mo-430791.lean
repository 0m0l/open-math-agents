import OMAStatements.S_mo_430791
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.Infix

/-!
A counterexample on six generators.

The equation err = 1 adapts the construction of Coulbois and Khelif,
Equations in free groups are not finitely approximable, as presented
in Roman’kov, Equations over groups, Example 5.2. We use 3 and 128.
The proof of solvability in finite groups is in power_into and reset.

Putting the equation into valB lets an arbitrary second input be set
in finite groups. The outer word swaps its inputs under inversion, up
to conjugacy and inversion of both inputs. The point of the two large
powers in outerW is to force this swap in a free group.

We test the inverse at a specific value in the free group on two letters.
A signed count of disjoint subwords detects the powers. An integer
Heisenberg group records the orientation of the two exponent vectors.
Together they force valB to be conjugate to a single inverse letter.
The reduced word argument in rigid then forces gate to commute with z.
The last step recovers err = 1 and rules it out in the free group.
-/

open OMA.S_mo_430791
open FreeGroup List
namespace Rev
abbrev F := FreeGroup Bool
abbrev L := List (Bool × Bool)
def cm {G : Type} [Group G] (a b : G) := a * b * a⁻¹ * b⁻¹
def err {G : Type} [Group G] (a z x y u t : G) :=
  cm (x ^ 3 * a) (y * (u ^ 3 * z) * y⁻¹) * (t ^ 128)⁻¹
def gate {G : Type} [Group G] (a z x y u t : G) :=
  cm (err a z x y u t) a * cm (err a z x y u t) z ^ 128
def valB {G : Type} [Group G] (a z x y u t : G) :=
  z ^ 2 * gate a z x y u t * z⁻¹ * (gate a z x y u t)⁻¹
def outerW {G : Type} [Group G] (a b : G) := a ^ 300 * b ^ 300 * cm a b⁻¹
def word {G : Type} [Group G] (a z x y u t : G) := outerW a (valB a z x y u t)
def w : FreeGroup (Fin 6) := word (of 0) (of 1) (of 2) (of 3) (of 4) (of 5)

-- Disjoint copies of a pattern can lose at most one copy at a cut.
-- Subtract the count on the inverse word so the cancelled pieces balance.
inductive Hits (p : L) : ℕ → L → Prop
| zero (v : L) : Hits p 0 v
| more {n : ℕ} (s : L) {v : L} : Hits p n v → Hits p (n+1) (s ++ p ++ v)

variable {p u v r : L} {n m : ℕ}

theorem Hits.len (h : Hits p n u) : n * p.length ≤ u.length := by
  induction h with
  | zero => simp
  | more s _ ih => simp only [Nat.succ_mul, length_append]; omega

theorem Hits.pre (h : Hits p n v) (s : L) : Hits p n (s ++ v) := by
  cases h with
  | zero => exact .zero _
  | more t h => simpa only [append_assoc] using Hits.more (s ++ t) h

theorem Hits.join (h : Hits p n u) (g : Hits p m v) : Hits p (n+m) (u ++ v) := by
  induction h with
  | zero s => simpa using g.pre s
  | more s _ ih => simpa only [Nat.succ_add, append_assoc] using Hits.more s ih

theorem Hits.cut (h : Hits p n r) (e : u ++ v = r) :
    ∃ i j, Hits p i u ∧ Hits p j v ∧ n ≤ i + j + 1 := by
  induction h generalizing u v with
  | zero => exact ⟨0,0,.zero _,.zero _,by omega⟩
  | @more k s t h ih =>
    rcases List.append_eq_append_iff.mp e with ⟨w,h₁,h₂⟩|⟨w,h₁,h₂⟩
    · subst v
      exact ⟨0,k,.zero _,h.pre w,by omega⟩
    · subst u
      obtain ⟨i,j,a,b,c⟩ := ih h₂.symm
      exact ⟨i+1,j,.more s a,b,by omega⟩

noncomputable def cnt (p u : L) : ℕ := by
  classical
  exact Nat.findGreatest (fun n => Hits p n u) u.length

theorem hit_cnt (p u : L) : Hits p (cnt p u) u := by
  classical
  exact Nat.findGreatest_spec (P := fun n => Hits p n u) (Nat.zero_le u.length) (Hits.zero u)

theorem Hits.le_cnt (h : Hits p n u) (hp : p ≠ []) : n ≤ cnt p u := by
  classical
  have hpos : 0 < p.length := List.length_pos_iff.mpr hp
  exact Nat.le_findGreatest ((Nat.le_mul_of_pos_right _ hpos).trans h.len) h

theorem cnt_add (hp : p ≠ []) (u v : L) :
    cnt p u + cnt p v ≤ cnt p (u ++ v) ∧ cnt p (u ++ v) ≤ cnt p u + cnt p v + 1 := by
  refine ⟨((hit_cnt p u).join (hit_cnt p v)).le_cnt hp, ?_⟩
  obtain ⟨i,j,a,b,c⟩ := (hit_cnt p (u ++ v)).cut (u := u) rfl
  have := a.le_cnt hp
  have := b.le_cnt hp
  omega

theorem cnt_pos (h : 0 < cnt p v) : p <:+: v := by
  have e := hit_cnt p v
  generalize cnt p v = k at e h
  cases e with
  | zero => omega
  | @more _ s t => exact ⟨s,t,by simp⟩

noncomputable def score (p u : L) : ℤ := (cnt p u : ℤ) - cnt p (invRev u)
noncomputable def Q (p : L) (g : F) : ℤ := score p g.toWord

theorem score_add (hp : p ≠ []) (u v : L) :
    |score p (u ++ v) - score p u - score p v| ≤ 1 := by
  have := cnt_add hp u v
  have := cnt_add hp (invRev v) (invRev u)
  unfold score
  rw [invRev_append, abs_le]
  constructor <;> omega

theorem score_inv (p u : L) : score p (invRev u) = -score p u := by
  simp only [score, invRev_invRev]
  omega

theorem split_red {u v : L} (hu : IsReduced u) (hv : IsReduced v) :
    ∃ a b c : L, u = a ++ c ∧ v = invRev c ++ b ∧ reduce (u ++ v) = a ++ b := by
  by_cases hr : IsReduced (u ++ v)
  · exact ⟨u,v,[],by simp,by simp,hr.reduce_eq⟩
  have hh : ¬ ∀ x ∈ u.getLast?, ∀ y ∈ v.head?, x.1 = y.1 → x.2 = y.2 :=
    fun h => hr (List.isChain_append.mpr ⟨hu,hv,h⟩)
  push Not at hh
  obtain ⟨⟨i,s⟩,hx,⟨j,t⟩,hy,e,ne⟩ := hh
  change i = j at e
  subst j
  have ht : t = !s := by change s ≠ t at ne; cases s <;> cases t <;> simp_all
  subst t
  obtain ⟨u',rfl⟩ := List.getLast?_eq_some_iff.mp hx
  obtain ⟨v',rfl⟩ := List.head?_eq_some_iff.mp hy
  obtain ⟨a,b,c,ha,hb,hc⟩ := split_red (List.isChain_append.mp hu).1
    (List.isChain_cons.mp hv).2
  refine ⟨a,b,c ++ [(i,s)],by simp [ha],by simp [invRev, hb],?_⟩
  rw [← hc, append_assoc]
  exact reduce.Step.eq (@Red.Step.not _ u' v' i s)
termination_by u.length
decreasing_by simp_all

theorem defect (hp : p ≠ []) (x y : F) : |Q p (x*y) - Q p x - Q p y| ≤ 3 := by
  obtain ⟨a,b,c,hx,hy,hm⟩ := split_red (u := x.toWord) (v := y.toWord)
    isReduced_toWord isReduced_toWord
  unfold Q
  rw [toWord_mul, hm, hx, hy, abs_le]
  have ha := abs_le.mp (score_add hp a c)
  have hb := abs_le.mp (score_add hp (invRev c) b)
  have hc := abs_le.mp (score_add hp a b)
  rw [score_inv] at hb
  constructor <;> omega

theorem Q_inv (p : L) (x : F) : Q p x⁻¹ = -Q p x := by
  rw [Q, toWord_inv, score_inv]; rfl

theorem Q_conj (hp : p ≠ []) {x y : F} (h : IsConj x y) : |Q p y - Q p x| ≤ 6 := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  have h₁ := abs_le.mp (defect hp g x)
  have h₂ := abs_le.mp (defect hp (g*x) g⁻¹)
  rw [Q_inv] at h₂
  rw [abs_le]
  constructor <;> omega

theorem Q_cm (hp : p ≠ []) (x y : F) : |Q p (cm x y)| ≤ 9 := by
  have h₁ := abs_le.mp (Q_conj hp (isConj_iff.mpr ⟨x,rfl⟩ : IsConj y (x*y*x⁻¹)))
  have h₂ := abs_le.mp (defect hp (x*y*x⁻¹) y⁻¹)
  rw [Q_inv] at h₂
  rw [cm,abs_le]
  constructor <;> omega

def rep (u : L) (n : ℕ) := (List.replicate n u).flatten
def coreW (x : F) := reduceCyclically x.toWord
def sizeW (x : F) := (coreW x).length

theorem rep_succ (u : L) (n : ℕ) : rep u (n+1) = u ++ rep u n := by
  simp [rep,replicate_succ]
theorem rep_succ' (u : L) (n : ℕ) : rep u (n+1) = rep u n ++ u := by
  simp only [rep,replicate_succ',flatten_concat]
theorem rep_len (u : L) (n : ℕ) : (rep u n).length = n * u.length := by
  simp [rep]
theorem rep_rev (u : L) (n : ℕ) : invRev (rep u n) = rep (invRev u) n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep_succ, invRev_append, ih, ← rep_succ']

theorem core_ok (x : F) : IsCyclicallyReduced (coreW x) :=
  reduceCyclically.isCyclicallyReduced isReduced_toWord

theorem core_conj (x : F) : IsConj (FreeGroup.mk (coreW x)) x := by
  apply isConj_iff.mpr
  refine ⟨FreeGroup.mk (reduceCyclically.conjugator x.toWord), ?_⟩
  rw [inv_mk, mul_mk, mul_mk, coreW, reduceCyclically.conj_conjugator_reduceCyclically, mk_toWord]

theorem core_ne {x : F} (hx : x ≠ 1) : coreW x ≠ [] := by
  intro h
  obtain ⟨g,e⟩ := isConj_iff.mp (core_conj x)
  rw [h] at e
  change g * 1 * g⁻¹ = x at e
  apply hx
  simpa using e.symm

theorem cyc_pow (hu : IsCyclicallyReduced u) (n : ℕ) :
    ((FreeGroup.mk u) ^ n).toWord = rep u n := by
  rw [toWord_pow, toWord_mk, hu.isReduced.reduce_eq, (hu.flatten_replicate n).isReduced.reduce_eq]
  rfl

theorem core_Q (hp : p ≠ []) (x : F) (n : ℕ) :
    |Q p (x^n) - score p (rep (coreW x) n)| ≤ 6 := by
  have h := Q_conj hp ((core_conj x).pow n)
  unfold Q at *
  rwa [cyc_pow (core_ok x)] at h

theorem rep_hits (u : L) (k : ℕ) : Hits (u ++ u) k (rep u (2*k)) := by
  induction k with
  | zero => exact .zero _
  | succ k ih =>
    rw [Nat.mul_succ,rep_succ,rep_succ,← append_assoc]
    exact Hits.more [] ih

theorem rep_shift (u v : L) (n : ℕ) : v ++ rep (u ++ v) n = rep (v ++ u) n ++ v := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep_succ,rep_succ,append_assoc,← append_assoc v u,append_assoc (v ++ u),ih]

-- Move the start of an occurrence to the beginning of a rotated period.
-- If two consecutive copies of u occur and u is at least as long as
-- the period, the rotated period commutes with u under concatenation.
theorem rotate_hit {v w a b : L} {k : ℕ} (h : a ++ w ++ b = rep v k) (hw : w ≠ []) :
    ∃ i j : L, v = i ++ j ∧ ∃ m, w <+: rep (j ++ i) m := by
  induction k generalizing a with
  | zero => simp [rep,hw] at h
  | succ k ih =>
    rw [rep_succ, append_assoc] at h
    rcases append_eq_append_iff.mp h with ⟨t,ht,he⟩|⟨t,ht,he⟩
    · refine ⟨a,t,ht,k+1,?_⟩
      subst v
      rw [rep_shift] at he
      exact ⟨b ++ a, by rw [← append_assoc,he,rep_succ',append_assoc]⟩
    · apply ih (a := t)
      rw [append_assoc,← he]

theorem pre_short {u v w : L} (hu : u <+: w) (hv : v <+: w) (hle : u.length ≤ v.length) :
    u <+: v := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,hb⟩ := hv
  rcases append_eq_append_iff.mp hb with ⟨t,ht,_⟩|⟨t,ht,_⟩
  · subst u
    simp only [length_append] at hle
    have : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]
  · exact ⟨t,ht.symm⟩

theorem overlap {v u : L} {k : ℕ} (h : (u ++ u) <:+: rep v k)
    (hu : u ≠ []) (hl : v.length ≤ u.length) :
    ∃ i j : L, v = i ++ j ∧ u ++ (j ++ i) = (j ++ i) ++ u := by
  obtain ⟨a,b,he⟩ := h
  obtain ⟨i,j,hv,m,hm⟩ := rotate_hit he (by simp [hu])
  refine ⟨i,j,hv,?_⟩
  let w := j ++ i
  have hw : w.length ≤ u.length := by simp [w,hv] at *; omega
  have hp : u <+: rep w m := (prefix_append u u).trans hm
  cases m with
  | zero => simp [rep,hu] at hp
  | succ n =>
    have hg : w <+: rep w (n+1) := by rw [rep_succ]; exact prefix_append _ _
    have hwu := pre_short hg hp hw
    have h₁ : u ++ w <+: rep w (n+1) := by
      apply IsPrefix.trans _ hm
      obtain ⟨s,hs⟩ := hwu
      exact ⟨s,by rw [append_assoc,hs]⟩
    have h₂ : w ++ u <+: rep w (n+1) := by
      have hn : u <+: rep w n := by
        change u ++ u <+: rep w (n+1) at hm
        have hlm := hm.length_le
        rw [rep_succ, length_append, length_append] at hlm
        exact pre_short hp (by rw [rep_succ']; exact prefix_append _ _) (by omega)
      obtain ⟨s,hs⟩ := hn
      exact ⟨s,by rw [append_assoc,hs]; exact (rep_succ w n).symm⟩
    exact (pre_short h₁ h₂ (by simp [Nat.add_comm])).eq_of_length (by simp [Nat.add_comm])

theorem rep_comm {u v : L} (h : u ++ v = v ++ u) (n : ℕ) :
    rep u n ++ v = v ++ rep u n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep_succ,append_assoc,ih,← append_assoc,h,append_assoc]

theorem rep_comm_len {u v : L} (h : u ++ v = v ++ u) :
    rep u v.length = rep v u.length :=
  List.append_inj_left (rep_comm (rep_comm h v.length).symm u.length).symm
    (by rw [rep_len,rep_len,Nat.mul_comm])

theorem rep_mk (u : L) (n : ℕ) : FreeGroup.mk (rep u n) = FreeGroup.mk u ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [rep_succ, ← mul_mk, ih, pow_succ']

theorem fixed_rev_empty (hu : IsReduced u) (h : u = invRev u) : u = [] := by
  have hi : FreeGroup.mk u = (FreeGroup.mk u)⁻¹ := by rw [inv_mk, ← h]
  have he : FreeGroup.mk u ^ 2 = (1 : F)^2 := by
    rw [sq,one_pow]
    exact (congrArg (fun y => FreeGroup.mk u * y) hi).trans (mul_inv_cancel _)
  have ho := pow_left_injective (by decide : (2 : ℕ) ≠ 0) he
  simpa only [toWord_mk,hu.reduce_eq,toWord_one] using congrArg FreeGroup.toWord ho

theorem no_reverse (hu : IsReduced u) (hne : u ≠ []) (k : ℕ) :
    cnt (u ++ u) (invRev (rep u k)) = 0 := by
  by_contra! hh
  have hh' := cnt_pos (Nat.pos_of_ne_zero hh)
  rw [rep_rev] at hh'
  obtain ⟨i,j,hv,hcom⟩ := overlap hh' hne (by simp)
  have hl : u.length = (j ++ i).length := by
    have e := congrArg List.length hv
    simp only [invRev_length,length_append] at e ⊢
    omega
  have he := List.append_inj_left hcom hl
  rw [he,invRev_append] at hv
  have hi := List.append_inj hv (by simp)
  rw [he] at hu hne
  have h₁ := fixed_rev_empty (List.isChain_append.mp hu).1 hi.2.symm
  have h₂ := fixed_rev_empty (List.isChain_append.mp hu).2.1 hi.1.symm
  exact hne (by simp [h₁,h₂])

def pattern (x : F) := coreW x ++ coreW x
theorem pattern_ne {x : F} (hx : x ≠ 1) : pattern x ≠ [] := by
  simp [pattern, core_ne hx]

theorem large_Q {x : F} (hx : x ≠ 1) (k : ℕ) :
    (k : ℤ) - 6 ≤ Q (pattern x) (x^(2*k)) := by
  have hp := pattern_ne hx
  have ha := abs_le.mp (core_Q hp x (2*k))
  have hb := (rep_hits (coreW x) k).le_cnt hp
  unfold score pattern at ha
  rw [no_reverse (core_ok x).isReduced (core_ne hx)] at ha
  unfold pattern
  omega

-- A nontrivial 128th power has score at least 58 for its own pattern.
-- Every commutator has absolute score at most 9 for every such pattern.
theorem power_cm {t a b : F} (h : cm a b = t ^ 128) : t = 1 := by
  by_contra ht
  have hq := abs_le.mp (Q_cm (pattern_ne ht) a b)
  rw [h] at hq
  have hl : (64 : ℤ) - 6 ≤ Q (pattern t) (t^128) := large_Q ht 64
  omega

-- The third coordinate of a commutator is a determinant. The 300th
-- powers contribute zero modulo 3, leaving the orientation visible.
structure H where
  X : ℤ
  Y : ℤ
  Z : ℤ

instance : Group H where
  mul a b := ⟨a.X+b.X, a.Y+b.Y, a.Z+b.Z+a.X*b.Y⟩
  one := ⟨0,0,0⟩
  inv a := ⟨-a.X,-a.Y,-a.Z+a.X*a.Y⟩
  mul_assoc a b c := by
    change H.mk (a.X+b.X+c.X) (a.Y+b.Y+c.Y)
      (a.Z+b.Z+a.X*b.Y+c.Z+(a.X+b.X)*c.Y) =
      H.mk (a.X+(b.X+c.X)) (a.Y+(b.Y+c.Y))
      (a.Z+(b.Z+c.Z+b.X*c.Y)+a.X*(b.Y+c.Y))
    simp only [H.mk.injEq]
    constructor
    · ring
    constructor <;> ring
  mul_one a := by
    change H.mk (a.X+0) (a.Y+0) (a.Z+0+a.X*0) = a
    simp
  one_mul a := by
    change H.mk (0+a.X) (0+a.Y) (0+a.Z+0*a.Y) = a
    simp
  inv_mul_cancel a := by
    change H.mk (-a.X+a.X) (-a.Y+a.Y) (-a.Z+a.X*a.Y+a.Z+ -a.X*a.Y) = H.mk 0 0 0
    simp only [H.mk.injEq]
    constructor
    · ring
    constructor <;> ring

def evalH : F →* H := FreeGroup.lift (fun i : Bool => if i then ⟨0,1,0⟩ else ⟨1,0,0⟩)
def X (g : F) := (evalH g).X
def Y (g : F) := (evalH g).Y
def Z (g : F) := (evalH g).Z

theorem X_mul (a b : F) : X (a*b) = X a + X b := by unfold X; rw [_root_.map_mul]; rfl
theorem Y_mul (a b : F) : Y (a*b) = Y a + Y b := by unfold Y; rw [_root_.map_mul]; rfl
theorem Z_mul (a b : F) : Z (a*b) = Z a + Z b + X a * Y b := by unfold Z; rw [_root_.map_mul]; rfl
theorem X_inv (a : F) : X a⁻¹ = - X a := by unfold X; rw [_root_.map_inv]; rfl
theorem Y_inv (a : F) : Y a⁻¹ = - Y a := by unfold Y; rw [_root_.map_inv]; rfl
theorem Z_inv (a : F) : Z a⁻¹ = - Z a + X a * Y a := by unfold Z; rw [_root_.map_inv]; rfl
theorem X_one : X 1 = 0 := by unfold X; rw [_root_.map_one]; rfl
theorem Y_one : Y 1 = 0 := by unfold Y; rw [_root_.map_one]; rfl
theorem Z_one : Z 1 = 0 := by unfold Z; rw [_root_.map_one]; rfl
theorem X_pow (a : F) (n : ℕ) : X (a^n) = (n : ℤ) * X a := by
  induction n with
  | zero => simp only [pow_zero,X_one,Nat.cast_zero,zero_mul]
  | succ n ih => rw [pow_succ,X_mul,ih,Nat.cast_succ]; ring
theorem Y_pow (a : F) (n : ℕ) : Y (a^n) = (n : ℤ) * Y a := by
  induction n with
  | zero => simp only [pow_zero,Y_one,Nat.cast_zero,zero_mul]
  | succ n ih => rw [pow_succ,Y_mul,ih,Nat.cast_succ]; ring
theorem Z_pow (a : F) (n : ℕ) :
    2 * Z (a^n) = 2 * n * Z a + n * ((n:ℤ)-1) * X a * Y a := by
  induction n with
  | zero => simp only [pow_zero,Z_one,Nat.cast_zero,zero_mul,mul_zero,add_zero]
  | succ n ih =>
    rw [pow_succ,Z_mul,X_pow,Nat.cast_succ]
    linarith only [ih]

def det (a b : F) := X a * Y b - Y a * X b
theorem X_cm (a b : F) : X (cm a b) = 0 := by
  simp only [cm,X_mul,X_inv]; ring
theorem Y_cm (a b : F) : Y (cm a b) = 0 := by
  simp only [cm,Y_mul,Y_inv]; ring
theorem Z_cm (a b : F) : Z (cm a b) = det a b := by
  simp only [cm,Z_mul,Z_inv,X_mul,X_inv,Y_inv,det]; ring

theorem xy_conj {a b : F} (h : IsConj a b) : X a = X b ∧ Y a = Y b := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  simp only [X_mul,Y_mul,X_inv,Y_inv]
  constructor <;> ring

theorem xy_val (a z x y u t : F) :
    X (valB a z x y u t) = X z ∧ Y (valB a z x y u t) = Y z := by
  simp only [valB,X_mul,Y_mul,X_inv,Y_inv,X_pow,Y_pow,Nat.cast_ofNat]
  constructor <;> ring

def A : F := of false
def B : F := of true
def C := valB A B 1 1 1 1

theorem XA : X A = 1 := by unfold X evalH A; rw [FreeGroup.lift_apply_of]; rfl
theorem YA : Y A = 0 := by unfold Y evalH A; rw [FreeGroup.lift_apply_of]; rfl
theorem XB : X B = 0 := by unfold X evalH B; rw [FreeGroup.lift_apply_of]; rfl
theorem YB : Y B = 1 := by unfold Y evalH B; rw [FreeGroup.lift_apply_of]; rfl
theorem XC : X C = 0 := (xy_val _ _ _ _ _ _).1.trans XB
theorem YC : Y C = 1 := (xy_val _ _ _ _ _ _).2.trans YB

theorem Z_outer (x y : F) : (Z (outerW x y) + det x y) % 3 = 0 := by
  have hx := Z_pow x 300
  have hy := Z_pow y 300
  norm_num at hx hy
  rw [outerW,Z_mul,Y_cm,mul_zero,add_zero,Z_mul,Z_cm,X_pow,Y_pow]
  have hc : det x y⁻¹ = - det x y := by rw [det,det,X_inv,Y_inv]; ring
  rw [hc]
  push_cast
  have hm : (300:ℤ) * X x * (300 * Y y) = 90000 * (X x * Y y) := by ring
  rw [hm]
  have hx' : Z (x^300) = 300 * Z x + 44850 * (X x * Y x) := by linarith only [hx]
  have hy' : Z (y^300) = 300 * Z y + 44850 * (X y * Y y) := by linarith only [hy]
  rw [hx',hy']
  omega

theorem markers {x y : F} (h : outerW x y * outerW A C = 1) :
    X x + X y = -1 ∧ Y x + Y y = -1 ∧ det x y % 3 = 2 := by
  have hx := congrArg X h
  have hy := congrArg Y h
  simp only [outerW, X_mul, Y_mul, X_cm, Y_cm, X_one, Y_one, XA, YC, YA, XC,
    X_pow,Y_pow,Nat.cast_ofNat] at hx hy
  have hz := congrArg Z h
  rw [Z_mul,Z_one] at hz
  have h₁ := Z_outer x y
  have h₂ := Z_outer A C
  rw [det,XA,YC,YA,XC] at h₂
  have h₃ : X (outerW x y) = -300 := by
    simp only [outerW,X_mul,X_pow,X_cm,Nat.cast_ofNat]
    omega
  rw [h₃] at hz
  omega

theorem cm_nonzero {a z : F} (h : det a z % 3 = 2) (x y u : F) :
    cm (x ^ 3 * a) (y * (u ^ 3 * z) * y⁻¹) ≠ 1 := by
  intro he
  have hh := congrArg Z he
  rw [Z_one,Z_cm] at hh
  have hd : det (x ^ 3 * a) (y * (u ^ 3 * z) * y⁻¹) =
      det a z + 3*(det a u + det x z + 3*det x u) := by
    simp only [det,X_mul,Y_mul,X_pow,Y_pow,Nat.cast_ofNat,X_inv,Y_inv]
    ring
  rw [hd] at hh
  omega

theorem pos_size {x : F} (hx : x ≠ 1) : 0 < sizeW x :=
  List.length_pos_iff.mpr (core_ne hx)

theorem conj_inv {x y : F} (h : IsConj x y) : IsConj x⁻¹ y⁻¹ := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨g, by group⟩

theorem conj_flip {x y : F} (h : IsConj x y⁻¹) : IsConj y x⁻¹ := by
  simpa only [inv_inv] using (conj_inv h).symm

theorem conj_rotate (i j : L) : IsConj (FreeGroup.mk (j ++ i)) (FreeGroup.mk (i ++ j)) := by
  rw [← mul_mk,← mul_mk]
  exact isConj_iff.mpr ⟨FreeGroup.mk i,by group⟩

noncomputable def negCount (x y : F) := cnt (pattern x) (invRev (rep (coreW y) 300))

-- An inverse occurrence forces proportional exponent vectors. Equal
-- lengths also give the actual conjugacy needed in the free group.
theorem hit_info {x y : F} (hx : x ≠ 1) (hl : sizeW y ≤ sizeW x) (hh : 0 < negCount x y) :
    ((sizeW y : ℤ) * X x = - ((sizeW x : ℤ) * X y)) ∧
    ((sizeW y : ℤ) * Y x = - ((sizeW x : ℤ) * Y y)) ∧
    (sizeW y = sizeW x → IsConj x y⁻¹) := by
  have he := cnt_pos hh
  rw [rep_rev] at he
  obtain ⟨i,j,hv,hc⟩ := overlap he (core_ne hx) (by rw [invRev_length]; exact hl)
  have hj : IsConj (FreeGroup.mk (j ++ i)) y⁻¹ := by
    apply (conj_rotate i j).trans
    rw [← hv,← inv_mk]
    exact conj_inv (core_conj y)
  have hl' : (j ++ i).length = sizeW y := by
    rw [length_append,Nat.add_comm,← length_append,← hv,invRev_length]; rfl
  have hrep := rep_comm_len hc
  rw [hl'] at hrep
  have hh' := congrArg FreeGroup.mk hrep
  rw [rep_mk,rep_mk] at hh'
  have ax := congrArg X hh'
  have ay := congrArg Y hh'
  rw [X_pow,X_pow,(xy_conj (core_conj x)).1,(xy_conj hj).1,X_inv,mul_neg] at ax
  rw [Y_pow,Y_pow,(xy_conj (core_conj x)).2,(xy_conj hj).2,Y_inv,mul_neg] at ay
  refine ⟨ax,ay,fun e => ?_⟩
  have heq := List.append_inj_left hc (by rw [hl',e]; rfl)
  apply (core_conj x).symm.trans
  rw [heq]
  exact hj

theorem hit_det {x y : F} (hx : x ≠ 1) (hl : sizeW y ≤ sizeW x) (hh : 0 < negCount x y) :
    det x y = 0 := by
  obtain ⟨h₁,h₂,_⟩ := hit_info hx hl hh
  have hp : (sizeW x : ℤ) ≠ 0 := by have := pos_size hx; omega
  apply mul_left_cancel₀ hp
  unfold det
  linear_combination X x * h₂ - Y x * h₁

theorem hit_exclusive {x s t : F} (hx : x ≠ 1)
    (hs : sizeW s ≤ sizeW x) (ht : sizeW t ≤ sizeW x) (hd : det s t ≠ 0) :
    negCount x s = 0 ∨ negCount x t = 0 := by
  by_contra! hh
  obtain ⟨h₁,h₂,_⟩ := hit_info hx hs (Nat.pos_of_ne_zero hh.1)
  have h₃ := hit_det hx ht (Nat.pos_of_ne_zero hh.2)
  have hp : (sizeW x : ℤ) ≠ 0 := by have := pos_size hx; omega
  apply hd
  apply mul_left_cancel₀ hp
  unfold det at *
  linear_combination Y t * h₁ - X t * h₂ - (sizeW s : ℤ) * h₃

def unitV (x : F) : Prop := X x = 1 ∨ Y x = 1

theorem half_of_mul {a b : ℕ} {m n : ℤ} (ha : 0 < a) (hb : a < b)
    (he : (a : ℤ) * m = - ((b : ℤ) * n)) (hm : m = 1 ∨ n = 1) :
    2*a ≤ b := by
  have ha' : 0 < (a : ℤ) := by omega
  have hb' : (a : ℤ) < b := by omega
  rcases hm with rfl|rfl
  · rw [mul_one] at he
    by_cases hn : 0 ≤ n
    · nlinarith
    · have hn' : n ≤ -1 := by omega
      have := mul_le_mul_of_nonneg_left hn' (show (0 : ℤ) ≤ b by omega)
      linarith
  · rw [mul_one] at he
    by_cases hm : m ≤ -2
    · have := mul_le_mul_of_nonneg_left hm ha'.le
      rw [show (2:ℕ)*a = a + a by omega]
      omega
    · have hm' : -1 ≤ m := by omega
      have := mul_le_mul_of_nonneg_left hm' ha'.le
      linarith

theorem hit_bound {x y : F} (hx : x ≠ 1) (hy : y ≠ 1)
    (hl : sizeW y ≤ sizeW x) (hu : unitV x ∨ unitV y) (hn : ¬ IsConj x y⁻¹) :
    negCount x y ≤ 75 := by
  by_cases h : negCount x y = 0
  · omega
  obtain ⟨h₁,h₂,h₃⟩ := hit_info hx hl (Nat.pos_of_ne_zero h)
  have hlt := lt_of_le_of_ne hl (fun e => hn (h₃ e))
  have hh : 2 * sizeW y ≤ sizeW x := by
    rcases hu with (a|a)|(a|a)
    · exact half_of_mul (pos_size hy) hlt h₁ (.inl a)
    · exact half_of_mul (pos_size hy) hlt h₂ (.inl a)
    · exact half_of_mul (pos_size hy) hlt h₁ (.inr a)
    · exact half_of_mul (pos_size hy) hlt h₂ (.inr a)
  have e := (hit_cnt (pattern x) (invRev (rep (coreW y) 300))).len
  rw [invRev_length,rep_len,pattern,length_append] at e
  change negCount x y * (sizeW x + sizeW x) ≤ 300 * sizeW y at e
  have hp := pos_size hx
  by_contra! hb
  have := Nat.mul_le_mul_right (sizeW x + sizeW x) hb
  nlinarith

noncomputable def PQ (p : L) (x : F) := Q p (x ^ 300)

theorem PQ_low {x : F} (hx : x ≠ 1) (y : F) :
    - (negCount x y : ℤ) - 6 ≤ PQ (pattern x) y := by
  have h := abs_le.mp (core_Q (pattern_ne hx) y 300)
  unfold score at h
  unfold PQ negCount
  omega

theorem PQ_high {x : F} (hx : x ≠ 1) : 144 ≤ PQ (pattern x) x :=
  large_Q hx 150

set_option maxRecDepth 4096 in
theorem PQ_outer {p : L} (hp : p ≠ []) (x y : F) :
    |Q p (outerW x y) - PQ p x - PQ p y| ≤ 15 := by
  have h₁ := abs_le.mp (defect hp (x^300) (y^300))
  have h₂ := abs_le.mp (defect hp (x^300 * y^300) (cm x y⁻¹))
  have h₃ := abs_le.mp (Q_cm hp x y⁻¹)
  have tri (a b c d e : ℤ) (ha : -3 ≤ c-a-b ∧ c-a-b ≤ 3)
      (hb : -3 ≤ e-c-d ∧ e-c-d ≤ 3) (hc : -9 ≤ d ∧ d ≤ 9) : |e-a-b| ≤ 15 := by
    rw [abs_le]
    constructor <;> omega
  unfold outerW PQ
  exact tri _ _ _ _ _ h₁ h₂ h₃

theorem PQ_cancel {p : L} (hp : p ≠ []) {x y : F} (h : IsConj x y⁻¹) :
    |PQ p x + PQ p y| ≤ 6 := by
  have he := Q_conj hp (h.pow 300)
  rw [inv_pow,Q_inv] at he
  unfold PQ
  rw [abs_le] at *
  constructor <;> omega

theorem PQ_upper {x y a c : F} (h : outerW x y * outerW a c = 1) {p : L} (hp : p ≠ []) :
    PQ p x + PQ p y + PQ p a + PQ p c ≤ 30 := by
  have hx := abs_le.mp (PQ_outer hp x y)
  have hy := abs_le.mp (PQ_outer hp a c)
  rw [mul_eq_one_iff_eq_inv.mp h,Q_inv] at hx
  omega

theorem det_ne {x y : F} (hd : det x y ≠ 0) : x ≠ 1 ∧ y ≠ 1 := by
  constructor
  · rintro rfl; simp [det,X_one,Y_one] at hd
  · rintro rfl; simp [det,X_one,Y_one] at hd

theorem det_swap {x y : F} (hd : det x y ≠ 0) : det y x ≠ 0 := by
  unfold det at *
  intro h
  apply hd
  linear_combination -h

-- If a longest cyclic word has no inverse partner, its score is at
-- least 144. At most one of the other three terms can have inverse
-- occurrences, and that term has at most 75. This contradicts PQ_upper.
theorem four_big {x y s t : F} (hd : det x y ≠ 0) (hd' : det s t ≠ 0)
    (hy : sizeW y ≤ sizeW x) (hs : sizeW s ≤ sizeW x) (ht : sizeW t ≤ sizeW x)
    (hu : unitV x ∨ (unitV s ∧ unitV t)) (ns : ¬IsConj x s⁻¹) (nt : ¬IsConj x t⁻¹) :
    30 < PQ (pattern x) x + PQ (pattern x) y + PQ (pattern x) s + PQ (pattern x) t := by
  have hx := (det_ne hd).1
  have hh := PQ_high hx
  have h₁ := PQ_low hx y
  have h₂ := PQ_low hx s
  have h₃ := PQ_low hx t
  have h₄ : negCount x y = 0 := by
    by_contra! h
    exact hd (hit_det hx hy (Nat.pos_of_ne_zero h))
  have h₅ := hit_exclusive hx hs ht hd'
  have h₆ := hit_bound hx (det_ne hd').1 hs (hu.imp_right And.left) ns
  have h₇ := hit_bound hx (det_ne hd').2 ht (hu.imp_right And.right) nt
  omega

theorem two_big {x y : F} (hx : x ≠ 1) (hy : y ≠ 1) (hl : sizeW y ≤ sizeW x)
    (hu : unitV x ∨ unitV y) (hn : ¬IsConj x y⁻¹) :
    36 < PQ (pattern x) x + PQ (pattern x) y := by
  have := PQ_high hx
  have := PQ_low hx y
  have := hit_bound hx hy hl hu hn
  omega

theorem det_AC : det A C = 1 := by rw [det,XA,YA,XC,YC]; decide

theorem max4 (i j k l : ℕ) :
      (j ≤ i ∧ k ≤ i ∧ l ≤ i) ∨ (i ≤ j ∧ k ≤ j ∧ l ≤ j) ∨
      (l ≤ k ∧ i ≤ k ∧ j ≤ k) ∨ (k ≤ l ∧ i ≤ l ∧ j ≤ l) := by omega

-- Remove a possible matched pair using PQ_cancel. Either two terms or
-- four terms then contradict the upper bound if the desired pair is absent.
theorem pairing {x y aa cc : F} (h : outerW x y * outerW aa cc = 1)
    (hxy : det x y ≠ 0) (hac : det aa cc ≠ 0) (ua : unitV aa) (uc : unitV cc)
    (nxa : ¬ IsConj x aa⁻¹) (nyc : ¬ IsConj y cc⁻¹) : IsConj y aa⁻¹ := by
  obtain ⟨nx,ny⟩ := det_ne hxy
  obtain ⟨na,nc⟩ := det_ne hac
  by_contra nya
  have nxc : ¬ IsConj x cc⁻¹ := by
    intro e
    rcases le_total (sizeW aa) (sizeW y) with ha|hy'
    · have h₁ := two_big ny na ha (.inr ua) nya
      have h₂ := PQ_upper h (pattern_ne ny)
      have h₃ := abs_le.mp (PQ_cancel (pattern_ne ny) e)
      omega
    · have h₁ := two_big na ny hy' (.inl ua) (fun j => nya (conj_flip j))
      have h₂ := PQ_upper h (pattern_ne na)
      have h₃ := abs_le.mp (PQ_cancel (pattern_ne na) e)
      omega
  rcases max4 (sizeW x) (sizeW y) (sizeW aa) (sizeW cc) with
      ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact (not_lt.mpr (PQ_upper h (pattern_ne nx)))
      (four_big hxy hac a b c (.inr ⟨ua,uc⟩) nxa nxc)
  · have h₁ := four_big (det_swap hxy) hac a b c (.inr ⟨ua,uc⟩) nya nyc
    have h₂ := PQ_upper h (pattern_ne ny)
    omega
  · have h₁ := four_big hac hxy a b c (.inl ua)
      (fun j => nxa (conj_flip j)) (fun j => nya (conj_flip j))
    have h₂ := PQ_upper h (pattern_ne na)
    omega
  · have h₁ := four_big (det_swap hac) hxy a b c (.inl uc)
      (fun j => nxc (conj_flip j)) (fun j => nyc (conj_flip j))
    have h₂ := PQ_upper h (pattern_ne nc)
    omega

theorem matching {x y : F} (h : outerW x y * outerW A C = 1) :
    IsConj y A⁻¹ := by
  obtain ⟨hx,hy,hd⟩ := markers h
  have hxy : det x y ≠ 0 := by omega
  have hac : det A C ≠ 0 := by rw [det_AC]; decide
  have ua : unitV A := .inl XA
  have uc : unitV C := .inr YC
  have nxa : ¬ IsConj x A⁻¹ := by
    intro e
    obtain ⟨a,b⟩ := xy_conj e
    rw [X_inv,XA] at a
    rw [Y_inv,YA] at b
    rw [det,a,b] at hd
    omega
  have nyc : ¬ IsConj y C⁻¹ := by
    intro e
    obtain ⟨a,b⟩ := xy_conj e
    rw [X_inv,XC] at a
    rw [Y_inv,YC] at b
    rw [det,a,b] at hd
    omega
  exact pairing h hxy hac ua uc nxa nyc

section FiniteCase
variable {G : Type} [Group G]

-- Take powers congruent to 1 modulo 3 to enter Sylow subgroups.
-- Conjugate the two subgroups together, then take a 128th root there.
theorem power_into [Finite G] (a : G) :
    ∃ (x : G) (P : Sylow 3 G), x ^ 3 * a ∈ P.toSubgroup := by
  obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos a).ne' 3 (by decide)
  have hh : ∃ r : ℕ, r * 3 + 1 = m ∨ r * 3 + 1 = 2 * m := by
    by_cases h : m % 3 = 1
    · exact ⟨m / 3,.inl (by omega)⟩
    · exact ⟨2 * m / 3,.inr (by omega)⟩
  obtain ⟨r,hr⟩ := hh
  have hp : ((a ^ r) ^ 3 * a) ^ (3^k) = 1 := by
    rw [← pow_mul,← pow_succ,← pow_mul]
    rcases hr with hr|hr
    · rw [hr,Nat.mul_comm,← he,pow_orderOf_eq_one]
    · rw [hr,Nat.mul_assoc, Nat.mul_comm m,← he,Nat.mul_comm, pow_mul,pow_orderOf_eq_one,one_pow]
  have hp' : IsPGroup 3 (Subgroup.zpowers ((a ^ r) ^ 3 * a)) := by
    apply IsPGroup.of_card_dvd_pow (n := k)
    rw [Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one hp
  obtain ⟨P,hP⟩ := hp'.exists_le_sylow
  exact ⟨a^r,P,hP (Subgroup.mem_zpowers _)⟩

theorem reset [Finite G] (a z : G) :
    ∃ x y u t : G, valB a z x y u t = z := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨x,P,hx⟩ := power_into a
  obtain ⟨u,S,hu⟩ := power_into z
  obtain ⟨y,hy⟩ := MulAction.exists_smul_eq G S P
  have hv : y * (u ^ 3 * z) * y⁻¹ ∈ P.toSubgroup := by
    rw [← hy]
    exact Subgroup.smul_mem_pointwise_smul _ (MulAut.conj y) S.toSubgroup hu
  let d := cm (x ^ 3 * a) (y * (u ^ 3 * z) * y⁻¹)
  have hd : d ∈ P.toSubgroup :=
    P.toSubgroup.mul_mem (P.toSubgroup.mul_mem (P.toSubgroup.mul_mem hx hv)
      (P.toSubgroup.inv_mem hx)) (P.toSubgroup.inv_mem hv)
  obtain ⟨t,ht⟩ := (P.isPGroup'.powEquiv (by decide : Nat.Coprime 3 128)).surjective ⟨d,hd⟩
  rw [IsPGroup.powEquiv_apply] at ht
  have ht' : (t : G)^128 = d := by
    rw [← Subgroup.coe_pow,ht]
  have h₀ : err a z x y u (t : G) = 1 := by
    rw [err,ht']
    exact mul_inv_cancel d
  have h₁ : gate a z x y u (t : G) = 1 := by
    rw [gate,h₀]
    simp [cm]
  refine ⟨x,y,u,t,?_⟩
  rw [valB,h₁]
  group

theorem map_word {G' : Type} [Group G'] (f : G →* G') (a z x y u t : G) :
    f (word a z x y u t) = word (f a) (f z) (f x) (f y) (f u) (f t) := by
  simp only [word,outerW,valB,gate,err,cm,_root_.map_mul,_root_.map_inv,_root_.map_pow]

def tuple (a z x y u t : G) : Fin 6 → G :=
  fun i => match i.val with
  | 0 => a
  | 1 => z
  | 2 => x
  | 3 => y
  | 4 => u
  | _ => t

theorem eval_word (f : Fin 6 → G) :
    FreeGroup.lift f w = word (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) := by
  rw [w,map_word]
  simp only [FreeGroup.lift_apply_of]

theorem eval_tuple (a z x y u t : G) :
    FreeGroup.lift (tuple a z x y u t) w = word a z x y u t := by
  rw [eval_word]
  rfl

end FiniteCase

theorem outer_inverse {G : Type} [Group G] (a b : G) :
    cm b⁻¹ a * outerW b⁻¹ a⁻¹ * (cm b⁻¹ a)⁻¹ = (outerW a b)⁻¹ := by
  have h : (cm a b⁻¹)⁻¹ = cm b⁻¹ a := by unfold cm; group
  rw [outerW,outerW,inv_inv,inv_pow,inv_pow,mul_inv_rev,h,mul_inv_rev]
  rw [← mul_assoc,mul_assoc _ (cm b⁻¹ a),mul_inv_cancel,mul_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27f60da19cc92abc49c0ba00e77aed23a0ac996b/statements/mo-430791.lean#L17-L18 (via LTS Wiki)
theorem finite_closed (G : Type) [Group G] [Finite G] (g : G)
    (hg : g ∈ wordImage w G) : g⁻¹ ∈ wordImage w G := by
  obtain ⟨f,rfl⟩ := hg
  rw [eval_word,word]
  let a := f 0
  let b := valB (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
  obtain ⟨x,y,u,t,h⟩ := reset b⁻¹ a⁻¹
  let φ : G →* G := (MulAut.conj (cm b⁻¹ a)).toMonoidHom
  refine ⟨tuple (φ b⁻¹) (φ a⁻¹) (φ x) (φ y) (φ u) (φ t),?_⟩
  rw [eval_tuple,← map_word,word,h]
  exact outer_inverse a b

theorem norm_pow (x : F) (n : ℕ) : FreeGroup.norm (x^n) ≤ n * FreeGroup.norm x := by
  have h := FreeGroup.norm_mk_le (L₁ := rep x.toWord n)
  rw [rep_mk,mk_toWord,rep_len] at h
  exact h

theorem cyc_bound {x : F} {u : L} (hc : IsCyclicallyReduced u)
    (h : IsConj x (FreeGroup.mk u)) : u.length ≤ FreeGroup.norm x := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  let k := 2 * FreeGroup.norm g + 1
  have ha : FreeGroup.norm ((FreeGroup.mk u)^k) = k * u.length := by
    rw [FreeGroup.norm,cyc_pow hc,rep_len]
  rw [← hg,conj_pow] at ha
  have hb := FreeGroup.norm_mul_le (g * x^k) g⁻¹
  have hd := FreeGroup.norm_mul_le g (x^k)
  rw [FreeGroup.norm_inv_eq] at hb
  have he := norm_pow x k
  by_contra! hl
  have hf := Nat.mul_le_mul_left k hl
  rw [Nat.mul_succ] at hf
  unfold k at *
  omega

abbrev Letter := Bool × Bool
def oneL (l : Letter) : F := FreeGroup.mk [l]
def bar (l : Letter) : Letter := (l.1,!l.2)
theorem bar_bar (l : Letter) : bar (bar l) = l := by simp [bar]
theorem one_bar (l : Letter) : oneL (bar l) = (oneL l)⁻¹ := by
  rw [oneL,oneL,inv_mk]
  rfl

theorem from_edges {l : Letter} {v : L} (h₁ : IsReduced ([l] ++ v))
    (h₂ : IsReduced (v ++ [l])) : IsCyclicallyReduced ([l] ++ v) := by
  refine ⟨h₁,?_⟩
  cases v with
  | nil => simp
  | cons a t =>
    have h := (List.isChain_append.mp h₂).2.2
    simpa using h

-- When both boundaries with the marked letter are reduced, cyclic
-- reduction of the squared part leaves a word longer by its core length.
theorem square_bound {x : F} {l : Letter} {v : L}
    (h₁ : IsReduced ([l] ++ v)) (h₂ : IsReduced (v ++ [l]))
    (hc : IsConj x (oneL l * FreeGroup.mk v ^ 2)) :
    1 + v.length + (reduceCyclically v).length ≤ FreeGroup.norm x := by
  let u := reduceCyclically.conjugator v
  let w := reduceCyclically v
  have hv : IsReduced v := (List.isChain_append.mp h₁).2.1
  have hw : IsCyclicallyReduced w := reduceCyclically.isCyclicallyReduced hv
  have he : u ++ w ++ invRev u = v := reduceCyclically.conj_conjugator_reduceCyclically v
  let t := u ++ rep w 2 ++ invRev u
  have ht : FreeGroup.mk t = FreeGroup.mk v ^ 2 := by
    have hd : reduce (rep v 2) = t := reduceCyclically.reduce_flatten_replicate_succ hv 1
    rw [← hd, reduce.self, rep_mk]
  have h₃ : IsReduced ([l] ++ t) := by
    have hh : IsReduced (([l] ++ u) ++ w ++ invRev u) := by
      simpa only [append_assoc] using (show IsReduced ([l] ++ (u ++ w ++ invRev u)) by rw [he]; exact h₁)
    have hr := IsReduced.append_flatten_replicate_append hw hh (n := 2) (by decide)
    simpa only [t,rep,append_assoc] using hr
  have h₄ : IsReduced (t ++ [l]) := by
    have hh : IsReduced (u ++ w ++ (invRev u ++ [l])) := by
      rw [← append_assoc,he]; exact h₂
    have hr := IsReduced.append_flatten_replicate_append hw hh (n := 2) (by decide)
    simpa only [t,rep,append_assoc] using hr
  have hc' : IsConj x (FreeGroup.mk ([l] ++ t)) := by
    rw [← mul_mk,ht]
    exact hc
  have hh := cyc_bound (from_edges h₃ h₄) hc'
  have hl := congrArg List.length he
  change 1 + v.length + w.length ≤ _
  simp only [t, length_append,length_singleton,rep_len,invRev_length] at hh hl
  omega

theorem core_empty {v : L} (hv : IsReduced v) (he : (reduceCyclically v).length = 0) :
    v = [] := by
  have h := reduceCyclically.conj_conjugator_reduceCyclically v
  rw [List.eq_nil_of_length_eq_zero he, append_nil] at h
  have hm := congrArg FreeGroup.mk h
  rw [← mul_mk,← inv_mk,mul_inv_cancel] at hm
  have hh := congrArg FreeGroup.toWord hm.symm
  rwa [toWord_mk,hv.reduce_eq,toWord_one] at hh

theorem missing_edge {l : Letter} {v : L} (hv : IsReduced v)
    (hn : ¬IsReduced ([l] ++ v)) : ∃ s, v = bar l :: s := by
  have hh : ¬ ∀ y ∈ v.head?, l.1 = y.1 → l.2 = y.2 :=
    fun h => hn (List.isChain_cons.mpr ⟨h,hv⟩)
  push Not at hh
  obtain ⟨⟨i,b⟩,he,hi,hb⟩ := hh
  obtain ⟨s,rfl⟩ := List.head?_eq_some_iff.mp he
  refine ⟨s,?_⟩
  change l.1 = i at hi
  change l.2 ≠ b at hb
  subst i
  have : b = !l.2 := by cases b <;> cases hh : l.2 <;> simp_all
  rw [this]; rfl

theorem missing_last {l : Letter} {v : L} (hv : IsReduced v)
    (hn : ¬IsReduced (v ++ [l])) : ∃ s, v = s ++ [bar l] := by
  have hh : ¬ ∀ y ∈ v.getLast?, y.1 = l.1 → y.2 = l.2 := by
    intro h
    exact hn (List.isChain_append.mpr ⟨hv,IsReduced.singleton,by simpa using h⟩)
  push Not at hh
  obtain ⟨⟨i,b⟩,he,hi,hb⟩ := hh
  obtain ⟨s,rfl⟩ := List.getLast?_eq_some_iff.mp he
  refine ⟨s,?_⟩
  change i = l.1 at hi
  change b ≠ l.2 at hb
  subst i
  have : b = !l.2 := by cases b <;> cases hh : l.2 <;> simp_all
  rw [this]; rfl

theorem end_case {l : Letter} {v : L} {x : F} (h₁ : IsReduced ([l] ++ v))
    (h₂ : IsReduced (v ++ [l])) (he : x = oneL l * FreeGroup.mk v ∨ x = FreeGroup.mk v * oneL l)
    (h : IsConj x ((oneL l)⁻¹ * x^2)) : x = oneL l := by
  have hn : FreeGroup.norm x ≤ v.length + 1 := by
    rcases he with he|he
    · rw [he,oneL,mul_mk]
      exact FreeGroup.norm_mk_le.trans (by simp)
    · rw [he,oneL,mul_mk]
      exact FreeGroup.norm_mk_le.trans (by simp)
  have hc : IsConj x (oneL l * FreeGroup.mk v ^ 2) := by
    apply h.trans
    apply isConj_iff.mpr
    rcases he with he|he
    · exact ⟨(FreeGroup.mk v)⁻¹,by rw [he]; simp only [sq]; group⟩
    · exact ⟨(FreeGroup.mk v)⁻¹ * oneL l,by rw [he]; simp only [sq]; group⟩
  have hb := square_bound h₁ h₂ hc
  have hv := core_empty (v := v) (List.isChain_append.mp h₁).2.1 (by omega)
  rw [hv] at he
  change x = oneL l * 1 ∨ x = 1 * oneL l at he
  simpa using he

theorem strip_case {x a g : F} (he : g = a ∨ g = a⁻¹)
    (h : IsConj (g*x*g⁻¹) (a⁻¹ * (g*x*g⁻¹)^2)) : IsConj x (a⁻¹ * x^2) := by
  apply (IsConj.trans (isConj_iff.mpr ⟨g,rfl⟩ : IsConj x (g*x*g⁻¹)))
  apply h.trans
  apply isConj_iff.mpr
  refine ⟨g⁻¹,?_⟩
  rcases he with rfl|rfl <;> simp only [sq] <;> group

-- Strip matching conjugations by the marked letter. With no such
-- conjugation left, the cyclic length comparison forces a single letter.
theorem rigid_aux (l : Letter) (v : L) (hv : IsReduced v)
    (h : IsConj (FreeGroup.mk v) ((oneL l)⁻¹ * FreeGroup.mk v ^ 2)) :
    FreeGroup.mk v = oneL l := by
  by_cases hl : IsReduced ([bar l] ++ v)
  · by_cases hr : IsReduced (v ++ [bar l])
    · rw [← one_bar] at h
      have he := square_bound hl hr h
      have hh : FreeGroup.norm (FreeGroup.mk v) ≤ v.length := FreeGroup.norm_mk_le
      omega
    obtain ⟨s,hs⟩ := missing_last hv hr
    rw [bar_bar] at hs
    subst v
    by_cases ht : IsReduced ([l] ++ s)
    · exact end_case ht hv (.inr (by rw [oneL,mul_mk])) h
    have hs : IsReduced s := (List.isChain_append.mp hv).1
    obtain ⟨t,rfl⟩ := missing_edge hs ht
    have hred : IsReduced t := (List.isChain_cons.mp hs).2
    have he : FreeGroup.mk (bar l :: t ++ [l]) =
        (oneL l)⁻¹ * FreeGroup.mk t * ((oneL l)⁻¹)⁻¹ := by
      rw [inv_inv,← one_bar,oneL,oneL,mul_mk,mul_mk]; rfl
    rw [he] at h ⊢
    have ih := rigid_aux l t hred (strip_case (.inr rfl) h)
    rw [ih]
    group
  obtain ⟨s,hs⟩ := missing_edge hv hl
  rw [bar_bar] at hs
  subst v
  by_cases ht : IsReduced (s ++ [l])
  · exact end_case (v := s) hv ht (.inl (by rw [oneL,mul_mk]; rfl)) h
  have hs : IsReduced s := (List.isChain_cons.mp hv).2
  obtain ⟨t,rfl⟩ := missing_last hs ht
  have hred : IsReduced t := (List.isChain_append.mp hs).1
  have he : FreeGroup.mk (l :: (t ++ [bar l])) =
      oneL l * FreeGroup.mk t * (oneL l)⁻¹ := by
    rw [← one_bar,oneL,oneL,mul_mk,mul_mk]; rfl
  rw [he] at h ⊢
  have ih := rigid_aux l t hred (strip_case (.inl rfl) h)
  rw [ih]
  group
termination_by v.length
decreasing_by all_goals subst_vars; simp

theorem rigid {l : Letter} {z h : F}
    (he : IsConj (z ^ 2 * h * z⁻¹ * h⁻¹) (oneL l)) :
    IsConj z (oneL l) ∧ h * z = z * h := by
  obtain ⟨g,hg⟩ := isConj_iff.mp he
  let x := g*z*g⁻¹
  have hc : IsConj x ((oneL l)⁻¹ * x^2) := by
    apply isConj_iff.mpr
    refine ⟨g*h*g⁻¹,?_⟩
    rw [← hg]
    unfold x
    simp only [sq]
    group
  have heq : x = oneL l := by
    have hh := rigid_aux l x.toWord isReduced_toWord (by rwa [mk_toWord])
    rwa [mk_toWord] at hh
  have hh : z ^ 2 * h * z⁻¹ * h⁻¹ = z := by
    have hx : g*z*g⁻¹ = oneL l := heq
    exact mul_left_cancel (mul_right_cancel (hg.trans hx.symm))
  refine ⟨isConj_iff.mpr ⟨g,heq⟩,?_⟩
  calc
    h*z = (z ^ 2 * h * z⁻¹ * h⁻¹)⁻¹ * (z ^ 2 * h) := by group
    _ = z*h := by rw [hh]; group

theorem reduced_rev {u : L} (h : IsReduced u) : IsReduced (invRev u) := by
  apply IsReduced.of_reduce_eq
  rw [reduce_invRev,h.reduce_eq]

theorem central_aux (l : Letter) (v : L) (hv : IsReduced v)
    (h : FreeGroup.mk v * oneL l = oneL l * FreeGroup.mk v) :
    ∃ k : ℤ, FreeGroup.mk v = oneL l ^ k := by
  by_cases h₁ : IsReduced (v ++ [l])
  · by_cases h₂ : IsReduced (v ++ [bar l])
    · have hh : IsReduced ([l] ++ invRev v) := by
        have := reduced_rev h₂
        rw [invRev_append] at this
        have he : invRev [bar l] = [l] := by
          change [bar (bar l)] = [l]
          rw [bar_bar]
        rwa [he] at this
      have hr := IsReduced.append_overlap h₁ hh (by simp)
      have he : FreeGroup.mk (v ++ [l] ++ invRev v) = FreeGroup.mk [l] := by
        rw [← mul_mk,← mul_mk,← inv_mk]
        change FreeGroup.mk v * oneL l * (FreeGroup.mk v)⁻¹ = oneL l
        rw [h,mul_inv_cancel_right]
      have hl := congrArg FreeGroup.norm he
      rw [FreeGroup.norm,FreeGroup.norm,toWord_mk,toWord_mk,hr.reduce_eq,
        IsReduced.singleton.reduce_eq,length_append,length_append,invRev_length] at hl
      have hem : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨0,by rw [hem,zpow_zero]; rfl⟩
    obtain ⟨s,hs⟩ := missing_last hv h₂
    rw [bar_bar] at hs
    subst v
    rw [← mul_mk] at h ⊢
    change FreeGroup.mk s * oneL l * oneL l = oneL l * (FreeGroup.mk s * oneL l) at h
    rw [← mul_assoc (oneL l)] at h
    obtain ⟨k,hk⟩ := central_aux l s (List.isChain_append.mp hv).1 (mul_right_cancel h)
    refine ⟨k+1,?_⟩
    rw [hk,zpow_add,zpow_one]; rfl
  obtain ⟨s,rfl⟩ := missing_last hv h₁
  have he : FreeGroup.mk (s ++ [bar l]) = FreeGroup.mk s * (oneL l)⁻¹ := by
    rw [← one_bar,oneL,mul_mk]
  rw [he] at h ⊢
  have hc : FreeGroup.mk s * oneL l = oneL l * FreeGroup.mk s := by
    rw [mul_assoc,inv_mul_cancel,mul_one] at h
    calc
      _ = (oneL l * (FreeGroup.mk s * (oneL l)⁻¹)) * oneL l := congrArg (· * oneL l) h
      _ = _ := by group
  obtain ⟨k,hk⟩ := central_aux l s (List.isChain_append.mp hv).1 hc
  refine ⟨k-1,?_⟩
  rw [hk,zpow_sub,zpow_one]
termination_by v.length
decreasing_by all_goals subst_vars; simp

theorem central {l : Letter} {x z : F} (hz : IsConj z (oneL l)) (h : x*z = z*x) :
    ∃ k : ℤ, x = z ^ k := by
  obtain ⟨g,hg⟩ := isConj_iff.mp hz
  let y := g*x*g⁻¹
  have hy : y * oneL l = oneL l * y := by
    rw [← hg]
    unfold y
    calc
      _ = g*(x*z)*g⁻¹ := by group
      _ = _ := by rw [h]; group
  obtain ⟨k,hk⟩ := central_aux l y.toWord isReduced_toWord (by rwa [mk_toWord])
  rw [mk_toWord,← hg,conj_zpow] at hk
  exact ⟨k,mul_left_cancel (mul_right_cancel hk)⟩

theorem X_zpow (x : F) (k : ℤ) : X (x^k) = k * X x := by
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using X_pow x n
  | negSucc n =>
    rw [zpow_negSucc,X_inv,X_pow,Int.negSucc_eq,neg_mul,Nat.cast_succ]

theorem cm_eq {a b : F} (h : cm a b = 1) : a * b = b * a := by
  calc
    _ = cm a b * (b * a) := by unfold cm; group
    _ = b*a := by rw [h,one_mul]

set_option maxRecDepth 4096 in
theorem central_pair {l : Letter} {a e z : F} (hz : IsConj z (oneL l))
    (hd : det a z % 3 = 2) (he : cm e a * cm e z ^ 128 = 1) : e = 1 := by
  have hp : cm e a = (cm e z)⁻¹ ^ 128 := by
    rw [inv_pow]; exact mul_eq_one_iff_eq_inv.mp he
  have h₁ := inv_eq_one.mp (power_cm hp)
  rw [h₁,one_pow,mul_one] at he
  have h₂ := cm_eq he
  obtain ⟨k,hk⟩ := central hz (cm_eq h₁)
  by_cases h : k = 0
  · rw [hk,h,zpow_zero]
  have hz' : a * z * a⁻¹ = z := by
    apply (zpow_left_inj h).mp
    rw [conj_zpow,← hk,← h₂,mul_inv_cancel_right]
  have hc : cm a z = 1 := by rw [cm,hz',mul_inv_cancel]
  have hh := congrArg Z hc
  rw [Z_cm,Z_one] at hh
  omega

theorem gate_zero {a z x y u t : F} (hz : IsConj z (oneL (false,false)))
    (hc : gate a z x y u t * z = z * gate a z x y u t) : gate a z x y u t = 1 := by
  obtain ⟨k,hk⟩ := central hz hc
  have hh : X z = -1 := by
    have h := (xy_conj hz).1
    change X z = X A⁻¹ at h
    rw [h,X_inv,XA]
  have hx := congrArg X hk
  rw [gate,X_mul,X_cm,X_pow,X_cm,X_zpow,hh] at hx
  have h0 : k = 0 := by omega
  rw [hk,h0,zpow_zero]

set_option maxRecDepth 4096 in
theorem no_reverse_value (a z x y u t : F)
    (h : word a z x y u t * outerW A C = 1) : False := by
  rw [word] at h
  have hd := (markers h).2.2
  obtain ⟨hx,hy⟩ := xy_val a z x y u t
  rw [det,hx,hy,← det] at hd
  have hi := matching h
  change IsConj (z^2 * gate a z x y u t * z⁻¹ * (gate a z x y u t)⁻¹)
    (oneL (false,false)) at hi
  obtain ⟨hz,hc⟩ := rigid hi
  have he := central_pair (e := err a z x y u t) hz hd (gate_zero hz hc)
  rw [err,mul_inv_eq_one] at he
  have ht := power_cm he
  rw [ht,one_pow] at he
  exact cm_nonzero hd x y u he

-- A reversing endomorphism would give the inverse of each value on
-- every group. Specialize to A and B with the four auxiliaries trivial.
theorem inverse_eval {G : Type} [Group G] {S : Type} [Group S]
    (θ : S →* S) (v : S) (h : θ v = v⁻¹) (f : S →* G) :
    (f.comp θ) v * f v = 1 := by
  rw [MonoidHom.comp_apply,h,_root_.map_inv,inv_mul_cancel]

theorem transfer {G : Type} [Group G] (θ : FreeGroup (Fin 6) →* FreeGroup (Fin 6))
    (h : θ w = w⁻¹) (a z x y u t : G) :
    ∃ i j k l m n : G, word i j k l m n * word a z x y u t = 1 := by
  have he := inverse_eval θ w h (FreeGroup.lift (tuple a z x y u t))
  have hg (g : FreeGroup (Fin 6) →* G) :
      g w = word (g (of 0)) (g (of 1)) (g (of 2)) (g (of 3)) (g (of 4)) (g (of 5)) := by
    rw [w,map_word]
  have e := congrArg₂ (· * ·) (hg ((FreeGroup.lift (tuple a z x y u t)).comp θ))
    (eval_tuple a z x y u t)
  exact ⟨_,_,_,_,_,_,e.symm.trans he⟩

theorem target_eq : word A B 1 1 1 1 = outerW A C := by
  unfold word C
  rfl

theorem forbid (θ : FreeGroup (Fin 6) →* FreeGroup (Fin 6)) (h : θ w = w⁻¹) : False := by
  obtain ⟨a,z,x,y,u,t,he⟩ := transfer θ h A B 1 1 1 1
  rw [target_eq] at he
  exact no_reverse_value a z x y u t he

end Rev

open OMA.S_mo_430791 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430791.main) := by
  intro h
  obtain ⟨θ,hθ⟩ := h 6 Rev.w Rev.finite_closed
  exact Rev.forbid θ hθ
