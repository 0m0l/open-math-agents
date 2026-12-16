import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @damred

/-!
# The degree-ten binary-end case of the unfair 0-1 polynomial conjecture

We allow arbitrary degree of the cofactor, and do not need the gap,
non-palindromicity or trinomial exclusions. First screen all 2²·3⁷ shapes
by thirteen convolution rows at *both* ends. A shape
records only zero, fractional and unit coefficients. Exactly twenty shapes
survive up to reversal.

The remaining cases use a finite exact branching argument. Each open
coefficient interval is parametrized by a ratio of positive-denominator
linear forms in an independent positive variable. After clearing positive
denominators the sign tests are just integer comparisons on coefficient
arrays. At a row already containing a positive term the next coefficient
must be one minus the previous contributions. We only keep branches that
can be nonnegative and have the correct support. Reversals and subdivisions
are chosen independently at each leaf; singleton endpoints are checked too.
The farthest row used is 87. No bound on deg Q is assumed.

Related methods: K. G. Hare, arXiv:2307.07363 (trinary shapes);
the degree-eight checks in
proofs/Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H1.lean
and its H2 sibling (one-variable Bernstein branching). The two-ended
screen, multivariate verifier and degree-ten certificates here are new.
-/
namespace Fair10

/-- The nonzero and the unit entries. The first list element occupies the low bit. -/
def masks : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | j :: l =>
    let z := masks l
    (Nat.bit (j != 0) z.1, Nat.bit (j == 2) z.2)

def single (a : ℕ) : Bool := (a &&& (a - 1)) == 0

def walk (u v : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | d+1, h, k =>
    let a := u &&& h
    if a == 0 then
      walk u v d (2*h) (2*k) || walk u v d (2*h+1) (2*k+1)
    else if v &&& k != 0 then
      single a && walk u v d (2*h) (2*k)
    else
      (!single a && walk u v d (2*h) (2*k)) || walk u v d (2*h+1) (2*k)

def pass (p : List ℕ) : Bool :=
  let u := masks (p ++ [2])
  walk u.1 u.2 13 1 1

def screen (p : List ℕ) : Bool := p.contains 1 && pass p && pass p.reverse

def allPatterns (goal : List ℕ → Bool) : List (List ℕ) → List ℕ → Bool
  | [], p => goal p
  | rows :: rs,p => rows.all fun j => allPatterns goal rs (j::p)

def Valid (l : List ℝ) : Prop := ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1

noncomputable def digit (x : ℝ) : ℕ := if x = 0 then 0 else if x = 1 then 2 else 1

noncomputable def dot : List ℝ → List ℝ → ℝ
  | x :: xs, y :: ys => x*y + dot xs ys
  | _, _ => 0

def Stream (p : List ℝ) : ℕ → List ℝ → Prop
  | 0, _ => True
  | f+1, q => ∃ c : ℝ, (0 ≤ c ∧ c ≤ 1) ∧
      (c + dot p q = 0 ∨ c + dot p q = 1) ∧ Stream p f (c::q)

theorem single_false (a : ℕ) : single (Nat.bit false a) = single a := by
  cases a with
  | zero => rfl
  | succ a =>
    have e : Nat.bit false (a+1) - 1 = Nat.bit true a := by
      simp only [Nat.bit_true, Nat.bit_false]; omega
    unfold single
    rw [e, Nat.land_bit]
    simp

theorem single_true (a : ℕ) : single (Nat.bit true a) = true ↔ a = 0 := by
  have e : Nat.bit true a - 1 = Nat.bit false a := by
    simp only [Nat.bit_true, Nat.bit_false]; omega
  unfold single
  rw [e, Nat.land_bit]
  simp

def Spec (a b : ℕ) (s : ℝ) : Prop :=
  0 ≤ s ∧ (a = 0 ↔ s = 0) ∧
  (b ≠ 0 → 1 ≤ s ∧ (s ≤ 1 → single a = true)) ∧
  (b = 0 → single a = true → s < 1)

theorem spec_step {a b : ℕ} {s x y : ℝ} (h : Spec a b s)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    Spec (Nat.bit ((digit x != 0) && (digit y != 0)) a)
      (Nat.bit ((digit x == 2) && (digit y == 2)) b) (x*y+s) := by
  have sf (u : ℕ) : single (2*u) = single u := single_false u
  have tt (u : ℕ) : Nat.bit true u ≠ 0 := by simp
  by_cases x0 : x = 0
  · simpa [Spec, digit, x0, sf] using h
  by_cases y0 : y = 0
  · simpa [Spec, digit, y0, sf] using h
  have nx : (digit x != 0) = true := by simp [digit, x0]; split <;> decide
  have ny : (digit y != 0) = true := by simp [digit, y0]; split <;> decide
  rw [nx,ny,Bool.true_and]
  rcases h with ⟨hs,ha,hb,hc⟩
  have xy : 0 < x*y := mul_pos (lt_of_le_of_ne hx.1 (Ne.symm x0))
    (lt_of_le_of_ne hy.1 (Ne.symm y0))
  refine ⟨by linarith, iff_of_false (tt a) (by linarith), ?_, ?_⟩
  · intro hn
    by_cases b0 : b = 0
    · have h2 : (digit x == 2) && (digit y == 2) = true := by
        simpa [Nat.bit_eq_zero_iff,b0] using hn
      have ex : x = 1 := by
        have h1 := (Bool.and_eq_true_iff.mp h2).1
        by_contra no
        simp [digit,x0,no] at h1
      have ey : y = 1 := by
        have h1 := (Bool.and_eq_true_iff.mp h2).2
        by_contra no
        simp [digit,y0,no] at h1
      rw [ex,ey,one_mul]
      exact ⟨by linarith,fun hi => (single_true a).mpr (ha.mpr (by linarith))⟩
    · exact ⟨by linarith [(hb b0).1],fun hi => False.elim (by linarith [(hb b0).1])⟩
  · intro hz hsingle
    have e := ha.mp ((single_true a).mp hsingle)
    rw [e,add_zero]
    have lt : x < 1 ∨ y < 1 := by
      by_contra! no
      have X : x = 1 := le_antisymm hx.2 no.1
      have Y : y = 1 := le_antisymm hy.2 no.2
      simp [digit,X,Y] at hz
    rcases lt with hx' | hy'
    · exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hy.2 hx.1) hx'
    · exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right hx.2 hy.1) hy'

theorem mask_spec {p q : List ℝ} (hp : Valid p) (hq : Valid q) :
    let a := masks (p.map digit)
    let b := masks (q.map digit)
    Spec (a.1 &&& b.1) (a.2 &&& b.2) (dot p q) := by
  have zero : Spec 0 0 0 := by simp [Spec]
  induction p generalizing q with
  | nil => simpa [dot,masks] using zero
  | cons x xs ih =>
    cases q with
    | nil => simpa [dot,masks] using zero
    | cons y ys =>
      have hx := hp x (by simp)
      have hy := hq y (by simp)
      have v : Valid xs := fun t ht => hp t (by simp [ht])
      have w : Valid ys := fun t ht => hq t (by simp [ht])
      simpa only [List.map_cons, masks, dot,Nat.land_bit] using spec_step (ih v w) hx hy

theorem walk_ok {p q : List ℝ} (hp : Valid p) (hq : Valid q)
    {d : ℕ} (st : Stream p d q) :
    let a := masks (p.map digit)
    let b := masks (q.map digit)
    walk a.1 a.2 d b.1 b.2 = true := by
  induction d generalizing q with
  | zero => rfl
  | succ d ih =>
    obtain ⟨c,hc,hr,rest⟩ := st
    have vc : Valid (c::q) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hc
      · exact hq x hx
    have next := ih vc rest
    have spec := mask_spec hp hq
    let a := masks (p.map digit)
    let b := masks (q.map digit)
    change Spec (a.1 &&& b.1) (a.2 &&& b.2) (dot p q) at spec
    change walk a.1 a.2 d (Nat.bit (digit c != 0) b.1) (Nat.bit (digit c == 2) b.2) = true at next
    change walk a.1 a.2 (d+1) b.1 b.2 = true
    rw [walk]
    rcases spec with ⟨hs,zero,hit,solo⟩
    by_cases h : a.1 &&& b.1 = 0
    · have e := zero.mp h
      have h' : c = 0 ∨ c = 1 := by simpa [e] using hr
      simp only [h,beq_self_eq_true,if_true,Bool.or_eq_true]
      rcases h' with c0|c1
      · left; simpa [digit,c0] using next
      · right; simpa [digit,c1] using next
    have nz : 0 < dot p q := lt_of_le_of_ne hs fun eq => h (zero.mpr eq.symm)
    have h' : c + dot p q = 1 := hr.resolve_left (by linarith [hc.1])
    have c1 : c ≠ 1 := by linarith
    have hh : (a.1 &&& b.1 == 0) = false := by simpa using h
    simp only [hh,Bool.false_eq_true,if_false]
    by_cases k : a.2 &&& b.2 = 0
    · simp only [k,bne_self_eq_false,Bool.false_eq_true,if_false,Bool.or_eq_true,
        Bool.and_eq_true,Bool.not_eq_true']
      by_cases c0 : c = 0
      · left
        refine ⟨?_,by simpa [digit,c0] using next⟩
        by_contra! no
        have two := solo k (by simpa using no)
        linarith
      · right
        simpa [digit,c0,c1] using next
    · have hit1 := hit k
      have c0 : c = 0 := by linarith [hit1.1,hc.1]
      have hh' : (a.2 &&& b.2 != 0) = true := by simpa using k
      simp only [hh',if_true,Bool.and_eq_true]
      exact ⟨hit1.2 (by linarith [hc.1]),by simpa [digit,c0] using next⟩

/-! Each non-binary coefficient is parametrized on an open rational interval by
`(l + r*t)/(h + k*t)` with `t>0`. Equal endpoints stand for a singleton.
We use integer homogeneous coefficients in up to three independent parameters. -/

abbrev Line := ℤ × ℤ
abbrev Slice := List ℤ
abbrev Plane := List Slice
abbrev Cube := List Plane

def merge {α : Type} (f : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a::p, b::q => f a b :: merge f p q

def add1 := merge (fun x y : ℤ => x+y)
def add2 := merge add1
def add3 := merge add2

def times1 (k : ℤ) (p : Slice) : Slice :=
  if k == 0 then [] else if k == 1 then p else p.map fun x => k*x

def times2 (k : ℤ) (p : Plane) : Plane :=
  if k == 0 then [] else if k == 1 then p else p.map (times1 k)

def times3 (k : ℤ) (p : Cube) : Cube :=
  if k == 0 then [] else if k == 1 then p else p.map (times2 k)

def lin1 (l : Line) (p : Slice) : Slice :=
  if l.2 == 0 then times1 l.1 p else add1 (times1 l.1 p) (0::times1 l.2 p)
def lin2 (l : Line) (p : Plane) : Plane :=
  if l.2 == 0 then times2 l.1 p else add2 (times2 l.1 p) ([]::times2 l.2 p)
def lin3 (l : Line) (p : Cube) : Cube :=
  if l.2 == 0 then times3 l.1 p else add3 (times3 l.1 p) ([]::times3 l.2 p)

def mX (l : Line) (p : Cube) := p.map (List.map (lin1 l))
def mY (l : Line) (p : Cube) := p.map (lin2 l)
def mZ := lin3

def ge0 (p : Cube) : Bool := p.all fun q => q.all fun r => r.all fun x => decide (0 ≤ x)
def le0 (p : Cube) : Bool := p.all fun q => q.all fun r => r.all fun x => decide (x ≤ 0)

noncomputable def horner {α : Type} (f : α → ℝ) (t : ℝ) : List α → ℝ
  | [] => 0
  | x :: xs => f x + t * horner f t xs

noncomputable def ev1 (u : ℝ) := horner (fun z : ℤ => (z : ℝ)) u
noncomputable def ev2 (u v : ℝ) := horner (ev1 u) v
noncomputable def ev3 (u v w : ℝ) := horner (ev2 u v) w
noncomputable def val (t : ℝ) (l : Line) : ℝ := l.1 + t*l.2

theorem merge_ev {α : Type} {g : α → α → α} {f : α → ℝ} (t : ℝ)
    (h : ∀ a b, f (g a b) = f a + f b) (p q : List α) :
    horner f t (merge g p q) = horner f t p + horner f t q := by
  induction p generalizing q with
  | nil => simp [merge,horner]
  | cons a p ih =>
    cases q with
    | nil => simp [merge,horner]
    | cons b q =>
      simp only [merge,horner,h,ih]
      ring

theorem scale_ev {α : Type} {g : α → α} {f : α → ℝ} {a : ℝ} (t : ℝ)
    (h : ∀ x, f (g x) = a * f x) (p : List α) :
    horner f t (p.map g) = a * horner f t p := by
  induction p with
  | nil => simp [horner]
  | cons x p ih =>
    simp only [List.map_cons, horner,ih,h]
    ring

theorem add1_ev (u : ℝ) (p q : Slice) : ev1 u (add1 p q) = ev1 u p + ev1 u q :=
  merge_ev u (fun _ _ => Int.cast_add _ _) p q
theorem add2_ev (u v : ℝ) (p q : Plane) : ev2 u v (add2 p q) = ev2 u v p + ev2 u v q :=
  merge_ev v (add1_ev u) p q
theorem add3_ev (u v w : ℝ) (p q : Cube) :
    ev3 u v w (add3 p q) = ev3 u v w p + ev3 u v w q :=
  merge_ev w (add2_ev u v) p q

theorem times1_ev (u : ℝ) (k : ℤ) (p : Slice) :
    ev1 u (times1 k p) = (k:ℝ) * ev1 u p := by
  unfold times1
  split_ifs with h h'
  · simp [eq_of_beq h,ev1,horner]
  · simp [eq_of_beq h']
  · exact scale_ev u (fun _ => Int.cast_mul _ _) p

theorem times2_ev (u v : ℝ) (k : ℤ) (p : Plane) :
    ev2 u v (times2 k p) = (k:ℝ) * ev2 u v p := by
  unfold times2
  split_ifs with h h'
  · simp [eq_of_beq h,ev2,horner]
  · simp [eq_of_beq h']
  · exact scale_ev v (times1_ev u k) p

theorem times3_ev (u v w : ℝ) (k : ℤ) (p : Cube) :
    ev3 u v w (times3 k p) = (k:ℝ) * ev3 u v w p := by
  unfold times3
  split_ifs with h h'
  · simp [eq_of_beq h,ev3,horner]
  · simp [eq_of_beq h']
  · exact scale_ev w (times2_ev u v k) p

theorem lin1_ev (u : ℝ) (l : Line) (p : Slice) :
    ev1 u (lin1 l p) = val u l * ev1 u p := by
  unfold lin1 val
  split_ifs with h
  · simp [eq_of_beq h,times1_ev]
  · have sh (q : Slice) : ev1 u (0::q) = u * ev1 u q := by simp [ev1,horner]
    rw [add1_ev,sh,times1_ev,times1_ev]
    ring
theorem lin2_ev (u v : ℝ) (l : Line) (p : Plane) :
    ev2 u v (lin2 l p) = val v l * ev2 u v p := by
  unfold lin2 val
  split_ifs with h
  · simp [eq_of_beq h,times2_ev]
  · have sh (q : Plane) : ev2 u v ([]::q) = v * ev2 u v q := by simp [ev2,ev1,horner]
    rw [add2_ev,sh,times2_ev,times2_ev]
    ring
theorem mX_ev (u v w : ℝ) (l : Line) (p : Cube) :
    ev3 u v w (mX l p) = val u l * ev3 u v w p :=
  scale_ev w (scale_ev v (lin1_ev u l)) p
theorem mY_ev (u v w : ℝ) (l : Line) (p : Cube) :
    ev3 u v w (mY l p) = val v l * ev3 u v w p :=
  scale_ev w (lin2_ev u v l) p
theorem mZ_ev (u v w : ℝ) (l : Line) (p : Cube) :
    ev3 u v w (mZ l p) = val w l * ev3 u v w p := by
  unfold mZ lin3 val
  split_ifs with h
  · simp [eq_of_beq h,times3_ev]
  · have sh (q : Cube) : ev3 u v w ([]::q) = w * ev3 u v w q := by simp [ev3,ev2,horner]
    rw [add3_ev,sh,times3_ev,times3_ev]
    ring

def Sgn (a b : Bool) (x : ℝ) : Prop :=
  (a = true → 0 ≤ x) ∧ (b = true → x ≤ 0) ∧ (x = 0 → a = b)

theorem horner_sign {α : Type} {a b : α → Bool} {f : α → ℝ} {t : ℝ} (ht : 0 < t)
    (h : ∀ x, Sgn (a x) (b x) (f x)) (p : List α) :
    Sgn (p.all a) (p.all b) (horner f t p) := by
  induction p with
  | nil => simp [Sgn,horner]
  | cons x p ih =>
    rw [List.all_cons,List.all_cons,horner]
    rcases h x with ⟨xa,xb,xz⟩
    rcases ih with ⟨pa,pb,pz⟩
    refine ⟨fun h => add_nonneg (xa (Bool.and_eq_true_iff.mp h).1)
        (mul_nonneg ht.le (pa (Bool.and_eq_true_iff.mp h).2)),
      fun h => add_nonpos (xb (Bool.and_eq_true_iff.mp h).1)
        (mul_nonpos_of_nonneg_of_nonpos ht.le (pb (Bool.and_eq_true_iff.mp h).2)), ?_⟩
    intro eq
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨ax,ap⟩
      have ex : f x = 0 := by linarith [xa ax,mul_nonneg ht.le (pa ap)]
      have ep : horner f t p = 0 :=
        (mul_eq_zero.mp (show t * horner f t p = 0 by linarith)).resolve_left ht.ne'
      exact ⟨(xz ex).symm.trans ax,(pz ep).symm.trans ap⟩
    · rintro ⟨bx,bp⟩
      have ex : f x = 0 := by linarith [xb bx,mul_nonpos_of_nonneg_of_nonpos ht.le (pb bp)]
      have ep : horner f t p = 0 :=
        (mul_eq_zero.mp (show t * horner f t p = 0 by linarith)).resolve_left ht.ne'
      exact ⟨(xz ex).trans bx,(pz ep).trans bp⟩

theorem cube_sign {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (p : Cube) :
    Sgn (ge0 p) (le0 p) (ev3 u v w p) := by
  have s (z : ℤ) : Sgn (decide (0 ≤ z)) (decide (z ≤ 0)) (z:ℝ) := by
    unfold Sgn
    simp only [decide_eq_true_eq]
    refine ⟨fun h => by exact_mod_cast h,fun h => by exact_mod_cast h,?_⟩
    intro h
    have e : z = 0 := by exact_mod_cast h
    simp [e]
  exact horner_sign hw (horner_sign hv (horner_sign hu s)) p

structure Frac where
  top : Line
  bot : Line

structure Box where
  x : Frac
  y : Frac
  z : Frac

structure Frame (b : Box) where
  u : ℝ
  v : ℝ
  w : ℝ
  hu : 0 < u
  hv : 0 < v
  hw : 0 < w
  hx : 0 < val u b.x.bot
  hy : 0 < val v b.y.bot
  hz : 0 < val w b.z.bot

structure Rep where
  a : ℕ
  b : ℕ
  c : ℕ
  num : Cube

def nilR : Rep := ⟨0,0,0,[]⟩
def oneR : Rep := ⟨0,0,0,[[[1]]]⟩

def repeatOp (f : Cube → Cube) : ℕ → Cube → Cube
  | 0, p => p
  | d+1, p => repeatOp f d (f p)

def raiseTo (j : Box) (a b c : ℕ) (p : Rep) :=
  repeatOp (mZ j.z.bot) (c-p.c) (repeatOp (mY j.y.bot) (b-p.b)
    (repeatOp (mX j.x.bot) (a-p.a) p.num))

def plus (j : Box) (p q : Rep) : Rep :=
  if p.num.isEmpty then q else if q.num.isEmpty then p else
  let a := max p.a q.a
  let b := max p.b q.b
  let c := max p.c q.c
  ⟨a,b,c,add3 (raiseTo j a b c p) (raiseTo j a b c q)⟩

def compR (j : Box) (p : Rep) : Rep :=
  ⟨p.a,p.b,p.c,add3 (raiseTo j p.a p.b p.c oneR) (times3 (-1) p.num)⟩

/-- 0 and 2 mean zero and one; 1, 3 and 4 select the three coordinates. -/
def timesR (j : Box) (i : ℕ) (p : Rep) : Rep :=
  if i == 0 then nilR else if i == 2 then p else if p.num.isEmpty then nilR else
  if i == 1 then ⟨p.a+1,p.b,p.c,mX j.x.top p.num⟩ else
  if i == 3 then ⟨p.a,p.b+1,p.c,mY j.y.top p.num⟩ else
  ⟨p.a,p.b,p.c+1,mZ j.z.top p.num⟩

def dotR (j : Box) : List ℕ → List Rep → Rep
  | i :: is, p :: ps => if i == 0 then dotR j is ps else
      plus j (timesR j i p) (dotR j is ps)
  | _, _ => nilR

noncomputable def coord {j : Box} (f : Frame j) (i : ℕ) : ℝ :=
  if i == 0 then 0 else if i == 2 then 1 else
  if i == 1 then val f.u j.x.top / val f.u j.x.bot else
  if i == 3 then val f.v j.y.top / val f.v j.y.bot else
  val f.w j.z.top / val f.w j.z.bot

noncomputable def denom {j : Box} (f : Frame j) (a b c : ℕ) : ℝ :=
  val f.u j.x.bot ^ a * val f.v j.y.bot ^ b * val f.w j.z.bot ^ c

noncomputable def value {j : Box} (f : Frame j) (p : Rep) : ℝ :=
  ev3 f.u f.v f.w p.num / denom f p.a p.b p.c

theorem denom_pos {j : Box} (f : Frame j) (a b c : ℕ) : 0 < denom f a b c :=
  mul_pos (mul_pos (pow_pos f.hx a) (pow_pos f.hy b)) (pow_pos f.hz c)

theorem value_empty {j : Box} (f : Frame j) {p : Rep} (h : p.num.isEmpty = true) :
    value f p = 0 := by
  have ep : p.num = [] := by simpa using h
  simp [value,ep,ev3,horner]

theorem value_nil {j : Box} (f : Frame j) : value f nilR = 0 := value_empty f rfl

theorem value_one {j : Box} (f : Frame j) : value f oneR = 1 := by
  simp [value,oneR,denom,ev3,ev2,ev1,horner]

theorem repeated {u v w d : ℝ} {f : Cube → Cube}
    (h : ∀ p, ev3 u v w (f p) = d * ev3 u v w p) (n : ℕ) (p : Cube) :
    ev3 u v w (repeatOp f n p) = d^n * ev3 u v w p := by
  induction n generalizing p with
  | zero => simp [repeatOp]
  | succ n ih =>
    rw [repeatOp, ih, h, pow_succ, mul_assoc]

theorem raise_ev {j : Box} (f : Frame j) {a b c : ℕ} (p : Rep)
    (ha : p.a ≤ a) (hb : p.b ≤ b) (hc : p.c ≤ c) :
    ev3 f.u f.v f.w (raiseTo j a b c p) / denom f a b c = value f p := by
  unfold raiseTo value
  rw [repeated (mZ_ev _ _ _ _),repeated (mY_ev _ _ _ _),repeated (mX_ev _ _ _ _)]
  rw [div_eq_div_iff (denom_pos _ _ _ _).ne' (denom_pos _ _ _ _).ne']
  have aux {x : ℝ} {m n : ℕ} (h : m ≤ n) : x ^ (n-m) * x^m = x^n := by
    rw [← pow_add,Nat.sub_add_cancel h]
  unfold denom
  symm
  rw [← aux (x:=val f.u j.x.bot) ha,← aux (x:=val f.v j.y.bot) hb,
      ← aux (x:=val f.w j.z.bot) hc]
  ring

theorem plus_ev {j : Box} (f : Frame j) (p q : Rep) :
    value f (plus j p q) = value f p + value f q := by
  unfold plus
  split_ifs with hp hq
  · rw [value_empty f hp,zero_add]
  · rw [value_empty f hq,add_zero]
  · dsimp only [value]
    rw [add3_ev,add_div]
    exact congrArg₂ (·+·) (raise_ev f p (le_max_left _ _) (le_max_left _ _) (le_max_left _ _))
      (raise_ev f q (le_max_right _ _) (le_max_right _ _) (le_max_right _ _))

theorem comp_ev {j : Box} (f : Frame j) (p : Rep) :
    value f (compR j p) = 1 - value f p := by
  change (ev3 f.u f.v f.w (add3 _ _) / denom f p.a p.b p.c) = _
  rw [add3_ev, add_div, raise_ev f oneR (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _),
    value_one,times3_ev]
  simp [value,sub_eq_add_neg, neg_div]

theorem times_ev {j : Box} (f : Frame j) (i : ℕ) (p : Rep) :
    value f (timesR j i p) = coord f i * value f p := by
  unfold timesR coord
  by_cases h : p.num.isEmpty = true
  · simp only [h, if_true,value_empty f h,mul_zero]
    split_ifs <;> first | apply value_nil | exact value_empty f h
  simp only [h]
  split_ifs <;> try contradiction
  all_goals try simp only [value_nil,zero_mul,one_mul]
  all_goals
    dsimp only [value,denom]
    rw [show ∀ x : ℝ, ∀ n : ℕ, x^(n+1) = x^n*x from fun _ _ => pow_succ _ _]
    first | rw [mX_ev] | rw [mY_ev] | rw [mZ_ev]
    rw [div_mul_div_comm]
    congr 1
    ring

def cap (i : ℕ) := if i == 0 then 0 else if i == 2 then 2 else 1

/-- Try to continue the binary product recurrence through a prescribed number
of coefficients. True means that there is no continuation, even on this box. -/
def reject (j : Box) (s : List ℕ) (u v : ℕ) : ℕ → ℕ → ℕ → List Rep → Bool
  | 0, _, _, _ => false
  | d+1, h, k, q =>
    let a := u &&& h
    if a == 0 then
      reject j s u v d (2*h) (2*k) (nilR::q) &&
      reject j s u v d (2*h+1) (2*k+1) (oneR::q)
    else if v &&& k != 0 then
      !single a || reject j s u v d (2*h) (2*k) (nilR::q)
    else
      let z := compR j (dotR j s q)
      let n := le0 z.num
      (single a || ge0 z.num != n || reject j s u v d (2*h) (2*k) (nilR::q)) &&
      (n || reject j s u v d (2*h+1) (2*k) (z::q))

def check (j : Box) (s : List ℕ) (m : ℕ) : Bool :=
  let a := masks (s.map cap)
  reject j s a.1 a.2 m 1 1 [oneR]

theorem dotR_ev {j : Box} (f : Frame j) (s : List ℕ) (q : List Rep) :
    value f (dotR j s q) = dot (s.map (coord f)) (q.map (value f)) := by
  induction s generalizing q with
  | nil => simp [dotR,dot,value_nil]
  | cons i s ih =>
    cases q with
    | nil => simp [dotR,dot,value_nil]
    | cons x q =>
      simp only [dotR,List.map_cons,dot]
      split_ifs with h
      · simp [coord,h,ih]
      · rw [plus_ev,times_ev,ih]

theorem signR {j : Box} (f : Frame j) (p : Rep) :
    (le0 p.num = true → value f p ≤ 0) ∧ (value f p = 0 → ge0 p.num = le0 p.num) := by
  obtain ⟨_,hn,hz⟩ := cube_sign f.hu f.hv f.hw p.num
  have pos := denom_pos f p.a p.b p.c
  exact ⟨fun h => div_nonpos_of_nonpos_of_nonneg (hn h) pos.le,
    fun h => hz ((div_eq_zero_iff.mp h).resolve_right pos.ne')⟩

set_option maxHeartbeats 600000 in
theorem reject_sound {j : Box} (f : Frame j) (s : List ℕ) {p q : List ℝ}
    (hp : Valid p) (hq : Valid q) (e : p = s.map (coord f))
    {d : ℕ} (st : Stream p d q) (qs : List Rep) (he : q = qs.map (value f)) :
    let a := masks (p.map digit)
    let b := masks (q.map digit)
    reject j s a.1 a.2 d b.1 b.2 qs = false := by
  induction d generalizing q qs with
  | zero => rfl
  | succ d ih =>
    obtain ⟨c,hc,hr,rest⟩ := st
    have vc : Valid (c::q) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hc
      · exact hq x hx
    let a := masks (p.map digit)
    let b := masks (q.map digit)
    have next (z : Rep) (hz : c = value f z) :
        reject j s a.1 a.2 d (Nat.bit (digit c != 0) b.1) (Nat.bit (digit c == 2) b.2)
          (z::qs) = false :=
      ih vc rest (z::qs) (by rw [List.map_cons,← hz,← he])
    have spec := mask_spec hp hq
    change Spec (a.1 &&& b.1) (a.2 &&& b.2) (dot p q) at spec
    change reject j s a.1 a.2 (d+1) b.1 b.2 qs = false
    rw [reject]
    rcases spec with ⟨hs,zero,hit,solo⟩
    have next0 (c0 : c = 0) :
        reject j s a.1 a.2 d (2*b.1) (2*b.2) (nilR :: qs) = false := by
      simpa [digit,c0] using next nilR (c0.trans (value_nil f).symm)
    by_cases h : a.1 &&& b.1 = 0
    · have h' : c = 0 ∨ c = 1 := by simpa [zero.mp h] using hr
      simp only [h,beq_self_eq_true,if_true,Bool.and_eq_false_iff]
      rcases h' with c0|c1
      · exact Or.inl (next0 c0)
      · right
        simpa [digit,c1] using next oneR (c1.trans (value_one f).symm)
    have nz : 0 < dot p q := lt_of_le_of_ne hs fun eq => h (zero.mpr eq.symm)
    have h' : c + dot p q = 1 := hr.resolve_left (by linarith [hc.1])
    have c1 : c ≠ 1 := by linarith
    have hh : (a.1 &&& b.1 == 0) = false := by simpa using h
    simp only [hh,Bool.false_eq_true,if_false]
    by_cases k : a.2 &&& b.2 = 0
    · let z := compR j (dotR j s qs)
      have ez : c = value f z := by
        unfold z
        rw [comp_ev,dotR_ev,← e,← he]
        linarith
      have sz := signR f z
      simp only [k,bne_self_eq_false,Bool.false_eq_true,if_false,Bool.and_eq_false_iff]
      by_cases c0 : c = 0
      · left
        have no : single (a.1 &&& b.1) = false := by
          by_contra! hno
          have two := solo k (by simpa using hno)
          linarith
        have zz := sz.2 (ez.symm.trans c0)
        change (single (a.1 &&& b.1) || ge0 z.num != le0 z.num ||
          reject j s a.1 a.2 d (2*b.1) (2*b.2) (nilR::qs)) = false
        rw [zz,bne_self_eq_false,no,next0 c0]
        rfl
      · right
        have no : le0 z.num = false := by
          by_contra! hn
          have le := sz.1 (by simpa using hn)
          exact c0 (le_antisymm (ez.symm ▸ le) hc.1)
        have ne := next z ez
        simp [digit,c0,c1] at ne
        change (le0 z.num || reject j s a.1 a.2 d (2*b.1+1) (2*b.2) (z::qs)) = false
        rw [no,ne]
        rfl
    · have hit1 := hit k
      have c0 : c = 0 := by linarith [hit1.1,hc.1]
      have hh' : (a.2 &&& b.2 != 0) = true := by simpa using k
      simp only [hh',if_true,hit1.2 (by linarith [hc.1]),next0 c0]
      rfl

structure Span where
  l : ℤ
  r : ℤ
  d : ℤ

def Span.frac (s : Span) : Frac := ⟨(s.l,s.r),(s.d,s.d)⟩
def Span.left (s : Span) : Span := ⟨2*s.l,s.l+s.r,2*s.d⟩
def Span.mid (s : Span) : Span := ⟨s.l+s.r,s.l+s.r,2*s.d⟩
def Span.right (s : Span) : Span := ⟨s.l+s.r,2*s.r,2*s.d⟩
def whole : Span := ⟨0,1,1⟩

def Span.owns (s : Span) (x : ℝ) : Prop :=
  0 < (s.d:ℝ) ∧ ((s.l < x*s.d ∧ x*s.d < s.r) ∨ (s.l = x*s.d ∧ x*s.d = s.r))

theorem owns_whole {x : ℝ} (h : 0 < x ∧ x < 1) : whole.owns x := by
  simp [Span.owns,whole,h]

theorem Span.cut {s : Span} {x : ℝ} (h : s.owns x) :
    s.left.owns x ∨ s.mid.owns x ∨ s.right.owns x := by
  rcases h with ⟨hd,h⟩
  simp only [Span.owns,Span.left,Span.mid,Span.right,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  rcases lt_trichotomy (x*(2*s.d)) ((s.l:ℝ)+s.r) with low|eq|high
  · left
    exact ⟨by linarith,Or.inl ⟨by rcases h with h|h <;> linarith,low⟩⟩
  · exact Or.inr (Or.inl ⟨by linarith,Or.inr ⟨eq.symm,eq⟩⟩)
  · right; right
    exact ⟨by linarith,Or.inl ⟨high,by rcases h with h|h <;> linarith⟩⟩

theorem Span.param {s : Span} {x : ℝ} (h : s.owns x) :
    ∃ t : ℝ, 0 < t ∧ 0 < val t s.frac.bot ∧ val t s.frac.top / val t s.frac.bot = x := by
  obtain ⟨hd,h⟩ := h
  have aux (t : ℝ) (ht : 0 < t)
      (e : t * ((s.r:ℝ) - x * s.d) = x * s.d - s.l) :
      0 < val t s.frac.bot ∧ val t s.frac.top / val t s.frac.bot = x := by
    have pos : 0 < val t s.frac.bot := add_pos hd (mul_pos ht hd)
    refine ⟨pos,(div_eq_iff pos.ne').mpr ?_⟩
    dsimp [val,frac]
    linarith
  rcases h with ⟨hl,hr⟩|⟨hl,hr⟩
  · have u := sub_pos.mpr hl
    have v := sub_pos.mpr hr
    refine ⟨_,div_pos u v,aux _ (div_pos u v) (div_mul_cancel₀ _ v.ne')⟩
  · exact ⟨1,one_pos,aux _ one_pos (by linarith)⟩

/-- A split covers the two open halves and their common endpoint. -/
inductive Plan where
  | leaf (rev : Bool) (fuel : ℕ)
  | cutX (l e r : Plan)
  | cutY (l e r : Plan)
  | cutZ (l e r : Plan)

def verify (s : List ℕ) : Plan → Span → Span → Span → Bool
  | .leaf rev d,a,b,c =>
    check ⟨a.frac,b.frac,c.frac⟩ ((if rev then s.reverse else s) ++ [2]) d
  | .cutX l e r,a,b,c =>
    verify s l a.left b c && verify s e a.mid b c && verify s r a.right b c
  | .cutY l e r,a,b,c =>
    verify s l a b.left c && verify s e a b.mid c && verify s r a b.right c
  | .cutZ l e r,a,b,c =>
    verify s l a b c.left && verify s e a b c.mid && verify s r a b c.right

def Both (p : List ℝ) : Prop :=
  Valid p ∧ ∀ m : ℕ, Stream (p ++ [1]) m [1] ∧ Stream (p.reverse ++ [1]) m [1]

theorem Both.rev {p : List ℝ} (h : Both p) : Both p.reverse := by
  refine ⟨fun x hx => h.1 x (by simpa using hx),fun m => ?_⟩
  simpa only [List.reverse_reverse] using And.symm (h.2 m)

noncomputable def pick (x y z : ℝ) (i : ℕ) : ℝ :=
  if i == 0 then 0 else if i == 2 then 1 else if i == 1 then x else
  if i == 3 then y else z

theorem check_false {j : Box} (f : Frame j) {s : List ℕ} {p : List ℝ}
    (h : Both p) (e : p = s.map (coord f)) (m : p.map digit = s.map cap)
    {d : ℕ} (ok : check j (s ++ [2]) d = true) : False := by
  have vp : Valid (p ++ [1]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact h.1 _ hx
    · obtain rfl := List.mem_singleton.mp hx
      exact ⟨zero_le_one,le_rfl⟩
  have vq : Valid [1] := by simp [Valid]
  have e' : p ++ [1] = (s ++ [2]).map (coord f) := by
    rw [List.map_append,← e]
    rfl
  have m' : (p ++ [1]).map digit = (s ++ [2]).map cap := by
    simp [List.map_append,m,digit,cap]
  have out := reject_sound f (s ++ [2]) vp vq e' (h.2 d).1 [oneR] (by simp [value_one])
  dsimp only at out
  rw [m'] at out
  have unit : masks ([1].map digit) = (1,1) := by
    simp [masks,digit]
  rw [unit] at out
  exact Bool.false_ne_true (out.symm.trans ok)

theorem plan_false {p : List ℝ} {s : List ℕ} {x y z : ℝ}
    (h : Both p) (e : p = s.map (pick x y z)) (m : p.map digit = s.map cap)
    (w : Plan) {a b c : Span} (hx : a.owns x) (hy : b.owns y) (hz : c.owns z)
    (ok : verify s w a b c = true) : False := by
  induction w generalizing a b c with
  | leaf rev fuel =>
    obtain ⟨u,hu,dx,ex⟩ := Span.param hx
    obtain ⟨v,hv,dy,ey⟩ := Span.param hy
    obtain ⟨t,ht,dz,ez⟩ := Span.param hz
    let f : Frame ⟨a.frac,b.frac,c.frac⟩ := ⟨u,v,t,hu,hv,ht,dx,dy,dz⟩
    have eq : pick x y z = coord f := by
      funext i
      simp only [pick,coord,f,ex,ey,ez]
    rw [eq] at e
    cases rev with
    | false => exact check_false f h e m ok
    | true =>
      apply check_false (d:=fuel) (s:=s.reverse) f h.rev _ _ ok
      · rw [e,List.map_reverse]
      · rw [List.map_reverse,m,List.map_reverse]
  | cutX l t r il it ir =>
    simp only [verify,Bool.and_eq_true] at ok
    rcases Span.cut hx with hl|ht|hr
    · exact il hl hy hz ok.1.1
    · exact it ht hy hz ok.1.2
    · exact ir hr hy hz ok.2
  | cutY l t r il it ir =>
    simp only [verify,Bool.and_eq_true] at ok
    rcases Span.cut hy with hl|ht|hr
    · exact il hx hl hz ok.1.1
    · exact it hx ht hz ok.1.2
    · exact ir hx hr hz ok.2
  | cutZ l t r il it ir =>
    simp only [verify,Bool.and_eq_true] at ok
    rcases Span.cut hz with hl|ht|hr
    · exact il hx hy hl ok.1.1
    · exact it hx hy ht ok.1.2
    · exact ir hx hy hr ok.2

def axis (i : ℕ) := if i == 1 then 1 else if i == 3 then 3 else 4

def params (s : List ℕ) := (s.filter fun i => cap i == 1).map axis

noncomputable def read (g : ℕ → ℝ) (i : ℕ) :=
  if i == 0 then 0 else if i == 2 then 1 else g (axis i)

theorem read_same {s : List ℕ} {u : ℕ} (h : u ∉ params s)
    (g : ℕ → ℝ) (x : ℝ) :
    s.map (read (fun i => if i = u then x else g i)) = s.map (read g) := by
  apply List.map_congr_left
  intro i hi
  by_cases z : i = 0
  · simp [read,z]
  by_cases t : i = 2
  · simp [read,t]
  have no : axis i ≠ u := by
    intro eq
    exact h (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,by simp [cap,z,t]⟩,eq⟩)
  simp [read,no]

theorem decode {p : List ℝ} {s : List ℕ} (hp : Valid p)
    (nd : (params s).Nodup) (he : p.map digit = s.map cap) :
    ∃ g : ℕ → ℝ, (∀ i, 0 < g i ∧ g i < 1) ∧ p = s.map (read g) := by
  induction s generalizing p with
  | nil =>
    have e : p = [] := by simpa using he
    exact ⟨fun _ => 1/2,by intro i; norm_num,e⟩
  | cons i s ih =>
    cases p with
    | nil => simp at he
    | cons x p =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at he
      have vp : Valid p := fun y hy => hp y (by simp [hy])
      have bx := hp x (by simp)
      by_cases z : i = 0
      · have x0 : x = 0 := by
          have d0 : digit x = 0 := by simpa [z,cap] using he.1
          unfold digit at d0
          split_ifs at d0
          assumption
        have d : (params s).Nodup := by simpa [params,z,cap] using nd
        obtain ⟨g,bg,hg⟩ := ih vp d he.2
        exact ⟨g,bg,by rw [List.map_cons,← hg]; simp [read,z,x0]⟩
      by_cases t : i = 2
      · have x1 : x = 1 := by
          have d1 : digit x = 2 := by simpa [t,cap] using he.1
          unfold digit at d1
          split_ifs at d1 <;> first | assumption | contradiction
        have d : (params s).Nodup := by simpa [params,t,cap] using nd
        obtain ⟨g,bg,hg⟩ := ih vp d he.2
        exact ⟨g,bg,by rw [List.map_cons,← hg]; simp [read,t,x1]⟩
      have d1 : digit x = 1 := by simpa [cap,z,t] using he.1
      have x0 : x ≠ 0 := by intro e; simp [digit,e] at d1
      have x1 : x ≠ 1 := by intro e; simp [digit,e] at d1
      have d : axis i ∉ params s ∧ (params s).Nodup := by
        simpa [params,cap,z,t] using nd
      obtain ⟨g,bg,hg⟩ := ih vp d.2 he.2
      refine ⟨fun j => if j = axis i then x else g j,?_,?_⟩
      · intro j
        dsimp only
        split_ifs
        · exact ⟨lt_of_le_of_ne bx.1 x0.symm,lt_of_le_of_ne bx.2 x1⟩
        · exact bg j
      · rw [List.map_cons, read_same d.1 g x,← hg]
        simp [read,z,t]

theorem direct {p : List ℝ} (h : Both p) (s : List ℕ) (w : Plan)
    (nd : (params s).Nodup) (ok : verify s w whole whole whole = true)
    (he : p.map digit = s.map cap) : False := by
  obtain ⟨g,bg,hg⟩ := decode h.1 nd he
  have eq : read g = pick (g 1) (g 3) (g 4) := by
    funext i
    unfold read pick axis
    split_ifs <;> rfl
  rw [eq] at hg
  exact plan_false h hg he w (owns_whole (bg 1)) (owns_whole (bg 3))
    (owns_whole (bg 4)) ok

/-- The degree-ten pattern supported only in even degrees can instead be
tested at half the degree: discard the odd rows of the convolution. -/
def pad {α : Type} [Zero α] : List α → List α
  | [] => [0]
  | x :: xs => 0 :: x :: pad xs

def stretch : List ℝ → List ℝ
  | [] => []
  | x :: xs => 0 :: x :: stretch xs

def evens : List ℝ → List ℝ
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: evens xs

theorem pad_rev (p : List ℝ) : (pad p).reverse = pad p.reverse := by
  have aux (q : List ℝ) (x : ℝ) : pad (q ++ [x]) = pad q ++ [x,0] := by
    induction q <;> simp [pad, *]
  induction p with
  | nil => simp [pad]
  | cons x p ih =>
    rw [pad,List.reverse_cons,List.reverse_cons,ih,List.reverse_cons,aux]
    simp

theorem stretch_pad (p : List ℝ) : pad p ++ [1] = stretch (p ++ [1]) := by
  induction p <;> simp [pad,stretch, *]

theorem dot_stretch (p q : List ℝ) (c : ℝ) :
    dot (stretch p) (c::q) = dot p (evens q) := by
  induction p generalizing q c with
  | nil => simp [dot,stretch]
  | cons x p ih =>
    cases q with
    | nil => simp [stretch,evens,dot]
    | cons y q =>
      cases q with
      | nil =>
        have a (s : List ℝ) : dot s [] = 0 := by cases s <;> rfl
        simp [stretch,evens,dot,a]
      | cons z q =>
        rw [stretch,dot,dot,evens,dot,ih]
        simp

theorem stream_even {p q : List ℝ} {m : ℕ} (h : Stream (stretch p) (2*m) q) :
    Stream p m (evens q) := by
  induction m generalizing q with
  | zero => trivial
  | succ m ih =>
    rw [Nat.mul_succ, Stream] at h
    obtain ⟨c,_,_,inner⟩ := h
    obtain ⟨x,hx,row,rest⟩ := inner
    rw [dot_stretch] at row
    exact ⟨x,hx,row,ih rest⟩

theorem unpad {p : List ℝ} {s : List ℕ} (he : p.map digit = pad s) :
    ∃ t : List ℝ, p = pad t ∧ t.map digit = s := by
  have zero {x : ℝ} (h : digit x = 0) : x = 0 := by
    unfold digit at h
    split_ifs at h
    assumption
  induction s generalizing p with
  | nil =>
    rw [pad,List.map_eq_cons_iff] at he
    obtain ⟨x,xs,rfl,hx,hxs⟩ := he
    simp at hxs
    exact ⟨[],by simp [zero hx,hxs,pad],rfl⟩
  | cons i s ih =>
    rw [pad,List.map_eq_cons_iff] at he
    obtain ⟨x,xs,rfl,hx,hxs⟩ := he
    obtain ⟨y,ys,rfl,hy,hys⟩ := List.map_eq_cons_iff.mp hxs
    obtain ⟨t,rfl,ht⟩ := ih hys
    exact ⟨y::t,by rw [zero hx,pad],by simp [ht,hy]⟩

theorem half {p : List ℝ} (h : Both p) (s : List ℕ) (w : Plan)
    (nd : (params s).Nodup) (ok : verify s w whole whole whole = true)
    (he : p.map digit = pad (s.map cap)) : False := by
  obtain ⟨t,rfl,ht⟩ := unpad he
  have sub (x : ℝ) (q : List ℝ) (hx : x ∈ q) : x ∈ pad q := by
    induction q with
    | nil => simp at hx
    | cons a q ih =>
      rw [pad]
      rcases List.mem_cons.mp hx with rfl|hx
      · simp
      · simp [ih hx]
  have b : Both t := by
    refine ⟨fun x hx => h.1 x (sub x t hx),fun m => ?_⟩
    obtain ⟨l,r⟩ := h.2 (2*m)
    rw [stretch_pad] at l
    rw [pad_rev,stretch_pad] at r
    exact ⟨stream_even l, stream_even r⟩
  exact direct b s w nd ok ht
def survivors : List (List ℕ) :=
  [[0,0,0,0,0,0,1,0,0],
   [0,0,0,0,0,0,1,0,2],
   [0,0,0,0,0,0,1,1,0],
   [0,0,0,0,0,0,2,1,0],
   [0,0,0,0,0,1,0,0,0],
   [0,0,0,0,0,1,0,1,2],
   [0,0,0,0,0,1,0,2,2],
   [0,0,0,0,0,1,1,0,2],
   [0,0,0,0,0,1,1,1,0],
   [0,0,0,0,0,1,1,2,0],
   [0,0,0,0,0,1,2,1,0],
   [0,0,0,0,2,0,1,0,0],
   [0,0,0,0,2,1,0,0,0],
   [0,0,0,1,0,0,0,1,2],
   [0,0,0,1,0,0,1,0,0],
   [0,0,0,1,0,0,1,1,2],
   [0,0,0,1,0,0,2,0,0],
   [0,0,0,1,2,0,1,0,0],
   [0,0,0,1,2,0,2,0,0],
   [0,0,1,0,0,0,0,2,0]]

def trial (p : List ℕ) := !screen p || survivors.contains p || survivors.contains p.reverse

def choices : List (List ℕ) := [[0,2],[0,1,2],[0,1,2],[0,1,2],[0,1,2],[0,1,2],[0,1,2],[0,1,2],[0,2]]

theorem pair {rs : List (List ℕ)} {p : List ℕ}
    (a : allPatterns trial rs (0 :: p) = true) (b : allPatterns trial rs (2 :: p) = true) :
    allPatterns trial ([0,2] :: rs) p = true := by simp [allPatterns,a,b]
theorem triple {rs : List (List ℕ)} {p : List ℕ}
    (a : allPatterns trial rs (0 :: p) = true) (b : allPatterns trial rs (1 :: p) = true)
    (c : allPatterns trial rs (2 :: p) = true) :
    allPatterns trial ([0,1,2] :: rs) p = true := by simp [allPatterns,a,b,c]

def rest : List (List ℕ) := [[0,1,2],[0,1,2],[0,1,2],[0,1,2],[0,1,2],[0,2]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block000 : allPatterns trial rest [0,0,0] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block001 : allPatterns trial rest [1,0,0] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block002 : allPatterns trial rest [2,0,0] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block010 : allPatterns trial rest [0,1,0] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block011 : allPatterns trial rest [1,1,0] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block012 : allPatterns trial rest [2,1,0] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block020 : allPatterns trial rest [0,2,0] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block021 : allPatterns trial rest [1,2,0] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block022 : allPatterns trial rest [2,2,0] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block200 : allPatterns trial rest [0,0,2] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block201 : allPatterns trial rest [1,0,2] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block202 : allPatterns trial rest [2,0,2] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block210 : allPatterns trial rest [0,1,2] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block211 : allPatterns trial rest [1,1,2] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block212 : allPatterns trial rest [2,1,2] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block220 : allPatterns trial rest [0,2,2] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block221 : allPatterns trial rest [1,2,2] = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem block222 : allPatterns trial rest [2,2,2] = true := by decide +kernel

theorem table : allPatterns trial choices [] = true :=
  pair (triple
      (triple block000 block001 block002)
      (triple block010 block011 block012)
      (triple block020 block021 block022))
     (triple
      (triple block200 block201 block202)
      (triple block210 block211 block212)
      (triple block220 block221 block222))

def tree0 : Plan := (.cutX (.leaf true 73) (.leaf true 42) (.leaf true 16))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert0_1 : verify [0,0,0,0,0,0,1,0,0] (.leaf true 73) whole.left whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert0_2 : verify [0,0,0,0,0,0,1,0,0] (.leaf true 42) whole.mid whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert0_3 : verify [0,0,0,0,0,0,1,0,0] (.leaf true 16) whole.right whole whole = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem cert0 : verify [0,0,0,0,0,0,1,0,0] tree0 whole whole whole = true := by
  simp only [tree0,verify,Bool.and_eq_true]
  exact ⟨⟨cert0_1,cert0_2⟩,cert0_3⟩

def tree1 : Plan := (.cutX (.leaf true 10) (.leaf true 10) (.cutX (.leaf true 18) (.leaf true 7) (.leaf true 7)))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert1_1 : verify [0,0,0,0,0,0,1,0,2] (.leaf true 10) whole.left whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert1_2 : verify [0,0,0,0,0,0,1,0,2] (.leaf true 10) whole.mid whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert1_3 : verify [0,0,0,0,0,0,1,0,2] (.leaf true 18) whole.right.left whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert1_4 : verify [0,0,0,0,0,0,1,0,2] (.leaf true 7) whole.right.mid whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert1_5 : verify [0,0,0,0,0,0,1,0,2] (.leaf true 7) whole.right.right whole whole = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem cert1 : verify [0,0,0,0,0,0,1,0,2] tree1 whole whole whole = true := by
  simp only [tree1,verify,Bool.and_eq_true]
  exact ⟨⟨cert1_1,cert1_2⟩,⟨⟨cert1_3,cert1_4⟩,cert1_5⟩⟩

def tree2 : Plan := (.cutY (.leaf true 10) (.leaf true 10) (.cutX (.leaf true 11) (.leaf true 10) (.cutY (.cutX (.leaf true 10) (.leaf true 10) (.leaf true 14)) (.leaf true 14) (.cutX (.leaf true 10) (.leaf true 7) (.leaf true 7)))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert2_1 : verify [0,0,0,0,0,0,1,3,0] (.leaf true 10) whole whole.left whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert2_2 : verify [0,0,0,0,0,0,1,3,0] (.leaf true 10) whole whole.mid whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert2_3 : verify [0,0,0,0,0,0,1,3,0] (.leaf true 11) whole.left whole.right whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert2_4 : verify [0,0,0,0,0,0,1,3,0] (.leaf true 10) whole.mid whole.right whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert2_5 : verify [0,0,0,0,0,0,1,3,0] (.leaf true 10) whole.right.left whole.right.left whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert2_6 : verify [0,0,0,0,0,0,1,3,0] (.leaf true 10) whole.right.mid whole.right.left whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert2_7 : verify [0,0,0,0,0,0,1,3,0] (.leaf true 14) whole.right.right whole.right.left whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert2_8 : verify [0,0,0,0,0,0,1,3,0] (.leaf true 14) whole.right whole.right.mid whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert2_9 : verify [0,0,0,0,0,0,1,3,0] (.leaf true 10) whole.right.left whole.right.right whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert2_10 : verify [0,0,0,0,0,0,1,3,0] (.leaf true 7) whole.right.mid whole.right.right whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert2_11 : verify [0,0,0,0,0,0,1,3,0] (.leaf true 7) whole.right.right whole.right.right whole = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem cert2 : verify [0,0,0,0,0,0,1,3,0] tree2 whole whole whole = true := by
  simp only [tree2,verify,Bool.and_eq_true]
  exact ⟨⟨cert2_1,cert2_2⟩,⟨⟨cert2_3,cert2_4⟩,⟨⟨⟨⟨cert2_5,cert2_6⟩,cert2_7⟩,cert2_8⟩,⟨⟨cert2_9,cert2_10⟩,cert2_11⟩⟩⟩⟩

def tree3 : Plan := (.leaf true 14)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert3 : verify [0,0,0,0,0,0,2,1,0] tree3 whole whole whole = true := by decide +kernel

def tree4 : Plan := (.cutX (.cutX (.leaf false 28) (.leaf false 28) (.cutX (.leaf false 28) (.leaf true 29) (.leaf true 29))) (.leaf true 19) (.leaf true 9))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert4_1 : verify [0,0,1,0] (.leaf false 28) whole.left.left whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert4_2 : verify [0,0,1,0] (.leaf false 28) whole.left.mid whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert4_3 : verify [0,0,1,0] (.leaf false 28) whole.left.right.left whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert4_4 : verify [0,0,1,0] (.leaf true 29) whole.left.right.mid whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert4_5 : verify [0,0,1,0] (.leaf true 29) whole.left.right.right whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert4_6 : verify [0,0,1,0] (.leaf true 19) whole.mid whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert4_7 : verify [0,0,1,0] (.leaf true 9) whole.right whole whole = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem cert4 : verify [0,0,1,0] tree4 whole whole whole = true := by
  simp only [tree4,verify,Bool.and_eq_true]
  exact ⟨⟨⟨⟨cert4_1,cert4_2⟩,⟨⟨cert4_3,cert4_4⟩,cert4_5⟩⟩,cert4_6⟩,cert4_7⟩

def tree5 : Plan := (.cutY (.leaf true 12) (.leaf true 10) (.leaf true 10))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert5_1 : verify [0,0,0,0,0,1,0,3,2] (.leaf true 12) whole whole.left whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert5_2 : verify [0,0,0,0,0,1,0,3,2] (.leaf true 10) whole whole.mid whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert5_3 : verify [0,0,0,0,0,1,0,3,2] (.leaf true 10) whole whole.right whole = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem cert5 : verify [0,0,0,0,0,1,0,3,2] tree5 whole whole whole = true := by
  simp only [tree5,verify,Bool.and_eq_true]
  exact ⟨⟨cert5_1,cert5_2⟩,cert5_3⟩

def tree6 : Plan := (.leaf true 10)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert6 : verify [0,0,0,0,0,1,0,2,2] tree6 whole whole whole = true := by decide +kernel

def tree7 : Plan := (.leaf true 10)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert7 : verify [0,0,0,0,0,1,3,0,2] tree7 whole whole whole = true := by decide +kernel

def tree8 : Plan := (.cutZ (.leaf true 10) (.leaf true 10) (.cutY (.leaf true 10) (.leaf true 10) (.cutX (.leaf false 25) (.leaf true 10) (.leaf true 10))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert8_1 : verify [0,0,0,0,0,1,3,4,0] (.leaf true 10) whole whole whole.left = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert8_2 : verify [0,0,0,0,0,1,3,4,0] (.leaf true 10) whole whole whole.mid = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert8_3 : verify [0,0,0,0,0,1,3,4,0] (.leaf true 10) whole whole.left whole.right = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert8_4 : verify [0,0,0,0,0,1,3,4,0] (.leaf true 10) whole whole.mid whole.right = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert8_5 : verify [0,0,0,0,0,1,3,4,0] (.leaf false 25) whole.left whole.right whole.right = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert8_6 : verify [0,0,0,0,0,1,3,4,0] (.leaf true 10) whole.mid whole.right whole.right = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert8_7 : verify [0,0,0,0,0,1,3,4,0] (.leaf true 10) whole.right whole.right whole.right = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem cert8 : verify [0,0,0,0,0,1,3,4,0] tree8 whole whole whole = true := by
  simp only [tree8,verify,Bool.and_eq_true]
  exact ⟨⟨cert8_1,cert8_2⟩,⟨⟨cert8_3,cert8_4⟩,⟨⟨cert8_5,cert8_6⟩,cert8_7⟩⟩⟩

def tree9 : Plan := (.cutY (.leaf true 10) (.leaf true 10) (.leaf true 7))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert9_1 : verify [0,0,0,0,0,1,3,2,0] (.leaf true 10) whole whole.left whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert9_2 : verify [0,0,0,0,0,1,3,2,0] (.leaf true 10) whole whole.mid whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert9_3 : verify [0,0,0,0,0,1,3,2,0] (.leaf true 7) whole whole.right whole = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem cert9 : verify [0,0,0,0,0,1,3,2,0] tree9 whole whole whole = true := by
  simp only [tree9,verify,Bool.and_eq_true]
  exact ⟨⟨cert9_1,cert9_2⟩,cert9_3⟩

def tree10 : Plan := (.leaf true 10)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert10 : verify [0,0,0,0,0,1,2,3,0] tree10 whole whole whole = true := by decide +kernel

def tree11 : Plan := (.cutX (.cutX (.leaf false 87) (.leaf false 61) (.cutX (.leaf false 57) (.leaf false 31) (.leaf false 31))) (.leaf false 31) (.leaf false 19))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert11_1 : verify [0,0,0,0,2,0,1,0,0] (.leaf false 87) whole.left.left whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert11_2 : verify [0,0,0,0,2,0,1,0,0] (.leaf false 61) whole.left.mid whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert11_3 : verify [0,0,0,0,2,0,1,0,0] (.leaf false 57) whole.left.right.left whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert11_4 : verify [0,0,0,0,2,0,1,0,0] (.leaf false 31) whole.left.right.mid whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert11_5 : verify [0,0,0,0,2,0,1,0,0] (.leaf false 31) whole.left.right.right whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert11_6 : verify [0,0,0,0,2,0,1,0,0] (.leaf false 31) whole.mid whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert11_7 : verify [0,0,0,0,2,0,1,0,0] (.leaf false 19) whole.right whole whole = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem cert11 : verify [0,0,0,0,2,0,1,0,0] tree11 whole whole whole = true := by
  simp only [tree11,verify,Bool.and_eq_true]
  exact ⟨⟨⟨⟨cert11_1,cert11_2⟩,⟨⟨cert11_3,cert11_4⟩,cert11_5⟩⟩,cert11_6⟩,cert11_7⟩

def tree12 : Plan := (.cutX (.leaf true 39) (.leaf true 22) (.leaf true 13))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert12_1 : verify [0,0,0,0,2,1,0,0,0] (.leaf true 39) whole.left whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert12_2 : verify [0,0,0,0,2,1,0,0,0] (.leaf true 22) whole.mid whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert12_3 : verify [0,0,0,0,2,1,0,0,0] (.leaf true 13) whole.right whole whole = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem cert12 : verify [0,0,0,0,2,1,0,0,0] tree12 whole whole whole = true := by
  simp only [tree12,verify,Bool.and_eq_true]
  exact ⟨⟨cert12_1,cert12_2⟩,cert12_3⟩

def tree13 : Plan := (.leaf true 10)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert13 : verify [0,0,0,1,0,0,0,3,2] tree13 whole whole whole = true := by decide +kernel

def tree14 : Plan := (.cutY (.cutX (.cutY (.cutX (.leaf true 53) (.leaf true 33) (.leaf true 33)) (.cutX (.leaf true 53) (.leaf true 33) (.leaf true 33)) (.cutX (.cutY (.leaf true 53) (.leaf false 18) (.leaf false 18)) (.leaf true 53) (.cutY (.leaf true 33) (.leaf true 33) (.leaf true 53)))) (.leaf false 18) (.leaf false 18)) (.cutX (.leaf false 27) (.leaf false 18) (.leaf false 18)) (.cutX (.leaf false 27) (.leaf false 18) (.leaf false 18)))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_1 : verify [0,0,0,1,0,0,3,0,0] (.leaf true 53) whole.left.left whole.left.left whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_2 : verify [0,0,0,1,0,0,3,0,0] (.leaf true 33) whole.left.mid whole.left.left whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_3 : verify [0,0,0,1,0,0,3,0,0] (.leaf true 33) whole.left.right whole.left.left whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_4 : verify [0,0,0,1,0,0,3,0,0] (.leaf true 53) whole.left.left whole.left.mid whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_5 : verify [0,0,0,1,0,0,3,0,0] (.leaf true 33) whole.left.mid whole.left.mid whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_6 : verify [0,0,0,1,0,0,3,0,0] (.leaf true 33) whole.left.right whole.left.mid whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_7 : verify [0,0,0,1,0,0,3,0,0] (.leaf true 53) whole.left.left whole.left.right.left whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_8 : verify [0,0,0,1,0,0,3,0,0] (.leaf false 18) whole.left.left whole.left.right.mid whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_9 : verify [0,0,0,1,0,0,3,0,0] (.leaf false 18) whole.left.left whole.left.right.right whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_10 : verify [0,0,0,1,0,0,3,0,0] (.leaf true 53) whole.left.mid whole.left.right whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_11 : verify [0,0,0,1,0,0,3,0,0] (.leaf true 33) whole.left.right whole.left.right.left whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_12 : verify [0,0,0,1,0,0,3,0,0] (.leaf true 33) whole.left.right whole.left.right.mid whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_13 : verify [0,0,0,1,0,0,3,0,0] (.leaf true 53) whole.left.right whole.left.right.right whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_14 : verify [0,0,0,1,0,0,3,0,0] (.leaf false 18) whole.mid whole.left whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_15 : verify [0,0,0,1,0,0,3,0,0] (.leaf false 18) whole.right whole.left whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_16 : verify [0,0,0,1,0,0,3,0,0] (.leaf false 27) whole.left whole.mid whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_17 : verify [0,0,0,1,0,0,3,0,0] (.leaf false 18) whole.mid whole.mid whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_18 : verify [0,0,0,1,0,0,3,0,0] (.leaf false 18) whole.right whole.mid whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_19 : verify [0,0,0,1,0,0,3,0,0] (.leaf false 27) whole.left whole.right whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_20 : verify [0,0,0,1,0,0,3,0,0] (.leaf false 18) whole.mid whole.right whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert14_21 : verify [0,0,0,1,0,0,3,0,0] (.leaf false 18) whole.right whole.right whole = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem cert14 : verify [0,0,0,1,0,0,3,0,0] tree14 whole whole whole = true := by
  simp only [tree14,verify,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨cert14_1,cert14_2⟩,cert14_3⟩,⟨⟨cert14_4,cert14_5⟩,cert14_6⟩⟩,⟨⟨⟨⟨cert14_7,cert14_8⟩,cert14_9⟩,cert14_10⟩,⟨⟨cert14_11,cert14_12⟩,cert14_13⟩⟩⟩,cert14_14⟩,cert14_15⟩,⟨⟨cert14_16,cert14_17⟩,cert14_18⟩⟩,⟨⟨cert14_19,cert14_20⟩,cert14_21⟩⟩

def tree15 : Plan := (.leaf true 10)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert15 : verify [0,0,0,1,0,0,3,4,2] tree15 whole whole whole = true := by decide +kernel

def tree16 : Plan := (.leaf false 18)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert16 : verify [0,0,0,1,0,0,2,0,0] tree16 whole whole whole = true := by decide +kernel

def tree17 : Plan := (.leaf false 14)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert17 : verify [0,0,0,1,2,0,3,0,0] tree17 whole whole whole = true := by decide +kernel

def tree18 : Plan := (.leaf false 18)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert18 : verify [0,0,0,1,2,0,2,0,0] tree18 whole whole whole = true := by decide +kernel

def tree19 : Plan := (.cutX (.leaf false 19) (.leaf false 19) (.leaf false 14))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert19_1 : verify [0,0,1,0,0,0,0,2,0] (.leaf false 19) whole.left whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert19_2 : verify [0,0,1,0,0,0,0,2,0] (.leaf false 19) whole.mid whole whole = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem cert19_3 : verify [0,0,1,0,0,0,0,2,0] (.leaf false 14) whole.right whole whole = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem cert19 : verify [0,0,1,0,0,0,0,2,0] tree19 whole whole whole = true := by
  simp only [tree19,verify,Bool.and_eq_true]
  exact ⟨⟨cert19_1,cert19_2⟩,cert19_3⟩

set_option maxHeartbeats 1200000 in
theorem eliminated {p : List ℝ} (h : Both p) (e : p.map digit ∈ survivors) : False := by
  simp only [survivors,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · exact direct h [0,0,0,0,0,0,1,0,0] tree0 (by decide) cert0 e
  · exact direct h [0,0,0,0,0,0,1,0,2] tree1 (by decide) cert1 e
  · exact direct h [0,0,0,0,0,0,1,3,0] tree2 (by decide) cert2 e
  · exact direct h [0,0,0,0,0,0,2,1,0] tree3 (by decide) cert3 e
  · exact half h [0,0,1,0] tree4 (by decide) cert4 e
  · exact direct h [0,0,0,0,0,1,0,3,2] tree5 (by decide) cert5 e
  · exact direct h [0,0,0,0,0,1,0,2,2] tree6 (by decide) cert6 e
  · exact direct h [0,0,0,0,0,1,3,0,2] tree7 (by decide) cert7 e
  · exact direct h [0,0,0,0,0,1,3,4,0] tree8 (by decide) cert8 e
  · exact direct h [0,0,0,0,0,1,3,2,0] tree9 (by decide) cert9 e
  · exact direct h [0,0,0,0,0,1,2,3,0] tree10 (by decide) cert10 e
  · exact direct h [0,0,0,0,2,0,1,0,0] tree11 (by decide) cert11 e
  · exact direct h [0,0,0,0,2,1,0,0,0] tree12 (by decide) cert12 e
  · exact direct h [0,0,0,1,0,0,0,3,2] tree13 (by decide) cert13 e
  · exact direct h [0,0,0,1,0,0,3,0,0] tree14 (by decide) cert14 e
  · exact direct h [0,0,0,1,0,0,3,4,2] tree15 (by decide) cert15 e
  · exact direct h [0,0,0,1,0,0,2,0,0] tree16 (by decide) cert16 e
  · exact direct h [0,0,0,1,2,0,3,0,0] tree17 (by decide) cert17 e
  · exact direct h [0,0,0,1,2,0,2,0,0] tree18 (by decide) cert18 e
  · exact direct h [0,0,1,0,0,0,0,2,0] tree19 (by decide) cert19 e

theorem valid_pass {p : List ℝ} (v : Valid p) (h : Stream (p ++ [1]) 13 [1]) :
    pass (p.map digit) = true := by
  have vp : Valid (p ++ [1]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact v x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact ⟨zero_le_one,le_rfl⟩
  have hw := walk_ok vp (by simp [Valid]) h
  have eq : ([1]:List ℝ).map digit = [2] := by simp [digit]
  dsimp only at hw
  rw [List.map_append,eq] at hw
  exact hw

theorem cleaned {p : List ℝ} (h : Both p) (t : trial (p.map digit) = true) :
    ∀ x ∈ p, x = 0 ∨ x = 1 := by
  intro x hx
  by_contra! contra
  have dx : digit x = 1 := by simp [digit,contra.1,contra.2]
  have hm : 1 ∈ p.map digit := List.mem_map.mpr ⟨x,hx,dx⟩
  have f := valid_pass h.1 (h.2 13).1
  have g := valid_pass h.rev.1 (h.2 13).2
  rw [List.map_reverse] at g
  have sc : screen (p.map digit) = true := by simp [screen,f,g,hm]
  simp [trial,sc] at t
  rcases t with e|e
  · exact eliminated h e
  · exact eliminated h.rev (by simpa only [List.map_reverse] using e)

theorem step {f : List ℕ → Bool} {rows : List (List ℕ)} {l p : List ℕ}
    (h : allPatterns f (l::rows) p = true) {i : ℕ} (hi : i ∈ l) :
    allPatterns f rows (i::p) = true :=
  List.all_eq_true.mp h i hi

theorem any_digit (x : ℝ) : digit x ∈ [0,1,2] := by
  unfold digit
  split_ifs <;> decide

theorem end_digit {x : ℝ} (h : x = 0 ∨ x = 1) : digit x ∈ [0,2] := by
  rcases h with rfl|rfl <;> simp [digit]

theorem nine (tab : allPatterns trial choices [] = true)
    (a b c d e f g h i : ℝ) (ha : a = 0 ∨ a = 1) (hi : i = 0 ∨ i = 1)
    (given : Both [a,b,c,d,e,f,g,h,i]) :
    ∀ x ∈ [a,b,c,d,e,f,g,h,i], x = 0 ∨ x = 1 := by
  have h9 := step tab (end_digit hi)
  have h8 := step h9 (any_digit h)
  have h7 := step h8 (any_digit g)
  have h6 := step h7 (any_digit f)
  have h5 := step h6 (any_digit e)
  have h4 := step h5 (any_digit d)
  have h3 := step h4 (any_digit c)
  have h2 := step h3 (any_digit b)
  exact cleaned given (step h2 (end_digit ha))

open Polynomial
open OMA.R_Mathoverflow339137_mathoverflow_339137_R1

noncomputable def hist (q : ℕ → ℝ) : ℕ → List ℝ
  | 0 => []
  | n+1 => q n :: hist q n

theorem dot_coeff (f q : ℕ → ℝ) (m n : ℕ) (hz : ∀ i, m ≤ i → f i = 0) :
    dot ((List.range m).map f) (hist q n) =
      ∑ i ∈ Finset.range n, f i * q (n - 1 - i) := by
  induction n generalizing f m with
  | zero =>
    have dn (p : List ℝ) : dot p [] = 0 := by cases p <;> rfl
    simp [hist,dn]
  | succ n ih =>
    cases m with
    | zero => simp [dot,hz]
    | succ m =>
      have hz' : ∀ i, m ≤ i → (f ∘ Nat.succ) i = 0 := fun i h => hz _ (Nat.succ_le_succ h)
      rw [List.range_succ_eq_map,List.map_cons,List.map_map,hist,dot,
        ih (f ∘ Nat.succ) m hz',Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel,Nat.sub_zero,Function.comp_apply,Nat.succ_eq_add_one]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show n - 1 - i = n - (i+1) by omega]

noncomputable def block (P : ℝ[X]) : List ℝ :=
  [P.coeff 1,P.coeff 2,P.coeff 3,P.coeff 4,P.coeff 5,
   P.coeff 6,P.coeff 7,P.coeff 8,P.coeff 9]

theorem conv {P Q : ℝ[X]} (hP : P.Monic) (hd : P.natDegree = 10)
    (hp0 : P.coeff 0 = 1) (n : ℕ) :
    Q.coeff n + dot (block P ++ [1]) (hist Q.coeff n) = (P*Q).coeff n := by
  have ht : P.coeff 10 = 1 := hd ▸ hP.coeff_natDegree
  have e : block P ++ [1] = (List.range 10).map fun i => P.coeff (i+1) := by
    conv_lhs => rhs; rw [← ht]
    rfl
  have hz : ∀ i, 10 ≤ i → P.coeff (i+1) = 0 :=
    fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  rw [e,dot_coeff _ _ _ _ hz,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ',hp0,one_mul,Nat.sub_zero,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show n - 1 - i = n - (i+1) by omega]

theorem front {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hd : P.natDegree = 10) (hr : ∀ n, (P*Q).coeff n = 0 ∨ (P*Q).coeff n = 1) :
    Valid (block P) ∧ ∀ m, Stream (block P ++ [1]) m [1] := by
  constructor
  · intro x hx
    have e : block P = (List.range 9).map fun i => P.coeff (i+1) := rfl
    rw [e] at hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨hp _,coeff_le_one hQ hp hq hr _⟩
  · have hq1 := coeff_le_one hP hq hp (by rw [mul_comm]; exact hr)
    have all (m n : ℕ) : Stream (block P ++ [1]) m (hist Q.coeff n) := by
      induction m generalizing n with
      | zero => trivial
      | succ m ih =>
        refine ⟨Q.coeff n,⟨hq n,hq1 n⟩,?_,ih (n+1)⟩
        rw [conv hP hd hp0]
        exact hr n
    intro m
    simpa only [hist,hq0] using all m 1

theorem two_ends {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hd : P.natDegree = 10) (hr : ∀ n, (P*Q).coeff n = 0 ∨ (P*Q).coeff n = 1) :
    Both (block P) := by
  obtain ⟨v,f⟩ := front hP hQ hp hq hp0 hq0 hd hr
  obtain ⟨hPr,hpr0,hdr,hcr⟩ := rev_facts hP hp0
  obtain ⟨hQr,hqr0,_,_⟩ := rev_facts hQ hq0
  have hpr : ∀ n, 0 ≤ P.reverse.coeff n := by intro n; rw [coeff_reverse]; exact hp _
  have hqr : ∀ n, 0 ≤ Q.reverse.coeff n := by intro n; rw [coeff_reverse]; exact hq _
  have hrr : ∀ n, (P.reverse * Q.reverse).coeff n = 0 ∨
      (P.reverse * Q.reverse).coeff n = 1 := by
    intro n; rw [← reverse_mul_of_domain, coeff_reverse]; exact hr _
  have b := (front hPr hQr hpr hqr hpr0 hqr0 (hdr.trans hd) hrr).2
  have e : block P.reverse = (block P).reverse := by
    unfold block
    rw [hcr 1 (by omega),hcr 2 (by omega),hcr 3 (by omega),hcr 4 (by omega),
      hcr 5 (by omega),hcr 6 (by omega),hcr 7 (by omega),hcr 8 (by omega),hcr 9 (by omega),hd]
    rfl
  rw [e] at b
  exact ⟨v,fun m => ⟨f m,b m⟩⟩

/-- Degree ten, with no restriction on the degree of the cofactor. -/
theorem degree_ten_binary_ends {P Q : ℝ[X]}
    (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hd : P.natDegree = 10) (hr : Mathoverflow339137.IsZeroOne (P*Q))
    (h1 : P.coeff 1 = 0 ∨ P.coeff 1 = 1) (h9 : P.coeff 9 = 0 ∨ P.coeff 9 = 1) :
    Mathoverflow339137.IsZeroOne P := by
  have both := two_ends hP hQ hp hq hp0 hq0 hd ((isZeroOne_iff _).mp hr)
  have cut : ∀ x ∈ block P, x = 0 ∨ x = 1 :=
    nine table (P.coeff 1) (P.coeff 2) (P.coeff 3) (P.coeff 4) (P.coeff 5)
      (P.coeff 6) (P.coeff 7) (P.coeff 8) (P.coeff 9) h1 h9 both
  apply (isZeroOne_iff _).mpr
  intro i
  by_cases hi : P.natDegree < i
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt hi)
  by_cases h : i = P.natDegree
  · exact Or.inr (h.symm ▸ hP.coeff_natDegree)
  cases i with
  | zero => exact Or.inr hp0
  | succ i =>
    apply cut
    have e : block P = (List.range 9).map fun i => P.coeff (i+1) := rfl
    rw [e]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩

end Fair10

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro P Q hP hQ hp hq hp0 hq0 hd _ hr _ _ _ _ h1 h9
  exact Fair10.degree_ten_binary_ends hP hQ hp hq hp0 hq0 hd hr h1 h9
