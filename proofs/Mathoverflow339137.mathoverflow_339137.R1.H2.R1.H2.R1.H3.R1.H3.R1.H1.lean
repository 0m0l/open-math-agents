import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1
-- Credit: @minimumnz

/-!
# Binary factors of degree nine

Classify the inner coefficients as zero, one or strictly intermediate.
Test twelve convolution rows at both ends, keeping all compatible tags.
Two mixed patterns admit short direct contradictions. For the others, use
integrality to exclude rational subdivision points, and test the recurrence
on open intervals or rectangles. A positive orthant parametrization clears
denominators. The remaining sign tests use packed integer polynomials with
certified bounds on the degree and the size of each digit.

The degree-eight proof suggested branching with Bernstein sign tests.
Source: https://github.com/lefttosolve2/open-math-agents/blob/b20d255600ec2b865cab6f8555da62e2273cd3d0/proofs/Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H1.lean (via LTS Wiki)
-/
namespace Nine
open Polynomial Finset

def dot : List ℝ → List ℝ → ℝ
  | x::xs,y::ys => x*y + dot xs ys
  | _,_ => 0

def hist (q : ℕ → ℝ) (h : List ℝ) : ℕ → List ℝ
  | 0 => h
  | n+1 => q n :: hist q h n

def Valid (p h : List ℝ) (q : ℕ → ℝ) : Prop :=
  ∀ n, 0 ≤ q n ∧ q n ≤ 1 ∧
    (q n + dot p (hist q h n) = 0 ∨ q n + dot p (hist q h n) = 1)

lemma Valid.next {p h q} (v : Valid p h q) :
    Valid p (q 0 :: h) (fun i => q (i+1)) := by
  have e (n : ℕ) : hist (fun i => q (i+1)) (q 0 :: h) n = hist q h (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [hist,ih]
  intro n
  rw [e]
  exact v (n+1)

def digit (t : ℕ) (x : ℝ) : Prop :=
  match t with
  | 0 => x=0
  | 1 => x=1
  | 2 => 0<x ∧ x<1
  | _ => False

def sumTag (t : ℕ) (x : ℝ) : Prop :=
  match t with
  | 0 => x=0
  | 1 => x=1
  | 2 => 0<x ∧ x<1
  | 3 => 0<x
  | _ => 1<x

def times (a b : ℕ) := if a=0 ∨ b=0 then 0 else if a=1 ∧ b=1 then 1 else 2

def plus (a b : ℕ) :=
  if a=0 then b else if b=0 then a else if a=1 ∨ b=1 ∨ 4≤b then 4 else 3

def tally : List ℕ → List ℕ → ℕ
  | x::xs,y::ys => plus (times x y) (tally xs ys)
  | _,_ => 0

lemma times_ok {a b x y} (h : digit a x) (k : digit b y) :
    digit (times a b) (x*y) := by
  match a,b with
  | 0,_ => simp [times,show x=0 from h,digit]
  | _,0 => simp [times,show y=0 from k,digit]
  | 1,1 => simp [times,show x=1 from h,show y=1 from k,digit]
  | 1,2 => rw [show x=1 from h,one_mul];exact k
  | 2,1 => rw [show y=1 from k,mul_one];exact h
  | 2,2 =>
    change 0<x ∧ x<1 at h
    change 0<y ∧ y<1 at k
    exact And.intro (mul_pos h.1 k.1) (mul_lt_one_of_nonneg_of_lt_one_left h.1.le h.2 k.2.le)
  | 2,(_+3) | 1,(_+3) => exact False.elim k
  | (_+3),_ => exact False.elim h

lemma plus_ok {a b x y} (h : digit a x) (k : sumTag b y) :
    sumTag (plus a b) (x+y) := by
  rcases a with _|_|_|a
  · rw [show x=0 from h,zero_add];exact k
  · rw [show x=1 from h]
    rcases b with _|_|_|_|b <;> simp [sumTag,plus] at k ⊢ <;> linarith
  · change 0<x ∧ x<1 at h
    rcases b with _|_|_|_|b <;> simp [sumTag,plus] at k ⊢ <;> (try constructor) <;> linarith
  · exact False.elim h

lemma tally_ok {a b p h} (ha : List.Forall₂ digit a p) (hb : List.Forall₂ digit b h) :
    sumTag (tally a b) (dot p h) := by
  induction ha generalizing b h with
  | nil => cases hb <;> rfl
  | cons h1 _ ih =>
    cases hb with
    | nil => rfl
    | cons h2 hs => exact plus_ok (times_ok h1 h2) (ih hs)

def possible (p : List ℕ) : ℕ → List ℕ → Bool
  | 0,_ => true
  | n+1,h =>
    match tally p h with
    | 0 => possible p n (0::h) || possible p n (1::h)
    | 1 => possible p n (0::h)
    | 2 => possible p n (2::h)
    | 3 => possible p n (0::h) || possible p n (2::h)
    | _ => false

lemma possible_ok {a p} (ha : List.Forall₂ digit a p) (n : ℕ) {b h q}
    (hb : List.Forall₂ digit b h) (v : Valid p h q) : possible a n b = true := by
  induction n generalizing b h q with
  | zero => rfl
  | succ n ih =>
    have t := tally_ok ha hb
    obtain ⟨l,_,z⟩ := v 0
    rw [hist] at z
    have step (c : ℕ) (hc : digit c (q 0)) := ih (.cons hc hb) v.next
    rw [possible]
    generalize tally a b = r at *
    rcases r with _|_|_|_|r
    · change dot p h=0 at t
      apply Bool.or_eq_true _ _ |>.mpr
      rcases z with z|z
      · exact Or.inl (step 0 (show q 0=0 by linarith))
      · exact Or.inr (step 1 (show q 0=1 by linarith))
    · change dot p h=1 at t
      exact step 0 (show q 0=0 by rcases z with z|z <;> linarith)
    · change 0<dot p h ∧ dot p h<1 at t
      exact step 2 (show 0<q 0 ∧ q 0<1 by rcases z with z|z <;> constructor <;> linarith)
    · change 0<dot p h at t
      apply Bool.or_eq_true _ _ |>.mpr
      rcases l.eq_or_lt with hz|hz
      · exact Or.inl (step 0 hz.symm)
      · exact Or.inr (step 2 (show 0<q 0 ∧ q 0<1 from
          ⟨hz,by rcases z with z|z <;> linarith⟩))
    · change 1<dot p h at t
      rcases z with z|z <;> linarith

end Nine

namespace Nine

def patterns : List (List ℕ) :=
  [[0,2,0,0,0,0,0,0],[0,2,0,2,0,0,0,0],[0,2,2,0,0,0,0,0],
   [0,2,2,2,0,0,0,0],[1,2,0,2,0,0,0,0],
   [1,0,2,0,0,0,0,0],
   [0,0,0,2,0,0,0,0],[0,0,0,2,0,1,0,0],[0,0,1,2,0,0,0,0],
   [0,0,1,2,0,1,0,0],[0,1,0,2,0,0,0,0]]

def sieve (p : List ℕ) : Bool :=
  !(p.contains 2) || !(possible (p ++ [1]) 12 [1]) ||
  !(possible (p.reverse ++ [1]) 12 [1]) || patterns.contains p || patterns.contains p.reverse

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma table : ∀ a : Fin 2, ∀ b c d e f g : Fin 3, ∀ h : Fin 2,
    sieve [a.val,b.val,c.val,d.val,e.val,f.val,g.val,h.val] = true := by
  decide +kernel

end Nine

namespace Nine
open Polynomial

def mark (w n : ℕ) : ℕ :=
  2^w * ((2^(w+1))^n-1) / (2^(w+1)-1)

lemma mark_add (w n : ℕ) :
    mark w (n+1) = 2^(w+1) * mark w n + 2^w := by
  let b := 2^(w+1)
  have hb : 1 < b := one_lt_pow₀ (by decide) (by omega)
  have exactDiv (m : ℕ) : mark w m * (b-1) = 2^w * (b^m-1) := by
    apply Nat.div_mul_cancel
    exact dvd_mul_of_dvd_right (Nat.sub_one_dvd_pow_sub_one b m) _
  apply Nat.eq_of_mul_eq_mul_right (show 0 < b-1 by omega)
  change mark w _ * (b-1) = (b * mark w n + _) * (b-1)
  rw [exactDiv,add_mul,mul_assoc,exactDiv,pow_succ]
  have h : 1 ≤ b^n := Nat.pow_pos (by omega)
  zify [h,hb.le,show 1 ≤ b^n*b by exact Nat.mul_pos h (by omega)]
  ring

def cmp (w n a b : ℕ) : Bool :=
  let r := 2^(w+1)
  let m := mark w n
  b < r^n && a < r^n && b ≤ m+a && ((m+a-b) &&& m) == m

lemma bound0 (p : ℕ[X]) (r : ℕ) : eval r p = r * eval r p.divX + p.coeff 0 := by
  have h := congrArg (eval r) (divX_mul_X_add p)
  simpa [mul_comm] using h.symm

lemma smaller {w n A B : ℕ} (a b : ℕ) (ha : a < 2^w) (hb : b < 2^w)
    (h : cmp w (n+1) (2^(w+1)*A+a) (2^(w+1)*B+b)) :
    b ≤ a ∧ cmp w n A B := by
  simp only [cmp, Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,mark_add] at h ⊢
  obtain ⟨⟨⟨hB,hA⟩,le⟩,hm⟩ := h
  let r := 2^(w+1)
  let z := 2^w+a-b
  have t : 2^w < r := by unfold r;rw [pow_succ];omega
  have hz : z < r := by unfold z r;rw [pow_succ];omega
  have ht : r * B < r * (mark w n + A + 1) := by
    unfold r
    rw [mul_add,mul_one,mul_add]
    rw [pow_succ] at le ⊢
    omega
  have ht' : B ≤ mark w n + A := by
    have := Nat.lt_of_mul_lt_mul_left ht;omega
  have eq : r*mark w n + 2^w + (r*A+a) - (r*B+b) =
      r*(mark w n + A - B) + z := by
    rw [Nat.mul_sub,mul_add]
    have : r * B ≤ r * mark w n + r * A := by simpa [mul_add] using Nat.mul_le_mul_left r ht'
    unfold z
    omega
  rw [eq] at hm
  have bits := fun i => congrArg (fun x : ℕ => x.testBit i) hm
  constructor
  · by_contra! hlt
    have hz' : z<2^w := by unfold z;omega
    have h := bits w
    simp only [r,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ hz,Nat.testBit_two_pow_mul_add _ t,
      if_pos (show w<w+1 by omega),Nat.testBit_lt_two_pow hz',Nat.testBit_two_pow] at h
    simp at h
  refine ⟨⟨⟨?_,?_⟩,ht'⟩,?_⟩
  · rw [pow_succ' _ n] at hB
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ _) hB)
  · rw [pow_succ' _ n] at hA
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ _) hA)
  apply Nat.eq_of_testBit_eq
  intro i
  have h := bits (i+(w+1))
  simp only [r,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ hz,Nat.testBit_two_pow_mul_add _ t,
    if_neg (show ¬i+(w+1)<w+1 by omega),Nat.add_sub_cancel] at h
  rwa [Nat.testBit_and]

lemma packed_order {w n : ℕ} {p q : ℕ[X]}
    (hp : eval 1 p < 2^w) (hq : eval 1 q < 2^w)
    (h : cmp w n (eval (2^(w+1)) p) (eval (2^(w+1)) q)) :
    ∀ i, q.coeff i ≤ p.coeff i := by
  induction n generalizing p q with
  | zero =>
    simp only [cmp,Bool.and_eq_true,decide_eq_true_eq,pow_zero] at h
    have z := h.1.1.1
    intro i
    suffices q.coeff i = 0 by omega
    by_contra nz
    have l : 0 < q.coeff i * (2^(w+1))^i := Nat.mul_pos (Nat.pos_of_ne_zero nz) (by positivity)
    rw [eval_eq_sum,sum_def] at z
    have s := Finset.single_le_sum (f:=fun j => q.coeff j * (2^(w+1))^j)
      (fun j _ => Nat.zero_le _) (mem_support_iff.mpr nz)
    omega
  | succ n ih =>
    rw [bound0] at hp hq
    rw [one_mul] at hp hq
    rw [bound0,bound0 q] at h
    obtain ⟨base,tail⟩ := smaller _ _ (by omega) (by omega) h
    rintro (_|i)
    · exact base
    · simpa only [coeff_divX] using ih (by omega) (by omega) tail i

end Nine

namespace Nine
open Polynomial

structure Base9 where
  w : ℕ
  s : ℕ
  binary : Bool

def Base9.rad (B : Base9) := 2^(B.w+1)

structure Env9 (B : Base9) where
  x : ℝ
  y : ℝ
  hx : 0 < x
  hy : 0 < y
  hs : 1 < B.s

structure Raw where
  num : ℕ
  mass : ℕ
  deriving Inhabited

def rawAdd (a b : Raw) : Raw := ⟨a.num+b.num,a.mass+b.mass⟩
def rawMul (a b : Raw) : Raw := ⟨a.num*b.num,a.mass*b.mass⟩
def rawNat (a : ℕ) : Raw := ⟨a,a⟩
def rawPow (a : Raw) (n : ℕ) : Raw := ⟨a.num^n,a.mass^n⟩

variable {B : Base9} {E : Env9 B}
def wt (E : Env9 B) (i : ℕ) := E.x^(i%B.s)*E.y^(i/B.s)

inductive Form {B : Base9} (E : Env9 B) : ℕ → Raw → ℝ → Prop
  | mono {k i : ℕ} (c : ℕ) (hi : i%B.s ≤ k) :
      Form E k ⟨c*B.rad^i,c⟩ (c*wt E i)
  | plus {k a b u v} : Form E k a u → Form E k b v → Form E k (rawAdd a b) (u+v)

variable {k l : ℕ} {a b : Raw} {u v : ℝ}

lemma Form.spec (f : Form E k a u) :
    ∃ p : ℕ[X], eval B.rad p = a.num ∧ eval 1 p = a.mass ∧
      p.sum (fun i c => c * wt E i) = u := by
  induction f with
  | @mono i c _ =>
    refine ⟨monomial i c,by simp,by simp,?_⟩
    rw [sum_monomial_index _ _ (by simp)]
  | plus _ _ ih ij =>
    obtain ⟨p,hp,mp,vp⟩ := ih
    obtain ⟨q,hq,mq,vq⟩ := ij
    exact ⟨p+q,by simp [rawAdd,hp,hq],by simp [rawAdd,mp,mq],by
      rw [sum_add_index _ _ _ (by simp) (by intros;push_cast;ring),vp,vq]⟩

lemma Form.mul (fa : Form E k a u) (fb : Form E l b v) (h : k+l < B.s) :
    Form E (k+l) (rawMul a b) (u*v) := by
  induction fa with
  | @mono i c hi =>
    induction fb with
    | @mono j d hj =>
      have r := Nat.add_mod_of_add_mod_lt (show i%B.s+j%B.s < B.s by omega)
      have t : (i+j)/B.s = i/B.s + j/B.s := by
        apply Nat.eq_of_mul_eq_mul_left (show 0<B.s by omega)
        rw [mul_add]
        have := Nat.mod_add_div i B.s
        have := Nat.mod_add_div j B.s
        have := Nat.mod_add_div (i+j) B.s
        omega
      have e : wt E (i+j) = wt E i * wt E j := by
        unfold wt;rw [r,t,pow_add,pow_add];ring
      have inst := Form.mono (E:=E) (i:=i+j) (k:=k+l) (c*d) (by omega)
      rw [e,Nat.cast_mul,show (c:ℝ)*d*(wt E i*wt E j) = c*wt E i*(d*wt E j) by ring,
        pow_add,show c*d*(B.rad^i*B.rad^j) = c*B.rad^i*(d*B.rad^j) by ring] at inst
      exact inst
    | plus _ _ ih ij =>
      rw [mul_add]
      simp only [rawMul,rawAdd,mul_add]
      exact Form.plus ih ij
  | plus _ _ ih ij =>
    rw [add_mul]
    simp only [rawMul,rawAdd,add_mul]
    exact Form.plus ih ij

lemma Form.const (E : Env9 B) (k c : ℕ) : Form E k (rawNat c) (c:ℝ) := by
  simpa [wt,rawNat] using Form.mono (E:=E) (k:=k) (i:=0) c (by simp)

lemma Form.power (fa : Form E 1 a u) (h : k < B.s) : Form E k (rawPow a k) (u^k) := by
  induction k with
  | zero => simpa [rawPow,rawNat] using Form.const E 0 1
  | succ k ih =>
    simpa [rawMul,rawPow,pow_succ] using (ih (by omega)).mul fa h

lemma Form.strict (fa : Form E k a u) (fb : Form E k b v)
    (ha : a.mass < 2^B.w) (hb : b.mass < 2^B.w) (ne : a.num ≠ b.num)
    {n : ℕ} (ok : cmp B.w n a.num b.num) : v < u := by
  obtain ⟨p,hp,mp,vp⟩ := fa.spec
  obtain ⟨q,hq,mq,vq⟩ := fb.spec
  rw [← hp,← hq] at ok ne
  have le := packed_order (p:=p) (q:=q) (mp.trans_lt ha) (mq.trans_lt hb) ok
  have lt : ∃ i, q.coeff i < p.coeff i := by
    by_contra! no
    exact ne (congrArg (eval B.rad) (Polynomial.ext fun i => (no i).antisymm (le i)))
  have pos (i : ℕ) : 0 < wt E i := mul_pos (pow_pos E.hx _) (pow_pos E.hy _)
  rw [←vp,←vq,sum_def,sum_def]
  have sub : q.support ⊆ p.support := by
    intro i hi
    have := mem_support_iff.mp hi
    exact mem_support_iff.mpr (by have := le i;omega)
  rw [Finset.sum_subset sub (by
    intro i _ h
    rw [notMem_support_iff.mp h];simp)]
  apply Finset.sum_lt_sum
  · exact fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast le i) (pos i).le
  obtain ⟨i,hi⟩ := lt
  exact ⟨i,mem_support_iff.mpr (by omega),mul_lt_mul_of_pos_right (by exact_mod_cast hi) (pos i)⟩

end Nine

namespace Nine
structure Frame where
  base : Base9
  den : Raw
  fst : Raw
  snd : Raw

structure At9 (F : Frame) (x y : ℝ) where
  env : Env9 F.base
  d : ℝ
  hd : 0 < d
  hx : 0 < x
  hy : 0 < y
  den : Form env 1 F.den d
  fst : Form env 1 F.fst (x*d)
  snd : Form env 1 F.snd (y*d)

structure Pack where
  lev : ℕ
  up : Raw
  dn : Raw
  deriving Inhabited

def num9 (n : ℕ) : Pack := ⟨0,rawNat n,rawNat 0⟩
def Pack.neg (a : Pack) : Pack := ⟨a.lev,a.dn,a.up⟩
def Pack.byRaw (a : Pack) (r : Raw) (k : ℕ) : Pack :=
  ⟨a.lev+k,rawMul a.up r,rawMul a.dn r⟩
def Pack.pad (a : Pack) (F : Frame) (k : ℕ) : Pack :=
  a.byRaw (rawPow F.den k) k
def Pack.add (a b : Pack) (F : Frame) : Pack :=
  let n := max a.lev b.lev
  let s := a.pad F (n-a.lev)
  let t := b.pad F (n-b.lev)
  ⟨n,rawAdd s.up t.up,rawAdd s.dn t.dn⟩

def Pack.positive (a : Pack) (B : Base9) : Bool :=
  let n := (a.lev+1)*(if B.binary then B.s else 1)
  a.up.num != a.dn.num && a.lev < B.s && a.up.mass < 2^B.w && a.dn.mass < 2^B.w &&
    cmp B.w n a.up.num a.dn.num

variable {F : Frame} {x y : ℝ} {A : At9 F x y}
def Rep (A : At9 F x y) (a : Pack) (u : ℝ) : Prop :=
  a.lev < F.base.s → ∃ p q, Form A.env a.lev a.up p ∧
    Form A.env a.lev a.dn q ∧ p-q=u*A.d^a.lev

variable {a b : Pack} {u v : ℝ}

lemma rep_num (A : At9 F x y) (n : ℕ) : Rep A (num9 n) n := by
  intro _
  exact ⟨n,0,Form.const A.env 0 n,by simpa [num9] using Form.const A.env 0 0,by simp [num9]⟩

lemma Rep.neg (h : Rep A a u) : Rep A a.neg (-u) := by
  intro hk
  obtain ⟨p,q,hp,hq,e⟩ := h hk
  exact ⟨q,p,hq,hp,by change q-p= -u*A.d^a.lev;rw [neg_mul,←e];ring⟩

lemma Rep.byRaw (h : Rep A a u) {c : Raw} {k : ℕ}
    (hv : k < F.base.s → Form A.env k c (v*A.d^k)) :
    Rep A (a.byRaw c k) (u*v) := by
  intro hk
  change a.lev+k < F.base.s at hk
  obtain ⟨p,q,hp,hq,e⟩ := h (by omega)
  have hc := hv (by omega)
  exact ⟨_,_,hp.mul hc hk,hq.mul hc hk,by
    simp only [Pack.byRaw,pow_add];rw [← sub_mul,e];ring⟩

lemma Rep.pad (h : Rep A a u) (k : ℕ) : Rep A (a.pad F k) u := by
  simpa only [mul_one,Pack.pad] using h.byRaw (c:=rawPow F.den k) (v:=1) (k:=k)
    (fun h1 => by rw [one_mul];exact A.den.power h1)

lemma Rep.add (h : Rep A a u) (g : Rep A b v) : Rep A (a.add b F) (u+v) := by
  intro hk
  let n := max a.lev b.lev
  change n < F.base.s at hk
  have ea : (a.pad F (n-a.lev)).lev = n := by simp only [Pack.pad,Pack.byRaw,n];omega
  have eb : (b.pad F (n-b.lev)).lev = n := by simp only [Pack.pad,Pack.byRaw,n];omega
  obtain ⟨p,q,hp,hq,e⟩ := h.pad (n-a.lev) (ea.trans_lt hk)
  obtain ⟨r,s,hr,hs,f⟩ := g.pad (n-b.lev) (eb.trans_lt hk)
  rw [ea] at hp hq e
  rw [eb] at hr hs f
  exact ⟨_,_,hp.plus hr,hq.plus hs,by
    change p+r-(q+s)=(u+v)*A.d^n
    rw [add_mul,← e,← f];ring⟩

lemma Rep.pos (h : Rep A a u) (test : a.positive F.base = true) : 0 < u := by
  simp only [Pack.positive,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨ne,kl⟩,hl⟩,hr⟩,ok⟩ := test
  obtain ⟨p,q,hp,hq,e⟩ := h kl
  have z := sub_pos.mpr (hp.strict hq hl hr ne ok)
  rw [e] at z
  exact pos_of_mul_pos_left z (pow_pos A.hd _).le

end Nine

namespace Nine

def coeff9 (x y : ℝ) (t : ℕ) : ℝ :=
  if t=0 then 0 else if t=1 then 1 else if t=2 then x else y

def mul9 (F : Frame) (t : ℕ) (a : Pack) : Pack :=
  if t=1 then a else if t=2 then a.byRaw F.fst 1 else a.byRaw F.snd 1

def gather (F : Frame) : List ℕ → List Pack → Pack
  | t::ts,a::as =>
    if t=0 then gather F ts as else (mul9 F t a).add (gather F ts as) F
  | _,_ => num9 0

def found (B : Base9) : List ℕ → List Pack → Bool
  | t::ts,a::as => (t != 0 && a.positive B) || found B ts as
  | _,_ => false

def search9 (F : Frame) (p : List ℕ) : ℕ → List Pack → Bool
  | 0,_ => false
  | n+1,h =>
    let s := gather F p h
    let r := (num9 1).add s.neg F
    r.neg.positive F.base ||
      ((found F.base p h || s.positive F.base || search9 F p n (num9 0 :: h)) &&
      search9 F p n (r :: h))

variable {F : Frame} {x y : ℝ} {A : At9 F x y}

lemma coeffpos9 (A : At9 F x y) {t : ℕ} (ht : t ≠ 0) : 0 < coeff9 x y t := by
  unfold coeff9
  split_ifs <;> first | contradiction | exact A.hx | exact A.hy | norm_num

lemma Rep.mul9_ok {a : Pack} {u : ℝ} (h : Rep A a u) (t : ℕ) (ht : t ≠ 0) :
    Rep A (mul9 F t a) (coeff9 x y t * u) := by
  simp only [coeff9,mul9,if_neg ht]
  split
  · simpa
  rw [mul_comm]
  split
  · exact h.byRaw (fun _ => by rw [pow_one];exact A.fst)
  · exact h.byRaw (fun _ => by rw [pow_one];exact A.snd)

lemma gather_ok (p : List ℕ) {a : List Pack} {h : List ℝ}
    (ha : List.Forall₂ (Rep A) a h) :
    Rep A (gather F p a) (dot (p.map (coeff9 x y)) h) := by
  induction ha generalizing p with
  | nil => cases p <;> exact_mod_cast rep_num A 0
  | cons hx _ ih =>
    cases p with
    | nil => exact_mod_cast rep_num A 0
    | cons t ts =>
      rw [List.map_cons,dot,gather]
      split
      · subst t;simp [coeff9];exact ih ts
      · exact (hx.mul9_ok t (by assumption)).add (ih ts)

lemma dot_sign (p : List ℕ) {a : List Pack} {h : List ℝ}
    (ha : List.Forall₂ (Rep A) a h) (hh : ∀ z ∈ h, 0 ≤ z) :
    0 ≤ dot (p.map (coeff9 x y)) h ∧
    (found F.base p a → 0 < dot (p.map (coeff9 x y)) h) := by
  induction ha generalizing p with
  | nil => cases p <;> simp [dot,found]
  | @cons b u bs us hu _ ih =>
    cases p with
    | nil => simp [dot,found]
    | cons t ts =>
      obtain ⟨lo,hi⟩ := ih ts (fun z hz => hh z (List.mem_cons_of_mem _ hz))
      have nn : 0 ≤ coeff9 x y t := by
        by_cases h : t=0
        · simp [h,coeff9]
        exact (coeffpos9 A h).le
      have l := mul_nonneg nn (hh u (by simp))
      simp only [List.map_cons,dot,found,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne]
      refine ⟨add_nonneg l lo,?_⟩
      rintro (⟨ne,hb⟩|hs)
      · exact add_pos_of_pos_of_nonneg (mul_pos (coeffpos9 A ne) (hu.pos hb)) lo
      · exact add_pos_of_nonneg_of_pos l (hi hs)

lemma search9_sound (p : List ℕ) {a : List Pack} {h : List ℝ} {n : ℕ}
    (ha : List.Forall₂ (Rep A) a h) (hh : ∀ z ∈ h, 0 ≤ z)
    (test : search9 F p n a = true) {q} (v : Valid (p.map (coeff9 x y)) h q) : False := by
  induction n generalizing h a q with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨lo,hi,e⟩ := v 0
    rw [hist] at e
    have step {b : Pack} (hb : Rep A b (q 0)) (t : search9 F p n (b::a) = true) :=
      ih (.cons hb ha) (by simpa using And.intro lo hh) t v.next
    have s := gather_ok p ha
    have r := (rep_num A 1).add s.neg
    rw [Nat.cast_one] at r
    simp only [search9,Bool.or_eq_true,Bool.and_eq_true] at test
    rcases test with bad|⟨b,c⟩
    · have := r.neg.pos bad
      rcases e with z|z <;> linarith
    rcases e with z|z
    · obtain ⟨nonneg,pos⟩ := dot_sign p ha hh
      rcases b with (hf|hs)|t
      · have := pos hf;linarith
      · have := s.pos hs;linarith
      · exact step (by rw [show q 0=0 by linarith];simpa using rep_num A 0) t
    · exact step (by rw [show q 0=1 + -dot (p.map (coeff9 x y)) h by linarith];exact r) c

lemma search9_start (A : At9 F x y) (p : List ℕ) {n : ℕ}
    (t : search9 F p n [num9 1] = true) {q}
    (v : Valid (p.map (coeff9 x y)) [1] q) : False :=
  search9_sound (A:=A) p (.cons (by simpa using rep_num A 1) .nil) (by simp) t v

end Nine

namespace Nine

def line (r a b : ℕ) : Raw := ⟨a+b*r,a+b⟩
def uni (w a b d : ℕ) : Frame :=
  let B : Base9 := ⟨w,512,false⟩
  ⟨B,line B.rad d d,line B.rad a b,line B.rad a b⟩

def rect (w s a b c d e : ℕ) : Frame :=
  let B : Base9 := ⟨w,s,true⟩
  let r := B.rad
  let t := r^s
  ⟨B,rawMul (line r e e) (line t 1 1),
    rawMul (line r a b) (line t 1 1),rawMul (line r 1 1) (line t c d)⟩

end Nine

namespace Nine

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert0 : search9 (uni 115 0 1 8) [0,0,0,0,0,0,2,0,1] 160 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert1 : search9 (uni 184 8 9 64) [0,0,0,0,0,0,2,0,1] 160 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert2 : search9 (uni 835 9 10 64) [0,2,0,0,0,0,0,0,1] 222 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert3 : search9 (uni 702 10 11 64) [0,2,0,0,0,0,0,0,1] 186 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert4 : search9 (uni 724 11 12 64) [0,2,0,0,0,0,0,0,1] 193 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert5 : search9 (uni 590 12 13 64) [0,2,0,0,0,0,0,0,1] 157 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert6 : search9 (uni 523 13 14 64) [0,2,0,0,0,0,0,0,1] 139 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert7 : search9 (uni 434 14 15 64) [0,2,0,0,0,0,0,0,1] 114 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert8 : search9 (uni 390 15 16 64) [0,2,0,0,0,0,0,0,1] 103 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert9 : search9 (uni 194 2 3 8) [0,2,0,0,0,0,0,0,1] 85 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert10 : search9 (uni 114 3 4 8) [0,2,0,0,0,0,0,0,1] 49 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert11 : search9 (uni 93 0 1 8) [0,0,0,0,2,0,0,0,1] 91 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert12 : search9 (uni 123 2 3 16) [0,0,0,0,2,0,0,0,1] 104 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert13 : search9 (uni 163 3 4 16) [0,0,0,0,2,0,0,0,1] 136 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert14 : search9 (uni 242 8 9 32) [0,0,0,2,0,0,0,0,1] 143 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert15 : search9 (uni 183 9 10 32) [0,0,0,2,0,0,0,0,1] 107 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert16 : search9 (uni 156 10 11 32) [0,0,0,2,0,0,0,0,1] 89 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert17 : search9 (uni 149 11 12 32) [0,0,0,2,0,0,0,0,1] 84 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert18 : search9 (uni 105 6 7 16) [0,0,0,2,0,0,0,0,1] 71 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert19 : search9 (uni 82 7 8 16) [0,0,0,2,0,0,0,0,1] 53 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert20 : search9 (uni 20 1 2 2) [0,2,0,0,0,0,0,0,1] 13 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert21 : search9 (uni 16 1 2 2) [0,0,0,2,0,0,0,0,1] 17 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert22 : search9 (rect 58 12 0 1 0 1 4) [0,0,0,0,3,0,2,0,1] 50 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert23 : search9 (rect 69 12 0 1 2 3 8) [0,0,0,0,3,0,2,0,1] 50 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert24 : search9 (rect 69 12 0 1 3 4 8) [0,0,0,0,3,0,2,0,1] 50 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert25 : search9 (rect 45 8 1 2 2 3 8) [0,0,0,0,3,0,2,0,1] 32 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert26 : search9 (rect 52 8 2 3 6 7 16) [0,0,0,0,3,0,2,0,1] 32 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert27 : search9 (rect 80 12 2 3 7 8 16) [0,0,0,0,3,0,2,0,1] 50 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert28 : search9 (rect 52 8 3 4 6 7 16) [0,0,0,0,3,0,2,0,1] 32 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert29 : search9 (rect 125 19 3 4 7 8 16) [0,2,0,3,0,0,0,0,1] 35 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert30 : search9 (rect 38 8 1 2 0 1 4) [0,0,0,0,3,0,2,0,1] 32 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert31 : search9 (rect 45 8 2 3 2 3 8) [0,0,0,0,3,0,2,0,1] 32 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert32 : search9 (rect 153 27 2 3 3 4 8) [0,2,0,3,0,0,0,0,1] 51 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert33 : search9 (rect 27 5 3 4 2 3 8) [0,0,0,0,3,0,2,0,1] 19 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert34 : search9 (rect 27 5 3 4 3 4 8) [0,0,0,0,3,0,2,0,1] 19 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert35 : search9 (rect 19 5 0 1 1 2 2) [0,0,0,0,3,0,2,0,1] 19 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert36 : search9 (rect 23 5 2 3 0 1 4) [0,0,0,0,3,0,2,0,1] 19 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert37 : search9 (rect 23 5 2 3 1 2 4) [0,0,0,0,3,0,2,0,1] 19 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert38 : search9 (rect 23 5 3 4 0 1 4) [0,0,0,0,3,0,2,0,1] 19 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert39 : search9 (rect 23 5 3 4 1 2 4) [0,0,0,0,3,0,2,0,1] 19 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert40 : search9 (rect 19 5 1 2 1 2 2) [0,0,0,0,3,0,2,0,1] 19 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert41 : search9 (rect 22 6 0 1 0 1 2) [0,2,3,0,0,0,0,0,1] 9 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert42 : search9 (rect 22 6 0 1 1 2 2) [0,2,3,0,0,0,0,0,1] 9 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert43 : search9 (rect 27 6 2 3 0 1 4) [0,2,3,0,0,0,0,0,1] 9 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert44 : search9 (rect 27 6 2 3 1 2 4) [0,2,3,0,0,0,0,0,1] 9 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert45 : search9 (rect 27 6 2 3 2 3 4) [0,2,3,0,0,0,0,0,1] 9 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert46 : search9 (rect 27 6 2 3 3 4 4) [0,2,3,0,0,0,0,0,1] 9 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert47 : search9 (rect 31 7 3 4 0 1 4) [0,2,3,0,0,0,0,0,1] 10 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert48 : search9 (rect 37 8 3 4 1 2 4) [0,2,3,0,0,0,0,0,1] 13 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert49 : search9 (rect 37 8 3 4 2 3 4) [0,2,3,0,0,0,0,0,1] 13 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert50 : search9 (rect 22 5 3 4 3 4 4) [0,2,3,0,0,0,0,0,1] 7 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert51 : search9 (uni 17 0 1 4) [1,0,2,0,0,0,0,0,1] 8 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert52 : search9 (uni 31 1 2 4) [0,0,0,0,0,2,0,1,1] 37 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert53 : search9 (uni 16 1 2 2) [1,0,2,0,0,0,0,0,1] 9 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert54 : search9 (uni 13 0 1 2) [0,0,1,0,2,0,0,0,1] 14 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert55 : search9 (uni 13 1 2 2) [0,0,1,0,2,0,0,0,1] 13 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert56 : search9 (uni 15 0 1 2) [0,0,1,2,0,0,0,0,1] 13 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert57 : search9 (uni 13 1 2 2) [0,0,1,2,0,0,0,0,1] 11 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert58 : search9 (uni 36 0 1 4) [0,0,1,0,2,1,0,0,1] 32 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert59 : search9 (uni 34 1 2 4) [0,0,1,2,0,1,0,0,1] 25 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert60 : search9 (uni 13 1 2 2) [0,0,1,2,0,1,0,0,1] 11 [num9 1] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cert61 : search9 (uni 11 0 1 1) [0,0,0,0,2,0,1,0,1] 19 [num9 1] = true := by decide +kernel

end Nine

namespace Nine

def InBox (x : ℝ) (a b d : ℕ) : Prop := (a:ℝ) < x*d ∧ x*d < b

lemma parametrise {x : ℝ} {a b d : ℕ} (h : InBox x a b d) :
    ∃ t : ℝ, 0<t ∧ a + b*t = x*(d+d*t) := by
  obtain ⟨l,r⟩ := h
  refine ⟨(x*d-a)/(b-x*d),div_pos (by linarith) (by linarith),?_⟩
  have pos : 0<(b:ℝ)-x*d := by linarith
  field_simp
  ring

lemma line_x {B : Base9} (E : Env9 B) (a b : ℕ) :
    Form E 1 (line B.rad a b) (a+b*E.x) := by
  have h := E.hs
  have f := Form.mono (E:=E) (k:=1) (i:=1) b (by rw [Nat.mod_eq_of_lt h])
  simpa [rawAdd,line,rawNat,wt,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h] using
    (Form.const E 1 a).plus f

lemma line_y {B : Base9} (E : Env9 B) (a b : ℕ) :
    Form E 0 (line (B.rad^B.s) a b) (a+b*E.y) := by
  have h := show 0<B.s by have := E.hs;omega
  have f := Form.mono (E:=E) (k:=0) (i:=B.s) b (by simp)
  simpa [rawAdd,line,rawNat,wt,Nat.div_self h] using (Form.const E 0 a).plus f

lemma inside_uni {w a b d : ℕ} {x : ℝ} (hx : 0<x) (hd : 0<d)
    (h : InBox x a b d) : Nonempty (At9 (uni w a b d) x x) := by
  obtain ⟨u,hu,ex⟩ := parametrise h
  let e : Env9 (uni w a b d).base := ⟨u,1,hu,by norm_num,by change 1<512;decide⟩
  have h1 : Form e 1 (uni w a b d).fst (x*(d+d*u)) := by rw [←ex];exact line_x e a b
  exact ⟨⟨e,d+d*u,by positivity,hx,hx,line_x e d d,h1,h1⟩⟩

lemma inside_rect {w s a b c d e : ℕ} {x y : ℝ} (hx : 0<x) (hy : 0<y)
    (hs : 1<s) (he : 0<e) (h : InBox x a b e) (g : InBox y c d e) :
    Nonempty (At9 (rect w s a b c d e) x y) := by
  obtain ⟨u,hu,ex⟩ := parametrise h
  obtain ⟨v,hv,ey⟩ := parametrise g
  let env : Env9 (rect w s a b c d e).base := ⟨u,v,hu,hv,hs⟩
  have yz : y*(e+e*v) = c+d*v := ey.symm
  have xz : x*(e+e*u) = a+b*u := ex.symm
  refine ⟨⟨env,(e+e*u)*(1+v),by positivity,hx,hy,?_,?_,?_⟩⟩
  · have m := (line_x env e e).mul (line_y env 1 1) hs
    simp only [Nat.cast_one,one_mul] at m
    exact m
  · rw [←mul_assoc,xz]
    have m := (line_x env a b).mul (line_y env 1 1) hs
    simp only [Nat.cast_one,one_mul] at m
    exact m
  · rw [←mul_assoc,show y*((e:ℝ)+e*u)*(1+v) = (1+u)*(c+d*v) by rw [←yz];ring]
    have m := (line_x env 1 1).mul (line_y env c d) hs
    simp only [Nat.cast_one,one_mul] at m
    exact m

end Nine

namespace Nine

def Has (p : List ℝ) : Prop := ∃ q, Valid (p ++ [1]) [1] q

lemma bad3 {a b c : ℝ} (ha : 0<a ∧ a<1) (hb : 0<b ∧ b<1) (hc : 0<c ∧ c<1) :
    ¬ Has [0,a,b,c,0,0,0,0] := by
  rintro ⟨q,v⟩
  have nn (n : ℕ) := (v n).1
  have bit (n : ℕ) := (v n).2.2
  have r9 := bit 8
  have r1 := bit 0
  have r2 := bit 1
  have r3 := bit 2
  have r4 := bit 3
  have r5 := bit 4
  simp [dot,hist] at r1 r2 r3 r4 r5 r9
  have q5 : q 4 = 0 := by
    have l := mul_nonneg ha.1.le (nn 6)
    have m := mul_nonneg hb.1.le (nn 5)
    have z : c*q 4 ≤ 0 := by rcases r9 with h|h <;> linarith only [h,nn 8,l,m]
    exact le_antisymm (le_of_mul_le_mul_left (by simpa using z : c*q 4 ≤ c*0) hc.1) (nn 4)
  have q2 : q 1 = 1-a := by rcases r2 with h|h <;> linarith [nn 1]
  rcases r1 with one|one
  · rw [one] at r3 r5
    have q3 : q 2 = 1-b := by rcases r3 with h|h <;> linarith [nn 2]
    rw [q2,q3,q5] at r5
    rcases r5 with h|h <;>
      nlinarith only [h,mul_pos ha.1 (sub_pos.mpr hb.2),mul_pos hb.1 (sub_pos.mpr ha.2),
        mul_pos ha.1 hb.1,mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)]
  · rw [one] at r3 r4 r5
    have q3 : q 2 = 1-b-a := by rcases r3 with h|h <;> linarith [nn 2]
    have z : 0 ≤ 1-b-a := q3 ▸ nn 2
    rw [q2,q3,q5] at r5
    rw [q2] at r4
    rcases r5 with h|h
    · nlinarith only [h,hc.1,mul_nonneg ha.1.le z,mul_pos hb.1 (sub_pos.mpr ha.2)]
    · rcases r4 with h'|h' <;> nlinarith only [h,h',nn 3,mul_pos ha.1 hb.1]

lemma bad1 {a c : ℝ} (ha : 0<a ∧ a<1) (hc : 0<c ∧ c<1) :
    ¬ Has [1,a,0,c,0,0,0,0] := by
  rintro ⟨q,v⟩
  have nn (n : ℕ) := (v n).1
  have bit (n : ℕ) := (v n).2.2
  have r9 := bit 8
  have r1 := bit 0
  have r2 := bit 1
  have r3 := bit 2
  have r4 := bit 3
  have r5 := bit 4
  simp [dot,hist] at r1 r2 r3 r4 r5 r9
  have q5 : q 4 = 0 := by
    have l := mul_nonneg ha.1.le (nn 6)
    have z : c*q 4 ≤ 0 := by rcases r9 with h|h <;> linarith only [h,nn 8,l,nn 7]
    exact le_antisymm (le_of_mul_le_mul_left (by simpa using z : c*q 4 ≤ c*0) hc.1) (nn 4)
  have q1 : q 0 = 0 := by rcases r1 with h|h <;> linarith [nn 0]
  rw [q1] at r2 r3 r5
  have q2 : q 1 = 1-a := by rcases r2 with h|h <;> linarith [nn 1]
  rw [q2] at r3 r4
  have q3 : q 2 = a := by rcases r3 with h|h <;> linarith [nn 2]
  rw [q3] at r4
  rw [q3,q5] at r5
  rcases r5 with h|h
  · nlinarith only [h,nn 3,mul_pos ha.1 ha.1]
  · rcases r4 with h'|h' <;> nlinarith only [h,h',hc.1,mul_pos ha.1 (sub_pos.mpr ha.2)]

end Nine

namespace Nine
open Polynomial

lemma integral_p {P Q : ℝ[X]} (hp : P.Monic) (hq : Q.Monic)
    (bits : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) (i : ℕ) :
    IsIntegral ℤ (P.coeff i) := by
  let p : ℤ[X] := ∑ j ∈ (P*Q).support, monomial j 1
  have e : p.map (algebraMap ℤ ℝ) = P*Q := by
    unfold p
    rw [Polynomial.map_sum]
    refine Eq.trans ?_ (sum_monomial_eq (P*Q))
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_monomial,map_one,(bits j).resolve_left (mem_support_iff.mp hj)]
  have mp := monic_of_injective (Int.cast_injective (α:=ℝ) :
    Function.Injective (algebraMap ℤ ℝ)) (p:=p) (by rw [e];exact hp.mul hq)
  exact isIntegral_coeff_of_dvd p P mp hp (by rw [e];exact dvd_mul_right _ _) i

def Frac9 (x : ℝ) : Prop := 0<x ∧ x<1 ∧ IsIntegral ℤ x

lemma Frac9.cut {x : ℝ} (hx : Frac9 x) (a d : ℕ) (hd : 0<d) :
    x*(d:ℝ) < a ∨ (a:ℝ) < x*d := by
  apply lt_or_gt_of_ne
  intro eq
  let r := (a:ℚ)/d
  have he : algebraMap ℚ ℝ r = x := by
    simp only [r,map_div₀,map_natCast]
    exact (div_eq_iff (by positivity)).mpr eq.symm
  have h : IsIntegral ℤ r :=
    (isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective).mp (by rw [he];exact hx.2.2)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hz] at he
  have e : (z:ℝ)=x := by simpa using he
  have h1 : (0:ℤ)<z := by exact_mod_cast e.symm ▸ hx.1
  have h2 : z<(1:ℤ) := by exact_mod_cast e.symm ▸ hx.2.1
  omega

end Nine

namespace Nine

set_option maxHeartbeats 5000000 in
lemma excl0 {x : ℝ} (hx : Frac9 x)
    (hf : Has [0,x,0,0,0,0,0,0]) (hr : Has [0,x,0,0,0,0,0,0].reverse) : False := by
  obtain ⟨q,front⟩ := hf
  obtain ⟨r,back⟩ := hr
  have x2 := hx.cut 13 64 (by decide)
  norm_num only [Nat.cast_ofNat] at x2
  rcases x2 with x2|x2
  · have x4 := hx.cut 5 32 (by decide)
    norm_num only [Nat.cast_ofNat] at x4
    rcases x4 with x4|x4
    · have x6 := hx.cut 1 8 (by decide)
      norm_num only [Nat.cast_ofNat] at x6
      rcases x6 with x6|x6
      · obtain ⟨A⟩ := inside_uni (w:=115) (a:=0) (b:=1) (d:=8) hx.1 (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6])
        exact search9_start A [0,0,0,0,0,0,2,0,1] cert0 back
      · have x8 := hx.cut 9 64 (by decide)
        norm_num only [Nat.cast_ofNat] at x8
        rcases x8 with x8|x8
        · obtain ⟨A⟩ := inside_uni (w:=184) (a:=8) (b:=9) (d:=64) hx.1 (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6, x8])
          exact search9_start A [0,0,0,0,0,0,2,0,1] cert1 back
        · obtain ⟨A⟩ := inside_uni (w:=835) (a:=9) (b:=10) (d:=64) hx.1 (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6, x8])
          exact search9_start A [0,2,0,0,0,0,0,0,1] cert2 front
    · have x6 := hx.cut 11 64 (by decide)
      norm_num only [Nat.cast_ofNat] at x6
      rcases x6 with x6|x6
      · obtain ⟨A⟩ := inside_uni (w:=702) (a:=10) (b:=11) (d:=64) hx.1 (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6])
        exact search9_start A [0,2,0,0,0,0,0,0,1] cert3 front
      · have x8 := hx.cut 3 16 (by decide)
        norm_num only [Nat.cast_ofNat] at x8
        rcases x8 with x8|x8
        · obtain ⟨A⟩ := inside_uni (w:=724) (a:=11) (b:=12) (d:=64) hx.1 (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6, x8])
          exact search9_start A [0,2,0,0,0,0,0,0,1] cert4 front
        · obtain ⟨A⟩ := inside_uni (w:=590) (a:=12) (b:=13) (d:=64) hx.1 (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6, x8])
          exact search9_start A [0,2,0,0,0,0,0,0,1] cert5 front
  · have x4 := hx.cut 1 4 (by decide)
    norm_num only [Nat.cast_ofNat] at x4
    rcases x4 with x4|x4
    · have x6 := hx.cut 7 32 (by decide)
      norm_num only [Nat.cast_ofNat] at x6
      rcases x6 with x6|x6
      · obtain ⟨A⟩ := inside_uni (w:=523) (a:=13) (b:=14) (d:=64) hx.1 (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6])
        exact search9_start A [0,2,0,0,0,0,0,0,1] cert6 front
      · have x8 := hx.cut 15 64 (by decide)
        norm_num only [Nat.cast_ofNat] at x8
        rcases x8 with x8|x8
        · obtain ⟨A⟩ := inside_uni (w:=434) (a:=14) (b:=15) (d:=64) hx.1 (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6, x8])
          exact search9_start A [0,2,0,0,0,0,0,0,1] cert7 front
        · obtain ⟨A⟩ := inside_uni (w:=390) (a:=15) (b:=16) (d:=64) hx.1 (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6, x8])
          exact search9_start A [0,2,0,0,0,0,0,0,1] cert8 front
    · have x6 := hx.cut 3 8 (by decide)
      norm_num only [Nat.cast_ofNat] at x6
      rcases x6 with x6|x6
      · obtain ⟨A⟩ := inside_uni (w:=194) (a:=2) (b:=3) (d:=8) hx.1 (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6])
        exact search9_start A [0,2,0,0,0,0,0,0,1] cert9 front
      · have x8 := hx.cut 1 2 (by decide)
        norm_num only [Nat.cast_ofNat] at x8
        rcases x8 with x8|x8
        · obtain ⟨A⟩ := inside_uni (w:=114) (a:=3) (b:=4) (d:=8) hx.1 (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6, x8])
          exact search9_start A [0,2,0,0,0,0,0,0,1] cert10 front
        · obtain ⟨A⟩ := inside_uni (w:=20) (a:=1) (b:=2) (d:=2) hx.1 (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6, x8])
          exact search9_start A [0,2,0,0,0,0,0,0,1] cert20 front

set_option maxHeartbeats 5000000 in
lemma excl1 {x y : ℝ} (hx : Frac9 x) (hy : Frac9 y)
    (hf : Has [0,x,0,y,0,0,0,0]) (hr : Has [0,x,0,y,0,0,0,0].reverse) : False := by
  obtain ⟨q,front⟩ := hf
  obtain ⟨r,back⟩ := hr
  have x2 := hx.cut 1 2 (by decide)
  norm_num only [Nat.cast_ofNat] at x2
  rcases x2 with x2|x2
  · have y4 := hy.cut 3 8 (by decide)
    norm_num only [Nat.cast_ofNat] at y4
    rcases y4 with y4|y4
    · have x6 := hx.cut 1 4 (by decide)
      norm_num only [Nat.cast_ofNat] at x6
      rcases x6 with x6|x6
      · have y8 := hy.cut 1 4 (by decide)
        norm_num only [Nat.cast_ofNat] at y8
        rcases y8 with y8|y8
        · obtain ⟨A⟩ := inside_rect (w:=58) (s:=12) (a:=0) (b:=1) (c:=0) (d:=1) (e:=4) hx.1 hy.1 (by decide) (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x6])
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y8])
          exact search9_start A [0,0,0,0,3,0,2,0,1] cert22 back
        · have x10 := hx.cut 1 8 (by decide)
          norm_num only [Nat.cast_ofNat] at x10
          rcases x10 with x10|x10
          · obtain ⟨A⟩ := inside_rect (w:=69) (s:=12) (a:=0) (b:=1) (c:=2) (d:=3) (e:=8) hx.1 hy.1 (by decide) (by decide)
              (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x6, x10])
              (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y8])
            exact search9_start A [0,0,0,0,3,0,2,0,1] cert23 back
          · obtain ⟨A⟩ := inside_rect (w:=45) (s:=8) (a:=1) (b:=2) (c:=2) (d:=3) (e:=8) hx.1 hy.1 (by decide) (by decide)
              (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x6, x10])
              (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y8])
            exact search9_start A [0,0,0,0,3,0,2,0,1] cert25 back
      · have y8 := hy.cut 1 4 (by decide)
        norm_num only [Nat.cast_ofNat] at y8
        rcases y8 with y8|y8
        · obtain ⟨A⟩ := inside_rect (w:=38) (s:=8) (a:=1) (b:=2) (c:=0) (d:=1) (e:=4) hx.1 hy.1 (by decide) (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x6])
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y8])
          exact search9_start A [0,0,0,0,3,0,2,0,1] cert30 back
        · have x10 := hx.cut 3 8 (by decide)
          norm_num only [Nat.cast_ofNat] at x10
          rcases x10 with x10|x10
          · obtain ⟨A⟩ := inside_rect (w:=45) (s:=8) (a:=2) (b:=3) (c:=2) (d:=3) (e:=8) hx.1 hy.1 (by decide) (by decide)
              (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x6, x10])
              (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y8])
            exact search9_start A [0,0,0,0,3,0,2,0,1] cert31 back
          · obtain ⟨A⟩ := inside_rect (w:=27) (s:=5) (a:=3) (b:=4) (c:=2) (d:=3) (e:=8) hx.1 hy.1 (by decide) (by decide)
              (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x6, x10])
              (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y8])
            exact search9_start A [0,0,0,0,3,0,2,0,1] cert33 back
    · have y6 := hy.cut 1 2 (by decide)
      norm_num only [Nat.cast_ofNat] at y6
      rcases y6 with y6|y6
      · have x8 := hx.cut 3 16 (by decide)
        norm_num only [Nat.cast_ofNat] at x8
        rcases x8 with x8|x8
        · have x10 := hx.cut 1 8 (by decide)
          norm_num only [Nat.cast_ofNat] at x10
          rcases x10 with x10|x10
          · obtain ⟨A⟩ := inside_rect (w:=69) (s:=12) (a:=0) (b:=1) (c:=3) (d:=4) (e:=8) hx.1 hy.1 (by decide) (by decide)
              (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x8, x10])
              (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y6])
            exact search9_start A [0,0,0,0,3,0,2,0,1] cert24 back
          · have y12 := hy.cut 7 16 (by decide)
            norm_num only [Nat.cast_ofNat] at y12
            rcases y12 with y12|y12
            · obtain ⟨A⟩ := inside_rect (w:=52) (s:=8) (a:=2) (b:=3) (c:=6) (d:=7) (e:=16) hx.1 hy.1 (by decide) (by decide)
                (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x8, x10])
                (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y6, y12])
              exact search9_start A [0,0,0,0,3,0,2,0,1] cert26 back
            · obtain ⟨A⟩ := inside_rect (w:=80) (s:=12) (a:=2) (b:=3) (c:=7) (d:=8) (e:=16) hx.1 hy.1 (by decide) (by decide)
                (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x8, x10])
                (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y6, y12])
              exact search9_start A [0,0,0,0,3,0,2,0,1] cert27 back
        · have x10 := hx.cut 1 4 (by decide)
          norm_num only [Nat.cast_ofNat] at x10
          rcases x10 with x10|x10
          · have y12 := hy.cut 7 16 (by decide)
            norm_num only [Nat.cast_ofNat] at y12
            rcases y12 with y12|y12
            · obtain ⟨A⟩ := inside_rect (w:=52) (s:=8) (a:=3) (b:=4) (c:=6) (d:=7) (e:=16) hx.1 hy.1 (by decide) (by decide)
                (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x8, x10])
                (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y6, y12])
              exact search9_start A [0,0,0,0,3,0,2,0,1] cert28 back
            · obtain ⟨A⟩ := inside_rect (w:=125) (s:=19) (a:=3) (b:=4) (c:=7) (d:=8) (e:=16) hx.1 hy.1 (by decide) (by decide)
                (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x8, x10])
                (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y6, y12])
              exact search9_start A [0,2,0,3,0,0,0,0,1] cert29 front
          · have x12 := hx.cut 3 8 (by decide)
            norm_num only [Nat.cast_ofNat] at x12
            rcases x12 with x12|x12
            · obtain ⟨A⟩ := inside_rect (w:=153) (s:=27) (a:=2) (b:=3) (c:=3) (d:=4) (e:=8) hx.1 hy.1 (by decide) (by decide)
                (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x8, x10, x12])
                (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y6])
              exact search9_start A [0,2,0,3,0,0,0,0,1] cert32 front
            · obtain ⟨A⟩ := inside_rect (w:=27) (s:=5) (a:=3) (b:=4) (c:=3) (d:=4) (e:=8) hx.1 hy.1 (by decide) (by decide)
                (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x8, x10, x12])
                (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y6])
              exact search9_start A [0,0,0,0,3,0,2,0,1] cert34 back
      · obtain ⟨A⟩ := inside_rect (w:=19) (s:=5) (a:=0) (b:=1) (c:=1) (d:=2) (e:=2) hx.1 hy.1 (by decide) (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2])
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y6])
        exact search9_start A [0,0,0,0,3,0,2,0,1] cert35 back
  · have y4 := hy.cut 1 4 (by decide)
    norm_num only [Nat.cast_ofNat] at y4
    rcases y4 with y4|y4
    · have x6 := hx.cut 3 4 (by decide)
      norm_num only [Nat.cast_ofNat] at x6
      rcases x6 with x6|x6
      · obtain ⟨A⟩ := inside_rect (w:=23) (s:=5) (a:=2) (b:=3) (c:=0) (d:=1) (e:=4) hx.1 hy.1 (by decide) (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x6])
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4])
        exact search9_start A [0,0,0,0,3,0,2,0,1] cert36 back
      · obtain ⟨A⟩ := inside_rect (w:=23) (s:=5) (a:=3) (b:=4) (c:=0) (d:=1) (e:=4) hx.1 hy.1 (by decide) (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x6])
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4])
        exact search9_start A [0,0,0,0,3,0,2,0,1] cert38 back
    · have y6 := hy.cut 1 2 (by decide)
      norm_num only [Nat.cast_ofNat] at y6
      rcases y6 with y6|y6
      · have x8 := hx.cut 3 4 (by decide)
        norm_num only [Nat.cast_ofNat] at x8
        rcases x8 with x8|x8
        · obtain ⟨A⟩ := inside_rect (w:=23) (s:=5) (a:=2) (b:=3) (c:=1) (d:=2) (e:=4) hx.1 hy.1 (by decide) (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x8])
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y6])
          exact search9_start A [0,0,0,0,3,0,2,0,1] cert37 back
        · obtain ⟨A⟩ := inside_rect (w:=23) (s:=5) (a:=3) (b:=4) (c:=1) (d:=2) (e:=4) hx.1 hy.1 (by decide) (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x8])
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y6])
          exact search9_start A [0,0,0,0,3,0,2,0,1] cert39 back
      · obtain ⟨A⟩ := inside_rect (w:=19) (s:=5) (a:=1) (b:=2) (c:=1) (d:=2) (e:=2) hx.1 hy.1 (by decide) (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2])
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y4, y6])
        exact search9_start A [0,0,0,0,3,0,2,0,1] cert40 back

set_option maxHeartbeats 5000000 in
lemma excl2 {x y : ℝ} (hx : Frac9 x) (hy : Frac9 y)
    (hf : Has [0,x,y,0,0,0,0,0]) (hr : Has [0,x,y,0,0,0,0,0].reverse) : False := by
  obtain ⟨q,front⟩ := hf
  obtain ⟨r,back⟩ := hr
  have y2 := hy.cut 1 2 (by decide)
  norm_num only [Nat.cast_ofNat] at y2
  rcases y2 with y2|y2
  · have x4 := hx.cut 3 4 (by decide)
    norm_num only [Nat.cast_ofNat] at x4
    rcases x4 with x4|x4
    · have x6 := hx.cut 1 2 (by decide)
      norm_num only [Nat.cast_ofNat] at x6
      rcases x6 with x6|x6
      · obtain ⟨A⟩ := inside_rect (w:=22) (s:=6) (a:=0) (b:=1) (c:=0) (d:=1) (e:=2) hx.1 hy.1 (by decide) (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x4, x6])
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y2])
        exact search9_start A [0,2,3,0,0,0,0,0,1] cert41 front
      · have y8 := hy.cut 1 4 (by decide)
        norm_num only [Nat.cast_ofNat] at y8
        rcases y8 with y8|y8
        · obtain ⟨A⟩ := inside_rect (w:=27) (s:=6) (a:=2) (b:=3) (c:=0) (d:=1) (e:=4) hx.1 hy.1 (by decide) (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x4, x6])
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y2, y8])
          exact search9_start A [0,2,3,0,0,0,0,0,1] cert43 front
        · obtain ⟨A⟩ := inside_rect (w:=27) (s:=6) (a:=2) (b:=3) (c:=1) (d:=2) (e:=4) hx.1 hy.1 (by decide) (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x4, x6])
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y2, y8])
          exact search9_start A [0,2,3,0,0,0,0,0,1] cert44 front
    · have y6 := hy.cut 1 4 (by decide)
      norm_num only [Nat.cast_ofNat] at y6
      rcases y6 with y6|y6
      · obtain ⟨A⟩ := inside_rect (w:=31) (s:=7) (a:=3) (b:=4) (c:=0) (d:=1) (e:=4) hx.1 hy.1 (by decide) (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x4])
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y2, y6])
        exact search9_start A [0,2,3,0,0,0,0,0,1] cert47 front
      · obtain ⟨A⟩ := inside_rect (w:=37) (s:=8) (a:=3) (b:=4) (c:=1) (d:=2) (e:=4) hx.1 hy.1 (by decide) (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x4])
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y2, y6])
        exact search9_start A [0,2,3,0,0,0,0,0,1] cert48 front
  · have x4 := hx.cut 3 4 (by decide)
    norm_num only [Nat.cast_ofNat] at x4
    rcases x4 with x4|x4
    · have x6 := hx.cut 1 2 (by decide)
      norm_num only [Nat.cast_ofNat] at x6
      rcases x6 with x6|x6
      · obtain ⟨A⟩ := inside_rect (w:=22) (s:=6) (a:=0) (b:=1) (c:=1) (d:=2) (e:=2) hx.1 hy.1 (by decide) (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x4, x6])
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y2])
        exact search9_start A [0,2,3,0,0,0,0,0,1] cert42 front
      · have y8 := hy.cut 3 4 (by decide)
        norm_num only [Nat.cast_ofNat] at y8
        rcases y8 with y8|y8
        · obtain ⟨A⟩ := inside_rect (w:=27) (s:=6) (a:=2) (b:=3) (c:=2) (d:=3) (e:=4) hx.1 hy.1 (by decide) (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x4, x6])
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y2, y8])
          exact search9_start A [0,2,3,0,0,0,0,0,1] cert45 front
        · obtain ⟨A⟩ := inside_rect (w:=27) (s:=6) (a:=2) (b:=3) (c:=3) (d:=4) (e:=4) hx.1 hy.1 (by decide) (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x4, x6])
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y2, y8])
          exact search9_start A [0,2,3,0,0,0,0,0,1] cert46 front
    · have y6 := hy.cut 3 4 (by decide)
      norm_num only [Nat.cast_ofNat] at y6
      rcases y6 with y6|y6
      · obtain ⟨A⟩ := inside_rect (w:=37) (s:=8) (a:=3) (b:=4) (c:=2) (d:=3) (e:=4) hx.1 hy.1 (by decide) (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x4])
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y2, y6])
        exact search9_start A [0,2,3,0,0,0,0,0,1] cert49 front
      · obtain ⟨A⟩ := inside_rect (w:=22) (s:=5) (a:=3) (b:=4) (c:=3) (d:=4) (e:=4) hx.1 hy.1 (by decide) (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x4])
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hy.1, hy.2.1, y2, y6])
        exact search9_start A [0,2,3,0,0,0,0,0,1] cert50 front

set_option maxHeartbeats 5000000 in
lemma excl5 {x : ℝ} (hx : Frac9 x)
    (hf : Has [1,0,x,0,0,0,0,0]) (hr : Has [1,0,x,0,0,0,0,0].reverse) : False := by
  obtain ⟨q,front⟩ := hf
  obtain ⟨r,back⟩ := hr
  have x2 := hx.cut 1 4 (by decide)
  norm_num only [Nat.cast_ofNat] at x2
  rcases x2 with x2|x2
  · obtain ⟨A⟩ := inside_uni (w:=17) (a:=0) (b:=1) (d:=4) hx.1 (by decide)
      (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2])
    exact search9_start A [1,0,2,0,0,0,0,0,1] cert51 front
  · have x4 := hx.cut 1 2 (by decide)
    norm_num only [Nat.cast_ofNat] at x4
    rcases x4 with x4|x4
    · obtain ⟨A⟩ := inside_uni (w:=31) (a:=1) (b:=2) (d:=4) hx.1 (by decide)
        (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4])
      exact search9_start A [0,0,0,0,0,2,0,1,1] cert52 back
    · obtain ⟨A⟩ := inside_uni (w:=16) (a:=1) (b:=2) (d:=2) hx.1 (by decide)
        (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4])
      exact search9_start A [1,0,2,0,0,0,0,0,1] cert53 front

set_option maxHeartbeats 5000000 in
lemma excl6 {x : ℝ} (hx : Frac9 x)
    (hf : Has [0,0,0,x,0,0,0,0]) (hr : Has [0,0,0,x,0,0,0,0].reverse) : False := by
  obtain ⟨q,front⟩ := hf
  obtain ⟨r,back⟩ := hr
  have x2 := hx.cut 5 16 (by decide)
  norm_num only [Nat.cast_ofNat] at x2
  rcases x2 with x2|x2
  · have x4 := hx.cut 3 16 (by decide)
    norm_num only [Nat.cast_ofNat] at x4
    rcases x4 with x4|x4
    · have x6 := hx.cut 1 8 (by decide)
      norm_num only [Nat.cast_ofNat] at x6
      rcases x6 with x6|x6
      · obtain ⟨A⟩ := inside_uni (w:=93) (a:=0) (b:=1) (d:=8) hx.1 (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6])
        exact search9_start A [0,0,0,0,2,0,0,0,1] cert11 back
      · obtain ⟨A⟩ := inside_uni (w:=123) (a:=2) (b:=3) (d:=16) hx.1 (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6])
        exact search9_start A [0,0,0,0,2,0,0,0,1] cert12 back
    · have x6 := hx.cut 1 4 (by decide)
      norm_num only [Nat.cast_ofNat] at x6
      rcases x6 with x6|x6
      · obtain ⟨A⟩ := inside_uni (w:=163) (a:=3) (b:=4) (d:=16) hx.1 (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6])
        exact search9_start A [0,0,0,0,2,0,0,0,1] cert13 back
      · have x8 := hx.cut 9 32 (by decide)
        norm_num only [Nat.cast_ofNat] at x8
        rcases x8 with x8|x8
        · obtain ⟨A⟩ := inside_uni (w:=242) (a:=8) (b:=9) (d:=32) hx.1 (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6, x8])
          exact search9_start A [0,0,0,2,0,0,0,0,1] cert14 front
        · obtain ⟨A⟩ := inside_uni (w:=183) (a:=9) (b:=10) (d:=32) hx.1 (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6, x8])
          exact search9_start A [0,0,0,2,0,0,0,0,1] cert15 front
  · have x4 := hx.cut 3 8 (by decide)
    norm_num only [Nat.cast_ofNat] at x4
    rcases x4 with x4|x4
    · have x6 := hx.cut 11 32 (by decide)
      norm_num only [Nat.cast_ofNat] at x6
      rcases x6 with x6|x6
      · obtain ⟨A⟩ := inside_uni (w:=156) (a:=10) (b:=11) (d:=32) hx.1 (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6])
        exact search9_start A [0,0,0,2,0,0,0,0,1] cert16 front
      · obtain ⟨A⟩ := inside_uni (w:=149) (a:=11) (b:=12) (d:=32) hx.1 (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6])
        exact search9_start A [0,0,0,2,0,0,0,0,1] cert17 front
    · have x6 := hx.cut 7 16 (by decide)
      norm_num only [Nat.cast_ofNat] at x6
      rcases x6 with x6|x6
      · obtain ⟨A⟩ := inside_uni (w:=105) (a:=6) (b:=7) (d:=16) hx.1 (by decide)
          (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6])
        exact search9_start A [0,0,0,2,0,0,0,0,1] cert18 front
      · have x8 := hx.cut 1 2 (by decide)
        norm_num only [Nat.cast_ofNat] at x8
        rcases x8 with x8|x8
        · obtain ⟨A⟩ := inside_uni (w:=82) (a:=7) (b:=8) (d:=16) hx.1 (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6, x8])
          exact search9_start A [0,0,0,2,0,0,0,0,1] cert19 front
        · obtain ⟨A⟩ := inside_uni (w:=16) (a:=1) (b:=2) (d:=2) hx.1 (by decide)
            (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4, x6, x8])
          exact search9_start A [0,0,0,2,0,0,0,0,1] cert21 front

set_option maxHeartbeats 5000000 in
lemma excl7 {x : ℝ} (hx : Frac9 x)
    (hf : Has [0,0,0,x,0,1,0,0]) (hr : Has [0,0,0,x,0,1,0,0].reverse) : False := by
  obtain ⟨q,front⟩ := hf
  obtain ⟨r,back⟩ := hr
  have x2 := hx.cut 1 2 (by decide)
  norm_num only [Nat.cast_ofNat] at x2
  rcases x2 with x2|x2
  · obtain ⟨A⟩ := inside_uni (w:=13) (a:=0) (b:=1) (d:=2) hx.1 (by decide)
      (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2])
    exact search9_start A [0,0,1,0,2,0,0,0,1] cert54 back
  · obtain ⟨A⟩ := inside_uni (w:=13) (a:=1) (b:=2) (d:=2) hx.1 (by decide)
      (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2])
    exact search9_start A [0,0,1,0,2,0,0,0,1] cert55 back

set_option maxHeartbeats 5000000 in
lemma excl8 {x : ℝ} (hx : Frac9 x)
    (hf : Has [0,0,1,x,0,0,0,0]) (hr : Has [0,0,1,x,0,0,0,0].reverse) : False := by
  obtain ⟨q,front⟩ := hf
  obtain ⟨r,back⟩ := hr
  have x2 := hx.cut 1 2 (by decide)
  norm_num only [Nat.cast_ofNat] at x2
  rcases x2 with x2|x2
  · obtain ⟨A⟩ := inside_uni (w:=15) (a:=0) (b:=1) (d:=2) hx.1 (by decide)
      (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2])
    exact search9_start A [0,0,1,2,0,0,0,0,1] cert56 front
  · obtain ⟨A⟩ := inside_uni (w:=13) (a:=1) (b:=2) (d:=2) hx.1 (by decide)
      (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2])
    exact search9_start A [0,0,1,2,0,0,0,0,1] cert57 front

set_option maxHeartbeats 5000000 in
lemma excl9 {x : ℝ} (hx : Frac9 x)
    (hf : Has [0,0,1,x,0,1,0,0]) (hr : Has [0,0,1,x,0,1,0,0].reverse) : False := by
  obtain ⟨q,front⟩ := hf
  obtain ⟨r,back⟩ := hr
  have x2 := hx.cut 1 4 (by decide)
  norm_num only [Nat.cast_ofNat] at x2
  rcases x2 with x2|x2
  · obtain ⟨A⟩ := inside_uni (w:=36) (a:=0) (b:=1) (d:=4) hx.1 (by decide)
      (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2])
    exact search9_start A [0,0,1,0,2,1,0,0,1] cert58 back
  · have x4 := hx.cut 1 2 (by decide)
    norm_num only [Nat.cast_ofNat] at x4
    rcases x4 with x4|x4
    · obtain ⟨A⟩ := inside_uni (w:=34) (a:=1) (b:=2) (d:=4) hx.1 (by decide)
        (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4])
      exact search9_start A [0,0,1,2,0,1,0,0,1] cert59 front
    · obtain ⟨A⟩ := inside_uni (w:=13) (a:=1) (b:=2) (d:=2) hx.1 (by decide)
        (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1, x2, x4])
      exact search9_start A [0,0,1,2,0,1,0,0,1] cert60 front

set_option maxHeartbeats 5000000 in
lemma excl10 {x : ℝ} (hx : Frac9 x)
    (hf : Has [0,1,0,x,0,0,0,0]) (hr : Has [0,1,0,x,0,0,0,0].reverse) : False := by
  obtain ⟨q,front⟩ := hf
  obtain ⟨r,back⟩ := hr
  obtain ⟨A⟩ := inside_uni (w:=11) (a:=0) (b:=1) (d:=1) hx.1 (by decide)
    (by unfold InBox; constructor <;> norm_num <;> linarith only [hx.1, hx.2.1])
  exact search9_start A [0,0,0,0,2,0,1,0,1] cert61 back

end Nine

namespace Nine

def Rich (tag : ℕ) (x : ℝ) : Prop := digit tag x ∧ IsIntegral ℤ x

lemma rich0 {x} (h : Rich 0 x) : x=0 := h.1
lemma rich1 {x} (h : Rich 1 x) : x=1 := h.1
lemma rich2 {x} (h : Rich 2 x) : Frac9 x :=
  let z : 0<x ∧ x<1 := h.1
  ⟨z.1,z.2,h.2⟩

set_option maxHeartbeats 4000000 in
lemma no_pattern {a b c d e f g h : ℝ} {ts : List ℕ}
    (mem : ts ∈ patterns) (rel : List.Forall₂ Rich ts [a,b,c,d,e,f,g,h])
    (hf : Has [a,b,c,d,e,f,g,h]) (hr : Has [a,b,c,d,e,f,g,h].reverse) : False := by
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [List.forall₂_cons] at rel
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,_⟩ := rel
    rw [rich0 h1, rich0 h3, rich0 h4, rich0 h5, rich0 h6, rich0 h7, rich0 h8] at hf hr
    exact excl0 (rich2 h2) hf hr
  · simp only [List.forall₂_cons] at rel
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,_⟩ := rel
    rw [rich0 h1, rich0 h3, rich0 h5, rich0 h6, rich0 h7, rich0 h8] at hf hr
    exact excl1 (rich2 h2) (rich2 h4) hf hr
  · simp only [List.forall₂_cons] at rel
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,_⟩ := rel
    rw [rich0 h1, rich0 h4, rich0 h5, rich0 h6, rich0 h7, rich0 h8] at hf hr
    exact excl2 (rich2 h2) (rich2 h3) hf hr
  · simp only [List.forall₂_cons] at rel
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,_⟩ := rel
    rw [rich0 h1, rich0 h5, rich0 h6, rich0 h7, rich0 h8] at hf hr
    exact bad3 ⟨(rich2 h2).1,(rich2 h2).2.1⟩ ⟨(rich2 h3).1,(rich2 h3).2.1⟩ ⟨(rich2 h4).1,(rich2 h4).2.1⟩ hf
  · simp only [List.forall₂_cons] at rel
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,_⟩ := rel
    rw [rich1 h1, rich0 h3, rich0 h5, rich0 h6, rich0 h7, rich0 h8] at hf hr
    exact bad1 ⟨(rich2 h2).1,(rich2 h2).2.1⟩ ⟨(rich2 h4).1,(rich2 h4).2.1⟩ hf
  · simp only [List.forall₂_cons] at rel
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,_⟩ := rel
    rw [rich1 h1, rich0 h2, rich0 h4, rich0 h5, rich0 h6, rich0 h7, rich0 h8] at hf hr
    exact excl5 (rich2 h3) hf hr
  · simp only [List.forall₂_cons] at rel
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,_⟩ := rel
    rw [rich0 h1, rich0 h2, rich0 h3, rich0 h5, rich0 h6, rich0 h7, rich0 h8] at hf hr
    exact excl6 (rich2 h4) hf hr
  · simp only [List.forall₂_cons] at rel
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,_⟩ := rel
    rw [rich0 h1, rich0 h2, rich0 h3, rich0 h5, rich1 h6, rich0 h7, rich0 h8] at hf hr
    exact excl7 (rich2 h4) hf hr
  · simp only [List.forall₂_cons] at rel
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,_⟩ := rel
    rw [rich0 h1, rich0 h2, rich1 h3, rich0 h5, rich0 h6, rich0 h7, rich0 h8] at hf hr
    exact excl8 (rich2 h4) hf hr
  · simp only [List.forall₂_cons] at rel
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,_⟩ := rel
    rw [rich0 h1, rich0 h2, rich1 h3, rich0 h5, rich1 h6, rich0 h7, rich0 h8] at hf hr
    exact excl9 (rich2 h4) hf hr
  · simp only [List.forall₂_cons] at rel
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,_⟩ := rel
    rw [rich0 h1, rich1 h2, rich0 h3, rich0 h5, rich0 h6, rich0 h7, rich0 h8] at hf hr
    exact excl10 (rich2 h4) hf hr

lemma appRel {R : ℕ → ℝ → Prop} {a b c d} (h : List.Forall₂ R a b)
    (i : List.Forall₂ R c d) : List.Forall₂ R (a++c) (b++d) := by
  induction h with
  | nil => exact i
  | cons h _ ih => exact .cons h ih

lemma revRel {R : ℕ → ℝ → Prop} {a b} (h : List.Forall₂ R a b) :
    List.Forall₂ R a.reverse b.reverse := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => simp only [List.reverse_cons];exact appRel ih (.cons h .nil)

lemma pass {ts xs} (h : List.Forall₂ Rich ts xs) (hf : Has xs) :
    possible (ts++[1]) 12 [1] = true := by
  obtain ⟨q,v⟩ := hf
  exact possible_ok (appRel (h.imp fun _ _ hx => hx.1) (.cons (show digit 1 1 from rfl) .nil))
    12 (.cons (show digit 1 1 from rfl) .nil) v

lemma binary {ts xs} (h : List.Forall₂ Rich ts xs) (hn : 2 ∉ ts) :
    ∀ x ∈ xs, x=0 ∨ x=1 := by
  induction h with
  | nil => simp
  | @cons a b as bs hab _ ih =>
    simp only [List.mem_cons,not_or] at hn
    rintro x h
    rcases List.mem_cons.mp h with rfl|m
    · rcases a with _|_|_|a
      · exact Or.inl (rich0 hab)
      · exact Or.inr (rich1 hab)
      · exact False.elim (hn.1 rfl)
      · exact False.elim hab.1
    · exact ih hn.2 x m

lemma classify {a b c d e f g h : ℝ} {ts : List ℕ}
    (rel : List.Forall₂ Rich ts [a,b,c,d,e,f,g,h])
    (hf : Has [a,b,c,d,e,f,g,h]) (hr : Has [a,b,c,d,e,f,g,h].reverse)
    (test : sieve ts) : ∀ x ∈ [a,b,c,d,e,f,g,h], x=0 ∨ x=1 := by
  have rr := revRel rel
  have a1 := pass rel hf
  have a2 := pass rr hr
  by_cases hm : 2 ∈ ts
  · simp [sieve,hm,a1,a2] at test
    rcases test with m|m
    · exact (no_pattern m rel hf hr).elim
    · have z := no_pattern (a:=h) (b:=g) (c:=f) (d:=e) (e:=d) (f:=c) (g:=b) (h:=a) m rr hr hf
      exact z.elim
  · exact binary rel hm

lemma choose3 {x : ℝ} (nn : 0≤x) (le : x≤1) (hx : IsIntegral ℤ x) :
    ∃ t : Fin 3, Rich t.val x := by
  rcases nn.eq_or_lt with e|h
  · exact ⟨0,e.symm,hx⟩
  rcases le.eq_or_lt with e|l
  · exact ⟨1,e,hx⟩
  exact ⟨2,And.intro h l,hx⟩

lemma choose2 {x : ℝ} (h : x=0 ∨ x=1) (hx : IsIntegral ℤ x) :
    ∃ t : Fin 2, Rich t.val x := by
  rcases h with e|e
  · exact ⟨0,e,hx⟩
  · exact ⟨1,e,hx⟩

end Nine

namespace Nine
open Polynomial Finset

lemma rowDot (q : ℕ → ℝ) (f : ℕ → ℝ) (n : ℕ) (p : List ℝ)
    (h : ∀ i : ℕ, p.getD i 0 = f i) :
    dot p (hist q [] n) = ∑ i ∈ range n, f i*q (n-1-i) := by
  induction n generalizing p f with
  | zero => cases p <;> simp [hist,dot]
  | succ n ih =>
    cases p with
    | nil =>
      have hz (i) : f i = 0 := by rw [←h];simp
      simp [hz,hist,dot]
    | cons a p =>
      have h1 (i : ℕ) : p.getD i 0 = f (i+1) := by exact h (i+1)
      have h0 : a=f 0 := h 0
      rw [hist,dot,h0,ih (fun i => f (i+1)) _ h1,sum_range_succ',add_comm]
      simp [Nat.sub_sub,add_comm]

def inner9 (p : ℝ[X]) :=
  [p.coeff 1,p.coeff 2,p.coeff 3,p.coeff 4,p.coeff 5,p.coeff 6,p.coeff 7,p.coeff 8]

lemma realise {P Q : ℝ[X]} (hp : P.Monic) (hd : P.natDegree = 9)
    (p0 : P.coeff 0=1) (q0 : Q.coeff 0=1) (qn : ∀ i, 0 ≤ Q.coeff i)
    (ql : ∀ i, Q.coeff i ≤ 1)
    (bits : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) : Has (inner9 P) := by
  let p := inner9 P ++ [1]
  have h (i : ℕ) : p.getD i 0 = P.coeff (i+1) := by
    by_cases hi : i<9
    · have c9 : P.coeff 9 = 1 := hd ▸ hp.coeff_natDegree
      interval_cases i <;> first | rfl | exact c9.symm
    have he : p.length ≤ i := by simpa [p,inner9] using le_of_not_gt hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [List.getD,List.getElem?_eq_none he]
  have e (n : ℕ) :
      hist (fun i => Q.coeff (i+1)) [1] n = hist (Q.coeff) [] (n+1) := by
    induction n with
    | zero => simp [hist,q0]
    | succ n ih => simp only [hist,ih]
  refine ⟨fun i => Q.coeff (i+1),fun n => ⟨qn _,ql _,?_⟩⟩
  have he : (P * Q).coeff (n+1) =
      Q.coeff (n+1) + dot p (hist Q.coeff [] (n+1)) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ',rowDot Q.coeff (fun j => P.coeff (j+1)) _ _ h]
    simp [p0,add_comm]
  rw [e]
  exact he ▸ bits (n+1)

lemma result9 {P Q : ℝ[X]} (hp : P.Monic) (hq : Q.Monic)
    (hn : ∀ i, 0 ≤ P.coeff i) (hl : ∀ i, P.coeff i ≤ 1)
    (h1 : P.coeff 1=0 ∨ P.coeff 1=1) (h8 : P.coeff 8=0 ∨ P.coeff 8=1)
    (hd : P.natDegree = 9) (h0 : P.coeff 0=1)
    (bits : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hf : Has (inner9 P)) (hr : Has (inner9 P).reverse) :
    ∀ n, P.coeff n=0 ∨ P.coeff n=1 := by
  have i := integral_p hp hq bits
  obtain ⟨a,ha⟩ := choose2 h1 (i 1)
  obtain ⟨b,hb⟩ := choose3 (hn 2) (hl 2) (i 2)
  obtain ⟨c,hc⟩ := choose3 (hn 3) (hl 3) (i 3)
  obtain ⟨d,hd'⟩ := choose3 (hn 4) (hl 4) (i 4)
  obtain ⟨e,he⟩ := choose3 (hn 5) (hl 5) (i 5)
  obtain ⟨f,hf'⟩ := choose3 (hn 6) (hl 6) (i 6)
  obtain ⟨g,hg⟩ := choose3 (hn 7) (hl 7) (i 7)
  obtain ⟨h,hh⟩ := choose2 h8 (i 8)
  have res := classify (.cons ha (.cons hb (.cons hc (.cons hd' (.cons he (.cons hf'
    (.cons hg (.cons hh .nil)))))))) hf hr (table a b c d e f g h)
  intro n
  by_cases high : 9<n
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))
  by_cases endp : n=9
  · rw [endp,←hd];exact Or.inr hp.coeff_natDegree
  by_cases start : n=0
  · exact Or.inr (start ▸ h0)
  apply res
  have lower : 1 ≤ n := by omega
  have upper : n ≤ 8 := by omega
  interval_cases n <;> simp

end Nine

open Mathoverflow339137 Polynomial OMA.R_Mathoverflow339137_mathoverflow_339137_R1

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro P Q hp hq hn hm h0 g0 hd _ bits _ _ _ _ h1 h8
  have b := (isZeroOne_iff _).mp bits
  apply (isZeroOne_iff _).mpr
  apply Nine.result9 hp hq hn (coeff_le_one hq hn hm b) h1 h8 hd h0 b
  · exact Nine.realise hp hd h0 g0 hm (coeff_le_one hp hm hn (by rw [mul_comm]; exact b)) b
  · obtain ⟨pm,pz,dp,ep⟩ := rev_facts hp h0
    obtain ⟨qm,qz,-,-⟩ := rev_facts hq g0
    have rb : ∀ n, (P.reverse * Q.reverse).coeff n = 0 ∨
        (P.reverse * Q.reverse).coeff n = 1 := by
      intro n
      rw [← reverse_mul_of_domain, coeff_reverse]
      exact b _
    have rp : ∀ n, 0 ≤ P.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hn _
    have rq : ∀ n, 0 ≤ Q.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hm _
    have ehr : (Nine.inner9 P).reverse = Nine.inner9 P.reverse := by
      unfold Nine.inner9
      rw [ep 1 (by omega), ep 2 (by omega), ep 3 (by omega), ep 4 (by omega),
        ep 5 (by omega), ep 6 (by omega), ep 7 (by omega), ep 8 (by omega), hd]
      rfl
    rw [ehr]
    exact Nine.realise pm (dp.trans hd) pz qz rq
      (coeff_le_one pm rq rp (by rw [mul_comm];exact rb)) rb
