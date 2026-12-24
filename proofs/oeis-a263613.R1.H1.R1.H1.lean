import OMAReductions.R_oeis_a263613_R1_H1_R1
import Mathlib

/-
# All base-four palindromic cubes with root below 4^21

-- Credit: @William7743
-- Agent: Codex

This proves the bounded hypothesis H1 of @para1lel's reduction.
The root can only be 0, 1 or 4^k+1 for 1 ≤ k ≤ 20. This statement
concerns the finite interval only.

The prefix strategy is related to board note 2407991 and
https://github.com/oneski/left-to-solve-dossiers/blob/main/dossiers/oeis-a263613.md.
The length of the cube fixes its scale. For each odd residue a of
the root modulo b=4^h, reversing h low digits of the cube specifies
its leading block p. This gives a short interval of possible roots
r + b*i. Integer Newton iteration suggests its starting point. Both
endpoint inequalities are checked, independently of how it was found.

We expand the cubes of the progression in powers of i. Four weighted
geometric sums pack these values in separate 128-bit fields. The size
bound rules out carries between fields. A bitwise comparison eliminates
nonpalindromes simultaneously and marks the single allowed family.
The width certificates below are evaluated by the Lean kernel.
-/

namespace PalCube
open OMA.S_oeis_a263613

def revAcc (h : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ) (fun _ y => y)
    (fun _ r x y => r (x/4) (4*y+x%4)) h

def rev (h x : ℕ) := revAcc h x 0

lemma rev_list (l : List ℕ) (small : ∀ x ∈ l, x < 4) (y : ℕ) :
    revAcc l.length (Nat.ofDigits 4 l) y =
      Nat.ofDigits 4 l.reverse + 4^l.length*y := by
  induction l generalizing y with
  | nil => simp [revAcc]
  | cons d l ih =>
    have hd := small d (by simp)
    change revAcc l.length (Nat.ofDigits 4 (d::l)/4)
      (4*y+Nat.ofDigits 4 (d::l)%4) = _
    rw [Nat.ofDigits_cons,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hd,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
    rw [ih (fun x hx => small x (by simp [hx])),Nat.ofDigits_reverse_cons,
      List.length_cons,pow_succ]
    ring

lemma get_quad {x i : ℕ} (hi : i < (Nat.digits 4 x).length) :
    x/4^i%4 = (Nat.digits 4 x)[i] := by
  rw [Nat.self_div_pow_eq_ofDigits_drop i x (by decide : 2 ≤ 4),List.drop_eq_getElem_cons hi,
    Nat.ofDigits_cons,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.digits_lt_base (by decide) (List.getElem_mem hi))

lemma pal_digit {x d : ℕ} (pal : IsBase4Palindrome x)
    (len : (Nat.digits 4 x).length=d) {k : ℕ} (hk : k<d) :
    x/4^k%4=x/4^(d-1-k)%4 := by
  have a : k < (Nat.digits 4 x).length := by omega
  have b : d-1-k < (Nat.digits 4 x).length := by omega
  have c : k < (Nat.digits 4 x).reverse.length := by simpa using a
  have e := List.getElem_reverse c
  unfold IsBase4Palindrome at pal
  rw [get_quad a,get_quad b]
  subst d
  simpa only [pal] using e

theorem high_prefix {x d h : ℕ} (pal : IsBase4Palindrome x)
    (len : (Nat.digits 4 x).length=d) (le : h ≤ d) :
    rev h (x % 4^h) = x / 4^(d-h) := by
  let L := Nat.digits 4 x
  have hl : (L.take h).length = h := by simp [L,len,le]
  have e := rev_list (L.take h) (fun z hz =>
    Nat.digits_lt_base (by decide) (List.mem_of_mem_take hz)) 0
  rw [hl,mul_zero,add_zero] at e
  unfold IsBase4Palindrome at pal
  have m : (L.take h).reverse=L.drop (d-h) := by
    rw [List.reverse_take,show L.reverse=L from pal,show L.length=d from len]
  rw [m] at e
  rw [Nat.self_mod_pow_eq_ofDigits_take h x (by decide : 2≤4),
    Nat.self_div_pow_eq_ofDigits_drop _ x (by decide : 2≤4)]
  exact e

theorem odd_root {r d : ℕ} (pr : 0<r) (pal : IsBase4Palindrome (r^3))
    (len : (Nat.digits 4 (r^3)).length=d) : Odd r := by
  have e := Nat.length_digits 4 (r^3) (by decide) (by positivity)
  have d0 : 0<d := by omega
  have a : 4^(d-1) ≤ r^3 := by rw [←len,e,Nat.add_sub_cancel];exact Nat.pow_log_le_self 4 (by positivity)
  have b : r^3 < 4^(d-1)*4 := by
    rw [←pow_succ,Nat.sub_add_cancel d0,←len]
    exact Nat.lt_base_pow_length_digits (by decide)
  have c := (Nat.le_div_iff_mul_le (by positivity : 0<4^(d-1))).mpr (by simpa using a : 1*4^(d-1) ≤ r^3)
  have g := (Nat.div_lt_iff_lt_mul (by positivity : 0<4^(d-1))).mpr (show r^3<4*4^(d-1) by rw [mul_comm];exact b)
  have l := pal_digit pal len (k:=0) d0
  rw [pow_zero,Nat.div_one,Nat.sub_zero,Nat.mod_eq_of_lt g] at l
  rcases Nat.even_or_odd r with ev|odd
  · obtain ⟨t,rfl⟩ := ev
    have erased : (t+t)^3%4=0 := by rw [show (t+t)^3=4*(2*t^3) by ring,Nat.mul_mod_right]
    rw [erased] at l
    omega
  · exact odd

/- Four geometric sums encode the cubic polynomial in the index. -/

def jet (k w : ℕ) : ℕ := Nat.rec (motive:=fun _ => ℕ) 0
  (fun i r => r + (i^k <<< (128*i))) w

def pack (w b r : ℕ) :=
  jet 0 w * (r*r*r) + jet 1 w * (3*r*r*b) + jet 2 w * (3*r*b*b) + jet 3 w * (b*b*b)

lemma pack_zero (b r : ℕ) : pack 0 b r = 0 := by simp [pack,jet]

lemma pack_succ (w b r : ℕ) :
    pack (w+1) b r = pack w b r + 2^(128*w)*(r+b*w)^3 := by
  have step (k : ℕ) : jet k (w+1) = jet k w + (w^k <<< (128*w)) := rfl
  simp only [pack,step,Nat.shiftLeft_eq]
  ring

lemma pack_lt (w b r : ℕ) (small : (r+b*w)^3 < 2^128) :
    pack w b r < 2^(128*w) := by
  induction w with
  | zero => simp [pack_zero]
  | succ i ih =>
    have bound := lt_of_le_of_lt
      (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_left b (Nat.le_succ i)) r) 3) small
    have prev := ih bound
    rw [pack_succ,mul_add 128 i 1,mul_one,pow_add]
    exact lt_of_lt_of_le (Nat.add_lt_add_right prev _)
      (le_trans (show 2^(128*i)+2^(128*i)*(r+b*i)^3=2^(128*i)*((r+b*i)^3+1) by ring).le
        (Nat.mul_le_mul_left _ bound))

lemma low_part {x y k i : ℕ} (lo : x<2^k) (hi : i<k) :
    (x+2^k*y).testBit i = x.testBit i := by
  have h := Nat.testBit_mod_two_pow (x+2^k*y) k i
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo,decide_eq_true hi,Bool.true_and] at h
  exact h.symm

lemma high_part {x y k i : ℕ} (lo : x<2^k) (hi : k ≤ i) :
    (x+2^k*y).testBit i = y.testBit (i-k) := by
  conv_lhs => arg 2;rw [←Nat.sub_add_cancel hi]
  rw [Nat.testBit_add,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt lo,zero_add]

theorem pack_bit {w b r i j : ℕ} (iw : i<w) (jlt : j<128)
    (small : (r+b*w)^3 < 2^128) :
    (pack w b r).testBit (128*i+j) = ((r+b*i)^3).testBit j := by
  induction w with
  | zero => omega
  | succ k ih =>
    have bound := lt_of_le_of_lt
      (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_left b (Nat.le_succ k)) r) 3) small
    have size := pack_lt k b r bound
    rw [pack_succ]
    rcases lt_or_eq_of_le (show i≤k by omega) with less|e
    · rw [low_part size (by omega)]
      exact ih less bound
    · subst i
      rw [high_part size (by omega),Nat.add_sub_cancel_left]

lemma marker {i w : ℕ} (lt : i<w) : (jet 0 w).testBit (128*i) = true := by
  have h := pack_bit (r:=1) (b:=0) lt (by decide : 0<128) (by simp)
  simpa [pack] using h

/- A mismatch sets at least one bit in the corresponding field. -/

def mismatch (v d k : ℕ) : ℕ := (v >>> (2*k)) ^^^ (v >>> (2*(d-1-k)))

def eliminate (v d n : ℕ) : ℕ := Nat.rec (motive:=fun _ => ℕ) (v >>> (2*d))
  (fun i s => s ||| mismatch v d i) n

def mask (v d : ℕ) : ℕ :=
  let e := eliminate v d (d/2)
  e ||| (e >>> 1)

def allow (w b r d : ℕ) : ℕ :=
  let z := 4^((d-1)/3)+1
  let j := ((z-r)/b)%w
  if (r+b*j).beq z then 2^(128*j) else 0

def span (w b r d : ℕ) : Bool :=
  let m := jet 0 w
  let x := pack w b r
  let e := mask x d ||| allow w b r d
  Nat.ble ((r+b*w)^3) (2^128-1) && Nat.beq (e &&& m) m

lemma base_bit (x k t : ℕ) (ht : t<2) :
    (x/4^k%4).testBit t=x.testBit (2*k+t) := by
  rw [show (4:ℕ)=2^2 by decide,←pow_mul,Nat.testBit_mod_two_pow,
    decide_eq_true ht,Bool.true_and,Nat.testBit_div_two_pow,add_comm]

lemma cube_bit {x d k t : ℕ} (pal : IsBase4Palindrome x)
    (len : (Nat.digits 4 x).length=d) (hk : k<d) (ht : t<2) :
    x.testBit (2*k+t)=x.testBit (2*(d-1-k)+t) := by
  rw [←base_bit x k t ht,←base_bit x (d-1-k) t ht,pal_digit pal len hk]

theorem no_mismatch {w b r i d : ℕ} (iw : i<w) (hd : d≤63)
    (sm : (r+b*w)^3<2^128) (pal : IsBase4Palindrome ((r+b*i)^3))
    (len : (Nat.digits 4 ((r+b*i)^3)).length=d)
    {n t : ℕ} (limit : n≤d/2) (tt : t<2) :
    (eliminate (pack w b r) d n).testBit (128*i+t)=false := by
  induction n with
  | zero =>
    change (pack w b r >>> (2*d)).testBit (128*i+t)=false
    rw [Nat.testBit_shiftRight,show 2*d+(128*i+t)=128*i+(2*d+t) by omega,
      pack_bit iw (by omega) sm]
    apply Nat.testBit_lt_two_pow
    have h : (r+b*i)^3<4^d := by rw [←len];exact Nat.lt_base_pow_length_digits (by decide)
    rw [show (4:ℕ)=2^2 by decide,←pow_mul] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  | succ k ih =>
    change (eliminate (pack w b r) d k ||| mismatch (pack w b r) d k).testBit _ = _
    rw [Nat.testBit_or,ih (by omega),Bool.false_or,mismatch,Nat.testBit_xor,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      show 2*k+(128*i+t)=128*i+(2*k+t) by omega,
      show 2*(d-1-k)+(128*i+t)=128*i+(2*(d-1-k)+t) by omega,
      pack_bit iw (by omega) sm,pack_bit iw (by omega) sm,
      cube_bit pal len (by omega) tt,Bool.xor_self]

theorem span_sound {w b r i d : ℕ} (ok : span w b r d=true)
    (iw : i<w) (hd : d≤63) (pal : IsBase4Palindrome ((r+b*i)^3))
    (len : (Nat.digits 4 ((r+b*i)^3)).length=d) :
    r+b*i=4^((d-1)/3)+1 := by
  simp only [span,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at ok
  have sm : (r+b*w)^3<2^128 := by omega
  have eq := congrArg (fun x : ℕ => x.testBit (128*i)) ok.2
  have miss {t} (ht : t<2) := no_mismatch iw hd sm pal len (le_refl (d/2)) ht
  have a := miss (t:=0) (by decide)
  rw [add_zero] at a
  have c := miss (t:=1) (by decide)
  rw [Nat.testBit_and,marker iw,Bool.and_true,Nat.testBit_or,mask,Nat.testBit_or,
    Nat.testBit_shiftRight,show 1+128*i=128*i+1 by omega,a,c,Bool.false_or,Bool.false_or] at eq
  unfold allow at eq
  dsimp only at eq
  split at eq
  · rename_i h
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at eq
    rw [Nat.beq_eq] at h
    exact (show r+b*i=r+b*(((4^((d-1)/3)+1-r)/b)%w) by
      congr 2
      omega).trans h
  · simp at eq

/- The search interval and its completeness proof. -/

def step (t x : ℕ) := (2*x+(t/x)/x)/3

/-- This guess is only a convenience. Both bounds are checked explicitly. -/
def guess (t c : ℕ) := step t (step t (step t (step t (step t c))))-1

def band (d h c w a : ℕ) : Bool :=
  let b := 4^h
  let p := rev h ((a*a*a)%b)
  let scale := 4^(d-4*h)
  let t := p*scale
  let q := guess t c
  Nat.ble (q*q*q) t && Nat.ble (t+scale) ((q+w)*(q+w)*(q+w)) &&
    span w b (a+b*q) d

lemma band_range {d h p q w r : ℕ} (hd : 4*h ≤ d)
    (e : p = r^3 / 4^(d-h)) (lo : q*q*q ≤ p*4^(d-4*h))
    (hi : p*4^(d-4*h)+4^(d-4*h) ≤ (q+w)*(q+w)*(q+w)) :
    q ≤ r/4^h ∧ r/4^h < q+w := by
  have scale : 4^(d-h) = 4^(d-4*h)*(4^h)^3 := by
    rw [←pow_mul,←pow_add,show d-4*h+h*3=d-h by omega]
  have a : p*4^(d-h) ≤ r^3 := by rw [e];exact Nat.div_mul_le_self _ _
  have b : r^3 < (p+1)*4^(d-h) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  rw [scale,←mul_assoc] at a b
  have l : (q*4^h)^3 ≤ r^3 := by
    rw [mul_pow,pow_succ q 2,pow_two]
    exact le_trans (Nat.mul_le_mul_right _ lo) a
  have u : r^3 < ((q+w)*4^h)^3 := by
    rw [mul_pow,pow_succ (q+w) 2,pow_two]
    rw [add_mul,one_mul] at b
    exact lt_of_lt_of_le b (Nat.mul_le_mul_right _ hi)
  constructor
  · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    by_contra! lt
    exact l.not_gt (Nat.pow_lt_pow_left lt (by decide : 3≠0))
  · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    by_contra! le
    exact u.not_ge (Nat.pow_le_pow_left le 3)

theorem band_sound {d h c w r : ℕ} (hd : 4*h≤d) (cap : d≤63)
    (ok : band d h c w (r%4^h)=true) (pal : IsBase4Palindrome (r^3))
    (len : (Nat.digits 4 (r^3)).length=d) :
    r=4^((d-1)/3)+1 := by
  let b := 4^h
  let a := r%b
  let p := rev h ((a*a*a)%b)
  let q := guess (p*4^(d-4*h)) c
  have e : p=r^3/4^(d-h) := by
    have v : a*a*a%b=r^3%b := by
      rw [←pow_two,←pow_succ]
      exact (Nat.mod_modEq r b).pow 3
    unfold p
    rw [v]
    exact high_prefix pal len (by omega)
  simp only [band,Bool.and_eq_true,Nat.ble_eq] at ok
  have pair := band_range (p:=p) (q:=q) (w:=w) hd e ok.1.1 ok.1.2
  let i := r/b-q
  have iw : i<w := by unfold i b;omega
  have eq : a+b*q+b*i=r := by
    rw [add_assoc,←mul_add,show q+i=r/b by unfold i b;omega]
    exact Nat.mod_add_div _ _
  rw [←eq] at pal len ⊢
  exact span_sound ok.2 iw cap pal len

def allB (f : ℕ → Bool) (height : ℕ) : ℕ → Bool :=
  Nat.rec (motive:=fun _ => ℕ → Bool) f
    (fun _ g a => g (a*2) && g (a*2+1)) height

lemma split {f : ℕ → Bool} {h i : ℕ} (a : allB f h (i*2)=true)
    (b : allB f h (i*2+1)=true) : allB f (h+1) i=true :=
  by
    change (allB f h (i*2) && allB f h (i*2+1))=true
    rw [a,b]
    rfl

theorem allB_sound {f : ℕ → Bool} {h i j : ℕ} (ok : allB f h i=true)
    (lo : i*2^h ≤ j) (hi : j < (i+1)*2^h) : f j=true := by
  induction h generalizing i with
  | zero =>
    simp at lo hi
    have : i=j := by omega
    subst i
    exact ok
  | succ h ih =>
    change (allB f h (i*2) && allB f h (i*2+1))=true at ok
    rw [Bool.and_eq_true] at ok
    rw [pow_succ',←mul_assoc] at lo hi
    by_cases cut : j<(i*2+1)*2^h
    · exact ih ok.1 lo cut
    · exact ih ok.2 (by omega) (by rw [show i*2+1+1=(i+1)*2 by omega];exact hi)

def job (d h c w e i : ℕ) : Bool :=
  allB (fun j => band d h c w (2*j+1)) e i

theorem job_sound {d h c w r : ℕ} (ph : 0<h) (hd : 4*h≤d) (cap : d≤63)
    (ok : job d h c w (2*h-1) 0=true)
    (pr : 0<r) (pal : IsBase4Palindrome (r^3))
    (len : (Nat.digits 4 (r^3)).length=d) :
    r=4^((d-1)/3)+1 := by
  have e : 4^h=2*2^(2*h-1) := by
    rw [←pow_succ',Nat.sub_add_cancel (by omega),pow_mul]
    rfl
  have odd : (r%4^h)%2=1 := by
    rw [Nat.mod_mod_of_dvd _ (by rw [e];exact dvd_mul_right _ _)]
    exact Nat.odd_iff.mp (odd_root pr pal len)
  have bound := Nat.mod_lt r (by positivity : 0<4^h)
  have a := allB_sound (f:=fun j => band d h c w (2*j+1)) (h:=2*h-1) (i:=0)
    (j:=(r%4^h)/2) ok (by simp) (by simp only [zero_add,one_mul];omega)
  rw [show 2*(r%4^h/2)+1=r%4^h by omega] at a
  exact band_sound hd cap a pal len

/- Reconstruct the root from a complete set of certificates. -/

lemma mergeJobs {d h c w : ℕ} (e i : ℕ) (l : job d h c w e (i*2)=true)
    (r : job d h c w e (i*2+1)=true) : job d h c w (e+1) i=true :=
  split (f:=fun j => band d h c w (2*j+1)) l r

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma tiny {r : ℕ} (hr : r < 64) : IsBase4Palindrome (r^3) →
    r=0 ∨ r=1 ∨ r=5 ∨ r=17 := by
  unfold IsBase4Palindrome
  interval_cases r <;> decide +kernel

theorem below_limit (cover : ∀ d : ℕ,10 ≤ d → d ≤ 63 →
    ∃ h c w, 0<h ∧ 4*h≤d ∧ job d h c w (2*h-1) 0=true)
    {r : ℕ} (lt : r<4^21) (pal : IsBase4Palindrome (r^3)) :
    r=0 ∨ r=1 ∨ ∃ k : ℕ, 1≤k ∧ k≤20 ∧ r=4^k+1 := by
  by_cases sm : r<64
  · rcases tiny sm pal with e|e|e|e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨1,by decide,by decide,e⟩)
    · exact Or.inr (Or.inr ⟨2,by decide,by decide,e⟩)
  have pr : 0<r := by omega
  let d := (Nat.digits 4 (r^3)).length
  have a : r^3 < 4^d := Nat.lt_base_pow_length_digits (by decide)
  have lo : 10 ≤ d := by
    by_contra! e
    have h := Nat.pow_le_pow_right (by decide : 0<4) (show d≤9 by omega)
    have g := Nat.pow_le_pow_left (show 64≤r by omega) 3
    omega
  have hi : d≤63 := by
    by_contra! e
    have h := Nat.pow_le_pow_right (by decide : 0<4) (show 64≤d by omega)
    have g : 4^d≤4*r^3 := Nat.base_pow_length_digits_le 4 _ (by decide) (by positivity)
    have l := Nat.pow_lt_pow_left lt (by decide : 3≠0)
    omega
  obtain ⟨h,c,w,ph,hd,test⟩ := cover d lo hi
  exact Or.inr (Or.inr ⟨(d-1)/3,by omega,by omega,job_sound ph hd hi test pr pal rfl⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/189929
-- Adapted from the private root_family lemma in the parent file by @para1lel.
lemma canonical {k : ℕ} (hk : 0 < k) : IsBase4Palindrome (4^k+1) := by
  have h := Nat.digits_append_zeroes_append_digits (b:=4) (k:=k-1) (n:=1) (m:=1) (by decide) (by decide)
  rw [Nat.digits_of_lt 4 1 (by decide) (by decide)] at h
  simp only [List.length_singleton,show 1+(k-1)=k by omega,Nat.mul_one,Nat.add_comm 1] at h
  unfold IsBase4Palindrome
  rw [←h]
  simp

theorem classified (cover : ∀ d : ℕ,10 ≤ d → d ≤ 63 →
    ∃ h c w, 0<h ∧ 4*h≤d ∧ job d h c w (2*h-1) 0=true) :
    OMA.R_oeis_a263613_R1_H1_R1.H1 := by
  intro r lt pal
  rcases below_limit cover lt pal with h|h|⟨k,hk,_,h⟩
  · rw [h];unfold IsBase4Palindrome;decide
  · rw [h];unfold IsBase4Palindrome;decide
  · rw [h];exact canonical hk

set_option maxRecDepth 4608 in
set_option maxHeartbeats 600000000 in
lemma widthsTo56 (d : ℕ) (lo : 10≤d) (hi : d≤56) :
    ∃ h c w, 0<h ∧ 4*h≤d ∧ job d h c w (2*h-1) 0=true := by
  interval_cases d
  · exact ⟨1,26,6,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨1,41,8,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨1,64,12,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨1,102,18,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨1,162,28,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨1,256,44,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨1,407,68,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨1,646,107,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨1,1024,169,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨1,1626,268,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨1,2581,424,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨1,4096,672,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨2,1626,81,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨2,2581,128,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨2,4096,201,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨2,6502,318,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨2,10322,505,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨2,16384,799,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨3,6502,85,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨3,10322,135,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨3,16384,212,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨3,26008,336,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨3,41286,533,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨3,65536,844,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨4,26008,86,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨4,41286,137,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨4,65536,216,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨4,104032,341,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨4,165141,541,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨4,262144,858,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨5,104032,87,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨5,165141,138,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨5,262144,217,by decide,by decide,
      (by decide +kernel)⟩
  · exact ⟨5,416128,342,by decide,by decide,
      (@mergeJobs 43 5 416128 342 8 0 (by decide +kernel) (by decide +kernel))⟩
  · exact ⟨5,660562,543,by decide,by decide,
      (@mergeJobs 44 5 660562 543 8 0 (by decide +kernel) (by decide +kernel))⟩
  · exact ⟨5,1048576,861,by decide,by decide,
      (@mergeJobs 45 5 1048576 861 8 0
        (@mergeJobs 45 5 1048576 861 7 0 (by decide +kernel) (by decide +kernel))
        (@mergeJobs 45 5 1048576 861 7 1 (by decide +kernel) (by decide +kernel)))⟩
  · exact ⟨6,416128,88,by decide,by decide,
      (@mergeJobs 46 6 416128 88 10 0 (by decide +kernel) (by decide +kernel))⟩
  · exact ⟨6,660562,138,by decide,by decide,
      (@mergeJobs 47 6 660562 138 10 0 (by decide +kernel) (by decide +kernel))⟩
  · exact ⟨6,1048576,217,by decide,by decide,
      (@mergeJobs 48 6 1048576 217 10 0
        (@mergeJobs 48 6 1048576 217 9 0 (by decide +kernel) (by decide +kernel))
        (@mergeJobs 48 6 1048576 217 9 1 (by decide +kernel) (by decide +kernel)))⟩
  · exact ⟨6,1664511,343,by decide,by decide,
      (@mergeJobs 49 6 1664511 343 10 0
        (@mergeJobs 49 6 1664511 343 9 0
          (@mergeJobs 49 6 1664511 343 8 0 (by decide +kernel) (by decide +kernel))
          (@mergeJobs 49 6 1664511 343 8 1 (by decide +kernel) (by decide +kernel)))
        (@mergeJobs 49 6 1664511 343 9 1
          (@mergeJobs 49 6 1664511 343 8 2 (by decide +kernel) (by decide +kernel))
          (@mergeJobs 49 6 1664511 343 8 3 (by decide +kernel) (by decide +kernel))))⟩
  · exact ⟨6,2642246,544,by decide,by decide,
      (@mergeJobs 50 6 2642246 544 10 0
        (@mergeJobs 50 6 2642246 544 9 0
          (@mergeJobs 50 6 2642246 544 8 0 (by decide +kernel) (by decide +kernel))
          (@mergeJobs 50 6 2642246 544 8 1 (by decide +kernel) (by decide +kernel)))
        (@mergeJobs 50 6 2642246 544 9 1
          (@mergeJobs 50 6 2642246 544 8 2 (by decide +kernel) (by decide +kernel))
          (@mergeJobs 50 6 2642246 544 8 3 (by decide +kernel) (by decide +kernel))))⟩
  · exact ⟨6,4194304,862,by decide,by decide,
      (@mergeJobs 51 6 4194304 862 10 0
        (@mergeJobs 51 6 4194304 862 9 0
          (@mergeJobs 51 6 4194304 862 8 0
            (@mergeJobs 51 6 4194304 862 7 0 (by decide +kernel) (by decide +kernel))
            (@mergeJobs 51 6 4194304 862 7 1 (by decide +kernel) (by decide +kernel)))
          (@mergeJobs 51 6 4194304 862 8 1
            (@mergeJobs 51 6 4194304 862 7 2 (by decide +kernel) (by decide +kernel))
            (@mergeJobs 51 6 4194304 862 7 3 (by decide +kernel) (by decide +kernel))))
        (@mergeJobs 51 6 4194304 862 9 1
          (@mergeJobs 51 6 4194304 862 8 2
            (@mergeJobs 51 6 4194304 862 7 4 (by decide +kernel) (by decide +kernel))
            (@mergeJobs 51 6 4194304 862 7 5 (by decide +kernel) (by decide +kernel)))
          (@mergeJobs 51 6 4194304 862 8 3
            (@mergeJobs 51 6 4194304 862 7 6 (by decide +kernel) (by decide +kernel))
            (@mergeJobs 51 6 4194304 862 7 7 (by decide +kernel) (by decide +kernel)))))⟩
  · exact ⟨7,1664511,88,by decide,by decide,
      (@mergeJobs 52 7 1664511 88 12 0
        (@mergeJobs 52 7 1664511 88 11 0
          (@mergeJobs 52 7 1664511 88 10 0 (by decide +kernel) (by decide +kernel))
          (@mergeJobs 52 7 1664511 88 10 1 (by decide +kernel) (by decide +kernel)))
        (@mergeJobs 52 7 1664511 88 11 1
          (@mergeJobs 52 7 1664511 88 10 2 (by decide +kernel) (by decide +kernel))
          (@mergeJobs 52 7 1664511 88 10 3 (by decide +kernel) (by decide +kernel))))⟩
  · exact ⟨7,2642246,138,by decide,by decide,
      (@mergeJobs 53 7 2642246 138 12 0
        (@mergeJobs 53 7 2642246 138 11 0
          (@mergeJobs 53 7 2642246 138 10 0 (by decide +kernel) (by decide +kernel))
          (@mergeJobs 53 7 2642246 138 10 1 (by decide +kernel) (by decide +kernel)))
        (@mergeJobs 53 7 2642246 138 11 1
          (@mergeJobs 53 7 2642246 138 10 2 (by decide +kernel) (by decide +kernel))
          (@mergeJobs 53 7 2642246 138 10 3 (by decide +kernel) (by decide +kernel))))⟩
  · exact ⟨7,4194304,217,by decide,by decide,
      (@mergeJobs 54 7 4194304 217 12 0
        (@mergeJobs 54 7 4194304 217 11 0
          (@mergeJobs 54 7 4194304 217 10 0
            (@mergeJobs 54 7 4194304 217 9 0 (by decide +kernel) (by decide +kernel))
            (@mergeJobs 54 7 4194304 217 9 1 (by decide +kernel) (by decide +kernel)))
          (@mergeJobs 54 7 4194304 217 10 1
            (@mergeJobs 54 7 4194304 217 9 2 (by decide +kernel) (by decide +kernel))
            (@mergeJobs 54 7 4194304 217 9 3 (by decide +kernel) (by decide +kernel))))
        (@mergeJobs 54 7 4194304 217 11 1
          (@mergeJobs 54 7 4194304 217 10 2
            (@mergeJobs 54 7 4194304 217 9 4 (by decide +kernel) (by decide +kernel))
            (@mergeJobs 54 7 4194304 217 9 5 (by decide +kernel) (by decide +kernel)))
          (@mergeJobs 54 7 4194304 217 10 3
            (@mergeJobs 54 7 4194304 217 9 6 (by decide +kernel) (by decide +kernel))
            (@mergeJobs 54 7 4194304 217 9 7 (by decide +kernel) (by decide +kernel)))))⟩
  · exact ⟨7,6658043,344,by decide,by decide,
      (@mergeJobs 55 7 6658043 344 12 0
        (@mergeJobs 55 7 6658043 344 11 0
          (@mergeJobs 55 7 6658043 344 10 0
            (@mergeJobs 55 7 6658043 344 9 0
              (@mergeJobs 55 7 6658043 344 8 0 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 55 7 6658043 344 8 1 (by decide +kernel) (by decide +kernel)))
            (@mergeJobs 55 7 6658043 344 9 1
              (@mergeJobs 55 7 6658043 344 8 2 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 55 7 6658043 344 8 3 (by decide +kernel) (by decide +kernel))))
          (@mergeJobs 55 7 6658043 344 10 1
            (@mergeJobs 55 7 6658043 344 9 2
              (@mergeJobs 55 7 6658043 344 8 4 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 55 7 6658043 344 8 5 (by decide +kernel) (by decide +kernel)))
            (@mergeJobs 55 7 6658043 344 9 3
              (@mergeJobs 55 7 6658043 344 8 6 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 55 7 6658043 344 8 7 (by decide +kernel) (by decide +kernel)))))
        (@mergeJobs 55 7 6658043 344 11 1
          (@mergeJobs 55 7 6658043 344 10 2
            (@mergeJobs 55 7 6658043 344 9 4
              (@mergeJobs 55 7 6658043 344 8 8 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 55 7 6658043 344 8 9 (by decide +kernel) (by decide +kernel)))
            (@mergeJobs 55 7 6658043 344 9 5
              (@mergeJobs 55 7 6658043 344 8 10 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 55 7 6658043 344 8 11 (by decide +kernel) (by decide +kernel))))
          (@mergeJobs 55 7 6658043 344 10 3
            (@mergeJobs 55 7 6658043 344 9 6
              (@mergeJobs 55 7 6658043 344 8 12 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 55 7 6658043 344 8 13 (by decide +kernel) (by decide +kernel)))
            (@mergeJobs 55 7 6658043 344 9 7
              (@mergeJobs 55 7 6658043 344 8 14 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 55 7 6658043 344 8 15 (by decide +kernel) (by decide +kernel))))))⟩
  · exact ⟨7,10568984,544,by decide,by decide,
      (@mergeJobs 56 7 10568984 544 12 0
        (@mergeJobs 56 7 10568984 544 11 0
          (@mergeJobs 56 7 10568984 544 10 0
            (@mergeJobs 56 7 10568984 544 9 0
              (@mergeJobs 56 7 10568984 544 8 0 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 56 7 10568984 544 8 1 (by decide +kernel) (by decide +kernel)))
            (@mergeJobs 56 7 10568984 544 9 1
              (@mergeJobs 56 7 10568984 544 8 2 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 56 7 10568984 544 8 3 (by decide +kernel) (by decide +kernel))))
          (@mergeJobs 56 7 10568984 544 10 1
            (@mergeJobs 56 7 10568984 544 9 2
              (@mergeJobs 56 7 10568984 544 8 4 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 56 7 10568984 544 8 5 (by decide +kernel) (by decide +kernel)))
            (@mergeJobs 56 7 10568984 544 9 3
              (@mergeJobs 56 7 10568984 544 8 6 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 56 7 10568984 544 8 7 (by decide +kernel) (by decide +kernel)))))
        (@mergeJobs 56 7 10568984 544 11 1
          (@mergeJobs 56 7 10568984 544 10 2
            (@mergeJobs 56 7 10568984 544 9 4
              (@mergeJobs 56 7 10568984 544 8 8 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 56 7 10568984 544 8 9 (by decide +kernel) (by decide +kernel)))
            (@mergeJobs 56 7 10568984 544 9 5
              (@mergeJobs 56 7 10568984 544 8 10 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 56 7 10568984 544 8 11 (by decide +kernel) (by decide +kernel))))
          (@mergeJobs 56 7 10568984 544 10 3
            (@mergeJobs 56 7 10568984 544 9 6
              (@mergeJobs 56 7 10568984 544 8 12 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 56 7 10568984 544 8 13 (by decide +kernel) (by decide +kernel)))
            (@mergeJobs 56 7 10568984 544 9 7
              (@mergeJobs 56 7 10568984 544 8 14 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 56 7 10568984 544 8 15 (by decide +kernel) (by decide +kernel))))))⟩

set_option maxRecDepth 4608 in
set_option maxHeartbeats 600000000 in
lemma widthsTo60 (d : ℕ) (lo : 57≤d) (hi : d≤60) :
    ∃ h c w, 0<h ∧ 4*h≤d ∧ job d h c w (2*h-1) 0=true := by
  interval_cases d
  · exact ⟨7,16777216,862,by decide,by decide,
      (@mergeJobs 57 7 16777216 862 12 0
        (@mergeJobs 57 7 16777216 862 11 0
          (@mergeJobs 57 7 16777216 862 10 0
            (@mergeJobs 57 7 16777216 862 9 0
              (@mergeJobs 57 7 16777216 862 8 0
                (@mergeJobs 57 7 16777216 862 7 0 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 57 7 16777216 862 7 1 (by decide +kernel) (by decide +kernel)))
              (@mergeJobs 57 7 16777216 862 8 1
                (@mergeJobs 57 7 16777216 862 7 2 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 57 7 16777216 862 7 3 (by decide +kernel) (by decide +kernel))))
            (@mergeJobs 57 7 16777216 862 9 1
              (@mergeJobs 57 7 16777216 862 8 2
                (@mergeJobs 57 7 16777216 862 7 4 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 57 7 16777216 862 7 5 (by decide +kernel) (by decide +kernel)))
              (@mergeJobs 57 7 16777216 862 8 3
                (@mergeJobs 57 7 16777216 862 7 6 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 57 7 16777216 862 7 7 (by decide +kernel) (by decide +kernel)))))
          (@mergeJobs 57 7 16777216 862 10 1
            (@mergeJobs 57 7 16777216 862 9 2
              (@mergeJobs 57 7 16777216 862 8 4
                (@mergeJobs 57 7 16777216 862 7 8 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 57 7 16777216 862 7 9 (by decide +kernel) (by decide +kernel)))
              (@mergeJobs 57 7 16777216 862 8 5
                (@mergeJobs 57 7 16777216 862 7 10 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 57 7 16777216 862 7 11 (by decide +kernel) (by decide +kernel))))
            (@mergeJobs 57 7 16777216 862 9 3
              (@mergeJobs 57 7 16777216 862 8 6
                (@mergeJobs 57 7 16777216 862 7 12 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 57 7 16777216 862 7 13 (by decide +kernel) (by decide +kernel)))
              (@mergeJobs 57 7 16777216 862 8 7
                (@mergeJobs 57 7 16777216 862 7 14 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 57 7 16777216 862 7 15 (by decide +kernel) (by decide +kernel))))))
        (@mergeJobs 57 7 16777216 862 11 1
          (@mergeJobs 57 7 16777216 862 10 2
            (@mergeJobs 57 7 16777216 862 9 4
              (@mergeJobs 57 7 16777216 862 8 8
                (@mergeJobs 57 7 16777216 862 7 16 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 57 7 16777216 862 7 17 (by decide +kernel) (by decide +kernel)))
              (@mergeJobs 57 7 16777216 862 8 9
                (@mergeJobs 57 7 16777216 862 7 18 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 57 7 16777216 862 7 19 (by decide +kernel) (by decide +kernel))))
            (@mergeJobs 57 7 16777216 862 9 5
              (@mergeJobs 57 7 16777216 862 8 10
                (@mergeJobs 57 7 16777216 862 7 20 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 57 7 16777216 862 7 21 (by decide +kernel) (by decide +kernel)))
              (@mergeJobs 57 7 16777216 862 8 11
                (@mergeJobs 57 7 16777216 862 7 22 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 57 7 16777216 862 7 23 (by decide +kernel) (by decide +kernel)))))
          (@mergeJobs 57 7 16777216 862 10 3
            (@mergeJobs 57 7 16777216 862 9 6
              (@mergeJobs 57 7 16777216 862 8 12
                (@mergeJobs 57 7 16777216 862 7 24 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 57 7 16777216 862 7 25 (by decide +kernel) (by decide +kernel)))
              (@mergeJobs 57 7 16777216 862 8 13
                (@mergeJobs 57 7 16777216 862 7 26 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 57 7 16777216 862 7 27 (by decide +kernel) (by decide +kernel))))
            (@mergeJobs 57 7 16777216 862 9 7
              (@mergeJobs 57 7 16777216 862 8 14
                (@mergeJobs 57 7 16777216 862 7 28 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 57 7 16777216 862 7 29 (by decide +kernel) (by decide +kernel)))
              (@mergeJobs 57 7 16777216 862 8 15
                (@mergeJobs 57 7 16777216 862 7 30 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 57 7 16777216 862 7 31 (by decide +kernel) (by decide +kernel)))))))⟩
  · exact ⟨8,6658043,88,by decide,by decide,
      (@mergeJobs 58 8 6658043 88 14 0
        (@mergeJobs 58 8 6658043 88 13 0
          (@mergeJobs 58 8 6658043 88 12 0
            (@mergeJobs 58 8 6658043 88 11 0
              (@mergeJobs 58 8 6658043 88 10 0 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 58 8 6658043 88 10 1 (by decide +kernel) (by decide +kernel)))
            (@mergeJobs 58 8 6658043 88 11 1
              (@mergeJobs 58 8 6658043 88 10 2 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 58 8 6658043 88 10 3 (by decide +kernel) (by decide +kernel))))
          (@mergeJobs 58 8 6658043 88 12 1
            (@mergeJobs 58 8 6658043 88 11 2
              (@mergeJobs 58 8 6658043 88 10 4 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 58 8 6658043 88 10 5 (by decide +kernel) (by decide +kernel)))
            (@mergeJobs 58 8 6658043 88 11 3
              (@mergeJobs 58 8 6658043 88 10 6 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 58 8 6658043 88 10 7 (by decide +kernel) (by decide +kernel)))))
        (@mergeJobs 58 8 6658043 88 13 1
          (@mergeJobs 58 8 6658043 88 12 2
            (@mergeJobs 58 8 6658043 88 11 4
              (@mergeJobs 58 8 6658043 88 10 8 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 58 8 6658043 88 10 9 (by decide +kernel) (by decide +kernel)))
            (@mergeJobs 58 8 6658043 88 11 5
              (@mergeJobs 58 8 6658043 88 10 10 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 58 8 6658043 88 10 11 (by decide +kernel) (by decide +kernel))))
          (@mergeJobs 58 8 6658043 88 12 3
            (@mergeJobs 58 8 6658043 88 11 6
              (@mergeJobs 58 8 6658043 88 10 12 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 58 8 6658043 88 10 13 (by decide +kernel) (by decide +kernel)))
            (@mergeJobs 58 8 6658043 88 11 7
              (@mergeJobs 58 8 6658043 88 10 14 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 58 8 6658043 88 10 15 (by decide +kernel) (by decide +kernel))))))⟩
  · exact ⟨8,10568984,138,by decide,by decide,
      (@mergeJobs 59 8 10568984 138 14 0
        (@mergeJobs 59 8 10568984 138 13 0
          (@mergeJobs 59 8 10568984 138 12 0
            (@mergeJobs 59 8 10568984 138 11 0
              (@mergeJobs 59 8 10568984 138 10 0 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 59 8 10568984 138 10 1 (by decide +kernel) (by decide +kernel)))
            (@mergeJobs 59 8 10568984 138 11 1
              (@mergeJobs 59 8 10568984 138 10 2 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 59 8 10568984 138 10 3 (by decide +kernel) (by decide +kernel))))
          (@mergeJobs 59 8 10568984 138 12 1
            (@mergeJobs 59 8 10568984 138 11 2
              (@mergeJobs 59 8 10568984 138 10 4 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 59 8 10568984 138 10 5 (by decide +kernel) (by decide +kernel)))
            (@mergeJobs 59 8 10568984 138 11 3
              (@mergeJobs 59 8 10568984 138 10 6 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 59 8 10568984 138 10 7 (by decide +kernel) (by decide +kernel)))))
        (@mergeJobs 59 8 10568984 138 13 1
          (@mergeJobs 59 8 10568984 138 12 2
            (@mergeJobs 59 8 10568984 138 11 4
              (@mergeJobs 59 8 10568984 138 10 8 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 59 8 10568984 138 10 9 (by decide +kernel) (by decide +kernel)))
            (@mergeJobs 59 8 10568984 138 11 5
              (@mergeJobs 59 8 10568984 138 10 10 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 59 8 10568984 138 10 11 (by decide +kernel) (by decide +kernel))))
          (@mergeJobs 59 8 10568984 138 12 3
            (@mergeJobs 59 8 10568984 138 11 6
              (@mergeJobs 59 8 10568984 138 10 12 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 59 8 10568984 138 10 13 (by decide +kernel) (by decide +kernel)))
            (@mergeJobs 59 8 10568984 138 11 7
              (@mergeJobs 59 8 10568984 138 10 14 (by decide +kernel) (by decide +kernel))
              (@mergeJobs 59 8 10568984 138 10 15 (by decide +kernel) (by decide +kernel))))))⟩
  · exact ⟨8,16777216,217,by decide,by decide,
      (@mergeJobs 60 8 16777216 217 14 0
        (@mergeJobs 60 8 16777216 217 13 0
          (@mergeJobs 60 8 16777216 217 12 0
            (@mergeJobs 60 8 16777216 217 11 0
              (@mergeJobs 60 8 16777216 217 10 0
                (@mergeJobs 60 8 16777216 217 9 0 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 60 8 16777216 217 9 1 (by decide +kernel) (by decide +kernel)))
              (@mergeJobs 60 8 16777216 217 10 1
                (@mergeJobs 60 8 16777216 217 9 2 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 60 8 16777216 217 9 3 (by decide +kernel) (by decide +kernel))))
            (@mergeJobs 60 8 16777216 217 11 1
              (@mergeJobs 60 8 16777216 217 10 2
                (@mergeJobs 60 8 16777216 217 9 4 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 60 8 16777216 217 9 5 (by decide +kernel) (by decide +kernel)))
              (@mergeJobs 60 8 16777216 217 10 3
                (@mergeJobs 60 8 16777216 217 9 6 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 60 8 16777216 217 9 7 (by decide +kernel) (by decide +kernel)))))
          (@mergeJobs 60 8 16777216 217 12 1
            (@mergeJobs 60 8 16777216 217 11 2
              (@mergeJobs 60 8 16777216 217 10 4
                (@mergeJobs 60 8 16777216 217 9 8 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 60 8 16777216 217 9 9 (by decide +kernel) (by decide +kernel)))
              (@mergeJobs 60 8 16777216 217 10 5
                (@mergeJobs 60 8 16777216 217 9 10 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 60 8 16777216 217 9 11 (by decide +kernel) (by decide +kernel))))
            (@mergeJobs 60 8 16777216 217 11 3
              (@mergeJobs 60 8 16777216 217 10 6
                (@mergeJobs 60 8 16777216 217 9 12 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 60 8 16777216 217 9 13 (by decide +kernel) (by decide +kernel)))
              (@mergeJobs 60 8 16777216 217 10 7
                (@mergeJobs 60 8 16777216 217 9 14 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 60 8 16777216 217 9 15 (by decide +kernel) (by decide +kernel))))))
        (@mergeJobs 60 8 16777216 217 13 1
          (@mergeJobs 60 8 16777216 217 12 2
            (@mergeJobs 60 8 16777216 217 11 4
              (@mergeJobs 60 8 16777216 217 10 8
                (@mergeJobs 60 8 16777216 217 9 16 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 60 8 16777216 217 9 17 (by decide +kernel) (by decide +kernel)))
              (@mergeJobs 60 8 16777216 217 10 9
                (@mergeJobs 60 8 16777216 217 9 18 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 60 8 16777216 217 9 19 (by decide +kernel) (by decide +kernel))))
            (@mergeJobs 60 8 16777216 217 11 5
              (@mergeJobs 60 8 16777216 217 10 10
                (@mergeJobs 60 8 16777216 217 9 20 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 60 8 16777216 217 9 21 (by decide +kernel) (by decide +kernel)))
              (@mergeJobs 60 8 16777216 217 10 11
                (@mergeJobs 60 8 16777216 217 9 22 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 60 8 16777216 217 9 23 (by decide +kernel) (by decide +kernel)))))
          (@mergeJobs 60 8 16777216 217 12 3
            (@mergeJobs 60 8 16777216 217 11 6
              (@mergeJobs 60 8 16777216 217 10 12
                (@mergeJobs 60 8 16777216 217 9 24 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 60 8 16777216 217 9 25 (by decide +kernel) (by decide +kernel)))
              (@mergeJobs 60 8 16777216 217 10 13
                (@mergeJobs 60 8 16777216 217 9 26 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 60 8 16777216 217 9 27 (by decide +kernel) (by decide +kernel))))
            (@mergeJobs 60 8 16777216 217 11 7
              (@mergeJobs 60 8 16777216 217 10 14
                (@mergeJobs 60 8 16777216 217 9 28 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 60 8 16777216 217 9 29 (by decide +kernel) (by decide +kernel)))
              (@mergeJobs 60 8 16777216 217 10 15
                (@mergeJobs 60 8 16777216 217 9 30 (by decide +kernel) (by decide +kernel))
                (@mergeJobs 60 8 16777216 217 9 31 (by decide +kernel) (by decide +kernel)))))))⟩

set_option maxRecDepth 4608 in
set_option maxHeartbeats 600000000 in
lemma widthsTo62 (d : ℕ) (lo : 61≤d) (hi : d≤62) :
    ∃ h c w, 0<h ∧ 4*h≤d ∧ job d h c w (2*h-1) 0=true := by
  interval_cases d
  · exact ⟨8,26632171,344,by decide,by decide,
      (@mergeJobs 61 8 26632171 344 14 0
        (@mergeJobs 61 8 26632171 344 13 0
          (@mergeJobs 61 8 26632171 344 12 0
            (@mergeJobs 61 8 26632171 344 11 0
              (@mergeJobs 61 8 26632171 344 10 0
                (@mergeJobs 61 8 26632171 344 9 0
                  (@mergeJobs 61 8 26632171 344 8 0 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 1 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 61 8 26632171 344 9 1
                  (@mergeJobs 61 8 26632171 344 8 2 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 3 (by decide +kernel) (by decide +kernel))))
              (@mergeJobs 61 8 26632171 344 10 1
                (@mergeJobs 61 8 26632171 344 9 2
                  (@mergeJobs 61 8 26632171 344 8 4 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 5 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 61 8 26632171 344 9 3
                  (@mergeJobs 61 8 26632171 344 8 6 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 7 (by decide +kernel) (by decide +kernel)))))
            (@mergeJobs 61 8 26632171 344 11 1
              (@mergeJobs 61 8 26632171 344 10 2
                (@mergeJobs 61 8 26632171 344 9 4
                  (@mergeJobs 61 8 26632171 344 8 8 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 9 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 61 8 26632171 344 9 5
                  (@mergeJobs 61 8 26632171 344 8 10 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 11 (by decide +kernel) (by decide +kernel))))
              (@mergeJobs 61 8 26632171 344 10 3
                (@mergeJobs 61 8 26632171 344 9 6
                  (@mergeJobs 61 8 26632171 344 8 12 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 13 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 61 8 26632171 344 9 7
                  (@mergeJobs 61 8 26632171 344 8 14 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 15 (by decide +kernel) (by decide +kernel))))))
          (@mergeJobs 61 8 26632171 344 12 1
            (@mergeJobs 61 8 26632171 344 11 2
              (@mergeJobs 61 8 26632171 344 10 4
                (@mergeJobs 61 8 26632171 344 9 8
                  (@mergeJobs 61 8 26632171 344 8 16 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 17 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 61 8 26632171 344 9 9
                  (@mergeJobs 61 8 26632171 344 8 18 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 19 (by decide +kernel) (by decide +kernel))))
              (@mergeJobs 61 8 26632171 344 10 5
                (@mergeJobs 61 8 26632171 344 9 10
                  (@mergeJobs 61 8 26632171 344 8 20 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 21 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 61 8 26632171 344 9 11
                  (@mergeJobs 61 8 26632171 344 8 22 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 23 (by decide +kernel) (by decide +kernel)))))
            (@mergeJobs 61 8 26632171 344 11 3
              (@mergeJobs 61 8 26632171 344 10 6
                (@mergeJobs 61 8 26632171 344 9 12
                  (@mergeJobs 61 8 26632171 344 8 24 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 25 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 61 8 26632171 344 9 13
                  (@mergeJobs 61 8 26632171 344 8 26 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 27 (by decide +kernel) (by decide +kernel))))
              (@mergeJobs 61 8 26632171 344 10 7
                (@mergeJobs 61 8 26632171 344 9 14
                  (@mergeJobs 61 8 26632171 344 8 28 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 29 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 61 8 26632171 344 9 15
                  (@mergeJobs 61 8 26632171 344 8 30 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 31 (by decide +kernel) (by decide +kernel)))))))
        (@mergeJobs 61 8 26632171 344 13 1
          (@mergeJobs 61 8 26632171 344 12 2
            (@mergeJobs 61 8 26632171 344 11 4
              (@mergeJobs 61 8 26632171 344 10 8
                (@mergeJobs 61 8 26632171 344 9 16
                  (@mergeJobs 61 8 26632171 344 8 32 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 33 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 61 8 26632171 344 9 17
                  (@mergeJobs 61 8 26632171 344 8 34 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 35 (by decide +kernel) (by decide +kernel))))
              (@mergeJobs 61 8 26632171 344 10 9
                (@mergeJobs 61 8 26632171 344 9 18
                  (@mergeJobs 61 8 26632171 344 8 36 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 37 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 61 8 26632171 344 9 19
                  (@mergeJobs 61 8 26632171 344 8 38 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 39 (by decide +kernel) (by decide +kernel)))))
            (@mergeJobs 61 8 26632171 344 11 5
              (@mergeJobs 61 8 26632171 344 10 10
                (@mergeJobs 61 8 26632171 344 9 20
                  (@mergeJobs 61 8 26632171 344 8 40 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 41 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 61 8 26632171 344 9 21
                  (@mergeJobs 61 8 26632171 344 8 42 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 43 (by decide +kernel) (by decide +kernel))))
              (@mergeJobs 61 8 26632171 344 10 11
                (@mergeJobs 61 8 26632171 344 9 22
                  (@mergeJobs 61 8 26632171 344 8 44 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 45 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 61 8 26632171 344 9 23
                  (@mergeJobs 61 8 26632171 344 8 46 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 47 (by decide +kernel) (by decide +kernel))))))
          (@mergeJobs 61 8 26632171 344 12 3
            (@mergeJobs 61 8 26632171 344 11 6
              (@mergeJobs 61 8 26632171 344 10 12
                (@mergeJobs 61 8 26632171 344 9 24
                  (@mergeJobs 61 8 26632171 344 8 48 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 49 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 61 8 26632171 344 9 25
                  (@mergeJobs 61 8 26632171 344 8 50 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 51 (by decide +kernel) (by decide +kernel))))
              (@mergeJobs 61 8 26632171 344 10 13
                (@mergeJobs 61 8 26632171 344 9 26
                  (@mergeJobs 61 8 26632171 344 8 52 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 53 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 61 8 26632171 344 9 27
                  (@mergeJobs 61 8 26632171 344 8 54 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 55 (by decide +kernel) (by decide +kernel)))))
            (@mergeJobs 61 8 26632171 344 11 7
              (@mergeJobs 61 8 26632171 344 10 14
                (@mergeJobs 61 8 26632171 344 9 28
                  (@mergeJobs 61 8 26632171 344 8 56 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 57 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 61 8 26632171 344 9 29
                  (@mergeJobs 61 8 26632171 344 8 58 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 59 (by decide +kernel) (by decide +kernel))))
              (@mergeJobs 61 8 26632171 344 10 15
                (@mergeJobs 61 8 26632171 344 9 30
                  (@mergeJobs 61 8 26632171 344 8 60 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 61 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 61 8 26632171 344 9 31
                  (@mergeJobs 61 8 26632171 344 8 62 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 61 8 26632171 344 8 63 (by decide +kernel) (by decide +kernel))))))))⟩
  · exact ⟨8,42275936,544,by decide,by decide,
      (@mergeJobs 62 8 42275936 544 14 0
        (@mergeJobs 62 8 42275936 544 13 0
          (@mergeJobs 62 8 42275936 544 12 0
            (@mergeJobs 62 8 42275936 544 11 0
              (@mergeJobs 62 8 42275936 544 10 0
                (@mergeJobs 62 8 42275936 544 9 0
                  (@mergeJobs 62 8 42275936 544 8 0 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 1 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 62 8 42275936 544 9 1
                  (@mergeJobs 62 8 42275936 544 8 2 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 3 (by decide +kernel) (by decide +kernel))))
              (@mergeJobs 62 8 42275936 544 10 1
                (@mergeJobs 62 8 42275936 544 9 2
                  (@mergeJobs 62 8 42275936 544 8 4 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 5 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 62 8 42275936 544 9 3
                  (@mergeJobs 62 8 42275936 544 8 6 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 7 (by decide +kernel) (by decide +kernel)))))
            (@mergeJobs 62 8 42275936 544 11 1
              (@mergeJobs 62 8 42275936 544 10 2
                (@mergeJobs 62 8 42275936 544 9 4
                  (@mergeJobs 62 8 42275936 544 8 8 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 9 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 62 8 42275936 544 9 5
                  (@mergeJobs 62 8 42275936 544 8 10 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 11 (by decide +kernel) (by decide +kernel))))
              (@mergeJobs 62 8 42275936 544 10 3
                (@mergeJobs 62 8 42275936 544 9 6
                  (@mergeJobs 62 8 42275936 544 8 12 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 13 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 62 8 42275936 544 9 7
                  (@mergeJobs 62 8 42275936 544 8 14 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 15 (by decide +kernel) (by decide +kernel))))))
          (@mergeJobs 62 8 42275936 544 12 1
            (@mergeJobs 62 8 42275936 544 11 2
              (@mergeJobs 62 8 42275936 544 10 4
                (@mergeJobs 62 8 42275936 544 9 8
                  (@mergeJobs 62 8 42275936 544 8 16 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 17 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 62 8 42275936 544 9 9
                  (@mergeJobs 62 8 42275936 544 8 18 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 19 (by decide +kernel) (by decide +kernel))))
              (@mergeJobs 62 8 42275936 544 10 5
                (@mergeJobs 62 8 42275936 544 9 10
                  (@mergeJobs 62 8 42275936 544 8 20 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 21 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 62 8 42275936 544 9 11
                  (@mergeJobs 62 8 42275936 544 8 22 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 23 (by decide +kernel) (by decide +kernel)))))
            (@mergeJobs 62 8 42275936 544 11 3
              (@mergeJobs 62 8 42275936 544 10 6
                (@mergeJobs 62 8 42275936 544 9 12
                  (@mergeJobs 62 8 42275936 544 8 24 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 25 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 62 8 42275936 544 9 13
                  (@mergeJobs 62 8 42275936 544 8 26 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 27 (by decide +kernel) (by decide +kernel))))
              (@mergeJobs 62 8 42275936 544 10 7
                (@mergeJobs 62 8 42275936 544 9 14
                  (@mergeJobs 62 8 42275936 544 8 28 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 29 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 62 8 42275936 544 9 15
                  (@mergeJobs 62 8 42275936 544 8 30 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 31 (by decide +kernel) (by decide +kernel)))))))
        (@mergeJobs 62 8 42275936 544 13 1
          (@mergeJobs 62 8 42275936 544 12 2
            (@mergeJobs 62 8 42275936 544 11 4
              (@mergeJobs 62 8 42275936 544 10 8
                (@mergeJobs 62 8 42275936 544 9 16
                  (@mergeJobs 62 8 42275936 544 8 32 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 33 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 62 8 42275936 544 9 17
                  (@mergeJobs 62 8 42275936 544 8 34 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 35 (by decide +kernel) (by decide +kernel))))
              (@mergeJobs 62 8 42275936 544 10 9
                (@mergeJobs 62 8 42275936 544 9 18
                  (@mergeJobs 62 8 42275936 544 8 36 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 37 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 62 8 42275936 544 9 19
                  (@mergeJobs 62 8 42275936 544 8 38 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 39 (by decide +kernel) (by decide +kernel)))))
            (@mergeJobs 62 8 42275936 544 11 5
              (@mergeJobs 62 8 42275936 544 10 10
                (@mergeJobs 62 8 42275936 544 9 20
                  (@mergeJobs 62 8 42275936 544 8 40 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 41 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 62 8 42275936 544 9 21
                  (@mergeJobs 62 8 42275936 544 8 42 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 43 (by decide +kernel) (by decide +kernel))))
              (@mergeJobs 62 8 42275936 544 10 11
                (@mergeJobs 62 8 42275936 544 9 22
                  (@mergeJobs 62 8 42275936 544 8 44 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 45 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 62 8 42275936 544 9 23
                  (@mergeJobs 62 8 42275936 544 8 46 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 47 (by decide +kernel) (by decide +kernel))))))
          (@mergeJobs 62 8 42275936 544 12 3
            (@mergeJobs 62 8 42275936 544 11 6
              (@mergeJobs 62 8 42275936 544 10 12
                (@mergeJobs 62 8 42275936 544 9 24
                  (@mergeJobs 62 8 42275936 544 8 48 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 49 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 62 8 42275936 544 9 25
                  (@mergeJobs 62 8 42275936 544 8 50 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 51 (by decide +kernel) (by decide +kernel))))
              (@mergeJobs 62 8 42275936 544 10 13
                (@mergeJobs 62 8 42275936 544 9 26
                  (@mergeJobs 62 8 42275936 544 8 52 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 53 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 62 8 42275936 544 9 27
                  (@mergeJobs 62 8 42275936 544 8 54 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 55 (by decide +kernel) (by decide +kernel)))))
            (@mergeJobs 62 8 42275936 544 11 7
              (@mergeJobs 62 8 42275936 544 10 14
                (@mergeJobs 62 8 42275936 544 9 28
                  (@mergeJobs 62 8 42275936 544 8 56 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 57 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 62 8 42275936 544 9 29
                  (@mergeJobs 62 8 42275936 544 8 58 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 59 (by decide +kernel) (by decide +kernel))))
              (@mergeJobs 62 8 42275936 544 10 15
                (@mergeJobs 62 8 42275936 544 9 30
                  (@mergeJobs 62 8 42275936 544 8 60 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 61 (by decide +kernel) (by decide +kernel)))
                (@mergeJobs 62 8 42275936 544 9 31
                  (@mergeJobs 62 8 42275936 544 8 62 (by decide +kernel) (by decide +kernel))
                  (@mergeJobs 62 8 42275936 544 8 63 (by decide +kernel) (by decide +kernel))))))))⟩

set_option maxRecDepth 4608 in
set_option maxHeartbeats 600000000 in
lemma widthsTo63 (d : ℕ) (lo : 63≤d) (hi : d≤63) :
    ∃ h c w, 0<h ∧ 4*h≤d ∧ job d h c w (2*h-1) 0=true := by
  interval_cases d
  · exact ⟨8,67108864,862,by decide,by decide,
      (@mergeJobs 63 8 67108864 862 14 0
        (@mergeJobs 63 8 67108864 862 13 0
          (@mergeJobs 63 8 67108864 862 12 0
            (@mergeJobs 63 8 67108864 862 11 0
              (@mergeJobs 63 8 67108864 862 10 0
                (@mergeJobs 63 8 67108864 862 9 0
                  (@mergeJobs 63 8 67108864 862 8 0
                    (@mergeJobs 63 8 67108864 862 7 0 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 1 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 1
                    (@mergeJobs 63 8 67108864 862 7 2 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 3 (by decide +kernel) (by decide +kernel))))
                (@mergeJobs 63 8 67108864 862 9 1
                  (@mergeJobs 63 8 67108864 862 8 2
                    (@mergeJobs 63 8 67108864 862 7 4 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 5 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 3
                    (@mergeJobs 63 8 67108864 862 7 6 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 7 (by decide +kernel) (by decide +kernel)))))
              (@mergeJobs 63 8 67108864 862 10 1
                (@mergeJobs 63 8 67108864 862 9 2
                  (@mergeJobs 63 8 67108864 862 8 4
                    (@mergeJobs 63 8 67108864 862 7 8 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 9 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 5
                    (@mergeJobs 63 8 67108864 862 7 10 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 11 (by decide +kernel) (by decide +kernel))))
                (@mergeJobs 63 8 67108864 862 9 3
                  (@mergeJobs 63 8 67108864 862 8 6
                    (@mergeJobs 63 8 67108864 862 7 12 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 13 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 7
                    (@mergeJobs 63 8 67108864 862 7 14 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 15 (by decide +kernel) (by decide +kernel))))))
            (@mergeJobs 63 8 67108864 862 11 1
              (@mergeJobs 63 8 67108864 862 10 2
                (@mergeJobs 63 8 67108864 862 9 4
                  (@mergeJobs 63 8 67108864 862 8 8
                    (@mergeJobs 63 8 67108864 862 7 16 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 17 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 9
                    (@mergeJobs 63 8 67108864 862 7 18 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 19 (by decide +kernel) (by decide +kernel))))
                (@mergeJobs 63 8 67108864 862 9 5
                  (@mergeJobs 63 8 67108864 862 8 10
                    (@mergeJobs 63 8 67108864 862 7 20 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 21 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 11
                    (@mergeJobs 63 8 67108864 862 7 22 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 23 (by decide +kernel) (by decide +kernel)))))
              (@mergeJobs 63 8 67108864 862 10 3
                (@mergeJobs 63 8 67108864 862 9 6
                  (@mergeJobs 63 8 67108864 862 8 12
                    (@mergeJobs 63 8 67108864 862 7 24 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 25 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 13
                    (@mergeJobs 63 8 67108864 862 7 26 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 27 (by decide +kernel) (by decide +kernel))))
                (@mergeJobs 63 8 67108864 862 9 7
                  (@mergeJobs 63 8 67108864 862 8 14
                    (@mergeJobs 63 8 67108864 862 7 28 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 29 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 15
                    (@mergeJobs 63 8 67108864 862 7 30 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 31 (by decide +kernel) (by decide +kernel)))))))
          (@mergeJobs 63 8 67108864 862 12 1
            (@mergeJobs 63 8 67108864 862 11 2
              (@mergeJobs 63 8 67108864 862 10 4
                (@mergeJobs 63 8 67108864 862 9 8
                  (@mergeJobs 63 8 67108864 862 8 16
                    (@mergeJobs 63 8 67108864 862 7 32 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 33 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 17
                    (@mergeJobs 63 8 67108864 862 7 34 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 35 (by decide +kernel) (by decide +kernel))))
                (@mergeJobs 63 8 67108864 862 9 9
                  (@mergeJobs 63 8 67108864 862 8 18
                    (@mergeJobs 63 8 67108864 862 7 36 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 37 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 19
                    (@mergeJobs 63 8 67108864 862 7 38 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 39 (by decide +kernel) (by decide +kernel)))))
              (@mergeJobs 63 8 67108864 862 10 5
                (@mergeJobs 63 8 67108864 862 9 10
                  (@mergeJobs 63 8 67108864 862 8 20
                    (@mergeJobs 63 8 67108864 862 7 40 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 41 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 21
                    (@mergeJobs 63 8 67108864 862 7 42 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 43 (by decide +kernel) (by decide +kernel))))
                (@mergeJobs 63 8 67108864 862 9 11
                  (@mergeJobs 63 8 67108864 862 8 22
                    (@mergeJobs 63 8 67108864 862 7 44 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 45 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 23
                    (@mergeJobs 63 8 67108864 862 7 46 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 47 (by decide +kernel) (by decide +kernel))))))
            (@mergeJobs 63 8 67108864 862 11 3
              (@mergeJobs 63 8 67108864 862 10 6
                (@mergeJobs 63 8 67108864 862 9 12
                  (@mergeJobs 63 8 67108864 862 8 24
                    (@mergeJobs 63 8 67108864 862 7 48 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 49 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 25
                    (@mergeJobs 63 8 67108864 862 7 50 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 51 (by decide +kernel) (by decide +kernel))))
                (@mergeJobs 63 8 67108864 862 9 13
                  (@mergeJobs 63 8 67108864 862 8 26
                    (@mergeJobs 63 8 67108864 862 7 52 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 53 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 27
                    (@mergeJobs 63 8 67108864 862 7 54 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 55 (by decide +kernel) (by decide +kernel)))))
              (@mergeJobs 63 8 67108864 862 10 7
                (@mergeJobs 63 8 67108864 862 9 14
                  (@mergeJobs 63 8 67108864 862 8 28
                    (@mergeJobs 63 8 67108864 862 7 56 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 57 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 29
                    (@mergeJobs 63 8 67108864 862 7 58 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 59 (by decide +kernel) (by decide +kernel))))
                (@mergeJobs 63 8 67108864 862 9 15
                  (@mergeJobs 63 8 67108864 862 8 30
                    (@mergeJobs 63 8 67108864 862 7 60 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 61 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 31
                    (@mergeJobs 63 8 67108864 862 7 62 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 63 (by decide +kernel) (by decide +kernel))))))))
        (@mergeJobs 63 8 67108864 862 13 1
          (@mergeJobs 63 8 67108864 862 12 2
            (@mergeJobs 63 8 67108864 862 11 4
              (@mergeJobs 63 8 67108864 862 10 8
                (@mergeJobs 63 8 67108864 862 9 16
                  (@mergeJobs 63 8 67108864 862 8 32
                    (@mergeJobs 63 8 67108864 862 7 64 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 65 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 33
                    (@mergeJobs 63 8 67108864 862 7 66 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 67 (by decide +kernel) (by decide +kernel))))
                (@mergeJobs 63 8 67108864 862 9 17
                  (@mergeJobs 63 8 67108864 862 8 34
                    (@mergeJobs 63 8 67108864 862 7 68 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 69 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 35
                    (@mergeJobs 63 8 67108864 862 7 70 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 71 (by decide +kernel) (by decide +kernel)))))
              (@mergeJobs 63 8 67108864 862 10 9
                (@mergeJobs 63 8 67108864 862 9 18
                  (@mergeJobs 63 8 67108864 862 8 36
                    (@mergeJobs 63 8 67108864 862 7 72 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 73 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 37
                    (@mergeJobs 63 8 67108864 862 7 74 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 75 (by decide +kernel) (by decide +kernel))))
                (@mergeJobs 63 8 67108864 862 9 19
                  (@mergeJobs 63 8 67108864 862 8 38
                    (@mergeJobs 63 8 67108864 862 7 76 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 77 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 39
                    (@mergeJobs 63 8 67108864 862 7 78 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 79 (by decide +kernel) (by decide +kernel))))))
            (@mergeJobs 63 8 67108864 862 11 5
              (@mergeJobs 63 8 67108864 862 10 10
                (@mergeJobs 63 8 67108864 862 9 20
                  (@mergeJobs 63 8 67108864 862 8 40
                    (@mergeJobs 63 8 67108864 862 7 80 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 81 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 41
                    (@mergeJobs 63 8 67108864 862 7 82 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 83 (by decide +kernel) (by decide +kernel))))
                (@mergeJobs 63 8 67108864 862 9 21
                  (@mergeJobs 63 8 67108864 862 8 42
                    (@mergeJobs 63 8 67108864 862 7 84 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 85 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 43
                    (@mergeJobs 63 8 67108864 862 7 86 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 87 (by decide +kernel) (by decide +kernel)))))
              (@mergeJobs 63 8 67108864 862 10 11
                (@mergeJobs 63 8 67108864 862 9 22
                  (@mergeJobs 63 8 67108864 862 8 44
                    (@mergeJobs 63 8 67108864 862 7 88 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 89 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 45
                    (@mergeJobs 63 8 67108864 862 7 90 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 91 (by decide +kernel) (by decide +kernel))))
                (@mergeJobs 63 8 67108864 862 9 23
                  (@mergeJobs 63 8 67108864 862 8 46
                    (@mergeJobs 63 8 67108864 862 7 92 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 93 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 47
                    (@mergeJobs 63 8 67108864 862 7 94 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 95 (by decide +kernel) (by decide +kernel)))))))
          (@mergeJobs 63 8 67108864 862 12 3
            (@mergeJobs 63 8 67108864 862 11 6
              (@mergeJobs 63 8 67108864 862 10 12
                (@mergeJobs 63 8 67108864 862 9 24
                  (@mergeJobs 63 8 67108864 862 8 48
                    (@mergeJobs 63 8 67108864 862 7 96 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 97 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 49
                    (@mergeJobs 63 8 67108864 862 7 98 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 99 (by decide +kernel) (by decide +kernel))))
                (@mergeJobs 63 8 67108864 862 9 25
                  (@mergeJobs 63 8 67108864 862 8 50
                    (@mergeJobs 63 8 67108864 862 7 100 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 101 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 51
                    (@mergeJobs 63 8 67108864 862 7 102 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 103 (by decide +kernel) (by decide +kernel)))))
              (@mergeJobs 63 8 67108864 862 10 13
                (@mergeJobs 63 8 67108864 862 9 26
                  (@mergeJobs 63 8 67108864 862 8 52
                    (@mergeJobs 63 8 67108864 862 7 104 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 105 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 53
                    (@mergeJobs 63 8 67108864 862 7 106 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 107 (by decide +kernel) (by decide +kernel))))
                (@mergeJobs 63 8 67108864 862 9 27
                  (@mergeJobs 63 8 67108864 862 8 54
                    (@mergeJobs 63 8 67108864 862 7 108 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 109 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 55
                    (@mergeJobs 63 8 67108864 862 7 110 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 111 (by decide +kernel) (by decide +kernel))))))
            (@mergeJobs 63 8 67108864 862 11 7
              (@mergeJobs 63 8 67108864 862 10 14
                (@mergeJobs 63 8 67108864 862 9 28
                  (@mergeJobs 63 8 67108864 862 8 56
                    (@mergeJobs 63 8 67108864 862 7 112 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 113 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 57
                    (@mergeJobs 63 8 67108864 862 7 114 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 115 (by decide +kernel) (by decide +kernel))))
                (@mergeJobs 63 8 67108864 862 9 29
                  (@mergeJobs 63 8 67108864 862 8 58
                    (@mergeJobs 63 8 67108864 862 7 116 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 117 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 59
                    (@mergeJobs 63 8 67108864 862 7 118 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 119 (by decide +kernel) (by decide +kernel)))))
              (@mergeJobs 63 8 67108864 862 10 15
                (@mergeJobs 63 8 67108864 862 9 30
                  (@mergeJobs 63 8 67108864 862 8 60
                    (@mergeJobs 63 8 67108864 862 7 120 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 121 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 61
                    (@mergeJobs 63 8 67108864 862 7 122 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 123 (by decide +kernel) (by decide +kernel))))
                (@mergeJobs 63 8 67108864 862 9 31
                  (@mergeJobs 63 8 67108864 862 8 62
                    (@mergeJobs 63 8 67108864 862 7 124 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 125 (by decide +kernel) (by decide +kernel)))
                  (@mergeJobs 63 8 67108864 862 8 63
                    (@mergeJobs 63 8 67108864 862 7 126 (by decide +kernel) (by decide +kernel))
                    (@mergeJobs 63 8 67108864 862 7 127 (by decide +kernel) (by decide +kernel)))))))))⟩

theorem widths (d : ℕ) (lo : 10≤d) (hi : d≤63) :
    ∃ h c w, 0<h ∧ 4*h≤d ∧ job d h c w (2*h-1) 0=true := by
  by_cases h56 : d≤56
  · exact widthsTo56 d (by omega) h56
  by_cases h60 : d≤60
  · exact widthsTo60 d (by omega) h60
  by_cases h62 : d≤62
  · exact widthsTo62 d (by omega) h62
  exact widthsTo63 d (by omega) hi

theorem classification {r : ℕ} (lt : r<4^21) (pal : IsBase4Palindrome (r^3)) :
    r=0 ∨ r=1 ∨ ∃ k : ℕ, 1≤k ∧ k≤20 ∧ r=4^k+1 :=
  below_limit widths lt pal

end PalCube

theorem OMA.solution : OMA.R_oeis_a263613_R1_H1_R1.H1 := by
  exact PalCube.classified PalCube.widths
