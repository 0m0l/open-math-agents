import OMAReductions.R_oeis_a320422_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Odd polygon medians: nonconcurrence when 3 does not divide the order

The projective formulation is due to @i-qedaudit; this is the first
determinant step in the reduction by @treybeathard-jpg. The original
polygon question is Thomas Young's (OEIS A320422), and the formal polygon
definitions are by @prbuckley.

Outline:
* Work in the integral cyclotomic ring, with the square substitution
  and a residue map in characteristic two injective on the original roots.
* If all three reflected endpoints are distinct, use Newton identities
  for six trace arguments and their reciprocals. Only the unit exponents
  1, 3, 9 are needed. A Vandermonde argument proves even multiplicity
  and leaves only four pairing patterns up to cyclic order.
* Two patterns collapse directly. For the other two, use divided
  differences at the exact integral arguments before reducing modulo 2.
* Three coincident reflected endpoints force 3 to divide the order.
  Two coincident endpoints force either all three or a mixed configuration;
  the latter is excluded using two divided differences and cubing.
* The numerical witnesses are polynomial coefficients. Packed and Triple
  prove the arithmetic correctness of rectangular coefficient evaluation
  modulo powers of two, with bounds checked by kernel reduction. No
  factor is divided out before its nonvanishing has been proved.
-/

/- Triple -/
namespace Young320.Triple
open Finset

def ones (n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 28 n)) 1) 268435455

def pack : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => 2^28 * pack n (fun i => f (i+1)) + f 0

def Fits (n : Nat) (f : Nat → Nat) := ∀ i< n, f i < 2^28

theorem pack_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i< n, f i=g i) :
    pack n f=pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,h 0 (by omega),ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1))
      (fun i hi => h (i+1) (by omega))]

theorem pack_add (n : Nat) (f g : Nat → Nat) :
    pack n f + pack n g = pack n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun i => f (i+1)) (fun i => g (i+1))
    rw [pack,pack,pack,←e,Nat.mul_add]
    omega

theorem pack_scale (n c : Nat) (f : Nat → Nat) :
    c * pack n f = pack n (fun i => c*f i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack,Nat.mul_add,Nat.mul_left_comm c,ih]

theorem pack_sub {n : Nat} {f g : Nat → Nat} (h : ∀ i< n, g i ≤ f i) :
    pack n f - pack n g = pack n (fun i => f i - g i) := by
  have e : pack n (fun i => f i-g i) + pack n g = pack n f := by
    rw [pack_add]
    exact pack_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

theorem pack_zero (n : Nat) : pack n (fun _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,ih,Nat.mul_zero,Nat.add_zero]

theorem ones_eq (n : Nat) : ones n = pack n (fun _ => 1) := by
  have e : 2^(28*n) = 268435455 * pack n (fun _ => 1) + 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,Nat.pow_add,ih,pack]
      omega
  change ((1 <<< (28*n))-1)/268435455=_
  rw [Nat.shiftLeft_eq,Nat.one_mul,e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem pack_const (n c : Nat) : c*ones n=pack n (fun _ => c) := by
  rw [ones_eq,pack_scale]
  exact pack_congr (fun _ _ => Nat.mul_one _)

theorem pack_bit {n : Nat} {f : Nat → Nat} (h : Fits n f) (i : Nat)
    {j : Nat} (hj : j<28) :
    (pack n f).testBit (i*28+j) = if i< n then (f i).testBit j else false := by
  induction n generalizing f i with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_two_pow_mul_add _ (h 0 (by omega))]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [if_neg (by omega),show i.succ*28+j-28=i*28+j by omega]
      have h' : Fits n (fun i => f (i+1)) := fun i hi => h (i+1) (by omega)
      rw [ih h']
      simp only [Nat.succ_lt_succ_iff]

theorem bits_ext {x y : Nat} (h : ∀ i j : Nat, j<28 →
    x.testBit (i*28+j)=y.testBit (i*28+j)) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro z
  have e := h (z/28) (z%28) (by omega)
  rwa [Nat.div_add_mod'] at e

theorem pack_inj {n : Nat} {f g : Nat → Nat} (hf : Fits n f) (hg : Fits n g)
    (e : pack n f=pack n g) {i : Nat} (hi : i< n) : f i=g i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<28
  · have e' := congrArg (fun x : Nat => x.testBit (i*28+j)) e
    simpa only [pack_bit hf i h, pack_bit hg i h,if_pos hi] using e'
  · have hh : (2:Nat)^28 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hf i hi) hh),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hg i hi) hh)]

theorem pack_shift {n k b : Nat} {f : Nat → Nat} (hf : Fits n f) (h : k+b ≤ 28) :
    ((pack n f >>> k) &&& ((2^b-1)*ones n)) =
      pack n (fun i => (f i >>> k)%2^b) := by
  have hb : (2:Nat)^b ≤ 2^28 := Nat.pow_le_pow_right (by decide) (by omega)
  have hb' := Nat.two_pow_pos b
  have h₁ : Fits n (fun _ => 2^b-1) := fun _ _ => by change 2^b-1<2^28; omega
  have h₂ : Fits n (fun i => (f i >>> k)%2^b) := fun _ _ =>
    Nat.lt_of_lt_of_le (Nat.mod_lt _ hb') hb
  rw [pack_const]
  apply bits_ext
  intro i j hj
  rw [Nat.testBit_and,Nat.testBit_shiftRight,pack_bit h₁ i hj,pack_bit h₂ i hj]
  by_cases hi : i< n
  · rw [if_pos hi,if_pos hi,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
    by_cases hj' : j< b
    · rw [show k+(i*28+j)=i*28+(k+j) by omega,pack_bit hf i (by omega),if_pos hi,
        Nat.testBit_shiftRight,decide_eq_true hj',Bool.true_and,Bool.and_true]
    · simp [hj']
  · simp [hi]

theorem pack_lt {n : ℕ} {f : ℕ → ℕ} (hf : Fits n f) :
    pack n f < 2^(28*n) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (f:=fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    have h₀ := hf 0 (by omega)
    rw [pack,Nat.mul_succ,Nat.pow_add]
    omega

theorem pack_sum (n : ℕ) (f : ℕ → ℕ) :
    pack n f = ∑ i ∈ range n, f i*2^(28*i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,ih,Finset.sum_range_succ',Finset.mul_sum]
    apply congrArg₂ Nat.add
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.mul_succ,Nat.pow_add]
      rw [Nat.mul_comm (2^28),Nat.mul_assoc]
    · simp

theorem represent {x n : ℕ} (h : x < 2^(28*n)) :
    ∃ f : ℕ → ℕ, Fits n f ∧ pack n f=x := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => 0,fun _ h => by omega,?_⟩
    simp [pack] at h ⊢
    omega
  | succ n ih =>
    have hi : x / 2^28 < 2^(28*n) := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0<(2:ℕ)^28)]
      rwa [Nat.mul_succ,Nat.pow_add] at h
    obtain ⟨f,hf,he⟩ := ih hi
    let g : ℕ → ℕ := fun i => if i=0 then x%2^28 else f (i-1)
    refine ⟨g,?_,?_⟩
    · rintro (_|i) hi
      · simp only [g,if_true]; omega
      · simpa only [g, Nat.succ_ne_zero,if_false,Nat.succ_sub_one] using hf i (by omega)
    · rw [pack]
      simp only [g,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,if_true,he]
      omega

def mask : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (Nat.shiftLeft (mask n) 1792) (Nat.mul 31 (ones 32))

theorem mask_zero {n i j : ℕ} (h : i%64 ≥ 32 ∨ i/64 ≥ n) (hj : j<28) :
    (mask n).testBit (i*28+j) = false := by
  have hf : Fits 32 (fun _ => 31) := fun _ _ => by change 31 < (2:ℕ)^28; decide
  have hb : 31 * ones 32 < 2^(28*64) := by
    rw [pack_const]
    exact (pack_lt hf).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  induction n generalizing i with
  | zero => simp [mask]
  | succ n ih =>
    change (((mask n <<< 1792) + 31 * ones 32).testBit _) = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm (mask n),Nat.testBit_two_pow_mul_add _ hb]
    by_cases hi : i<64
    · rw [if_pos (by omega),pack_const,pack_bit hf i hj,if_neg (by omega)]
    · rw [if_neg (by omega),show i*28+j-28*64=(i-64)*28+j by omega]
      exact ih (by omega)

theorem mask_lt (n : ℕ) : mask n < 2^(28*(64*n)) := by
  have hf : Fits 32 (fun _ => 31) := fun _ _ => by change 31 < (2:ℕ)^28; decide
  have hb : 31 * ones 32 < 2^(28*64) := by
    rw [pack_const]
    exact (pack_lt hf).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    change (mask n <<< 1792) + 31 * ones 32 < _
    rw [Nat.shiftLeft_eq,Nat.mul_succ,Nat.mul_add,Nat.pow_add]
    exact (Nat.add_lt_add_left hb _).trans_le (by
      rw [←Nat.succ_mul]
      exact Nat.mul_le_mul_right _ ih)

def block : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (Nat.shiftLeft (block n) 114688) (mask 32)

theorem block_zero {n i j : ℕ} (h : i%64 ≥32 ∨ i%4096 ≥2048 ∨ i/4096 ≥ n)
    (hj : j<28) : (block n).testBit (i*28+j) = false := by
  have hb : mask 32 < 2^(28*4096) :=
    (mask_lt 32).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  induction n generalizing i with
  | zero => simp [block]
  | succ n ih =>
    change (((block n <<< 114688) + mask 32).testBit _) = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm (block n),Nat.testBit_two_pow_mul_add _ hb]
    by_cases hi : i<4096
    · rw [if_pos (by omega)]
      exact mask_zero (by omega) hj
    · rw [if_neg (by omega),show i*28+j-28*4096=(i-4096)*28+j by omega]
      exact ih (by omega)

def Short (f : ℕ → ℕ) : Prop :=
  ∀ i < 212992, f i ≠ 0 → i%64 < 32 ∧ i%4096<2048 ∧ i/4096 < 26

theorem short_of_mask {f : ℕ → ℕ} (hf : Fits 212992 f)
    (hm : pack 212992 f &&& block 26 = pack 212992 f) : Short f := by
  intro i hi hn
  by_contra! hb
  apply hn
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<28
  · have h := congrArg (fun w : ℕ => w.testBit (i*28+j)) hm
    rw [Nat.testBit_and,block_zero (by omega) hj,Bool.and_false,
      pack_bit hf i hj,if_pos hi] at h
    simpa using h.symm
  · rw [Nat.testBit_lt_two_pow ((hf i hi).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp

end Young320.Triple

namespace Young320.Triple
open Finset

def Small (f : ℕ → ℕ) : Prop := ∀ i < 212992, f i < 32

theorem Small.fits {f : ℕ → ℕ} (h : Small f) : Fits 212992 f :=
  fun i hi => (h i hi).trans (by decide)

def conv (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range 212992, if i ≤ k then f i * g (k-i) else 0

theorem fits_conv {f g : ℕ → ℕ} (hf : Small f) (hg : Small g) :
    Fits 212992 (conv f g) := by
  intro k hk
  calc
    _ ≤ ∑ _i ∈ range 212992, (32:ℕ) * 32 := by
      refine Finset.sum_le_sum fun i hi => ?_
      split
      · exact Nat.mul_le_mul (hf i (mem_range.mp hi)).le (hg (k-i) (by omega)).le
      · omega
    _ < _ := by rw [sum_const,card_range]; decide

def val {R : Type} [Semiring R] (m : ℕ → R) (f : ℕ → ℕ) : R :=
  ∑ i ∈ range 212992, (f i:R) * m i

theorem conv_eq (f g : ℕ → ℕ) {k : ℕ} (hk : k < 212992) :
    conv f g k =
    ∑ i ∈ range 212992, ∑ j ∈ range 212992, if i+j=k then f i*g j else 0 := by
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_eq_single_of_mem (k-i) (mem_range.mpr (by omega))]
  · by_cases h : i≤ k
    · rw [if_pos h,if_pos (by omega)]
    · rw [if_neg h,if_neg (by omega)]
  · intro j _ hj
    rw [if_neg (by omega)]

theorem val_mul {R : Type} [Semiring R] (m : ℕ → R)
    {f g : ℕ → ℕ} (hf : Short f) (hg : Short g)
    (h : ∀ i j, i%64<32 → j%64<32 → i%4096<2048 → j%4096<2048 → m (i+j)=m i*m j) :
    val m f * val m g = val m (conv f g) := by
  unfold val
  calc
    _ = ∑ i ∈ range 212992, ∑ j ∈ range 212992, ∑ k ∈ range 212992,
        ((if i+j=k then f i*g j else 0 : ℕ):R) * m k := by
      rw [sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases a : f i=0
      · simp [a]
      by_cases b : g j=0
      · simp [b]
      obtain ⟨ai,ci,bi⟩ := hf i (mem_range.mp hi) a
      obtain ⟨aj,cj,bj⟩ := hg j (mem_range.mp hj) b
      rw [Finset.sum_eq_single_of_mem (i+j) (mem_range.mpr (by omega))]
      · rw [if_pos rfl,h _ _ ai aj ci cj,Nat.cast_mul,mul_assoc,mul_assoc,
          ← mul_assoc (m i), ← mul_assoc (g j:R), Nat.cast_comm (g j) (m i)]
      · intro k _ hk
        simp [Ne.symm hk]
    _ = _ := by
      symm
      apply Eq.trans (b:=∑ k ∈ range 212992, ∑ i ∈ range 212992, ∑ j ∈ range 212992,
        ((if i+j=k then f i*g j else 0 : ℕ):R) * m k)
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [conv_eq _ _ (mem_range.mp hk)]
        simp only [Nat.cast_sum,sum_mul]
      · rw [sum_comm]
        exact Finset.sum_congr rfl (fun i _ => sum_comm)

theorem pack_mul {f g : ℕ → ℕ} (hf : Short f) (hg : Short g) :
    pack 212992 f * pack 212992 g = pack 212992 (conv f g) := by
  have h := val_mul (fun i => (2:ℕ)^(28*i)) hf hg
    (by intro i j _ _ _ _; rw [Nat.mul_add,Nat.pow_add])
  have E (w : ℕ → ℕ) : pack 212992 w = val (fun i => (2:ℕ)^(28*i)) w := by
    exact (pack_sum 212992 w).trans (Finset.sum_congr rfl (fun i _ => by rw [Nat.cast_id]))
  exact (congrArg₂ Nat.mul (E f) (E g)).trans (h.trans (E _).symm)

variable {R : Type} [CommRing R]
def mon (t y u : R) (i : ℕ) : R := t^(i%64)*y^(i/64%64)*u^(i/4096)

theorem mon_mul (t y u : R) (i j : ℕ) (hi : i%64<32) (hj : j%64<32)
    (ci : i%4096<2048) (cj : j%4096<2048) :
    mon t y u (i+j) = mon t y u i * mon t y u j := by
  unfold mon
  rw [show (i+j)%64 = i%64+j%64 by omega,show (i+j)/64%64 = i/64%64+j/64%64 by omega,
    show (i+j)/4096=i/4096+j/4096 by omega, pow_add,pow_add,pow_add]
  ring

end Young320.Triple

namespace Young320.Triple
open Finset
variable {R : Type} [CommRing R]

structure W where
  raw : ℕ
  ok : Bool := true

def red (x : ℕ) := Nat.land x (Nat.mul 31 (ones 212992))
def clean (x : ℕ) := Nat.beq (Nat.land x (block 26)) x
def even (x : ℕ) := Nat.beq (Nat.land x (ones 212992)) 0

def enc (i : ℕ) := W.mk (Nat.shiftLeft 1 (Nat.mul 28 i)) true
def add (a b : W) : W := ⟨red (Nat.add a.raw b.raw),a.ok && b.ok⟩
def neg (a : W) : W := ⟨red (Nat.mul 31 a.raw),a.ok⟩
def mul (a b : W) : W :=
  ⟨red (Nat.mul a.raw b.raw),a.ok && b.ok && clean a.raw && clean b.raw⟩
def half (a : W) : W :=
  ⟨Nat.div a.raw 2, a.ok && even a.raw⟩
def zero (a : W) : Bool := a.ok && even a.raw

def Div2 (b : ℕ) (x y : R) : Prop := ∃ q : R, x = y + 2^b * q

theorem Div2.refl (b : ℕ) (x : R) : Div2 b x x := ⟨0,by ring⟩

theorem Div2.trans {b : ℕ} {x y z : R} (h : Div2 b x y) (h' : Div2 b y z) :
    Div2 b x z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p+q,by rw [hp,hq]; ring⟩

theorem Div2.weaken {b k : ℕ} {x y : R} (h : Div2 b x y) (hk : k≤ b) :
    Div2 k x y := by
  obtain ⟨p,hp⟩ := h
  refine ⟨2^(b-k)*p,?_⟩
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hk,hp]

theorem Div2.plus {b : ℕ} {x y z t : R} (h : Div2 b x y) (h' : Div2 b z t) :
    Div2 b (x+z) (y+t) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p+q,by rw [hp,hq]; ring⟩

theorem Div2.times {b : ℕ} {x y z t : R} (h : Div2 b x y) (h' : Div2 b z t) :
    Div2 b (x*z) (y*t) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p*z+y*q,by rw [hp,hq]; ring⟩

theorem Div2.negative {b : ℕ} {x y : R} (h : Div2 b x y) (hb : b≤5) :
    Div2 b (31*x) (-y) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨31*p + 2^(5-b)*y,?_⟩
  rw [hp,mul_add (2^b),←mul_assoc _ _ y,←pow_add,Nat.add_sub_of_le hb]
  ring

theorem Div2.div [IsDomain R] [CharZero R] {b : ℕ} {x y : R}
    (h : Div2 (b+1) (2*x) (2*y)) : Div2 b x y := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q,mul_left_cancel₀ (by simp : (2:R) ≠ 0) ?_⟩
  rw [hq,pow_succ]
  ring

def Sem (t y u : R) (b : ℕ) (a : W) (x : R) : Prop :=
  a.ok = true → ∃ f : ℕ → ℕ, Small f ∧ a.raw = pack 212992 f ∧
      Div2 b (val (mon t y u) f) x

variable {t y u : R} {b : ℕ} {a a' : W} {x x' : R}

theorem val_mod (m : ℕ → R) (f : ℕ → ℕ) :
    Div2 5 (val m (fun i => f i%32)) (val m f) := by
  refine ⟨-val m (fun i => f i/32),?_⟩
  unfold val
  rw [mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (f i % 32 : ℕ) + 32*(f i/32) = f i := Nat.mod_add_div _ _
  have hh := congrArg (fun z : ℕ => (z:R)) h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh
  rw [← hh]; ring

theorem red_eq {f : ℕ → ℕ} (hf : Fits 212992 f) :
    red (pack 212992 f) = pack 212992 (fun i => f i%32) := by
  change pack 212992 f &&& 31*ones 212992 = _
  have h := pack_shift (k:=0) (b:=5) hf (by decide)
  simpa only [Nat.shiftRight_zero,show (2:ℕ)^5=32 by decide,show (32:ℕ)-1=31 by decide] using h

theorem sem_red (hb : b≤5) {f : ℕ → ℕ} (hf : Fits 212992 f)
    (he : a.raw = red (pack 212992 f))
    (hv : Div2 b (val (mon t y u) f) x) :
    ∃ g : ℕ → ℕ, Small g ∧ a.raw=pack 212992 g ∧ Div2 b (val (mon t y u) g) x :=
  ⟨_,fun _ _ => Nat.mod_lt _ (by decide : 0<32),he.trans (red_eq hf),
    ((val_mod _ _).weaken hb).trans hv⟩

theorem Sem.weaken {k : ℕ} (h : Sem t y u b a x) (hk : k≤ b) : Sem t y u k a x := by
  intro ho
  obtain ⟨f,hf,he,hv⟩ := h ho
  exact ⟨f,hf,he,hv.weaken hk⟩

theorem Sem.plus (h : Sem t y u b a x) (h' : Sem t y u b a' x') (hb : b≤5) :
    Sem t y u b (add a a') (x+x') := by
  intro hok
  obtain ⟨ha,ha'⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨f,hf,he,hv⟩ := h ha
  obtain ⟨g,hg,he',hv'⟩ := h' ha'
  refine sem_red (a:=add a a') hb (f:=fun i => f i+g i) ?_ ?_ ?_
  · intro i hi
    exact (Nat.add_lt_add (hf i hi) (hg i hi)).trans (by decide)
  · change red (a.raw+a'.raw)=_
    rw [he,he',pack_add]
  · have hh := hv.plus hv'
    simpa only [val,Nat.cast_add,add_mul,Finset.sum_add_distrib] using hh

theorem Sem.negative (h : Sem t y u b a x) (hb : b≤5) : Sem t y u b (neg a) (-x) := by
  intro hok
  obtain ⟨f,hf,he,hv⟩ := h hok
  refine sem_red (a:=neg a) hb (f:=fun i => 31*f i) ?_ ?_ ?_
  · intro i hi
    have := hf i hi
    change 31*f i<2^28
    omega
  · change red (31*a.raw)=_
    rw [he,pack_scale]
  · have hh := hv.negative hb
    simpa only [val,Nat.cast_mul,Nat.cast_ofNat,Finset.mul_sum,mul_assoc] using hh

theorem Sem.times (h : Sem t y u b a x) (h' : Sem t y u b a' x') (hb : b≤5) :
    Sem t y u b (mul a a') (x*x') := by
  intro hok
  change (a.ok && a'.ok && clean a.raw && clean a'.raw)=true at hok
  simp only [Bool.and_eq_true,clean,Nat.beq_eq] at hok
  obtain ⟨⟨⟨ha,ha'⟩,hc⟩,hc'⟩ := hok
  obtain ⟨f,hf,he,hv⟩ := h ha
  obtain ⟨g,hg,he',hv'⟩ := h' ha'
  have hs := short_of_mask hf.fits (he ▸ hc)
  have hs' := short_of_mask hg.fits (he' ▸ hc')
  refine sem_red (a:=mul a a') hb (fits_conv hf hg) ?_ ?_
  · change red (a.raw*a'.raw)=_
    rw [he,he',pack_mul hs hs']
  · rw [←val_mul _ hs hs' (mon_mul t y u)]
    exact hv.times hv'

end Young320.Triple

namespace Young320.Triple
open Finset
variable {R : Type} [CommRing R]
variable {t y u : R} {b : ℕ} {a : W} {x : R}

theorem twice {f : ℕ → ℕ} (hf : Small f) (he : even (pack 212992 f) = true) :
    ∃ g : ℕ → ℕ, Small g ∧ pack 212992 f = 2*pack 212992 g ∧
      ∀ m : ℕ → R, val m f = 2*val m g := by
  simp only [even,Nat.beq_eq] at he
  have hh : pack 212992 (fun i => f i%2) = pack 212992 (fun _ => 0) := by
    have h := pack_shift (k:=0) (b:=1) hf.fits (by decide)
    rw [pack_zero,← he]
    symm
    change pack 212992 f &&& ones 212992 = _
    simpa only [Nat.shiftRight_zero,Nat.pow_one,show (2:ℕ)-1=1 by decide,Nat.one_mul] using h
  have hh' : ∀ i < 212992, f i=2*(f i/2) := by
    intro i hi
    have h : f i % 2 = 0 :=
      pack_inj (fun _ _ => (Nat.mod_lt _ (by decide : 0<2)).trans (by decide))
        (fun _ _ => by decide) hh hi
    omega
  refine ⟨(fun i => f i/2),fun i hi => (Nat.div_le_self _ _).trans_lt (hf i hi),?_,?_⟩
  · rw [pack_scale]
    exact pack_congr hh'
  · intro m
    unfold val
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := congrArg (fun n : ℕ => (n:R)) (hh' i (mem_range.mp hi))
    simp only [Nat.cast_mul,Nat.cast_ofNat] at h
    rw [h,mul_assoc]

theorem Sem.halve [IsDomain R] [CharZero R] (h : Sem t y u (b+1) a (2*x)) :
    Sem t y u b (half a) x := by
  intro hok
  obtain ⟨ha,he⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨f,hf,hw,hv⟩ := h ha
  obtain ⟨g,hg,hg',hp⟩ := twice (R:=R) hf (hw ▸ he)
  refine ⟨g,hg,?_,?_⟩
  · change a.raw/2=_
    rw [hw,hg',Nat.mul_div_cancel_left _ (by decide)]
  · rw [hp] at hv
    exact hv.div

theorem sem_enc (t y u : R) (b i : ℕ) (hi : i<212992) :
    Sem t y u b (enc i) (mon t y u i) := by
  intro _
  refine ⟨fun j => if j=i then 1 else 0,?_,?_,?_⟩
  · intro j _
    change (if j=i then 1 else 0 : ℕ) < 32
    split <;> decide
  · rw [pack_sum,Finset.sum_eq_single_of_mem i (mem_range.mpr hi)]
    · change 1 <<< (28*i)=_
      rw [Nat.shiftLeft_eq,if_pos rfl]
    · intro j _ hj
      simp [hj]
  · unfold val
    rw [Finset.sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp only [if_true,Nat.cast_one,one_mul]
      exact Div2.refl _ _
    · intro j _ hj
      simp [hj]

def witness (x : ℕ) : W := ⟨red x, decide (x < 1 <<< 5963776)⟩

theorem sem_witness (t y u : R) (x : ℕ) :
    ∃ r : R, Sem t y u 1 (witness x) r := by
  by_cases h : (witness x).ok=true
  · change decide (x < 1 <<< 5963776)=true at h
    have hh := of_decide_eq_true h
    rw [Nat.shiftLeft_eq,Nat.one_mul] at hh
    obtain ⟨f,hf,hp⟩ := represent (n:=212992) hh
    refine ⟨val (mon t y u) f,fun _ => ?_⟩
    exact sem_red (a:=witness x) (by decide) hf (congrArg red hp.symm) (Div2.refl _ _)
  · exact ⟨0,fun h' => False.elim (h h')⟩

variable {K : Type} [Field K] [CharP K 2]

theorem Sem.vanish (φ : R →+* K) (h : Sem t y u 1 a x) (hz : zero a=true) : φ x = 0 := by
  obtain ⟨ha,he⟩ := Bool.and_eq_true_iff.mp hz
  obtain ⟨f,hf,hw,q,hq⟩ := h ha
  obtain ⟨g,_,_,hp⟩ := twice (R:=R) hf (hw ▸ he)
  rw [hp] at hq
  have H : (2:K)=0 := by simpa using (CharP.cast_eq_zero K 2)
  have e := congrArg φ hq
  simpa only [map_mul,map_add,map_ofNat,pow_one,H,zero_mul,add_zero] using e.symm

end Young320.Triple

/- TripleAlu -/
namespace Young320.One

structure Vec (A : Type) where
  h : A
  g : A
  v : A
  d : A
  l : A

namespace Vec
def shift {A : Type} [OfNat A 2] [Mul A] [Sub A] (s : Vec A) : Vec A :=
  ⟨s.h*s.h-2*s.g,s.g*s.g,s.v*s.v,s.d*s.d-2*(s.l*s.l),s.l*s.l⟩

def map {A B : Type} (φ : A → B) (s : Vec A) : Vec B :=
  ⟨φ s.h,φ s.g,φ s.v,φ s.d,φ s.l⟩
end Vec

inductive E
  | one | h | g | v | d | l
  | plus (a b : E) | times (a b : E) | neg (a : E)

namespace E
instance : OfNat E 1 := ⟨one⟩
instance : OfNat E 2 := ⟨plus one one⟩
instance : Add E := ⟨plus⟩
instance : Neg E := ⟨neg⟩
instance : Mul E := ⟨times⟩
instance : Sub E := ⟨fun a b => plus a (neg b)⟩

def ev {A : Type} [OfNat A 1] [Add A] [Mul A] [Neg A] (s : Vec A) : E → A
  | one => 1
  | h => s.h
  | g => s.g
  | v => s.v
  | d => s.d
  | l => s.l
  | plus a b => ev s a + ev s b
  | times a b => ev s a * ev s b
  | neg a => -(ev s a)

def subE : E → E
  | one => 1
  | h => h*h-2*g
  | g => g*g
  | v => v*v
  | d => d*d-2*(l*l)
  | l => l*l
  | plus a b => subE a + subE b
  | times a b => subE a * subE b
  | neg a => -subE a

def delta : E → E
  | one | l | g | v => 1-1
  | h => g
  | d => l*l
  | plus a b => delta a + delta b + a*b
  | times a b => delta a * (b*b) + subE a * delta b
  | neg a => a*a-delta a

variable {A : Type} [CommRing A]

theorem ev_subE (s : Vec A) (e : E) : ev s (subE e)=ev s.shift e := by
  induction e with
  | h => change s.h*s.h + -((1+1)*s.g) = s.h*s.h-2*s.g;ring
  | d => change s.d*s.d + -((1+1)*(s.l*s.l)) = s.d*s.d-2*(s.l*s.l);ring
  | plus a b ha hb => exact congrArg₂ (· + ·) ha hb
  | times a b ha hb => exact congrArg₂ (· * ·) ha hb
  | neg a ha => exact congrArg (fun x => -x) ha
  | _ => rfl

theorem ev_delta (s : Vec A) (e : E) : 2*ev s (delta e) =
    ev s e * ev s e - ev s.shift e := by
  induction e with
  | plus a b ha hb =>
    change 2*(ev s a.delta+ev s b.delta+ev s a*ev s b) =
      (ev s a+ev s b)*(ev s a+ev s b) - (ev s.shift a+ev s.shift b)
    rw [mul_add,mul_add,ha,hb]; ring
  | times a b ha hb =>
    change 2*(ev s a.delta * (ev s b * ev s b) + ev s a.subE * ev s b.delta) =
      (ev s a*ev s b)*(ev s a*ev s b) - ev s.shift a*ev s.shift b
    rw [ev_subE,mul_add,← mul_assoc,ha,mul_left_comm _ (ev s.shift a),hb]
    ring
  | neg a ha =>
    change 2*(ev s a * ev s a + -ev s a.delta) =
      -ev s a * -ev s a - -ev s.shift a
    rw [mul_add,mul_neg,ha]; ring
  | one => change (2:A)*(1 + -1) = 1*1-1;ring
  | h => change (2:A)*s.g = s.h*s.h-(s.h*s.h-2*s.g);ring
  | g => change (2:A)*(1 + -1) = s.g*s.g-s.g*s.g;ring
  | v => change (2:A)*(1 + -1) = s.v*s.v-s.v*s.v;ring
  | d => change 2*(s.l*s.l) = s.d*s.d-(s.d*s.d-2*(s.l*s.l));ring
  | l => change (2:A)*(1 + -1) = s.l*s.l-s.l*s.l;ring

theorem ev_map {B : Type} [CommRing B] (φ : A →+* B) (s : Vec A) (e : E) :
    φ (ev s e) = ev (s.map φ) e := by
  induction e with
  | one => exact map_one φ
  | plus a b ha hb => exact (map_add φ _ _).trans (congrArg₂ (· + ·) ha hb)
  | times a b ha hb => exact (map_mul φ _ _).trans (congrArg₂ (· * ·) ha hb)
  | neg a ha => exact (map_neg φ _).trans (congrArg (fun x => -x) ha)
  | _ => rfl

end E
end Young320.One

namespace Young320.Triple
open Young320.One

instance : OfNat W 1 := ⟨enc 0⟩
instance : OfNat W 2 := ⟨add (enc 0) (enc 0)⟩
instance : Add W := ⟨add⟩
instance : Neg W := ⟨neg⟩
instance : Mul W := ⟨mul⟩
instance : Sub W := ⟨fun a b => add a (neg b)⟩

variable {R : Type} [CommRing R]
variable {t y u : R} {b : ℕ} {a a' : W} {x x' : R}

theorem sem_one (t y u : R) (b : ℕ) : Sem t y u b 1 1 := by
  change Sem t y u b (enc 0) 1
  simpa only [mon,show (0:ℕ)%64=0 by decide,show (0:ℕ)/64=0 by decide,show (0:ℕ)/4096=0 by decide,pow_zero,one_mul]
    using sem_enc t y u b 0 (by decide)

theorem sem_t (t y u : R) (b : ℕ) : Sem t y u b (enc 1) t := by
  simpa only [mon,show (1:ℕ)%64=1 by decide,show (1:ℕ)/64=0 by decide,
    show (1:ℕ)/4096=0 by decide,Nat.zero_mod,pow_zero,pow_one,mul_one]
    using sem_enc t y u b 1 (by decide)

theorem sem_y (t y u : R) (b : ℕ) : Sem t y u b (enc 64) y := by
  simpa only [mon,show (64:ℕ)%64=0 by decide,show (64:ℕ)/64=1 by decide,
    show (1:ℕ)%64=1 by decide,show (64:ℕ)/4096=0 by decide,pow_zero,pow_one,one_mul,mul_one]
    using sem_enc t y u b 64 (by decide)

theorem sem_u (t y u : R) (b : ℕ) : Sem t y u b (enc 4096) u := by
  simpa only [mon,show (4096:ℕ)%64=0 by decide,show (4096:ℕ)/64=64 by decide,
    show (64:ℕ)%64=0 by decide,show (4096:ℕ)/4096=1 by decide,pow_zero,pow_one,one_mul]
    using sem_enc t y u b 4096 (by decide)

theorem sem_two (t y u : R) (b : ℕ) (hb : b≤5) : Sem t y u b 2 2 := by
  have h := (sem_one t y u b).plus (sem_one t y u b) hb
  rwa [one_add_one_eq_two] at h

theorem sem_add (hb : b≤5) (h : Sem t y u b a x) (h' : Sem t y u b a' x') :
    Sem t y u b (a+a') (x+x') := h.plus h' hb

theorem sem_mul (hb : b≤5) (h : Sem t y u b a x) (h' : Sem t y u b a' x') :
    Sem t y u b (a*a') (x*x') := h.times h' hb

theorem sem_sub (hb : b≤5) (h : Sem t y u b a x) (h' : Sem t y u b a' x') :
    Sem t y u b (a-a') (x-x') := by
  rw [sub_eq_add_neg]
  exact h.plus (h'.negative hb) hb

structure Valid (t y u : R) (w : Vec W) (s : Vec R) : Prop where
  h : Sem t y u 5 w.h s.h
  g : Sem t y u 5 w.g s.g
  v : Sem t y u 5 w.v s.v
  d : Sem t y u 5 w.d s.d
  l : Sem t y u 5 w.l s.l

def next (e : E) : ℕ → Vec W → W
  | 0,w => e.ev w
  | j+1,w => let v := next e j w; half (v*v-next e j w.shift)

theorem Valid.shift_ok {w : Vec W} {s : Vec R} (H : Valid t y u w s) :
    Valid t y u w.shift s.shift := by
  have hb : 5≤5 := le_rfl
  have h2 := sem_two t y u 5 hb
  exact ⟨sem_sub hb (sem_mul hb H.h H.h) (sem_mul hb h2 H.g),sem_mul hb H.g H.g,
    sem_mul hb H.v H.v,
    sem_sub hb (sem_mul hb H.d H.d) (sem_mul hb h2 (sem_mul hb H.l H.l)),
    sem_mul hb H.l H.l⟩

theorem Valid.ev_ok {w : Vec W} {s : Vec R} (H : Valid t y u w s) (e : E) :
    Sem t y u 5 (e.ev w) (e.ev s) := by
  induction e with
  | one => exact sem_one t y u 5
  | h => exact H.h
  | g => exact H.g
  | v => exact H.v
  | d => exact H.d
  | l => exact H.l
  | plus a b ha hb => exact ha.plus hb le_rfl
  | times a b ha hb => exact ha.times hb le_rfl
  | neg a ha => exact ha.negative le_rfl

theorem Valid.next_ok [IsDomain R] [CharZero R] {w : Vec W} {s : Vec R}
    (H : Valid t y u w s) (e : E) (j : ℕ) (hj : j≤4) :
    Sem t y u (5-j) (next e j w) (E.ev s ((E.delta^[j]) e)) := by
  induction j generalizing w s with
  | zero => exact H.ev_ok e
  | succ j ih =>
    have hh := ih H (by omega)
    have hh' := ih H.shift_ok (by omega)
    have hd := sem_sub (by omega : 5-j≤5) (sem_mul (by omega) hh hh) hh'
    rw [← E.ev_delta,show 5-j=5-(j+1)+1 by omega] at hd
    rw [Function.iterate_succ_apply']
    exact hd.halve

end Young320.Triple

/- TripleForm -/
namespace Young320.One
open Young320.Triple

variable {A : Type} [CommRing A]

def F (x y v d : A) :=
  d*v^2+x^3*(2*v^2-2)+x^2*y*(-d*v^2+2*d-2*v)+x^2*(-2*d*v^2+d+2*v)+
  x*y*(d^2*v^2-d^2-4*v^2+4)+y^3*(-d+2*v)+y^2*(d*v^2-2*d+2*v)+y*(2*d*v^2-d-2*v)-2*v

def N (x y v : A) := v^2+(v^2*y+1)*x^2+y^3+y^2*v^2+y
def L (x y v : A) := x*y*(1+v^2)
def start (x y v : A) : Vec A := ⟨x,y,v,N x y v,L x y v⟩

def tx (five : Bool) (x y : A) := if five then x^5+x^3*y+x*y^2 else x^3+x*y
def j (five : Bool) := if five then 5 else 3

def power (five : Bool) (x y v d l : A) :=
  N (tx five x y) (y^j five) (v^j five)*l^j five+
  L (tx five x y) (y^j five) (v^j five)*tx five d (l^2)

def goal (x y v : A) :=
  x*y^7*(y+1)^4*(v^2+1)^3*(x^2+y)^3*(x^2+y^2+1)^4*(v^4+x^2*v^2+y^2)^2

namespace E

theorem ev_add (s : Vec A) (x y : E) : ev s (x+y) = ev s x+ev s y := rfl
theorem ev_sub (s : Vec A) (x y : E) : ev s (x-y) = ev s x-ev s y := by
  rw [sub_eq_add_neg];rfl

def sq (a : E) := a*a
def cube (a : E) := sq a*a
def fourth (a : E) := sq (sq a)
def fifth (a : E) := fourth a*a

def num (x y w : E) : E := sq w+(sq w*y+1)*sq x+cube y+sq y*sq w+y
def den (x y w : E) : E := x*y*(1+sq w)

def form : E :=
  let r := d*l
  let v2 := sq v
  let s := 2*sq l
  let w := s*v
  r*v2+cube h*(s*(v2-1))+sq h*g*(-r*v2+2*r-w)+sq h*(-2*r*v2+r+w)+
  h*g*((sq d-2*s)*(v2-1))+cube g*(-r+w)+sq g*(r*v2-2*r+w)+g*(2*r*v2-r-w)-w

def T (five : Bool) (x y : E) : E :=
  if five then fifth x+cube x*y+x*sq y else cube x+x*y

def p (five : Bool) (x : E) : E := if five then fifth x else cube x

def law (five : Bool) : E :=
  num (T five h g) (p five g) (p five v)*p five l+
  den (T five h g) (p five g) (p five v)*T five d (sq l)

theorem ev_num (s : Vec A) (a b c : E) : ev s (num a b c)=N (ev s a) (ev s b) (ev s c) := by
  simp only [ev,num,N,cube,sq,ev_add];ring

theorem ev_den (s : Vec A) (a b c : E) : ev s (den a b c)=L (ev s a) (ev s b) (ev s c) := by
  simp only [ev,den,L,sq];ring

theorem ev_form (x y v d l : A) :
    ev ⟨x,y,v,l*d,l⟩ form = l^2*F x y v d := by
  simp only [form,F,ev,cube,sq,ev_sub];ring

theorem ev_T (s : Vec A) (b : Bool) (x y : E) :
    ev s (T b x y) = tx b (ev s x) (ev s y) := by
  cases b <;> simp only [T,tx,cube,sq,fourth,fifth,ev,ev_add,Bool.false_eq_true,ite_false,ite_true]
    <;> ring

theorem ev_p (s : Vec A) (b : Bool) (x : E) :
    ev s (p b x) = ev s x ^ j b := by
  cases b <;> simp only [p,j,cube,sq,fourth,fifth,ev,Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem ev_law (s : Vec A) (b : Bool) :
    ev s (law b) = power b s.h s.g s.v s.d s.l := by
  have x : ev s (sq l)=s.l^2 := (pow_two _).symm
  simp only [power,law,ev_add,ev_num,ev_den,ev_p,ev_T,ev,x]

end E

def init : Vec W :=
  let s : Vec W := ⟨enc 1,enc 64,enc 4096,1,1⟩
  ⟨s.h,s.g,s.v,(E.num E.h E.g E.v).ev s,(E.den E.h E.g E.v).ev s⟩

theorem valid (t y u : A) : Valid t y u init (start t y u) := by
  have T := sem_t t y u 5
  have Y := sem_y t y u 5
  have U := sem_u t y u 5
  have O := sem_one t y u 5
  have h : Valid t y u ⟨enc 1,enc 64,enc 4096,1,1⟩ ⟨t,y,u,1,1⟩ := ⟨T,Y,U,O,O⟩
  refine ⟨T,Y,U,?_,?_⟩
  · simpa only [E.ev_num,E.ev,start,init] using h.ev_ok (E.num E.h E.g E.v)
  · simpa only [E.ev_den,E.ev,start,init] using h.ev_ok (E.den E.h E.g E.v)

end Young320.One

/- TripleCheck -/
namespace Young320.One
open Young320.Triple

def scatter : ℕ → ℕ → ℕ
  | 0,x => Nat.land x 1
  | k+1,x =>
    let n := Nat.shiftLeft 1 k
    Nat.lor (scatter k x)
      (Nat.shiftLeft (scatter k (Nat.shiftRight x n)) (Nat.mul 56 n))

end Young320.One

/- TripleCert -/
namespace Young320.One
open Young320.Triple
variable {A : Type} [CommRing A] {K : Type} [Field K] [CharP K 2]

theorem F_map {R : Type} [CommRing R] (φ : A →+* R) (x y v d : A) :
    φ (F x y v d)=F (φ x) (φ y) (φ v) (φ d) := by
  simp only [F,map_pow,map_mul,map_add,map_sub,map_neg,map_ofNat]

theorem shifted_vanish [CharZero A] [IsDomain A] (σ : A →+* A)
    {x y v d : A} (hx : σ x=x^2-2*y) (hy : σ y=y^2) (hv : σ v=v^2) (hd : σ d=d^2-2)
    (hf : F x y v d=0) (m : ℕ) (l : A) :
    E.ev ⟨x,y,v,l*d,l⟩ ((E.delta^[m]) E.form)=0 := by
  induction m generalizing x y v d l with
  | zero => rw [Function.iterate_zero_apply,E.ev_form,hf,mul_zero]
  | succ m ih =>
    have hx' : σ (σ x)=(σ x)^2-2*σ y := by nth_rw 1 [hx];rw [map_sub,map_pow,map_mul,map_ofNat]
    have hy' : σ (σ y)=(σ y)^2 := by nth_rw 1 [hy];rw [map_pow]
    have hv' : σ (σ v)=(σ v)^2 := by nth_rw 1 [hv];rw [map_pow]
    have hd' : σ (σ d)=(σ d)^2-2 := by nth_rw 1 [hd];rw [map_sub,map_pow,map_ofNat]
    have hf' : F (σ x) (σ y) (σ v) (σ d) = 0 := by rw [←F_map,hf,map_zero]
    have e : (Vec.mk x y v (l*d) l).shift=⟨σ x,σ y,σ v,l^2*σ d,l^2⟩ := by
      rw [hx,hy,hv,hd]
      simp only [Vec.shift,Vec.mk.injEq]
      exact ⟨by ring,by ring,by ring,by ring,by ring⟩
    apply mul_left_cancel₀ (show (2:A)≠0 by simp)
    rw [Function.iterate_succ_apply',E.ev_delta,e,ih hx hy hv hd hf,
      ih hx' hy' hv' hd' hf',zero_mul,sub_zero,mul_zero]

theorem leading {x y v d : K} (hd : d≠0) (hf : F x y v d=0) : N x y v=L x y v*d := by
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show d*(N x y v-L x y v*d)=0 from ?_)).resolve_left hd
  calc
    _ = F x y v d - 2*(d^2*v^2*x*y-d*v^2*x^2*y-d*v^2*x^2+d*v^2*y+d*x^2*y-
          d*y^3-d*y^2-d*y+v^2*x^3-2*v^2*x*y-v*x^2*y+v*x^2+v*y^3+v*y^2-v*y-v-x^3+2*x*y) := by
      unfold N L F; ring
    _ = 0 := by rw [hf,h2,zero_mul,sub_zero]

omit [CharP K 2] in
theorem map_start (φ : A →+* K) (x y v : A) :
    (start x y v).map φ = start (φ x) (φ y) (φ v) := by
  simp only [start,Vec.map,N,L,map_pow,map_mul,map_add,map_one]

theorem next_vanish [CharZero A] [IsDomain A] (φ : A →+* K) (σ : A →+* A)
    {x y v d : A} (hx : σ x=x^2-2*y) (hy : σ y=y^2) (hv : σ v=v^2) (hd : σ d=d^2-2)
    (hf : F x y v d=0) (hD : φ d≠0) (m : ℕ) :
    φ (E.ev (start x y v) ((E.delta^[m]) E.form))=0 := by
  have e := leading (x:=φ x) (y:=φ y) (v:=φ v) hD (by rw [←F_map,hf,map_zero])
  have z := congrArg φ (shifted_vanish σ hx hy hv hd hf m (L x y v))
  rw [E.ev_map,map_zero] at z
  rw [E.ev_map,map_start,start,e]
  have dl : φ (L x y v) = L (φ x) (φ y) (φ v) := by
    simp only [L,map_mul,map_add,map_one,map_pow]
  simpa only [Vec.map,map_mul,dl] using z

theorem legal_power (five : Bool) {x y v d : K} (e : N x y v=L x y v*d)
    (w : N (tx five x y) (y^j five) (v^j five) =
      L (tx five x y) (y^j five) (v^j five)*tx five d 1) :
    power five x y v (N x y v) (L x y v) = 0 := by
  have eq : tx five (L x y v*d) (L x y v^2) = L x y v^j five * tx five d 1 := by
    cases five <;> simp only [j,tx,ite_true,Bool.false_eq_true,ite_false] <;> ring
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  rw [power,e,eq,w,mul_assoc,mul_comm (tx five d 1),←two_mul,h2,zero_mul]

end Young320.One

/- Trace -/
namespace Young320

open Finset
variable {K : Type*} [Field K] [CharP K 2] [DecidableEq K]

def support : List K → Finset K
  | [] => ∅
  | x::l => if x ∈ support l then (support l).erase x else insert x (support l)

omit [CharP K 2] [Field K] in
theorem support_mem (l : List K) (x : K) : x ∈ support l ↔ l.count x%2=1 := by
  induction l with
  | nil => simp [support]
  | cons y l ih =>
    by_cases h : y=x
    · subst y
      by_cases he : x ∈ support l
      · have := ih.mp he
        rw [support,if_pos he,List.count_cons]
        simp only [beq_self_eq_true,if_true,notMem_erase, false_iff]
        omega
      · have : l.count x%2≠1 := fun e => he (ih.mpr e)
        rw [support,if_neg he,List.count_cons]
        simp only [beq_self_eq_true,if_true,mem_insert_self,true_iff]
        omega
    · rw [List.count_cons_of_ne h,support]
      split <;> simp [Ne.symm h,ih]

omit [CharP K 2] [Field K] in
theorem support_size (l : List K) : ∃ m : ℕ, l.length=(support l).card+2*m := by
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons x l ih =>
    obtain ⟨k,hk⟩ := ih
    rw [List.length_cons,support]
    split
    · rename_i e
      have := card_pos.mpr (show (support l).Nonempty from ⟨x,e⟩)
      refine ⟨k+1,?_⟩
      rw [card_erase_of_mem e]
      omega
    · rename_i e
      refine ⟨k,?_⟩
      rw [card_insert_of_notMem e]
      omega

theorem support_sum (l : List K) (f : K → K) :
    ∑ x ∈ support l, f x = (l.map f).sum := by
  induction l with
  | nil => simp [support]
  | cons x l ih =>
    rw [support,List.map_cons,List.sum_cons,←ih]
    split
    · rename_i e
      rw [←sum_erase_add (support l) f e,add_left_comm (f x),CharTwo.add_self_eq_zero,add_zero]
    · rename_i e
      rw [sum_insert e]

def tr (k : ℕ) (x : K) : K := x^k+(x⁻¹)^k

omit [CharP K 2] [DecidableEq K] in
theorem unit_inv {x y : K} (h : x*y=1) : x⁻¹=y := by
  have hx : x≠0 := by
    intro e;rw [e,zero_mul] at h;exact zero_ne_one h
  calc
    x⁻¹ = x⁻¹*(x*y) := by rw [h,mul_one]
    _ = y := by rw [←mul_assoc,inv_mul_cancel₀ hx,one_mul]

omit [CharP K 2] [DecidableEq K] in
theorem four_identity (x a b c : K) (hp : x*a*b*c=1) :
    (1+x*a)*(1+x*b)*(1+x*c)=x*(tr 1 x+tr 1 a+tr 1 b+tr 1 c) := by
  have hx := unit_inv (show x*(a*b*c)=1 from (by rw [← hp];ring))
  have ha := unit_inv (show a*(x*b*c)=1 from (by rw [← hp];ring))
  have hb := unit_inv (show b*(x*a*c)=1 from (by rw [← hp];ring))
  have hc := unit_inv (show c*(x*a*b)=1 from (by rw [← hp];ring))
  simp only [tr,pow_one,hx,ha,hb,hc]
  calc
    _ = 1+x*(a+b+c)+x^2*(a*b+a*c+b*c)+x^2*(x*a*b*c) := by ring
    _ = _ := by
      rw [hp,mul_one]
      conv => lhs; lhs; lhs; lhs; rw [←hp]
      ring

omit [DecidableEq K] in
theorem not_op_pair (x y z a b c : K)
    (hp : x*y*z*a*b*c=1)
    (he : tr 1 x+tr 1 y+tr 1 z+tr 1 a+tr 1 b+tr 1 c=0)
    (ha : z*a≠1) (hb : z*b≠1) (hc : z*c≠1) : x*y≠1 := by
  intro h
  have e : tr 1 x+tr 1 y=0 := by
    simp only [tr,pow_one,unit_inv h,unit_inv (show y*x=1 from (mul_comm _ _).trans h)]
    rw [add_comm y x,CharTwo.add_self_eq_zero]
  rw [e,zero_add] at he
  rw [h,one_mul] at hp
  have H := four_identity z a b c hp
  rw [he,mul_zero] at H
  have nz {w : K} (h : w≠1) : 1+w≠0 := by
    intro e
    exact h (add_left_cancel (e.trans (CharTwo.add_self_eq_zero 1).symm))
  exact mul_ne_zero (mul_ne_zero (nz ha) (nz hb)) (nz hc) H

omit [DecidableEq K] in
theorem no_op_one_side (x y z a b c : K)
    (hp : x*y*z*(a*b*c)=1)
    (he : tr 1 x+tr 1 y+tr 1 z+(tr 1 a+tr 1 b+tr 1 c)=0)
    (h : ∀ u ∈ [x,y,z], ∀ v ∈ [a,b,c], u*v≠1) :
    ∀ u ∈ [x,y,z], ∀ v ∈ [x,y,z], u*v=1 → u=v := by
  have main (r s t : K) (e : r*s*t=x*y*z) (e' : tr 1 r+tr 1 s+tr 1 t=tr 1 x+tr 1 y+tr 1 z)
      (ht : t∈[x,y,z]) : r*s≠1 := by
    apply not_op_pair r s t a b c
    · rw [e,←hp];ring
    · rw [e',←he];ring
    · exact h t ht a (by simp)
    · exact h t ht b (by simp)
    · exact h t ht c (by simp)
  have xy := main x y z rfl rfl (by simp)
  have yz := main y z x (by ring) (by ring) (by simp)
  have zx := main z x y (by ring) (by ring) (by simp)
  intro u hu v hv hv'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> first
    | rfl
    | exact (xy hv').elim
    | exact (yz hv').elim
    | exact (zx hv').elim
    | exact (xy ((mul_comm _ _).trans hv')).elim
    | exact (yz ((mul_comm _ _).trans hv')).elim
    | exact (zx ((mul_comm _ _).trans hv')).elim

end Young320

/- Actual -/
namespace Young320

variable {K : Type*} [Field K]
/-- Two raw trace roots. These are the squares of the normalized P,Q roots. -/
def L (x a b c : K) := x / a * (b / c)
def R (x a b c : K) := a / x * (b / c)

/-- Determinant of the three characteristic-two rows (1,a²,x+a²/x), etc. -/
def leading (x y z a b c : K) : K :=
  (x+a^2/x)*(b^2+c^2)+(y+b^2/y)*(c^2+a^2)+(z+c^2/z)*(a^2+b^2)

variable {x y z a b c : K}

theorem row_sum (hx : x≠0) (ha : a≠0) (hb : b≠0) (hc : c≠0) (k : ℕ) :
    a^k*b^k*c^k*(tr k (L x a b c)+tr k (R x a b c)) =
    (x^k+(a^k)^2/x^k)*((b^k)^2+(c^k)^2) := by
  simp only [L,R,tr,inv_pow,mul_pow,div_pow]
  field_simp
  ring

theorem leading_sum (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (k : ℕ) (h : leading (x^k) (y^k) (z^k) (a^k) (b^k) (c^k)=0) :
    tr k (L x a b c)+tr k (L y b c a)+tr k (L z c a b)+
    (tr k (R x a b c)+tr k (R y b c a)+tr k (R z c a b))=0 := by
  apply (mul_eq_zero.mp ?_).resolve_left
    (mul_ne_zero (mul_ne_zero (pow_ne_zero k ha) (pow_ne_zero k hb)) (pow_ne_zero k hc))
  unfold leading at h
  rw [←row_sum hx ha hb hc,←row_sum hy hb hc ha,←row_sum hz hc ha hb] at h
  exact Eq.trans (by ring) h

theorem prod_six (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    L x a b c * L y b c a * L z c a b *
    (R x a b c * R y b c a * R z c a b) = 1 := by
  unfold L R
  field_simp

theorem cross_prev (hx : x≠0) (hz : z≠0)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (h : x≠z) :
    L x a b c * R z c a b ≠ 1 := by
  have e : L x a b c * R z c a b = x/z := by
    unfold L R
    field_simp
  rw [e]
  exact fun t => h ((div_eq_one_iff_eq hz).mp t)

theorem cross_next (hx : x≠0) (hy : y≠0)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (h : a^2/x≠b^2/y) :
    L x a b c * R y b c a ≠ 1 := by
  have e : L x a b c * R y b c a = (b^2/y)/(a^2/x) := by
    unfold L R
    field_simp
  rw [e]
  exact fun t => h ((div_eq_one_iff_eq (by exact div_ne_zero (pow_ne_zero _ ha) hx)).mp t).symm

variable [CharP K 2]

theorem cross_self (hx : x≠0) (ha : a≠0) (hb : b≠0) (hc : c≠0) (h : b≠c) :
    L x a b c * R x a b c ≠ 1 := by
  have e : L x a b c * R x a b c = (b/c)^2 := by
    unfold L R
    field_simp
  intro he
  rw [e,pow_two] at he
  have z : (b/c+1)*(b/c+1)=0 := by
    rw [add_mul,mul_add,he,mul_one,one_mul,add_comm (b/c) 1,CharTwo.add_self_eq_zero]
  have e' : b/c+1=0 := (mul_eq_zero.mp z).elim id id
  exact h ((div_eq_one_iff_eq hc).mp (add_right_cancel (e'.trans (CharTwo.add_self_eq_zero 1).symm)))

end Young320

/- Transfer -/
namespace Young320

variable {A B : Type*} [CommRing A] [CommRing B]

def row (d x a : A) : A × A × A := (2*a-d*x,(d*a-2*x)*a*x,d*(x^2-a^2))

def det (u v w : A × A × A) : A :=
  u.1*(v.2.1*w.2.2-v.2.2*w.2.1) +
  u.2.1*(v.2.2*w.1-v.1*w.2.2) +
  u.2.2*(v.1*w.2.1-v.2.1*w.1)

def raw (d x y z a b c : A) : A := det (row d x a) (row d y b) (row d z c)

theorem raw_map (φ : A →+* B) (d x y z a b c : A) :
    φ (raw d x y z a b c) = raw (φ d) (φ x) (φ y) (φ z) (φ a) (φ b) (φ c) := by
  simp only [raw,det,row,map_add,map_mul,map_sub,map_pow,map_ofNat]

variable {F K : Type*} [Field F] [Field K]

theorem raw_leading [CharP K 2] {d x y z a b c : K} (hd : d≠0) (hx : x≠0) (hy : y≠0)
    (hz : z≠0) (h : raw d x y z a b c = 0) : leading x y z a b c=0 := by
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  apply (mul_eq_zero.mp ?_).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hd) hx) hy) hz)
  rw [←h]
  simp only [raw,det,row,leading,h2,zero_mul,CharTwo.sub_eq_add,zero_add,add_zero]
  field_simp
  ring

structure Transport (n : ℕ) (f : F → K) : Prop where
  roots : ∀ {x}, x^n=1 → f x^n=1
  mul : ∀ {x y}, x^n=1 → y^n=1 → f (x*y)=f x*f y
  div : ∀ {x y}, x^n=1 → y^n=1 → f (x/y)=f x/f y
  sep : ∀ {x y}, x^n=1 → y^n=1 → x≠y → f x≠f y
  raw_pow : ∀ {t u x y z a b c}, t^n=1 → u^n=1 → t≠u →
    x^n=1 → y^n=1 → z^n=1 → a^n=1 → b^n=1 → c^n=1 →
    raw (t+u) x y z a b c=0 →
    ∀ k : ℕ, n.Coprime k → leading ((f x)^k) ((f y)^k) ((f z)^k)
      ((f a)^k) ((f b)^k) ((f c)^k)=0

variable {n : ℕ} {f : F → K} (h : Transport n f)
include h

theorem Transport.count [DecidableEq F] [DecidableEq K] {l : List F} (hl : ∀ x∈l,x^n=1)
    {w : F} (hw : w^n=1) : ((l.map f).count (f w)) = l.count w := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.count_cons,List.count_cons,ih (fun y hy => hl y (by simp [hy]))]
    by_cases he : x=w
    · simp [he]
    · simp [he,h.sep (hl x (by simp)) hw he]

theorem Transport.refl {x a : F} (hx : x^n=1) (ha : a^n=1) :
    f (a^2/x) = (f a)^2/f x := by
  rw [pow_two,pow_two,h.div (by rw [mul_pow,ha,one_mul]) hx, h.mul ha ha]

theorem Transport.mapL {x a b c : F} (hx : x^n=1) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1) :
    f (L x a b c)=L (f x) (f a) (f b) (f c) := by
  unfold L
  rw [h.mul (by rw [div_pow,hx,ha,div_one]) (by rw [div_pow,hb,hc,div_one]),
    h.div hx ha,h.div hb hc]

theorem Transport.mapR {x a b c : F} (hx : x^n=1) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1) :
    f (R x a b c)=R (f x) (f a) (f b) (f c) := by
  exact h.mapL ha hx hb hc

end Young320

/- TripleFactors -/
namespace Young320.One

variable {K : Type} [Field K] [CharP K 2]

theorem transfer (f : Bool) (b c : K) : tx f (b+c) (b*c) = b^j f+c^j f := by
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  cases f
  · simp only [j,tx,Bool.false_eq_true,ite_false]
    calc
      _ = b^3+c^3+2*(2*b*c*(b+c)) := by ring
      _ = _ := by rw [h2,zero_mul,add_zero]
  · simp only [j,tx,ite_true]
    calc
      _ = b^5+c^5+2*(3*(b^4*c+b*c^4)+7*(b^3*c^2+b^2*c^3)) := by ring
      _ = _ := by rw [h2,zero_mul,add_zero]

theorem nonunit {x y v t u b c : K}
    (hx : x=b+c) (hy : y=b*c) (hx0 : x≠0) (hv : v≠1)
    (hbt : b≠t) (hbu : b≠u) (ht : t*u=1)
    (h : N x y v = L x y v * (t+u)) : y+1≠0 := by
  intro e
  rw [←CharTwo.sub_eq_add,sub_eq_zero] at e
  subst y
  rw [e] at h
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  have hv' : 1+v≠0 := by rw [add_comm,←CharTwo.sub_eq_add];exact sub_ne_zero.mpr hv
  have q : x=t+u := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show x*(1+v)^2*(x-(t+u))=0 from ?_)).resolve_left
      (mul_ne_zero hx0 (pow_ne_zero _ hv'))
    calc
      _ = N x 1 v - L x 1 v * (t+u) - 2*((t+u)*v*x+v^2-v*x^2+1) := by unfold N L;ring
      _ = 0 := by rw [h,h2,zero_mul,sub_self,sub_zero]
  apply mul_ne_zero (sub_ne_zero.mpr hbt) (sub_ne_zero.mpr hbu)
  calc
    _ = b^2-b*(t+u)+t*u := by ring
    _ = 0 := by rw [←q,hx,ht,←e];ring

theorem nonvanishing {b c v t u : K} (hb : b≠0) (hc : c≠0)
    (hb1 : b≠1) (hc1 : c≠1) (hv1 : v≠1) (hbc : b≠c) (hvb : v≠b) (hvc : v≠c)
    (hbt : b≠t) (hbu : b≠u) (htu : t*u=1) (h3 : b^3≠c^3)
    (he : N (b+c) (b*c) v = L (b+c) (b*c) v*(t+u)) :
    goal (b+c) (b*c) v ≠ 0 := by
  have ne {p q : K} (h : p≠q) : p+q≠0 := by
    rw [←CharTwo.sub_eq_add];exact sub_ne_zero.mpr h
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  have sq (p q : K) : (p+q)^2=p^2+q^2 := by rw [add_sq,h2,zero_mul,zero_mul,add_zero]
  have ha : v^2+1≠0 := by simpa only [sq,one_pow] using pow_ne_zero 2 (ne hv1)
  have hq : (b+c)^2+b*c≠0 := by
    intro e
    have z : (b+c)*((b+c)^2+b*c)=b^3+c^3 := by
      rw [show (b+c)*((b+c)^2+b*c)=tx false (b+c) (b*c) by unfold tx; simp;ring]
      exact transfer false b c
    exact ne h3 (by rw [←z,e,mul_zero])
  have hr : (b+c)^2+(b*c)^2+1≠0 := by
    rw [show (b+c)^2+(b*c)^2+1=((b+1)*(c+1))^2 by
      rw [sq,mul_pow,mul_pow,sq,sq,one_pow];ring]
    exact pow_ne_zero _ (mul_ne_zero (ne hb1) (ne hc1))
  have hs : v^4+(b+c)^2*v^2+(b*c)^2≠0 := by
    rw [show v^4+(b+c)^2*v^2+(b*c)^2=((v+b)*(v+c))^2 by
      rw [sq,mul_pow,mul_pow,sq,sq];ring]
    exact pow_ne_zero _ (mul_ne_zero (ne hvb) (ne hvc))
  have ht := nonunit rfl rfl (ne hbc) hv1 hbt hbu htu he
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (ne hbc) (pow_ne_zero _ (mul_ne_zero hb hc))) (pow_ne_zero _ ht))
    (pow_ne_zero _ ha)) (pow_ne_zero _ hq)) (pow_ne_zero _ hr)) (pow_ne_zero _ hs)

end Young320.One

/- Packed -/
namespace Young320.Packed
open Finset

def ones (n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 26 n)) 1) 67108863

def pack : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => 2^26 * pack n (fun i => f (i+1)) + f 0

def Fits (n : Nat) (f : Nat → Nat) := ∀ i< n, f i < 2^26

theorem pack_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i< n, f i=g i) :
    pack n f=pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,h 0 (by omega),ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1))
      (fun i hi => h (i+1) (by omega))]

theorem pack_add (n : Nat) (f g : Nat → Nat) :
    pack n f + pack n g = pack n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun i => f (i+1)) (fun i => g (i+1))
    rw [pack,pack,pack,←e,Nat.mul_add]
    omega

theorem pack_scale (n c : Nat) (f : Nat → Nat) :
    c * pack n f = pack n (fun i => c*f i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack,Nat.mul_add,Nat.mul_left_comm c,ih]

theorem pack_sub {n : Nat} {f g : Nat → Nat} (h : ∀ i< n, g i ≤ f i) :
    pack n f - pack n g = pack n (fun i => f i - g i) := by
  have e : pack n (fun i => f i-g i) + pack n g = pack n f := by
    rw [pack_add]
    exact pack_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

theorem pack_zero (n : Nat) : pack n (fun _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,ih,Nat.mul_zero,Nat.add_zero]

theorem ones_eq (n : Nat) : ones n = pack n (fun _ => 1) := by
  have e : 2^(26*n) = 67108863 * pack n (fun _ => 1) + 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,Nat.pow_add,ih,pack]
      omega
  change ((1 <<< (26*n))-1)/67108863=_
  rw [Nat.shiftLeft_eq,Nat.one_mul,e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem pack_const (n c : Nat) : c*ones n=pack n (fun _ => c) := by
  rw [ones_eq,pack_scale]
  exact pack_congr (fun _ _ => Nat.mul_one _)

theorem pack_bit {n : Nat} {f : Nat → Nat} (h : Fits n f) (i : Nat)
    {j : Nat} (hj : j<26) :
    (pack n f).testBit (i*26+j) = if i< n then (f i).testBit j else false := by
  induction n generalizing f i with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_two_pow_mul_add _ (h 0 (by omega))]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [if_neg (by omega),show i.succ*26+j-26=i*26+j by omega]
      have h' : Fits n (fun i => f (i+1)) := fun i hi => h (i+1) (by omega)
      rw [ih h']
      simp only [Nat.succ_lt_succ_iff]

theorem bits_ext {x y : Nat} (h : ∀ i j : Nat, j<26 →
    x.testBit (i*26+j)=y.testBit (i*26+j)) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro z
  have e := h (z/26) (z%26) (by omega)
  rwa [Nat.div_add_mod'] at e

theorem pack_inj {n : Nat} {f g : Nat → Nat} (hf : Fits n f) (hg : Fits n g)
    (e : pack n f=pack n g) {i : Nat} (hi : i< n) : f i=g i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<26
  · have e' := congrArg (fun x : Nat => x.testBit (i*26+j)) e
    simpa only [pack_bit hf i h, pack_bit hg i h,if_pos hi] using e'
  · have hh : (2:Nat)^26 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hf i hi) hh),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hg i hi) hh)]

theorem pack_shift {n k b : Nat} {f : Nat → Nat} (hf : Fits n f) (h : k+b ≤ 26) :
    ((pack n f >>> k) &&& ((2^b-1)*ones n)) =
      pack n (fun i => (f i >>> k)%2^b) := by
  have hb : (2:Nat)^b ≤ 2^26 := Nat.pow_le_pow_right (by decide) (by omega)
  have hb' := Nat.two_pow_pos b
  have h₁ : Fits n (fun _ => 2^b-1) := fun _ _ => by change 2^b-1<2^26; omega
  have h₂ : Fits n (fun i => (f i >>> k)%2^b) := fun _ _ =>
    Nat.lt_of_lt_of_le (Nat.mod_lt _ hb') hb
  rw [pack_const]
  apply bits_ext
  intro i j hj
  rw [Nat.testBit_and,Nat.testBit_shiftRight,pack_bit h₁ i hj,pack_bit h₂ i hj]
  by_cases hi : i< n
  · rw [if_pos hi,if_pos hi,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
    by_cases hj' : j< b
    · rw [show k+(i*26+j)=i*26+(k+j) by omega,pack_bit hf i (by omega),if_pos hi,
        Nat.testBit_shiftRight,decide_eq_true hj',Bool.true_and,Bool.and_true]
    · simp [hj']
  · simp [hi]

theorem pack_lt {n : ℕ} {f : ℕ → ℕ} (hf : Fits n f) :
    pack n f < 2^(26*n) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (f:=fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    have h₀ := hf 0 (by omega)
    rw [pack,Nat.mul_succ,Nat.pow_add]
    omega

theorem pack_sum (n : ℕ) (f : ℕ → ℕ) :
    pack n f = ∑ i ∈ range n, f i*2^(26*i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,ih,Finset.sum_range_succ',Finset.mul_sum]
    apply congrArg₂ Nat.add
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.mul_succ,Nat.pow_add]
      rw [Nat.mul_comm (2^26),Nat.mul_assoc]
    · simp

theorem represent {x n : ℕ} (h : x < 2^(26*n)) :
    ∃ f : ℕ → ℕ, Fits n f ∧ pack n f=x := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => 0,fun _ h => by omega,?_⟩
    simp [pack] at h ⊢
    omega
  | succ n ih =>
    have hi : x / 2^26 < 2^(26*n) := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0<(2:ℕ)^26)]
      rwa [Nat.mul_succ,Nat.pow_add] at h
    obtain ⟨f,hf,he⟩ := ih hi
    let g : ℕ → ℕ := fun i => if i=0 then x%2^26 else f (i-1)
    refine ⟨g,?_,?_⟩
    · rintro (_|i) hi
      · simp only [g,if_true]; omega
      · simpa only [g, Nat.succ_ne_zero,if_false,Nat.succ_sub_one] using hf i (by omega)
    · rw [pack]
      simp only [g,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,if_true,he]
      omega

def mask : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (Nat.shiftLeft (mask n) 4992) (Nat.mul 31 (ones 96))

theorem mask_zero {n i j : ℕ} (h : i%192 ≥ 96 ∨ i/192 ≥ n) (hj : j<26) :
    (mask n).testBit (i*26+j) = false := by
  have hf : Fits 96 (fun _ => 31) := fun _ _ => by change 31 < (2:ℕ)^26; decide
  have hb : 31 * ones 96 < 2^(26*192) := by
    rw [pack_const]
    exact (pack_lt hf).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  induction n generalizing i with
  | zero => simp [mask]
  | succ n ih =>
    change (((mask n <<< 4992) + 31 * ones 96).testBit _) = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm (mask n),Nat.testBit_two_pow_mul_add _ hb]
    by_cases hi : i<192
    · rw [if_pos (by omega),pack_const,pack_bit hf i hj,if_neg (by omega)]
    · rw [if_neg (by omega),show i*26+j-26*192=(i-192)*26+j by omega]
      exact ih (by omega)

def Short (f : ℕ → ℕ) : Prop :=
  ∀ i < 24576, f i ≠ 0 → i%192 < 96 ∧ i/192 < 64

theorem short_of_mask {f : ℕ → ℕ} (hf : Fits 24576 f)
    (hm : pack 24576 f &&& mask 64 = pack 24576 f) : Short f := by
  intro i hi hn
  by_contra! hb
  apply hn
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<26
  · have h := congrArg (fun w : ℕ => w.testBit (i*26+j)) hm
    rw [Nat.testBit_and,mask_zero (by omega) hj,Bool.and_false,
      pack_bit hf i hj,if_pos hi] at h
    simpa using h.symm
  · rw [Nat.testBit_lt_two_pow ((hf i hi).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp

end Young320.Packed

namespace Young320.Packed
open Finset

def Small (f : ℕ → ℕ) : Prop := ∀ i < 24576, f i < 32

theorem Small.fits {f : ℕ → ℕ} (h : Small f) : Fits 24576 f :=
  fun i hi => (h i hi).trans (by decide)

def conv (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range 24576, if i ≤ k then f i * g (k-i) else 0

theorem fits_conv {f g : ℕ → ℕ} (hf : Small f) (hg : Small g) :
    Fits 24576 (conv f g) := by
  intro k hk
  calc
    _ ≤ ∑ _i ∈ range 24576, (32:ℕ) * 32 := by
      refine Finset.sum_le_sum fun i hi => ?_
      split
      · exact Nat.mul_le_mul (hf i (mem_range.mp hi)).le (hg (k-i) (by omega)).le
      · omega
    _ < _ := by rw [sum_const,card_range]; decide

def val {R : Type} [Semiring R] (m : ℕ → R) (f : ℕ → ℕ) : R :=
  ∑ i ∈ range 24576, (f i:R) * m i

theorem conv_eq (f g : ℕ → ℕ) {k : ℕ} (hk : k < 24576) :
    conv f g k =
    ∑ i ∈ range 24576, ∑ j ∈ range 24576, if i+j=k then f i*g j else 0 := by
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_eq_single_of_mem (k-i) (mem_range.mpr (by omega))]
  · by_cases h : i≤ k
    · rw [if_pos h,if_pos (by omega)]
    · rw [if_neg h,if_neg (by omega)]
  · intro j _ hj
    rw [if_neg (by omega)]

theorem val_mul {R : Type} [Semiring R] (m : ℕ → R)
    {f g : ℕ → ℕ} (hf : Short f) (hg : Short g)
    (h : ∀ i j, i%192<96 → j%192<96 → m (i+j)=m i*m j) :
    val m f * val m g = val m (conv f g) := by
  unfold val
  calc
    _ = ∑ i ∈ range 24576, ∑ j ∈ range 24576, ∑ k ∈ range 24576,
        ((if i+j=k then f i*g j else 0 : ℕ):R) * m k := by
      rw [sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases a : f i=0
      · simp [a]
      by_cases b : g j=0
      · simp [b]
      obtain ⟨ai,bi⟩ := hf i (mem_range.mp hi) a
      obtain ⟨aj,bj⟩ := hg j (mem_range.mp hj) b
      rw [Finset.sum_eq_single_of_mem (i+j) (mem_range.mpr (by omega))]
      · rw [if_pos rfl,h _ _ ai aj,Nat.cast_mul,mul_assoc,mul_assoc,
          ← mul_assoc (m i), ← mul_assoc (g j:R), Nat.cast_comm (g j) (m i)]
      · intro k _ hk
        simp [Ne.symm hk]
    _ = _ := by
      symm
      apply Eq.trans (b:=∑ k ∈ range 24576, ∑ i ∈ range 24576, ∑ j ∈ range 24576,
        ((if i+j=k then f i*g j else 0 : ℕ):R) * m k)
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [conv_eq _ _ (mem_range.mp hk)]
        simp only [Nat.cast_sum,sum_mul]
      · rw [sum_comm]
        exact Finset.sum_congr rfl (fun i _ => sum_comm)

theorem pack_mul {f g : ℕ → ℕ} (hf : Short f) (hg : Short g) :
    pack 24576 f * pack 24576 g = pack 24576 (conv f g) := by
  have h := val_mul (fun i => (2:ℕ)^(26*i)) hf hg
    (by intro i j _ _; rw [Nat.mul_add,Nat.pow_add])
  have E (w : ℕ → ℕ) : pack 24576 w = val (fun i => (2:ℕ)^(26*i)) w := by
    exact (pack_sum 24576 w).trans (Finset.sum_congr rfl (fun i _ => by rw [Nat.cast_id]))
  exact (congrArg₂ Nat.mul (E f) (E g)).trans (h.trans (E _).symm)

variable {R : Type} [CommRing R]
def mon (t y : R) (i : ℕ) : R := t^(i%192)*y^(i/192)

theorem mon_mul (t y : R) (i j : ℕ) (hi : i%192<96) (hj : j%192<96) :
    mon t y (i+j) = mon t y i * mon t y j := by
  unfold mon
  rw [show (i+j)%192 = i%192+j%192 by omega,show (i+j)/192 = i/192+j/192 by omega,
    pow_add,pow_add]
  ring

end Young320.Packed

namespace Young320.Packed
open Finset
variable {R : Type} [CommRing R]

structure W where
  raw : ℕ
  ok : Bool := true

def red (x : ℕ) := Nat.land x (Nat.mul 31 (ones 24576))
def clean (x : ℕ) := Nat.beq (Nat.land x (mask 64)) x
def even (x : ℕ) := Nat.beq (Nat.land x (ones 24576)) 0

def enc (i : ℕ) := W.mk (Nat.shiftLeft 1 (Nat.mul 26 i)) true
def add (a b : W) : W := ⟨red (Nat.add a.raw b.raw),a.ok && b.ok⟩
def neg (a : W) : W := ⟨red (Nat.mul 31 a.raw),a.ok⟩
def mul (a b : W) : W :=
  ⟨red (Nat.mul a.raw b.raw),a.ok && b.ok && clean a.raw && clean b.raw⟩
def half (a : W) : W :=
  ⟨Nat.div a.raw 2, a.ok && even a.raw⟩
def zero (a : W) : Bool := a.ok && even a.raw

def Div2 (b : ℕ) (x y : R) : Prop := ∃ q : R, x = y + 2^b * q

theorem Div2.refl (b : ℕ) (x : R) : Div2 b x x := ⟨0,by ring⟩

theorem Div2.trans {b : ℕ} {x y z : R} (h : Div2 b x y) (h' : Div2 b y z) :
    Div2 b x z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p+q,by rw [hp,hq]; ring⟩

theorem Div2.weaken {b k : ℕ} {x y : R} (h : Div2 b x y) (hk : k≤ b) :
    Div2 k x y := by
  obtain ⟨p,hp⟩ := h
  refine ⟨2^(b-k)*p,?_⟩
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hk,hp]

theorem Div2.plus {b : ℕ} {x y z t : R} (h : Div2 b x y) (h' : Div2 b z t) :
    Div2 b (x+z) (y+t) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p+q,by rw [hp,hq]; ring⟩

theorem Div2.times {b : ℕ} {x y z t : R} (h : Div2 b x y) (h' : Div2 b z t) :
    Div2 b (x*z) (y*t) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p*z+y*q,by rw [hp,hq]; ring⟩

theorem Div2.negative {b : ℕ} {x y : R} (h : Div2 b x y) (hb : b≤5) :
    Div2 b (31*x) (-y) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨31*p + 2^(5-b)*y,?_⟩
  rw [hp,mul_add (2^b),←mul_assoc _ _ y,←pow_add,Nat.add_sub_of_le hb]
  ring

theorem Div2.div [IsDomain R] [CharZero R] {b : ℕ} {x y : R}
    (h : Div2 (b+1) (2*x) (2*y)) : Div2 b x y := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q,mul_left_cancel₀ (by simp : (2:R) ≠ 0) ?_⟩
  rw [hq,pow_succ]
  ring

def Sem (t y : R) (b : ℕ) (a : W) (x : R) : Prop :=
  a.ok = true → ∃ f : ℕ → ℕ, Small f ∧ a.raw = pack 24576 f ∧
      Div2 b (val (mon t y) f) x

variable {t y : R} {b : ℕ} {a a' : W} {x x' : R}

theorem val_mod (m : ℕ → R) (f : ℕ → ℕ) :
    Div2 5 (val m (fun i => f i%32)) (val m f) := by
  refine ⟨-val m (fun i => f i/32),?_⟩
  unfold val
  rw [mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (f i % 32 : ℕ) + 32*(f i/32) = f i := Nat.mod_add_div _ _
  have hh := congrArg (fun z : ℕ => (z:R)) h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh
  rw [← hh]; ring

theorem red_eq {f : ℕ → ℕ} (hf : Fits 24576 f) :
    red (pack 24576 f) = pack 24576 (fun i => f i%32) := by
  change pack 24576 f &&& 31*ones 24576 = _
  have h := pack_shift (k:=0) (b:=5) hf (by decide)
  simpa only [Nat.shiftRight_zero,show (2:ℕ)^5=32 by decide,show (32:ℕ)-1=31 by decide] using h

theorem sem_red (hb : b≤5) {f : ℕ → ℕ} (hf : Fits 24576 f)
    (he : a.raw = red (pack 24576 f))
    (hv : Div2 b (val (mon t y) f) x) :
    ∃ g : ℕ → ℕ, Small g ∧ a.raw=pack 24576 g ∧ Div2 b (val (mon t y) g) x :=
  ⟨_,fun _ _ => Nat.mod_lt _ (by decide : 0<32),he.trans (red_eq hf),
    ((val_mod _ _).weaken hb).trans hv⟩

theorem Sem.weaken {k : ℕ} (h : Sem t y b a x) (hk : k≤ b) : Sem t y k a x := by
  intro ho
  obtain ⟨f,hf,he,hv⟩ := h ho
  exact ⟨f,hf,he,hv.weaken hk⟩

theorem Sem.plus (h : Sem t y b a x) (h' : Sem t y b a' x') (hb : b≤5) :
    Sem t y b (add a a') (x+x') := by
  intro hok
  obtain ⟨ha,ha'⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨f,hf,he,hv⟩ := h ha
  obtain ⟨g,hg,he',hv'⟩ := h' ha'
  refine sem_red (a:=add a a') hb (f:=fun i => f i+g i) ?_ ?_ ?_
  · intro i hi
    exact (Nat.add_lt_add (hf i hi) (hg i hi)).trans (by decide)
  · change red (a.raw+a'.raw)=_
    rw [he,he',pack_add]
  · have hh := hv.plus hv'
    simpa only [val,Nat.cast_add,add_mul,Finset.sum_add_distrib] using hh

theorem Sem.negative (h : Sem t y b a x) (hb : b≤5) : Sem t y b (neg a) (-x) := by
  intro hok
  obtain ⟨f,hf,he,hv⟩ := h hok
  refine sem_red (a:=neg a) hb (f:=fun i => 31*f i) ?_ ?_ ?_
  · intro i hi
    have := hf i hi
    change 31*f i<2^26
    omega
  · change red (31*a.raw)=_
    rw [he,pack_scale]
  · have hh := hv.negative hb
    simpa only [val,Nat.cast_mul,Nat.cast_ofNat,Finset.mul_sum,mul_assoc] using hh

theorem Sem.times (h : Sem t y b a x) (h' : Sem t y b a' x') (hb : b≤5) :
    Sem t y b (mul a a') (x*x') := by
  intro hok
  change (a.ok && a'.ok && clean a.raw && clean a'.raw)=true at hok
  simp only [Bool.and_eq_true,clean,Nat.beq_eq] at hok
  obtain ⟨⟨⟨ha,ha'⟩,hc⟩,hc'⟩ := hok
  obtain ⟨f,hf,he,hv⟩ := h ha
  obtain ⟨g,hg,he',hv'⟩ := h' ha'
  have hs := short_of_mask hf.fits (he ▸ hc)
  have hs' := short_of_mask hg.fits (he' ▸ hc')
  refine sem_red (a:=mul a a') hb (fits_conv hf hg) ?_ ?_
  · change red (a.raw*a'.raw)=_
    rw [he,he',pack_mul hs hs']
  · rw [←val_mul _ hs hs' (mon_mul t y)]
    exact hv.times hv'

end Young320.Packed

namespace Young320.Packed
open Finset
variable {R : Type} [CommRing R]
variable {t y : R} {b : ℕ} {a : W} {x : R}

theorem twice {f : ℕ → ℕ} (hf : Small f) (he : even (pack 24576 f) = true) :
    ∃ g : ℕ → ℕ, Small g ∧ pack 24576 f = 2*pack 24576 g ∧
      ∀ m : ℕ → R, val m f = 2*val m g := by
  simp only [even,Nat.beq_eq] at he
  have hh : pack 24576 (fun i => f i%2) = pack 24576 (fun _ => 0) := by
    have h := pack_shift (k:=0) (b:=1) hf.fits (by decide)
    rw [pack_zero,← he]
    symm
    change pack 24576 f &&& ones 24576 = _
    simpa only [Nat.shiftRight_zero,Nat.pow_one,show (2:ℕ)-1=1 by decide,Nat.one_mul] using h
  have hh' : ∀ i < 24576, f i=2*(f i/2) := by
    intro i hi
    have h : f i % 2 = 0 :=
      pack_inj (fun _ _ => (Nat.mod_lt _ (by decide : 0<2)).trans (by decide))
        (fun _ _ => by decide) hh hi
    omega
  refine ⟨(fun i => f i/2),fun i hi => (Nat.div_le_self _ _).trans_lt (hf i hi),?_,?_⟩
  · rw [pack_scale]
    exact pack_congr hh'
  · intro m
    unfold val
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := congrArg (fun n : ℕ => (n:R)) (hh' i (mem_range.mp hi))
    simp only [Nat.cast_mul,Nat.cast_ofNat] at h
    rw [h,mul_assoc]

theorem Sem.halve [IsDomain R] [CharZero R] (h : Sem t y (b+1) a (2*x)) :
    Sem t y b (half a) x := by
  intro hok
  obtain ⟨ha,he⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨f,hf,hw,hv⟩ := h ha
  obtain ⟨g,hg,hg',hp⟩ := twice (R:=R) hf (hw ▸ he)
  refine ⟨g,hg,?_,?_⟩
  · change a.raw/2=_
    rw [hw,hg',Nat.mul_div_cancel_left _ (by decide)]
  · rw [hp] at hv
    exact hv.div

theorem sem_enc (t y : R) (b i : ℕ) (hi : i<24576) :
    Sem t y b (enc i) (mon t y i) := by
  intro _
  refine ⟨fun j => if j=i then 1 else 0,?_,?_,?_⟩
  · intro j _
    change (if j=i then 1 else 0 : ℕ) < 32
    split <;> decide
  · rw [pack_sum,Finset.sum_eq_single_of_mem i (mem_range.mpr hi)]
    · change 1 <<< (26*i)=_
      rw [Nat.shiftLeft_eq,if_pos rfl]
    · intro j _ hj
      simp [hj]
  · unfold val
    rw [Finset.sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp only [if_true,Nat.cast_one,one_mul]
      exact Div2.refl _ _
    · intro j _ hj
      simp [hj]

def witness (x : ℕ) : W := ⟨red x, decide (x < 1 <<< 638976)⟩

theorem sem_witness (t y : R) (x : ℕ) :
    ∃ r : R, Sem t y 1 (witness x) r := by
  by_cases h : (witness x).ok=true
  · change decide (x < 1 <<< 638976)=true at h
    have hh := of_decide_eq_true h
    rw [Nat.shiftLeft_eq,Nat.one_mul] at hh
    obtain ⟨f,hf,hp⟩ := represent (n:=24576) hh
    refine ⟨val (mon t y) f,fun _ => ?_⟩
    exact sem_red (a:=witness x) (by decide) hf (congrArg red hp.symm) (Div2.refl _ _)
  · exact ⟨0,fun h' => False.elim (h h')⟩

variable {K : Type} [Field K] [CharP K 2]

theorem Sem.vanish (φ : R →+* K) (h : Sem t y 1 a x) (hz : zero a=true) : φ x = 0 := by
  obtain ⟨ha,he⟩ := Bool.and_eq_true_iff.mp hz
  obtain ⟨f,hf,hw,q,hq⟩ := h ha
  obtain ⟨g,_,_,hp⟩ := twice (R:=R) hf (hw ▸ he)
  rw [hp] at hq
  have H : (2:K)=0 := by simpa using (CharP.cast_eq_zero K 2)
  have e := congrArg φ hq
  simpa only [map_mul,map_add,map_ofNat,pow_one,H,zero_mul,add_zero] using e.symm

end Young320.Packed

/- Alu -/
namespace Young320.Mixed

structure Vec (A : Type) where
  h : A
  g : A
  d : A
  l : A

namespace Vec
def shift {A : Type} [OfNat A 2] [Mul A] [Sub A] (s : Vec A) : Vec A :=
  ⟨s.h*s.h-2,s.g*s.g-2,s.d*s.d-2*(s.l*s.l),s.l*s.l⟩

def map {A B : Type} (φ : A → B) (s : Vec A) : Vec B :=
  ⟨φ s.h,φ s.g,φ s.d,φ s.l⟩
end Vec

inductive E
  | one | h | g | d | l
  | plus (a b : E) | times (a b : E) | neg (a : E)

namespace E
instance : OfNat E 1 := ⟨one⟩
instance : OfNat E 2 := ⟨plus one one⟩
instance : Add E := ⟨plus⟩
instance : Neg E := ⟨neg⟩
instance : Mul E := ⟨times⟩
instance : Sub E := ⟨fun a b => plus a (neg b)⟩

def ev {A : Type} [OfNat A 1] [Add A] [Mul A] [Neg A] (s : Vec A) : E → A
  | one => 1
  | h => s.h
  | g => s.g
  | d => s.d
  | l => s.l
  | plus a b => ev s a + ev s b
  | times a b => ev s a * ev s b
  | neg a => -(ev s a)

def subE : E → E
  | one => 1
  | h => h*h-2
  | g => g*g-2
  | d => d*d-2*(l*l)
  | l => l*l
  | plus a b => subE a + subE b
  | times a b => subE a * subE b
  | neg a => -subE a

def delta : E → E
  | one | l => 1-1
  | h | g => 1
  | d => l*l
  | plus a b => delta a + delta b + a*b
  | times a b => delta a * (b*b) + subE a * delta b
  | neg a => a*a-delta a

variable {A : Type} [CommRing A]

theorem ev_subE (s : Vec A) (e : E) : ev s (subE e)=ev s.shift e := by
  induction e with
  | h => change s.h*s.h + -(1+1) = s.h*s.h-2;ring
  | g => change s.g*s.g + -(1+1) = s.g*s.g-2;ring
  | d => change s.d*s.d + -((1+1)*(s.l*s.l)) = s.d*s.d-2*(s.l*s.l);ring
  | plus a b ha hb => exact congrArg₂ (· + ·) ha hb
  | times a b ha hb => exact congrArg₂ (· * ·) ha hb
  | neg a ha => exact congrArg (fun x => -x) ha
  | _ => rfl

theorem ev_delta (s : Vec A) (e : E) : 2*ev s (delta e) =
    ev s e * ev s e - ev s.shift e := by
  induction e with
  | plus a b ha hb =>
    change 2*(ev s a.delta+ev s b.delta+ev s a*ev s b) =
      (ev s a+ev s b)*(ev s a+ev s b) - (ev s.shift a+ev s.shift b)
    rw [mul_add,mul_add,ha,hb]; ring
  | times a b ha hb =>
    change 2*(ev s a.delta * (ev s b * ev s b) + ev s a.subE * ev s b.delta) =
      (ev s a*ev s b)*(ev s a*ev s b) - ev s.shift a*ev s.shift b
    rw [ev_subE,mul_add,← mul_assoc,ha,mul_left_comm _ (ev s.shift a),hb]
    ring
  | neg a ha =>
    change 2*(ev s a * ev s a + -ev s a.delta) =
      -ev s a * -ev s a - -ev s.shift a
    rw [mul_add,mul_neg,ha]; ring
  | one => change (2:A)*(1 + -1) = 1*1-1;ring
  | h => change (2:A)*1 = s.h*s.h-(s.h*s.h-2);ring
  | g => change (2:A)*1 = s.g*s.g-(s.g*s.g-2);ring
  | d => change 2*(s.l*s.l) = s.d*s.d-(s.d*s.d-2*(s.l*s.l));ring
  | l => change (2:A)*(1 + -1) = s.l*s.l-s.l*s.l;ring

theorem ev_map {B : Type} [CommRing B] (φ : A →+* B) (s : Vec A) (e : E) :
    φ (ev s e) = ev (s.map φ) e := by
  induction e with
  | one => exact map_one φ
  | plus a b ha hb => exact (map_add φ _ _).trans (congrArg₂ (· + ·) ha hb)
  | times a b ha hb => exact (map_mul φ _ _).trans (congrArg₂ (· * ·) ha hb)
  | neg a ha => exact (map_neg φ _).trans (congrArg (fun x => -x) ha)
  | _ => rfl

end E
end Young320.Mixed

namespace Young320.Packed
open Young320.Mixed

instance : OfNat W 1 := ⟨enc 0⟩
instance : OfNat W 2 := ⟨add (enc 0) (enc 0)⟩
instance : Add W := ⟨add⟩
instance : Neg W := ⟨neg⟩
instance : Mul W := ⟨mul⟩
instance : Sub W := ⟨fun a b => add a (neg b)⟩

variable {R : Type} [CommRing R]
variable {t y : R} {b : ℕ} {a a' : W} {x x' : R}

theorem sem_one (t y : R) (b : ℕ) : Sem t y b 1 1 := by
  change Sem t y b (enc 0) 1
  simpa only [mon,show (0:ℕ)%192=0 by decide,show (0:ℕ)/192=0 by decide,pow_zero,one_mul]
    using sem_enc t y b 0 (by decide)

theorem sem_t (t y : R) (b : ℕ) : Sem t y b (enc 1) t := by
  simpa only [mon,show (1:ℕ)%192=1 by decide,show (1:ℕ)/192=0 by decide,pow_zero,pow_one,mul_one]
    using sem_enc t y b 1 (by decide)

theorem sem_y (t y : R) (b : ℕ) : Sem t y b (enc 192) y := by
  simpa only [mon,show (192:ℕ)%192=0 by decide,show (192:ℕ)/192=1 by decide,pow_zero,pow_one,one_mul]
    using sem_enc t y b 192 (by decide)

theorem sem_two (t y : R) (b : ℕ) (hb : b≤5) : Sem t y b 2 2 := by
  have h := (sem_one t y b).plus (sem_one t y b) hb
  rwa [one_add_one_eq_two] at h

theorem sem_add (hb : b≤5) (h : Sem t y b a x) (h' : Sem t y b a' x') :
    Sem t y b (a+a') (x+x') := h.plus h' hb

theorem sem_mul (hb : b≤5) (h : Sem t y b a x) (h' : Sem t y b a' x') :
    Sem t y b (a*a') (x*x') := h.times h' hb

theorem sem_sub (hb : b≤5) (h : Sem t y b a x) (h' : Sem t y b a' x') :
    Sem t y b (a-a') (x-x') := by
  rw [sub_eq_add_neg]
  exact h.plus (h'.negative hb) hb

structure Valid (t y : R) (w : Vec W) (s : Vec R) : Prop where
  h : Sem t y 5 w.h s.h
  g : Sem t y 5 w.g s.g
  d : Sem t y 5 w.d s.d
  l : Sem t y 5 w.l s.l

def next (e : E) : ℕ → Vec W → W
  | 0,w => e.ev w
  | j+1,w => let v := next e j w; half (v*v-next e j w.shift)

theorem Valid.shift_ok {w : Vec W} {s : Vec R} (H : Valid t y w s) :
    Valid t y w.shift s.shift := by
  have hb : 5≤5 := le_rfl
  have h2 := sem_two t y 5 hb
  exact ⟨sem_sub hb (sem_mul hb H.h H.h) h2,sem_sub hb (sem_mul hb H.g H.g) h2,
    sem_sub hb (sem_mul hb H.d H.d) (sem_mul hb h2 (sem_mul hb H.l H.l)),
    sem_mul hb H.l H.l⟩

theorem Valid.ev_ok {w : Vec W} {s : Vec R} (H : Valid t y w s) (e : E) :
    Sem t y 5 (e.ev w) (e.ev s) := by
  induction e with
  | one => exact sem_one t y 5
  | h => exact H.h
  | g => exact H.g
  | d => exact H.d
  | l => exact H.l
  | plus a b ha hb => exact ha.plus hb le_rfl
  | times a b ha hb => exact ha.times hb le_rfl
  | neg a ha => exact ha.negative le_rfl

theorem Valid.next_ok [IsDomain R] [CharZero R] {w : Vec W} {s : Vec R}
    (H : Valid t y w s) (e : E) (j : ℕ) (hj : j≤4) :
    Sem t y (5-j) (next e j w) (E.ev s ((E.delta^[j]) e)) := by
  induction j generalizing w s with
  | zero => exact H.ev_ok e
  | succ j ih =>
    have hh := ih H (by omega)
    have hh' := ih H.shift_ok (by omega)
    have hd := sem_sub (by omega : 5-j≤5) (sem_mul (by omega) hh hh) hh'
    rw [← E.ev_delta,show 5-j=5-(j+1)+1 by omega] at hd
    rw [Function.iterate_succ_apply']
    exact hd.halve

end Young320.Packed

/- MixedForm -/
namespace Young320.Mixed
open Young320.Packed

variable {A : Type} [CommRing A]

def B (b : Bool) (h g : A) : A :=
  if b then h^2*(h^4-5*h^2+6+(h^2-3)*g^2)+h*g*(2-h^2)
  else h*g*(g^2+h^2-4)-g^2-3*h^2+h^4

def C (b : Bool) (h g : A) : A :=
  if b then h*g*(-4+10*h^2-6*h^4+h^6)-6*h^2+5*h^4-h^6
  else g^2+3*h^2-3*h^2*g^2-h^4+h^4*g^2+2*h*g-h^3*g

def F (b : Bool) (h g d : A) : A := d^2*h*g-d*B b h g+2*C b h g

def num (b : Bool) (h g : A) : A :=
  if b then h^5+h^3*g^2+h^3+h^2*g+h*g^2 else h^4+h^3*g+h*g^3+h^2+g^2

def den (b : Bool) (h g : A) : A := if b then g else h*g

def start (b : Bool) (h g : A) : Vec A := ⟨h,g,num b h g,den b h g⟩

namespace E

theorem ev_add (s : Vec A) (x y : E) : ev s (x+y) = ev s x+ev s y := rfl
theorem ev_sub (s : Vec A) (x y : E) : ev s (x-y) = ev s x-ev s y := by
  rw [sub_eq_add_neg];rfl

def form (b : Bool) : E :=
  let three : E := 2+1
  let four : E := 2*2
  let five := four+1
  let six := 2*three
  let hg := h*g
  let h2 := h*h
  let g2 := g*g
  let h4 := h2*h2
  let h6 := h4*h2
  let beta := if b then h2*(h4-five*h2+six+(h2-three)*g2)+hg*(2-h2)
    else hg*(g2+h2-four)-g2-three*h2+h4
  let gamma := if b then hg*(-four+2*five*h2-six*h4+h6)-six*h2+five*h4-h6
    else g2+three*h2-three*h2*g2-h4+h4*g2+2*hg-h2*hg
  d*d*hg-d*l*beta+2*(l*l)*gamma

def N (b : Bool) : E :=
  let h2 := h*h
  let h3 := h2*h
  let g2 := g*g
  if b then h3*h2+h3*g2+h3+h2*g+h*g2
  else h2*h2+h3*g+h*(g2*g)+h2+g2

def X (b : Bool) : E := if b then g else h*g

theorem ev_form (b : Bool) (s : Vec A) :
    ev s (form b) = s.d^2*s.h*s.g-s.d*s.l*B b s.h s.g+2*s.l^2*C b s.h s.g := by
  cases b <;> simp only [form,ev_add,ev_sub,ev,B,C,Bool.false_eq_true,ite_false,ite_true]
    <;> ring

theorem ev_N (b : Bool) (s : Vec A) : ev s (N b) = num b s.h s.g := by
  cases b <;> simp only [N,ev_add,ev,num,Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem ev_X (b : Bool) (s : Vec A) : ev s (X b) = den b s.h s.g := by
  cases b <;> rfl

end E

def init (t y : W) (b : Bool) : Vec W :=
  let s : Vec W := ⟨t,y,1,1⟩
  ⟨t,y,(E.N b).ev s,(E.X b).ev s⟩

theorem valid (t y : A) (b : Bool) : Valid t y (init (enc 1) (enc 192) b) (start b t y) := by
  have T := sem_t t y 5
  have Y := sem_y t y 5
  have O := sem_one t y 5
  have J : Valid t y ⟨enc 1,enc 192,1,1⟩ ⟨t,y,1,1⟩ := ⟨T,Y,O,O⟩
  refine ⟨T,Y,?_,?_⟩
  · simpa only [E.ev_N,start,init] using J.ev_ok (E.N b)
  · simpa only [E.ev_X,start,init] using J.ev_ok (E.X b)

end Young320.Mixed

/- MixedCheck -/
namespace Young320.Mixed
open Young320.Packed

namespace E
def sq (x : E) := x*x
def fourth (x : E) := sq (sq x)
def eighth (x : E) := sq (fourth x)
def goal0 : E :=
  (h*sq h*eighth h)*eighth g*sq (g+1)*eighth (h+g)*fourth (h*h*h+h+g)
def goal1 : E :=
  (h*fourth h*sq (eighth h))*eighth g*(d*d+d*l+l*l)*(d*d*d+d*d*l+l*l*l)*
    fourth (h+g)*fourth (h*h*h+h+g)
def goal2 : E :=
  (h*eighth h)*eighth g*(d+l)*(h+g)*sq (h+g)*fourth (h*h*h+h+g)
end E

def scatter : ℕ → ℕ → ℕ
  | 0,x => Nat.land x 1
  | k+1,x =>
    let n := Nat.shiftLeft 1 k
    Nat.lor (scatter k x)
      (Nat.shiftLeft (scatter k (Nat.shiftRight x n)) (Nat.mul 26 n))

def fill : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,x => Nat.lor (scatter 6 x)
      (Nat.lor (Nat.shiftLeft (scatter 5 (Nat.shiftRight x 64)) 1664)
        (Nat.shiftLeft (fill k (Nat.shiftRight x 96)) 4992))

def wit (x : ℕ) : W := witness (fill 56 x)

def check (b : Bool) (e : E) (a v w : ℕ) : Bool :=
  let s := init (enc 1) (enc 192) b
  zero (next (E.form b) 1 s * wit a + next (E.form b) 2 s * wit v +
    next (E.form b) 3 s * wit w - E.ev s e)

def w00 : ℕ := 0x40000000000000000000000228200000000000000000000050440000000000000000000a0a880000000000000000001440100000000000000000000828aa00000000000000000044454040000000000000000000a220800000000000000000451410000000000000000002aa2aaa80000000000000000010001140000000000000000a8a200280000000000000001414044550000000000000000088a20a800000000000000055444554000000000000000002222a8aa000000000000001001140414000000000000000a280a2088000000000000005414004100000000000000000aa08a0888000000000000014440145040000000000000020822020280000000000000010010150111000000000000022a0280a28800000000000001141150554500000000000000aa0082088a000000000000040511451145000000000000a80808880880000000000000440144110415000000000000082822a8aa020000000000000515014141400000000000028a8880a08800000000000000504054501000000000000008aa22082280820000000000414415440510500000000000802022882a82880000000000444010141441450000000000a8a08008a82808000000000141441515151000000000000008082a0aa808aa0000000005111144155050000000000022a808082a02802a00000000014104005411511500000000802888222088a0a2000000004405154114055414000000020a0a0082a80802280000000015505441544455000000000880a0a00800a00800000000054505114145405400000000002aa0822a82aaa20000000010541100444014450000000000a2a0802aa8828200000000011014110511545400000000002a82a0822002a800
def w01 : ℕ := 0x1400000000000000000000000000000000000000000000000500000000000000000000000800000000000000000000001000000000000000000000000200000000000000000000000000000000000000000000000800000000000000000000000400000000000000000000000000000000000000000000001500000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000500000000000000000000000200000000000000000000000100000000000000000000000a0000000000000000000000110000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000100000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000150000000000000000000000080000000000000000000000140000000000000008802202a2000000000000155055111100000000000000a288a82a20a200000000000041015111404100000000000288aa0208202200000000000005400450554000000000000282828880a820000000000004554141110150000000000000a2802a0aaaa0
def w02 : ℕ := 0x10000000000000000000000080000000000000000000000050000000000000000000000280000000000000000000000000000000000000000000000080000000000000000000000040000000000000000000000020000000000000000000001540000000000000000000000aa000000000000000000001155000000000000000000000820

set_option maxHeartbeats 2000000 in
theorem check0 : check false E.goal0 w00 w01 w02=true := by decide +kernel

def w10 : ℕ := 0x2000000000000000000000000010000000000000000000008000000000000000000000010444000000000000000000002aaa00000000000000000004114540000000000000000000aaa0800000000000000000014501000000000000000000028222a0000000000000000001005004000000000000000028a8028800000000000000000014044400000000000000008a82a20000000000000000000400554400000000000000028a28202800000000000000150111140500000000000000202a22a28800000000000000015114150100000000000000aa0aa00aaa000000000000004041401105000000000000000880aa0aaa00000000000005145544111100000000000002288888aa800000000000001151141140110000000000000220800a8aaa00000000000014054105500000000000000002222222a0200000000000011001115451150000000000020a8a28228a82000000000004544545154411000000000000a22aa822228200000000001455000150044500000000002aa0082822a80a0000000000440404041111540000000000288a88a0202a80000000000051400000551144000000000200002282882020000000000051005505045454000000000a800000a802022a0000000014411515400004010000000002a280088aa22a8200000000055144011505550100000000280088a0088aaa0a0000000101551054554501540000000088a2028a022288080000000541444404501115000000000a2802a802a22080000000001041140150511505000000000a2aa0a82aa0882a0000000014040055000155110000000020822a28028880aa0000000000550014100045140000000002288a882a28a28800
def w11 : ℕ := 0x1400000000000000000000000000000000000000000000000100000000000000000000000800000000000000000000000500000000000000000000000a00000000000000000000001500000000000000000000000a00000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000001400000000000000000000000000000000000000000000001100000000000000000000000200000000000000000000000500000000000000000000000800000000000000000000000500000000000000000000000200000000000000000000001400000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000001400000000000020208020080a000000000000111500541545000000000000a00aa820a88a00000000000154544041401100000000000220a222800a8a00000000000550151141105000000000000288a000228aa000000000000144111401445000000000000880a28a2aaa20
def w12 : ℕ := 0x80000000000000000000000050000000000000000000000280000000000000000000000150000000000000000000000200000000000000000000000040000000000000000000000a0000000000000000000000010000000000000000000000800000000000000000000001144000000000000000000002a22

set_option maxHeartbeats 2000000 in
theorem check1 : check false E.goal1 w10 w11 w12=true := by decide +kernel

def w20 : ℕ := 0x22aa880000000000000000005541140000000000000000002a2a000000000000000000154051040000000000000002a88a08a8000000000000401000051051000000000000a0200a82a208000000000001040100414555000000000000002aa22aaa8800000000001000511014545100000000000a28a82a0a2a200000000000040145444511050000000000208282a8a22a080000000000145554504510040000000002a202808a2000a200000000051511145104454100000000028a000280282822000000000510405405041444000000000208022a020022a200000000444415544051551500000000a22200a2008808880000000050105504045044400000000208a8a0828a20a82a0000000010051055150514000000000a800028200282282800000005010414144410554400000008828a022aa282a28a000000001541140441144141000000888a0200208828a0aa000000551401004545041140000002a80080aaa8a80aa8aa000004055051515440050501000008820a88a8a20aa2aa8800000414415551541544455400000020aa8a08802a00a00a0000454150151105055101050000020a80a822882002aa0a0000015554050155400115510002a00200a8a820280a00280000110145550000055014000000828a20282aa02800aaa00014054455141451441004400000aa2aa0aa22820a2202000004141551144554105451000008808a000a02aaa2828a0000505540401111555504010000002aaa8a0a828082800000000410010411505410041000000022000082808aa8020000
def w21 : ℕ := 0x880000000000000000000001540000000000000000000000200000000000000000000001040000000000000000000000200000000000000000000001150000000000000000000000000000000000000000000001410000000000000000000000800000000000000000000001500000000000000000000000280000000000000000000000000000000000000000000000a000000000000000000000004100000000000000000000000800000000000000000000014100000000000000000000000a00000000000000000000000500000000000000000000008000000000000000000000010100000000000000000000002000000000000000000000011400000000000000000000000a00000000000000000000004100000000000000000000000000000000000000000000010100000000000000000000008800000000000000000000014000000000000000000000002200000000000000000000000100000000000000000000008a00000000000000000000015500000000000000000000008a00000000110110500404050500000000002aaa08822aa2a8000000000404554000450514000000000020822aaa8080880000000100505115040105040000000008028822082a8080
def w22 : ℕ := 0x10000000000000000000000020000000000000000000000040000000000000000000000000000000000000000000000400000000000000000000000020000000000000000000000010000000000000000000000220000000000000000000001410000000000000000000008880000000000000000000001440000000000000000000000880000000000000000000055510000000000000000000008a00

set_option maxHeartbeats 2000000 in
theorem check2 : check true E.goal2 w20 w21 w22=true := by decide +kernel

end Young320.Mixed

/- MixedCert -/
namespace Young320.Mixed
open Young320.Packed

variable {A : Type} [CommRing A] {K : Type} [Field K] [CharP K 2]

theorem F_map {R : Type} [CommRing R] (φ : A →+* R) (b : Bool) (h g d : A) :
    φ (F b h g d)=F b (φ h) (φ g) (φ d) := by
  cases b <;> simp only [F,B,C,Bool.false_eq_true,ite_false,ite_true,map_pow,map_mul,map_add,
    map_sub,map_neg,map_ofNat]

theorem shifted_vanish [CharZero A] [IsDomain A] (σ : A →+* A) (b : Bool)
    {h g d : A} (hh : σ h=h^2-2) (hg : σ g=g^2-2) (hd : σ d=d^2-2) (hf : F b h g d=0)
    (j : ℕ) (l : A) :
    E.ev ⟨h,g,l*d,l⟩ ((E.delta^[j]) (E.form b))=0 := by
  induction j generalizing h g d l with
  | zero =>
    rw [Function.iterate_zero_apply,E.ev_form]
    exact Eq.trans (show (l*d)^2*h*g-l*d*l*B b h g+2*l^2*C b h g=l^2*F b h g d by
      unfold F;ring) (by rw [hf,mul_zero])
  | succ j ih =>
    have sq {r : A} (e : σ r=r^2-2) : σ (σ r)=(σ r)^2-2 := by
      nth_rw 1 [e]
      rw [map_sub,map_pow,map_ofNat]
    have hf' : F b (σ h) (σ g) (σ d) = 0 := by rw [←F_map,hf,map_zero]
    have e : (Vec.mk h g (l*d) l).shift=⟨σ h,σ g,l^2*σ d,l^2⟩ := by
      rw [hh,hg,hd]
      simp only [Vec.shift,Vec.mk.injEq]
      exact ⟨by ring,by ring,by ring,by ring⟩
    apply mul_left_cancel₀ (show (2:A)≠0 by simp)
    rw [Function.iterate_succ_apply',E.ev_delta,e,ih hh hg hd hf,
      ih (sq hh) (sq hg) (sq hd) hf',zero_mul,sub_zero,mul_zero]

theorem leading_num {b : Bool} {h g d : K} (hh : h≠0) (hd : d≠0)
    (hf : F b h g d=0) : num b h g=den b h g*d := by
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  have e : d*(d*h*g-B b h g)=0 := by
    rw [F,h2,zero_mul,add_zero] at hf
    rw [←hf]
    ring
  have q := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hd)
  cases b
  · calc
      _ = B false h g + 2*(2*h*g+g^2+2*h^2) := by simp only [num,B,Bool.false_eq_true,ite_false];ring
      _ = _ := by rw [←q,h2,zero_mul,add_zero];simp only [den,Bool.false_eq_true,ite_false];ring
  · apply mul_left_cancel₀ hh
    calc
      _ = B true h g + 2*(3*h^4-3*h^2+2*h^2*g^2-h*g+h^3*g) := by
        simp only [num,B,ite_true];ring
      _ = _ := by rw [←q,h2,zero_mul,add_zero];simp only [den,ite_true];ring

omit [CharP K 2] in
theorem map_start (φ : A →+* K) (b : Bool) (h g : A) :
    (start b h g).map φ=start b (φ h) (φ g) := by
  cases b <;> simp only [start,Vec.map,num,den,Bool.false_eq_true,ite_false,ite_true,map_pow,map_mul,map_add]

theorem next_vanish [CharZero A] [IsDomain A] (φ : A →+* K) (σ : A →+* A) (b : Bool)
    {h g d : A} (hh : σ h=h^2-2) (hg : σ g=g^2-2) (hd : σ d=d^2-2) (hf : F b h g d=0)
    (h₁ : φ h≠0) (h₂ : φ d≠0) (j : ℕ) :
    φ (E.ev (start b h g) ((E.delta^[j]) (E.form b)))=0 := by
  have e := leading_num (b:=b) (g:=φ g) h₁ h₂ (by rw [←F_map,hf,map_zero])
  have z := congrArg φ (shifted_vanish σ b hh hg hd hf j (den b h g))
  rw [E.ev_map,map_zero] at z
  rw [E.ev_map,map_start,start,e]
  have dl : φ (den b h g) = den b (φ h) (φ g) := by
    cases b <;> simp only [den,Bool.false_eq_true,ite_false,ite_true,map_mul]
  simpa only [Vec.map,map_mul,dl] using z

theorem certified [CharZero A] [IsDomain A] (φ : A →+* K) {b : Bool} {e : E}
    {u v w : ℕ} (ok : check b e u v w = true) (h g : A)
    (he : ∀ j : ℕ, φ (E.ev (start b h g) ((E.delta^[j]) (E.form b)))=0) :
    E.ev (start b (φ h) (φ g)) e=0 := by
  obtain ⟨x,hx⟩ := sem_witness h g (fill 56 u)
  obtain ⟨y,hy⟩ := sem_witness h g (fill 56 v)
  obtain ⟨z,hz⟩ := sem_witness h g (fill 56 w)
  have L := valid h g b
  have k : 1≤5 := by decide
  have r1 := sem_mul k ((L.next_ok (E.form b) 1 (by decide)).weaken (by decide)) hx
  have r2 := sem_mul k ((L.next_ok (E.form b) 2 (by decide)).weaken (by decide)) hy
  have r3 := sem_mul k ((L.next_ok (E.form b) 3 (by decide)).weaken (by decide)) hz
  have q := sem_sub k (sem_add k (sem_add k r1 r2) r3) ((L.ev_ok e).weaken k)
  have z := q.vanish φ ok
  simp only [map_sub,map_add,map_mul,he,zero_mul,zero_add,zero_sub,neg_eq_zero] at z
  rwa [E.ev_map,map_start] at z

theorem ev0 (s : Vec A) : E.ev s E.goal0 =
    s.h^11*s.g^8*(s.g+1)^2*(s.h+s.g)^8*(s.h^3+s.h+s.g)^4 := by
  simp only [E.goal0,E.eighth,E.fourth,E.sq,E.ev]
  ring
theorem ev1 (s : Vec A) : E.ev s E.goal1 =
    s.h^21*s.g^8*(s.d^2+s.d*s.l+s.l^2)*(s.d^3+s.d^2*s.l+s.l^3)*
      (s.h+s.g)^4*(s.h^3+s.h+s.g)^4 := by
  simp only [E.goal1,E.eighth,E.fourth,E.sq,E.ev]
  ring
theorem ev2 (s : Vec A) : E.ev s E.goal2 =
    s.h^9*s.g^8*(s.d+s.l)*(s.h+s.g)^3*(s.h^3+s.h+s.g)^4 := by
  simp only [E.goal2,E.eighth,E.fourth,E.sq,E.ev]
  ring

theorem obstruction [CharZero A] [IsDomain A] (φ : A →+* K) (σ : A →+* A) (b : Bool)
    {h g d : A} (hh : σ h=h^2-2) (hg : σ g=g^2-2) (hd : σ d=d^2-2) (hf : F b h g d=0)
    (H : φ h≠0) (G : φ g≠0) (D : φ d≠0) (U : φ h+φ g≠0) (V : φ h^3+φ h+φ g≠0) :
    if b then φ d+1=0 else φ g+1=0 ∧ (φ d^2+φ d+1=0 ∨ φ d^3+φ d^2+1=0) := by
  have hv := next_vanish φ σ b hh hg hd hf H D
  have en := leading_num (b:=b) (g:=φ g) H D (by rw [←F_map,hf,map_zero])
  cases b
  · have x := certified φ check0 h g hv
    have y := certified φ check1 h g hv
    rw [ev0] at x
    rw [ev1] at y
    dsimp only [start] at x y
    rw [en] at y
    let X := den false (φ h) (φ g)
    have nx : X≠0 := mul_ne_zero H G
    rw [show (X*φ d)^2+X*φ d*X+X^2=X^2*(φ d^2+φ d+1) by ring,
        show (X*φ d)^3+(X*φ d)^2*X+X^3=X^3*(φ d^3+φ d^2+1) by ring] at y
    simp only [mul_eq_zero,pow_eq_zero_iff (by decide : 11≠0),pow_eq_zero_iff (by decide : 8≠0),
      pow_eq_zero_iff (by decide : 2≠0),pow_eq_zero_iff (by decide : 4≠0),H,G,U,V,
      false_or,or_false] at x
    simp only [mul_eq_zero,pow_eq_zero_iff (by decide : 21≠0),pow_eq_zero_iff (by decide : 8≠0),
      pow_eq_zero_iff (by decide : 2≠0),pow_eq_zero_iff (by decide : 3≠0),
      pow_eq_zero_iff (by decide : 4≠0),H,G,U,V,nx,false_or,or_false] at y
    exact ⟨x,y⟩
  · have z := certified φ check2 h g hv
    rw [ev2] at z
    dsimp only [start] at z
    rw [en,show den true (φ h) (φ g)=φ g by rfl] at z
    rw [show φ g*φ d+φ g=φ g*(φ d+1) by ring] at z
    simp only [mul_eq_zero,pow_eq_zero_iff (by decide : 9≠0),pow_eq_zero_iff (by decide : 8≠0),
      pow_eq_zero_iff (by decide : 3≠0),pow_eq_zero_iff (by decide : 4≠0),
      H,G,U,V,false_or,or_false] at z
    exact z

end Young320.Mixed

/- MixedOrders -/
namespace Young320.Mixed

def T {K : Type*} [Field K] (x : K) : K := x+x⁻¹

variable {K : Type*} [Field K] [CharP K 2] {x y : K}

theorem tr_ne_zero (hx : x≠0) (hx1 : x≠1) : T x≠0 := by
  intro h
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  have e : (x-1)^2=0 := by
    calc
      _ = x*T x - 2*x := by unfold T;field_simp;ring
      _ = 0 := by rw [h,h2,mul_zero,zero_mul,sub_zero]
  exact hx1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero e))

theorem tr_sep (hx : x≠0) (hy : y≠0) (he : x≠y) (hs : x*y≠1) : T x+T y≠0 := by
  intro h
  have e : (x+y)*(x*y+1)=0 := by
    calc
      _ = x*y*(T x+T y) := by unfold T;field_simp;ring
      _ = 0 := by rw [h,mul_zero]
  rw [←CharTwo.sub_eq_add,←CharTwo.sub_eq_add] at e
  exact mul_ne_zero (sub_ne_zero.mpr he) (sub_ne_zero.mpr hs) e

theorem tr_cube (hx : x≠0) : T x^3 + T x=T (x^3) := by
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  calc
    _ = T (x^3)+2*(2*T x) := by unfold T;field_simp;ring
    _ = _ := by rw [h2,zero_mul,add_zero]

omit [CharP K 2] in
theorem tr_three (hx : x≠0) : x^3-1=(T x+1)*x*(x-1) := by
  unfold T;field_simp;ring

theorem tr_five (hx : x≠0) (h : T x^2+T x+1=0) : x^5=1 := by
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  apply sub_eq_zero.mp
  calc
    _ = (T x^2+T x+1-2)*x^2*(x-1) := by unfold T;field_simp;ring
    _ = 0 := by rw [h,h2,sub_zero,zero_mul,zero_mul]

theorem tr_seven (hx : x≠0) (h : T x^3+T x^2+1=0) : x^7=1 := by
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  apply sub_eq_zero.mp
  calc
    _ = (T x^3+T x^2+1-2*(T x+1))*x^3*(x-1) := by unfold T;field_simp;ring
    _ = 0 := by rw [h,h2,zero_mul,sub_zero,zero_mul,zero_mul]

theorem impossible {n : ℕ} {t h g : K}
    (ht : t≠0) (hh : h≠0) (hg : g≠0) (hh1 : h≠1) (hg1 : g≠1)
    (ord : ∀ j : ℕ, t^j=1 → n∣j) (hn : h^n=1) (gn : g^n=1)
    (hs : T h + T g≠0)
    (e : T t+1=0 ∨ T g+1=0 ∧ (T t^2+T t+1=0 ∨ T t^3+T t^2+1=0)) : False := by
  have u {z : K} {k : ℕ} (ez : z^n=1) (hk : n∣k) : z^k=1 := by
    obtain ⟨a,rfl⟩ := hk
    rw [pow_mul,ez,one_pow]
  rcases e with e|⟨p,q⟩
  · have hn3 := ord 3 (sub_eq_zero.mp (by rw [tr_three ht,e,zero_mul,zero_mul]))
    have a : T h+1=0 := by
      have r := sub_eq_zero.mpr (u hn hn3)
      rw [tr_three hh] at r
      exact (mul_eq_zero.mp ((mul_eq_zero.mp r).resolve_right (sub_ne_zero.mpr hh1))).resolve_right hh
    have b : T g+1=0 := by
      have r := sub_eq_zero.mpr (u gn hn3)
      rw [tr_three hg] at r
      exact (mul_eq_zero.mp ((mul_eq_zero.mp r).resolve_right (sub_ne_zero.mpr hg1))).resolve_right hg
    apply hs
    rw [←CharTwo.sub_eq_add]
    exact sub_eq_zero.mpr (add_right_cancel (a.trans b.symm))
  · have eg : g^3=1 := sub_eq_zero.mp (by rw [tr_three hg,p,zero_mul,zero_mul])
    rcases q with q|q
    · have g5 := u gn (ord 5 (tr_five ht q))
      have g6 : g^6=1 := by rw [show 6=3*2 from rfl,pow_mul,eg,one_pow]
      rw [show (6:ℕ)=5+1 from rfl,pow_succ,g5,one_mul] at g6
      exact hg1 g6
    · have g7 := u gn (ord 7 (tr_seven ht q))
      rw [show (7:ℕ)=3*2+1 from rfl,pow_succ,pow_mul,eg,one_pow,one_mul] at g7
      exact hg1 g7

end Young320.Mixed

/- Cyclotomic -/
namespace Young320

-- The following two integral cyclotomic lemmas also serve in our A358783 development.

open Polynomial

theorem sendRoot {n : ℕ} (hn : 0< n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {S : Type} [CommRing S] [IsDomain S] (η : S) (hη : IsPrimitiveRoot η n) :
    ∃ ψ : (Algebra.adjoin ℤ ({ζ} : Set ℂ)) →+* S,
      ψ ⟨ζ,Algebra.self_mem_adjoin_singleton ℤ ζ⟩ = η := by
  have h : (minpoly ℤ ζ).eval₂ (Int.castRingHom S) η=0 := by
    rw [←cyclotomic_eq_minpoly hζ hn,eval₂_eq_eval_map,map_cyclotomic]
    exact hη.isRoot_cyclotomic hn
  let e := minpoly.equivAdjoin (hζ.isIntegral hn)
  let r := AdjoinRoot.root (minpoly ℤ ζ)
  have he : e r = ⟨ζ,Algebra.self_mem_adjoin_singleton ℤ ζ⟩ := by
    apply Subtype.ext
    exact AdjoinRoot.Minpoly.coe_toAdjoin_mk_X
  refine ⟨(AdjoinRoot.lift _ η h).comp e.symm.toRingEquiv.toRingHom,?_⟩
  rw [← he]
  change (AdjoinRoot.lift _ η h) (e.symm (e r))=η
  rw [e.symm_apply_apply]
  exact AdjoinRoot.lift_root h

theorem residue {n : ℕ} (hn : Odd n) :
    ∃ ρ : AlgebraicClosure (ZMod 2), IsPrimitiveRoot ρ n := by
  have hi : ¬ 2 ∣ n := by
    rw [←even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hn
  let _ : NeZero (n : ZMod 2) := NeZero.of_not_dvd (ZMod 2) hi
  exact HasEnoughRootsOfUnity.exists_primitiveRoot _ _

theorem cyc_transport {n : ℕ} (ho : Odd n) :
    ∃ f : ℂ → AlgebraicClosure (ZMod 2), Transport n f := by
  classical
  have hn : n≠0 := by obtain ⟨k,hk⟩ := ho; omega
  let _ : NeZero n := ⟨hn⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  let A := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  let w : A := ⟨ζ,Algebra.self_mem_adjoin_singleton ℤ ζ⟩
  let ι : A →+* ℂ := A.val.toRingHom
  have iw : ι w=ζ := rfl
  have inj : Function.Injective ι := fun _ _ h => Subtype.ext h
  obtain ⟨ρ,hρ⟩ := residue ho
  obtain ⟨φ,hφ⟩ := sendRoot (Nat.pos_of_ne_zero hn) hζ ρ hρ
  change φ w=ρ at hφ
  let g (x : ℂ) : ℕ :=
    if h : x^n=1 then Classical.choose (hζ.eq_pow_of_pow_eq_one h) else 0
  have hg (x : ℂ) (h : x^n=1) : g x< n ∧ ζ^(g x)=x := by
    unfold g
    rw [dif_pos h]
    exact Classical.choose_spec (hζ.eq_pow_of_pow_eq_one h)
  let F := fun x : ℂ => w^(g x)
  let f := fun x : ℂ => ρ^(g x)
  have embed (x : ℂ) (hx : x^n=1) : ι (F x)=x := by
    unfold F
    rw [map_pow,iw,(hg x hx).2]
  have ep (x : ℂ) : φ (F x)=f x := by unfold F f;rw [map_pow,hφ]
  have root (x : ℂ) : f x ^ n=1 := by
    unfold f
    rw [←pow_mul,Nat.mul_comm,pow_mul,hρ.pow_eq_one,one_pow]
  have nz (x : ℂ) : f x≠0 := by
    intro h
    have e := root x
    rw [h,zero_pow hn] at e
    exact zero_ne_one e
  have sep {x y : ℂ} (hx : x^n=1) (hy : y^n=1) (hxy : x≠y)
      (k : ℕ) (hk : n.Coprime k) : f x^k≠f y^k := by
    obtain ⟨ex,ex'⟩ := hg _ hx
    obtain ⟨ey,ey'⟩ := hg _ hy
    have hp := hρ.pow_of_coprime k hk.symm
    intro e
    unfold f at e
    rw [←pow_mul,←pow_mul,Nat.mul_comm _ k,Nat.mul_comm (g y) k,pow_mul,pow_mul] at e
    exact hxy (ex'.symm.trans ((congrArg (fun i : ℕ => ζ^i)
      (hp.pow_inj ex ey e)).trans ey'))
  refine ⟨f,fun {x} _ => root x,?_,?_,?_,?_⟩
  · intro x y hx hy
    have h : F (x*y)=F x * F y := by
      apply inj
      rw [map_mul,embed _ hx,embed _ hy,embed _ (by rw [mul_pow,hx,hy,one_mul])]
    rw [←ep,←ep,←ep,h,map_mul]
  · intro x y hx hy
    have ny : y≠0 := by
      intro h;rw [h,zero_pow hn] at hy;exact zero_ne_one hy
    have h : F (x/y) * F y=F x := by
      apply inj
      rw [map_mul,embed _ hx,embed _ hy,embed _ (by rw [div_pow,hx,hy,div_one]),div_mul_cancel₀ _ ny]
    apply (eq_div_iff (nz _)).mpr
    rw [←ep,←ep,←ep,←map_mul,h]
  · intro x y hx hy hxy
    simpa only [pow_one] using sep hx hy hxy 1 (Nat.coprime_one_right n)
  · intro t u x y z a b c ht hu htu hx hy hz ha hb hc h k hk
    obtain ⟨ψ,hψ⟩ := sendRoot (Nat.pos_of_ne_zero hn) hζ (ρ^k) (hρ.pow_of_coprime k hk.symm)
    change ψ w=ρ^k at hψ
    have mp (r : ℂ) : ψ (F r)=(f r)^k := by
      unfold F f;rw [map_pow,hψ,←pow_mul,←pow_mul,Nat.mul_comm]
    have hd : f t^k+f u^k ≠ 0 := by
      intro e
      exact sep ht hu htu k hk ((eq_neg_of_add_eq_zero_left e).trans (CharTwo.neg_eq _))
    have h' : raw (F t+F u) (F x) (F y) (F z) (F a) (F b) (F c)=0 := by
      apply inj
      rw [raw_map,map_add,map_zero,embed _ ht,embed _ hu,embed _ hx,embed _ hy,embed _ hz,
        embed _ ha,embed _ hb,embed _ hc,h]
    apply raw_leading hd (pow_ne_zero _ (nz x)) (pow_ne_zero _ (nz y)) (pow_ne_zero _ (nz z))
    simpa only [raw_map,map_zero,map_add,mp] using congrArg ψ h'

open scoped ComplexConjugate

noncomputable def line (x q : ℂ) : ℂ × ℂ × ℂ :=
  (conj x-conj q,q-x,x*conj q-conj x*q)

theorem row_as_scale {n : ℕ} (hn : n≠0) {x a d : ℂ} (hx : x^n=1) (ha : a^n=1)
    (hd : conj d=d) : row d x a = (2*a*x) • line x (d*a/2) := by
  have unit {s : ℂ} (hs : s^n=1) : s*conj s=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.norm_eq_one_of_pow_eq_one hs hn,
      one_pow,Complex.ofReal_one]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [row,line,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_div₀,map_mul,hd,map_ofNat]
  · linear_combination -2*a * unit hx + d*x * unit ha
  · ring
  · linear_combination d*a^2 * unit hx - d*x^2 * unit ha

theorem det_scale (p q r : ℂ) (u v w : ℂ × ℂ × ℂ) :
    det (p • u) (q • v) (r • w) = (p*q*r)*det u v w := by
  simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem raw_of_line {n : ℕ} (hn : n≠0) {d x y z a b c : ℂ} (hd : conj d=d)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (he : det (line x (d*a/2)) (line y (d*b/2)) (line z (d*c/2))=0) :
    raw d x y z a b c=0 := by
  rw [raw,row_as_scale hn hx ha hd,row_as_scale hn hy hb hd,row_as_scale hn hz hc hd,
    det_scale,he,mul_zero]

end Young320

/- Polygon -/
namespace Young320
open scoped ComplexConjugate

-- Exact vertex and midpoint definitions from @prbuckley, OMA.S_oeis_a320422.
/-- Vertices of the regular `n`-gon inscribed in the unit circle. -/
noncomputable def vertex (n k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / n)

/-- Midpoint of the edge joining vertices `k` and `k+1` (indices modulo `n`). -/
noncomputable def edgeMidpoint (n k : ℕ) : ℂ :=
  (vertex n k + vertex n ((k + 1) % n)) / 2

noncomputable def zeta (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
noncomputable def tau (k : ℕ) : ℂ := zeta (2*k+1)^(k+1)
noncomputable def dir (k i : ℕ) : ℂ := tau k * vertex (2*k+1) i
noncomputable def ref (k i j : ℕ) : ℂ := (dir k j)^2 / vertex (2*k+1) i

variable {n k : ℕ}

theorem vertex_pow (n i : ℕ) : vertex n i=zeta n ^ i := by
  rw [vertex,zeta,←Complex.exp_nat_mul]
  congr 1
  ring

theorem zeta_prim (hn : n≠0) : IsPrimitiveRoot (zeta n) n := Complex.isPrimitiveRoot_exp n hn

theorem vertex_unit (hn : n≠0) (i : ℕ) : vertex n i ^ n=1 := by
  rw [vertex_pow,←pow_mul,Nat.mul_comm,pow_mul,(zeta_prim hn).pow_eq_one,one_pow]

theorem vertex_sep {i j : Fin n} (hne : i≠j) :
    vertex n i.val≠vertex n j.val := by
  have hn : n≠0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  rw [vertex_pow,vertex_pow]
  exact fun e => hne (Fin.ext ((zeta_prim hn).pow_inj i.isLt j.isLt e))

theorem tau_unit (k : ℕ) : tau k ^ (2*k+1)=1 := by
  rw [tau,←vertex_pow]
  exact vertex_unit (by omega) _

theorem tau_sq (k : ℕ) : tau k ^ 2 = zeta (2*k+1) := by
  rw [tau,←pow_mul,show (k+1)*2=2*k+1+1 by omega,pow_succ,
    (zeta_prim (n:=2*k+1) (by omega)).pow_eq_one,one_mul]

theorem tau_conj (k : ℕ) : conj (tau k)*tau k=1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.norm_eq_one_of_pow_eq_one (tau_unit k) (by omega),one_pow,Complex.ofReal_one]

theorem tau_distinct (hk : 0< k) : tau k≠conj (tau k) := by
  intro e
  apply (zeta_prim (n:=2*k+1) (by omega)).ne_one (by omega)
  rw [←tau_sq,pow_two]
  simpa only [←e] using tau_conj k

theorem dir_unit (k i : ℕ) : dir k i ^ (2*k+1)=1 := by
  rw [dir,mul_pow,tau_unit,vertex_unit (by omega),one_mul]

theorem dir_sep {i j : Fin (2*k+1)} (hne : i≠j) :
    dir k i.val≠dir k j.val := by
  have t : tau k≠0 := right_ne_zero_of_mul_eq_one (tau_conj k)
  exact fun e => vertex_sep hne (mul_left_cancel₀ t e)

theorem midpoint_formula (k j : ℕ) :
    edgeMidpoint (2*k+1) j = (tau k+conj (tau k))*dir k j/2 := by
  have hp := zeta_prim (n:=2*k+1) (by omega)
  have h : zeta (2*k+1)^((j+1)%(2*k+1)) = zeta (2*k+1)^(j+1) := by
    simpa only [hp.eq_orderOf.symm] using pow_mod_orderOf (zeta (2*k+1)) (j+1)
  rw [edgeMidpoint,dir,←mul_assoc,add_mul,←pow_two,tau_sq,tau_conj,vertex_pow,vertex_pow,h,pow_succ]
  ring

noncomputable def sixRoots (k i j l u v w : ℕ) : List ℂ :=
  let x := vertex (2*k+1) i
  let y := vertex (2*k+1) j
  let z := vertex (2*k+1) l
  let a := dir k u
  let b := dir k v
  let c := dir k w
  [L x a b c,L y b c a,L z c a b,R x a b c,R y b c a,R z c a b]

end Young320

/- Lift -/
namespace Young320

structure CyclicLift (n : ℕ) (A K : Type) [CommRing A] [Field K] where
  ι : A →+* ℂ
  σ : A →+* A
  φ : A →+* K
  F : ℂ → A
  inj : Function.Injective ι
  embed : ∀ {x}, x^n=1 → ι (F x)=x
  shift : ∀ x, σ (F x)=(F x)^2
  sep : ∀ {x y}, x^n=1 → y^n=1 → φ (F x)=φ (F y) → x=y

theorem choose_lift {n : ℕ} (ho : Odd n) :
    Nonempty (CyclicLift n (Algebra.adjoin ℤ ({zeta n} : Set ℂ)) (AlgebraicClosure (ZMod 2))) := by
  classical
  have hn : n≠0 := by obtain ⟨k,hk⟩ := ho; omega
  let _ : NeZero n := ⟨hn⟩
  let ζ := zeta n
  have hζ : IsPrimitiveRoot ζ n := zeta_prim hn
  let A := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  let w : A := ⟨ζ,Algebra.self_mem_adjoin_singleton ℤ ζ⟩
  let ι : A →+* ℂ := A.val.toRingHom
  have iw : ι w=ζ := rfl
  have inj : Function.Injective ι := fun _ _ h => Subtype.ext h
  have hw : IsPrimitiveRoot w n :=
    IsPrimitiveRoot.of_map_of_injective (f:=ι) (show IsPrimitiveRoot (ι w) n from hζ) inj
  obtain ⟨σ,hσ⟩ := sendRoot (Nat.pos_of_ne_zero hn) hζ (w^2)
    (hw.pow_of_coprime 2 (Nat.coprime_two_left.mpr ho))
  obtain ⟨ρ,hρ⟩ := residue ho
  obtain ⟨φ,hφ⟩ := sendRoot (Nat.pos_of_ne_zero hn) hζ ρ hρ
  change φ w=ρ at hφ
  change σ w=w^2 at hσ
  let g (x : ℂ) : ℕ :=
    if h : x^n=1 then Classical.choose (hζ.eq_pow_of_pow_eq_one h) else 0
  have hg (x : ℂ) (h : x^n=1) : g x< n ∧ ζ^(g x)=x := by
    unfold g
    rw [dif_pos h]
    exact Classical.choose_spec (hζ.eq_pow_of_pow_eq_one h)
  let F := fun x : ℂ => w^(g x)
  refine ⟨ι,σ,φ,F,inj,?_,?_,?_⟩
  · intro x hx
    unfold F
    rw [map_pow,iw,(hg x hx).2]
  · intro x
    unfold F
    rw [map_pow,hσ,←pow_mul,←pow_mul,Nat.mul_comm]
  · intro x y hx hy e
    obtain ⟨ex,ex'⟩ := hg _ hx
    obtain ⟨ey,ey'⟩ := hg _ hy
    unfold F at e
    rw [map_pow,map_pow,hφ] at e
    exact ex'.symm.trans ((congrArg (fun i : ℕ => ζ^i) (hρ.pow_inj ex ey e)).trans ey')

namespace CyclicLift

variable {n : ℕ} {A K : Type} [CommRing A] [Field K] (l : CyclicLift n A K)
variable {x y : ℂ}

theorem sep_ne (hx : x^n=1) (hy : y^n=1) (h : x≠y) : l.φ (l.F x)≠l.φ (l.F y) :=
  mt (l.sep hx hy) h

theorem one : l.F 1=1 := by
  apply l.inj
  rw [l.embed (one_pow n),map_one]

theorem sep_one (hx : x^n=1) (h : x≠1) : l.φ (l.F x)≠1 := by
  simpa only [l.one,map_one] using l.sep_ne hx (one_pow n) h

theorem unit (hx : x^n=1) (hy : y^n=1) (h : x*y=1) : l.F x*l.F y=1 := by
  apply l.inj
  rw [map_mul,l.embed hx,l.embed hy,h,map_one]

theorem exp (hx : x^n=1) (m : ℕ) : l.F (x^m)=(l.F x)^m := by
  apply l.inj
  have h : (x^m)^n=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hx,one_pow]
  rw [l.embed h,map_pow,l.embed hx]

theorem pow_sep (hx : x^n=1) (hy : y^n=1) (m : ℕ)
    (e : l.φ (l.F x)^m=l.φ (l.F y)^m) : x^m=y^m := by
  apply l.sep (by rw [←pow_mul,Nat.mul_comm,pow_mul,hx,one_pow])
    (by rw [←pow_mul,Nat.mul_comm,pow_mul,hy,one_pow])
  rw [l.exp hx,l.exp hy,map_pow,map_pow,e]

end CyclicLift
end Young320

/- MixedExcluded -/
namespace Young320

variable {n : ℕ} {A K : Type} [CommRing A] [Field K]

namespace CyclicLift

variable (l : CyclicLift n A K)

noncomputable def tr (x : ℂ) : A := l.F x+l.F x⁻¹

theorem tr_embed {x : ℂ} (hx : x^n=1) : l.ι (l.tr x)=Mixed.T x := by
  rw [tr,map_add,l.embed hx,l.embed (by rw [inv_pow,hx,inv_one]),Mixed.T]

theorem tr_map {x : ℂ} (hx : x^n=1) (nx : x≠0) :
    l.φ (l.tr x)=Mixed.T (l.φ (l.F x)) := by
  have hu := l.unit hx (by rw [inv_pow,hx,inv_one]) (mul_inv_cancel₀ nx)
  have e := congrArg l.φ hu
  rw [map_mul,map_one] at e
  rw [tr,map_add,Mixed.T,inv_eq_of_mul_eq_one_right e]

theorem tr_shift {x : ℂ} (hx : x^n=1) (nx : x≠0) :
    l.σ (l.tr x)=(l.tr x)^2-2 := by
  have hu := l.unit hx (by rw [inv_pow,hx,inv_one]) (mul_inv_cancel₀ nx)
  rw [tr,map_add,l.shift,l.shift,add_sq,mul_assoc,hu]
  ring

theorem root {x : ℂ} (hx : x^n=1) : l.φ (l.F x)^n=1 := by
  rw [←map_pow,←l.exp hx,hx,l.one,map_one]

theorem nonzero {x : ℂ} (hx : x^n=1) (nx : x≠0) : l.φ (l.F x)≠0 := by
  have hu := l.unit hx (by rw [inv_pow,hx,inv_one]) (mul_inv_cancel₀ nx)
  exact left_ne_zero_of_mul_eq_one (by rw [←map_mul,hu,map_one] :
    l.φ (l.F x)*l.φ (l.F x⁻¹)=1)

theorem no_unit {x y : ℂ} (hx : x^n=1) (hy : y^n=1) (he : x*y≠1) :
    l.φ (l.F x)*l.φ (l.F y)≠1 := by
  have e : l.F (x*y)=l.F x*l.F y := by
    apply l.inj
    rw [map_mul,l.embed hx,l.embed hy,l.embed (by rw [mul_pow,hx,hy,one_mul])]
  rw [←map_mul,←e]
  exact l.sep_one (by rw [mul_pow,hx,hy,one_mul]) he

theorem preserves_order {x : ℂ} (hx : IsPrimitiveRoot x n) :
    ∀ j : ℕ, l.φ (l.F x)^j=1 → n∣j := by
  intro j hj
  apply (hx.pow_eq_one_iff_dvd j).mp
  have e := l.pow_sep hx.pow_eq_one (one_pow n) j (by rw [l.one,map_one,one_pow,hj])
  rwa [one_pow] at e

end CyclicLift

namespace Mixed

theorem excluded (ho : Odd n) (hn : 1< n) (b : Bool) {t h g : ℂ} (ht : IsPrimitiveRoot t n)
    (hh : h^n=1) (hg : g^n=1) (hh1 : h≠1) (hg1 : g≠1)
    (hsep : h≠g) (hmul : h*g≠1) (hs3 : h^3≠g) (hm3 : h^3*g≠1) :
    F b (T h) (T g) (T t)≠0 := by
  obtain ⟨l⟩ := choose_lift ho
  have hn' : n≠0 := by omega
  have nz {x : ℂ} (hx : x^n=1) : x≠0 := by
    intro e;rw [e,zero_pow hn'] at hx;exact zero_ne_one hx
  have nh := nz hh
  have ng := nz hg
  have nt := ht.ne_zero hn'
  have htn := ht.pow_eq_one
  have H := l.nonzero hh nh
  have G := l.nonzero hg ng
  have D := l.nonzero htn nt
  have H1 := l.sep_one hh hh1
  have G1 := l.sep_one hg hg1
  have D1 := l.sep_one htn (ht.ne_one hn)
  have U := tr_sep H G (l.sep_ne hh hg hsep) (l.no_unit hh hg hmul)
  have hn3 : (h^3)^n=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hh,one_pow]
  have V := tr_sep (l.nonzero hn3 (pow_ne_zero _ nh)) G
    (l.sep_ne hn3 hg hs3) (l.no_unit hn3 hg hm3)
  rw [l.exp hh,map_pow,←tr_cube H] at V
  intro hf
  have he : F b (l.tr h) (l.tr g) (l.tr t)=0 := by
    apply l.inj
    rw [F_map,l.tr_embed hh,l.tr_embed hg,l.tr_embed htn,hf,map_zero]
  have z := obstruction l.φ l.σ b (l.tr_shift hh nh) (l.tr_shift hg ng) (l.tr_shift htn nt)
    he (by rw [l.tr_map hh nh];exact tr_ne_zero H H1)
    (by rw [l.tr_map hg ng];exact tr_ne_zero G G1)
    (by rw [l.tr_map htn nt];exact tr_ne_zero D D1)
    (by rw [l.tr_map hh nh,l.tr_map hg ng];exact U)
    (by rw [l.tr_map hh nh,l.tr_map hg ng];exact V)
  rw [l.tr_map hg ng,l.tr_map htn nt] at z
  apply impossible D H G H1 G1 (l.preserves_order ht) (l.root hh) (l.root hg) U
  split at z
  · exact Or.inl z
  · exact Or.inr z

end Mixed
end Young320

/- TripleConjugate -/
namespace Young320.One

noncomputable abbrev Ring (n : ℕ) := ↥(Algebra.adjoin ℤ ({zeta n} : Set ℂ))

variable {n m : ℕ}

theorem auto (hn : n≠0) (hk : n.Coprime m) :
    ∃ σ : Ring n →+* Ring n, ∀ x, x^n=1 → σ x=x^m := by
  have hζ : IsPrimitiveRoot (zeta n) n := zeta_prim hn
  let _ : NeZero n := ⟨hn⟩
  let A := Algebra.adjoin ℤ ({zeta n} : Set ℂ)
  let w : A := ⟨zeta n,Algebra.self_mem_adjoin_singleton ℤ _⟩
  let ι : A →+* ℂ := A.val.toRingHom
  have hw : IsPrimitiveRoot w n :=
    IsPrimitiveRoot.of_map_of_injective (f:=ι) (show IsPrimitiveRoot (ι w) n from hζ)
      (fun _ _ h => Subtype.ext h)
  obtain ⟨σ,hσ⟩ := sendRoot (Nat.pos_of_ne_zero hn) hζ (w^m) (hw.pow_of_coprime m hk.symm)
  change σ w=w^m at hσ
  refine ⟨σ,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := hw.eq_pow_of_pow_eq_one hx
  rw [map_pow,hσ,←pow_mul,←pow_mul,Nat.mul_comm]

theorem pow_ne {x y : ℂ} (hn : n≠0) (hk : n.Coprime m)
    (hx : x^n=1) (hy : y^n=1) (hne : x≠y) : x^m≠y^m := by
  let _ : NeZero n := ⟨hn⟩
  have hζ := zeta_prim hn
  obtain ⟨r,hr,rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  obtain ⟨s,hs,rfl⟩ := hζ.eq_pow_of_pow_eq_one hy
  intro h
  rw [←pow_mul,←pow_mul,Nat.mul_comm r,Nat.mul_comm s,pow_mul,pow_mul] at h
  exact hne (congrArg (fun j : ℕ => zeta n ^ j) ((hζ.pow_of_coprime m hk.symm).pow_inj hr hs h))

variable {K : Type} [Field K] [CharP K 2]

theorem conjugate (l : CyclicLift n (Ring n) K) (hn : n≠0) (f : Bool) (hk : n.Coprime (j f))
    {b c v t u : ℂ} (hb : b^n=1) (hc : c^n=1) (hv : v^n=1) (ht : t^n=1) (hu : u^n=1)
    (htu : t*u=1) (hne : t≠u)
    (he : F (l.F b+l.F c) (l.F b*l.F c) (l.F v) (l.F t+l.F u)=0) :
    let x := l.φ (l.F b)+l.φ (l.F c)
    let y := l.φ (l.F b)*l.φ (l.F c)
    let z := l.φ (l.F v)
    let d := l.φ (l.F t)+l.φ (l.F u)
    N (tx f x y) (y^j f) (z^j f)=L (tx f x y) (y^j f) (z^j f)*tx f d 1 := by
  obtain ⟨σ,hσ⟩ := auto hn hk
  have mp {a : ℂ} (ha : a^n=1) : σ (l.F a)=(l.F a)^j f :=
    hσ _ (by rw [←l.exp ha,ha,l.one])
  have h := congrArg (fun a => l.φ (σ a)) he
  simp only [F_map,map_zero,map_mul,map_add,mp hb,mp hc,mp hv,mp ht,mp hu,map_pow] at h
  have hD : (l.φ (l.F t))^j f+(l.φ (l.F u))^j f≠0 := by
    rw [←CharTwo.sub_eq_add]
    exact sub_ne_zero.mpr (fun e => pow_ne hn hk ht hu hne (l.pow_sep ht hu _ e))
  have dh : tx f (l.φ (l.F t)+l.φ (l.F u)) 1=(l.φ (l.F t))^j f+(l.φ (l.F u))^j f := by
    simpa only [←map_mul,l.unit ht hu htu,map_one] using transfer f (l.φ (l.F t)) (l.φ (l.F u))
  dsimp only
  rw [transfer,dh,mul_pow]
  exact leading hD h

end Young320.One

/- TripleExcluded -/
namespace Young320.One

set_option maxHeartbeats 1200000 in
theorem raw_factor (r b c v d : ℂ) :
    raw d r (r*b^2) (r*c^2) (r*v) (r*b) (r*c) =
      (2*r^6*d*b*c*(c-b))*F (b+c) (b*c) v d := by
  simp only [raw,det,row,F]
  ring

end Young320.One

/- ReflectedPolys -/
namespace Young320.Reflected

variable {A : Type*} [CommRing A]

def H (x y z d : A) : A := d*(x-y*z)+2*(y^2+y-x^2-x*z)
def J (x y z d : A) : A :=
  d*(d*(x*(-y*z - z^3) + y*(y*z^2 + 1)) + x*(x*(-2*x + 2*y*z - 2*z) + y*(2*y + 2*z^2 + 2)) + y^2*(-2*y*z - 2*z))
    + x*(x*(x*(3*x + 4*z) + y*(-4*y - 8) - z^2 + 1) - 4*y*z + z*(2*z^2 + 2)) + y*(y*(y*(y + 4) - z^2 + 5) -
    2*z^2 - 2)
set_option maxHeartbeats 2000000 in
def Q (x y z d : A) : A :=
  d*(d*(d*(d*(x*(x*(-x*z^3 + y*(y*z^2 + z^4) - z^6) + y*(y*(-y*z^3 + z*(z^4 - 1)) + z^3) + z) - y*z^6) +
    x*(x*(x*(x*(2*y*z + 2*z^3) + y*(-4*y*z^2 + z^2*(2 - 2*z^2) - 2) + 2*z^4) + y*(y*(y*z*(2*z^2 - 2) - 6*z^3)
    + z*(z^2*(-2*z^2 - 2) - 2))) + y^2*(y*(4*y*z^2 + z^2*(4*z^2 + 4) + 2) + z^2*(2*z^2 + 2) + 2)) +
    y^3*(y*(-2*y*z^3 + z*(-2*z^2 - 2)) - 2*z)) + x*(x*(x*(x*(x*(3*x - 7*y*z + z*(4 - z^2)) + y*(y*(4*z^2 - 4)
    - 12*z^2 - 7) + z^2*(-4*z^2 - 1)) + y*(y*(12*y*z + z*(12*z^2 + 16)) + z*(-3*z^2 - 1)) + z*(z^2*(3 - 5*z^2)
    + 2)) + y*(y*(y^2*(1 - 8*z^2) + z^2*(12*z^2 + 11) + 5) + z^2*(2*z^2 + 1) + 1) + z^4*(4*z^2 + 2)) +
    y*(y*(y*(y*(-5*y*z + z*(-11*z^2 - 12)) + z*(-11*z^2 - 17)) + z*(z^2*(3 - 5*z^2) - 2)) + z*(z^2*(-2*z^2 -
    4) - 2)) - 4*z) + y*(y*(y*(y*(y*(4*y*z^2 + 8*z^2 + 3) + z^2*(z^2 + 4) + 4) + z^2 - 1) + 2*z^2) + 4*z^6)) +
    x*(x*(x*(x*(x*(x*(-6*x + 6*y*z - 14*z) + y*(14*y + 14*z^2 + 22) - 6*z^2 - 2) + y*(y*(-14*y*z - 6*z) +
    z*(6*z^2 + 34)) + z*(-2*z^2 - 6)) + y*(y*(y*(-10*y - 16*z^2 - 32) - 32*z^2 - 24) + z^2*(2*z^2 + 16) + 6) +
    z^2*(-4*z^2 - 4)) + y*(y*(y*(y*(10*y*z + 30*z) + 8*z) + z*(-4*z^2 - 20)) + z*(z^2*(4*z^2 + 12) + 8))) +
    y^2*(y*(y*(y*(2*y + 2*z^2 + 10) + 14*z^2 + 18) + z^2*(8 - 6*z^2) + 6) + z^2*(-8*z^2 - 12) - 4)) +
    y^3*(y*(y*(y*(-2*y*z - 10*z) + z*(2*z^2 - 18)) + z*(6*z^2 - 6)) + z*(4*z^2 + 4))) +
    x*(x*(x*(x*(x*(x*(x*(3*x + 12*z) + y*(-12*y - 12) + 11*z^2 + 1) + y*(-24*y*z - 44*z) + z*(2 - 2*z^2)) +
    y*(y*(y*(13*y + 44) + 3*z^2 + 11) - 34*z^2 - 2) + z^2*(z^2 + 13)) + y*(y*(y*(4*y*z + 64*z) + z*(4*z^2 +
    36)) + z*(4 - 4*z^2)) + z*(z^2*(10*z^2 + 8) - 2)) + y*(y*(y*(y*(y*(-4*y - 32) - 9*z^2 - 49) + 4*z^2 + 4) +
    z^2*(6 - 21*z^2) - 1) + z^2*(-8*z^2 - 16)) + z^2*(z^2*(-3*z^2 - 4) - 9)) + y*(y*(y*(y*(y*(4*y*z - 4*z) +
    z*(14*z^2 - 34)) + z*(12*z^2 + 4)) + z*(z^2*(4*z^2 + 8) - 4)) + z*(z^2*(4*z^2 + 8) + 4)) + z*(2 - 2*z^4))
    + y*(y*(y*(y*(y*(y*(4*y - 3*z^2 + 19) - 6*z^2 + 14) + z^2*(-z^2 - 7) - 6) - 2*z^4 + 2) + z^2*(5*z^2 - 4) -
    1) + z^2*(2 - 2*z^4))
def JAux (y z d : A) : A :=
  d^2*y*z*(z*(z*(-z - 2) - 3) - 2) + y*(y*(y*(y*z*(z*(z*(z - 2) - 5) - 2) + z^2*(2*z^2 - 4) + 2) + z*(z*(z*(-z -
    2) - 5) - 2) + 2) + z^4 - 1)
set_option maxHeartbeats 2000000 in
def QAux (y z d : A) : A :=
  d^2*(d^2*y*(y*(y*z^2*(z*(z*(-2*z - 3) - 2) - 1) + z^5*(z*(z*(-z - 2) - 3) - 2)) + z^3*(z*(z*(-z - 2) - 3) -
    2)) + y*(y*(y*(y*(y*(y*z^2*(z*(z*(z*(-z - 4) - 6) - 4) - 1) + z*(z*(z*(z*(z*(z*(z*(-z - 2) - 1) - 2) - 2)
    - 2) - 5) - 2) + 1) + z^2*(z*(z*(z*(z*(3 - 2*z^2) - 4) - 6) - 4) - 5) + 2) + z*(z*(z*(z*(z*(z*(z*(-3*z -
    2) - 3) - 2) + 2) - 2) - 3) - 2) - 1) + z^2*(z*(z*(z*(z*(2*z^2 - 1) - 4) - 8) - 4) - 1)) + z^2*(2*z^4 -
    2))) + y*(y*(y*(y*(y*(y*(y*(y*(y*z^2*(z*(z*(z*(-z - 4) - 6) - 4) - 1) + z*(z*(z*(z*(z*(z*(z*(z - 2) - 12)
    - 14) - 13) - 16) - 11) - 4) - 1) + z*(z*(z*(z*(z*(z*(z*(3*z - 12) - 44) - 44) - 30) - 44) - 40) - 12) -
    1) + z*(z*(z*(z*(z*(z*(z*(-2*z - 30) - 75) - 70) - 43) - 74) - 89) - 34) + 1) + z*(z*(z*(z*(z*(z*(z*(-11*z
    - 40) - 82) - 72) - 42) - 72) - 86) - 40) - 3) + z*(z*(z*(z*(z*(z*(z*(-7*z - 30) - 54) - 42) - 23) - 44) -
    53) - 32) - 11) + z*(z*(z*(z*(z*(z*(z*(2*z - 12) - 17) - 16) - 18) - 16) - 21) - 12) - 2) +
    z*(z*(z*(z*(z*(z*(z*(-2*z - 2) - 3) - 2) + 1) - 2) - 3) - 2) - 1) + z^2*(2 - 2*z^4))
def M (y d : A) : A := d^2+y^3+y
def Aux (y z d : A) : A := (z+1)^4*(d^2*(y^3*z^2+y^2*z^4+y*z^2)+y^6*z^2+y^5+y^3+y^2*z^2)

theorem J_eq (x y z d : A) :
    H x y z d ^ 2-H (x^2-2*y) (y^2-2*x*z) (z^2) (d^2-2) = 2*J x y z d := by
  unfold H J
  ring

set_option maxHeartbeats 5000000 in
theorem Q_eq (x y z d : A) :
    J x y z d ^ 2-J (x^2-2*y) (y^2-2*x*z) (z^2) (d^2-2) = 2*Q x y z d := by
  unfold J Q
  ring

theorem J_mod (y z d : A) :
    J (y*z) y z d = y*(z+1)^4*M y d + 2*JAux y z d := by
  unfold J M JAux
  ring

set_option maxHeartbeats 5000000 in
theorem Q_mod (y z d : A) :
    Q (y*z) y z d = y^2*(z+1)^4*(y+1)^6*(z^4+y*z^2+1) + M y d * Aux y z d +
      2*QAux y z d := by
  unfold Q M Aux QAux
  ring

end Young320.Reflected

/- ReflectedShift -/
namespace Young320.Reflected

variable {A B : Type*} [CommRing A] [CommRing B]

def unrot (a b c t u : A) : A := H (a+b+c) (a*b+a*c+b*c) (a*b*c) (t+u)

theorem unrot_map (φ : A →+* B) (a b c t u : A) :
    φ (unrot a b c t u) = unrot (φ a) (φ b) (φ c) (φ t) (φ u) := by
  simp only [unrot,H,map_mul,map_add,map_sub,map_pow,map_ofNat]

theorem J_map (φ : A →+* B) (x y z d : A) :
    φ (J x y z d) = J (φ x) (φ y) (φ z) (φ d) := by
  simp only [J,map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_one]

set_option maxHeartbeats 2500000 in
theorem Q_map (φ : A →+* B) (x y z d : A) :
    φ (Q x y z d) = Q (φ x) (φ y) (φ z) (φ d) := by
  simp only [Q,map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_one]

theorem sq_data (a b c t u : A) (h : t*u=1) :
    (a+b+c)^2-2*(a*b+a*c+b*c)=a^2+b^2+c^2 ∧
    (a*b+a*c+b*c)^2-2*(a+b+c)*(a*b*c)=a^2*b^2+a^2*c^2+b^2*c^2 ∧
    (a*b*c)^2=a^2*b^2*c^2 ∧ (t+u)^2-2=t^2+u^2 := by
  refine ⟨by ring,by ring,by ring,?_⟩
  rw [add_sq,mul_assoc,h]
  ring

theorem J_vanish [CharZero A] [IsDomain A] (a b c t u : A) (h : t*u=1)
    (h0 : unrot a b c t u = 0) (h1 : unrot (a^2) (b^2) (c^2) (t^2) (u^2) = 0) :
    J (a+b+c) (a*b+a*c+b*c) (a*b*c) (t+u)=0 := by
  obtain ⟨e,f,g,i⟩ := sq_data a b c t u h
  apply (mul_eq_zero.mp ?_).resolve_left (two_ne_zero (α:=A))
  unfold unrot at h0 h1
  rw [←J_eq,e,f,g,i,h0,h1,zero_pow (by decide : 2≠0),sub_zero]

theorem Q_vanish [CharZero A] [IsDomain A] (a b c t u : A) (h : t*u=1)
    (h0 : unrot a b c t u = 0) (h1 : unrot (a^2) (b^2) (c^2) (t^2) (u^2) = 0)
    (h2 : unrot ((a^2)^2) ((b^2)^2) ((c^2)^2) ((t^2)^2) ((u^2)^2)=0) :
    Q (a+b+c) (a*b+a*c+b*c) (a*b*c) (t+u)=0 := by
  obtain ⟨e,f,g,i⟩ := sq_data a b c t u h
  have z := J_vanish a b c t u h h0 h1
  have v := J_vanish (a^2) (b^2) (c^2) (t^2) (u^2)
    (by rw [←mul_pow,h,one_pow]) h1 h2
  apply (mul_eq_zero.mp ?_).resolve_left (two_ne_zero (α:=A))
  rw [←Q_eq,e,f,g,i,z,v,zero_pow (by decide : 2≠0),sub_zero]

end Young320.Reflected

/- ReflectedResidue -/
namespace Young320.Reflected

variable {K : Type*} [Field K] [CharP K 2]

theorem root_abc {a b c x y z : K} (hx : x=a+b+c) (hy : y=a*b+a*c+b*c) (hz : z=a*b*c)
    (hr : x=y*z) (hs : z^4+y*z^2+1=0) :
    z^3=a ∨ z^3=b ∨ z^3=c := by
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  have e : (z^3+a)*((z^3+b)*(z^3+c))=0 := by
    calc
      _ = z^9+(a+b+c)*z^6+(a*b+a*c+b*c)*z^3+a*b*c := by ring
      _ = z*(z^4+1)*(z^4+y*z^2+1)-2*z^5 := by rw [←hx,←hy,←hz,hr];ring
      _ = 0 := by rw [hs,h2,zero_mul,mul_zero,sub_zero]
  rw [←CharTwo.sub_eq_add,←CharTwo.sub_eq_add,←CharTwo.sub_eq_add,mul_eq_zero,mul_eq_zero,
    sub_eq_zero,sub_eq_zero,sub_eq_zero] at e
  exact e

theorem root_tu {t u y z d : K} (hd : d=t+u) (htu : t*u=1)
    (hm : M y d=0) (hs : z^4+y*z^2+1=0) : z^3=t ∨ z^3=u := by
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  have hh : d^2=y^3+y := by
    unfold M at hm
    rw [add_assoc,←CharTwo.sub_eq_add] at hm
    exact sub_eq_zero.mp hm
  have e : ((z^3+t)*(z^3+u))^2=0 := by
    calc
      _ = (z^6+(t+u)*z^3+t*u)^2 := by ring
      _ = z^12+(y^3+y)*z^6+1 := by
        rw [←hd,htu,add_sq,add_sq,h2,mul_pow,hh]
        ring
      _ = (z^4+y*z^2+1)*(z^8+y^2*z^4+1-y*z^6-z^4-y*z^2)+2*(2*y*z^6) := by ring
      _ = 0 := by rw [hs,h2,zero_mul,zero_mul,add_zero]
  have ev := eq_zero_of_pow_eq_zero e
  rwa [←CharTwo.sub_eq_add,←CharTwo.sub_eq_add,mul_eq_zero,sub_eq_zero,sub_eq_zero] at ev

theorem char_two {a b c t u : K} (htu : t*u=1) (ht : t≠u)
    (ha : a≠1) (hb : b≠1) (hc : c≠1)
    (hat : a≠t) (hau : a≠u) (hbt : b≠t) (hbu : b≠u) (hct : c≠t) (hcu : c≠u)
    (hh : unrot a b c t u = 0)
    (hj : J (a+b+c) (a*b+a*c+b*c) (a*b*c) (t+u)=0)
    (hq : Q (a+b+c) (a*b+a*c+b*c) (a*b*c) (t+u)=0) :
    a^3=b^3 ∧ b^3=c^3 := by
  let x := a+b+c
  let y := a*b+a*c+b*c
  let z := a*b*c
  let d := t+u
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  have hd : d≠0 := by rw [show d=t+u from rfl,←CharTwo.sub_eq_add];exact sub_ne_zero.mpr ht
  change H x y z d=0 at hh
  change J x y z d=0 at hj
  change Q x y z d=0 at hq
  rw [H,h2,zero_mul,add_zero] at hh
  have hr := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hd)
  have hne : (y+1)*(z+1)≠0 := by
    rw [show (y+1)*(z+1) = y*z+(y+z+1) by ring,←hr]
    rw [show x+(y+z+1) = (a+1)*(b+1)*(c+1) by unfold x y z;ring]
    rw [←CharTwo.sub_eq_add,←CharTwo.sub_eq_add,←CharTwo.sub_eq_add]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)) (sub_ne_zero.mpr hc)
  have hy : y+1≠0 := left_ne_zero_of_mul hne
  have hz : z+1≠0 := right_ne_zero_of_mul hne
  have yz : y=0 := by
    by_contra hn
    rw [hr,J_mod,h2,zero_mul,add_zero] at hj
    have hm := (mul_eq_zero.mp hj).resolve_left (mul_ne_zero hn (pow_ne_zero _ hz))
    rw [hr,Q_mod,hm,h2,zero_mul,zero_mul,add_zero,add_zero] at hq
    have hs := (mul_eq_zero.mp hq).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hz)) (pow_ne_zero _ hy))
    have h₁ := root_abc (a:=a) (b:=b) (c:=c) rfl rfl rfl hr hs
    have h₂ := root_tu rfl htu hm hs
    grind
  have xz : x=0 := by rw [hr,yz,zero_mul]
  have root {v : K} (h : v=a ∨ v=b ∨ v=c) : v^3=z := by
    have e : v^3+x*v^2+y*v+z=(v+a)*(v+b)*(v+c) := by unfold x y z;ring
    rw [xz,yz,zero_mul,zero_mul,add_zero,add_zero,←CharTwo.sub_eq_add,
      ←CharTwo.sub_eq_add,←CharTwo.sub_eq_add,←CharTwo.sub_eq_add] at e
    apply sub_eq_zero.mp
    rw [e,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero]
    exact or_assoc.mpr h
  exact ⟨(root (Or.inl rfl)).trans (root (Or.inr (Or.inl rfl))).symm,
    (root (Or.inr (Or.inl rfl))).trans (root (Or.inr (Or.inr rfl))).symm⟩

end Young320.Reflected

/- ReflectedCubes -/
namespace Young320.Reflected

open scoped ComplexConjugate

theorem unrot_apply {A : Type} [CommRing A] (σ : A →+* A) {a b c t u : A}
    (ha : σ a = a^2) (hb : σ b=b^2) (hc : σ c=c^2) (ht : σ t=t^2) (hu : σ u=u^2)
    (h : unrot a b c t u = 0) :
    unrot (a^2) (b^2) (c^2) (t^2) (u^2) = 0 := by
  simpa only [unrot_map,map_zero,ha,hb,hc,ht,hu] using congrArg σ h

theorem cube_equal {n : ℕ} (ho : Odd n)
    {a b c t u : ℂ} (ha : a^n=1) (hb : b^n=1) (hc : c^n=1) (ht : t^n=1) (hu : u^n=1)
    (htu : t*u=1) (htn : t≠u)
    (ha1 : a≠1) (hb1 : b≠1) (hc1 : c≠1)
    (hat : a≠t) (hau : a≠u) (hbt : b≠t) (hbu : b≠u) (hct : c≠t) (hcu : c≠u)
    (he : unrot a b c t u=0) :
    a^3=b^3 ∧ b^3=c^3 := by
  obtain ⟨l⟩ := choose_lift ho
  have e : unrot (l.F a) (l.F b) (l.F c) (l.F t) (l.F u)=0 := by
    apply l.inj
    rw [unrot_map,l.embed ha,l.embed hb,l.embed hc,l.embed ht,l.embed hu,map_zero,he]
  have e₁ := unrot_apply l.σ (l.shift a) (l.shift b) (l.shift c) (l.shift t) (l.shift u) e
  have s (v : ℂ) : l.σ (l.F v ^ 2)=(l.F v ^ 2)^2 := by rw [map_pow,l.shift]
  have e₂ := unrot_apply l.σ (s a) (s b) (s c) (s t) (s u) e₁
  have hp := l.unit ht hu htu
  have ej := J_vanish _ _ _ _ _ hp e e₁
  have eq := Q_vanish _ _ _ _ _ hp e e₁ e₂
  have h := char_two
    (by rw [←map_mul,hp,map_one] : l.φ (l.F t)*l.φ (l.F u) = 1)
    (l.sep_ne ht hu htn) (l.sep_one ha ha1) (l.sep_one hb hb1) (l.sep_one hc hc1)
    (l.sep_ne ha ht hat) (l.sep_ne ha hu hau)
    (l.sep_ne hb ht hbt) (l.sep_ne hb hu hbu)
    (l.sep_ne hc ht hct) (l.sep_ne hc hu hcu)
    (by simpa only [unrot_map,map_zero] using congrArg l.φ e)
    (by simpa only [J_map,map_zero,map_mul,map_add] using congrArg l.φ ej)
    (by simpa only [Q_map,map_zero,map_mul,map_add] using congrArg l.φ eq)
  exact ⟨l.pow_sep ha hb _ h.1,l.pow_sep hb hc _ h.2⟩

set_option maxHeartbeats 1200000 in
theorem raw_factor (r a b c d : ℂ) :
    raw d (r*a^2) (r*b^2) (r*c^2) (r*a) (r*b) (r*c) =
      (2*r^6*d*a*b*c*(b-a)*(c-a)*(c-b))*H (a+b+c) (a*b+a*c+b*c) (a*b*c) d := by
  simp only [raw,det,row,H]
  ring

structure Good (t u x a : ℂ) : Prop where
  axis : x≠a
  one : x≠t*a
  two : x≠u*a

theorem rotated {t u x a r : ℂ} (hx : x≠0) (hr : r≠0) (he : a^2/x=r)
    (hg : Good t u x a) :
    x=r*(a/r)^2 ∧ a/r≠1 ∧ a/r≠t ∧ a/r≠u := by
  have e : (a/r)*a=x := by
    rw [div_mul_eq_mul_div,←pow_two,(div_eq_iff hx).mp he,mul_div_cancel_left₀ _ hr]
  refine ⟨?_,?_,?_,?_⟩
  · rw [pow_two,←mul_assoc,mul_div_cancel₀ _ hr,mul_comm,e]
  · intro h;rw [h,one_mul] at e;exact hg.axis e.symm
  · intro h;rw [h] at e;exact hg.one e.symm
  · intro h;rw [h] at e;exact hg.two e.symm

theorem line_cubes {n : ℕ} (ho : Odd n) {t x y z a b c r : ℂ}
    (ht : t^n=1) (htn : t≠conj t)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1)
    (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ga : Good t (conj t) x a) (gb : Good t (conj t) y b) (gc : Good t (conj t) z c)
    (ra : a^2/x=r) (rb : b^2/y=r) (rc : c^2/z=r)
    (he : let d := t + conj t
          det (line x (d*a/2)) (line y (d*b/2)) (line z (d*c/2))=0) :
    a^3=b^3 ∧ b^3=c^3 := by
  have hn : n≠0 := by obtain ⟨q,e⟩ := ho;omega
  have hu : (conj t)^n=1 := by rw [←map_pow,ht,map_one]
  have unit : t*conj t=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.norm_eq_one_of_pow_eq_one ht hn,
      one_pow,Complex.ofReal_one]
  have hd : t + conj t ≠0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h,ho.neg_pow,hu] at ht
    norm_num at ht
  have hr : r^n=1 := by
    rw [←ra,div_pow,←pow_mul,Nat.mul_comm,pow_mul,ha,one_pow,hx,div_one]
  have nz {w : ℂ} (hw : w^n=1) : w≠0 := by
    intro e;rw [e,zero_pow hn] at hw;exact zero_ne_one hw
  have dz := nz hr
  have div {w : ℂ} (hw : w^n=1) : (w/r)^n=1 := by rw [div_pow,hw,hr,div_one]
  have dne {s v : ℂ} (h : s≠v) : s/r≠v/r := fun e => h (by
    simpa only [div_mul_cancel₀ _ dz] using congrArg (fun z => z*r) e)
  obtain ⟨ex,aa,at',au⟩ := rotated (nz hx) dz ra ga
  obtain ⟨ey,bb,bt,bu⟩ := rotated (nz hy) dz rb gb
  obtain ⟨ez,cc,ct,cu⟩ := rotated (nz hz) dz rc gc
  have hv : unrot (a/r) (b/r) (c/r) t (conj t)=0 := by
    have h := raw_of_line hn (d:=t+conj t) (by rw [map_add,starRingEnd_self_apply,add_comm])
      hx hy hz ha hb hc he
    rw [ex,ey,ez] at h
    have hh := raw_factor r (a/r) (b/r) (c/r) (t+conj t)
    rw [mul_div_cancel₀ _ dz,mul_div_cancel₀ _ dz,mul_div_cancel₀ _ dz,h] at hh
    refine (mul_eq_zero.mp hh.symm).resolve_left ?_
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ dz)) hd)
        (nz (div ha))) (nz (div hb))) (nz (div hc))) (sub_ne_zero.mpr (dne hab.symm)))
      (sub_ne_zero.mpr (dne hac.symm))) (sub_ne_zero.mpr (dne hbc.symm))
  obtain ⟨p,q⟩ := cube_equal ho (div ha) (div hb) (div hc) ht hu unit htn
    aa bb cc at' au bt bu ct cu hv
  rw [div_pow,div_pow] at p q
  have nz3 : r^3≠0 := pow_ne_zero _ dz
  exact ⟨(div_left_inj' nz3).mp p,(div_left_inj' nz3).mp q⟩

end Young320.Reflected

/- Pairs -/
namespace Young320

variable {T : Type*} [DecidableEq T]

theorem four_pairs {x y z a : T} (h : ∀ w, Even ([x,y,z,a].count w)) :
    (x=y ∧ z=a) ∨ (x=z ∧ y=a) ∨ (x=a ∧ y=z) := by
  have hx : x=y ∨ x=z ∨ x=a := by
    by_contra! e
    obtain ⟨h1,h2,h3⟩ := e
    obtain ⟨k,hk⟩ := h x
    simp [h1.symm,h2.symm,h3.symm] at hk
    omega
  rcases hx with rfl | rfl | rfl
  · left;refine ⟨rfl,?_⟩
    by_contra e
    obtain ⟨k,hk⟩ := h z
    simp [List.count_cons,Ne.symm e] at hk
    omega
  · right;left;refine ⟨rfl,?_⟩
    by_contra e
    obtain ⟨k,hk⟩ := h y
    simp [List.count_cons,Ne.symm e] at hk
    omega
  · right;right;refine ⟨rfl,?_⟩
    by_contra e
    obtain ⟨k,hk⟩ := h y
    simp [List.count_cons,Ne.symm e] at hk
    omega

def FourArrangements (x y z a b c : T) : Prop :=
  (a=y ∧ b=z ∧ c=x) ∨ (a=z ∧ b=x ∧ c=y) ∨
  (x=y ∧ a=z ∧ b=c) ∨ (x=y ∧ b=z ∧ a=c) ∨
  (y=z ∧ b=x ∧ c=a) ∨ (y=z ∧ c=x ∧ b=a) ∨
  (z=x ∧ c=y ∧ a=b) ∨ (z=x ∧ a=y ∧ c=b)

theorem four_arrangements {x y z a b c : T} (h : ∀ w, Even ([x,y,z,a,b,c].count w))
    (hxa : x≠a) (hyb : y≠b) (hzc : z≠c) : FourArrangements x y z a b c := by
  have hx : x=y ∨ x=z ∨ x=b ∨ x=c := by
    by_contra! e
    obtain ⟨h1,h2,h3,h4⟩ := e
    obtain ⟨k,hk⟩ := h x
    simp [h1.symm,h2.symm,h3.symm,h4.symm,hxa.symm] at hk
    omega
  unfold FourArrangements
  rcases hx with rfl | rfl | rfl | rfl
  · have h4 : ∀ w, Even ([z,a,b,c].count w) := by
      intro w
      obtain ⟨q,hq⟩ := h w
      refine ⟨q-(if (x==w) then 1 else 0),?_⟩
      simp only [List.count_cons,List.count_nil] at hq ⊢
      omega
    rcases four_pairs h4 with p|p|p <;> grind
  · have h4 : ∀ w, Even ([y,a,b,c].count w) := by
      intro w
      obtain ⟨q,hq⟩ := h w
      refine ⟨q-(if (x==w) then 1 else 0),?_⟩
      simp only [List.count_cons,List.count_nil] at hq ⊢
      omega
    rcases four_pairs h4 with p|p|p <;> grind
  · have h4 : ∀ w, Even ([y,z,a,c].count w) := by
      intro w
      obtain ⟨q,hq⟩ := h w
      refine ⟨q-(if (x==w) then 1 else 0),?_⟩
      simp only [List.count_cons,List.count_nil] at hq ⊢
      omega
    rcases four_pairs h4 with p|p|p <;> grind
  · have h4 : ∀ w, Even ([y,z,a,b].count w) := by
      intro w
      obtain ⟨q,hq⟩ := h w
      refine ⟨q-(if (x==w) then 1 else 0),?_⟩
      simp only [List.count_cons,List.count_nil] at hq ⊢
      omega
    rcases four_pairs h4 with p|p|p <;> grind

variable {F : Type*} [Field F] {n : ℕ}

theorem odd_square_eq (ho : Odd n) {x y : F} (hx : x^n=1) (hy : y^n=1)
    (e : x^2=y^2) : x=y := by
  obtain ⟨k,rfl⟩ := ho
  rw [pow_succ,pow_mul,e] at hx
  rw [pow_succ,pow_mul] at hy
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hx) (hx.trans hy.symm)

theorem diag_ne (ho : Odd n) {x a b c : F} (hx : x^n=1) (ha : a^n=1)
    (hb : b^n=1) (hc : c^n=1) (h : x≠a) : L x a b c≠R x a b c := by
  have hn : n≠0 := by obtain ⟨k,e⟩ := ho;omega
  have nz {r : F} (hr : r^n=1) : r≠0 := by
    intro e;rw [e,zero_pow hn] at hr;exact zero_ne_one hr
  intro e
  have he : x/a=a/x := mul_right_cancel₀ (div_ne_zero (nz hb) (nz hc)) e
  exact h (odd_square_eq ho hx ha (by
    rw [pow_two,pow_two];exact (div_eq_div_iff (nz ha) (nz hx)).mp he))

end Young320

/- Arrangement -/
namespace Young320
open scoped ComplexConjugate

variable {k : ℕ}

theorem axis_iff (i j : Fin (2*k+1)) :
    j=⟨k,by omega⟩+i ↔ vertex (2*k+1) i=dir k j := by
  have hp := zeta_prim (n:=2*k+1) (by omega)
  have e : vertex (2*k+1) (⟨k,by omega⟩+i : Fin (2*k+1)).val =
      zeta (2*k+1)^k * vertex (2*k+1) i := by
    rw [Fin.val_add,vertex_pow,vertex_pow,←pow_add]
    simpa only [hp.eq_orderOf.symm] using pow_mod_orderOf (zeta (2*k+1)) (k+i.val)
  have d : zeta (2*k+1)^k * tau k = 1 := by
    rw [tau,←pow_add,show k+(k+1)=2*k+1 by omega,hp.pow_eq_one]
  constructor
  · intro h
    rw [h,dir,e,←mul_assoc,mul_comm (tau k),d,one_mul]
  · intro h
    by_contra hn
    apply vertex_sep hn
    rw [e,h,dir,←mul_assoc,d,one_mul]

theorem reflected_leading {K : Type*} [Field K] [CharP K 2]
    {x y z a b c : K} (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (hxy : x≠y) (hr : a^2/x=b^2/y) (he : leading x y z a b c=0) :
    z=a^2/x ∨ c^2/z=a^2/x := by
  let f := a^2/x
  let g := c^2/z
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  have ha : a^2=f*x := (div_eq_iff hx).mp rfl
  have hb : b^2=f*y := (div_eq_iff hy).mp hr.symm
  have hc : c^2=g*z := (div_eq_iff hz).mp rfl
  have he' : (x+y)*(z+f)*(g+f)=0 := by
    calc
      _ = (x+y)*(z+f)*(g+f) + 2*(x*y*f+f*z*g) := by rw [h2,zero_mul,add_zero]
      _ = leading x y z a b c := by
        unfold leading
        rw [←hr,ha,hb,hc,mul_div_cancel_right₀ _ hx,mul_div_cancel_right₀ _ hz]
        ring
      _ = 0 := he
  rw [←CharTwo.sub_eq_add,←CharTwo.sub_eq_add,←CharTwo.sub_eq_add,mul_assoc] at he'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he').resolve_left (sub_ne_zero.mpr hxy))).imp
    sub_eq_zero.mp sub_eq_zero.mp

theorem reflected_line {n : ℕ} (ho : Odd n) {t x y z a b c : ℂ}
    (ht : t^n=1) (htu : t≠conj t)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1)
    (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hxy : x≠y) (hrxy : a^2/x=b^2/y)
    (he : let d := t + conj t
          det (line x (d*a/2)) (line y (d*b/2)) (line z (d*c/2))=0) :
    z=a^2/x ∨ c^2/z=a^2/x := by
  obtain ⟨f,H⟩ := cyc_transport ho
  have hn : n≠0 := by obtain ⟨q,e⟩ := ho;omega
  have hu : (conj t)^n=1 := by rw [←map_pow,ht,map_one]
  have hz' := H.raw_pow ht hu htu hx hy hz ha hb hc
    (raw_of_line hn (by rw [map_add,starRingEnd_self_apply,add_comm]) hx hy hz ha hb hc he)
    1 (Nat.coprime_one_right n)
  simp only [pow_one] at hz'
  have nz {v : ℂ} (hv : v^n=1) : f v≠0 := by
    intro e
    have en := H.roots hv
    rw [e,zero_pow hn] at en
    exact zero_ne_one en
  have r {i j : ℂ} (hi : i^n=1) (hj : j^n=1) : (j^2/i)^n=1 := by
    rw [div_pow,←pow_mul,Nat.mul_comm,pow_mul,hj,one_pow,hi,div_one]
  have h := reflected_leading (nz hx) (nz hy) (nz hz) (H.sep hx hy hxy)
    (show (f a)^2/(f x)=(f b)^2/(f y) by rw [←H.refl hx ha,←H.refl hy hb,hrxy]) hz'
  rw [←H.refl hx ha,←H.refl hz hc] at h
  by_contra! e
  exact h.elim (H.sep hz (r hx ha) e.1) (H.sep (r hz hc) (r hx ha) e.2)

theorem polygon_reflected (hk : 0< k)
    {i j l u v w : Fin (2*k+1)} (hij : i≠j)
    (rij : ref k i u = ref k j v)
    (he : let n := 2*k+1
          det (line (vertex n i) (edgeMidpoint n u))
              (line (vertex n j) (edgeMidpoint n v))
              (line (vertex n l) (edgeMidpoint n w))=0) :
    vertex (2*k+1) l=ref k i u ∨ ref k l w=ref k i u := by
  have ho : Odd (2*k+1) := ⟨k,rfl⟩
  have h : 2*k+1≠0 := by omega
  simp only [midpoint_formula] at he
  exact reflected_line ho (tau_unit k) (tau_distinct hk)
    (vertex_unit h i) (vertex_unit h j) (vertex_unit h l)
    (dir_unit k u) (dir_unit k v) (dir_unit k w)
    (vertex_sep hij) rij he

end Young320

/- ReflectedActual -/
namespace Young320.Reflected
open scoped ComplexConjugate

variable {n k : ℕ}

def Legal (i u : Fin (2*k+1)) : Prop :=
  i.val ≠ u.val ∧ i.val ≠ (u.val+1)%(2*k+1) ∧ u≠⟨k,by omega⟩+i

def Reverse (i j l u v w : Fin n) : Prop :=
  ∃ m : ℕ, 0< m ∧ n=3*m ∧
    (((j-i).val=m ∧ (l-i).val=2*m) ∨ ((l-i).val=m ∧ (j-i).val=2*m)) ∧
    i+u=j+v ∧ i+u=l+w

theorem Legal.good {i u : Fin (2*k+1)} (h : Legal i u) :
    Good (tau k) (conj (tau k)) (vertex (2*k+1) i) (dir k u) := by
  refine ⟨mt (axis_iff i u).mpr h.2.2,?_,?_⟩
  · let j : Fin (2*k+1) := ⟨(u.val+1)%(2*k+1),Nat.mod_lt _ (by omega)⟩
    have hne : i≠j := Fin.ne_of_val_ne h.2.1
    have hp := zeta_prim (n:=2*k+1) (by omega)
    have e : vertex (2*k+1) j = tau k * dir k u := by
      rw [dir,←mul_assoc,←pow_two,tau_sq,vertex_pow,vertex_pow]
      change zeta (2*k+1)^((u.val+1)%(2*k+1)) = _
      rw [←pow_succ']
      simpa only [hp.eq_orderOf.symm] using pow_mod_orderOf (zeta (2*k+1)) (u.val+1)
    rw [←e]
    exact vertex_sep hne
  · rw [dir,←mul_assoc,tau_conj,one_mul]
    exact vertex_sep (Fin.ne_of_val_ne h.1)

theorem vertex_add (i j : Fin n) :
    vertex n (i+j : Fin n).val = vertex n i * vertex n j := by
  have hn : n≠0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  have hp := zeta_prim hn
  rw [Fin.val_add,vertex_pow,vertex_pow,vertex_pow,←pow_add]
  simpa only [hp.eq_orderOf.symm] using pow_mod_orderOf (zeta n) (i.val+j.val)

theorem same_sum {i j u v : Fin (2*k+1)}
    (h : vertex (2*k+1) i*dir k u=vertex (2*k+1) j*dir k v) : i+u=j+v := by
  by_contra e
  apply vertex_sep e
  rw [vertex_add,vertex_add]
  apply mul_left_cancel₀ (right_ne_zero_of_mul_eq_one (tau_conj k))
  unfold dir at h
  exact (mul_left_comm ..).trans (h.trans (mul_left_comm ..))

theorem ref_pair {x y a b : ℂ} (hx : x≠0) (hy : y≠0) (ha : a≠0)
    (h : a^2/x=b^2/y) (he : a^3=b^3) : x*a=y*b ∧ x^3=y^3 := by
  let r := a^2/x
  have hr : r≠0 := div_ne_zero (pow_ne_zero _ ha) hx
  have ra : r*x=a^2 := ((div_eq_iff hx).mp rfl).symm
  have rb : r*y=b^2 := ((div_eq_iff hy).mp h.symm).symm
  constructor
  · apply mul_left_cancel₀ hr
    rw [←mul_assoc,←mul_assoc,ra,rb,←pow_succ,←pow_succ,he]
  · apply mul_left_cancel₀ (pow_ne_zero 3 hr)
    rw [←mul_pow,←mul_pow,ra,rb,←pow_mul,←pow_mul,Nat.mul_comm 2 3,pow_mul,pow_mul,he]

theorem diff_divides [NeZero n] {i j : Fin n} (h : vertex n i^3=vertex n j^3) :
    n ∣ (j-i).val * 3 := by
  have hn := NeZero.ne n
  have nz : vertex n i ≠ 0 := by rw [vertex_pow];exact pow_ne_zero _ ((zeta_prim hn).ne_zero hn)
  apply ((zeta_prim hn).pow_eq_one_iff_dvd _).mp
  rw [pow_mul,←vertex_pow]
  apply mul_right_cancel₀ (pow_ne_zero 3 nz)
  rw [one_mul,←mul_pow,←vertex_add,sub_add_cancel,h]

theorem third {r : ℕ} (hr : 0< r) (hrn : r< n) (hd : n∣r*3) : r*3=n ∨ r*3=2*n := by
  obtain ⟨q,hq⟩ := hd
  have h3 : q<3 := Nat.lt_of_mul_lt_mul_left (by rw [←hq];omega)
  interval_cases q <;> omega

theorem reverse_intro [NeZero n] {i j l u v w : Fin n} (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (hij3 : vertex n i^3=vertex n j^3) (hil3 : vertex n i^3=vertex n l^3)
    (e : i+u=j+v) (f : i+u=l+w) : Reverse i j l u v w := by
  have a := diff_divides hij3
  have b := diff_divides hil3
  have c : (j-i).val ≠ 0 := Fin.val_ne_of_ne (sub_ne_zero.mpr hij.symm)
  have d : (l-i).val ≠ 0 := Fin.val_ne_of_ne (sub_ne_zero.mpr hil.symm)
  have g : (j-i).val ≠ (l-i).val := Fin.val_ne_of_ne (fun h => hjl (sub_left_inj.mp h))
  have aj := third (by omega) (j-i).isLt a
  have bl := third (by omega) (l-i).isLt b
  exact ⟨n/3,by omega,by omega,by omega,e,f⟩

theorem all_reflected (hk : 0< k) {i j l u v w : Fin (2*k+1)}
    (gi : Legal i u) (gj : Legal j v) (gl : Legal l w)
    (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (rij : ref k i u=ref k j v) (ril : ref k i u=ref k l w)
    (he : let n := 2*k+1
          det (line (vertex n i) (edgeMidpoint n u))
              (line (vertex n j) (edgeMidpoint n v))
              (line (vertex n l) (edgeMidpoint n w))=0) :
    Reverse i j l u v w := by
  have ho : Odd (2*k+1) := ⟨k,rfl⟩
  have hn : 2*k+1≠0 := by omega
  simp only [midpoint_formula] at he
  obtain ⟨ab,bc⟩ := line_cubes ho (tau_unit k) (tau_distinct hk)
    (vertex_unit hn i) (vertex_unit hn j) (vertex_unit hn l)
    (dir_unit k u) (dir_unit k v) (dir_unit k w) (dir_sep huv) (dir_sep huw) (dir_sep hvw)
    gi.good gj.good gl.good rfl rij.symm ril.symm he
  have nz {x : ℂ} (hx : x^(2*k+1)=1) : x≠0 := by
    intro e;rw [e,zero_pow hn] at hx;exact zero_ne_one hx
  obtain ⟨pj,qj⟩ := ref_pair (nz (vertex_unit hn i)) (nz (vertex_unit hn j))
    (nz (dir_unit k u)) rij ab
  obtain ⟨pl,ql⟩ := ref_pair (nz (vertex_unit hn i)) (nz (vertex_unit hn l))
    (nz (dir_unit k u)) ril (ab.trans bc)
  exact reverse_intro hij hil hjl qj ql (same_sum pj) (same_sum pl)

end Young320.Reflected

/- PairsFactor -/
namespace Young320.Paired

variable {K : Type*} [Field K] {n : ℕ}

def D (a b c : K) := (a-b)*(a-c)*(b-c)*(a^2-b*c)*(b^2-c*a)*(c^2-a*b)

def S {A : Type*} [CommRing A] (a b c d : A) := d*(a*b*c)*(a+b)*(a+c)*(b+c) +
  2*(a*b*c*(a^3+b^3+c^3) + (a*b)^3 + (a*c)^3 + (b*c)^3 +
    a*b*c*(a^2*(b+c)+b^2*(a+c)+c^2*(a+b)) + (2-d)*(a*b*c)^2)

set_option maxHeartbeats 1600000 in
theorem raw_A {a b c : K} (d : K) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    raw d (a^3/(b*c)) (b^3/(c*a)) (c^3/(a*b)) a b c * (a*b*c)^3 =
    2*d*D a b c*S a b c d := by
  simp only [raw,det,row,D,S]
  field_simp
  ring

set_option maxHeartbeats 1600000 in
theorem raw_B {a b c : K} (d : K) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    raw d (b*c/a) (c*a/b) (a*b/c) a b c * (a*b*c) =
    -2*d*D a b c*(d+2) := by
  simp only [raw,det,row,D]
  field_simp
  ring

theorem stepA {x y a b c : K} (hx : x≠0) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (he : R x a b c = L y b c a) : x*y=(a*b/c)^2 := by
  unfold R L at he
  field_simp at he ⊢
  linear_combination -he

theorem stepB {x y a b c : K} (hx : x≠0) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (he : R x a b c = L y c a b) : x*y=b^2 := by
  unfold R L at he
  field_simp at he
  linear_combination -he

theorem nz (ho : Odd n) {x : K} (hx : x^n=1) : x≠0 := by
  have hn : n≠0 := by obtain ⟨k,hk⟩ := ho;omega
  intro e; rw [e,zero_pow hn] at hx;exact zero_ne_one hx

theorem forceA (ho : Odd n) {x y z a b c : K}
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (he : R x a b c = L y b c a) (hf : R y b c a = L z c a b) (hg : R z c a b = L x a b c) :
    x=a^3/(b*c) := by
  have na := nz ho ha
  have nb := nz ho hb
  have nc := nz ho hc
  have e := stepA (nz ho hx) na nb nc he
  have f := stepA (nz ho hy) nb nc na hf
  have g := stepA (nz ho hz) nc na nb hg
  apply odd_square_eq ho hx (by rw [div_pow,mul_pow,hb,hc,one_mul,div_one,←pow_mul,Nat.mul_comm,pow_mul,ha,one_pow])
  have p : x^2*(y*z)=(x*y)*(z*x) := by ring
  rw [f,e,g] at p
  field_simp at p ⊢
  exact p

theorem forceB (ho : Odd n) {x y z a b c : K}
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (he : R x a b c = L z c a b) (hf : R y b c a = L x a b c) (hg : R z c a b = L y b c a) :
    x=b*c/a := by
  have na := nz ho ha
  have nb := nz ho hb
  have nc := nz ho hc
  have e := stepB (nz ho hx) na nb nc he
  have f := stepB (nz ho hy) nb nc na hf
  have g := stepB (nz ho hz) nc na nb hg
  apply odd_square_eq ho hx (by rw [div_pow,mul_pow,hb,hc,ha,one_mul,div_one])
  have p : x^2*(z*y)=(x*z)*(y*x) := by ring
  rw [g,e,f] at p
  field_simp at p ⊢
  exact p

theorem D_ne {x y z a b c : K} (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hxa : x≠a) (hyb : y≠b) (hzc : z≠c)
    (hx : x=a^3/(b*c) ∨ x=b*c/a)
    (hy : y=b^3/(c*a) ∨ y=c*a/b)
    (hz : z=c^3/(a*b) ∨ z=a*b/c) : D a b c≠0 := by
  have v {w r s t : K} (hr : r≠0) (hw : w≠r)
      (h : w=r^3/(s*t) ∨ w=s*t/r) : r^2-s*t≠0 := by
    apply sub_ne_zero.mpr
    intro e
    apply hw
    rcases h with h|h
    · rw [h,←e]
      field_simp
    · rw [h,←e]
      field_simp
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr hbc))
    (v ha hxa hx)) (v hb hyb hy)) (v hc hzc hz)

theorem S_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (a b c d : A) :
    φ (S a b c d)=S (φ a) (φ b) (φ c) (φ d) := by
  simp only [S,map_add,map_sub,map_pow,map_mul,map_ofNat]

end Young320.Paired

/- MixedDet -/
namespace Young320.Mixed

set_option maxHeartbeats 2400000 in
theorem det_C {h g : ℂ} (nh : h≠0) (ng : g≠0) (r d : ℂ) :
    raw d (r*h*g) (r*g^3/h) (r*g/h^3) (r/h^2) (r*g/h) r * h^7 =
    2*d*g^5*r^6*(g^2-1)*(h^2-1)*F false (T h) (T g) d := by
  simp only [raw,row,det,F,T,B,C,Bool.false_eq_true,ite_false]
  field_simp
  ring

set_option maxHeartbeats 2400000 in
theorem det_D {h g : ℂ} (nh : h≠0) (ng : g≠0) (r d : ℂ) :
    raw d (r*h*g) (r*h^5*g) (r*g/h^3) (r*h/g) (r*h^2) r =
    2*d*g*h^5*r^6*(g^2-1)*(h^2-1)*F true (T h) (T g) d := by
  simp only [raw,row,det,F,T,B,C,ite_true]
  field_simp
  ring

variable {n : ℕ} {a b c x y z : ℂ}

theorem root_sqrt (ho : Odd n) (hx : x^n=1) : ∃ r : ℂ, r^n=1 ∧ r^2=x := by
  obtain ⟨k,rfl⟩ := ho
  refine ⟨x^(k+1),?_,?_⟩
  · rw [←pow_mul,Nat.mul_comm,pow_mul,hx,one_pow]
  · rw [←pow_mul,show (k+1)*2=2*k+1+1 by omega,pow_succ,hx,one_mul]

theorem forceC (ho : Odd n)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (he : L x a b c=L y b c a) (hf : R x a b c=L z c a b) (hg : R y b c a=R z c a b) :
    x=b*c/a ∧ y=b^3/(a*c) ∧ z=a*b/c := by
  have na := Paired.nz ho ha
  have nb := Paired.nz ho hb
  have nc := Paired.nz ho hc
  have ny := Paired.nz ho hy
  have nz := Paired.nz ho hz
  have e := Paired.stepB (Paired.nz ho hx) na nb nc hf
  have f : y=x*b^2/c^2 := by
    unfold L at he;field_simp at he ⊢;linear_combination -he
  have g : z=y*a^2/b^2 := by
    unfold R at hg;field_simp at hg ⊢;linear_combination hg
  have p : x=b*c/a := by
    apply odd_square_eq ho hx (by rw [div_pow,mul_pow,hb,hc,ha,one_mul,div_one])
    rw [g,f] at e
    field_simp at e ⊢
    exact e
  rw [f,p] at g
  exact ⟨p,by rw [f,p];field_simp,by rw [g];field_simp⟩

theorem forceD (ho : Odd n)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (he : L x a b c=L y b c a) (hf : R y b c a=L z c a b) (hg : R x a b c=R z c a b) :
    x=b*c/a ∧ y=b^3/(a*c) ∧ z=c^3/(a*b) := by
  have na := Paired.nz ho ha
  have nb := Paired.nz ho hb
  have nc := Paired.nz ho hc
  have nx := Paired.nz ho hx
  have nz := Paired.nz ho hz
  have e := Paired.stepA (Paired.nz ho hy) nb nc na hf
  have f : y=x*b^2/c^2 := by
    unfold L at he;field_simp at he ⊢;linear_combination -he
  have g : z=x*c^2/b^2 := by
    unfold R at hg;field_simp at hg ⊢;linear_combination hg
  have p : x=b*c/a := by
    apply odd_square_eq ho hx (by rw [div_pow,mul_pow,hb,hc,ha,one_mul,div_one])
    rw [g,f] at e
    field_simp at e ⊢
    exact e
  exact ⟨p,by rw [f,p];field_simp,by rw [g,p];field_simp⟩

end Young320.Mixed

/- MixedCD -/
namespace Young320.Mixed

variable {n : ℕ} {t x y z a b c : ℂ}

theorem odd_trace (ho : Odd n) (ht : t^n=1) : T t≠0 := by
  intro h
  have e := eq_neg_of_add_eq_zero_left h
  have f : (t⁻¹)^n=1 := by rw [inv_pow,ht,inv_one]
  rw [e,ho.neg_pow,f] at ht
  norm_num at ht

theorem odd_ns (ho : Odd n) (hx : x^n=1) (hne : x≠1) : x^2-1≠0 := by
  apply sub_ne_zero.mpr
  exact fun e => hne (odd_square_eq ho hx (one_pow n) (by rw [e,one_pow]))

theorem no_C (ho : Odd n) (hn : 1< n) (ht : IsPrimitiveRoot t n)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1)
    (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hxa : x≠a) (hyb : y≠b) (hzc : z≠c)
    (he : raw (T t) x y z a b c=0)
    (e : L x a b c=L y b c a) (f : R x a b c=L z c a b)
    (p : R y b c a=R z c a b) : False := by
  obtain ⟨px,py,pz⟩ := forceC ho hx hy hz ha hb hc e f p
  obtain ⟨h,hh,sq⟩ := root_sqrt ho (x:=c/a) (by rw [div_pow,hc,ha,div_one])
  let g := b/(a*h)
  have hg : g^n=1 := by unfold g;rw [div_pow,mul_pow,hb,ha,hh,one_mul,div_one]
  have na := Paired.nz ho ha
  have nb := Paired.nz ho hb
  have nc := Paired.nz ho hc
  have nh := Paired.nz ho hh
  have ng := Paired.nz ho hg
  have A : a=c/h^2 := by rw [sq];field_simp
  have B : b=c*g/h := by unfold g;field_simp;rw [sq];field_simp
  have X : x=c*h*g := by rw [px,A,B];field_simp
  have Y : y=c*g^3/h := by rw [py,A,B];field_simp
  have Z : z=c*g/h^3 := by rw [pz,A,B];field_simp
  have h1 : h≠1 := by
    intro e';apply hac
    rw [A,e'];ring
  have g1 : g≠1 := by
    intro e';apply hyb
    rw [Y,B,e'];ring
  have sep : h≠g := by
    intro e';apply hbc
    rw [B,←e'];field_simp
  have prod : h*g≠1 := by
    intro e';apply hab
    have q : g=1/h := (eq_div_iff nh).mpr ((mul_comm _ _).trans e')
    rw [A,B,q];field_simp
  have sep3 : h^3≠g := by
    intro e';apply hzc
    rw [Z,←e'];field_simp
  have prod3 : h^3*g≠1 := by
    intro e';apply hxa
    have q : g=1/h^3 := (eq_div_iff (pow_ne_zero _ nh)).mpr ((mul_comm _ _).trans e')
    rw [X,A,q];field_simp
  have hne := excluded ho hn false ht hh hg h1 g1 sep prod sep3 prod3
  have r := det_C nh ng c (T t)
  rw [X,Y,Z,A,B] at he
  rw [he,zero_mul,eq_comm] at r
  have dn := odd_trace ho ht.pow_eq_one
  apply hne
  exact (mul_eq_zero.mp r).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero dn) (pow_ne_zero _ ng))
       (pow_ne_zero _ nc)) (odd_ns ho hg g1)) (odd_ns ho hh h1))

theorem no_D (ho : Odd n) (hn : 1< n) (ht : IsPrimitiveRoot t n)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1)
    (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hxa : x≠a) (hyb : y≠b) (hzc : z≠c)
    (he : raw (T t) x y z a b c=0)
    (e : L x a b c=L y b c a) (f : R y b c a=L z c a b)
    (p : R x a b c=R z c a b) : False := by
  obtain ⟨px,py,pz⟩ := forceD ho hx hy hz ha hb hc e f p
  obtain ⟨h,hh,sq⟩ := root_sqrt ho (x:=b/c) (by rw [div_pow,hb,hc,div_one])
  let g := b/(a*h)
  have hg : g^n=1 := by unfold g;rw [div_pow,mul_pow,hb,ha,hh,one_mul,div_one]
  have na := Paired.nz ho ha
  have nb := Paired.nz ho hb
  have nc := Paired.nz ho hc
  have nh := Paired.nz ho hh
  have ng := Paired.nz ho hg
  have A : a=c*h/g := by unfold g;field_simp; rw [sq];field_simp
  have B : b=c*h^2 := by rw [sq];field_simp
  have X : x=c*h*g := by rw [px,A,B];field_simp
  have Y : y=c*h^5*g := by rw [py,A,B];field_simp
  have Z : z=c*g/h^3 := by rw [pz,A,B];field_simp
  have h1 : h≠1 := by
    intro e';apply hbc
    rw [B,e'];ring
  have g1 : g≠1 := by
    intro e';apply hxa
    rw [X,A,e'];ring
  have sep : h≠g := by
    intro e';apply hac
    rw [A,←e'];field_simp
  have prod : h*g≠1 := by
    intro e';apply hab
    have q : g=1/h := (eq_div_iff nh).mpr ((mul_comm _ _).trans e')
    rw [A,B,q];field_simp
  have sep3 : h^3≠g := by
    intro e';apply hzc
    rw [Z,←e'];field_simp
  have prod3 : h^3*g≠1 := by
    intro e';apply hyb
    have q : g=1/h^3 := (eq_div_iff (pow_ne_zero _ nh)).mpr ((mul_comm _ _).trans e')
    rw [Y,B,q];field_simp
  have hne := excluded ho hn true ht hh hg h1 g1 sep prod sep3 prod3
  have r := det_D nh ng c (T t)
  rw [X,Y,Z,A,B] at he
  rw [he,eq_comm] at r
  have dn := odd_trace ho ht.pow_eq_one
  apply hne
  exact (mul_eq_zero.mp r).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero dn) ng) (pow_ne_zero _ nh))
       (pow_ne_zero _ nc)) (odd_ns ho hg g1)) (odd_ns ho hh h1))

end Young320.Mixed

/- PairsUniform -/
namespace Young320.Paired

variable {n : ℕ} {t u x y z a b c : ℂ}

theorem avoids (ho : Odd n) (ht : t^n=1) (hu : u^n=1) (htu : t≠u)
    (ha : a^n=1) (hb : b^n=1) (hc : c^n=1) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    S a b c (t+u)≠0 ∧ t+u+2≠0 := by
  obtain ⟨l⟩ := choose_lift ho
  have h2 : (2 : AlgebraicClosure (ZMod 2))=0 := by simpa using CharP.cast_eq_zero _ 2
  have hv {r s : ℂ} (hr : r^n=1) (hs : s^n=1) (h : r≠s) :
      l.φ (l.F r)+l.φ (l.F s) ≠ 0 := by
    rw [←CharTwo.sub_eq_add]
    exact sub_ne_zero.mpr (l.sep_ne hr hs h)
  have hn (r : ℂ) (hr : r^n=1) : l.φ (l.F r)≠0 := by
    refine nz ho ?_
    rw [←map_pow,←l.exp hr,hr,l.one,map_one]
  constructor
  · intro he
    have e : S (l.F a) (l.F b) (l.F c) (l.F t+l.F u)=0 := by
      apply l.inj
      rw [S_map,map_add,l.embed ht,l.embed hu,l.embed ha,l.embed hb,l.embed hc,he,map_zero]
    have e' := congrArg l.φ e
    rw [S_map,map_add,map_zero,S,h2,zero_mul,add_zero] at e'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (hv ht hu htu) (mul_ne_zero (mul_ne_zero (hn a ha) (hn b hb)) (hn c hc)))
      (hv ha hb hab)) (hv ha hc hac)) (hv hb hc hbc) e'
  · intro he
    have e : l.F t+l.F u+2=0 := by
      apply l.inj
      rw [map_add,map_add,map_ofNat,l.embed ht,l.embed hu,he,map_zero]
    have e' := congrArg l.φ e
    rw [map_add,map_add,map_ofNat,map_zero,h2,add_zero] at e'
    exact hv ht hu htu e'

theorem no_AB (ho : Odd n) (ht : t^n=1) (hu : u^n=1) (htu : t≠u)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1)
    (ha : a^n=1) (hb : b^n=1) (hc : c^n=1) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hxa : x≠a) (hyb : y≠b) (hzc : z≠c)
    (he : raw (t+u) x y z a b c=0) :
    ¬(R x a b c = L y b c a ∧ R y b c a = L z c a b ∧ R z c a b = L x a b c) ∧
    ¬(R x a b c = L z c a b ∧ R y b c a = L x a b c ∧ R z c a b = L y b c a) := by
  have hd : t+u≠0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h,ho.neg_pow,hu] at ht
    norm_num at ht
  have hD := D_ne (nz ho ha) (nz ho hb) (nz ho hc) hab hac hbc hxa hyb hzc
  obtain ⟨neA,neB⟩ := avoids ho ht hu htu ha hb hc hab hac hbc
  constructor
  · rintro ⟨e,f,g⟩
    have X := forceA ho hx hy hz ha hb hc e f g
    have Y := forceA ho hy hz hx hb hc ha f g e
    have Z := forceA ho hz hx hy hc ha hb g e f
    have h := raw_A (t+u) (nz ho ha) (nz ho hb) (nz ho hc)
    rw [←X,←Y,←Z,he,zero_mul] at h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hd)
      (hD (Or.inl X) (Or.inl Y) (Or.inl Z))) neA h.symm
  · rintro ⟨e,f,g⟩
    have X := forceB ho hx hy hz ha hb hc e f g
    have Y := forceB ho hy hz hx hb hc ha f g e
    have Z := forceB ho hz hx hy hc ha hb g e f
    have h := raw_B (t+u) (nz ho ha) (nz ho hb) (nz ho hc)
    rw [←X,←Y,←Z,he,zero_mul] at h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hd)
      (hD (Or.inr X) (Or.inr Y) (Or.inr Z))) neB h.symm

end Young320.Paired

/- Separated -/
namespace Young320

open scoped ComplexConjugate

theorem raw_cycle (d x y z a b c : ℂ) :
    raw d y z x b c a=raw d x y z a b c := by
  unfold raw det;ring

theorem impossible_pair {n : ℕ} (ho : Odd n) (hn : 1< n)
    {t x y z a b c : ℂ} (ht : IsPrimitiveRoot t n)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1)
    (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hxa : x≠a) (hyb : y≠b) (hzc : z≠c)
    (he : raw (Mixed.T t) x y z a b c=0)
    (h : FourArrangements (L x a b c) (L y b c a) (L z c a b)
      (R x a b c) (R y b c a) (R z c a b)) : False := by
  have tu : t≠t⁻¹ := by
    intro e
    have f : t^2=1 := by
      rw [pow_two]
      simpa only [←e] using inv_mul_cancel₀ (ht.ne_zero (by omega))
    exact ht.ne_one hn (odd_square_eq ho ht.pow_eq_one (one_pow n) (by rw [f,one_pow]))
  have e₂ := (raw_cycle (Mixed.T t) x y z a b c).trans he
  have e₃ := (raw_cycle (Mixed.T t) y z x b c a).trans e₂
  obtain ⟨A,B⟩ := Paired.no_AB ho ht.pow_eq_one (by rw [inv_pow,ht.pow_eq_one,inv_one]) tu
    hx hy hz ha hb hc hab hac hbc hxa hyb hzc he
  rcases h with p|p|⟨q,r,s⟩|⟨q,r,s⟩|⟨q,r,s⟩|⟨q,r,s⟩|⟨q,r,s⟩|⟨q,r,s⟩
  · exact A p
  · exact B p
  · exact Mixed.no_C ho hn ht hx hy hz ha hb hc hab hac hbc hxa hyb hzc he q r s
  · exact Mixed.no_D ho hn ht hx hy hz ha hb hc hab hac hbc hxa hyb hzc he q r s
  · exact Mixed.no_C ho hn ht hy hz hx hb hc ha hbc hab.symm hac.symm hyb hzc hxa e₂ q r s
  · exact Mixed.no_D ho hn ht hy hz hx hb hc ha hbc hab.symm hac.symm hyb hzc hxa e₂ q r s
  · exact Mixed.no_C ho hn ht hz hx hy hc ha hb hac.symm hbc.symm hab hzc hxa hyb e₃ q r s
  · exact Mixed.no_D ho hn ht hz hx hy hc ha hb hac.symm hbc.symm hab hzc hxa hyb e₃ q r s

theorem tau_prim (k : ℕ) : IsPrimitiveRoot (tau k) (2*k+1) := by
  refine ⟨tau_unit k,?_⟩
  intro j hj
  apply (zeta_prim (n:=2*k+1) (by omega)).dvd_of_pow_eq_one
  rw [←tau_sq,←pow_mul,Nat.mul_comm,pow_mul,hj,one_pow]

end Young320

/- Coprime -/
namespace Young320
theorem det_rot (x y z : ℂ × ℂ × ℂ) : det z x y = det x y z := by
  unfold det;ring

end Young320

/- ThreeCheck -/
namespace Young320.One
open Young320.Triple

namespace E

def G : E :=
    sq (fourth g)*(sq v)+sq (sq h)*fifth g*sq (sq v) +
    cube (sq h)*cube g*cube (sq v)+sq (sq h)*fourth g*cube (sq v) +
    (sq h)*fifth g*cube (sq v)+sq (cube g)*cube (sq v) +
    (sq h)*(cube g*fourth g)+sq (fourth g) +
    (sq h)*sq (cube g)*(sq v)+(cube g*fourth g)*(sq v) +
    cube (sq h)*cube g*sq (sq v)+sq (cube g)*sq (sq v) +
    sq (sq h)*cube g*cube (sq v)+fifth g*cube (sq v) +
    sq (sq h)*fifth g+(cube g*fourth g) +
    cube (sq h)*cube g*(sq v)+(sq h)*fifth g*(sq v) +
    sq (sq h)*cube g*sq (sq v)+(sq h)*fourth g*sq (sq v) +
    fifth g*sq (sq v)+(sq h)*cube g*cube (sq v) +
    sq (sq h)*fourth g+(sq h)*fifth g +
    cube (sq h)*sq g*(sq v)+(sq h)*fourth g*(sq v) +
    cube (sq h)*g*sq (sq v)+(sq h)*cube g*sq (sq v) +
    sq (sq h)*g*cube (sq v)+(sq h)*sq g*cube (sq v) +
    (sq h)*fourth g+sq (sq h)*sq g*(sq v) +
    (sq h)*cube g*(sq v)+fourth g*(sq v) +
    cube (sq h)*sq (sq v)+(sq h)*sq g*sq (sq v) +
    sq (sq h)*cube (sq v)+sq g*cube (sq v) +
    sq (sq h)*sq g+fourth g +
    cube (sq h)*(sq v)+cube g*(sq v) +
    (sq h)*g*sq (sq v)+sq g*sq (sq v) +
    (sq h)*cube (sq v)+g*cube (sq v) +
    cube (sq h)+sq (sq h)*g +
    (sq h)*sq g+cube g +
    sq (sq h)*(sq v)+g*sq (sq v)

def cubed : E → E
  | h => T false h g
  | g => cube g
  | v => cube v
  | d | l | one => 1
  | plus a b => cubed a + cubed b
  | times a b => cubed a * cubed b
  | neg a => -(cubed a)

def factor : E := (g+1)*(sq v+1)*(sq h+sq g+1)*(fourth v+sq h*sq v+sq g)

def target : E := fifth h*sq (cube g)*fifth (g+1)*cube (sq v+1)*cube (sq h+g)*
  cube (sq h+sq g+1)*sq (fourth v+sq h*sq v+sq g)*(sq g+g+1)

end E

namespace Three

def check₁ : Bool := zero (next E.form 1 init - E.ev init (E.sq E.g)*E.ev init E.factor*E.ev init E.G)

def fillY : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,x => Nat.lor (scatter 4 x)
      (Nat.shiftLeft (fillY k (Nat.shiftRight x 16)) 1792)

def fill : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,x => Nat.lor (fillY 25 x)
      (Nat.shiftLeft (fill k (Nat.shiftRight x 400)) 229376)

def n0 : ℕ := Nat.shiftLeft (fill 12 0x300040007000f000f005900eb00d900f304ff038708ac2143074a147f144a0000000000000000000000000000000100030003000c00120022002800f201c4028a06fa02301b580bc32fdf19f42f01345a000000000000000000000000000100030005000a000e002a002c00ed0066032b05200c8204c30d582efd05c1294e136e24c00000000000000000000000000001000f000200250079004b01e80135051a0bd608380a3c6e237200598a129c3d792aa20ef0000000000000000000020000000100110009005500b40135000802860f2a1de237250e5948bf6eec3f6836841c163ff4584000000000000000020005000900080010007d00740188024b01650eac163930c011524c9e5e8c28906e7f253d215326eb61de0000000000020002000200190016004c008800160102005309c20f483ef656a26da23454102904aa3e0827c90a4339a71928000000030004000b0000002f00310078012700c002bc033a115811040f5865007d766ade37e46ab557737a3052cf01721cc000010000000100140009005f00b201330382033807e01ab73f192b6a0e8f7733484c63705a387def152b7c3d110c51bc516c0001000200030008005c001b0174034b00180eaf1e3b0fb133d10fac3abb1dc361a97afe3645322d6f7775ca4bd82d121568000b000700310061002f000e029b0733046d07aa08e100aa310f28572873244868283c4430505730761a55f0016467f01a78000f00000033000000e900ff01ed02170b800e5d18ed13970f6b0da83de9247619e51710161e755635b842ca613c17481cb0) 1792
def n1 : ℕ := Nat.shiftLeft (fill 12 0x2ca17890a7f007c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000d18042316ff0c8200000000000000000000000000000000000000000000000000000000000000000000000000000000100015741e3e1d5404c400000000000000000000000000000000000000000000000000000000000000000000000010003000000032a91ecb1728170c00000000000000000000000000000000000000000000000000000000000000000000100010003000100015d70deb2efc06180000000000000000000000000000000000000000000000000000000000000000100010001000300030001e073eaa20a32c00000000000000000000000000000000000000000000000000000000000000100030003000200000000000011a3b650d97250a00000000000000000000000000000000000000000000000000000000100010001000200020003000300012de3c450215222000000000000200000000000000000000000000000000000000001000100000000000000010000000300028aa2de02cda25d00000000000010007001c0035001e004c01f6037d050b07fb0caf0aaf1a9a0f0e022f033429c020cb26510e1702142240202c0000000000010001000c00300056007901de007400ea09440eac002d185415f91f3502f3200b23e616fa02620db00dda35c8000000000001000a0005000e003800dc014e03d2078a01250e790f770ca11d79183d1f8919c33f6801ec3d44127e06c424d8) 3612
def n2 : ℕ := Nat.shiftLeft (fill 12 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030007000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000b00ca0000000000000000000000000000000000000000000000000000000000000000000000000001000100070005001d00490130000000000000000000000000000000000000000000000000000000000000000000000000000e000f001f00840161010301040000000000000000000000000000000000000000000000000000000000000002000d00030000001f00b700e80150004d0030) 28
def n3 : ℕ := Nat.shiftLeft (fill 12 0x30007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100010003000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000030001000d0009000000000000000000000000000000000000000000000000000000000000000000000000000000010001000e000d0037005400000000000000000000000000000000000000000000000000000000000000000000000000020002000800080020007d00b70000000000000000000000000000000000000000000000000000000000000000000000000003000f0008000f007f004a00b2) 7196

def check₂ : Bool := zero (
  E.ev init (E.law false)*witness n0 + next E.form 1 init * witness n1 +
  next E.form 2 init * witness n2 + E.ev init (E.cubed E.G)*
    (E.ev init E.factor*witness n3) - E.ev init E.target)

set_option maxHeartbeats 2000000 in
theorem pass₁ : check₁=true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem pass₂ : check₂=true := by decide +kernel

end Three
end Young320.One

/- ThreeCert -/
namespace Young320.One
open Young320.Triple
variable {A : Type} [CommRing A] {K : Type} [Field K] [CharP K 2]

namespace E
theorem ev_sq (s : Vec A) (a : E) : ev s (sq a)=(ev s a)^2 := (pow_two _).symm
theorem ev_cube (s : Vec A) (a : E) : ev s (cube a)=(ev s a)^3 := by
  rw [show (3:ℕ)=2+1 from rfl,pow_succ,←ev_sq];rfl
theorem ev_fourth (s : Vec A) (a : E) : ev s (fourth a)=(ev s a)^4 := by
  rw [fourth,ev_sq,ev_sq,←pow_mul]
theorem ev_fifth (s : Vec A) (a : E) : ev s (fifth a)=(ev s a)^5 := by
  rw [show (5:ℕ)=4+1 from rfl,pow_succ,←ev_fourth];rfl

theorem ev_cubed (s : Vec A) (a : E) :
    ev s (cubed a) = ev ⟨tx false s.h s.g,s.g^3,s.v^3,1,1⟩ a := by
  induction a with
  | h => exact ev_T s false h g
  | g => exact ev_cube s g
  | v => exact ev_cube s v
  | plus a b ha hb => exact congrArg₂ (· + ·) ha hb
  | times a b ha hb => exact congrArg₂ (· * ·) ha hb
  | neg a ha => exact congrArg (fun z => -z) ha
  | _ => rfl

theorem ev_factor (x y v : A) :
    ev (start x y v) factor=(y+1)*(v^2+1)*(x^2+y^2+1)*(v^4+x^2*v^2+y^2) := by
  simp only [factor,ev_sq,ev_fourth,ev,start]

theorem ev_target (x y v : A) :
    ev (start x y v) target = x^5*(y^3)^2*(y+1)^5*(v^2+1)^3*(x^2+y)^3*
      (x^2+y^2+1)^3*(v^4+x^2*v^2+y^2)^2*(y^2+y+1) := by
  simp only [target,ev_sq,ev_cube,ev_fourth,ev_fifth,ev,start]
end E

namespace Three

omit [CharP K 2] in
theorem nz {x y v : K} (h : goal x y v ≠ 0) :
    (E.ev (start x y v) (E.sq E.g)*E.ev (start x y v) E.factor≠0) ∧
    (y^2+y+1≠0 → E.ev (start x y v) E.target≠0) := by
  simp only [goal,ne_eq,mul_eq_zero,pow_eq_zero_iff (by decide : 7≠0),
    pow_eq_zero_iff (by decide : 4≠0),pow_eq_zero_iff (by decide : 3≠0),
    pow_eq_zero_iff (by decide : 2≠0),not_or] at h
  obtain ⟨⟨⟨⟨⟨⟨hx,hy⟩,hy1⟩,hv⟩,hx2⟩,hx3⟩,hv2⟩ := h
  rw [E.ev_sq,E.ev_factor,E.ev_target]
  constructor
  · exact mul_ne_zero (pow_ne_zero _ hy) (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hy1 hv) hx3) hv2)
  · intro hu
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ (pow_ne_zero _ hy)))
      (pow_ne_zero _ hy1)) (pow_ne_zero _ hv)) (pow_ne_zero _ hx2))
      (pow_ne_zero _ hx3)) (pow_ne_zero _ hv2)) hu

theorem extract [CharZero A] [IsDomain A] (φ : A →+* K) (x y v : A)
    (he : ∀ m : ℕ, φ (E.ev (start x y v) ((E.delta^[m]) E.form))=0)
    (h : goal (φ x) (φ y) (φ v) ≠ 0) :
    E.ev ⟨φ x,φ y,φ v,1,1⟩ E.G=0 := by
  have l := valid x y v
  have k : 1≤5 := by decide
  have r1 := sem_mul k ((l.ev_ok (E.sq E.g)).weaken k) ((l.ev_ok E.factor).weaken k)
  have r2 := sem_mul k r1 ((l.ev_ok E.G).weaken k)
  have q := sem_sub k ((l.next_ok E.form 1 (by decide)).weaken (by decide)) r2
  have z := q.vanish φ pass₁
  rw [map_sub,he,zero_sub,neg_eq_zero,map_mul,map_mul,E.ev_map,E.ev_map,E.ev_map,map_start] at z
  exact (mul_eq_zero.mp z).resolve_left (nz h).1

theorem certified [CharZero A] [IsDomain A] (φ : A →+* K) (x y v : A)
    (he : ∀ m : ℕ, φ (E.ev (start x y v) ((E.delta^[m]) E.form))=0)
    (hw : power false (φ x) (φ y) (φ v) (N (φ x) (φ y) (φ v)) (L (φ x) (φ y) (φ v))=0)
    (hc : E.ev ⟨tx false (φ x) (φ y),(φ y)^3,(φ v)^3,1,1⟩ E.G=0) :
    E.ev (start (φ x) (φ y) (φ v)) E.target = 0 := by
  obtain ⟨a,ha⟩ := sem_witness x y v n0
  obtain ⟨b,hb⟩ := sem_witness x y v n1
  obtain ⟨c,hc'⟩ := sem_witness x y v n2
  obtain ⟨d,hd⟩ := sem_witness x y v n3
  have l := valid x y v
  have k : 1≤5 := by decide
  have r1 := sem_mul k ((l.ev_ok (E.law false)).weaken k) ha
  have r2 := sem_mul k ((l.next_ok E.form 1 (by decide)).weaken (by decide)) hb
  have r3 := sem_mul k ((l.next_ok E.form 2 (by decide)).weaken (by decide)) hc'
  have r4 := sem_mul k ((l.ev_ok (E.cubed E.G)).weaken k)
    (sem_mul k ((l.ev_ok E.factor).weaken k) hd)
  have q := sem_sub k (sem_add k (sem_add k (sem_add k r1 r2) r3) r4) ((l.ev_ok E.target).weaken k)
  have z := q.vanish φ pass₂
  have e : φ (E.ev (start x y v) (E.law false))=0 := by
    rw [E.ev_map,map_start,E.ev_law];exact hw
  have g : φ (E.ev (start x y v) (E.cubed E.G))=0 := by
    rw [E.ev_map,map_start,E.ev_cubed];exact hc
  simp only [map_sub,map_add,map_mul,he,e,g,zero_mul,zero_add,zero_sub,neg_eq_zero] at z
  rwa [E.ev_map,map_start] at z

end Three
end Young320.One

/- ThreeExcluded -/
namespace Young320.One.Three

variable {K : Type} [Field K] [CharP K 2]

theorem core {n : ℕ} (ho : Odd n) (k3 : n.Coprime 3)
    {b c v t u : ℂ} (hb : b^n=1) (hc : c^n=1) (hv : v^n=1) (ht : t^n=1) (hu : u^n=1)
    (htu : t*u=1) (hne : t≠u) (hb1 : b≠1) (hc1 : c≠1) (hv1 : v≠1)
    (hbc : b≠c) (hvb : v≠b) (hvc : v≠c) (hbt : b≠t) (hbu : b≠u)
    (l : CyclicLift n (Ring n) K) (hf : F (b+c) (b*c) v (t+u)=0) :
    let x := l.F b+l.F c
    let y := l.F b*l.F c
    let z := l.F v
    (∀ m : ℕ, l.φ (E.ev (start x y z) ((E.delta^[m]) E.form))=0) ∧
    (goal (l.φ x) (l.φ y) (l.φ z)≠0) ∧
    (power false (l.φ x) (l.φ y) (l.φ z)
      (N (l.φ x) (l.φ y) (l.φ z)) (L (l.φ x) (l.φ y) (l.φ z))=0) ∧
    ((l.φ y)^2+l.φ y+1≠0) := by
  have hn : n≠0 := by obtain ⟨k,hk⟩ := ho;omega
  have nz {x : ℂ} (hx : x^n=1) : x≠0 := by
    intro h;rw [h,zero_pow hn] at hx;exact zero_ne_one hx
  have he : F (l.F b+l.F c) (l.F b*l.F c) (l.F v) (l.F t+l.F u) = 0 := by
    apply l.inj
    rw [F_map,map_add,map_add,map_mul,l.embed hb,l.embed hc,l.embed hv,l.embed ht,l.embed hu,
      hf,map_zero]
  have hx : l.σ (l.F b+l.F c)=(l.F b+l.F c)^2-2*(l.F b*l.F c) := by
    rw [map_add,l.shift,l.shift];ring
  have hy : l.σ (l.F b*l.F c)=(l.F b*l.F c)^2 := by rw [map_mul,l.shift,l.shift,mul_pow]
  have hd : l.σ (l.F t+l.F u)=(l.F t+l.F u)^2-2 := by
    rw [map_add,l.shift,l.shift,add_sq,mul_assoc,l.unit ht hu htu];ring
  have hD : l.φ (l.F t+l.F u)≠0 := by
    rw [map_add,←CharTwo.sub_eq_add]
    exact sub_ne_zero.mpr (l.sep_ne ht hu hne)
  have hv' := next_vanish l.φ l.σ hx hy (l.shift v) hd he hD
  have e := leading (x:=l.φ (l.F b+l.F c)) (y:=l.φ (l.F b*l.F c)) (v:=l.φ (l.F v)) hD
    (by rw [←F_map,he,map_zero])
  rw [map_add,map_mul,map_add] at e
  have n3 : (l.φ (l.F b))^3≠(l.φ (l.F c))^3 :=
    fun h => pow_ne hn k3 hb hc hbc (l.pow_sep hb hc 3 h)
  have g := nonvanishing (l.nonzero hb (nz hb)) (l.nonzero hc (nz hc))
    (l.sep_one hb hb1) (l.sep_one hc hc1) (l.sep_one hv hv1)
    (l.sep_ne hb hc hbc) (l.sep_ne hv hb hvb) (l.sep_ne hv hc hvc)
    (l.sep_ne hb ht hbt) (l.sep_ne hb hu hbu) (by rw [←map_mul,l.unit ht hu htu,map_one]) n3 e
  dsimp only
  refine ⟨hv',?_,?_,?_⟩
  · rw [map_add,map_mul];exact g
  · rw [map_add,map_mul]
    exact legal_power false e (conjugate l hn false k3 hb hc hv ht hu htu hne he)
  · intro h
    let a := l.φ (l.F b*l.F c)
    have ha : a^3=1 := by
      apply sub_eq_zero.mp
      rw [show a^3-1=(a^2+a+1)*(a-1) by ring,h,zero_mul]
    have qa : a^n=1 := by
      unfold a
      rw [map_mul,mul_pow,l.root hb,l.root hc,one_mul]
    have ka := orderOf_dvd_of_pow_eq_one qa
    have k := Nat.dvd_gcd ka (orderOf_dvd_of_pow_eq_one ha)
    have k1 : orderOf a=1 := Nat.eq_one_of_dvd_one (k3.gcd_eq_one ▸ k)
    have aa : a=1 := orderOf_eq_one_iff.mp k1
    change a^2+a+1=0 at h
    rw [aa,one_pow,CharTwo.add_self_eq_zero,zero_add] at h
    exact one_ne_zero h

theorem excluded {n : ℕ} (ho : Odd n) (k3 : n.Coprime 3)
    {b c v t u : ℂ} (hb : b^n=1) (hc : c^n=1) (hv : v^n=1) (ht : t^n=1) (hu : u^n=1)
    (htu : t*u=1) (hne : t≠u) (hb1 : b≠1) (hc1 : c≠1) (hv1 : v≠1)
    (hbc : b≠c) (hvb : v≠b) (hvc : v≠c) (hbt : b≠t) (hbu : b≠u) :
    F (b+c) (b*c) v (t+u)≠0 := by
  have hn : n≠0 := by obtain ⟨k,hk⟩ := ho;omega
  obtain ⟨l⟩ := choose_lift ho
  intro hf
  obtain ⟨hδ,hg,ha,hy⟩ := core ho k3 hb hc hv ht hu htu hne hb1 hc1 hv1 hbc hvb hvc hbt hbu l hf
  apply (nz hg).2 hy
  apply certified l.φ _ _ _ hδ ha
  have p {x : ℂ} (hx : x^n=1) : (x^3)^n=1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,hx,one_pow]
  have q {x : ℂ} (hx : x^n=1) (hx1 : x≠1) : x^3≠1 := by
    simpa only [one_pow] using pow_ne hn k3 hx (one_pow n) hx1
  have hcub : F (b^3+c^3) (b^3*c^3) (v^3) (t^3+u^3) = 0 := by
    obtain ⟨σ,hσ⟩ := auto hn k3
    have mp {a : ℂ} (ha : a^n=1) : σ (l.F a)=(l.F a)^3 :=
      hσ _ (by rw [←l.exp ha,ha,l.one])
    have he : F (l.F b+l.F c) (l.F b*l.F c) (l.F v) (l.F t+l.F u) = 0 := by
      apply l.inj
      rw [F_map,map_add,map_add,map_mul,l.embed hb,l.embed hc,l.embed hv,l.embed ht,l.embed hu,
        hf,map_zero]
    have h := congrArg (fun a => l.ι (σ a)) he
    simpa only [F_map,map_zero,map_mul,map_add,mp hb,mp hc,mp hv,mp ht,mp hu,map_pow,
      l.embed hb,l.embed hc,l.embed hv,l.embed ht,l.embed hu] using h
  obtain ⟨hδ',hg',_⟩ := core ho k3 (p hb) (p hc) (p hv) (p ht) (p hu)
    (by rw [←mul_pow,htu,one_pow]) (pow_ne hn k3 ht hu hne) (q hb hb1) (q hc hc1) (q hv hv1)
    (pow_ne hn k3 hb hc hbc) (pow_ne hn k3 hv hb hvb) (pow_ne hn k3 hv hc hvc)
    (pow_ne hn k3 hb ht hbt) (pow_ne hn k3 hb hu hbu) l hcub
  have r := extract l.φ _ _ _ hδ' hg'
  simp only [l.exp hb,l.exp hc,l.exp hv,map_add,map_mul,map_pow] at r
  rw [map_add,map_mul,transfer,mul_pow]
  exact r

end Young320.One.Three

/- Newton -/
namespace Young320.Newton
variable {K : Type*} [Field K]

def A (x y z a b c : K) := x+y+z+(a+b+c)
def B (x y z a b c : K) := (x*y+x*z+y*z)+(a*b+a*c+b*c)+(x+y+z)*(a+b+c)
def C (x y z a b c : K) := x*y*z+a*b*c+(x*y+x*z+y*z)*(a+b+c)+(a*b+a*c+b*c)*(x+y+z)
def D (x y z a b c : K) := (x*y+x*z+y*z)*(a*b+a*c+b*c)+x*y*z*(a+b+c)+a*b*c*(x+y+z)
def E (x y z a b c : K) := (x*y+x*z+y*z)*(a*b*c)+(a*b+a*c+b*c)*(x*y*z)

theorem newton (x y z a b c : K) :
    A (x^3) (y^3) (z^3) (a^3) (b^3) (c^3) =
      A x y z a b c ^3-3*A x y z a b c * B x y z a b c+3*C x y z a b c := by
  unfold A B C
  ring

theorem rev (x y z a b c r : K) :
    (r+x)*(r+y)*(r+z)*(r+a)*(r+b)*(r+c) -
    (1+r*x)*(1+r*y)*(1+r*z)*(1+r*a)*(1+r*b)*(1+r*c) =
    (1-x*y*z*(a*b*c))*(r^6-1)+(A x y z a b c-E x y z a b c)*(r^5-r)+
      (B x y z a b c-D x y z a b c)*(r^4-r^2) := by
  unfold A B D E
  ring

variable {x y z a b c : K}

theorem inverse (hp : x*y*z*(a*b*c)=1) :
    A x⁻¹ y⁻¹ z⁻¹ a⁻¹ b⁻¹ c⁻¹ = E x y z a b c ∧
    B x⁻¹ y⁻¹ z⁻¹ a⁻¹ b⁻¹ c⁻¹ = D x y z a b c ∧
    C x⁻¹ y⁻¹ z⁻¹ a⁻¹ b⁻¹ c⁻¹ = C x y z a b c := by
  have nz : x*y*z*(a*b*c)≠0 := by rw [hp];exact one_ne_zero
  simp only [ne_eq,mul_eq_zero,not_or] at nz
  obtain ⟨⟨⟨hx,hy⟩,hz⟩,⟨⟨ha,hb⟩,hc⟩⟩ := nz
  have q (u v : K) (he : x*y*z*(a*b*c)*u=v) : u=v := by rwa [hp,one_mul] at he
  refine ⟨q _ _ ?_,q _ _ ?_,q _ _ ?_⟩ <;> first
    | unfold A E;field_simp;ring
    | unfold B D;field_simp;ring
    | unfold C;field_simp;ring

variable [CharP K 2]

theorem trace_eq {i : ℕ}
    (h : tr i x+tr i y+tr i z+(tr i a+tr i b+tr i c)=0) :
    A (x^i) (y^i) (z^i) (a^i) (b^i) (c^i) =
      A ((x⁻¹)^i) ((y⁻¹)^i) ((z⁻¹)^i) ((a⁻¹)^i) ((b⁻¹)^i) ((c⁻¹)^i) := by
  rw [←sub_eq_zero,CharTwo.sub_eq_add,←h]
  unfold A tr
  ring

theorem vanishing (hp : x*y*z*(a*b*c)=1)
    (h₁ : tr 1 x+tr 1 y+tr 1 z+(tr 1 a+tr 1 b+tr 1 c)=0)
    (h₃ : tr 3 x+tr 3 y+tr 3 z+(tr 3 a+tr 3 b+tr 3 c)=0)
    (hopp : ∀ u∈[x,y,z,a,b,c], ∀ v∈[x,y,z,a,b,c], u*v=1 → u=1) :
    A x y z a b c=0 := by
  have he := trace_eq h₁
  have hj := trace_eq h₃
  obtain ⟨i1,i2,i3⟩ := inverse hp
  simp only [pow_one,i1] at he
  rw [newton,newton,i1,i2,i3,←he] at hj
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  rw [show (3:K)=1 by rw [show (3:K)=2+1 by ring,h2,zero_add],one_mul] at hj
  by_contra hn
  have hd : B x y z a b c = D x y z a b c := by
    exact mul_left_cancel₀ hn (sub_right_inj.mp (add_right_cancel hj))
  have all (r : K) (hr : r∈[x,y,z,a,b,c]) : r=1 := by
    have q := rev x y z a b c r
    rw [hp,he,hd,sub_self,sub_self,sub_self,zero_mul,zero_mul,zero_mul,
      zero_add,zero_add,sub_eq_zero] at q
    have h : (r+x)*(r+y)*(r+z)*(r+a)*(r+b)*(r+c)=0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [CharTwo.add_self_eq_zero,
        zero_mul,mul_zero]
    rw [q] at h
    have e (u : K) : 1+r*u=0 ↔ r*u=1 := by
      rw [add_comm,←CharTwo.sub_eq_add,sub_eq_zero]
    simp only [mul_eq_zero,e] at h
    rcases h with (((((h|h)|h)|h)|h)|h) <;> exact hopp r hr _ (by simp) h
  rw [A,all x (by simp),all y (by simp),all z (by simp),
    all a (by simp),all b (by simp),all c (by simp),CharTwo.add_self_eq_zero] at hn
  exact hn (by simp)

end Young320.Newton

/- NewtonVandermonde -/
namespace Young320.Newton
open Finset

variable {K : Type*} [Field K] [DecidableEq K]

theorem interpolate (s t : Finset K) (g : K → K)
    (h : ∀ j≤ t.card, ∑ z ∈ s, g z*z^j=0) :
    ∑ z ∈ s, g z * ∏ r ∈ t, (z-r) = 0 := by
  induction t using Finset.induction_on generalizing g with
  | empty => simpa using h 0 (by simp)
  | @insert a t ha ih =>
    rw [card_insert_of_notMem ha] at h
    simp only [prod_insert ha,←mul_assoc]
    apply ih (fun z => g z*(z-a))
    intro j hj
    have e (z : K) : g z*(z-a)*z^j=g z*z^(j+1)-a*(g z*z^j) := by rw [pow_succ];ring
    simp only [e,sum_sub_distrib,←mul_sum,h j (by omega),h (j+1) (by omega),mul_zero,sub_zero]

theorem isolated (s : Finset K) (g : K → K)
    (h : ∀ j< s.card, ∑ z ∈ s, g z*z^j=0) {w : K} (hw : w∈s) : g w=0 := by
  have e := interpolate s (s.erase w) g (fun j hj => h j (by
    rw [card_erase_of_mem hw] at hj
    have := card_pos.mpr (show s.Nonempty from ⟨w,hw⟩)
    omega))
  rw [sum_eq_single_of_mem w hw] at e
  · apply (mul_eq_zero.mp e).resolve_right
    exact prod_ne_zero_iff.mpr fun x hx => sub_ne_zero.mpr (mem_erase.mp hx).1.symm
  · intro b hb hbw
    rw [prod_eq_zero (mem_erase.mpr ⟨hbw,hb⟩) (sub_self b),mul_zero]

variable [CharP K 2]
omit [DecidableEq K] in
theorem sq (x y : K) : (x+y)^2=x^2+y^2 := by
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  rw [add_sq,h2,zero_mul,zero_mul,add_zero]

omit [CharP K 2] in
theorem all_even (l : List K) (hne : ∀ z∈l, z≠0)
    (hh : ∀ j<(support l).card, (∑ u ∈ support l, u⁻¹*u^j)=0) (w : K) :
    Even (l.count w) := by
  have no : w∉support l := by
    intro hw
    have h' := isolated (support l) (fun z => z⁻¹) hh hw
    have hw' := (support_mem l w).mp hw
    have hm : w∈l := List.count_pos_iff.mp (by omega)
    exact hne w hm (inv_eq_zero.mp h')
  have no' : l.count w%2≠1 := fun e => no ((support_mem l w).mpr e)
  exact Nat.even_iff.mpr (by omega)

theorem even_count {x y z a b c : K}
    (hp : x*y*z*(a*b*c)=1) (h₁ : A x y z a b c=0)
    (hi : A x⁻¹ y⁻¹ z⁻¹ a⁻¹ b⁻¹ c⁻¹=0) (h₃ : A (x^3) (y^3) (z^3) (a^3) (b^3) (c^3)=0)
    (w : K) : Even ([x,y,z,a,b,c].count w) := by
  let l := [x,y,z,a,b,c]
  have nz : x*y*z*(a*b*c)≠0 := by rw [hp];exact one_ne_zero
  simp only [ne_eq,mul_eq_zero,not_or] at nz
  obtain ⟨⟨⟨hx,hy⟩,hz⟩,⟨⟨ha,hb⟩,hc⟩⟩ := nz
  have h₂ : A (x^2) (y^2) (z^2) (a^2) (b^2) (c^2)=0 := by
    simpa only [A,sq,zero_pow (by decide : 2≠0)] using congrArg (fun t : K => t^(2:ℕ)) h₁
  have h₄ : A (x^4) (y^4) (z^4) (a^4) (b^4) (c^4)=0 := by
    simpa only [A,sq,zero_pow (by decide : 2≠0),←pow_mul] using congrArg (fun t : K => t^(2:ℕ)) h₂
  have e (i : ℕ) (h : i≤4) : (l.map (fun z => z^i)).sum=0 := by
    change ([x^i,y^i,z^i,a^i,b^i,c^i] : List K).sum=0
    rw [show ([x^i,y^i,z^i,a^i,b^i,c^i] : List K).sum=A (x^i) (y^i) (z^i) (a^i) (b^i) (c^i) by
      simp [A,add_assoc]]
    interval_cases i
    · simp only [A,pow_zero,CharTwo.add_self_eq_zero]
    · simpa only [pow_one] using h₁
    · exact h₂
    · exact h₃
    · exact h₄
  have hh (j : ℕ) (hj : j<(support l).card) : (∑ u ∈ support l, u⁻¹*u^j)=0 := by
    rw [support_sum]
    cases j with
    | zero => simpa only [l,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        pow_zero,mul_one,add_zero,A,add_assoc] using hi
    | succ j =>
      have h : l.length=6 := rfl
      obtain ⟨m,hm⟩ := support_size l
      have he := e j (by omega)
      have t {r : K} (hr : r≠0) : r⁻¹*r^(j+1)=r^j := by rw [pow_succ',inv_mul_cancel_left₀ hr]
      simpa only [l,List.map_cons,List.map_nil,t hx,t hy,t hz,t ha,t hb,t hc] using he
  refine all_even l ?_ hh w
  intro u hu
  simp only [l,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

end Young320.Newton

/- NewtonSix -/
namespace Young320.Newton

variable {K : Type*} [Field K] [CharP K 2]

theorem no_op {x y z a b c : K}
    (hp : x*y*z*(a*b*c)=1)
    (he : tr 1 x+tr 1 y+tr 1 z+(tr 1 a+tr 1 b+tr 1 c)=0)
    (h : ∀ u ∈ [x,y,z], ∀ v ∈ [a,b,c], u*v≠1)
    (u : K) (hu : u∈[x,y,z,a,b,c]) (v : K) (hv : v∈[x,y,z,a,b,c]) (e : u*v=1) :
    u=1 := by
  have l := no_op_one_side x y z a b c hp he h
  have r := no_op_one_side a b c x y z ((mul_comm _ _).trans hp)
    ((add_comm _ _).trans he) (fun v hv u hu e => h u hu v hv ((mul_comm _ _).trans e))
  have hh : u=v := by
    change u ∈ [x,y,z] ++ [a,b,c] at hu
    change v ∈ [x,y,z] ++ [a,b,c] at hv
    rcases List.mem_append.mp hu with ht|ht <;> rcases List.mem_append.mp hv with ht'|ht'
    · exact l _ ht _ ht' e
    · exact (h _ ht _ ht' e).elim
    · exact (h _ ht' _ ht ((mul_comm _ _).trans e)).elim
    · exact r _ ht _ ht' e
  have p : (u+1)^2=0 := by
    rw [sq,one_pow,pow_two,show u*u=1 by rwa [←hh] at e,CharTwo.add_self_eq_zero]
  exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add];exact eq_zero_of_pow_eq_zero p)

variable [DecidableEq K]

theorem multiplicity {n : ℕ} (h3 : n.Coprime 3)
    (x y z a b c : K)
    (hr : ∀ r∈[x,y,z,a,b,c], r^n=1)
    (hp : x*y*z*(a*b*c)=1)
    (he : ∀ k : ℕ, n.Coprime k →
      tr k x+tr k y+tr k z+(tr k a+tr k b+tr k c)=0)
    (h : ∀ u ∈ [x,y,z], ∀ v ∈ [a,b,c], u*v≠1) (w : K) :
    Even ([x,y,z,a,b,c].count w) := by
  have e := he 1 (Nat.coprime_one_right _)
  have q := he 3 h3
  have g := vanishing hp e q (no_op hp e h)
  have i : A x⁻¹ y⁻¹ z⁻¹ a⁻¹ b⁻¹ c⁻¹=0 := by
    have h' := trace_eq e
    simp only [pow_one,g] at h'
    exact h'.symm
  apply even_count hp g i
  have z₃ : x^3 * y^3 * z^3 * (a^3 * b^3 * c^3) = 1 := by
    rw [←mul_pow,←mul_pow,←mul_pow,←mul_pow,←mul_pow,hp,one_pow]
  have he₃ : ∀ k : ℕ, n.Coprime k →
      tr k (x^3)+tr k (y^3)+tr k (z^3)+(tr k (a^3)+tr k (b^3)+tr k (c^3))=0 := by
    intro k hk
    simpa only [tr,←inv_pow,←pow_mul] using he (3*k) (Nat.coprime_mul_iff_right.mpr ⟨h3,hk⟩)
  have no₃ : ∀ u∈[x^3,y^3,z^3], ∀ v∈[a^3,b^3,c^3], u*v≠1 := by
    intro u hu v hv
    change u∈[x,y,z].map (fun r => r^3) at hu
    change v∈[a,b,c].map (fun r => r^3) at hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    intro e
    apply h p hp q hq
    have hn : (p*q)^n=1 := by
      rw [mul_pow,hr p (List.mem_append_left [a,b,c] hp),
        hr q (List.mem_append_right [x,y,z] hq),one_mul]
    have h' := pow_gcd_eq_one.mpr ⟨hn,(show (p*q)^3=1 by rw [mul_pow,e])⟩
    rwa [h3.gcd_eq_one,pow_one] at h'
  have he₁ := he₃ 1 (Nat.coprime_one_right _)
  exact vanishing z₃ he₁ (he₃ 3 h3) (no_op z₃ he₁ no₃)

end Young320.Newton

/- H1 -/
namespace Young320
open scoped ComplexConjugate

section
variable {K : Type*} [Field K] [CharP K 2] {x y z a b c : K}
theorem leading_three [DecidableEq K] {n : ℕ} (ho : Odd n) (hcop : n.Coprime 3)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1)
    (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hxy : x≠y) (hyz : y≠z) (hzx : z≠x)
    (hab : a≠b) (hbc : b≠c) (hca : c≠a)
    (hrxy : a^2/x≠b^2/y) (hryz : b^2/y≠c^2/z) (hrzx : c^2/z≠a^2/x)
    (he : ∀ k : ℕ, n.Coprime k → leading (x^k) (y^k) (z^k) (a^k) (b^k) (c^k)=0)
    (w : K) :
    Even ([L x a b c,L y b c a,L z c a b,R x a b c,R y b c a,R z c a b].count w) := by
  have nn : n≠0 := by obtain ⟨k,e⟩ := ho;omega
  have nz {d : K} (e : d^n=1) : d≠0 := by
    intro h; rw [h,zero_pow nn] at e; exact zero_ne_one e
  have nx := nz hx
  have ny := nz hy
  have nz' := nz hz
  have na := nz ha
  have nb := nz hb
  have nc := nz hc
  refine Newton.multiplicity hcop _ _ _ _ _ _ ?_ (prod_six nx ny nz' na nb nc) ?_ ?_ w
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [L,R,mul_pow,div_pow,hx,hy,hz,ha,hb,hc]
  · exact fun k hk => leading_sum nx ny nz' na nb nc k (he k hk)
  · intro u hu v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
    · exact cross_self nx na nb nc hbc
    · exact cross_next nx ny na nb nc hrxy
    · exact cross_prev nx nz' na nb nc hzx.symm
    · exact cross_prev ny nx nb nc na hxy.symm
    · exact cross_self ny nb nc na hca
    · exact cross_next ny nz' nb nc na hryz
    · exact cross_next nz' nx nc na nb hrzx
    · exact cross_prev nz' ny nc na nb hyz.symm
    · exact cross_self nz' nc na nb hab

end

section
variable {F K : Type*} [Field F] [Field K]
variable {n : ℕ} {f : F → K} (h : Transport n f)
include h
theorem Transport.mult_three [DecidableEq F] [CharP K 2]
    (ho : Odd n) (hcop : n.Coprime 3) {t u x y z a b c : F}
    (ht : t^n=1) (hu : u^n=1) (htu : t≠u)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1)
    (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hxy : x≠y) (hyz : y≠z) (hzx : z≠x)
    (hab : a≠b) (hbc : b≠c) (hca : c≠a)
    (hrxy : a^2/x≠b^2/y) (hryz : b^2/y≠c^2/z) (hrzx : c^2/z≠a^2/x)
    (he : raw (t+u) x y z a b c=0) (w : F) :
    Even ([L x a b c,L y b c a,L z c a b,R x a b c,R y b c a,R z c a b].count w) := by
  classical
  let l := [L x a b c,L y b c a,L z c a b,R x a b c,R y b c a,R z c a b]
  have hl : ∀ r∈l,r^n=1 := by
    intro r hr
    simp only [l,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [L,R,mul_pow,div_pow,hx,hy,hz,ha,hb,hc]
  change Even (l.count w)
  by_cases hw : w∈l
  · rw [←h.count hl (hl _ hw)]
    simp only [l,List.map_cons,List.map_nil,h.mapL hx ha hb hc,h.mapL hy hb hc ha,
      h.mapL hz hc ha hb,h.mapR hx ha hb hc,h.mapR hy hb hc ha,h.mapR hz hc ha hb]
    have r {i j : F} (hi : i^n=1) (hj : j^n=1) : (j^2/i)^n=1 := by
      rw [div_pow,←pow_mul,Nat.mul_comm,pow_mul,hj,one_pow,hi,div_one]
    apply leading_three ho hcop (h.roots hx) (h.roots hy) (h.roots hz)
      (h.roots ha) (h.roots hb) (h.roots hc)
      (h.sep hx hy hxy) (h.sep hy hz hyz) (h.sep hz hx hzx)
      (h.sep ha hb hab) (h.sep hb hc hbc) (h.sep hc ha hca)
    · rw [←h.refl hx ha,←h.refl hy hb]
      exact h.sep (r hx ha) (r hy hb) hrxy
    · rw [←h.refl hy hb,←h.refl hz hc]
      exact h.sep (r hy hb) (r hz hc) hryz
    · rw [←h.refl hz hc,←h.refl hx ha]
      exact h.sep (r hz hc) (r hx ha) hrzx
    · exact h.raw_pow ht hu htu hx hy hz ha hb hc he
  · rw [List.count_eq_zero.mpr hw]
    exact ⟨0,rfl⟩

end

theorem line_three [DecidableEq ℂ] {n : ℕ} (ho : Odd n) (hcop : n.Coprime 3)
    {t x y z a b c : ℂ} (ht : t^n=1) (htu : t≠conj t)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1)
    (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hxy : x≠y) (hyz : y≠z) (hzx : z≠x)
    (hab : a≠b) (hbc : b≠c) (hca : c≠a)
    (hrxy : a^2/x≠b^2/y) (hryz : b^2/y≠c^2/z) (hrzx : c^2/z≠a^2/x)
    (he : let d := t + conj t
          det (line x (d*a/2)) (line y (d*b/2)) (line z (d*c/2))=0) (w : ℂ) :
    Even ([L x a b c,L y b c a,L z c a b,R x a b c,R y b c a,R z c a b].count w) := by
  obtain ⟨_,H⟩ := cyc_transport ho
  have hn : n≠0 := by obtain ⟨k,e⟩ := ho;omega
  have hu : (conj t)^n=1 := by rw [←map_pow,ht,map_one]
  exact H.mult_three ho hcop ht hu htu hx hy hz ha hb hc hxy hyz hzx hab hbc hca hrxy hryz hrzx
    (raw_of_line hn (by rw [map_add,starRingEnd_self_apply,add_comm]) hx hy hz ha hb hc he) w

variable {k : ℕ}
theorem polygon_three [DecidableEq ℂ] (hk : 0< k) (hcop : (2*k+1).Coprime 3)
    {i j l u v w : Fin (2*k+1)} (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (rij : ref k i u ≠ ref k j v) (ril : ref k i u ≠ ref k l w) (rjl : ref k j v ≠ ref k l w)
    (he : let n := 2*k+1
          det (line (vertex n i) (edgeMidpoint n u))
              (line (vertex n j) (edgeMidpoint n v))
              (line (vertex n l) (edgeMidpoint n w))=0)
    (s : ℂ) : Even ((sixRoots k i j l u v w).count s) := by
  have ho : Odd (2*k+1) := ⟨k,rfl⟩
  have h : 2*k+1≠0 := by omega
  simp only [midpoint_formula] at he
  exact line_three ho hcop (tau_unit k) (tau_distinct hk)
    (vertex_unit h i) (vertex_unit h j) (vertex_unit h l)
    (dir_unit k u) (dir_unit k v) (dir_unit k w)
    (vertex_sep hij) (vertex_sep hjl) (vertex_sep hil.symm)
    (dir_sep huv) (dir_sep hvw) (dir_sep huw.symm) rij rjl ril.symm he s

theorem polygon_three_arr (hk : 0< k) (hcop : (2*k+1).Coprime 3)
    {i j l u v w : Fin (2*k+1)} (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (hxi : u≠⟨k,by omega⟩+i) (hxj : v≠⟨k,by omega⟩+j) (hxl : w≠⟨k,by omega⟩+l)
    (rij : ref k i u ≠ ref k j v) (ril : ref k i u ≠ ref k l w) (rjl : ref k j v ≠ ref k l w)
    (he : let n := 2*k+1
          det (line (vertex n i) (edgeMidpoint n u))
              (line (vertex n j) (edgeMidpoint n v))
              (line (vertex n l) (edgeMidpoint n w))=0) :
    let x := vertex (2*k+1) i
    let y := vertex (2*k+1) j
    let z := vertex (2*k+1) l
    let a := dir k u
    let b := dir k v
    let c := dir k w
    FourArrangements (L x a b c) (L y b c a) (L z c a b) (R x a b c) (R y b c a) (R z c a b) := by
  classical
  have ho : Odd (2*k+1) := ⟨k,rfl⟩
  have h : 2*k+1≠0 := by omega
  exact four_arrangements (polygon_three hk hcop hij hil hjl huv huw hvw rij ril rjl he)
    (diag_ne ho (vertex_unit h i) (dir_unit k u) (dir_unit k v) (dir_unit k w)
      (mt (axis_iff i u).mpr hxi))
    (diag_ne ho (vertex_unit h j) (dir_unit k v) (dir_unit k w) (dir_unit k u)
      (mt (axis_iff j v).mpr hxj))
    (diag_ne ho (vertex_unit h l) (dir_unit k w) (dir_unit k u) (dir_unit k v)
      (mt (axis_iff l w).mpr hxl))

theorem separated_three {k : ℕ} (hk : 0< k) (hcop : (2*k+1).Coprime 3)
    {i j l u v w : Fin (2*k+1)} (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (hxi : u≠⟨k,by omega⟩+i) (hxj : v≠⟨k,by omega⟩+j) (hxl : w≠⟨k,by omega⟩+l)
    (rij : ref k i u ≠ ref k j v) (ril : ref k i u ≠ ref k l w) (rjl : ref k j v ≠ ref k l w) :
    let n := 2*k+1
    det (line (vertex n i) (edgeMidpoint n u))
        (line (vertex n j) (edgeMidpoint n v))
        (line (vertex n l) (edgeMidpoint n w))≠0 := by
  intro n he
  have h := polygon_three_arr hk hcop hij hil hjl huv huw hvw hxi hxj hxl rij ril rjl he
  have ho : Odd (2*k+1) := ⟨k,rfl⟩
  have hn : 2*k+1≠0 := by omega
  apply impossible_pair ho (by omega) (tau_prim k)
    (vertex_unit hn i) (vertex_unit hn j) (vertex_unit hn l)
    (dir_unit k u) (dir_unit k v) (dir_unit k w)
    (dir_sep huv) (dir_sep huw) (dir_sep hvw)
    (mt (axis_iff i u).mpr hxi) (mt (axis_iff j v).mpr hxj) (mt (axis_iff l w).mpr hxl) _ h
  simp only [n,midpoint_formula] at he
  rw [Mixed.T,inv_eq_of_mul_eq_one_left (tau_conj k)]
  exact raw_of_line hn (by rw [map_add,starRingEnd_self_apply,add_comm])
    (vertex_unit hn i) (vertex_unit hn j) (vertex_unit hn l)
    (dir_unit k u) (dir_unit k v) (dir_unit k w) he

open Young320.Reflected
theorem One.not_three {n : ℕ} (ho : Odd n) (hcop : n.Coprime 3) {t r y z a b c : ℂ}
    (ht : t^n=1) (htn : t≠conj t)
    (hx : r^n=1) (hy : y^n=1) (hz : z^n=1)
    (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ga : Good t (conj t) r a) (gb : Good t (conj t) y b) (gc : Good t (conj t) z c)
    (rb : b^2/y=r) (rc : c^2/z=r)
    (he : let d := t + conj t
          det (line r (d*a/2)) (line y (d*b/2)) (line z (d*c/2))=0) :
    False := by
  have hn : n≠0 := by obtain ⟨q,e⟩ := ho;omega
  have hu : (conj t)^n=1 := by rw [←map_pow,ht,map_one]
  have unit : t*conj t=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.norm_eq_one_of_pow_eq_one ht hn,
      one_pow,Complex.ofReal_one]
  have hd : t + conj t ≠0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h,ho.neg_pow,hu] at ht
    norm_num at ht
  have nz {w : ℂ} (hw : w^n=1) : w≠0 := by
    intro e;rw [e,zero_pow hn] at hw;exact zero_ne_one hw
  have dz := nz hx
  have div {w : ℂ} (hw : w^n=1) : (w/r)^n=1 := by rw [div_pow,hw,hx,div_one]
  have dne {s v : ℂ} (h : s≠v) : s/r≠v/r := fun e => h (by
    simpa only [div_mul_cancel₀ _ dz] using congrArg (fun z => z*r) e)
  obtain ⟨ey,bb,bt,bu⟩ := rotated (nz hy) dz rb gb
  obtain ⟨ez,cc,_,_⟩ := rotated (nz hz) dz rc gc
  have aa : a/r≠1 := fun e => ga.axis ((div_eq_one_iff_eq dz).mp e).symm
  have h := raw_of_line hn (d:=t+conj t) (by rw [map_add,starRingEnd_self_apply,add_comm])
    hx hy hz ha hb hc he
  rw [ey,ez] at h
  have hh := One.raw_factor r (b/r) (c/r) (a/r) (t+conj t)
  rw [mul_div_cancel₀ _ dz,mul_div_cancel₀ _ dz,mul_div_cancel₀ _ dz,h] at hh
  have z := One.Three.excluded ho hcop (div hb) (div hc) (div ha) ht hu unit htn bb cc aa
    (dne hbc) (dne hab) (dne hac) bt bu
  apply z
  exact (mul_eq_zero.mp hh.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (pow_ne_zero _ dz)) hd) (nz (div hb))) (nz (div hc))) (sub_ne_zero.mpr (dne hbc.symm)))

theorem no_three (hk : 0< k) (hcop : (2*k+1).Coprime 3) {i j l u v w : Fin (2*k+1)}
    (gi : Legal i u) (gj : Legal j v) (gl : Legal l w)
    (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (rij : ref k i u=ref k j v)
    (he : let n := 2*k+1
          det (line (vertex n i) (edgeMidpoint n u))
              (line (vertex n j) (edgeMidpoint n v))
              (line (vertex n l) (edgeMidpoint n w))=0) : False := by
  rcases polygon_reflected hk hij rij he with h | h
  · have ho : Odd (2*k+1) := ⟨k,rfl⟩
    have hn : 2*k+1≠0 := by omega
    simp only [midpoint_formula] at he
    exact One.not_three ho hcop (tau_unit k) (tau_distinct hk)
      (vertex_unit hn l) (vertex_unit hn i) (vertex_unit hn j)
      (dir_unit k w) (dir_unit k u) (dir_unit k v)
      (dir_sep huw.symm) (dir_sep hvw.symm) (dir_sep huv)
      gl.good gi.good gj.good h.symm (rij.symm.trans h.symm) ((det_rot _ _ _).trans he)
  · obtain ⟨m,_,hm,_⟩ :=
      all_reflected hk gi gj gl hij hil hjl huv huw hvw rij h.symm he
    have h3 := hcop
    exact Nat.prime_three.coprime_iff_not_dvd.mp h3.symm ⟨m,hm⟩

theorem coprime_three (hk : 0< k) (hcop : (2*k+1).Coprime 3) {i j l u v w : Fin (2*k+1)}
    (gi : Legal i u) (gj : Legal j v) (gl : Legal l w)
    (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (he : let n := 2*k+1
          det (line (vertex n i) (edgeMidpoint n u))
              (line (vertex n j) (edgeMidpoint n v))
              (line (vertex n l) (edgeMidpoint n w))=0) : False := by
  by_cases h1 : ref k i u=ref k j v
  · exact no_three hk hcop gi gj gl hij hil hjl huv huw hvw h1 he
  by_cases h2 : ref k l w=ref k i u
  · exact no_three hk hcop gl gi gj hil.symm hjl.symm hij huw.symm hvw.symm huv h2
      ((det_rot _ _ _).trans he)
  by_cases h3 : ref k j v=ref k l w
  · exact no_three hk hcop gj gl gi hjl hij.symm hil.symm hvw huv.symm huw.symm h3
      ((det_rot _ _ _).symm.trans he)
  exact separated_three hk hcop hij hil hjl huv huw hvw gi.2.2 gj.2.2 gl.2.2
    h1 (Ne.symm h2) h3 he

-- H1 of the proposed Young determinant reduction, without additional restrictions.
-- Statement from @treybeathard-jpg; same definitions vertex and edgeMidpoint as @prbuckley.
theorem H1 : ∀ k : ℕ, 0 < k → ¬ 3 ∣ (2*k+1) →
  let n := 2*k+1
  let C := {p : Fin n × Fin n // p.1.val ≠ p.2.val ∧ p.1.val ≠ (p.2.val+1)%n}
  let ax (c : C) : Prop := c.val.2 = ⟨k,by dsimp [n]; omega⟩ + c.val.1
  let row (c : C) : ℂ × ℂ × ℂ :=
    let p := vertex n c.val.1.val
    let q := edgeMidpoint n c.val.2.val
    (conj p-conj q,q-p,p*conj q-conj p*q)
  let det (u v w : ℂ × ℂ × ℂ) : ℂ :=
    u.1*(v.2.1*w.2.2-v.2.2*w.2.1) +
    u.2.1*(v.2.2*w.1-v.1*w.2.2) +
    u.2.2*(v.1*w.2.1-v.2.1*w.1)
  ∀ c e f : C, ¬ax c → ¬ax e → ¬ax f →
    c.val.1≠e.val.1 → c.val.1≠f.val.1 → e.val.1≠f.val.1 →
    c.val.2≠e.val.2 → c.val.2≠f.val.2 → e.val.2≠f.val.2 →
    det (row c) (row e) (row f) ≠ 0 := by
  intro k hk hnd n C ax row det c e f ac ae af ij il jl uv uw vw h
  have hcop := (Nat.prime_three.coprime_iff_not_dvd.mpr hnd).symm
  exact coprime_three hk hcop (i:=c.val.1) (j:=e.val.1) (l:=f.val.1)
    (u:=c.val.2) (v:=e.val.2) (w:=f.val.2)
    ⟨c.property.1,c.property.2,ac⟩ ⟨e.property.1,e.property.2,ae⟩
    ⟨f.property.1,f.property.2,af⟩ ij il jl uv uw vw h

end Young320

theorem OMA.solution : OMA.R_oeis_a320422_R1_H2_R1.H1 := Young320.H1
