import OMAReductions.R_oeis_a320422_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Odd polygon medians: classification when three divides the order

Thomas Young's problem, OEIS A320422. The polygon definitions are by
@prbuckley, the projective reduction by @i-qedaudit, and the determinant
split by @treybeathard-jpg.

Work in the cyclotomic ring and a residue field of characteristic two.
Split the three reflected endpoint patterns. The separated case is reduced
to vanishing sums with six trace arguments by Fourier slices, packing
and modular polynomial identities. At order 315 a finite search classifies
the admissible exponent multisets up to units and permutation. For the
last orientations use characteristic 631 and transport nonvanishing
back to the complex field. All numerical certificates are checked in Lean.
-/

-- MODULE: Wide
namespace Young320.Wide
open Finset

def ones (n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 36 n)) 1) 68719476735

def pack : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => 2^36 * pack n (fun i => f (i+1)) + f 0

def Fits (n : Nat) (f : Nat → Nat) := ∀ i< n, f i < 2^36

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

theorem pack_zero (n : Nat) : pack n (fun _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,ih,Nat.mul_zero,Nat.add_zero]

theorem ones_eq (n : Nat) : ones n = pack n (fun _ => 1) := by
  have e : 2^(36*n) = 68719476735 * pack n (fun _ => 1) + 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,Nat.pow_add,ih,pack]
      omega
  change ((1 <<< (36*n))-1)/68719476735=_
  rw [Nat.shiftLeft_eq,Nat.one_mul,e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem pack_const (n c : Nat) : c*ones n=pack n (fun _ => c) := by
  rw [ones_eq,pack_scale]
  exact pack_congr (fun _ _ => Nat.mul_one _)

theorem pack_bit {n : Nat} {f : Nat → Nat} (h : Fits n f) (i : Nat)
    {j : Nat} (hj : j<36) :
    (pack n f).testBit (i*36+j) = if i< n then (f i).testBit j else false := by
  induction n generalizing f i with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_two_pow_mul_add _ (h 0 (by omega))]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [if_neg (by omega),show i.succ*36+j-36=i*36+j by omega]
      have h' : Fits n (fun i => f (i+1)) := fun i hi => h (i+1) (by omega)
      rw [ih h']
      simp only [Nat.succ_lt_succ_iff]

theorem bits_ext {x y : Nat} (h : ∀ i j : Nat, j<36 →
    x.testBit (i*36+j)=y.testBit (i*36+j)) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro z
  have e := h (z/36) (z%36) (by omega)
  rwa [Nat.div_add_mod'] at e

theorem pack_inj {n : Nat} {f g : Nat → Nat} (hf : Fits n f) (hg : Fits n g)
    (e : pack n f=pack n g) {i : Nat} (hi : i< n) : f i=g i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<36
  · have e' := congrArg (fun x : Nat => x.testBit (i*36+j)) e
    simpa only [pack_bit hf i h, pack_bit hg i h,if_pos hi] using e'
  · have hh : (2:Nat)^36 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hf i hi) hh),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hg i hi) hh)]

theorem pack_shift {n k b : Nat} {f : Nat → Nat} (hf : Fits n f) (h : k+b ≤ 36) :
    ((pack n f >>> k) &&& ((2^b-1)*ones n)) =
      pack n (fun i => (f i >>> k)%2^b) := by
  have hb : (2:Nat)^b ≤ 2^36 := Nat.pow_le_pow_right (by decide) (by omega)
  have hb' := Nat.two_pow_pos b
  have h₁ : Fits n (fun _ => 2^b-1) := fun _ _ => by change 2^b-1<2^36; omega
  have h₂ : Fits n (fun i => (f i >>> k)%2^b) := fun _ _ =>
    Nat.lt_of_lt_of_le (Nat.mod_lt _ hb') hb
  rw [pack_const]
  apply bits_ext
  intro i j hj
  rw [Nat.testBit_and,Nat.testBit_shiftRight,pack_bit h₁ i hj,pack_bit h₂ i hj]
  by_cases hi : i< n
  · rw [if_pos hi,if_pos hi,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
    by_cases hj' : j< b
    · rw [show k+(i*36+j)=i*36+(k+j) by omega,pack_bit hf i (by omega),if_pos hi,
        Nat.testBit_shiftRight,decide_eq_true hj',Bool.true_and,Bool.and_true]
    · simp [hj']
  · simp [hi]

theorem pack_sum (n : ℕ) (f : ℕ → ℕ) :
    pack n f = ∑ i ∈ range n, f i*2^(36*i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,ih,Finset.sum_range_succ',Finset.mul_sum]
    apply congrArg₂ Nat.add
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.mul_succ,Nat.pow_add]
      rw [Nat.mul_comm (2^36),Nat.mul_assoc]
    · simp

theorem represent {x n : ℕ} (h : x < 2^(36*n)) :
    ∃ f : ℕ → ℕ, Fits n f ∧ pack n f=x := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => 0,fun _ h => by omega,?_⟩
    simp [pack] at h ⊢
    omega
  | succ n ih =>
    have hi : x / 2^36 < 2^(36*n) := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0<(2:ℕ)^36)]
      rwa [Nat.mul_succ,Nat.pow_add] at h
    obtain ⟨f,hf,he⟩ := ih hi
    let g : ℕ → ℕ := fun i => if i=0 then x%2^36 else f (i-1)
    refine ⟨g,?_,?_⟩
    · rintro (_|i) hi
      · simp only [g,if_true]; omega
      · simpa only [g, Nat.succ_ne_zero,if_false,Nat.succ_sub_one] using hf i (by omega)
    · rw [pack]
      simp only [g,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,if_true,he]
      omega

def Short (f : ℕ → ℕ) : Prop :=
  ∀ i < 6144, f i ≠ 0 → i<3072

theorem short_of_lt {f : ℕ → ℕ} (h : pack 6144 f < 2^(36*3072)) : Short f := by
  intro i hi hn
  by_contra! hb
  have h₁ : 2^(36*3072) ≤ 2^(36*i) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2^(36*i) ≤ f i * 2^(36*i) := Nat.le_mul_of_pos_left _ (by omega)
  rw [pack_sum] at h
  exact h.not_ge (h₁.trans (h₂.trans
    (Finset.single_le_sum (f:=fun j => f j*2^(36*j)) (fun j _ => Nat.zero_le _)
      (mem_range.mpr hi))))
def Small (f : ℕ → ℕ) : Prop := ∀ i < 6144, f i < 2048

theorem Small.fits {f : ℕ → ℕ} (h : Small f) : Fits 6144 f :=
  fun i hi => (h i hi).trans (by decide)

def conv (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range 6144, if i ≤ k then f i * g (k-i) else 0

theorem fits_conv {f g : ℕ → ℕ} (hf : Small f) (hg : Small g) :
    Fits 6144 (conv f g) := by
  intro k hk
  calc
    _ ≤ ∑ _i ∈ range 6144, (2048:ℕ) * 2048 := by
      refine Finset.sum_le_sum fun i hi => ?_
      split
      · exact Nat.mul_le_mul (hf i (mem_range.mp hi)).le (hg (k-i) (by omega)).le
      · omega
    _ < _ := by rw [sum_const,card_range]; decide

def val {R : Type} [Semiring R] (m : ℕ → R) (f : ℕ → ℕ) : R :=
  ∑ i ∈ range 6144, (f i:R) * m i

theorem conv_eq (f g : ℕ → ℕ) {k : ℕ} (hk : k < 6144) :
    conv f g k =
    ∑ i ∈ range 6144, ∑ j ∈ range 6144, if i+j=k then f i*g j else 0 := by
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_eq_single_of_mem (k-i) (mem_range.mpr (by omega))]
  · by_cases h : i≤ k
    · rw [if_pos h,if_pos (by omega)]
    · rw [if_neg h,if_neg (by omega)]
  · intro j _ hj
    rw [if_neg (by omega)]

theorem val_mul {R : Type} [Semiring R] (m : ℕ → R)
    {f g : ℕ → ℕ} (hf : Short f) (hg : Short g)
    (h : ∀ i j, i<3072 → j<3072 → m (i+j)=m i*m j) :
    val m f * val m g = val m (conv f g) := by
  unfold val
  calc
    _ = ∑ i ∈ range 6144, ∑ j ∈ range 6144, ∑ k ∈ range 6144,
        ((if i+j=k then f i*g j else 0 : ℕ):R) * m k := by
      rw [sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases a : f i=0
      · simp [a]
      by_cases b : g j=0
      · simp [b]
      have ai := hf i (mem_range.mp hi) a
      have aj := hg j (mem_range.mp hj) b
      rw [Finset.sum_eq_single_of_mem (i+j) (mem_range.mpr (by omega))]
      · rw [if_pos rfl,h _ _ ai aj,Nat.cast_mul,mul_assoc,mul_assoc,
          ← mul_assoc (m i), ← mul_assoc (g j:R), Nat.cast_comm (g j) (m i)]
      · intro k _ hk
        simp [Ne.symm hk]
    _ = _ := by
      symm
      apply Eq.trans (b:=∑ k ∈ range 6144, ∑ i ∈ range 6144, ∑ j ∈ range 6144,
        ((if i+j=k then f i*g j else 0 : ℕ):R) * m k)
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [conv_eq _ _ (mem_range.mp hk)]
        simp only [Nat.cast_sum,sum_mul]
      · rw [sum_comm]
        exact Finset.sum_congr rfl (fun i _ => sum_comm)

theorem pack_mul {f g : ℕ → ℕ} (hf : Short f) (hg : Short g) :
    pack 6144 f * pack 6144 g = pack 6144 (conv f g) := by
  have h := val_mul (fun i => (2:ℕ)^(36*i)) hf hg
    (by intro i j _ _; rw [Nat.mul_add,Nat.pow_add])
  have E (w : ℕ → ℕ) : pack 6144 w = val (fun i => (2:ℕ)^(36*i)) w := by
    exact (pack_sum 6144 w).trans (Finset.sum_congr rfl (fun i _ => by rw [Nat.cast_id]))
  exact (congrArg₂ Nat.mul (E f) (E g)).trans (h.trans (E _).symm)

end Young320.Wide

-- MODULE: WideWord
namespace Young320.Wide
open Finset
structure W where
  raw : ℕ
  ok : Bool
def red (x : ℕ) := Nat.land x (Nat.mul 2047 (ones 6144))
def clean (x : ℕ) := Nat.beq (Nat.shiftRight x 110592) 0
def enc (i : ℕ) := W.mk (Nat.shiftLeft 1 (Nat.mul 36 i)) (decide (i<6144))
def add (a b : W) : W := ⟨red (Nat.add a.raw b.raw),a.ok && b.ok⟩
def mul (a b : W) : W :=
  ⟨red (Nat.mul a.raw b.raw),a.ok && b.ok && clean a.raw && clean b.raw⟩
def scale (k : ℕ) (a : W) : W := ⟨red (Nat.mul k a.raw),a.ok && decide (k≤2048)⟩
def neg (a : W) : W := scale 2047 a
def sub (a b : W) : W := add a (neg b)
def witness (x : ℕ) : W := ⟨red x,Nat.beq (Nat.shiftRight x 221184) 0⟩
def cmp (a b : W) : Bool := a.ok && b.ok && Nat.beq a.raw b.raw
def drop (k : ℕ) (a : W) : W :=
  let w := witness (Nat.shiftRight a.raw k)
  ⟨w.raw,cmp (scale (Nat.shiftLeft 1 k) w) a⟩

variable {R : Type} [CommRing R] [Fact ((2048:R)=0)]

def Sem (z : R) (a : W) (x : R) : Prop :=
  a.ok=true → ∃ f : ℕ → ℕ, Small f ∧ a.raw=pack 6144 f ∧ val (fun i => z^i) f=x

variable {z : R} {a b : W} {x y : R}

theorem val_mod (m : ℕ → R) (f : ℕ → ℕ) :
    val m (fun i => f i%2048) = val m f := by
  apply Finset.sum_congr rfl
  intro i _
  have h : (f i % 2048 : ℕ) + 2048*(f i/2048) = f i := Nat.mod_add_div _ _
  have hh := congrArg (fun z : ℕ => (z:R)) h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    (Fact.out : (2048:R)=0),zero_mul,add_zero] at hh
  rw [hh]

theorem red_eq {f : ℕ → ℕ} (hf : Fits 6144 f) :
    red (pack 6144 f) = pack 6144 (fun i => f i%2048) := by
  change pack 6144 f &&& 2047*ones 6144 = _
  have h := pack_shift (k:=0) (b:=11) hf (by decide)
  simpa only [Nat.shiftRight_zero,show (2:ℕ)^11=2048 by decide,show (2048:ℕ)-1=2047 by decide] using h

theorem sem_red {f : ℕ → ℕ} (hf : Fits 6144 f)
    (he : a.raw=red (pack 6144 f)) (hv : val (fun i => z^i) f=x) :
    ∃ g : ℕ → ℕ, Small g ∧ a.raw=pack 6144 g ∧ val (fun i => z^i) g=x :=
  ⟨_,fun _ _ => Nat.mod_lt _ (by decide : 0<2048),he.trans (red_eq hf),
    (val_mod _ _).trans hv⟩

theorem Sem.plus (h : Sem z a x) (h' : Sem z b y) : Sem z (add a b) (x+y) := by
  intro hok
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨f,hf,he,hv⟩ := h ha
  obtain ⟨g,hg,he',hv'⟩ := h' hb
  refine sem_red (a:=add a b) (f:=fun i => f i+g i) ?_ ?_ ?_
  · intro i hi
    exact (Nat.add_lt_add (hf i hi) (hg i hi)).trans (by decide)
  · change red (a.raw+b.raw)=_
    rw [he,he',pack_add]
  · rw [←hv,←hv']
    simp only [val,Nat.cast_add,add_mul,Finset.sum_add_distrib]

theorem Sem.scale (h : Sem z a x) (k : ℕ) : Sem z (Wide.scale k a) ((k:R)*x) := by
  intro hok
  obtain ⟨ha,hk⟩ := Bool.and_eq_true_iff.mp hok
  have hk' : k≤2048 := of_decide_eq_true hk
  obtain ⟨f,hf,he,hv⟩ := h ha
  refine sem_red (a:=Wide.scale k a) (f:=fun i => k*f i) ?_ ?_ ?_
  · intro i hi
    exact (Nat.mul_le_mul hk' (hf i hi).le).trans_lt (by decide)
  · change red (k*a.raw)=_
    rw [he,pack_scale]
  · rw [←hv]
    simp only [val,Nat.cast_mul,Finset.mul_sum,mul_assoc]

theorem Sem.negative (h : Sem z a x) : Sem z (neg a) (-x) := by
  have t : (2047:R) = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    exact (by ring : (2047:R)+1=2048).trans Fact.out
  simpa only [neg,Nat.cast_ofNat,t,neg_one_mul] using h.scale 2047
theorem Sem.minus (h : Sem z a x) (h' : Sem z b y) : Sem z (sub a b) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.plus h'.negative

theorem shr_bound {x n : ℕ} (h : Nat.beq (Nat.shiftRight x n) 0=true) :
    x<2^n := by
  have hh : x >>> n=0 := Nat.eq_of_beq_eq_true h
  rw [Nat.shiftRight_eq_div_pow] at hh
  exact (Nat.div_eq_zero_iff.mp hh).resolve_left (Nat.two_pow_pos n).ne'

theorem Sem.times (h : Sem z a x) (h' : Sem z b y) : Sem z (mul a b) (x*y) := by
  intro hok
  simp only [mul,Bool.and_eq_true] at hok
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := hok
  obtain ⟨f,hf,he,hv⟩ := h ha
  obtain ⟨g,hg,he',hv'⟩ := h' hb
  have H := short_of_lt (f:=f) (he ▸ shr_bound hc)
  have G := short_of_lt (f:=g) (he' ▸ shr_bound hd)
  refine sem_red (a:=mul a b) (f:=conv f g) (fits_conv hf hg) ?_ ?_
  · change red (a.raw*b.raw)=_
    rw [he,he',pack_mul H G]
  · rw [←hv,←hv']
    exact (val_mul (fun i => z^i) H G (fun i j _ _ => pow_add z i j)).symm

omit [Fact ((2048:R)=0)] in
theorem sem_enc (z : R) (i : ℕ) : Sem z (enc i) (z^i) := by
  intro h
  have hi : i<6144 := of_decide_eq_true h
  refine ⟨fun j => if j=i then 1 else 0,?_,?_,?_⟩
  · intro j _
    change (if j=i then 1 else 0 : ℕ)<2048
    split <;> decide
  · rw [pack_sum,Finset.sum_eq_single_of_mem i (mem_range.mpr hi)]
    · change 1 <<< (36*i)=_
      rw [Nat.shiftLeft_eq,if_pos rfl]
    · intro j _ hj
      simp [hj]
  · unfold val
    rw [Finset.sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp
    · intro j _ hj
      simp [hj]

theorem sem_witness (z : R) (x : ℕ) : ∃ y : R, Sem z (witness x) y := by
  by_cases h : (witness x).ok=true
  · obtain ⟨f,hf,hp⟩ := represent (n:=6144) (shr_bound h)
    refine ⟨val (fun i => z^i) f,fun _ => ?_⟩
    exact sem_red (a:=witness x) hf (congrArg red hp.symm) rfl
  · exact ⟨0,fun h' => False.elim (h h')⟩

omit [Fact ((2048:R)=0)] in
theorem Sem.eq (h : Sem z a x) (h' : Sem z b y) (e : cmp a b=true) : x=y := by
  simp only [cmp,Bool.and_eq_true] at e
  obtain ⟨⟨ha,hb⟩,hc⟩ := e
  obtain ⟨f,hf,he,hv⟩ := h ha
  obtain ⟨g,hg,he',hv'⟩ := h' hb
  rw [←hv,←hv']
  apply Finset.sum_congr rfl
  intro i hi
  rw [pack_inj hf.fits hg.fits (he.symm.trans ((Nat.eq_of_beq_eq_true hc).trans he')) (mem_range.mp hi)]

theorem Sem.divided (h : Sem z a x) (k : ℕ) (ok : (drop k a).ok=true) :
    ∃ y : R, Sem z (drop k a) y ∧ (2:R)^k*y=x := by
  obtain ⟨y,hy⟩ := sem_witness z (a.raw >>> k)
  have H := (hy.scale (1 <<< k)).eq h ok
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.cast_pow,Nat.cast_ofNat] at H
  refine ⟨y,?_,H⟩
  exact fun _ => hy (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).1

end Young320.Wide

-- MODULE: WideE
namespace Young320.Wide
structure E where
  p : W
  q : W
namespace E
def zero : W := ⟨0,true⟩
def plus (a b : E) : E := ⟨add a.p b.p,add a.q b.q⟩
def minus (a b : E) : E := ⟨sub a.p b.p,sub a.q b.q⟩
def times (a b : E) : E :=
  let v := mul a.q b.q
  ⟨sub (mul a.p b.p) v,sub (add (mul a.p b.q) (mul a.q b.p)) v⟩
def sc (k : ℕ) (a : E) : E := ⟨scale k a.p,scale k a.q⟩
def test (a : E) : Bool := cmp a.p zero && cmp a.q zero
def norm (a : E) : W := add (mul a.p (sub a.p a.q)) (mul a.q a.q)
def normDrop (k : ℕ) (a : E) : W := norm ⟨drop k a.p,drop k a.q⟩

variable {R : Type} [CommRing R]
def At (z r : R) (a : E) (x : R) : Prop :=
  ∃ p q : R, Sem z a.p p ∧ Sem z a.q q ∧ p+r*q=x
variable {z r t x y : R} {a b : E}

theorem sem_zero (z : R) : Sem z zero 0 := by
  intro _
  refine ⟨fun _ => 0,fun _ _ => by change 0<2048;decide, (pack_zero _).symm,?_⟩
  simp [val]

theorem At.is_zero (h : At z r a x) (ho : a.test=true) : x=0 := by
  obtain ⟨p,q,hp,hq,e⟩ := h
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp ho
  rw [←e,hp.eq (sem_zero z) h1,hq.eq (sem_zero z) h2,mul_zero,zero_add]

variable [Fact ((2048:R)=0)]
theorem At.plus (h : At z r a x) (h' : At z r b y) : At z r (a.plus b) (x+y) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  obtain ⟨s,t,hs,ht,rfl⟩ := h'
  exact ⟨p+s,q+t,hp.plus hs,hq.plus ht,by ring⟩
theorem At.minus (h : At z r a x) (h' : At z r b y) : At z r (a.minus b) (x-y) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  obtain ⟨s,t,hs,ht,rfl⟩ := h'
  exact ⟨p-s,q-t,hp.minus hs,hq.minus ht,by ring⟩
theorem At.sc (h : At z r a x) (k : ℕ) : At z r (a.sc k) (k*x) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  exact ⟨k*p,k*q,hp.scale k,hq.scale k,by ring⟩
theorem At.twice (h : At z r a x) : At z r (a.sc 2) (2*x) := by
  simpa only [Nat.cast_ofNat] using h.sc 2
theorem At.four (h : At z r a x) : At z r (a.sc 4) (4*x) := by
  simpa only [Nat.cast_ofNat] using h.sc 4
theorem At.times (h : At z r a x) (h' : At z r b y) (hr : r^2+r+1=0) :
    At z r (a.times b) (x*y) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  obtain ⟨s,t,hs,ht,rfl⟩ := h'
  refine ⟨p*s-q*t,p*t+q*s-q*t,(hp.times hs).minus (hq.times ht),
    ((hp.times ht).plus (hq.times hs)).minus (hq.times ht),?_⟩
  calc
    _ = (p+r*q)*(s+r*t)-(r^2+r+1)*(q*t) := by ring
    _ = _ := by rw [hr,zero_mul,sub_zero]
theorem At.norm (h : At z r a x) (hr : r^2+r+1=0) :
    ∃ w : R, Sem z a.norm (x*w) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  refine ⟨p-q-r*q,?_⟩
  have he : (p+r*q)*(p-q-r*q) = p*(p-q)+q*q := by
    calc
      _ = p*(p-q)+q*q-(r^2+r+1)*q^2 := by ring
      _ = _ := by rw [hr,zero_mul,sub_zero]
  rw [he]
  exact (hp.times (hp.minus hq)).plus (hq.times hq)

theorem At.dropNorm (h : At z r a x) (hr : r^2+r+1=0)
    (hx : t*x=0) {k : ℕ} (hk : k=4 ∨ k=8) (ho : (a.normDrop k).ok=true) :
    ∃ w : R, Sem z (a.normDrop k) w ∧ t*256*w=0 := by
  simp only [normDrop,E.norm,add,mul,sub,neg,scale,Bool.and_eq_true] at ho
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  obtain ⟨p',hp',ep⟩ := hp.divided k (by exact ho.1.1.1.1)
  obtain ⟨q',hq',eq⟩ := hq.divided k (by exact ho.2.1.1.1)
  have he : At z r ⟨drop k a.p,drop k a.q⟩ (p'+r*q') := ⟨p',q',hp',hq',rfl⟩
  obtain ⟨g,hg⟩ := he.norm hr
  refine ⟨_,hg,?_⟩
  rw [←ep,←eq] at hx
  rcases hk with rfl|rfl
  · calc
      _ = t*(2^4*p'+r*(2^4*q'))*(16*g) := by ring
      _ = 0 := by rw [hx,zero_mul]
  · calc
      _ = t*(2^8*p'+r*(2^8*q'))*g := by ring
      _ = 0 := by rw [hx,zero_mul]
end E
end Young320.Wide

-- MODULE: WideResult
namespace Young320.Wide
structure Form where
  A : E
  B : E
  C : E
namespace Form
def two (p : Form) := ((p.A.sc 4).plus (p.B.sc 2)).plus p.C
def lin (b c f g : E) : W :=
  E.normDrop 4 (((b.times b).times (g.minus (f.sc 2))).plus ((c.times c).times f))
def quad (p q : Form) : W :=
  let e := q.A
  let f := q.B.minus (q.A.sc 4)
  let g := (q.C.minus (q.B.sc 2)).plus (q.A.sc 4)
  let u := p.A.times p.A
  let v := ((p.A.times p.C).sc 2).minus (p.B.times p.B)
  let w := p.C.times p.C
  let a := (u.times g).minus (w.times e)
  let b := (u.times f).minus (v.times e)
  let c := (v.times g).minus (w.times f)
  E.normDrop 8 ((a.times a).minus (b.times c))
def solve (p q : Form) : W :=
  if p.A.test && q.A.test then lin p.B p.C q.B q.C
  else if p.two.test && q.two.test then
    lin p.A (p.B.plus (p.A.sc 2)) q.A (q.B.plus (q.A.sc 2))
  else quad p q

variable {R : Type} [CommRing R]
def Holds (z r d : R) (p : Form) : Prop :=
  ∃ a b c : R, E.At z r p.A a ∧ E.At z r p.B b ∧ E.At z r p.C c ∧ a*d^2+b*d+c=0

theorem small_quad {u v w e f g x : R}
    (hu : u*x^2+v*x+w=0) (he : e*x^2+f*x+g=0) :
    (u*g-w*e)*(u*g-w*e)-(u*f-v*e)*(v*g-w*f)=0 := by
  calc
    _ = ((u*g-w*e)-(u*f-v*e)*x) *
          (u*(e*x^2+f*x+g)-e*(u*x^2+v*x+w)) -
        (u*f-v*e)*(v*(e*x^2+f*x+g)-f*(u*x^2+v*x+w)) := by ring
    _ = 0 := by rw [hu,he]; ring

theorem solve_two {a b c d t : R} (h : a*d^2+b*d+c=0) (h2 : 4*a+2*b+c=0)
    (ht : d-2∣t) : t*(a*d+(b+2*a))=0 := by
  obtain ⟨k,rfl⟩ := ht
  calc
    _ = k*((a*d^2+b*d+c)-(4*a+2*b+c)) := by ring
    _ = 0 := by rw [h,h2]; ring

variable [Fact ((2048:R)=0)]
variable {z r d t b c f g : R} {B C F G : E}

theorem lin_ok (hr : r^2+r+1=0) (hb : E.At z r B b) (hc : E.At z r C c)
    (hf : E.At z r F f) (hg : E.At z r G g)
    (h : t*(b*d+c)=0) (h' : t*(f*(d^2-2)+g)=0) (ok : (lin B C F G).ok=true) :
    ∃ w : R, Sem z (lin B C F G) w ∧ t*256*w=0 := by
  have H := ((hb.times hb hr).times (hg.minus hf.twice) hr).plus ((hc.times hc hr).times hf hr)
  refine H.dropNorm hr ?_ (.inl rfl) ok
  calc
    _ = (b*b)*(t*(f*(d^2-2)+g)) - (b*d-c)*f*(t*(b*d+c)) := by ring
    _ = 0 := by rw [h,h'];ring

theorem solve_ok {p q : Form} (hr : r^2+r+1=0)
    (hp : p.Holds z r d) (hq : q.Holds z r (d^2-2))
    (ht : d-2∣t) (ht' : (d^2-2)-2∣t) (ok : (solve p q).ok=true) :
    ∃ w : R, Sem z (solve p q) w ∧ t*256*w=0 := by
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := hp
  obtain ⟨e,f,g,he,hf,hg,h'⟩ := hq
  unfold solve at ok ⊢
  by_cases hA : (p.A.test && q.A.test)=true
  · rw [if_pos hA] at ok ⊢
    obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp hA
    rw [ha.is_zero hp,zero_mul,zero_add] at h
    rw [he.is_zero hq,zero_mul,zero_add] at h'
    exact lin_ok (d:=d) (t:=t) hr hb hc hf hg (by rw [h,mul_zero]) (by rw [h',mul_zero]) ok
  rw [if_neg hA] at ok ⊢
  by_cases hA : (p.two.test && q.two.test)=true
  · rw [if_pos hA] at ok ⊢
    obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp hA
    have H := ((ha.four.plus hb.twice).plus hc).is_zero hp
    have H' := ((he.four.plus hf.twice).plus hg).is_zero hq
    exact lin_ok (d:=d) (t:=t) hr ha (hb.plus ha.twice) he (hf.plus he.twice)
      (solve_two h H ht) (solve_two h' H' ht') ok
  · rw [if_neg hA] at ok ⊢
    have F := hf.minus he.four
    have G := (hg.minus hf.twice).plus he.four
    have U := ha.times ha hr
    have V := (ha.times hc hr).twice.minus (hb.times hb hr)
    have Z := hc.times hc hr
    have A := (U.times G hr).minus (Z.times he hr)
    have B := (U.times F hr).minus (V.times he hr)
    have C := (V.times G hr).minus (Z.times F hr)
    refine ((A.times A hr).minus (B.times C hr)).dropNorm hr ?_ (.inr rfl) ok
    apply mul_eq_zero_of_right
    apply small_quad (x:=d^2)
    · calc
        _ = (a*d^2+b*d+c)*(a*d^2-b*d+c) := by ring
        _ = 0 := by rw [h,zero_mul]
    · calc
        _ = e*(d^2-2)^2+f*(d^2-2)+g := by ring
        _ = 0 := h'

end Form
end Young320.Wide

-- MODULE: WideCheck
namespace Young320.Wide
def delta (a b : W) : W := drop 1 (sub b (mul a a))
variable {R : Type} [CommRing R] [Fact ((2048:R)=0)]
def Null (z t : R) (a : W) : Prop := a.ok=true → ∃ x : R, Sem z a x ∧ t*x=0
variable {z t : R} {a b c : W}
theorem delta_ok (h : Null z t a) (g : Null z t b) : Null z (t*2) (delta a b) := by
  intro ok
  have hp : (sub b (mul a a)).ok=true := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).2
  simp only [sub,add,mul,neg,scale,Bool.and_eq_true] at hp
  obtain ⟨x,hx,ex⟩ := h hp.2.1.1.1.1
  obtain ⟨y,hy,ey⟩ := g hp.1
  obtain ⟨u,hu,eu⟩ := (hy.minus (hx.times hx)).divided 1 ok
  rw [pow_one] at eu
  refine ⟨u,hu,?_⟩
  rw [mul_assoc,eu,mul_sub,ey,←mul_assoc,ex,zero_mul,sub_zero]

theorem Null.weight (h : Null z t a) (a' : ℕ) : Null z t (mul a (witness a')) := by
  intro ok
  obtain ⟨x,hx,ex⟩ := h (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1
  obtain ⟨y,hy⟩ := sem_witness z a'
  exact ⟨_,hx.times hy,by rw [←mul_assoc,ex,zero_mul]⟩

theorem Null.sum (h : Null z t a) (g : Null z t b) : Null z t (add a b) := by
  intro ok
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨x,hx,ex⟩ := h ha
  obtain ⟨y,hy,ey⟩ := g hb
  exact ⟨_,hx.plus hy,by rw [mul_add,ex,ey,add_zero]⟩

omit [Fact ((2048:R)=0)] in
theorem Null.up (h : Null z t a) : Null z (t*2) a := by
  intro ok
  obtain ⟨x,hx,ex⟩ := h ok
  exact ⟨_,hx,by rw [mul_right_comm,ex,zero_mul]⟩

def target : W :=
  mul (mul (enc 384) (add (enc 768) (enc 0)))
    (mul (add (enc 72) (enc 0)) (add (enc 60) (enc 0)))
def targetAt (z : R) := z^384*(z^768+1)*((z^72+1)*(z^60+1))
theorem target_ok (z : R) : Sem z target (targetAt z) := by
  have e : Sem z (enc 0) 1 := by simpa only [pow_zero] using sem_enc z 0
  exact ((sem_enc z 384).times ((sem_enc z 768).plus e)).times
    (((sem_enc z 72).plus e).times ((sem_enc z 60).plus e))

structure Cert where
  i : ℕ
  j : ℕ
  k : ℕ

def weigh (q : Cert) (a b c : W) : W :=
  let x := delta a b
  add (add (mul a (witness q.i)) (mul x (witness q.j)))
      (mul (delta x (delta b c)) (witness q.k))

def test (q : Cert) (a b c : W) : Bool :=
  cmp (scale 1024 (weigh q a b c)) (scale 1024 target)

theorem test_ok (q : Cert) (h : Null z (t*256) a)
    (g : Null z (t*256) b) (k : Null z (t*256) c)
    (ok : test q a b c=true) : t*1024*targetAt z=0 := by
  have hab := delta_ok h g
  have habc := delta_ok hab (delta_ok g k)
  have hw : Null z (t*256*2*2) (weigh q a b c) :=
    ((h.up.up.weight q.i).sum (hab.up.weight q.j)).sum (habc.weight q.k)
  obtain ⟨x,hx,ex⟩ := hw (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).1
  have he := (hx.scale 1024).eq ((target_ok z).scale 1024) ok
  rw [Nat.cast_ofNat] at he
  rw [mul_assoc,←he,←mul_assoc,show t*(1024:R)=t*256*2*2 by ring,ex]

def Check (q : Cert) (p₀ p₁ p₂ p₃ : Form) : Bool :=
  test q (p₀.solve p₁) (p₁.solve p₂) (p₂.solve p₃)
def nxt (d : R) := d^2-2
def common (d : R) := (d-2)*(nxt d-2)*(nxt (nxt d)-2)*(nxt (nxt (nxt d))-2)

theorem check_ok {q : Cert} {p₀ p₁ p₂ p₃ : Form} {r d : R} (hr : r^2+r+1=0)
    (h₀ : p₀.Holds z r d) (h₁ : p₁.Holds z r (nxt d))
    (h₂ : p₂.Holds z r (nxt (nxt d))) (h₃ : p₃.Holds z r (nxt (nxt (nxt d))))
    (ok : Check q p₀ p₁ p₂ p₃=true) : common d * 1024 * targetAt z=0 := by
  have e₀ : d-2 ∣ common d := ⟨_, show common d = (d-2)*
      ((nxt d-2)*(nxt (nxt d)-2)*(nxt (nxt (nxt d))-2)) by unfold common;ring⟩
  have e₁ : nxt d-2 ∣ common d := ⟨_, show common d = (nxt d-2)*
      ((d-2)*(nxt (nxt d)-2)*(nxt (nxt (nxt d))-2)) by unfold common;ring⟩
  have e₂ : nxt (nxt d)-2 ∣ common d := ⟨_, show common d = (nxt (nxt d)-2)*
      ((d-2)*(nxt d-2)*(nxt (nxt (nxt d))-2)) by unfold common;ring⟩
  have e₃ : nxt (nxt (nxt d))-2 ∣ common d := ⟨_, show common d = (nxt (nxt (nxt d))-2)*
      ((d-2)*(nxt d-2)*(nxt (nxt d)-2)) by unfold common;ring⟩
  exact test_ok q (Form.solve_ok hr h₀ h₁ e₀ e₁) (Form.solve_ok hr h₁ h₂ e₁ e₂)
    (Form.solve_ok hr h₂ h₃ e₂ e₃) ok
end Young320.Wide

-- MODULE: WideForm
namespace Young320.Wide

structure Dual (T : Type) where
  x : T
  y : T
deriving DecidableEq
def Dual.flip {T : Type} (a : Dual T) : Dual T := ⟨a.y,a.x⟩
def Dual.map {T U : Type} (f : T → U) (a : Dual T) : Dual U := ⟨f a.x,f a.y⟩
def Dual.prod {R : Type} [Mul R] (a b : Dual R) : Dual R := ⟨a.x*b.x,a.y*b.y⟩
def Dual.sk {R : Type} [Sub R] (a : Dual R) := a.x-a.y

structure M where
  e : ℕ
  f : ℕ
deriving DecidableEq
instance : Mul M := ⟨fun a b => ⟨Nat.add a.e b.e,Nat.add a.f b.f⟩⟩

def M.run (a : M) (k : ℕ) : E :=
  let w := enc (Nat.mul a.e k)
  let r := Nat.mod (Nat.mul a.f k) 3
  if Nat.beq r 0 then ⟨w,E.zero⟩
  else if Nat.beq r 1 then ⟨E.zero,w⟩
  else ⟨neg w,neg w⟩
def skew (x : Dual M) (k : ℕ) : E := (x.x.run k).minus (x.y.run k)
def shiftE (x : E) (k n : ℕ) : E := x.times (M.run ⟨n,0⟩ k)
def contribution (k : ℕ) (u v w y : Dual M) : Form :=
  let a := skew u k
  ⟨shiftE (a.times (skew v k)) k 12,
   (shiftE (a.times ((skew (v.prod w) k).plus (skew (v.prod y.flip) k))) k 6).sc 2,
   (a.times (skew ((v.prod w).prod y.flip) k)).sc 4⟩
def combine (p q s : Form) : Form :=
  ⟨(p.A.plus q.A).plus s.A,((E.mk E.zero E.zero).minus ((p.B.plus q.B).plus s.B)),
   (p.C.plus q.C).plus s.C⟩
def total (k : ℕ) (a b c x y z : Dual M) : Form :=
  let u := a.prod x.flip
  let v := b.prod y.flip
  let w := c.prod z.flip
  combine (contribution k u (a.prod x) v w) (contribution k v (b.prod y) w u)
    (contribution k w (c.prod z) u v)

variable {R : Type} [CommRing R]

def A (u v : Dual R) := u.sk*v.sk
def B (u v w y : Dual R) := 2*(u.sk*((v.prod w).sk+(v.prod y.flip).sk))
def C (u v w y : Dual R) := 4*(u.sk*((v.prod w).prod y.flip).sk)
def piece (d : R) (u v w y : Dual R) :=
  A u v*d^2-B u v w y*d+C u v w y
def eqn (d : R) (a b c x y z : Dual R) :=
  let u := a.prod x.flip
  let v := b.prod y.flip
  let w := c.prod z.flip
  piece d u (a.prod x) v w+piece d v (b.prod y) w u+piece d w (c.prod z) u v

def M.val (a : M) (s r : R) (k : ℕ) := (s^k)^a.e*(r^k)^a.f
def Rel (s r : R) (k n : ℕ) (a : Dual M) (x : Dual R) : Prop :=
  a.x.val s r k=(s^k)^n*x.x ∧ a.y.val s r k=(s^k)^n*x.y

variable {s r d : R} {k n m : ℕ} {a b : Dual M} {x y : Dual R}

theorem M.val_mul (u v : M) (s r : R) (k : ℕ) :
    (u*v).val s r k=u.val s r k*v.val s r k := by
  change (s^k)^(u.e+v.e)*(r^k)^(u.f+v.f)=_
  rw [pow_add,pow_add];unfold M.val;ring

theorem Rel.prod (h : Rel s r k n a x) (g : Rel s r k m b y) :
    Rel s r k (n+m) (a.prod b) (x.prod y) := by
  constructor
  · change (a.x*b.x).val s r k=(s^k)^(n+m)*(x.x*y.x)
    rw [M.val_mul,h.1,g.1,pow_add];ring
  · change (a.y*b.y).val s r k=(s^k)^(n+m)*(x.y*y.y)
    rw [M.val_mul,h.2,g.2,pow_add];ring

theorem Rel.flip (h : Rel s r k n a x) : Rel s r k n a.flip x.flip := h.symm

variable [Fact ((2048:R)=0)]
theorem M.run_ok (u : M) (s : R) (k : ℕ) (hr : r^2+r+1=0) :
    E.At s r (u.run k) (u.val s r k) := by
  have h3 : r^3=1 := by
    calc
      _ = (r-1)*(r^2+r+1)+1 := by ring
      _ = 1 := by rw [hr,mul_zero,zero_add]
  have hpow : (r^k)^u.f=r^(u.f*k%3) := by
    rw [←pow_mul,Nat.mul_comm k]
    have H := congrArg (fun n => r^n) (Nat.mod_add_div (u.f*k) 3)
    rw [pow_add,pow_mul,h3,one_pow,mul_one] at H
    exact H.symm
  unfold M.run M.val
  rw [hpow,←pow_mul,Nat.mul_comm k]
  have hv := sem_enc s (u.e*k)
  dsimp only
  change E.At s r
    (if Nat.beq (u.f*k%3) 0 then ⟨enc (u.e*k),E.zero⟩
      else if Nat.beq (u.f*k%3) 1 then ⟨E.zero,enc (u.e*k)⟩
      else ⟨neg (enc (u.e*k)),neg (enc (u.e*k))⟩) _
  by_cases h : u.f*k%3=0
  · rw [h,if_pos (by decide),pow_zero,mul_one]
    exact ⟨_,_,hv,E.sem_zero s,by ring⟩
  rw [if_neg (fun e => h (Nat.eq_of_beq_eq_true e))]
  by_cases h' : u.f*k%3=1
  · rw [h',if_pos (by decide),pow_one]
    exact ⟨_,_,E.sem_zero s,hv,by ring⟩
  rw [if_neg (fun e => h' (Nat.eq_of_beq_eq_true e)),show u.f*k%3=2 by omega]
  refine ⟨_,_,hv.negative,hv.negative,?_⟩
  calc
    _ = s^(u.e*k)*r^2-s^(u.e*k)*(r^2+r+1) := by ring
    _ = _ := by rw [hr,mul_zero,sub_zero]

theorem Rel.skew (h : Rel s r k n a x) (hr : r^2+r+1=0) :
    E.At s r (Wide.skew a k) ((s^k)^n*x.sk) := by
  have H := (M.run_ok a.x s k hr).minus (M.run_ok a.y s k hr)
  rw [h.1,h.2,←mul_sub] at H
  exact H

theorem E.At.shift {a : E} {x : R} (h : E.At s r a x) (k n : ℕ) (hr : r^2+r+1=0) :
    E.At s r (shiftE a k n) (x*(s^k)^n) := by
  have H := h.times (M.run_ok ⟨n,0⟩ s k hr) hr
  simp only [M.val,pow_zero,mul_one] at H
  exact H

theorem contribution_ok (hr : r^2+r+1=0) {u v w l : Dual M} {U V W L : Dual R}
    (hu : Rel s r k 6 u U) (hv : Rel s r k 6 v V)
    (hw : Rel s r k 6 w W) (hl : Rel s r k 6 l L) :
    E.At s r (contribution k u v w l).A ((s^k)^24*A U V) ∧
    E.At s r (contribution k u v w l).B ((s^k)^24*B U V W L) ∧
    E.At s r (contribution k u v w l).C ((s^k)^24*C U V W L) := by
  have X := hu.skew hr
  have V₁ := (hv.prod hw).skew hr
  have V₂ := (hv.prod hl.flip).skew hr
  constructor
  · convert (X.times (hv.skew hr) hr).shift k 12 hr using 1
    · rfl
    unfold A;ring
  constructor
  · convert ((X.times (V₁.plus V₂) hr).shift k 6 hr).twice using 1
    · rfl
    unfold B;ring
  · convert (X.times (((hv.prod hw).prod hl.flip).skew hr) hr).four using 1
    · rfl
    unfold C;ring

theorem total_ok (hr : r^2+r+1=0) {c x y z : Dual M} {p q u v w l : Dual R}
    (ha : Rel s r k 3 a p) (hb : Rel s r k 3 b q) (hc : Rel s r k 3 c u)
    (hx : Rel s r k 3 x v) (hy : Rel s r k 3 y w) (hz : Rel s r k 3 z l)
    (he : eqn d p q u v w l=0) : Form.Holds s r d (total k a b c x y z) := by
  have H := ha.prod hx.flip
  have I := hb.prod hy.flip
  have J := hc.prod hz.flip
  obtain ⟨A₀,B₀,C₀⟩ := contribution_ok hr H (ha.prod hx) I J
  obtain ⟨A₁,B₁,C₁⟩ := contribution_ok hr I (hb.prod hy) J H
  obtain ⟨A₂,B₂,C₂⟩ := contribution_ok hr J (hc.prod hz) H I
  have Z : E.At s r ⟨E.zero,E.zero⟩ 0 := ⟨0,0,E.sem_zero s,E.sem_zero s,by ring⟩
  refine ⟨_,_,_,(A₀.plus A₁).plus A₂,Z.minus ((B₀.plus B₁).plus B₂),(C₀.plus C₁).plus C₂,?_⟩
  calc
    _ = (s^k)^24 * eqn d p q u v w l := by unfold eqn piece;dsimp only;ring
    _ = 0 := by rw [he,mul_zero]
end Young320.Wide

-- MODULE: NarrowTable
namespace Young320.Wide

def allBits (n : ℕ) := Nat.sub (Nat.shiftLeft 1 n) 1
def pad (n x : ℕ) : ℕ :=
  let m := Nat.mul (Nat.div (allBits 147456) (allBits (Nat.mul 36 n))) (allBits n)
  Nat.land (Nat.lor x (Nat.shiftLeft x (Nat.mul 35 n))) m
def expand (x : ℕ) : ℕ :=
  pad 1 (pad 2 (pad 4 (pad 8 (pad 16 (pad 32 (pad 64
    (pad 128 (pad 256 (pad 512 (pad 1024 (pad 2048 x)))))))))))
def hints (k : ℕ) : Cert :=
  if decide (k<469552) then
    (if decide (k<155908) then
    (if decide (k<63121) then
    (if decide (k<27556) then
    (if decide (k<21284) then
    (if decide (k<4245) then
    (⟨0x0,0xeeb9f8e1770c06ddfb,0x0⟩) else
    (if decide (k<15904) then
    (⟨0x0,0x8918b5abcd18e7ce4a34800,0x0⟩) else
    (⟨0x0,0x40504,0x0⟩))) else
    (if decide (k<26789) then
    (⟨0x0,0x23b61327c5b0cf952aa7d827b5,0x0⟩) else
    (if decide (k<26955) then
    (⟨0x0,0x40001144005140044451515114440,0x0⟩) else
    (⟨0x0,0x41541111544054454555010044,0x0⟩)))) else
    (if decide (k<41533) then
    (if decide (k<29600) then
    (⟨0x0,0x6e2a82c0de8c14ae83bb2a5fc93684a86ad4fc6,0x0⟩) else
    (if decide (k<34309) then
    (⟨0x0,0xb56e637fc9e97b2,0x15500⟩) else
    (⟨0x0,0x514441000144,0x0⟩))) else
    (if decide (k<60381) then
    (if decide (k<51958) then
    (⟨0x0,0x0,0x0⟩) else
    (⟨0x0,0x4145514501541515541055545150051055,0x11111⟩)) else
    (if decide (k<60672) then
    (⟨0x0,0x4814e521baccf834f1,0x0⟩) else
    (⟨0x0,0x0,0x0⟩))))) else
    (if decide (k<130102) then
    (if decide (k<85996) then
    (if decide (k<72555) then
    (⟨0x0,0x0,0x0⟩) else
    (if decide (k<85580) then
    (⟨0x0,0x5100144114541500155554,0x0⟩) else
    (⟨0x0,0x235d8479de42ee780fa316ef37286,0x0⟩))) else
    (if decide (k<118165) then
    (if decide (k<91823) then
    (⟨0x0,0x445544144504,0x0⟩) else
    (⟨0x0,0xf3375a68214a75c158,0x0⟩)) else
    (if decide (k<118651) then
    (⟨0x0,0xe174b9b873c4,0x0⟩) else
    (⟨0x0,0x10551544151144000451150455154100,0x0⟩)))) else
    (if decide (k<149054) then
    (if decide (k<137046) then
    (⟨0x0,0x51004004551504554544010041,0x0⟩) else
    (if decide (k<145607) then
    (⟨0x0,0x15505415440105451511011500415140010545,0x0⟩) else
    (⟨0x0,0x0,0x0⟩))) else
    (if decide (k<151608) then
    (if decide (k<150940) then
    (⟨0x0,0x39b38bdc7967bd22a0,0x0⟩) else
    (⟨0x0,0x4538debff34caa,0x0⟩)) else
    (if decide (k<152004) then
    (⟨0x0,0x1093ffd,0x0⟩) else
    (⟨0x0,0x7a48f5da020c,0x0⟩)))))) else
    (if decide (k<299341) then
    (if decide (k<241561) then
    (if decide (k<168116) then
    (if decide (k<158669) then
    (⟨0x0,0x0,0x0⟩) else
    (if decide (k<162581) then
    (⟨0x0,0x43774be64d6847d34,0x0⟩) else
    (⟨0x0,0x2f6809871da91269a4fc234,0x0⟩))) else
    (if decide (k<175110) then
    (⟨0x0,0xfed68005a51a8f66d2973f17,0x0⟩) else
    (if decide (k<235252) then
    (⟨0x0,0x0,0x0⟩) else
    (⟨0x0,0x15444450540045444555140,0x0⟩)))) else
    (if decide (k<265004) then
    (if decide (k<243250) then
    (⟨0x0,0x2c39913d8230efa149bfc88953d8afbb60949448b9d6dd8,0x0⟩) else
    (if decide (k<250167) then
    (⟨0x0,0x1101104510155445550114411011000,0x0⟩) else
    (⟨0x0,0xbfc55efe79876a,0x0⟩))) else
    (if decide (k<282207) then
    (if decide (k<267395) then
    (⟨0x0,0x0,0x0⟩) else
    (⟨0x0,0x5ea4728732ec,0x0⟩)) else
    (if decide (k<290150) then
    (⟨0x0,0x114440050501105040,0x0⟩) else
    (⟨0x0,0x29ca87440540b2304210c8b64fdc87,0x14151041⟩))))) else
    (if decide (k<382773) then
    (if decide (k<321683) then
    (if decide (k<305111) then
    (⟨0x0,0x4554045055000041,0x0⟩) else
    (if decide (k<312116) then
    (⟨0x0,0x0,0x0⟩) else
    (⟨0x0,0x0,0x0⟩))) else
    (if decide (k<363662) then
    (if decide (k<325911) then
    (⟨0x0,0x25f0048e,0x0⟩) else
    (⟨0x0,0x1501101105410101445010105411011015,0x0⟩)) else
    (if decide (k<374429) then
    (⟨0x0,0x0,0x0⟩) else
    (⟨0x0,0x0,0x0⟩)))) else
    (if decide (k<418960) then
    (if decide (k<411726) then
    (⟨0x0,0x5bf8841a97b8a7ba603d7e9499f6197efc44d8,0x0⟩) else
    (if decide (k<414373) then
    (⟨0x0,0x45414,0x0⟩) else
    (⟨0x0,0x11bd16f9cef4d1bc86e66b8adbf6bea70591bda9ac90dae,0x0⟩))) else
    (if decide (k<446615) then
    (if decide (k<436717) then
    (⟨0x0,0x4444550055514511454455105,0x0⟩) else
    (⟨0x0,0x3f05a59e33dcd59ecc030e70f3e433379b92031d658a3d1,0x0⟩)) else
    (if decide (k<449144) then
    (⟨0x0,0x10544400515511501504441151500005,0x0⟩) else
    (⟨0x0,0x5c11507b8a3459,0x0⟩))))))) else
    (if decide (k<711250) then
    (if decide (k<561449) then
    (if decide (k<499342) then
    (if decide (k<487991) then
    (if decide (k<478786) then
    (⟨0x0,0x180b532baba2c6511d6128abe,0x0⟩) else
    (if decide (k<486379) then
    (⟨0x0,0xa12ef53fcd2919ff4a283b2a9fcd2262e8a,0x0⟩) else
    (⟨0x0,0x0,0x0⟩))) else
    (if decide (k<491376) then
    (⟨0x0,0x0,0x0⟩) else
    (if decide (k<498903) then
    (⟨0x0,0x4110104001504444415000410110400,0x0⟩) else
    (⟨0x0,0x0,0x0⟩)))) else
    (if decide (k<514423) then
    (if decide (k<499460) then
    (⟨0x0,0x110054041101055445541011040540110,0x0⟩) else
    (if decide (k<510475) then
    (⟨0x0,0x2dc60568ad2d549ae4a7f01f1,0x0⟩) else
    (⟨0x0,0x1a382319b65be670d5170ac,0x0⟩))) else
    (if decide (k<529268) then
    (if decide (k<517911) then
    (⟨0x0,0x3dfb531b68ea8368e7591895c86b9,0x0⟩) else
    (⟨0x0,0x0,0x0⟩)) else
    (if decide (k<542589) then
    (⟨0x0,0x5401554054110050144110044150,0x0⟩) else
    (⟨0x0,0x398a3fcb3041af5e7e2f815,0x0⟩))))) else
    (if decide (k<648312) then
    (if decide (k<574641) then
    (if decide (k<564880) then
    (⟨0x0,0x2fc477ce417d658da,0x0⟩) else
    (if decide (k<565012) then
    (⟨0x0,0x0,0x0⟩) else
    (⟨0x0,0x0,0x0⟩))) else
    (if decide (k<591277) then
    (if decide (k<583716) then
    (⟨0x0,0x3a26534,0x0⟩) else
    (⟨0x0,0x504054551111501414501511,0x0⟩)) else
    (if decide (k<610404) then
    (⟨0x0,0x2c187cb10161d39f1f3970d011a7c3068,0x0⟩) else
    (⟨0x0,0x54004040055440451015101,0x0⟩)))) else
    (if decide (k<674758) then
    (if decide (k<652775) then
    (⟨0x0,0x0,0x0⟩) else
    (if decide (k<657815) then
    (⟨0x0,0x0,0x0⟩) else
    (⟨0x0,0x44105,0x0⟩))) else
    (if decide (k<695121) then
    (if decide (k<689865) then
    (⟨0x0,0x7058fe1e32dad3c2bc5faaa1d1673f64bce232a,0x0⟩) else
    (⟨0x0,0x1040155505001540044411500,0x0⟩)) else
    (if decide (k<701087) then
    (⟨0x0,0x54050445140505,0x10011011⟩) else
    (⟨0x0,0x541514001504544554454415000515054,0x0⟩)))))) else
    (if decide (k<838366) then
    (if decide (k<749163) then
    (if decide (k<716800) then
    (if decide (k<714849) then
    (⟨0x0,0x5140001114055011544011,0x0⟩) else
    (if decide (k<715715) then
    (⟨0x0,0x0,0x0⟩) else
    (⟨0x0,0x0,0x0⟩))) else
    (if decide (k<744407) then
    (⟨0x0,0x5500100114044010110114514151,0x0⟩) else
    (if decide (k<744624) then
    (⟨0x0,0xd95394047768ca79f7f8a6bb4a45,0x0⟩) else
    (⟨0x0,0x0,0x0⟩)))) else
    (if decide (k<774477) then
    (if decide (k<767161) then
    (⟨0x0,0x4050115505015145,0x0⟩) else
    (if decide (k<769947) then
    (⟨0x0,0x554555540105410155540400051040545455111414451400,0x0⟩) else
    (⟨0x0,0xf28671abcbc6f0757b1433891c,0x0⟩))) else
    (if decide (k<826305) then
    (if decide (k<823560) then
    (⟨0x0,0x0,0x0⟩) else
    (⟨0x0,0x56941566a33efb18ed77,0x0⟩)) else
    (if decide (k<833972) then
    (⟨0x0,0x4415541104454410511144444,0x0⟩) else
    (⟨0x0,0xcab1f83a3932a16292e9f7cf0c,0x0⟩))))) else
    (if decide (k<945514) then
    (if decide (k<854276) then
    (if decide (k<847790) then
    (⟨0x0,0x551400000051440554500010100101551154544141155044,0x0⟩) else
    (if decide (k<848841) then
    (⟨0x0,0x40011,0x0⟩) else
    (⟨0x0,0x0,0x0⟩))) else
    (if decide (k<908423) then
    (if decide (k<869318) then
    (⟨0x0,0x14400,0x0⟩) else
    (⟨0x0,0x100111,0x0⟩)) else
    (if decide (k<917989) then
    (⟨0x0,0x0,0x0⟩) else
    (⟨0x0,0x2ef570586e2ba2,0x0⟩)))) else
    (if decide (k<970193) then
    (if decide (k<957094) then
    (⟨0x0,0x27d786dff81f7ca515adad6879,0x0⟩) else
    (if decide (k<959335) then
    (⟨0x0,0x540114004110101,0x0⟩) else
    (⟨0x0,0xc8dc7c6f0c36f9c6,0x0⟩))) else
    (if decide (k<978010) then
    (if decide (k<971248) then
    (⟨0x0,0x40500110555055050004140111041050105411050414511,0x0⟩) else
    (⟨0x0,0x3fd3a7b9507ea9a34,0x0⟩)) else
    (if decide (k<997852) then
    (⟨0x0,0x9f8202c0b94dcef04b60,0x0⟩) else
    (⟨0x0,0x401010000500,0x0⟩)))))))

/-- The hints retain only the short two higher cofactors in their reduced
degrees. In F₂, if a·b = 1 mod X^m, then a·(a·b²) = 1 mod X^(2m).
This recovers the long first cofactor after removing a monomial. These
heuristics are not trusted: test checks the complete coefficient identity. -/
def lift (n a b : ℕ) :=
  Nat.land (ones n) (Nat.mul a (Nat.land (ones n) (Nat.mul b b)))
def reciprocal (a : ℕ) :=
  lift 2048 a (lift 1024 a (lift 512 a (lift 256 a (lift 128 a
    (lift 64 a (lift 32 a (lift 16 a (lift 8 a (lift 4 a (lift 2 a 1))))))))))
def binary (a : W) := Nat.land a.raw (ones 3072)
def hint (x y z : W) : Cert :=
  let q := hints (Nat.mod (Nat.land x.raw (Nat.mul 7 (ones 6144))) 1000003)
  let a := binary x
  let m := Nat.xor a (Nat.land a (Nat.sub a 1))
  let b := delta x y
  let j := expand q.j
  let k := expand q.k
  let f := Nat.land (ones 3072)
    (Nat.add target.raw (Nat.add (Nat.mul j (binary b)) (Nat.mul k (binary (delta b (delta y z))))))
  ⟨Nat.land (ones 2048) (Nat.mul (Nat.div f m) (reciprocal (Nat.div a m))),j,k⟩
def screen (a b c x y z : Dual M) : Bool :=
  let h (k : ℕ) := total k a b c x y z
  Check (hint ((h 1).solve (h 2)) ((h 2).solve (h 4)) ((h 4).solve (h 8))) (h 1) (h 2) (h 4) (h 8)

end Young320.Wide

-- MODULE: WideScan
namespace Young320.Wide

abbrev Letter := Dual M
def slot (e f : ℕ) : Letter := ⟨⟨e,f⟩,⟨6-e,(2*f)%3⟩⟩

def modeOne : List Letter := [slot 5 0,slot 5 1,slot 5 2,slot 0 0,slot 0 0,slot 3 0]
def modeTwo : List Letter := [slot 1 0,slot 5 1,slot 5 2,slot 2 0,slot 2 0,slot 3 0]
def modeThree : List Letter := [slot 4 0,slot 4 1,slot 4 2,slot 6 0,slot 0 1,slot 0 2]

def tailScan (a b c x y : Letter) (l : List Letter) : Bool :=
  l.all fun z => if c=z then true else screen a b c x y z
def scanY (a b c x : Letter) (l : List Letter) : Bool :=
  l.all fun y => if b=y then true else tailScan a b c x y (l.erase y)
def scanX (a b c : Letter) (l : List Letter) : Bool :=
  l.all fun x => if a=x then true else scanY a b c x (l.erase x)
def scanC (a b : Letter) (l : List Letter) : Bool :=
  l.all fun c => scanX a b c (l.erase c)
def scanB (a : Letter) (l : List Letter) : Bool :=
  l.all fun b => scanC a b (l.erase b)

def First (l : List Letter) := ∃ a, a∈l ∧ scanB a (l.erase a)=true

theorem headErase {a : Letter} {l m : List Letter} (h : (a::m).Perm l) :
    a∈l ∧ m.Perm (l.erase a) := by
  exact ⟨h.mem_iff.mp (List.mem_cons_self ..),
    by simpa only [List.erase_cons_head] using h.erase a⟩

theorem scan_ok {a b c x y z : Letter} {l : List Letter}
    (h : [a,b,c,x,y,z].Perm l) (ho : scanB a (l.erase a)=true)
    (hx : a≠x) (hy : b≠y) (hz : c≠z) : screen a b c x y z=true := by
  have e := (headErase h).2
  obtain ⟨mb,e⟩ := headErase e
  obtain ⟨mc,e⟩ := headErase e
  obtain ⟨mx,e⟩ := headErase e
  obtain ⟨my,e⟩ := headErase e
  obtain ⟨mz,e⟩ := headErase e
  unfold scanB at ho
  have hb := List.all_eq_true.mp ho b mb
  unfold scanC at hb
  have hc := List.all_eq_true.mp hb c mc
  unfold scanX at hc
  have h₁ := List.all_eq_true.mp hc x mx
  rw [if_neg hx] at h₁
  unfold scanY at h₁
  have h₂ := List.all_eq_true.mp h₁ y my
  rw [if_neg hy] at h₂
  unfold tailScan at h₂
  have h₃ := List.all_eq_true.mp h₂ z mz
  rwa [if_neg hz] at h₃

theorem cycle_perm {T : Type} (a b c x y z : T) : [b,c,a,y,z,x].Perm [a,b,c,x,y,z] :=
  (List.perm_middle (a:=a) (l₁:=[b,c]) (l₂:=[])).append
    (List.perm_middle (a:=x) (l₁:=[y,z]) (l₂:=[]))

theorem refl_perm {T : Type} (a b c x y z : T) : [x,z,y,a,c,b].Perm [a,b,c,x,y,z] :=
  ((List.Perm.cons x (List.Perm.swap y z [])).append
   (List.Perm.cons a (List.Perm.swap b c []))).trans
   (List.perm_append_comm (l₁:=[x,y,z]) (l₂:=[a,b,c]))

theorem First.cover {l : List Letter} (h : First l)
    (P : Letter → Letter → Letter → Letter → Letter → Letter → Prop)
    (basic : ∀ a b c x y z, (a≠x → b≠y → c≠z → screen a b c x y z=true) → P a b c x y z)
    (rot : ∀ a b c x y z, P b c a y z x → P a b c x y z)
    (rev : ∀ a b c x y z, P x z y a c b → P a b c x y z)
    {a b c x y z : Letter} (hp : [a,b,c,x,y,z].Perm l) : P a b c x y z := by
  obtain ⟨j,hj,ho⟩ := h
  have cover (a b c x y z : Letter) (e : [a,b,c,x,y,z].Perm l)
      (h : j=a ∨ j=b ∨ j=c) : P a b c x y z := by
    rcases h with rfl|rfl|rfl
    · exact basic _ _ _ _ _ _ (scan_ok e ho)
    · exact rot _ _ _ _ _ _ (basic _ _ _ _ _ _ (scan_ok ((cycle_perm ..).trans e) ho))
    · exact rot _ _ _ _ _ _ (rot _ _ _ _ _ _ (basic _ _ _ _ _ _
        (scan_ok ((cycle_perm ..).trans ((cycle_perm ..).trans e)) ho)))
  have hh := hp.mem_iff.mpr hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  by_cases q : j=a ∨ j=b ∨ j=c
  · exact cover _ _ _ _ _ _ hp q
  · exact rev _ _ _ _ _ _ (cover _ _ _ _ _ _ ((refl_perm ..).trans hp) (by tauto))

end Young320.Wide

-- MODULE: WideOne
namespace Young320.Wide
set_option maxHeartbeats 1000000 in
theorem firstOne : First modeOne := by
  refine ⟨slot 0 0,by decide,?_⟩
  decide +kernel
end Young320.Wide

-- MODULE: WideTwo
namespace Young320.Wide
set_option maxHeartbeats 1000000 in
theorem firstTwo : First modeTwo := by
  refine ⟨slot 1 0,by decide,?_⟩
  decide +kernel
end Young320.Wide

-- MODULE: WideThree
namespace Young320.Wide
set_option maxHeartbeats 1000000 in
theorem firstThree : First modeThree := by
  refine ⟨slot 0 1,by decide,?_⟩
  decide +kernel
end Young320.Wide

-- MODULE: WideBlock
namespace Young320.Wide
variable {R : Type} [CommRing R]
def Hits (s r d : R) (k : ℕ) (a b c x y z : Letter) : Prop :=
  ∃ p q u v w l : Dual R,
    Rel s r k 3 a p ∧ Rel s r k 3 b q ∧ Rel s r k 3 c u ∧
    Rel s r k 3 x v ∧ Rel s r k 3 y w ∧ Rel s r k 3 z l ∧ eqn d p q u v w l=0

def Block (s r d : R) (a b c x y z : Letter) :=
    Hits s r d 1 a b c x y z ∧ Hits s r (nxt d) 2 a b c x y z ∧
    Hits s r (nxt (nxt d)) 4 a b c x y z ∧
    Hits s r (nxt (nxt (nxt d))) 8 a b c x y z

variable {s r d : R} {k : ℕ} {a b c x y z : Letter}

theorem Hits.cycle (h : Hits s r d k a b c x y z) : Hits s r d k b c a y z x := by
  obtain ⟨p,q,u,v,w,l,h₁,h₂,h₃,h₄,h₅,h₆,he⟩ := h
  exact ⟨q,u,p,w,l,v,h₂,h₃,h₁,h₅,h₆,h₄,by
    refine Eq.trans ?_ he
    unfold eqn;dsimp only;ring⟩

theorem piece_rev (d : R) (u v w y : Dual R) :
    piece d u.flip v y.flip w.flip = - piece d u v w y := by
  simp only [piece,A,B,C,Dual.sk,Dual.prod,Dual.flip]
  ring

theorem Dual.turn (u v : Dual R) : u.prod v.flip = (v.prod u.flip).flip := by
  simp only [Dual.prod,Dual.flip,mul_comm]
theorem Dual.comm (u v : Dual R) : u.prod v=v.prod u := by
  simp only [Dual.prod,mul_comm]
theorem Hits.reverse (h : Hits s r d k a b c x y z) : Hits s r d k x z y a c b := by
  obtain ⟨p,q,u,v,w,l,h₁,h₂,h₃,h₄,h₅,h₆,he⟩ := h
  refine ⟨v,l,w,p,u,q,h₄,h₆,h₅,h₁,h₃,h₂,?_⟩
  calc
    _ = -eqn d p q u v w l := by
      unfold eqn
      dsimp only
      rw [Dual.turn v p,Dual.turn l u,Dual.turn w q,Dual.comm v p,Dual.comm l u,
        Dual.comm w q,piece_rev,piece_rev,piece_rev]
      ring
    _ = 0 := by rw [he,neg_zero]

theorem Block.cycle (h : Block s r d a b c x y z) : Block s r d b c a y z x :=
  ⟨h.1.cycle,h.2.1.cycle,h.2.2.1.cycle,h.2.2.2.cycle⟩
theorem Block.reverse (h : Block s r d a b c x y z) : Block s r d x z y a c b :=
  ⟨h.1.reverse,h.2.1.reverse,h.2.2.1.reverse,h.2.2.2.reverse⟩

variable [Fact ((2048:R)=0)]
theorem Hits.sound (h : Hits s r d k a b c x y z) (hr : r^2+r+1=0) :
    (total k a b c x y z).Holds s r d := by
  obtain ⟨_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆,he⟩ := h
  exact total_ok hr h₁ h₂ h₃ h₄ h₅ h₆ he

theorem First.kill {l : List Letter} (t : First l)
    (h : [a,b,c,x,y,z].Perm l) (hr : r^2+r+1=0)
    (hx : a≠x) (hy : b≠y) (hz : c≠z) (he : Block s r d a b c x y z) :
    common d*1024*targetAt s=0 := by
  refine t.cover (fun a b c x y z => a≠x → b≠y → c≠z → Block s r d a b c x y z →
    common d*1024*targetAt s=0) ?_ ?_ ?_ h hx hy hz he
  · intro a b c x y z test hx hy hz h
    exact check_ok hr (h.1.sound hr) (h.2.1.sound hr) (h.2.2.1.sound hr)
      (h.2.2.2.sound hr) (test hx hy hz)
  · intro a b c x y z e hx hy hz h
    exact e hy hz hx h.cycle
  · intro a b c x y z e hx hy hz h
    exact e hx.symm hz.symm hy.symm h.reverse
end Young320.Wide

-- MODULE: WideAction
namespace Young320.Wide

variable {S R : Type} [CommRing S] [CommRing R]
variable {s r d : R} {k : ℕ} {a b c x y z : Letter}
theorem map_eqn (f : R →+* S) (d : R) (a b c x y z : Dual R) :
    f (eqn d a b c x y z) = eqn (f d) (a.map f) (b.map f) (c.map f) (x.map f) (y.map f) (z.map f) := by
  simp only [eqn,piece,A,B,C,Dual.prod,Dual.flip,Dual.sk,Dual.map,
    map_add,map_sub,map_mul,map_pow,map_ofNat]

theorem Rel.act {x : Dual R} (f : R →+* S) (h : Rel s r k 3 a x) :
    Rel (f s) (f r) k 3 a (x.map f) := by
  obtain ⟨u,v⟩ := h
  constructor
  · simpa only [M.val,Dual.map,map_mul,map_pow] using congrArg f u
  · simpa only [M.val,Dual.map,map_mul,map_pow] using congrArg f v

theorem Hits.act (f : R →+* S) (h : Hits s r d k a b c x y z) :
    Hits (f s) (f r) (f d) k a b c x y z := by
  obtain ⟨p,q,u,v,w,l,h₁,h₂,h₃,h₄,h₅,h₆,he⟩ := h
  refine ⟨_,_,_,_,_,_,h₁.act f,h₂.act f,h₃.act f,h₄.act f,h₅.act f,h₆.act f,?_⟩
  rw [←map_eqn,he,map_zero]

theorem Block.act (f : R →+* S) (h : Block s r d a b c x y z) :
    Block (f s) (f r) (f d) a b c x y z := by
  refine ⟨h.1.act f,?_,?_,?_⟩
  · simpa only [nxt,map_sub,map_pow,map_ofNat] using h.2.1.act f
  · simpa only [nxt,map_sub,map_pow,map_ofNat] using h.2.2.1.act f
  · simpa only [nxt,map_sub,map_pow,map_ofNat] using h.2.2.2.act f

theorem Hits.twist (h : Hits s r d k a b c x y z)
    (f : R →+* R) (hs : f s=s^2) (hr : f r=r^2) (hd : f d=nxt d) :
    Hits s r (nxt d) (2*k) a b c x y z := by
  have q := h.act f
  rw [hs,hr,hd] at q
  simpa only [Hits,Rel,M.val,←pow_mul] using q

theorem Hits.build (h : Hits s r d 1 a b c x y z)
    (f : R →+* R) (hs : f s=s^2) (hr : f r=r^2) (hd : f d=nxt d) :
    Block s r d a b c x y z := by
  have H := h.twist f hs hr hd
  have H' := H.twist f hs hr (by simp only [nxt,map_sub,map_pow,map_ofNat,hd])
  exact ⟨h,H,H',H'.twist f hs hr (by simp only [nxt,map_sub,map_pow,map_ofNat,hd])⟩

theorem First.divides {l : List Letter} (t : First l)
    (h : [a,b,c,x,y,z].Perm l) (hr : r^2+r+1=0)
    (hx : a≠x) (hy : b≠y) (hz : c≠z) (he : Block s r d a b c x y z) :
    (2048:R) ∣ common d*1024*targetAt s := by
  let I := Ideal.span ({2048}:Set R)
  let π := Ideal.Quotient.mk I
  have hh : π (2048:R)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_refl _))
  rw [map_ofNat] at hh
  let _ : Fact ((2048:R ⧸ I)=0) := ⟨hh⟩
  have hπ : π r ^2+π r+1=0 := by rw [←map_pow,←map_add,←map_one π,←map_add,hr,map_zero]
  have H := t.kill h hπ hx hy hz (he.act π)
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
  simpa only [common,nxt,targetAt,map_mul,map_add,map_pow,map_sub,map_one,map_ofNat,π] using H

variable {K : Type} [Field K] [CharP K 2]
theorem binary_square {u : K} (h : u^2=1) : u=1 := by
  have H : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  have e : (u-1)^2 = 0 := by
    rw [sub_sq,h,H,zero_mul,zero_mul,sub_zero,one_pow,one_add_one_eq_two,H]
  rw [pow_two] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).elim id id)
theorem binary_root {u : K} (m : ℕ) (h : u^(2^m)=1) : u=1 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ,pow_mul] at h
    exact ih (binary_square h)

theorem at_root {u : K} (hu : u≠0) (h : targetAt u=0) : u^315=1 := by
  have neg : (-1:K)=1 := by
    have H : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
    exact (neg_eq_iff_add_eq_zero.mpr ((one_add_one_eq_two).trans H))
  unfold targetAt at h
  simp only [mul_eq_zero,pow_ne_zero 384 hu,false_or,←eq_neg_iff_add_eq_zero,neg] at h
  rcases h with h|h|h
  · have e : u^3=1 := binary_root 8 (by rw [←pow_mul];exact h)
    rw [show (315:ℕ)=3*105 by decide,pow_mul,e,one_pow]
  · have e : u^9=1 := binary_root 3 (by rw [←pow_mul];exact h)
    rw [show (315:ℕ)=9*35 by decide,pow_mul,e,one_pow]
  · have e : u^15=1 := binary_root 2 (by rw [←pow_mul];exact h)
    rw [show (315:ℕ)=15*21 by decide,pow_mul,e,one_pow]

theorem First.lift [IsDomain R] [CharZero R] {l : List Letter} (t : First l)
    (h : [a,b,c,x,y,z].Perm l) (hr : r^2+r+1=0)
    (hx : a≠x) (hy : b≠y) (hz : c≠z) (he : Block s r d a b c x y z)
    (φ : R →+* K) (hs : φ s≠0) (hd : φ d≠0) : φ s^315=1 := by
  obtain ⟨w,hw⟩ := t.divides h hr hx hy hz he
  have e : common d * targetAt s=2*w := by
    apply mul_left_cancel₀ (show (1024:R)≠0 by simp)
    calc
      _ = common d*1024*targetAt s := by ring
      _ = _ := hw.trans (by ring)
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  have ev := congrArg φ e
  rw [map_mul,map_mul,map_ofNat,h2,zero_mul] at ev
  have hc : φ (common d) ≠ 0 := by
    simp only [common,nxt,map_mul,map_sub,map_pow,map_ofNat,h2,sub_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hd))
      (pow_ne_zero _ (pow_ne_zero _ hd))) (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hd)))
  apply at_root hs
  simpa only [targetAt,map_mul,map_add,map_pow,map_one] using (mul_eq_zero.mp ev).resolve_left hc
end Young320.Wide

-- MODULE: SliceCRT
namespace Young320.Slice
open Finset

def Small (n M L : ℕ) : Prop := ∀ p : ℕ, p.Prime → p∣n → p≤ L → p∣M

theorem step {n M L r : ℕ} (hn : n≠0) (HM : 0< M) (h : Small n M L) (hr : M.Coprime r) :
    ∃ b : ℕ, ∀ j< L, n.Coprime (r+M*b+M*j) := by
  let s := n.primeFactors.filter fun p => ¬p∣M
  let q := ∏ p ∈ s, p
  have hc : M.Coprime q := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hp,hm⟩ := mem_filter.mp hp
    exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr hm).symm
  obtain ⟨a,ha,hq⟩ := Nat.chineseRemainder hc r M
  let A := a+M*q*r
  have hq0 : 0< q := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero)
  have ha' : r ≡ A [MOD M] := by
    simpa only [add_zero] using (ha.symm.add (Nat.modEq_zero_iff_dvd.mpr
      (show M∣M*q*r by exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).symm)
  have hq' : A ≡ M [MOD q] := by
    simpa only [add_zero] using hq.add (Nat.modEq_zero_iff_dvd.mpr
      (show q∣M*q*r by exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  have hle : r≤ A := le_trans (Nat.le_mul_of_pos_left r (Nat.mul_pos HM hq0)) (by unfold A;omega)
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' hle).mp ha'
  refine ⟨b,?_⟩
  intro j hj
  rw [←hb,Nat.add_sub_of_le hle]
  apply Nat.coprime_of_dvd
  intro p hp pn pd
  by_cases pm : p∣M
  · have pj : p∣M*j := dvd_mul_of_dvd_left pm j
    exact (hp.coprime_iff_not_dvd.mp (hr.of_dvd_left pm))
      ((ha'.dvd_iff pm).mpr ((Nat.dvd_add_iff_left pj).mpr pd))
  have ps : p∈s := mem_filter.mpr ⟨hp.mem_primeFactors pn hn,pm⟩
  have pq : p∣q := Finset.dvd_prod_of_mem (fun i => i) ps
  have pd' := ((hq'.add_right (M*j)).dvd_iff pq).mp pd
  rw [add_comm,←Nat.mul_succ] at pd'
  have pj := (hp.dvd_mul.mp pd').resolve_left pm
  exact pm (h p hp pn ((Nat.le_of_dvd (Nat.succ_pos j) pj).trans hj))

theorem small1155 {n : ℕ} (h : Odd n) : Small n 1155 12 := by
  intro p hp pn hp'
  have h2 := h.not_two_dvd_nat
  interval_cases p <;> first | exact False.elim (by revert hp;decide) | decide | exact False.elim (h2 pn)

theorem small105 {n : ℕ} (h : Odd n) : Small n 105 10 := by
  intro p hp pn hp'
  have h2 := h.not_two_dvd_nat
  interval_cases p <;> first | exact False.elim (by revert hp;decide) | decide | exact False.elim (h2 pn)

theorem small15 {n : ℕ} (h : Odd n) : Small n 15 6 := by
  intro p hp pn hp'
  have h2 := h.not_two_dvd_nat
  interval_cases p <;> first | exact False.elim (by revert hp;decide) | decide | exact False.elim (h2 pn)

theorem small3 {n : ℕ} (h : Odd n) : Small n 3 4 := by
  intro p hp pn hp'
  have h2 := h.not_two_dvd_nat
  interval_cases p <;> first | exact False.elim (by revert hp;decide) | decide | exact False.elim (h2 pn)

end Young320.Slice

-- MODULE: Fourier
namespace Young320

open Finset
variable {K : Type*} [Field K] [CharP K 2] [DecidableEq K]

/-- Distinct roots, all primitive power sums zero. -/
structure Spectrum (n : ℕ) (s : Finset K) : Prop where
  roots : ∀ x ∈ s, x ^ n = 1
  vanish : ∀ a : ℕ, n.Coprime a → ∑ x ∈ s, x ^ a = 0

def fiber (s : Finset K) (m : ℕ) (t : K) : Finset K := s.filter (fun x => x^m=t)
def labels (s : Finset K) (m : ℕ) : Finset K := s.image (fun x => x^m)

variable {s : Finset K} {p m : ℕ} {t : K}

omit [DecidableEq K] in
theorem cast_odd (hp : Nat.Prime p) (h7 : 7≤ p) : (p:K)=1 := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have : (2:K)=0 := by simpa using (CharP.cast_eq_zero K 2)
  rw [this,zero_mul,zero_add]

theorem ortho (hp : Nat.Prime p) (h7 : 7≤ p) {u : K} (hu : u^p=1) :
    ∑ j ∈ range p, u^j = if u=1 then 1 else 0 := by
  split
  · rename_i e
    simp [e,cast_odd (K:=K) hp h7]
  · rename_i e
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (Ne.symm e))
    rw [mul_neg_geom_sum,hu,sub_self]

theorem Spec_fourier (hp : Nat.Prime p) (h7 : 7≤ p) (hs : Spectrum (p*m) s)
    (a : ℕ) (ht : t^p=1) :
    ∑ x ∈ fiber s m t, x^a =
    ∑ j ∈ range p, (∑ x ∈ s, x^(a+m*j))*(t⁻¹)^j := by
  have ht0 : t≠0 := by
    intro e
    rw [e,zero_pow hp.ne_zero] at ht
    exact zero_ne_one ht
  simp only [fiber,sum_filter,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have u : (x^m/t)^p=1 := by rw [div_pow,←pow_mul,mul_comm m,hs.roots x hx,ht,one_div,inv_one]
  have e := ortho hp h7 u
  simp only [div_eq_one_iff_eq ht0] at e
  simp only [pow_add,pow_mul,mul_assoc,←mul_pow,←mul_sum,←div_eq_mul_inv]
  rw [e]
  split <;> simp

omit [CharP K 2] in
theorem Spectrum.label_pow (hs : Spectrum (p*m) s) (ht : t ∈ labels s m) : t^p=1 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  rw [←pow_mul,mul_comm m,hs.roots x hx]

theorem Spectrum.label_once (hs : Spectrum (p*m) s)
    (hp : Nat.Prime p) (h7 : 7≤ p) (hpm : ¬ p ∣ m) (ht : t^p=1)
    (a : ℕ) (ha : m.Coprime a) :
    ∑ x ∈ fiber s m t, x^(p*a) = ∑ x ∈ s, x^(p*a) := by
  rw [Spec_fourier hp h7 hs (p*a) ht]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
  · simp
  · intro j hj hj0
    have e : m.Coprime (p*a+m*j) :=
      (Nat.coprime_add_mul_left_right _ _ _).mpr
        (Nat.coprime_mul_iff_right.mpr ⟨(hp.coprime_iff_not_dvd.mpr hpm).symm,ha⟩)
    have e' : p.Coprime (p*a+m*j) := by
      rw [Nat.add_comm,Nat.coprime_add_mul_left_right]
      exact Nat.coprime_mul_iff_right.mpr ⟨hp.coprime_iff_not_dvd.mpr hpm,
        hp.coprime_iff_not_dvd.mpr (fun h => (mem_range.mp hj).not_ge (Nat.le_of_dvd (by omega) h))⟩
    rw [hs.vanish _ (Nat.coprime_mul_iff_left.mpr ⟨e',e⟩),zero_mul]

omit [CharP K 2] [DecidableEq K] in
theorem Spectrum.nz {n : ℕ} (hs : Spectrum n s) (hn : 0< n) {x : K} (hx : x∈s) :
    x≠0 := by
  intro h
  have h' := hs.roots x hx
  rw [h,zero_pow hn.ne'] at h'
  exact zero_ne_one h'

omit [CharP K 2] in
theorem fiber_mem (ht : t ∈ labels s m) : (fiber s m t).Nonempty := by
  obtain ⟨x,hx,e⟩ := mem_image.mp ht
  exact ⟨x,mem_filter.mpr ⟨hx,e⟩⟩

omit [CharP K 2] in
theorem fiber_size (s : Finset K) (m : ℕ) :
    s.card = ∑ t ∈ labels s m, (fiber s m t).card :=
  card_eq_sum_card_fiberwise (f:=fun x : K => x^m) (fun _ hx => mem_image_of_mem _ hx)

end Young320

-- MODULE: Trace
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

-- MODULE: Actual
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

-- MODULE: NewtonVandermonde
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

end Young320.Newton

-- MODULE: SliceStep
namespace Young320.Slice
open Finset

variable {K : Type*} [Field K] [DecidableEq K]
def Vanish (n : ℕ) (s : Finset K) : Prop :=
  ∀ a : ℕ, n.Coprime a → ∑ x ∈ s, x^a=0

theorem fiber_sum (s : Finset K) (M r b j : ℕ) :
    (∑ t ∈ labels s M, ((∑ x ∈ fiber s M t, x^r)*t^b)*t^j)=
    ∑ x ∈ s, x^(r+M*b+M*j) := by
  rw [←sum_fiberwise_of_maps_to (s:=s) (t:=labels s M)
    (g:=fun x => x^M) (fun x hx => mem_image_of_mem _ hx) (fun x => x^(r+M*b+M*j))]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [pow_add,pow_add,pow_mul,pow_mul,(mem_filter.mp hx).2]

variable {n M L : ℕ} {s : Finset K}

theorem isolate (hn : n≠0) (hm : 0< M) (hs : Small n M L)
    (nz : ∀ x∈s,x≠0) (h : Vanish n s) (hc : (labels s M).card≤ L) (t : K) :
    Vanish M (fiber s M t) := by
  intro r hr
  by_cases ht : t∈labels s M
  · obtain ⟨b,hb⟩ := step hn hm hs hr
    have h0 : t≠0 := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact pow_ne_zero _ (nz x hx)
    apply (mul_eq_zero.mp (show (∑ x ∈ fiber s M t, x^r)*t^b=0 from ?_)).resolve_right (pow_ne_zero _ h0)
    refine Newton.isolated (labels s M) (fun t => (∑ x ∈ fiber s M t,x^r)*t^b) ?_ ht
    intro j hj
    rw [fiber_sum]
    exact h _ (hb j (by omega))
  · apply sum_eq_zero
    intro x hx
    obtain ⟨hx,eq⟩ := mem_filter.mp hx
    exact False.elim (ht (mem_image.mpr ⟨x,hx,eq⟩))

theorem split1155 (ho : Odd n) (nz : ∀ x∈s,x≠0) (h : Vanish n s)
    (hc : s.card≤12) (t : K) : Vanish 1155 (fiber s 1155 t) := by
  have hn : n≠0 := by obtain ⟨k,e⟩ := ho;omega
  exact isolate hn (by decide) (small1155 ho) nz h (card_image_le.trans hc) t

end Young320.Slice

-- MODULE: SliceMirror
namespace Young320.Slice
open Finset
variable {K : Type*} [Field K] [DecidableEq K] {s : Finset K} {x t : K} {M m : ℕ}

def Mirror (s : Finset K) : Prop := ∀ x∈s, x⁻¹∈s

theorem mirror_fiber (hs : Mirror s) (hx : x∈fiber s M t) :
    x⁻¹∈fiber s M t⁻¹ :=
  mem_filter.mpr ⟨hs _ (mem_filter.mp hx).1,by rw [inv_pow,(mem_filter.mp hx).2]⟩

theorem mirror_center (hs : Mirror s) (M : ℕ) : Mirror (fiber s M 1) :=
  fun _ hx => by simpa only [inv_one] using mirror_fiber hs hx

theorem inv_fiber (hs : Mirror s) (M : ℕ) (t : K) :
    (fiber s M t).image Inv.inv=fiber s M t⁻¹ := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mirror_fiber hs hy
  · intro hx
    exact mem_image.mpr ⟨x⁻¹,by simpa only [inv_inv] using mirror_fiber hs hx,inv_inv x⟩

theorem mirror_card (hs : Mirror s) (M : ℕ) (t : K) :
    (fiber s M t⁻¹).card=(fiber s M t).card := by
  rw [←inv_fiber hs,card_image_of_injective _ inv_injective]

theorem two_slices {v : K} (ht : t∈labels s M) (hv : v∈labels s M) (hne : v≠t) :
    (labels s M).card+(fiber s M t).card+(fiber s M v).card≤ s.card+2 := by
  let a := ((labels s M).erase t).erase v
  have hv' := mem_erase.mpr ⟨hne,hv⟩
  have h : a.card≤∑ p∈a,(fiber s M p).card := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun p hp =>
      card_pos.mpr (fiber_mem (erase_subset _ _ (erase_subset _ _ hp)))
  unfold a at h
  rw [card_erase_of_mem hv',card_erase_of_mem ht] at h
  rw [fiber_size s M,←sum_erase_add (labels s M) _ ht,
    ←sum_erase_add ((labels s M).erase t) _ hv']
  omega

variable [CharP K 2]

omit [DecidableEq K] in
theorem inv_fix (hx : x≠0) (h : x⁻¹=x) : x=1 := by
  have p : x^2=(1:K)^2 := by
    rw [pow_two,one_pow]
    exact (congrArg (fun z => z*x) h.symm).trans (inv_mul_cancel₀ hx)
  simpa only [sq_eq_sq_iff_eq_or_eq_neg,CharTwo.neg_eq,or_self] using p

theorem half (hs : Mirror s) (nz : ∀ x∈s,x≠0) (hc : s.card≤2*m) (M : ℕ) (ht : t≠1) :
    (fiber s M t).card≤ m := by
  have h : Disjoint (fiber s M t) (fiber s M t⁻¹) := by
    apply disjoint_left.mpr
    intro x hx hy
    have h0 : t≠0 := by rw [←(mem_filter.mp hx).2];exact pow_ne_zero _ (nz _ (mem_filter.mp hx).1)
    exact ht (inv_fix h0 ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2))
  have hc' := card_le_card (show fiber s M t ∪ fiber s M t⁻¹ ⊆ s from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint h,mirror_card hs] at hc'
  omega

theorem one_label (hs : Mirror s) (nz : ∀ x∈s,x≠0) (hc : s.card≤12)
    (hl : 11≤(labels s M).card) (hx : x∈s) (ht : x^M≠1) :
    fiber s M (x^M)={x} := by
  have x1 : x^M∈labels s M := mem_image_of_mem _ hx
  have x2 : (x^M)⁻¹∈labels s M := mem_image.mpr ⟨_,hs x hx,inv_pow _ _⟩
  have x3 : (x^M)⁻¹≠x^M := fun e => ht (inv_fix (pow_ne_zero _ (nz _ hx)) e)
  have v := two_slices x1 x2 x3
  rw [mirror_card hs] at v
  have h : (fiber s M (x^M)).card≤1 := by omega
  have he : x∈fiber s M (x^M) := mem_filter.mpr ⟨hx,rfl⟩
  ext y
  rw [mem_singleton]
  exact ⟨fun hy => card_le_one.mp h _ hy _ he,fun e => e.symm ▸ he⟩

end Young320.Slice

-- MODULE: SliceFewer
namespace Young320.Slice
open Finset
variable {K : Type*} [Field K] [DecidableEq K] {s : Finset K} {x t : K} {M m : ℕ}

def zeroList (M : ℕ) (l : List K) := l.filter (fun x => decide (x^M=1))

theorem zero_mem {l : List K} : x∈zeroList M l ↔ x∈l ∧ x^M=1 := by
  simp only [zeroList,List.mem_filter,decide_eq_true_eq]

omit [DecidableEq K] in
theorem prod_zero {l : List K} (h : ∀ x∈l,x^M=1) : l.prod^M=1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.prod_cons,mul_pow,h i (by simp),one_mul]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem fewer {l : List K} (hp : l.prod=1) (hx : x∈l) (hm : x^M≠1) :
    (zeroList M l).length+2≤ l.length := by
  let g := zeroList M l
  let b := l.filter fun x => !(decide (x^M=1))
  have h : (g++b).Perm l := List.filter_append_perm _ l
  have e := h.length_eq
  rw [List.length_append] at e
  have ex : x∈b := List.mem_filter.mpr ⟨hx,by simp [hm]⟩
  have p : 2≤ b.length := by
    have q := h.prod_eq
    rw [List.prod_append,hp] at q
    have o : g.prod^M=1 := prod_zero fun x hx => (zero_mem.mp hx).2
    cases he : b with
    | nil => rw [he] at ex;contradiction
    | cons a l =>
      rw [he] at ex q
      cases l with
      | cons y l => simp
      | nil =>
        have j : x=a := by simpa using ex
        have t := congrArg (fun z : K => z^M) q
        simp only [List.prod_cons,List.prod_nil,mul_one,mul_pow,o,one_mul,one_pow] at t
        exact False.elim (hm (j.symm ▸ t))
  change g.length+2≤ l.length
  omega

def contained (l : List K) (s : Finset K) := ∀ x∈s, x∈l ∨ x⁻¹∈l

theorem few_labels {l : List K} {n : ℕ} (hp : l.prod=1)
    (hl : l.length=6) (hc : contained l s)
    (hm : ∀ x∈s,x^n≠1 → x^M=1) (hx : x∈l) (h : x^M≠1) :
    (labels s n).card≤9 := by
  let g := zeroList M l
  let f := g++g.map Inv.inv
  have hs : labels s n ⊆ insert 1 (labels f.toFinset n) := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    by_cases ht : y^n=1
    · exact mem_insert.mpr (.inl ht)
    apply mem_insert_of_mem
    apply mem_image_of_mem
    apply List.mem_toFinset.mpr
    apply List.mem_append.mpr
    rcases hc y hy with ha|ha
    · exact .inl (zero_mem.mpr ⟨ha,hm y hy ht⟩)
    · exact .inr (List.mem_map.mpr ⟨y⁻¹,zero_mem.mpr ⟨ha,
        by rw [inv_pow,hm y hy ht,inv_one]⟩,inv_inv y⟩)
  have e := card_le_card hs
  have h0 := card_insert_le 1 (labels f.toFinset n)
  have h1 : (labels f.toFinset n).card≤ f.length := card_image_le.trans (List.toFinset_card_le f)
  have h2 : g.length+2≤ l.length := fewer hp hx h
  unfold f at e h0 h1
  rw [List.length_append,List.length_map] at h1
  omega

end Young320.Slice

-- MODULE: SliceEleven
namespace Young320.Slice
open Finset
variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2] {s : Finset K} {x t : K}

theorem eleven_singleton (hs : Mirror s) (spec : Spectrum (11*105) s) (hc : s.card≤12)
    (hl : 11≤(labels s 105).card) (hx : x∈s) (ht : x^105≠1) :
    x^11=∑ y∈s,y^11 := by
  have h := spec.label_once (by decide) (by decide) (by decide)
    (spec.label_pow (show x^105∈labels s 105 from mem_image_of_mem _ hx)) 1 (by decide)
  have hz : ∀ y∈s,y≠0 := fun _ hy => spec.nz (by decide) hy
  rw [one_label hs hz hc hl hx ht,sum_singleton,mul_one] at h
  exact h

theorem eleven (hs : Mirror s) (spec : Spectrum (11*105) s) (hc : s.card≤12)
    (hn : 1∉s) {l : List K} (hpr : l.prod=1) (h6 : l.length=6) (hct : contained l s) :
    (labels s 105).card≤10 := by
  by_contra! hl
  have hz : ∀ y∈s,y≠0 := fun _ hy => spec.nz (by decide) hy
  have one : ∀ x∈s,x^105≠1 → x^11=1 := by
    intro x hx ht
    have h := eleven_singleton hs spec hc hl hx ht
    have it : (x⁻¹)^105≠1 := by rw [inv_pow];simpa only [ne_eq,inv_eq_one] using ht
    have h' := eleven_singleton hs spec hc hl (hs _ hx) it
    rw [inv_pow,←h] at h'
    exact inv_fix (pow_ne_zero _ (hz _ hx)) h'
  have all : ∀ x∈l,x^11=1 := by
    intro x hx
    by_contra hn'
    have f := few_labels hpr h6 hct one hx hn'
    omega
  have all' : ∀ x∈s,x^11=1 := by
    intro x hx
    rcases hct x hx with e|e
    · exact all _ e
    · have a := all _ e
      rwa [inv_pow,inv_eq_one] at a
  have no : fiber s 105 1=∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    have h := pow_gcd_eq_one.mpr ⟨all' x hx,ht⟩
    rw [show Nat.gcd 11 105=1 by decide,pow_one] at h
    exact hn (h ▸ hx)
  have h := spec.label_once (by decide) (by decide) (by decide) (one_pow 11) 1 (by decide)
  rw [no,sum_empty,mul_one] at h
  obtain ⟨t,ht⟩ := card_pos.mp (show 0<(labels s 105).card from by omega)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  have xt : x^105≠1 := fun e => by
    have h : x∈fiber s 105 1 := mem_filter.mpr ⟨hx,e⟩
    rw [no] at h;contradiction
  exact zero_ne_one (h.trans ((eleven_singleton hs spec hc hl hx xt).symm.trans (all' x hx)))

end Young320.Slice

-- MODULE: SliceTrace
namespace Young320.Slice
open Finset
variable {K : Type*} [Field K] [DecidableEq K] {s : Finset K} {l : List K} {x : K} {n : ℕ}

theorem nested (s : Finset K) (p M : ℕ) (t : K) :
    fiber (fiber s (p*M) (t^p)) M t=fiber s M t := by
  ext x
  rw [fiber,fiber,fiber,mem_filter,mem_filter,mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · exact fun h => ⟨⟨h.1,by rw [mul_comm p M,pow_mul,h.2]⟩,h.2⟩

def traceSet (l : List K) := support (l++l.map Inv.inv)

theorem trace_mem : x∈traceSet l ↔ (l.count x+l.count x⁻¹)%2=1 := by
  have h := List.count_map_of_injective l Inv.inv inv_injective x⁻¹
  rw [inv_inv] at h
  rw [traceSet,support_mem,List.count_append,h]

theorem trace_contained (l : List K) : contained l (traceSet l) := by
  intro x hx
  rw [trace_mem] at hx
  rw [←List.count_pos_iff,←List.count_pos_iff]
  omega

theorem trace_mirror (l : List K) : Mirror (traceSet l) := by
  intro x hx
  rw [trace_mem,inv_inv,add_comm]
  exact trace_mem.mp hx

theorem trace_card (hl : l.length=6) : (traceSet l).card≤12 := by
  obtain ⟨k,e⟩ := support_size (l++l.map Inv.inv)
  rw [List.length_append,List.length_map,hl] at e
  unfold traceSet
  omega

theorem trace_one (l : List K) : 1∉traceSet l := by
  rw [trace_mem,inv_one]
  omega

variable [CharP K 2]

theorem split105 (ho : Odd n) (hz : ∀ x∈s,x≠0) (h : Vanish n s)
    (hs : Mirror s) (hc : s.card≤12) (hn : 1∉s)
    (hpr : l.prod=1) (h6 : l.length=6) (hct : contained l s)
    (t : K) : Vanish 105 (fiber s 105 t) := by
  rw [←nested s 11 105 t]
  let a := fiber s 1155 (t^11)
  have sub : a⊆s := filter_subset _ _
  have z : ∀ x∈a,x≠0 := fun x hx => hz x (sub hx)
  have v : Vanish 1155 a := split1155 ho hz h hc _
  refine isolate (n:=1155) (L:=10) (M:=105) (s:=a) (by decide) (by decide)
    (small105 (by decide)) z v ?_ t
  by_cases ht : t^11=1
  · have ea : a=fiber s 1155 1 := by unfold a;rw [ht]
    have sp : Spectrum (11*105) a :=
      ⟨fun x hx => (mem_filter.mp hx).2.trans ht,v⟩
    apply eleven (l:=l) (by rw [ea];exact mirror_center hs _) sp
      ((card_le_card sub).trans hc) (fun e => hn (sub e)) hpr h6
    exact fun x hx => hct _ (sub hx)
  · exact card_image_le.trans ((half (m:=6) hs hz hc 1155 ht).trans (by decide))

theorem slice_trace (ho : Odd n) (h6 : l.length=6) (hr : ∀ x∈l,x^n=1)
    (hpr : l.prod=1) (he : ∀ j : ℕ, n.Coprime j → (l.map (tr j)).sum=0) (t : K) :
    Vanish 105 (fiber (traceSet l) 105 t) := by
  have hn : n≠0 := by obtain ⟨k,e⟩ := ho;omega
  have nz : ∀ x∈l,x≠0 := by
    intro x hx e
    have h := hr _ hx
    rw [e,zero_pow hn] at h
    exact zero_ne_one h
  have z : ∀ x∈traceSet l,x≠0 := by
    intro x hx
    rcases trace_contained l _ hx with j|j
    · exact nz _ j
    · exact fun ex => nz _ j (by rw [ex,inv_zero])
  have v : Vanish n (traceSet l) := by
    intro j hj
    rw [traceSet,support_sum]
    have e := he j hj
    unfold tr at e
    rw [List.sum_map_add] at e
    simpa only [List.map_append,List.sum_append,List.map_map,Function.comp_def] using e
  exact split105 ho z v (trace_mirror l) (trace_card h6) (trace_one l) hpr h6 (trace_contained l) t

theorem slice_small (ho : Odd n) (h6 : l.length=6) (hr : ∀ x∈l,x^n=1)
    (hpr : l.prod=1) (he : ∀ j : ℕ, n.Coprime j → (l.map (tr j)).sum=0) {t : K}
    (ht : t^7≠1) : Vanish 15 (fiber (traceSet l) 15 t) := by
  have hn : n≠0 := by obtain ⟨k,e⟩ := ho;omega
  have z : ∀ x∈traceSet l,x≠0 := by
    intro x hx e
    rcases trace_contained l _ hx with h|h
    · have p := hr x h
      rw [e,zero_pow hn] at p
      exact zero_ne_one p
    · have p := hr _ h
      rw [e,inv_zero,zero_pow hn] at p
      exact zero_ne_one p
  rw [←nested (traceSet l) 7 15 t]
  exact isolate (n:=105) (M:=15) (L:=6) (by decide) (by decide) (small15 (by decide))
    (fun _ hx => z _ (mem_filter.mp hx).1) (slice_trace ho h6 hr hpr he (t^7))
    (card_image_le.trans (half (m:=6) (trace_mirror l) z (trace_card h6) 105 ht)) t

end Young320.Slice

-- MODULE: SliceLayer
namespace Young320.Slice
open Finset

variable {K : Type*} [Field K] {l a b c : List K} {x t : K} {n : ℕ}

def opp (a : List K) := a.map Inv.inv

theorem opp_length (a : List K) : (opp a).length=a.length := List.length_map _

theorem opp_opp (a : List K) : opp (opp a)=a := by
  simp only [opp,List.map_map,Function.comp_def,inv_inv]
  exact List.map_id (l:=a)

theorem opp_mem : x∈opp a ↔ x⁻¹∈a := by
  rw [opp,List.mem_map]
  exact ⟨fun ⟨y,hy,h⟩ => by rw [←h,inv_inv];exact hy,fun h => ⟨_,h,inv_inv x⟩⟩

theorem opp_prod (a : List K) : (opp a).prod=a.prod⁻¹ := by
  induction a with
  | nil => simp [opp]
  | cons x a ih =>
    rw [show opp (x::a)=x⁻¹::opp a from rfl,List.prod_cons,ih,List.prod_cons,mul_inv_rev,mul_comm]

theorem opp_append (a b : List K) : opp (a++b)=opp a++opp b := List.map_append

def ps (j : ℕ) (a : List K) := (a.map (fun x => x^j)).sum
def ts (j : ℕ) (a : List K) := (a.map (tr j)).sum

theorem ps_append (j : ℕ) (a b : List K) : ps j (a++b)=ps j a+ps j b := by
  rw [ps,List.map_append,List.sum_append];rfl

theorem ps_perm (j : ℕ) (h : a.Perm b) : ps j a=ps j b := (h.map _).sum_eq

theorem ts_ps (j : ℕ) (a : List K) : ts j a=ps j a+ps j (opp a) := by
  rw [ts]
  unfold tr
  rw [List.sum_map_add]
  simp only [ps,opp,List.map_map,Function.comp_def]

theorem ts_append (j : ℕ) (a b : List K) : ts j (a++b)=ts j a+ts j b := by
  rw [ts,List.map_append,List.sum_append];rfl

theorem ts_opp (j : ℕ) (a : List K) : ts j (opp a)=ts j a := by
  rw [ts_ps,opp_opp,ts_ps,add_comm]

theorem ts_perm (j : ℕ) (h : a.Perm b) : ts j a=ts j b := (h.map _).sum_eq

def orient (a b : List K) := a++opp b

theorem orient_len (a b : List K) : (orient a b).length=a.length+b.length := by
  rw [orient,List.length_append,opp_length]

theorem orient_flip (a b : List K) : (orient b a).Perm (opp (orient a b)) := by
  rw [orient,orient,opp_append,opp_opp]
  exact List.perm_append_comm

structure Layer (l : List K) (t : K) (a b c : List K) : Prop where
  perm : (a++b++c).Perm l
  pos : ∀ x∈a,x^15=t
  neg : ∀ x∈b,x^15=t⁻¹
  out : ∀ x∈c,x^15≠t ∧ x^15≠t⁻¹

namespace Layer
theorem flip (h : Layer l t a b c) : Layer l t⁻¹ b a c := by
  refine ⟨(List.perm_append_comm.append_right c).trans h.perm,h.neg,?_,?_⟩
  · rw [inv_inv];exact h.pos
  · rw [inv_inv];exact fun x hx => (h.out x hx).symm

theorem len (h : Layer l t a b c) : a.length+b.length+c.length=l.length := by
  simpa only [List.length_append] using h.perm.length_eq

theorem prod (h : Layer l t a b c) : a.prod*b.prod*c.prod=l.prod := by
  simpa only [List.prod_append] using h.perm.prod_eq

theorem trace (h : Layer l t a b c) (j : ℕ) :
    ts j (orient a b)+ts j c=ts j l := by
  rw [←ts_perm j h.perm,ts_append j (a++b),ts_append j a b,orient,ts_append,ts_opp]

theorem list (h : Layer l t a b c) : ∀ x∈orient a b,x^15=t := by
  intro x hx
  rcases List.mem_append.mp hx with ha|hb
  · exact h.pos x ha
  · have e := h.neg _ (opp_mem.mp hb)
    rwa [inv_pow,inv_inj] at e

theorem build (l : List K) (t : K) : ∃ a b c,Layer l t a b c := by
  classical
  let p (x : K) := decide (x^15=t)
  let q (x : K) := decide (x^15=t⁻¹)
  let r := l.filter fun x => !(p x)
  refine ⟨l.filter p,r.filter q,r.filter (fun x => !(q x)),?_,?_,?_,?_⟩
  · rw [List.append_assoc]
    exact ((List.filter_append_perm q r).append_left _).trans (List.filter_append_perm p l)
  · intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · intro x hx
    simpa only [List.mem_filter,r,p,q,Bool.not_eq_true',decide_eq_false_iff_not] using
      And.intro (List.mem_filter.mp (List.mem_filter.mp hx).1).2 (List.mem_filter.mp hx).2

variable [DecidableEq K]

theorem filtered (h : Layer l t a b c) (ht : t≠t⁻¹) :
    (l.filter (fun x => decide (x^15=t))).Perm a := by
  have f := h.perm.filter (fun x => decide (x^15=t))
  have ea : (a.filter (fun x => decide (x^15=t)))=a :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (h.pos x hx)
  have eb : (b.filter (fun x => decide (x^15=t)))=[] :=
    List.filter_eq_nil_iff.mpr fun x hx e => ht ((of_decide_eq_true e).symm.trans (h.neg x hx))
  have ec : (c.filter (fun x => decide (x^15=t)))=[] :=
    List.filter_eq_nil_iff.mpr fun x hx e => (h.out x hx).1 (of_decide_eq_true e)
  simpa only [List.filter_append,ea,eb,ec,List.append_nil] using f.symm

theorem oriented (h : Layer l t a b c) (ht : t≠t⁻¹) :
    ((l++opp l).filter (fun x => decide (x^15=t))).Perm (orient a b) := by
  rw [List.filter_append]
  refine (h.filtered ht).append ?_
  have e : ((fun x => decide (x^15=t)) ∘ (Inv.inv : K → K))=
      (fun x => decide (x^15=t⁻¹)) := by
    funext x
    simp only [Function.comp_apply,inv_pow,inv_eq_iff_eq_inv]
  rw [opp,List.filter_map,e]
  exact (h.flip.filtered (by rw [inv_inv];exact ht.symm)).map _

end Layer
end Young320.Slice

-- MODULE: SliceMoment
namespace Young320.Slice
open Finset
variable {K : Type*} [Field K] {l a b c : List K} {x t : K} {n : ℕ}

structure Scene (l : List K) : Prop where
  nz : ∀ x∈l,x≠0
  len : l.length=6
  prod : l.prod=1
  trace : ts 1 l=0
  sep : ∀ x∈l,x⁻¹∈l → x=1
  slices : ∀ {a b c : List K} {t : K}, Layer l t a b c → t^7≠1 →
    ∀ j : ℕ, Nat.Coprime 15 j → ps j (orient a b)=0

theorem Layer.mem (h : Layer l t a b c) (hx : x∈a++b) : x∈l :=
  h.perm.mem_iff.mp (List.mem_append.mpr (.inl hx))

theorem Layer.mem_c (h : Layer l t a b c) (hx : x∈c) : x∈l :=
  h.perm.mem_iff.mp (List.mem_append.mpr (.inr hx))

theorem Layer.nz (h : Layer l t a b c) (hz : ∀ x∈l,x≠0) (hx : x∈orient a b) : x≠0 := by
  rcases List.mem_append.mp hx with p|p
  · exact hz _ (h.mem (List.mem_append.mpr (.inl p)))
  · exact fun e => hz _ (h.mem (List.mem_append.mpr (.inr (opp_mem.mp p)))) (by rw [e,inv_zero])

theorem Layer.occupied (h : Layer l t a b c) (hl : 0< a.length+b.length)
    (hz : ∀ x∈l,x≠0) : t≠0 := by
  obtain ⟨x,q,e⟩ := List.exists_cons_of_ne_nil (show orient a b≠[] by
    intro p;have u := orient_len a b;rw [p,List.length_nil] at u;omega)
  have hx : x∈orient a b := by rw [e];simp
  rw [←h.list x hx]
  exact pow_ne_zero _ (h.nz hz hx)

variable [DecidableEq K]

theorem Layer.support_eq (h : Layer l t a b c) (ht : t≠t⁻¹) :
    support (orient a b)=fiber (traceSet l) 15 t := by
  ext x
  rw [support_mem,fiber,mem_filter,traceSet,support_mem]
  by_cases e : x^15=t
  · have eq := (h.oriented ht).count_eq x
    rw [List.count_filter (by exact decide_eq_true e)] at eq
    rw [←eq]
    exact ⟨fun q => ⟨q,e⟩,fun q => q.1⟩
  · have hx : x∉orient a b := fun j => e (h.list x j)
    simp only [List.count_eq_zero.mpr hx,e,and_false]
    decide

variable [CharP K 2]
omit [DecidableEq K] in
theorem scene (ho : Odd n) (h6 : l.length=6) (hr : ∀ x∈l,x^n=1)
    (hpr : l.prod=1) (he : ∀ j : ℕ, n.Coprime j → (l.map (tr j)).sum=0)
    (hop : ∀ x∈l,x⁻¹∈l → x=1) : Scene l := by
  classical
  have hn : n≠0 := by obtain ⟨k,e⟩ := ho;omega
  have nz : ∀ x∈l,x≠0 := by
    intro x hx e
    have h := hr _ hx
    rw [e,zero_pow hn] at h
    exact zero_ne_one h
  refine ⟨nz,h6,hpr,he 1 (by simp),hop,?_⟩
  intro a b c t h ht j hj
  by_cases hl : 0< a.length+b.length
  · have ht' : t≠t⁻¹ :=
      fun e => ht (by rw [inv_fix (h.occupied hl nz) e.symm,one_pow])
    have q := slice_small ho h6 hr hpr he ht j hj
    rw [←h.support_eq ht',support_sum] at q
    exact q
  · have e := List.eq_nil_of_length_eq_zero (show (orient a b).length=0 by rw [orient_len];omega)
    rw [e,ps,List.map_nil,List.sum_nil]

omit [DecidableEq K] [CharP K 2] in
theorem Scene.inverse (hs : Scene l) (h : Layer l t a b c) (ht : t^7≠1)
    (j : ℕ) (hj : Nat.Coprime 15 j) : ps j (opp (orient a b))=0 := by
  rw [←ps_perm j (orient_flip a b)]
  exact hs.slices h.flip (by simpa only [inv_pow,ne_eq,inv_eq_one] using ht) _ hj

omit [DecidableEq K] [CharP K 2] in
theorem Scene.rest (hs : Scene l) (h : Layer l t a b c) (ht : t^7≠1) : ts 1 c=0 := by
  have g := h.trace 1
  rw [ts_ps 1 (orient a b),hs.inverse h ht 1 (by decide),hs.slices h ht 1 (by decide),
    hs.trace,zero_add,zero_add] at g
  exact g

end Young320.Slice

-- MODULE: SlicePick
namespace Young320.Slice
variable {K : Type*} [Field K] {l a b c : List K} {x y : K}

omit [Field K] in
theorem length_five (h : l.length=5) : ∃ a b c d e,l=[a,b,c,d,e] := by
  cases l with
  | nil => contradiction
  | cons a l =>
    obtain ⟨b,c,d,e,rfl⟩ := List.length_eq_four.mp (show l.length=4 by simpa using h)
    exact ⟨a,b,c,d,e,rfl⟩

variable [CharP K 2]

theorem sq_one (h : x^2=1) : x=1 := by
  have he : x^2=(1:K)^2 := by rw [h,one_pow]
  simpa only [sq_eq_sq_iff_eq_or_eq_neg,CharTwo.neg_eq,or_self] using he

theorem sum_zero (h : x+y=0) : x=y := by
  simpa only [CharTwo.neg_eq] using (add_eq_zero_iff_eq_neg.mp h)

theorem tr_zero (hx : x≠0) (h : tr 1 x=0) : x=1 := by
  have e : x⁻¹=x := by
    simp only [tr,pow_one] at h
    exact (sum_zero h).symm
  exact inv_fix hx e

theorem tr_pair (hs : Scene l) (hx : x∈l) (hy : y∈l)
    (h : tr 1 x+tr 1 y=0) : x=y := by
  have nx := hs.nz _ hx
  have ny := hs.nz _ hy
  have p : (x+y)*(1+x*y)=0 := by
    calc
      _ = x*y*(tr 1 x+tr 1 y) := by
        simp only [tr,pow_one,←one_div]
        field_simp
        ring
      _ = 0 := by rw [h,mul_zero]
  rcases mul_eq_zero.mp p with q|q
  · exact sum_zero q
  · have j : x⁻¹=y := unit_inv (sum_zero q).symm
    have f := hs.sep _ hx (by rw [j];exact hy)
    rw [←j,f,inv_one]

variable [DecidableEq K]
omit [CharP K 2] [Field K] in
theorem take_pair (h : 2≤ l.count x) : ∃ r,l.Perm (x::x::r) := by
  have g : x∈l.erase x := List.count_pos_iff.mp (by rw [List.count_erase_self];omega)
  exact ⟨_,(List.perm_cons_erase (List.count_pos_iff.mp (by omega : 0< l.count x))).trans
    ((List.perm_cons_erase g).cons _)⟩

omit [CharP K 2] [Field K] in
theorem pair_mod (x y : K) (l : List K) : (x::x::l).count y%2=l.count y%2 := by
  by_cases h : x=y
  · subst y
    simp only [List.count_cons,beq_self_eq_true,if_true]
    omega
  · rw [List.count_cons_of_ne h,List.count_cons_of_ne h]

theorem pick (hs : Scene l) (hne : ¬∀ z : K, Even (l.count z))
    (bad : ¬∀ z∈l,z^315=1) :
    ∃ x∈l,x^315≠1 ∧ x∈traceSet l := by
  by_contra! none
  have even : ∀ z∈l,z^315≠1 → l.count z%2=0 := by
    intro z hz b
    have no : z⁻¹∉l := fun g => b (by rw [hs.sep _ hz g,one_pow])
    have h := none z hz b
    rw [trace_mem,List.count_eq_zero.mpr no,add_zero] at h
    omega
  push Not at bad
  obtain ⟨x,hx,hb⟩ := bad
  obtain ⟨r,pr⟩ := take_pair (show 2≤ l.count x by
    have := even x hx hb
    have := List.count_pos_iff.mpr hx
    omega)
  have prod := pr.prod_eq.symm.trans hs.prod
  rw [List.prod_cons,List.prod_cons,←mul_assoc,←pow_two] at prod
  have b : ∃ y∈r, y^315≠1 := by
    by_contra! all
    have he := congrArg (fun z : K => z^315) prod
    simp only [mul_pow,prod_zero all,mul_one,one_pow] at he
    rw [←pow_mul,mul_comm (2:ℕ),pow_mul] at he
    exact hb (sq_one he)
  obtain ⟨y,hy,hyb⟩ := b
  have hy' : y∈l := pr.mem_iff.mpr (by simp [hy])
  obtain ⟨s,ps⟩ := take_pair (show 2≤ r.count y by
    have e := even y hy' hyb
    rw [pr.count_eq,pair_mod] at e
    have := List.count_pos_iff.mpr hy
    omega)
  have p := pr.trans ((ps.cons x).cons x)
  have l2 : s.length=2 := by
    have h := p.length_eq.symm.trans hs.len
    simp only [List.length_cons] at h
    omega
  obtain ⟨z,w,rfl⟩ := List.length_eq_two.mp l2
  have he := (ts_perm 1 p).symm.trans hs.trace
  simp only [ts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    ←add_assoc,CharTwo.add_self_eq_zero,zero_add] at he
  have e : z=w := tr_pair hs (p.mem_iff.mpr (by simp)) (p.mem_iff.mpr (by simp)) he
  subst w
  apply hne
  intro t
  rw [Nat.even_iff,p.count_eq,pair_mod,pair_mod,pair_mod]
  rfl

end Young320.Slice

-- MODULE: SliceBalance
namespace Young320.Slice
open Finset
variable {K : Type*} [Field K] {l a b c : List K} {x t : K}

theorem constant_prod {M : ℕ} (h : ∀ x∈l,x^M=t) : l.prod^M=t^l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons,mul_pow,h x (by simp),ih (fun y hy => h y (by simp [hy])),
      List.length_cons,pow_succ']

theorem ps_three (ha : a.length=3) (hz : ∀ x∈a,x≠0) :
    ps 3 a=(ps 1 a)^3-3*ps 1 a*a.prod*ps 1 (opp a)+3*a.prod := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp ha
  have hx := hz x (by simp)
  have hy := hz y (by simp)
  have hv := hz z (by simp)
  simp only [ps,opp,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.prod_cons,List.prod_nil,mul_one,add_zero,pow_one,←one_div]
  field_simp
  ring

variable [CharP K 2]

theorem triple_balance (ha : a.length=3) (hb : b.length=3)
    (hz : ∀ x∈a++b,x≠0) (hp : a.prod=b.prod)
    (h : ps 1 (a++b)=0) (hi : ps 1 (opp (a++b))=0) : ps 3 (a++b)=0 := by
  rw [ps_append] at h
  rw [opp_append,ps_append] at hi
  rw [ps_append,ps_three ha (fun x hx => hz _ (List.mem_append.mpr (.inl hx))),
    ps_three hb (fun x hx => hz _ (List.mem_append.mpr (.inr hx))),hp,
    sum_zero h,sum_zero hi,CharTwo.add_self_eq_zero]

omit [CharP K 2] in
theorem no21 (h : t^21≠1) : t≠1 ∧ t^3≠1 := by
  refine ⟨fun e => h (by rw [e,one_pow]),?_⟩
  exact fun e => h (by rw [show 21=3*7 by rfl,pow_mul,e,one_pow])

theorem tiny_order (h : t^21≠1) {m : ℕ} (hm : m≤6) (he : t^m=1) : m=0 ∨ m=5 := by
  obtain ⟨h1,h3⟩ := no21 h
  interval_cases m
  · exact .inl rfl
  · exact (h1 (by simpa using he)).elim
  · exact (h1 (sq_one he)).elim
  · exact (h3 he).elim
  · exact (h1 (sq_one (sq_one (by rw [←pow_mul];exact he)))).elim
  · exact .inr rfl
  · exact (h3 (sq_one (by rw [←pow_mul];exact he))).elim

theorem tiny_le (h : t^21≠1) (hz : t≠0) {i j : ℕ} (hij : i≤ j) (hn : i+j≤6)
    (he : t^i=t^j) : i=j ∨ (i=0∧j=5) := by
  have f : t^(j-i)=1 := by
    apply mul_left_cancel₀ (pow_ne_zero i hz)
    rw [←pow_add,Nat.add_sub_of_le hij,mul_one,he]
  have g := tiny_order h (by omega) f
  omega

theorem Layer.balance (h : Layer l t a b c) (ht : t^21≠1) (hz : t≠0)
    (hp : a.prod*b.prod=1) (hn : a.length+b.length≤6) :
    a.length=b.length ∨ (a.length=0∧b.length=5) ∨ (a.length=5∧b.length=0) := by
  have q := congrArg (fun x : K => x^15) hp
  simp only [mul_pow,constant_prod h.pos,constant_prod h.neg,inv_pow,one_pow] at q
  have g := eq_inv_of_mul_eq_one_left q
  rw [inv_inv] at g
  rcases le_total a.length b.length with e|e
  · exact (tiny_le ht hz e hn g).imp_right Or.inl
  · have t := tiny_le ht hz e (by omega) g.symm
    omega

theorem ps_zero (he : Even a.length) : ps 0 a=0 := by
  induction a using List.twoStepInduction with
  | nil => simp [ps]
  | singleton a => simp at he
  | cons_cons x y l ih =>
    have e : Even l.length := by rw [Nat.even_iff] at *;simp only [List.length_cons] at he;omega
    simp only [ps,List.map_cons,List.sum_cons,pow_zero,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
    simpa only [ps,pow_zero] using ih e

theorem ps_square (a : List K) (j : ℕ) : ps (j*2) a=(ps j a)^2 := by
  induction a with
  | nil => simp [ps]
  | cons x l ih =>
    simp only [ps,List.map_cons,List.sum_cons,pow_mul] at ih ⊢
    rw [ih,Newton.sq]

variable [DecidableEq K]

theorem short_even (ha : a.length≤6) (he : Even a.length) (hz : ∀ x∈a,x≠0)
    (h1 : ps 1 a=0) (hi : ps 1 (opp a)=0) (h3 : a.length=6 → ps 3 a=0) :
    ∀ x, Even (a.count x) := by
  have e (i : ℕ) (h : i+2≤ a.length) : ps i a=0 := by
    have h' : i≤4 := by omega
    interval_cases i
    · exact ps_zero he
    · exact h1
    · rw [show 2=1*2 from rfl,ps_square,h1,zero_pow (by decide)]
    · apply h3
      rw [Nat.even_iff] at he
      omega
    · rw [show 4=1*2*2 from rfl,ps_square,ps_square,h1,zero_pow (by decide),zero_pow (by decide)]
  refine Newton.all_even a hz ?_
  intro j hj
  rw [support_sum]
  cases j with
  | zero => simpa only [ps,opp,List.map_map,Function.comp_def,pow_one,pow_zero,mul_one] using hi
  | succ j =>
    obtain ⟨k,hk⟩ := support_size a
    have eq : (a.map (fun u => u⁻¹*u^(j+1)))=a.map (fun u => u^j) := by
      apply List.map_congr_left
      intro u hu
      rw [pow_succ',inv_mul_cancel_left₀ (hz _ hu)]
    rw [eq]
    exact e j (by omega)

end Young320.Slice

-- MODULE: SliceSize
namespace Young320.Slice
variable {K : Type*} [Field K] [CharP K 2] {a b c l : List K} {x t : K}

omit [CharP K 2] in
theorem bad7 (ht : t^21≠1) : t^7≠1 :=
  fun e => ht (by rw [show 21=7*3 by rfl,pow_mul,e,one_pow])

theorem Layer.six (h : Layer l t a b c) (hs : Scene l) (ht : t^21≠1)
    (hm : (orient a b).length=6) : ps 3 (orient a b)=0 := by
  rw [orient_len] at hm
  have le := h.len.trans hs.len
  have e := List.eq_nil_of_length_eq_zero (show c.length=0 by omega)
  have pr := h.prod.trans hs.prod
  rw [e,List.prod_nil,mul_one] at pr
  have bb := h.balance ht (h.occupied (by omega) hs.nz) pr (by omega)
  have p : a.prod=(opp b).prod := by rw [opp_prod];exact eq_inv_of_mul_eq_one_left pr
  exact triple_balance (by omega) (by rw [opp_length];omega)
    (fun x hx => h.nz hs.nz hx) p (hs.slices h (bad7 ht) 1 (by decide))
    (hs.inverse h (bad7 ht) 1 (by decide))

omit [CharP K 2] in
theorem singleton_zero (h : a.length=1) (hs : ps 1 a=0) (nz : ∀ x∈a,x≠0) : False := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
  exact nz _ (by exact List.mem_singleton.mpr rfl) (by simpa [ps] using hs)

theorem Layer.single_rest (h : Layer l t a b c) (hs : Scene l) (ht : t^7≠1)
    (hc : c.length=1) : c=[1] := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hc
  have e := hs.rest h ht
  exact congrArg (fun z => [z]) (tr_zero (hs.nz x (h.mem_c (by simp))) (by simpa [ts] using e))

theorem Layer.five (h : Layer l t a b c) (hs : Scene l) (ht : t^21≠1)
    (hm : a.length+b.length=5) :
    c=[1] ∧ ((a.length=5∧b=[]) ∨ (b.length=5∧a=[])) := by
  have le := h.len.trans hs.len
  have e := h.single_rest hs (bad7 ht) (by omega)
  have pr := h.prod.trans hs.prod
  rw [e,List.prod_cons,List.prod_nil,mul_one,mul_one] at pr
  have bb := h.balance ht (h.occupied (by omega) hs.nz) pr (by omega)
  refine ⟨e,?_⟩
  simp only [←List.length_eq_zero_iff]
  omega

variable [DecidableEq K]

theorem Layer.sizes (h : Layer l t a b c) (hs : Scene l) (ht : t^21≠1)
    (hx : x∈traceSet l) (he : x^15=t) : a.length+b.length=3 ∨ a.length+b.length=5 := by
  have le := h.len.trans hs.len
  have hn : ∀ z∈orient a b,z≠0 := fun _ hz => h.nz hs.nz hz
  have h0 := hs.slices h (bad7 ht) 1 (by decide)
  have h1 : (orient a b).length≠1 := fun e => singleton_zero e h0 hn
  have tx : t≠0 := by
    rw [←he]
    apply pow_ne_zero
    rcases trace_contained l x hx with q|q
    · exact hs.nz x q
    · exact fun ex => hs.nz _ q (by rw [ex,inv_zero])
  have ht' : t≠t⁻¹ := fun e => (no21 ht).1 (inv_fix tx e.symm)
  have odd : ¬Even (orient a b).length := by
    intro e
    have hc : (orient a b).length≤6 := by rw [orient_len];omega
    have q := short_even hc e hn h0 (hs.inverse h (bad7 ht) 1 (by decide)) (h.six hs ht) x
    have hx' : x∈support (orient a b) := by rw [h.support_eq ht'];exact Finset.mem_filter.mpr ⟨hx,he⟩
    rw [support_mem] at hx'
    rw [Nat.even_iff] at q
    omega
  rw [orient_len,Nat.even_iff] at odd
  rw [orient_len] at h1
  omega

end Young320.Slice

-- MODULE: SliceTilt
namespace Young320.Slice
variable {K : Type*} [Field K] {x y z t r : K} {a b l : List K}

/-- Flag true means the center is inverted, not the two other entries. -/
def trio (z r : K) (neg : Bool) : List K := [if neg then z⁻¹ else z,z*r,z/r]

def Tilt (a : List K) : Prop := ∃ z r neg, a.Perm (trio z r neg) ∧ z≠0 ∧ z^105≠1 ∧ r^3=1 ∧ r≠1

def Duet (a : List K) : Prop := ∃ x, a.Perm [x,x,1]

theorem Tilt.perm (h : Tilt a) (p : b.Perm a) : Tilt b := by
  obtain ⟨z,r,n,hp,e⟩ := h
  exact ⟨z,r,n,p.trans hp,e⟩

variable [CharP K 2]

theorem cycle_formula (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (h : x+y+z=0) (hi : x⁻¹+y⁻¹+z⁻¹=0) :
    ∃ r, y=x*r ∧ z=x/r ∧ r^3=1 ∧ r≠1 := by
  have p : x*y+x*z+y*z=0 := by
    calc
      _ = (x⁻¹+y⁻¹+z⁻¹)*(x*y*z) := by simp only [←one_div];field_simp;ring
      _ = 0 := by rw [hi,zero_mul]
  have q : x^2=y*z := by
    have j : x^2+y*z=0 := by
      calc
        _ = x*(x+y+z)-(x*y+x*z+y*z)+2*(y*z) := by ring
        _ = 0 := by rw [h,p,mul_zero,sub_zero,show (2:K)=0 by simpa using CharP.cast_eq_zero K 2,zero_mul,zero_add]
    exact sum_zero j
  have y3 : y^3=x^3 := by
    apply sub_eq_zero.mp
    calc
      _ = (y-x)*(x^2+x*y+y^2) := by ring
      _ = (y-x)*(y*(x+y+z)) := by rw [q];ring
      _ = 0 := by rw [h,mul_zero,mul_zero]
  refine ⟨y/x,by rw [mul_div_cancel₀ _ hx],?_,?_,?_⟩
  · field_simp
    first | exact q | exact q.symm | rw [q];ring
  · rw [div_pow,y3,div_self (pow_ne_zero _ hx)]
  · intro e
    have j := (div_eq_one_iff_eq hx).mp e
    rw [j,CharTwo.add_self_eq_zero,zero_add] at h
    exact hz h

theorem cycle_entry (hz : ∀ w∈[x,y,z],w≠0)
    (h : ps 1 [x,y,z]=0) (hi : ps 1 (opp [x,y,z])=0) :
    ∃ r, y=x*r ∧ z=x/r ∧ r^3=1 ∧ r≠1 := by
  simp only [ps,opp,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    pow_one,←add_assoc] at h hi
  exact cycle_formula (hz x (by simp)) (hz y (by simp)) (hz z (by simp)) h hi

theorem short_tilt (ha : a.length+b.length=3) (hb : b.length≤1)
    (ht : t^7≠1) (hm : ∀ x∈orient a b,x^15=t) (hn : ∀ x∈orient a b,x≠0)
    (h : ps 1 (orient a b)=0) (hi : ps 1 (opp (orient a b))=0) : Tilt (a++b) := by
  rcases Nat.eq_zero_or_pos b.length with l|l
  · obtain rfl := List.eq_nil_of_length_eq_zero l
    obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp (show a.length=3 by simpa using ha)
    obtain ⟨r,ey,ez,hr,hr1⟩ := cycle_entry (x:=x) (y:=y) (z:=z) hn h hi
    have m := hm x (by exact List.mem_cons_self)
    refine ⟨x,r,false,?_,hn x (by exact List.mem_cons_self),?_,hr,hr1⟩
    · rw [ey,ez];exact List.Perm.refl _
    · rw [show 105=15*7 by rfl,pow_mul,m]
      exact ht
  · obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show b.length=1 by omega)
    obtain ⟨y,z,rfl⟩ := List.length_eq_two.mp (show a.length=2 by simp only [List.length_cons,List.length_nil] at ha;omega)
    have p : [u⁻¹,y,z].Perm (orient [y,z] [u]) := List.perm_append_comm (l₁:=[u⁻¹]) (l₂:=[y,z])
    have f : ∀ x∈[u⁻¹,y,z],x≠0 := fun x hx => hn x (p.mem_iff.mp hx)
    have j := (ps_perm 1 p).trans h
    have k := (ps_perm 1 (p.map Inv.inv)).trans hi
    obtain ⟨r,ey,ez,hr,hr1⟩ := cycle_entry f j k
    have m := hm u⁻¹ (p.mem_iff.mp (by simp))
    refine ⟨u⁻¹,r,true,?_,f _ (by exact List.mem_cons_self),?_,hr,hr1⟩
    · simp only [trio,ite_true,inv_inv,ey,ez]
      exact List.perm_append_comm (l₁:=[u⁻¹*r,u⁻¹/r]) (l₂:=[u])
    · rw [show 105=15*7 by rfl,pow_mul,m]
      exact ht

theorem to_tilt (ha : a.length+b.length=3)
    (ht : t^7≠1) (hm : ∀ x∈orient a b,x^15=t) (hn : ∀ x∈orient a b,x≠0)
    (h : ps 1 (orient a b)=0) (hi : ps 1 (opp (orient a b))=0) : Tilt (a++b) := by
  by_cases hb : b.length≤1
  · exact short_tilt ha hb ht hm hn h hi
  have p := orient_flip a b
  have h0 : ∀ x∈orient b a,x⁻¹∈orient a b := fun _ hx => opp_mem.mp (p.mem_iff.mp hx)
  apply Tilt.perm _ List.perm_append_comm
  refine short_tilt (by omega) (by omega) (t:=t⁻¹) (by simpa only [inv_pow,ne_eq,inv_eq_one] using ht)
    ?_ ?_ ((ps_perm 1 p).trans hi) ?_
  · intro x hx
    rw [←hm _ (h0 _ hx),inv_pow,inv_inv]
  · intro x hx e
    exact hn _ (h0 _ hx) (by rw [e,inv_zero])
  · exact (ps_perm 1 (p.map Inv.inv)).trans ((congrArg (ps 1) (opp_opp _)).trans h)

end Young320.Slice

-- MODULE: SliceRest
namespace Young320.Slice

variable {K : Type*} [Field K] {l a b c d e f : List K} {t u : K}

def Family (l : List K) : Prop :=
  ∃ a c : List K,l.Perm (a++c) ∧ Tilt a ∧ (Tilt c ∨ Duet c)

theorem impossible_three (ht : t^3≠1) (hz : t≠0) {p q : ℕ} (hn : p+q=3)
    (he : t^p=t^q) : False := by
  have h1 : t≠1 := fun e => ht (by rw [e,one_pow])
  have h2 : t^2≠t := fun e => h1 (mul_left_cancel₀ hz (by rw [←sq,e,mul_one]))
  have h : p≤3 := by omega
  interval_cases p
  · rw [show q=3 by omega,pow_zero] at he;exact ht he.symm
  · rw [show q=2 by omega,pow_one] at he;exact h2 he.symm
  · rw [show q=1 by omega,pow_one] at he;exact h2 he
  · rw [show q=0 by omega,pow_zero] at he;exact ht he

theorem Layer.outside (h : Layer l t a b c) (hs : Scene l)
    (ht : t^21≠1) (hm : a.length+b.length=3) : ∃ y∈c,y^105≠1 := by
  by_contra! all
  have hp := h.prod.trans hs.prod
  have x := congrArg (fun z => z^105) hp
  change (a.prod*b.prod*c.prod)^105=1^105 at x
  rw [mul_pow,prod_zero all,mul_one,one_pow,show 105=15*7 by rfl,pow_mul,mul_pow,
    constant_prod h.pos,constant_prod h.neg,mul_pow,inv_pow,inv_pow] at x
  have g := eq_inv_of_mul_eq_one_left x
  rw [inv_inv,←pow_mul,←pow_mul,mul_comm a.length,mul_comm b.length,pow_mul,pow_mul] at g
  exact impossible_three (t:=t^7) (by rw [←pow_mul];exact ht)
    (pow_ne_zero _ (h.occupied (by omega) hs.nz)) hm g

theorem Layer.next (h : Layer l t a b c) (k : Layer c u d e f)
    (h0 : u≠t) (h1 : u≠t⁻¹) : Layer l u d e (f++(a++b)) := by
  refine ⟨?_,k.pos,k.neg,?_⟩
  · rw [←List.append_assoc]
    exact (k.perm.append_right _).trans (List.perm_append_comm.trans h.perm)
  · intro x hx
    rcases List.mem_append.mp hx with j|j
    · exact k.out x j
    rcases List.mem_append.mp j with j|j
    · rw [h.pos x j];exact ⟨h0.symm,fun e => h1 (inv_eq_iff_eq_inv.mpr e).symm⟩
    · rw [h.neg x j];exact ⟨h1.symm,fun e => h0 (inv_inj.mp e).symm⟩

variable [CharP K 2]

theorem Layer.tilt (h : Layer l t a b c) (hs : Scene l)
    (ht : t^7≠1) (hm : a.length+b.length=3) : Tilt (a++b) :=
  to_tilt hm ht h.list (fun _ hx => h.nz hs.nz hx)
    (hs.slices h ht 1 (by decide)) (hs.inverse h ht 1 (by decide))

theorem Layer.rest_three (h : Layer l t a b c) (hs : Scene l)
    (ht : t^21≠1) (hm : a.length+b.length=3) : Tilt c ∨ Duet c := by
  obtain ⟨y,hy,ey⟩ := h.outside hs ht hm
  let u := y^15
  have hu : u^7≠1 := by unfold u;rw [←pow_mul];exact ey
  obtain ⟨d,e,f,k⟩ := Layer.build c u
  have a0 := h.out y hy
  have q := h.next k a0.1 a0.2
  have m := h.len.trans hs.len
  have sz := k.len
  have j : 0< d.length+e.length := by
    by_contra! h0
    have hd : d=[] := List.eq_nil_of_length_eq_zero (by omega)
    have he : e=[] := List.eq_nil_of_length_eq_zero (by omega)
    have v := k.perm.mem_iff.mpr hy
    simp only [hd,he,List.nil_append] at v
    exact (k.out y v).1 rfl
  have s : d.length+e.length≠1 := by
    intro r
    exact singleton_zero (by rw [orient_len,r]) (hs.slices q hu 1 (by decide))
      (fun _ hx => q.nz hs.nz hx)
  by_cases p : d.length+e.length=3
  · have f0 := List.eq_nil_of_length_eq_zero (show f.length=0 by omega)
    have pp := k.perm
    rw [f0,List.append_nil] at pp
    exact .inl ((q.tilt hs hu p).perm pp.symm)
  right
  obtain ⟨z,ef⟩ := List.length_eq_one_iff.mp (show f.length=1 by omega)
  have hv := hs.rest h (bad7 ht)
  have htr := k.trace 1
  rw [ts_ps 1 (orient d e),hs.slices q hu 1 (by decide),hs.inverse q hu 1 (by decide),
    zero_add,zero_add,hv,ef] at htr
  have hz := tr_zero (hs.nz z (q.mem_c (List.mem_append.mpr (.inl (by rw [ef];simp)))))
    (by simpa only [ts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using htr)
  obtain ⟨v,w,hvw⟩ := List.length_eq_two.mp (show (d++e).length=2 by rw [List.length_append];omega)
  have hh := (ts_perm 1 k.perm).trans hv
  rw [hvw,ef] at hh
  change ts 1 [v,w,z]=0 at hh
  simp only [ts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hh htr
  rw [htr,add_zero] at hh
  have vw := tr_pair hs (x:=v) (y:=w) (q.mem (by rw [hvw];simp)) (q.mem (by rw [hvw];simp)) hh
  have pp := k.perm.symm
  rw [hvw,ef,hz,vw] at pp
  exact ⟨w,pp⟩

theorem Layer.family_three (h : Layer l t a b c) (hs : Scene l)
    (ht : t^21≠1) (hm : a.length+b.length=3) : Family l :=
  ⟨a++b,c,h.perm.symm,h.tilt hs (bad7 ht) hm,h.rest_three hs ht hm⟩

end Young320.Slice

-- MODULE: SliceQuint
namespace Young320.Slice
variable {K : Type*} [Field K]

def e2 (a b c d e : K) := (a*b+a*c+b*c)+(a+b+c)*(d+e)+d*e
def e3 (a b c d e : K) := a*b*c+(a*b+a*c+b*c)*(d+e)+(a+b+c)*d*e
def e4 (a b c d e : K) := a*b*c*(d+e)+(a*b+a*c+b*c)*d*e

theorem expand5 (z a b c d e : K) :
    (z+a)*(z+b)*(z+c)*(z+d)*(z+e)=
    z^5+(a+b+c+d+e)*z^4+e2 a b c d e*z^3+e3 a b c d e*z^2+e4 a b c d e*z+a*b*c*d*e := by
  unfold e2 e3 e4
  ring

theorem newton5 (a b c d e : K) :
    a^3+b^3+c^3+d^3+e^3=(a+b+c+d+e)^3-3*(a+b+c+d+e)*e2 a b c d e+3*e3 a b c d e := by
  unfold e2 e3
  ring

theorem four_rev {a b c d e : K} (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0) (he : e≠0) :
    e4 a b c d e=(a⁻¹+b⁻¹+c⁻¹+d⁻¹+e⁻¹)*(a*b*c*d*e) := by
  unfold e4
  simp only [←one_div]
  field_simp
  ring

variable [CharP K 2] {a : List K} {A B t : K}

def Q5 (a : List K) (A B : K) : Prop := ∀ x∈a, x^5=A*x^3+B*x^2+1

theorem quint (h : a.length=5) (hz : ∀ x∈a,x≠0)
    (hp : a.prod=1) (hs : ps 1 a=0) (hi : ps 1 (opp a)=0) :
    ∃ A B, Q5 a A B ∧ ps 3 a=B := by
  obtain ⟨a,b,c,d,e,rfl⟩ := length_five h
  simp only [ps,opp,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    pow_one,←add_assoc,List.prod_cons,List.prod_nil,mul_one,←mul_assoc] at hp hs hi ⊢
  refine ⟨e2 a b c d e,e3 a b c d e,?_,?_⟩
  · have h4 := four_rev (hz a (by simp)) (hz b (by simp)) (hz c (by simp))
      (hz d (by simp)) (hz e (by simp))
    rw [hi,zero_mul] at h4
    intro x hx
    have g := expand5 x a b c d e
    rw [hs,zero_mul,add_zero,h4,zero_mul,add_zero,hp] at g
    apply sum_zero
    rw [←add_assoc,←add_assoc,←g]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp [CharTwo.add_self_eq_zero]
  · have t3 : (3:K)=1 := by rw [show (3:K)=1+1+1 by ring,CharTwo.add_self_eq_zero,zero_add]
    rw [newton5,hs,zero_pow (by decide),mul_zero,zero_mul,sub_zero,zero_add,t3,one_mul]

theorem Q5.reverse (h : Q5 a A B) (hz : ∀ x∈a,x≠0) : Q5 (opp a) B A := by
  intro x hx
  have r := opp_mem.mp hx
  have e := h _ r
  have nx : x≠0 := fun ex => hz _ r (by rw [ex,inv_zero])
  simp only [←one_div] at e
  have j := congrArg (fun z => z*x^5) e
  field_simp at j
  apply sum_zero
  calc
    _ = x^5+B*x^3+A*x^2+1 := by ring
    _ = x^2*(A+x*B+x^3)+1 := by ring
    _ = 1+1 := by rw [←j]
    _ = 0 := CharTwo.add_self_eq_zero 1

omit [CharP K 2] in
theorem Q5.ps (h : Q5 a A B) (j : ℕ) :
    Slice.ps (5+j) a=A*Slice.ps (3+j) a+B*Slice.ps (2+j) a+Slice.ps j a := by
  unfold Slice.ps
  rw [←List.sum_map_mul_left,←List.sum_map_mul_left,←List.sum_map_add,←List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [pow_add,h x hx,pow_add,pow_add]
  ring

theorem Q5.vanish (h : Q5 a A B) (h1 : Slice.ps 1 a=0) (h7 : Slice.ps 7 a=0) :
    A*Slice.ps 5 a=0 := by
  have h2 : Slice.ps 2 a=0 := by rw [show 2=1*2 from rfl,ps_square,h1,zero_pow (by decide)]
  have h4 : Slice.ps 4 a=0 := by rw [show 4=2*2 from rfl,ps_square,h2,zero_pow (by decide)]
  have e := h.ps 2
  change Slice.ps 7 a=A*Slice.ps 5 a+B*Slice.ps 4 a+Slice.ps 2 a at e
  rw [h7,h4,h2,mul_zero,add_zero,add_zero] at e
  exact e.symm

omit [CharP K 2] in
theorem inv_fifth (ht : ∀ x∈a,x^15=t) (hz : ∀ x∈a,x≠0) :
    ps 10 a=t*ps 5 (opp a) := by
  rw [ps,ps,opp,List.map_map,←List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply,inv_pow]
  rw [←ht _ hx,show 15=10+5 from rfl,pow_add,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (hz _ hx)),mul_one]

theorem quint_ab (ht : ∀ x∈a,x^15=t) (ht1 : t≠1) (hz : ∀ x∈a,x≠0)
    (ha : a.length=5) (h : Q5 a A B) (h3 : ps 3 a=B) (p : ps 1 a=0) (q : ps 1 (opp a)=0)
    (p7 : ps 7 a=0) (q7 : ps 7 (opp a)=0) : A*B=1 := by
  have h2 : ps 2 a=0 := by rw [show 2=1*2 from rfl,ps_square,p,zero_pow (by decide)]
  have h0 : ps 0 a=1 := by
    obtain ⟨a,b,c,d,e,rfl⟩ := length_five ha
    simp only [ps,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pow_zero,add_zero,
      CharTwo.add_self_eq_zero]
  have e := h.ps 0
  simp only [h3,h2,h0,mul_zero,add_zero] at e
  by_contra hn
  have n : ps 5 a≠0 := by rw [e];exact fun j => hn (sum_zero j)
  have ea := (mul_eq_zero.mp (h.vanish p p7)).resolve_right n
  have r : ps 5 (opp a)≠0 := by
    intro eq
    have v := inv_fifth ht hz
    rw [show 10=5*2 by rfl,ps_square,eq,mul_zero] at v
    exact n (eq_zero_of_pow_eq_zero v)
  have eb := (mul_eq_zero.mp ((h.reverse hz).vanish q q7)).resolve_right r
  obtain ⟨x,u,v,w,y,rfl⟩ := length_five ha
  have x5 := h x (by simp)
  rw [ea,eb,zero_mul,zero_mul,add_zero,zero_add] at x5
  apply ht1
  rw [←ht x (by simp),show 15=5*3 from rfl,pow_mul,x5,one_pow]

open Finset Polynomial

theorem quint_repeat (ha : a.length=5) (h : Q5 a A B) (hab : A*B=1) :
    ∃ x r,a.Perm (x::x::r) := by
  classical
  let f := a.toFinset.filter (fun x => x^2=A)
  have h1 : f.card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have e : x^2=y^2 := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    simpa only [sq_eq_sq_iff_eq_or_eq_neg,CharTwo.neg_eq,or_self] using e
  have h2 : (nthRootsFinset 3 B).card≤3 := by
    unfold nthRootsFinset
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots 3 B)
  have hu : a.toFinset ⊆ f ∪ nthRootsFinset 3 B := by
    intro x hx
    have e : (x^2+A)*(x^3+B)=0 := by
      calc
        _ = x^5+(A*x^3+B*x^2+A*B) := by ring
        _ = 0 := by rw [hab,h x (List.mem_toFinset.mp hx),CharTwo.add_self_eq_zero]
    rcases mul_eq_zero.mp e with g|g
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx,sum_zero g⟩))
    · exact mem_union.mpr (.inr ((mem_nthRootsFinset (by decide) _).mpr (sum_zero g)))
  have hc := (card_le_card hu).trans (card_union_le _ _)
  by_cases nd : a.Nodup
  · rw [List.toFinset_card_of_nodup nd,ha] at hc
    omega
  · rw [List.nodup_iff_count] at nd
    push Not at nd
    obtain ⟨x,hx⟩ := nd
    exact ⟨x,take_pair hx⟩

end Young320.Slice

-- MODULE: SliceFans
namespace Young320.Slice
variable {K : Type*} [Field K] [CharP K 2] {l a b c : List K} {x t : K}

theorem Layer.unanimous (h : Layer l t a [] [1]) (hs : Scene l) (ht : t^7≠1)
    (hm : a.length=5) : Family l := by
  have hp := h.prod.trans hs.prod
  simp at hp
  have zero : orient a ([] : List K)=a := by simp [orient,opp]
  have p (j : ℕ) (hj : Nat.Coprime 15 j) : ps j a=0 := by
    rw [←zero];exact hs.slices h ht j hj
  have q (j : ℕ) (hj : Nat.Coprime 15 j) : ps j (opp a)=0 := by
    rw [←zero];exact hs.inverse h ht j hj
  have hz : ∀ x∈a,x≠0 := fun _ hx => hs.nz _ (h.mem (List.mem_append.mpr (.inl hx)))
  obtain ⟨A,B,g,v⟩ := quint hm hz hp (p 1 (by decide)) (q 1 (by decide))
  have r := quint_ab h.pos (fun e => ht (by rw [e,one_pow])) hz hm g v
    (p 1 (by decide)) (q 1 (by decide)) (p 7 (by decide)) (q 7 (by decide))
  obtain ⟨x,s,es⟩ := quint_repeat hm g r
  have sl : s.length=3 := by
    have e := es.length_eq.symm.trans hm
    simp only [List.length_cons] at e
    omega
  have pos : ∀ y∈s,y∈a := fun _ hy => es.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
  have p1 := (ps_perm 1 es).symm.trans (p 1 (by decide))
  have q1 := (ps_perm 1 (es.map Inv.inv)).symm.trans (q 1 (by decide))
  simp only [ps,List.map_cons, List.sum_cons,←add_assoc,CharTwo.add_self_eq_zero,zero_add] at p1 q1
  have m : orient s ([] : List K)=s := by simp [orient,opp]
  have til : Tilt s := by
    have v : Tilt (s++[]) := to_tilt (by simp [sl]) ht
      (by rw [m]; exact fun y hy => h.pos _ (pos _ hy))
      (by rw [m]; exact fun y hy => hz _ (pos _ hy))
      (by rw [m];exact p1) (by rw [m];exact q1)
    simpa only [List.append_nil] using v
  refine ⟨s,[x,x,1],?_,til,.inr ⟨x,List.Perm.refl _⟩⟩
  have e := h.perm.symm
  rw [List.append_nil] at e
  have j : (x::x::s).Perm (s++[x,x]) := List.perm_append_comm (l₁:=[x,x]) (l₂:=s)
  have f := e.trans ((es.trans j).append_right [1])
  rw [List.append_assoc] at f
  exact f

theorem Layer.family_five (h : Layer l t a b c) (hs : Scene l) (ht : t^21≠1)
    (hm : a.length+b.length=5) : Family l := by
  obtain ⟨rfl,ha|hb⟩ := h.five hs ht hm
  · obtain ⟨ha,rfl⟩ := ha
    exact h.unanimous hs (bad7 ht) ha
  · obtain ⟨hb,rfl⟩ := hb
    exact h.flip.unanimous hs (by simpa only [inv_pow,ne_eq,inv_eq_one] using bad7 ht) hb

theorem Scene.classify [DecidableEq K] (hs : Scene l) (hne : ¬∀ z : K, Even (l.count z)) :
    (∀ z∈l,z^315=1) ∨ Family l := by
  by_cases h : ∀ z∈l,z^315=1
  · exact .inl h
  right
  obtain ⟨x,_,hb,hx⟩ := pick hs hne h
  obtain ⟨a,b,c,v⟩ := Layer.build l (x^15)
  have ht : (x^15)^21≠1 := by rw [←pow_mul];exact hb
  rcases v.sizes hs ht hx rfl with j|j
  · exact v.family_three hs ht j
  · exact v.family_five hs ht j

end Young320.Slice

-- MODULE: SliceModes
namespace Young320.Slice
variable {K : Type*} [Field K] {a b l : List K} {x y z r s : K} {n : ℕ}

def modes (l : List K) (z r : K) : Prop :=
  l.Perm (trio (z^2) r false ++ [(z^3)⁻¹,(z^3)⁻¹,1]) ∨
  l.Perm (trio (z^2) r true ++ [z⁻¹,z⁻¹,1]) ∨
  l.Perm (trio z r false ++ trio ((z^3)⁻¹) r true)

def Param (l : List K) (n : ℕ) : Prop :=
  ∃ z r, z^n=1 ∧ r^3=1 ∧ r≠1 ∧ modes l z r

theorem third_nz (h : r^3=1) : r≠0 := by
  intro e;rw [e,zero_pow (by decide)] at h;exact zero_ne_one h

theorem third_roots (h : r^3=1) (h1 : r≠1) (hs : s^3=1) :
    s=1 ∨ s=r ∨ s=r⁻¹ := by
  have e : r^2+r+1=0 := by
    apply (mul_eq_zero.mp (show (r-1)*(r^2+r+1)=0 by
      rw [show (r-1)*(r^2+r+1)=r^3-1 by ring,h,sub_self])).resolve_left (sub_ne_zero.mpr h1)
  have f : r⁻¹=r^2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [←pow_succ',h]
  have q : (s-1)*(s-r)*(s-r⁻¹)=0 := by
    rw [f]
    calc
      _ = s^3-1-(s-1)*s*(r^2+r+1)+(s-1)*(r^3-1) := by ring
      _ = 0 := by rw [h,hs,e,sub_self,mul_zero,mul_zero,sub_zero,add_zero]
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using q

theorem trio_prod (hz : z≠0) (hr : r^3=1) (f : Bool) :
    (trio z r f).prod=if f then z else z^3 := by
  have hn := third_nz hr
  cases f <;> simp only [trio,Bool.false_eq_true,ite_false,ite_true,List.prod_cons,
    List.prod_nil,mul_one,←one_div] <;> field_simp

theorem trio_reorder (hr : r^3=1) (hr1 : r≠1) (hs : s^3=1) (hs1 : s≠1)
    (z : K) (f : Bool) : (trio z s f).Perm (trio z r f) := by
  rcases (third_roots hr hr1 hs).resolve_left hs1 with e|e
  · rw [e]
  · simp only [trio,e,div_eq_mul_inv,inv_inv]
    exact (List.Perm.swap _ _ _).cons _

theorem third_mem (hx : x≠0) (hr : r^3=1) (hr1 : r≠1) (h : (x*y)^3=1) :
    y∈trio x⁻¹ r false := by
  simp only [trio,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false]
  rcases third_roots hr hr1 h with e|e|e
  · exact .inl (unit_inv e).symm
  · exact .inr (.inl (by rw [←e,inv_mul_cancel_left₀ hx]))
  · right;right
    rw [div_eq_mul_inv,←e,inv_mul_cancel_left₀ hx]

theorem center_root {f : Bool} (h : ∀ v∈trio z r f,v^n=1) : z^n=1 := by
  cases f
  · exact h z List.mem_cons_self
  · have e := h z⁻¹ List.mem_cons_self
    rwa [inv_pow,inv_eq_one] at e

theorem duet_false (hn : z^n=1) (hm : x^n=1)
    (hp : z^3*(x*x)=1) (hr : r^3=1) (hr1 : r≠1)
    (hl : l.Perm (trio z r false ++ [x,x,1])) : Param l n := by
  let w := (z*x)⁻¹
  have hw : w^n=1 := by rw [show w=(z*x)⁻¹ from rfl,inv_pow,mul_pow,hn,hm,one_mul,inv_one]
  have e : w^2=z := by
    unfold w
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_left
    rw [show z*(z*x)^2=z^3*(x*x) by ring,hp]
  have f : (w^3)⁻¹=x := by
    unfold w
    rw [inv_pow,inv_inv,show (z*x)^3=x*(z^3*(x*x)) by ring,hp,mul_one]
  refine ⟨w,r,hw,hr,hr1,.inl ?_⟩
  rw [e,f]
  exact hl

theorem duet_true (hm : x^n=1)
    (hp : z*(x*x)=1) (hr : r^3=1) (hr1 : r≠1)
    (hl : l.Perm (trio z r true ++ [x,x,1])) : Param l n := by
  have e : (x⁻¹)^2=z := by
    rw [inv_pow,pow_two]
    exact (eq_inv_of_mul_eq_one_left hp).symm
  refine ⟨x⁻¹,r,by rw [inv_pow,hm,inv_one],hr,hr1,.inr (.inl ?_)⟩
  rw [e,inv_inv]
  exact hl

theorem tour (hs : Scene l) (nl : ∀ v∈l,v^n=1) (hz : z≠0) (hy : y≠0)
    (hz1 : z^105≠1) (hr : r^3=1) (hr1 : r≠1)
    (i j : Bool) (hl : l.Perm (trio z r i ++ trio y r j)) : Param l n := by
  have pr := hl.prod_eq.symm.trans hs.prod
  rw [List.prod_append,trio_prod hz hr,trio_prod hy hr] at pr
  have z0 : z^n=1 := center_root (f:=i) (r:=r) fun v hv =>
    nl v (hl.mem_iff.mpr (List.mem_append.mpr (.inl hv)))
  have y0 : y^n=1 := center_root (f:=j) (r:=r) fun v hv =>
    nl v (hl.mem_iff.mpr (List.mem_append.mpr (.inr hv)))
  have zn : z≠1 := fun e => hz1 (by rw [e,one_pow])
  cases i <;> cases j <;> simp only [ite_true,Bool.false_eq_true,ite_false] at pr
  · exfalso
    apply zn (hs.sep z (hl.mem_iff.mpr (List.mem_append.mpr (.inl List.mem_cons_self))) ?_)
    have h : (y⁻¹*z⁻¹)^3=1 := by rw [←mul_inv_rev,inv_pow,mul_pow,pr,inv_one]
    have a := third_mem (inv_ne_zero hy) hr hr1 h
    rw [inv_inv] at a
    exact hl.mem_iff.mpr (List.mem_append.mpr (.inr a))
  · refine ⟨z,r,z0,hr,hr1,.inr (.inr ?_)⟩
    rw [unit_inv pr]
    exact hl
  · refine ⟨y,r,y0,hr,hr1,.inr (.inr ?_)⟩
    rw [unit_inv ((mul_comm _ _).trans pr)]
    exact hl.trans List.perm_append_comm
  · exfalso
    have e := hs.sep z⁻¹ (hl.mem_iff.mpr (List.mem_append.mpr (.inl List.mem_cons_self)))
      (hl.mem_iff.mpr (List.mem_append.mpr (.inr (by rw [←unit_inv pr];exact List.mem_cons_self))))
    exact zn (inv_eq_one.mp e)

theorem Family.param (hs : Scene l) (nl : ∀ v∈l,v^n=1) (h : Family l) : Param l n := by
  obtain ⟨a,b,p,⟨z,r,i,u,hz,hz1,hr,hr1⟩,h⟩ := h
  rcases h with ⟨y,s,j,v,hy,_,he,he1⟩|⟨x,v⟩
  · exact tour hs nl hz hy hz1 hr hr1 i j
      (p.trans (u.append (v.trans (trio_reorder hr hr1 he he1 _ _))))
  · have hl := p.trans (u.append v)
    have z0 : z^n=1 := center_root (f:=i) (r:=r) fun v hv =>
      nl v (hl.mem_iff.mpr (List.mem_append.mpr (.inl hv)))
    have x0 : x^n=1 := nl x (hl.mem_iff.mpr (List.mem_append.mpr (.inr List.mem_cons_self)))
    have pr := hl.prod_eq.symm.trans hs.prod
    rw [List.prod_append,trio_prod hz hr] at pr
    simp only [List.prod_cons,List.prod_nil,mul_one] at pr
    cases i
    · exact duet_false z0 x0 pr hr hr1 hl
    · exact duet_true x0 pr hr hr1 hl

theorem Scene.final [DecidableEq K] [CharP K 2] (hs : Scene l) (nl : ∀ v∈l,v^n=1)
    (ne : ¬∀ z, Even (l.count z)) : (∀ z∈l,z^315=1) ∨ Param l n :=
  (hs.classify ne).imp_right (Family.param hs nl)

end Young320.Slice

-- MODULE: WideRead
namespace Young320.Wide
variable {R : Type} [Field R]
def liftD (x : R) : Dual R := ⟨x,x⁻¹⟩
def read (s r : R) (a : Letter) : R := a.x.val s r 1/s^3
def Valid (a : Letter) : Prop := a.x.e+a.y.e=6 ∧ 3∣a.x.f+a.y.f
instance (a : Letter) : Decidable (Valid a) := by unfold Valid;infer_instance

theorem read_rel {a : Letter} {s r : R} (hs : s≠0) (hr : r^3=1) (h : Valid a) :
    Rel s r 1 3 a (liftD (read s r a)) := by
  have h1 : a.x.val s r 1*a.y.val s r 1=s^3*s^3 := by
    obtain ⟨q,hq⟩ := h.2
    unfold M.val
    rw [pow_one,pow_one,mul_mul_mul_comm,←pow_add,←pow_add,h.1,hq,pow_mul,hr,
        one_pow,mul_one,←pow_add]
  have hs3 : s^3≠0 := pow_ne_zero _ hs
  have h2 : a.x.val s r 1 ≠ 0 := fun e => (mul_ne_zero hs3 hs3)
    (h1.symm.trans (by rw [e,zero_mul]))
  constructor
  · change a.x.val s r 1=(s^1)^3*(a.x.val s r 1/s^3)
    rw [pow_one,mul_div_cancel₀ _ hs3]
  · change a.y.val s r 1=(s^1)^3*(a.x.val s r 1/s^3)⁻¹
    rw [pow_one,inv_div,←mul_div_assoc]
    exact (eq_div_iff h2).mpr ((mul_comm _ _).trans h1)

theorem mode_data {l : List R} {s r : R} (hs : s≠0) (hr : r^3=1)
    (h : Slice.modes l s r) :
    ∃ L : List Letter, First L ∧ (∀ a∈L, Valid a) ∧ l.Perm (L.map (read s r)) := by
  have hi : r⁻¹=r^2 := inv_eq_of_mul_eq_one_right (by rw [←pow_succ',hr])
  rcases h with h|h|h
  · refine ⟨modeOne,firstOne,by decide,?_⟩
    refine h.trans (List.Perm.of_eq ?_)
    simp only [modeOne,slot,read,M.val,List.map_cons,List.map_nil,Slice.trio,
      Bool.false_eq_true,ite_false,List.cons_append,List.nil_append,List.cons.injEq,
      pow_one,pow_zero,mul_one,div_eq_mul_inv,hi]
    refine ⟨?_,?_,?_,?_,?_,?_,trivial⟩ <;> field_simp
  · refine ⟨modeTwo,firstTwo,by decide,?_⟩
    refine h.trans (List.Perm.of_eq ?_)
    simp only [modeTwo,slot,read,M.val,List.map_cons,List.map_nil,Slice.trio,
      ite_true,List.cons_append,List.nil_append,List.cons.injEq,pow_one,pow_zero,
      mul_one,div_eq_mul_inv,hi]
    refine ⟨?_,?_,?_,?_,?_,?_,trivial⟩ <;> field_simp
  · refine ⟨modeThree,firstThree,by decide,?_⟩
    refine h.trans (List.Perm.of_eq ?_)
    simp only [modeThree,slot,read,M.val,List.map_cons,List.map_nil,Slice.trio,
      Bool.false_eq_true,ite_false,ite_true,List.cons_append,List.nil_append,List.cons.injEq,
      pow_one,pow_zero,mul_one,div_eq_mul_inv,hi]
    refine ⟨?_,?_,?_,?_,?_,?_,trivial⟩ <;> field_simp

omit [Field R] in
theorem get_perm {l : List R} {L : List Letter} {f : Letter → R} (h : l.Perm (L.map f)) :
    ∃ m : List Letter, l=m.map f ∧ m.Perm L := by
  exact Eq.mpr (congrFun (congrFun (List.eq_map_comp_perm f) l) L) h

theorem mode_pick {s r p q u v w y : R} (hs : s≠0) (hr : r^3=1)
    (h : Slice.modes [p,q,u,v,w,y] s r) (hp : p≠v) (hq : q≠w) (hu : u≠y) :
    ∃ (L : List Letter) (a b c x j z : Letter), First L ∧ [a,b,c,x,j,z].Perm L ∧
       a≠x ∧ b≠j ∧ c≠z ∧
       Rel s r 1 3 a (liftD p) ∧ Rel s r 1 3 b (liftD q) ∧ Rel s r 1 3 c (liftD u) ∧
       Rel s r 1 3 x (liftD v) ∧ Rel s r 1 3 j (liftD w) ∧ Rel s r 1 3 z (liftD y) := by
  obtain ⟨L,hL,hvalid,hp'⟩ := mode_data hs hr h
  obtain ⟨m,e,hperm⟩ := get_perm hp'
  rcases m with _|⟨a,m⟩
  · simp at e
  rcases m with _|⟨b,m⟩
  · simp at e
  rcases m with _|⟨c,m⟩
  · simp at e
  rcases m with _|⟨x,m⟩
  · simp at e
  rcases m with _|⟨j,m⟩
  · simp at e
  rcases m with _|⟨z,_|⟨k,m⟩⟩
  · simp at e
  case cons.cons => simp at e
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at e
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
  refine ⟨L,a,b,c,x,j,z,hL,hperm,fun e => hp (congrArg _ e),fun e => hq (congrArg _ e),
    fun e => hu (congrArg _ e), ?_,?_,?_,?_,?_,?_⟩
  all_goals exact read_rel hs hr (hvalid _ (hperm.mem_iff.mp (by simp)))
end Young320.Wide

-- MODULE: Canon
namespace Young320.Fixed
open Young320.Wide
def canon : List (List ℕ) := [
  [0,3,3,6,99,204],
  [0,3,207,213,261,261],
  [0,3,108,153,153,213],
  [0,15,45,45,90,120],
  [0,15,15,30,75,180],
  [0,15,120,135,135,225],
  [0,21,21,42,63,168],
  [0,21,189,231,252,252],
  [0,21,126,126,126,231],
  [0,21,21,126,210,252],
  [21,21,21,63,84,105],
  [21,21,42,147,189,210],
  [21,63,105,105,105,231],
  [21,63,84,126,126,210],
  [15,15,90,105,135,270],
  [45,90,105,105,105,180],
  [0,21,84,105,147,273],
  [3,9,96,108,201,213],
  [15,30,45,105,195,240],
  [15,30,90,120,135,240],
  [21,45,63,90,180,231],
  [21,42,63,126,147,231],
  [0,1,1,2,103,208],
  [0,1,106,156,156,211],
  [0,5,5,10,95,200],
  [0,5,110,150,150,215],
  [0,7,7,14,91,196],
  [0,7,112,147,147,217],
  [0,35,35,35,70,140],
  [0,35,105,105,140,245],
  [1,3,102,106,207,211],
  [5,15,90,110,195,215],
  [7,21,84,112,189,217],
  [7,63,105,112,126,217]]

def F {R : Type} [Field R] (s : R) (a b c x y z : ℕ) (d : R) : R :=
  eqn d (liftD (s^a)) (liftD (s^b)) (liftD (s^c))
    (liftD (s^x)) (liftD (s^y)) (liftD (s^z))

theorem canon_bound : ∀ L ∈ canon, ∀ a ∈ L, a<315 := by decide
end Young320.Fixed

-- MODULE: Transfer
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

-- MODULE: Cyclotomic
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

-- MODULE: SliceLift
namespace Young320.Transport
open Slice

variable {F K : Type*} [Field F] [Field K] {n : ℕ}
  {f : F → K} (h : Transport n f) (hn : n≠0) {x y z r t : F} {a b : List F}

theorem nth_pow (hx : x^n=1) (j : ℕ) : (x^j)^n=1 := by
  rw [←pow_mul,mul_comm j n,pow_mul,hx,one_pow]

theorem third_pow (h3 : 3∣n) (hr : r^3=1) : r^n=1 := by
  obtain ⟨j,rfl⟩ := h3
  rw [pow_mul,hr,one_pow]

include h in
theorem inject {x y : F} (hx : x^n=1) (hy : y^n=1) (he : f x=f y) : x=y :=
  Classical.byContradiction fun ne => h.sep hx hy ne he

include h hn

theorem one : f 1=1 := by
  have nz : f 1≠0 := by
    intro e
    have q := h.roots (one_pow n)
    rw [e,zero_pow hn] at q
    exact zero_ne_one q
  simpa only [div_one,div_self nz] using h.div (one_pow n) (one_pow n)

theorem inv (hx : x^n=1) : f x⁻¹=(f x)⁻¹ := by
  simpa only [one_div,h.one hn] using h.div (one_pow n) hx

theorem pw (hx : x^n=1) (j : ℕ) : f (x^j)=f x^j := by
  induction j with
  | zero => rw [pow_zero,pow_zero,h.one hn]
  | succ j ih => rw [pow_succ,h.mul (nth_pow hx j) hx,ih,←pow_succ]

theorem reflect (hx : x^n=1) {j : ℕ} (hm : f x^j=1) : x^j=1 := by
  apply h.inject (nth_pow hx j) (one_pow n)
  rw [h.pw hn hx,h.one hn,hm]

theorem lift (ht : IsPrimitiveRoot t n) {w : K} (hw : w^n=1) : ∃ x : F,x^n=1 ∧ f x=w := by
  have hi : IsPrimitiveRoot (f t) n :=
    ⟨h.roots ht.pow_eq_one,fun j hj => ht.dvd_of_pow_eq_one j (h.reflect hn ht.pow_eq_one hj)⟩
  let _ : NeZero n := ⟨hn⟩
  obtain ⟨i,_,e⟩ := hi.eq_pow_of_pow_eq_one hw
  exact ⟨t^i,nth_pow ht.pow_eq_one i,(h.pw hn ht.pow_eq_one i).trans e⟩

omit hn in
theorem perm (ha : ∀ v∈a,v^n=1) (hb : ∀ v∈b,v^n=1)
    (he : (a.map f).Perm (b.map f)) : a.Perm b := by
  classical
  apply List.perm_iff_count.mpr
  intro v
  by_cases hv : v^n=1
  · rw [←h.count ha hv,←h.count hb hv,he.count_eq]
  · rw [List.count_eq_zero.mpr (fun e => hv (ha _ e)),List.count_eq_zero.mpr (fun e => hv (hb _ e))]

theorem trio_map (hz : z^n=1) (hr : r^n=1) (i : Bool) :
    (trio z r i).map f=trio (f z) (f r) i := by
  cases i <;> simp only [trio,List.map_cons,List.map_nil,Bool.false_eq_true,ite_false,ite_true,
    h.inv hn hz,h.mul hz hr,h.div hz hr]

theorem modes_lift (ht : IsPrimitiveRoot t n) (h3 : 3∣n) (ha : ∀ v∈a,v^n=1)
    (hm : Param (a.map f) n) : Param a n := by
  obtain ⟨z,r,hz,h3r,hr1,p⟩ := hm
  obtain ⟨x,hx,rfl⟩ := h.lift hn ht hz
  obtain ⟨y,hy,rfl⟩ := h.lift hn ht (third_pow h3 h3r)
  refine ⟨x,y,hx,h.reflect hn hy h3r,fun e => hr1 (by rw [e,h.one hn]),?_⟩
  have hx3 := nth_pow hx 3
  have hx2 := nth_pow hx 2
  have hx3' : ((x^3)⁻¹)^n=1 := by rw [inv_pow,hx3,inv_one]
  rcases p with j|j|j
  · left
    apply h.perm ha
    · intro v hv
      simp only [trio,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,
        Bool.false_eq_true,ite_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hx2,hx3',mul_pow,div_pow,hy]
    · rw [List.map_append,h.trio_map hn hx2 hy,List.map_cons,List.map_cons,List.map_cons,List.map_nil,
        h.one hn,h.inv hn hx3,h.pw hn hx 3,h.pw hn hx 2]
      exact j
  · right;left
    apply h.perm ha
    · intro v hv
      simp only [trio,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,ite_true] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hx2,hx,mul_pow,div_pow,inv_pow,hy]
    · rw [List.map_append,h.trio_map hn hx2 hy,List.map_cons,List.map_cons,List.map_cons,List.map_nil,
        h.one hn,h.inv hn hx,h.pw hn hx 2]
      exact j
  · right;right
    apply h.perm ha
    · intro v hv
      simp only [trio,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,
        Bool.false_eq_true,ite_false,ite_true] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hx,hx3,hx3',mul_pow,div_pow,hy]
    · rw [List.map_append,h.trio_map hn hx hy,h.trio_map hn hx3' hy,h.inv hn hx3,h.pw hn hx 3]
      exact j

end Young320.Transport

-- MODULE: FixedTrace
namespace Young320.Fixed
open Slice

variable {K : Type*} [Field K] [CharP K 2]

/-- Exclude opposite exponents within one half even when a root
    occurs twice, using the characteristic-two four-root identity. -/
theorem one_side {x y z a b c : K}
    (hp : x*y*z*(a*b*c)=1)
    (he : tr 1 x+tr 1 y+tr 1 z+(tr 1 a+tr 1 b+tr 1 c)=0)
    (h : ∀ u ∈ [x,y,z], ∀ v ∈ [a,b,c], u*v≠1) :
    [x,y,z].Pairwise (fun r s => r*s≠1) := by
  have main (r s t : K) (e : r*s*t=x*y*z)
      (e' : tr 1 r+tr 1 s+tr 1 t=tr 1 x+tr 1 y+tr 1 z)
      (ht : t∈[x,y,z]) : r*s≠1 := by
    apply not_op_pair r s t a b c
    · rw [e,←hp];ring
    · rw [e',←he];ring
    · exact h t ht a (by simp)
    · exact h t ht b (by simp)
    · exact h t ht c (by simp)
  have xy := main x y z rfl rfl (by simp)
  have xz := main x z y (by ring) (by ring) (by simp)
  have yz := main y z x (by ring) (by ring) (by simp)
  simp [List.pairwise_cons,xy,xz,yz]

theorem both_sides {x y z a b c : K}
    (hp : x*y*z*(a*b*c)=1)
    (he : tr 1 x+tr 1 y+tr 1 z+(tr 1 a+tr 1 b+tr 1 c)=0)
    (h : ∀ u ∈ [x,y,z], ∀ v ∈ [a,b,c], u*v≠1) :
    [x,y,z,a,b,c].Pairwise (fun r s => r*s≠1) := by
  change ([x,y,z] ++ [a,b,c]).Pairwise (fun r s => r*s≠1)
  exact List.pairwise_append.mpr ⟨one_side hp he h,
    one_side ((mul_comm _ _).trans hp) ((add_comm _ _).trans he)
      (fun v hv u hu e => h u hu v hv ((mul_comm _ _).trans e)),h⟩

omit [CharP K 2] in
theorem powers_prod (u : K) (l : List ℕ) :
    (l.map (fun i => u^i)).prod=u^l.sum := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons,List.prod_cons,List.sum_cons,pow_add,ih]

theorem fixed_data {N : ℕ} (hn : N≠0)
    {x y z a b c : K}
    (hx : x^N=1) (hy : y^N=1) (hz : z^N=1)
    (ha : a^N=1) (hb : b^N=1) (hc : c^N=1)
    (hxy : x≠y) (hyz : y≠z) (hzx : z≠x)
    (hab : a≠b) (hbc : b≠c) (hca : c≠a)
    (hrxy : a^2/x≠b^2/y) (hryz : b^2/y≠c^2/z) (hrzx : c^2/z≠a^2/x)
    (he : ∀ k : ℕ, N.Coprime k → leading (x^k) (y^k) (z^k) (a^k) (b^k) (c^k)=0)
    {u : K} (hu : IsPrimitiveRoot u 315) {l : List ℕ}
    (hl : l.map (fun j => u^j)=[L x a b c,L y b c a,L z c a b,R x a b c,R y b c a,R z c a b]) :
    l.sum%315=0 ∧ l.Pairwise (fun a b => (a+b)%315≠0) ∧
    ∀ j : ℕ, Nat.Coprime 315 j → (l.map (fun a => (u^j)^a+((u^j)^a)⁻¹)).sum=0 := by
  have nz {d : K} (e : d^N=1) : d≠0 := by
    intro h; rw [h,zero_pow hn] at e; exact zero_ne_one e
  have nx := nz hx
  have ny := nz hy
  have nz' := nz hz
  have na := nz ha
  have nb := nz hb
  have nc := nz hc
  have hp := prod_six nx ny nz' na nb nc
  have ht := leading_sum nx ny nz' na nb nc 1 (he 1 (Nat.coprime_one_right _))
  refine ⟨?_,?_,?_⟩
  · apply Nat.mod_eq_zero_of_dvd
    apply (hu.pow_eq_one_iff_dvd _).mp
    rw [←powers_prod,hl]
    simpa only [List.prod_cons,List.prod_nil,mul_one,mul_assoc] using hp
  · have hpair : (l.map (fun j => u^j)).Pairwise (fun a b => a*b≠1) := by
      rw [hl]
      apply both_sides hp ht
      intro s hs t h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs h
      rcases hs with rfl|rfl|rfl <;> rcases h with rfl|rfl|rfl
      · exact cross_self nx na nb nc hbc
      · exact cross_next nx ny na nb nc hrxy
      · exact cross_prev nx nz' na nb nc hzx.symm
      · exact cross_prev ny nx nb nc na hxy.symm
      · exact cross_self ny nb nc na hca
      · exact cross_next ny nz' nb nc na hryz
      · exact cross_next nz' nx nc na nb hrzx
      · exact cross_prev nz' ny nc na nb hyz.symm
      · exact cross_self nz' nc na nb hab
    rw [List.pairwise_map] at hpair
    apply hpair.imp
    intro i j h e
    exact h (by rw [←pow_add]; exact (hu.pow_eq_one_iff_dvd _).mpr (Nat.dvd_of_mod_eq_zero e))
  · intro j hj
    have sm : Small N 315 1 := by
      intro p h _ h₁
      have := h.two_le
      omega
    obtain ⟨b',hb'⟩ := step hn (by decide : 0<315) sm hj
    let k := j+315*b'
    have hk : N.Coprime k := by simpa only [Nat.mul_zero,Nat.add_zero,k] using hb' 0 (by decide)
    have hsum : ((l.map (fun j => u^j)).map (tr k)).sum=0 := by
      rw [hl]
      simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using
        leading_sum nx ny nz' na nb nc k (he k hk)
    have hk' : u^k=u^j := by unfold k;rw [pow_add,pow_mul,hu.pow_eq_one,one_pow,mul_one]
    have eq (i : ℕ) : tr k (u^i)=(u^j)^i+((u^j)^i)⁻¹ := by
      have hi : (u^i)^k=(u^j)^i := by rw [←pow_mul,Nat.mul_comm,pow_mul,hk']
      rw [tr,inv_pow,hi]
    simpa only [List.map_map,Function.comp_def,eq] using hsum

end Young320.Fixed

namespace Young320.Fixed

/-- The six raw parameters yield a primitive characteristic-two trace
    law, with exponent sum zero and no pair of opposite exponents. -/
theorem trace_law {n : ℕ} (ho : Odd n) {t T x y z a b c : ℂ}
    (ht : t^n=1) (hT : T^n=1) (hne : t≠T)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1)
    (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hxy : x≠y) (hyz : y≠z) (hzx : z≠x)
    (hab : a≠b) (hbc : b≠c) (hca : c≠a)
    (hrxy : a^2/x≠b^2/y) (hryz : b^2/y≠c^2/z) (hrzx : c^2/z≠a^2/x)
    (he : raw (t+T) x y z a b c=0)
    {s : ℂ} (hs : IsPrimitiveRoot s 315) {l : List ℕ}
    (hl : l.map (fun j => s^j)=[L x a b c,L y b c a,L z c a b,R x a b c,R y b c a,R z c a b]) :
    l.sum%315=0 ∧ l.Pairwise (fun a b => (a+b)%315≠0) ∧
    ∃ u : AlgebraicClosure (ZMod 2), IsPrimitiveRoot u 315 ∧
      ∀ j : ℕ, Nat.Coprime 315 j → (l.map (fun a => (u^j)^a+((u^j)^a)⁻¹)).sum=0 := by
  let N := 315*n
  have hN : Odd N := (show Odd (315:ℕ) from ⟨157,rfl⟩).mul ho
  have nn : N≠0 := by obtain ⟨k,hk⟩ := hN;omega
  obtain ⟨f,h⟩ := cyc_transport hN
  have up {d : ℂ} (hd : d^n=1) : d^N=1 := by
    unfold N
    rw [Nat.mul_comm,pow_mul,hd,one_pow]
  have hsN : s^N=1 := by unfold N;rw [pow_mul,hs.pow_eq_one,one_pow]
  have hu : IsPrimitiveRoot (f s) 315 := by
    refine ⟨?_,fun j hj => hs.dvd_of_pow_eq_one j (h.reflect nn hsN hj)⟩
    rw [←h.pw nn hsN,hs.pow_eq_one,h.one nn]
  have hmap : l.map (fun j => (f s)^j)=
      [L (f x) (f a) (f b) (f c), L (f y) (f b) (f c) (f a), L (f z) (f c) (f a) (f b),
       R (f x) (f a) (f b) (f c), R (f y) (f b) (f c) (f a), R (f z) (f c) (f a) (f b)] := by
    have h₀ := congrArg (List.map f) hl
    simpa only [List.map_map,Function.comp_def,h.pw nn hsN,List.map_cons,List.map_nil,
      h.mapL (up hx) (up ha) (up hb) (up hc), h.mapL (up hy) (up hb) (up hc) (up ha),
      h.mapL (up hz) (up hc) (up ha) (up hb), h.mapR (up hx) (up ha) (up hb) (up hc),
      h.mapR (up hy) (up hb) (up hc) (up ha), h.mapR (up hz) (up hc) (up ha) (up hb)] using h₀
  have r {i j : ℂ} (hi : i^n=1) (hj : j^n=1) : (j^2/i)^N=1 := by
    rw [div_pow,←pow_mul,Nat.mul_comm,pow_mul,up hj,one_pow,up hi,div_one]
  have hr {i j k w : ℂ} (hi : i^n=1) (hj : j^n=1) (hk : k^n=1) (hw : w^n=1)
      (hd : j^2/i ≠ w^2/k) : (f j)^2/f i ≠ (f w)^2/f k := by
    rw [←h.refl (up hi) (up hj),←h.refl (up hk) (up hw)]
    exact h.sep (r hi hj) (r hk hw) hd
  have key := fixed_data nn (h.roots (up hx)) (h.roots (up hy)) (h.roots (up hz))
    (h.roots (up ha)) (h.roots (up hb)) (h.roots (up hc))
    (h.sep (up hx) (up hy) hxy) (h.sep (up hy) (up hz) hyz) (h.sep (up hz) (up hx) hzx)
    (h.sep (up ha) (up hb) hab) (h.sep (up hb) (up hc) hbc) (h.sep (up hc) (up ha) hca)
    (hr hx ha hy hb hrxy) (hr hy hb hz hc hryz) (hr hz hc hx ha hrzx)
    (h.raw_pow (up ht) (up hT) hne (up hx) (up hy) (up hz) (up ha) (up hb) (up hc) he)
    hu hmap
  exact ⟨key.1,key.2.1,f s,hu,key.2.2⟩

end Young320.Fixed

-- MODULE: FixedGoal
namespace Young320.Fixed

def Canonical : Prop := ∀ [DecidableEq ℂ] (w : List ℂ), w.length=6 →
    (∀ x∈w, x^315=1) → (∃ x∈w, x≠1) → (¬∀ x : ℂ, Even (w.count x)) →
    (∀ {s : ℂ} (_hs : IsPrimitiveRoot s 315) {l : List ℕ} (_hl : l.map (fun j => s^j)=w),
     l.sum%315=0 ∧ l.Pairwise (fun a b => (a+b)%315≠0) ∧
     ∃ u : AlgebraicClosure (ZMod 2), IsPrimitiveRoot u 315 ∧
       ∀ j : ℕ, Nat.Coprime 315 j → (l.map (fun a => (u^j)^a+((u^j)^a)⁻¹)).sum=0) →
    ∃ s : ℂ, IsPrimitiveRoot s 315 ∧ ∃ L∈canon, ∃ m : List ℕ,
      m.Perm L ∧ m.map (fun a=>s^a)=w
end Young320.Fixed

-- MODULE: CanonLift
namespace Young320.Fixed
open Wide

/-- A power-only presentation of the six-input polynomial allows
    integral-adjoin descent, including all formal inverse terms. -/
def lift315 {A : Type} [CommRing A] (s : A) (i : ℕ) : Dual A :=
  ⟨s^i,(s^i)^314⟩

theorem lift315_eq {K : Type} [Field K] {s : K} (h : s^315=1) (i : ℕ) :
    lift315 s i=liftD (s^i) := by
  have e : (s^i)^314 = (s^i)⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [←pow_succ',show 314+1=(315:ℕ) by decide,←pow_mul,Nat.mul_comm,pow_mul,h,one_pow]
  simp only [lift315,liftD,e]

def canon315 {A : Type} [CommRing A] (s : A) (a b c x y z j : ℕ) :=
  eqn ((lift315 s j).x+(lift315 s j).y)
    (lift315 s a) (lift315 s b) (lift315 s c) (lift315 s x) (lift315 s y) (lift315 s z)

theorem canon315_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (s : A) (a b c x y z j : ℕ) :
    f (canon315 s a b c x y z j)=canon315 (f s) a b c x y z j := by
  simp only [canon315,map_eqn,lift315,Dual.map,map_pow,map_add]

theorem canon315_eq {K : Type} [Field K] {s : K} (h : s^315=1) (a b c x y z j : ℕ) :
    canon315 s a b c x y z j=F s a b c x y z (s^j+(s^j)⁻¹) := by
  simp only [canon315,F,lift315_eq h]
  rfl

theorem transport_zero {K : Type} [Field K] {s : ℂ} {u : K}
    (hs : IsPrimitiveRoot s 315) (hu : IsPrimitiveRoot u 315) (a b c x y z j : ℕ)
    (he : F s a b c x y z (s^j+(s^j)⁻¹)=0) : F u a b c x y z (u^j+(u^j)⁻¹)=0 := by
  let A := Algebra.adjoin ℤ ({s} : Set ℂ)
  let S : A := ⟨s, Algebra.self_mem_adjoin_singleton ℤ s⟩
  let ι : A →+* ℂ := A.val.toRingHom
  have hi : ι S=s := rfl
  have inj : Function.Injective ι := fun _ _ h => Subtype.ext h
  obtain ⟨ψ,hψ⟩ := sendRoot (by decide : 0<315) hs u hu
  change ψ S=u at hψ
  have h : canon315 S a b c x y z j=0 := by
    apply inj
    rw [canon315_map,hi,map_zero,canon315_eq hs.pow_eq_one,he]
  rw [←canon315_eq hu.pow_eq_one,←hψ,←canon315_map,h,map_zero]

theorem transport_ne {s : ℂ} {u : ZMod 631} [Fact (Nat.Prime 631)]
    (hs : IsPrimitiveRoot s 315) (hu : IsPrimitiveRoot u 315) (a b c x y z j : ℕ)
    (hne : F u a b c x y z (u^j+(u^j)⁻¹)≠0) : F s a b c x y z (s^j+(s^j)⁻¹)≠0 :=
  fun h => hne (transport_zero hs hu a b c x y z j h)

end Young320.Fixed

-- MODULE: Tau315
namespace Young320.Wide
open Finset

/-- Simultaneously avoid the nonunit classes for three cyclotomic
    exponents. Only the prime factors of n outside 315 require work. -/
theorem units315 {n : ℕ} (ho : Odd n) : ∃ l : ℕ, n.Coprime l ∧
    ∀ i : ℕ, i≤2 → n.Coprime (1+315*(l*i)) := by
  have hn : n≠0 := by obtain ⟨t,ht⟩ := ho;omega
  let s := n.primeFactors.filter fun p => ¬p∣315
  let m := ∏ p ∈ s, p
  have hc : Nat.Coprime 315 m := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hp,hm⟩ := mem_filter.mp hp
    exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr hm).symm
  obtain ⟨b,hb,hbm⟩ := Nat.chineseRemainder hc 0 1
  obtain ⟨u,hu⟩ := Nat.modEq_zero_iff_dvd.mp hb
  obtain ⟨l,hl,hlm⟩ := Nat.chineseRemainder hc 1 u
  have h₁ : 315*l ≡ 1 [MOD m] := by
    rw [hu] at hbm
    exact (hlm.mul_left 315).trans hbm
  have hm (p : ℕ) (hp : p.Prime) (pn : p∣n) (p₀ : ¬p∣315) : p∣m :=
    Finset.dvd_prod_of_mem (fun i => i) (mem_filter.mpr ⟨hp.mem_primeFactors pn hn,p₀⟩ : p∈s)
  refine ⟨l,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp pn pd
    apply hp.not_dvd_one
    by_cases pu : p∣315
    · exact (hl.dvd_iff pu).mp pd
    · exact (h₁.dvd_iff (hm p hp pn pu)).mp (dvd_mul_of_dvd_right pd _)
  · intro i hi
    apply Nat.coprime_of_dvd
    intro p hp pn pd
    by_cases pu : p∣315
    · exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left pu (l*i))).mpr pd)
    have he : 1+315*(l*i) ≡ 1+i [MOD m] := by
      simpa only [Nat.mul_assoc,one_mul] using (h₁.mul_right i).add_left 1
    have pp := (he.dvd_iff (hm p hp pn pu)).mp pd
    have h₃ : p≤3 := (Nat.le_of_dvd (by omega : 0<1+i) pp).trans (by omega)
    exact pu (dvd_trans (Slice.small3 ho p hp pn (by omega)) (by decide : 3∣315))

/-- Equality of traces has only the two reciprocal branches. -/
theorem trace315_branches {x y : ℂ} (hx : x≠0) (hy : y≠0)
    (he : x+x⁻¹=y+y⁻¹) : x=y ∨ x*y=1 := by
  have h : (x-y)*(x*y-1)=0 := by
    calc
      _ = (x+x⁻¹-(y+y⁻¹))*(x*y) := by field_simp; ring
      _ = 0 := by rw [he,sub_self,zero_mul]
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp

theorem traces315_ne {n : ℕ} (ho : Odd n) (h3 : 3∣n)
    {t : ℂ} (ht : IsPrimitiveRoot t n) (hne : t^315≠1)
    {l i j : ℕ} (hl : n.Coprime l) (hij : i< j) (hj : j≤2) :
    t^(1+315*(l*i))+(t^(1+315*(l*i)))⁻¹ ≠
    t^(1+315*(l*j))+(t^(1+315*(l*j)))⁻¹ := by
  have hn : 0< n := by obtain ⟨m,h⟩ := ho;omega
  have h0 := ht.ne_zero hn.ne'
  intro h
  rcases trace315_branches (pow_ne_zero _ h0) (pow_ne_zero _ h0) h with h|h
  · have e : 1+315*(l*j) = (1+315*(l*i))+315*(l*(j-i)) := by
      rw [Nat.add_assoc,←Nat.mul_add,←Nat.mul_add,Nat.add_sub_of_le hij.le]
    rw [e,pow_add t (1+315*(l*i))] at h
    have hp : t^(315*(l*(j-i))) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero (1+315*(l*i)) h0)
      rw [mul_one]
      exact h.symm
    have hc : n.Coprime (j-i) := by
      rcases show j-i=1 ∨ j-i=2 by omega with h₁|h₂
      · rw [h₁];exact Nat.coprime_one_right _
      · rw [h₂];exact ho.coprime_two_right
    apply hne
    exact (ht.pow_eq_one_iff_dvd 315).mpr
      ((hl.mul_right hc).dvd_of_dvd_mul_right ((ht.pow_eq_one_iff_dvd _).mp hp))
  · rw [←pow_add] at h
    have he := dvd_trans h3 ((ht.pow_eq_one_iff_dvd _).mp h)
    omega

end Young320.Wide

namespace Young320.Wide

/-- The equation in the trace variable is genuinely of degree at most two. -/
theorem quadratic315 (a b c x y z : Dual ℂ) :
    ∃ f g h : ℂ, ∀ d : ℂ, eqn d a b c x y z=f*d^2-g*d+h := by
  let u := a.prod x.flip
  let v := b.prod y.flip
  let w := c.prod z.flip
  refine ⟨A u (a.prod x)+A v (b.prod y)+A w (c.prod z),
    B u (a.prod x) v w+B v (b.prod y) w u+B w (c.prod z) u v,
    C u (a.prod x) v w+C v (b.prod y) w u+C w (c.prod z) u v,?_⟩
  intro d
  simp only [eqn,piece,u,v,w]
  ring

theorem quadratic_three315 {f g h x y z : ℂ}
    (h₁ : f*x^2-g*x+h=0) (h₂ : f*y^2-g*y+h=0) (h₃ : f*z^2-g*z+h=0)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (d : ℂ) : f*d^2-g*d+h=0 := by
  have slope (s : ℂ) (hs : f*s^2-g*s+h=0) (hne : x≠s) : f*(x+s)=g := by
    apply sub_eq_zero.mp
    have hz : (x-s)*(f*(x+s)-g)=0 := by
      calc
        _ = (f*x^2-g*x+h)-(f*s^2-g*s+h) := by ring
        _ = 0 := by rw [h₁,hs,sub_zero]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  have hfy := slope y h₂ hxy
  have hfz := slope z h₃ hxz
  have hf : f=0 := by
    have eq : f*(y-z)=0 := by
      rw [show y-z=(x+y)-(x+z) by ring,mul_sub,hfy,hfz,sub_self]
    exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr hyz)
  have hg : g=0 := by rw [←hfy,hf,zero_mul]
  simpa only [hf,hg,zero_mul,sub_zero,zero_add] using h₁

/-- A cyclotomic exponent congruent to one modulo 315 fixes the six
    auxiliary roots and transports a zero to the new trace. -/
theorem eqn315_transport {n k : ℕ} (hn : 0< n)
    {t p q u v w y : ℂ} (ht : IsPrimitiveRoot t n)
    (hp : p^n=1) (hq : q^n=1) (hu : u^n=1) (hv : v^n=1) (hw : w^n=1) (hy : y^n=1)
    (g₁ : p^315=1) (g₂ : q^315=1) (g₃ : u^315=1) (g₄ : v^315=1)
    (g₅ : w^315=1) (g₆ : y^315=1)
    (he : eqn (t+t⁻¹) (liftD p) (liftD q) (liftD u) (liftD v) (liftD w) (liftD y)=0)
    (hk : n.Coprime (1+315*k)) :
    eqn (t^(1+315*k)+(t^(1+315*k))⁻¹)
      (liftD p) (liftD q) (liftD u) (liftD v) (liftD w) (liftD y)=0 := by
  classical
  let _ : NeZero n := ⟨hn.ne'⟩
  let E := Algebra.adjoin ℤ ({t} : Set ℂ)
  let T : E := ⟨t,Algebra.self_mem_adjoin_singleton ℤ t⟩
  let ι : E →+* ℂ := E.val.toRingHom
  have it : ι T=t := rfl
  have inj : Function.Injective ι := fun _ _ h => Subtype.ext h
  obtain ⟨ψ,hψ⟩ := sendRoot hn ht (t^(1+315*k)) (ht.pow_of_coprime _ hk.symm)
  change ψ T=t^(1+315*k) at hψ
  let a (x : ℂ) : ℕ :=
    if h : x^n=1 then Classical.choose (ht.eq_pow_of_pow_eq_one h) else 0
  have ha (x : ℂ) (hx : x^n=1) : t^(a x)=x := by
    unfold a
    rw [dif_pos hx]
    exact (Classical.choose_spec (ht.eq_pow_of_pow_eq_one hx)).2
  let F (x : ℂ) := T^(a x)
  let G (x : ℂ) : Dual E := ⟨F x,F (x⁻¹)⟩
  have emb {x : ℂ} (hx : x^n=1) : ι (F x)=x := by
    unfold F
    rw [map_pow,it,ha x hx]
  have act {x : ℂ} (hx : x^n=1) : ψ (F x)=x^(1+315*k) := by
    unfold F
    rw [map_pow,hψ,←pow_mul,Nat.mul_comm,pow_mul,ha x hx]
  have embD {x : ℂ} (hx : x^n=1) : (G x).map ι=liftD x := by
    have hx' : (x⁻¹)^n=1 := by rw [inv_pow,hx,inv_one]
    simp only [G,Dual.map,liftD,emb hx,emb hx']
  have actD {x : ℂ} (hx : x^n=1) (gx : x^315=1) : (G x).map ψ=liftD x := by
    have hx' : (x⁻¹)^n=1 := by rw [inv_pow,hx,inv_one]
    have hfix : x^(1+315*k)=x := by rw [pow_add,pow_one,pow_mul,gx,one_pow,mul_one]
    simp only [G,Dual.map,liftD,act hx,act hx',inv_pow,hfix]
  have ht' : (t⁻¹)^n=1 := by rw [inv_pow,ht.pow_eq_one,inv_one]
  have H : eqn (F t+F (t⁻¹)) (G p) (G q) (G u) (G v) (G w) (G y)=0 := by
    apply inj
    rw [map_eqn,map_add,map_zero,emb ht.pow_eq_one,emb ht',embD hp,embD hq,embD hu,
      embD hv,embD hw,embD hy,he]
  have HH := congrArg ψ H
  rw [map_eqn,map_add,map_zero,act ht.pow_eq_one,act ht',inv_pow,actD hp g₁,actD hq g₂,
    actD hu g₃,actD hv g₄,actD hw g₅,actD hy g₆] at HH
  exact HH

theorem tau315 {n : ℕ} (ho : Odd n) (h3 : 3∣n) {t p q u v w y : ℂ}
    (ht : IsPrimitiveRoot t n)
    (hp : p^n=1) (hq : q^n=1) (hu : u^n=1) (hv : v^n=1) (hw : w^n=1) (hy : y^n=1)
    (g₁ : p^315=1) (g₂ : q^315=1) (g₃ : u^315=1) (g₄ : v^315=1)
    (g₅ : w^315=1) (g₆ : y^315=1)
    (he : eqn (t+t⁻¹) (liftD p) (liftD q) (liftD u) (liftD v) (liftD w) (liftD y)=0)
    (hn : ∃ d : ℂ, eqn d (liftD p) (liftD q) (liftD u) (liftD v) (liftD w) (liftD y)≠0) :
    t^315=1 := by
  by_contra hne
  have hn' : 0< n := by obtain ⟨m,h⟩ := ho;omega
  obtain ⟨l,hl,hc⟩ := units315 ho
  obtain ⟨f,g,h,H⟩ := quadratic315 (liftD p) (liftD q) (liftD u) (liftD v) (liftD w) (liftD y)
  let D (i : ℕ) := t^(1+315*(l*i))+(t^(1+315*(l*i)))⁻¹
  have E (i : ℕ) (hi : i≤2) : f*D i^2-g*D i+h=0 := by
    rw [←H]
    exact eqn315_transport hn' ht hp hq hu hv hw hy g₁ g₂ g₃ g₄ g₅ g₆ he (hc i hi)
  have hnD {i j : ℕ} (hlt : i< j) (hj : j≤2) : D i ≠ D j :=
    traces315_ne ho h3 ht hne hl hlt hj
  obtain ⟨d,hd⟩ := hn
  apply hd
  rw [H]
  exact quadratic_three315 (E 0 (by decide)) (E 1 (by decide)) (E 2 (by decide))
    (hnD (by decide) (by decide)) (hnD (by decide) (by decide)) (hnD (by decide) (by decide)) d

end Young320.Wide

-- MODULE: Canon631Clean
/-!
# Exact six-exponent obstruction in characteristic 631

For each canonical multiset only its first entry must be fixed: simultaneous
cyclic permutation and reflection cover all six positions. A quadratic test
at 9 uses certified factorizations or a nonsquare witness. Roots in the
315-trace table are tested against 81 and 251 if needed. The factor hints
are checked directly and the reverse table is verified on every exponent.
-/

namespace Young320.Fixed.Cert631
open Young320.Wide

structure Q where
  a : ℕ
  b : ℕ
  c : ℕ
def opp (x : ℕ) := 631 - x%631
def skew (u : Dual ℕ) := u.x + opp u.y
def piece (u v w y : Dual ℕ) : Q :=
  ⟨skew u * skew v,
    2*(skew u*(skew (v.prod w)+skew (v.prod y.flip))),
    4*(skew u*skew ((v.prod w).prod y.flip))⟩
def point (s i : ℕ) : Dual ℕ := ⟨s^i%631,s^(315-i)%631⟩
def coeff (s a b c x y z : ℕ) : Q :=
  let i := point s a
  let j := point s b
  let k := point s c
  let r := point s x
  let p := point s y
  let q := point s z
  let u := i.prod r.flip
  let v := j.prod p.flip
  let w := k.prod q.flip
  let t := piece u (i.prod r) v w
  let e := piece v (j.prod p) w u
  let l := piece w (k.prod q) u v
  ⟨(t.a+e.a+l.a)%631,opp (t.b+e.b+l.b),(t.c+e.c+l.c)%631⟩

def trace (s j : ℕ) := (s^j+s^(315-j))%631
def Q.eval (q : Q) (d : ℕ) := (q.a*d*d+q.b*d+q.c)%631

/-- Index hint: one representative of each trace exponent up to inversion. -/
def slot (d : ℕ) :=
  Nat.mod (Nat.shiftRight 0x69000000150000008700000055000000320000000000005d008b004900000000000000000000000000000000004a000000580000162e0000814f0000010098000000020000005a6e00000000000000000000000000000000000000000000000076000000670000540046007a003f0f0000007900000000611b00008c0000006f0000000075000000000048000000000000000045000800000000000000000000000000000000000089000000650000000000000000008a000000005e000000000000000000000000000000000006000000370000009c050000101d00001c0000000000002600000000008841007b52005c9000000000000000006a000000000000000077000000003c0000000300009914003b00002200000000000000000000500000000d730000635900001e9734002b0000002100000031004000950068004b0070000000470000004400000000000000000000008e647d00002c001f000000000000000000007100000056000000000000720000000000001300009a0000000000000000000000000000000000002300009b00000000009400000060000000005b000000009d000000000000000042200000005700000000000096000000780b3000000000000000000066006b918200290062070a00110c800900860092000000430000000000850000000000005f00000024000000360000190000000000000000007c0000007e00000000006d0000006c00003500000039000000339300003e178f4d842d0000000000000000042800004c00380000002f00000000000000000000000e5300122725004e0000180000003d00001a000000830000002a000000518d00000000000000000000747f00003a000000 (Nat.mul 8 (d%631))) 256

def allowed (a b c x y z j : ℕ) : Prop :=
  j<315 ∧ j≠0 ∧ (∀ t ∈ [a,b,c,x,y,z], Nat.gcd j 315 ∣ t) ∧
  (a≠(j+x)%315 ∧ x≠(j+a)%315) ∧ (b≠(j+y)%315 ∧ y≠(j+b)%315) ∧
  (c≠(j+z)%315 ∧ z≠(j+c)%315)
instance (a b c x y z j : ℕ) : Decidable (allowed a b c x y z j) := by
  unfold allowed
  infer_instance

def testJ (a b c x y z j : ℕ) : Bool :=
  if j%315=0 then true else
  (decide ((coeff 81 a b c x y z).eval (trace 81 j) ≠ 0) ||
   decide ((coeff 251 a b c x y z).eval (trace 251 j) ≠ 0) ||
   decide (¬allowed a b c x y z j))

def testD (a b c x y z d : ℕ) : Bool :=
  let j := slot d
  if j=0 then true else testJ a b c x y z j && testJ a b c x y z (315-j)

/-- Only the factor identities and nonsquare certificate are trusted,
not the formulas guessing their witnesses. -/
def solve (q : Q) (test : ℕ → Bool) : Bool :=
  if q.a%631=0 then
    let r := (opp q.c*(q.b%631)^629)%631
    decide (q.b%631 ≠ 0) && decide (q.eval r=0) && test r
  else
    let Δ := (q.b*q.b+opp (4*q.a*q.c))%631
    let v := (Δ^158)%631
    if (v%631 ≠ 0 ∧ (v*v+Δ)%631=0) then true
    else
      let u := ((2*q.a)%631)^629%631
      let r := ((opp q.b + v)*u)%631
      let s := ((opp q.b + opp v)*u)%631
      decide ((q.a*(r+s)+q.b)%631=0) && decide ((q.a*r*s)%631=q.c%631) &&
      test r && test s

def screen (a b c x y z : ℕ) : Bool :=
  let q := coeff 9 a b c x y z
  (decide (q.eval (trace 9 0)≠0) || decide (q.eval (trace 9 1)≠0) ||
    decide (q.eval (trace 9 2)≠0)) && solve q (testD a b c x y z)

def tailScan (a b c x y : ℕ) (l : List ℕ) : Bool :=
  l.all fun z => if c=z then true else screen a b c x y z
def scanY (a b c x : ℕ) (l : List ℕ) : Bool :=
  l.all fun y => if b=y then true else tailScan a b c x y (l.erase y)
def scanX (a b c : ℕ) (l : List ℕ) : Bool :=
  l.all fun x => if a=x then true else scanY a b c x (l.erase x)
def scanC (a b : ℕ) (l : List ℕ) : Bool :=
  l.all fun c => scanX a b c (l.erase c)
def scanB (a : ℕ) (l : List ℕ) : Bool :=
  l.all fun b => scanC a b (l.erase b)
def canonical (l : List ℕ) : Bool :=
  match l with
  | [] => false
  | a::m => scanB a m

end Young320.Fixed.Cert631

namespace Young320.Fixed.Cert631
open Young320.Wide

abbrev K := ZMod 631
variable [Fact (Nat.Prime 631)]

theorem zero_iff (x : ℕ) : x%631=0 ↔ (x:K)=0 := by
  rw [ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]

theorem cast_opp (x : ℕ) : (opp x:K) = -(x:K) := by
  rw [opp,Nat.cast_sub (Nat.mod_lt x (by decide : 0<631)).le, ZMod.natCast_mod]
  rw [(zero_iff 631).mp (by decide),zero_sub]

def cv (u : Dual ℕ) : Dual K := ⟨↑u.x,↑u.y⟩
theorem cv_prod (u v : Dual ℕ) : cv (u.prod v) = (cv u).prod (cv v) := by
  simp only [Dual.prod,cv,Nat.cast_mul]
theorem cv_flip (u : Dual ℕ) : cv u.flip = (cv u).flip := rfl
theorem cast_skew (u : Dual ℕ) : (skew u:K) = (cv u).sk := by
  rw [skew,Nat.cast_add,cast_opp]
  simp only [cv,Dual.sk,sub_eq_add_neg]

def Q.val (q : Q) (d : K) := (q.a:K)*d*d+(q.b:K)*d+(q.c:K)
theorem eval_val (q : Q) (d : ℕ) : q.eval d=0 ↔ q.val d=0 := by
  unfold Q.eval Q.val
  rw [zero_iff]
  simp only [Nat.cast_add,Nat.cast_mul]

theorem cast_piece (u v w y : Dual ℕ) (d : K) :
    ((piece u v w y).a:K)*d*d-((piece u v w y).b:K)*d+((piece u v w y).c:K) =
    Wide.piece d (cv u) (cv v) (cv w) (cv y) := by
  simp only [piece,Wide.piece,Wide.A,Wide.B,Wide.C,Nat.cast_mul,Nat.cast_add,
    Nat.cast_ofNat,cast_skew,cv_prod,cv_flip]
  ring

theorem inv_pow {s : ℕ} (hs : IsPrimitiveRoot (s:K) 315) (i : ℕ) (hi : i<315) :
    (s:K)^(315-i) = ((s:K)^i)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [←pow_add,Nat.add_sub_of_le hi.le,hs.pow_eq_one]

theorem cast_point {s : ℕ} (hs : IsPrimitiveRoot (s:K) 315) (i : ℕ) (hi : i<315) :
    cv (point s i) = liftD ((s:K)^i) := by
  simp only [cv,point,ZMod.natCast_mod,Nat.cast_pow,liftD,inv_pow hs i hi]

theorem cast_trace {s : ℕ} (hs : IsPrimitiveRoot (s:K) 315) (j : ℕ) (hj : j<315) :
    (trace s j:K)=(s:K)^j+((s:K)^j)⁻¹ := by
  simp only [trace,ZMod.natCast_mod,Nat.cast_add,Nat.cast_pow,inv_pow hs j hj]

theorem val_coeff {s a b c x y z : ℕ} (hs : IsPrimitiveRoot (s:K) 315)
    (h : ∀ i ∈ [a,b,c,x,y,z], i<315) (d : K) :
    (coeff s a b c x y z).val d = F (s:K) a b c x y z d := by
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    forall_const,and_true] at h
  obtain ⟨ha,hb,hc,hx,hy,hz⟩ := h
  unfold coeff Q.val F Wide.eqn
  dsimp only
  rw [ZMod.natCast_mod,cast_opp,ZMod.natCast_mod]
  simp only [Nat.cast_add]
  rw [← cast_point hs a ha,← cast_point hs b hb,← cast_point hs c hc,
    ← cast_point hs x hx,← cast_point hs y hy,← cast_point hs z hz,
    ← cv_flip,← cv_flip,← cv_flip, ← cv_prod,← cv_prod,← cv_prod,← cv_prod,
    ← cv_prod,← cv_prod,← cast_piece,← cast_piece,← cast_piece]
  ring

end Young320.Fixed.Cert631

namespace Young320.Fixed.Cert631

variable [Fact (Nat.Prime 631)]

theorem root_unique (q : Q) (r d : ℕ)
    (ha : q.a%631=0) (hb : q.b%631≠0) (he : q.eval r=0) (hd : q.val d=0) :
    (r:K)=d := by
  have ha' := (zero_iff _).mp ha
  have hb' := mt (zero_iff _).mpr hb
  have hr := (eval_val _ _).mp he
  unfold Q.val at hr hd
  rw [ha',zero_mul,zero_mul,zero_add] at hr hd
  exact mul_left_cancel₀ hb' (add_right_cancel (hr.trans hd.symm))

theorem root_nonsquare (q : Q) (v d : ℕ)
    (h : v%631≠0 ∧ (v*v+(q.b*q.b+opp (4*q.a*q.c))%631)%631=0) (hd : q.val d=0) :
    False := by
  have hv := mt (zero_iff _).mpr h.1
  have hz := (zero_iff _).mp h.2
  simp only [Nat.cast_mul,Nat.cast_add,ZMod.natCast_mod,cast_opp,Nat.cast_ofNat] at hz
  have hs : (2*(q.a:K)*d+q.b)^2=-(v:K)^2 := by
    calc
      _ = 4*(q.a:K)*q.val d + ((q.b:K)*q.b+ -(4*q.a*q.c)) := by unfold Q.val; ring
      _ = _ := by rw [hd,mul_zero,zero_add,eq_neg_of_add_eq_zero_right hz];ring
  have hh : ((2*(q.a:K)*d+q.b)/v)^2=(-1:K) := by
    rw [div_pow,hs,neg_div,div_self (pow_ne_zero _ hv)]
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hh (by decide)

theorem root_factor (q : Q) (r s d : ℕ) (ha : q.a%631≠0)
    (hm : (q.a*(r+s)+q.b)%631=0) (hp : (q.a*r*s)%631=q.c%631)
    (hd : q.val d=0) : (r:K)=d ∨ (s:K)=d := by
  have ha' := mt (zero_iff _).mpr ha
  have hm' := (zero_iff _).mp hm
  have hp' := (ZMod.natCast_eq_natCast_iff _ _ 631).mpr hp
  simp only [Nat.cast_add,Nat.cast_mul] at hm' hp'
  have he : (q.a:K)*((r:K)-d)*((s:K)-d)=0 := by
    calc
      _ = (q.a:K)*d*d - (q.a*((r:K)+s))*d + q.a*r*s := by ring
      _ = _ := by rw [eq_neg_of_add_eq_zero_left hm',hp',neg_mul,sub_neg_eq_add]; exact hd
  have he' := mul_eq_zero.mp he
  rcases he' with hr|hs
  · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left ha'))
  · exact Or.inr (sub_eq_zero.mp hs)

theorem solve_ok {q : Q} {test : ℕ → Bool} {d : ℕ}
    (hs : solve q test=true) (hd : q.val d=0) : ∃ r : ℕ, (r:K)=d ∧ test r=true := by
  unfold solve at hs
  split at hs
  · rename_i ha
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
    exact ⟨_,root_unique q _ d ha hs.1.1 hs.1.2 hd,hs.2⟩
  · rename_i ha
    dsimp only at hs
    split at hs
    · rename_i hh; exact (root_nonsquare q _ d hh hd).elim
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
      rcases root_factor q _ _ d ha hs.1.1.1 hs.1.1.2 hd with e|e
      · exact ⟨_,e,hs.1.2⟩
      · exact ⟨_,e,hs.2⟩

end Young320.Fixed.Cert631

namespace Young320.Fixed.Cert631
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
theorem full : canon.all canonical=true := by decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
theorem slot_spec (j : ℕ) (h : j<315) :
    let i := slot (trace 9 j)
    i=j ∨ 315-i=j := by
  have hh : (List.range 315).all (fun j =>
      let i := slot (trace 9 j)
      decide (i=j ∨ 315-i=j))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hh j (List.mem_range.mpr h))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
theorem prim (s : ℕ) (h : s ∈ [9,81,251]) : IsPrimitiveRoot (s : ZMod 631) 315 := by
  have : Fact (1<631) := ⟨by decide⟩
  have hh : [9,81,251].all (fun a : ℕ =>
    decide (a^315%631=1) && (List.range 315).all
      (fun l => decide (0< l → a^l%631≠1)))=true := by decide +kernel
  obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh s h)
  have cast (l : ℕ) : ((s:ZMod 631)^l).val=s^l%631 := by
    rw [←Nat.cast_pow,ZMod.val_natCast]
  apply IsPrimitiveRoot.mk_of_lt _ (by decide)
  · apply ZMod.val_injective
    rw [cast,ZMod.val_one]
    exact of_decide_eq_true hp
  · intro l hl hl' he
    apply (of_decide_eq_true (List.all_eq_true.mp hq l (List.mem_range.mpr hl'))) hl
    rw [←cast,he,ZMod.val_one]
end Young320.Fixed.Cert631

namespace Young320.Fixed.Cert631
open Young320.Wide

def First (l : List ℕ) := ∃ a, a∈l ∧ scanB a (l.erase a)=true

theorem headErase {a : ℕ} {l m : List ℕ} (h : (a::m).Perm l) :
    a∈l ∧ m.Perm (l.erase a) := by
  exact ⟨h.mem_iff.mp (List.mem_cons_self ..),
    by simpa only [List.erase_cons_head] using h.erase a⟩

theorem scan_ok {a b c x y z : ℕ} {l : List ℕ}
    (h : [a,b,c,x,y,z].Perm l) (ho : scanB a (l.erase a)=true)
    (hx : a≠x) (hy : b≠y) (hz : c≠z) : screen a b c x y z=true := by
  have e := (headErase h).2
  obtain ⟨mb,e⟩ := headErase e
  obtain ⟨mc,e⟩ := headErase e
  obtain ⟨mx,e⟩ := headErase e
  obtain ⟨my,e⟩ := headErase e
  obtain ⟨mz,e⟩ := headErase e
  unfold scanB at ho
  have hb := List.all_eq_true.mp ho b mb
  unfold scanC at hb
  have hc := List.all_eq_true.mp hb c mc
  unfold scanX at hc
  have h₁ := List.all_eq_true.mp hc x mx
  rw [if_neg hx] at h₁
  unfold scanY at h₁
  have h₂ := List.all_eq_true.mp h₁ y my
  rw [if_neg hy] at h₂
  unfold tailScan at h₂
  have h₃ := List.all_eq_true.mp h₂ z mz
  rwa [if_neg hz] at h₃

theorem First.cover {l : List ℕ} (h : First l)
    (P : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (basic : ∀ a b c x y z, (a≠x → b≠y → c≠z → screen a b c x y z=true) → P a b c x y z)
    (rot : ∀ a b c x y z, P b c a y z x → P a b c x y z)
    (rev : ∀ a b c x y z, P x z y a c b → P a b c x y z)
    {a b c x y z : ℕ} (hp : [a,b,c,x,y,z].Perm l) : P a b c x y z := by
  obtain ⟨j,hj,ho⟩ := h
  have cover (a b c x y z : ℕ) (e : [a,b,c,x,y,z].Perm l)
      (h : j=a ∨ j=b ∨ j=c) : P a b c x y z := by
    rcases h with rfl|rfl|rfl
    · exact basic _ _ _ _ _ _ (scan_ok e ho)
    · exact rot _ _ _ _ _ _ (basic _ _ _ _ _ _ (scan_ok ((cycle_perm ..).trans e) ho))
    · exact rot _ _ _ _ _ _ (rot _ _ _ _ _ _ (basic _ _ _ _ _ _
        (scan_ok ((cycle_perm ..).trans ((cycle_perm ..).trans e)) ho)))
  have hh := hp.mem_iff.mpr hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  by_cases q : j=a ∨ j=b ∨ j=c
  · exact cover _ _ _ _ _ _ hp q
  · exact rev _ _ _ _ _ _ (cover _ _ _ _ _ _ ((refl_perm ..).trans hp) (by tauto))

theorem haveFirst {L : List ℕ} (hL : L ∈ canon) : First L := by
  have hh := List.all_eq_true.mp full _ hL
  cases L with
  | nil => contradiction
  | cons a m => exact ⟨a,List.mem_cons_self ..,by rw [List.erase_cons_head];exact hh⟩
end Young320.Fixed.Cert631

namespace Young320.Fixed.Cert631
open Young320.Wide
variable [Fact (Nat.Prime 631)]
variable {a b c x y z j : ℕ}

def hit (a b c x y z j : ℕ) : Prop :=
  ∃ s : ZMod 631, IsPrimitiveRoot s 315 ∧ F s a b c x y z (s^j+(s^j)⁻¹)≠0

def Clear (a b c x y z : ℕ) : Prop :=
  (∃ j, hit a b c x y z j) ∧ ∀ j, allowed a b c x y z j → hit a b c x y z j

theorem use_hit {s : ℕ} (hs : s ∈ [9,81,251]) (h : ∀ i ∈ [a,b,c,x,y,z], i<315)
    (hj : j<315) (he : (coeff s a b c x y z).eval (trace s j)≠0) :
    hit a b c x y z j := by
  refine ⟨s,prim _ hs,?_⟩
  intro hz
  apply he
  rw [eval_val,val_coeff (prim _ hs) h,cast_trace (prim _ hs) _ hj]
  exact hz

theorem testJ_ok (h : ∀ i ∈ [a,b,c,x,y,z], i<315)
    (ha : allowed a b c x y z j) (ht : testJ a b c x y z j=true) :
    hit a b c x y z j := by
  have hj := ha.1
  have hn := ha.2.1
  rw [testJ,Nat.mod_eq_of_lt hj,if_neg hn] at ht
  simp only [Bool.or_eq_true,decide_eq_true_eq] at ht
  rcases ht with (e|e)|e
  · exact use_hit (s:=81) (by decide) h hj e
  · exact use_hit (s:=251) (by decide) h hj e
  · exact (e ha).elim

theorem testD_ok {r : ℕ} (h : ∀ i ∈ [a,b,c,x,y,z], i<315)
    (ha : allowed a b c x y z j) (ht : testD a b c x y z r=true)
    (he : (r:K)=trace 9 j) : hit a b c x y z j := by
  have hj := ha.1
  have hn := ha.2.1
  have eq : r%631=trace 9 j%631 := (ZMod.natCast_eq_natCast_iff _ _ 631).mp he
  have hi : slot r=slot (trace 9 j) := by unfold slot; rw [eq]
  have hs : slot r=j ∨ 315-slot r=j := by rw [hi]; exact slot_spec j hj
  have h0 : slot r≠0 := by omega
  unfold testD at ht
  dsimp only at ht
  rw [if_neg h0] at ht
  apply testJ_ok h ha
  rcases hs with e|e
  · exact e ▸ (Bool.and_eq_true_iff.mp ht).1
  · exact e ▸ (Bool.and_eq_true_iff.mp ht).2

theorem screen_ok (h : ∀ i ∈ [a,b,c,x,y,z], i<315)
    (ht : screen a b c x y z=true) : Clear a b c x y z := by
  unfold screen at ht
  dsimp only at ht
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp ht
  constructor
  · simp only [Bool.or_eq_true,decide_eq_true_eq] at hu
    rcases hu with (e|e)|e
    · exact ⟨0,use_hit (s:=9) (by decide) h (by decide) e⟩
    · exact ⟨1,use_hit (s:=9) (by decide) h (by decide) e⟩
    · exact ⟨2,use_hit (s:=9) (by decide) h (by decide) e⟩
  · intro j ha
    by_cases hz : (coeff 9 a b c x y z).eval (trace 9 j)=0
    · obtain ⟨r,he,ht⟩ := solve_ok hv ((eval_val _ _).mp hz)
      exact testD_ok h ha ht he
    · exact use_hit (s:=9) (by decide) h ha.1 hz

end Young320.Fixed.Cert631

namespace Young320.Fixed
open Young320.Wide
variable [Fact (Nat.Prime 631)]
variable {L : List ℕ} {a b c x y z j : ℕ}

namespace Cert631
theorem hit.spin (h : hit b c a y z x j) : hit a b c x y z j := by
  obtain ⟨s,hs,hn⟩ := h
  refine ⟨s,hs,fun he => hn (Eq.trans ?_ he)⟩
  unfold F eqn
  dsimp only
  ring

theorem hit.reverse (h : hit x z y a c b j) : hit a b c x y z j := by
  obtain ⟨s,hs,hn⟩ := h
  refine ⟨s,hs,fun he => hn ?_⟩
  calc
    _ = - F s a b c x y z (s^j+(s^j)⁻¹) := by
      unfold F eqn
      dsimp only
      rw [Dual.turn (liftD (s^x)) (liftD (s^a)),
        Dual.turn (liftD (s^z)) (liftD (s^c)),
        Dual.turn (liftD (s^y)) (liftD (s^b)),
        Dual.comm (liftD (s^x)) (liftD (s^a)),
        Dual.comm (liftD (s^z)) (liftD (s^c)),
        Dual.comm (liftD (s^y)) (liftD (s^b)),
        piece_rev,piece_rev,piece_rev]
      ring
    _ = 0 := by rw [he,neg_zero]

theorem Clear.spin (h : Clear b c a y z x) : Clear a b c x y z := by
  refine ⟨?_,?_⟩
  · obtain ⟨j,hj⟩ := h.1
    exact ⟨j,hj.spin⟩
  · rintro j ⟨hj,hn,hd,h₁,h₂,h₃⟩
    exact (h.2 _ ⟨hj,hn,fun t ht=> hd t ((cycle_perm ..).mem_iff.mp ht),h₂,h₃,h₁⟩).spin

theorem Clear.reverse (h : Clear x z y a c b) : Clear a b c x y z := by
  refine ⟨?_,?_⟩
  · obtain ⟨j,hj⟩ := h.1
    exact ⟨j,hj.reverse⟩
  · rintro j ⟨hj,hn,hd,h₁,h₂,h₃⟩
    exact (h.2 _ ⟨hj,hn,fun t ht=> hd t ((refl_perm ..).mem_iff.mp ht),
      h₁.symm,h₃.symm,h₂.symm⟩).reverse

theorem cleared (hL : L∈canon) (hp : [a,b,c,x,y,z].Perm L)
    (hx:a≠x) (hy:b≠y) (hz:c≠z) : Clear a b c x y z := by
  have hl (i : ℕ) (hi : i∈[a,b,c,x,y,z]) := canon_bound L hL i (hp.mem_iff.mp hi)
  refine (haveFirst hL).cover (fun a b c x y z => (∀ i ∈ [a,b,c,x,y,z], i<315) →
    a≠x → b≠y → c≠z → Clear a b c x y z) ?_ ?_ ?_ hp hl hx hy hz
  · intro a b c x y z test h hx hy hz
    exact screen_ok h (test hx hy hz)
  · intro a b c x y z gy h hx hy hz
    exact (gy (fun i hi => h i ((cycle_perm ..).mem_iff.mp hi)) hy hz hx).spin
  · intro a b c x y z gy h hx hy hz
    exact (gy (fun i hi => h i ((refl_perm ..).mem_iff.mp hi)) hx.symm hz.symm hy.symm).reverse

end Cert631

theorem exists_nonzero (hL : L∈canon) (hp : [a,b,c,x,y,z].Perm L)
    (hx:a≠x) (hy:b≠y) (hz:c≠z) :
    ∃ s : ZMod 631, IsPrimitiveRoot s 315 ∧ ∃ j : ℕ, F s a b c x y z (s^j+(s^j)⁻¹) ≠ 0 := by
  obtain ⟨j,s,hs,h⟩ := (Cert631.cleared hL hp hx hy hz).1
  exact ⟨s,hs,j,h⟩

theorem orient_nonzero (hL : L∈canon) (hp : [a,b,c,x,y,z].Perm L)
    (hx:a≠x) (hy:b≠y) (hz:c≠z) {j : ℕ} (hj : j<315) (jn : j≠0)
    (he : ∀ t ∈ L,Nat.gcd j 315 ∣ t)
    (hax : a≠(j+x)%315 ∧ x≠(j+a)%315)
    (hby : b≠(j+y)%315 ∧ y≠(j+b)%315)
    (hcz : c≠(j+z)%315 ∧ z≠(j+c)%315) :
    ∃ s : ZMod 631, IsPrimitiveRoot s 315 ∧ F s a b c x y z (s^j+(s^j)⁻¹) ≠ 0 :=
  (Cert631.cleared hL hp hx hy hz).2 j
    ⟨hj,jn,fun t ht=>he t (hp.mem_iff.mp ht),hax,hby,hcz⟩

end Young320.Fixed

-- MODULE: Polygon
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

-- MODULE: Lift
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

-- MODULE: WideLift
namespace Young320.Wide
variable {n : ℕ} {A K : Type} [CommRing A] [Field K] (l : CyclicLift n A K)

noncomputable def image (x : ℂ) : Dual A := ⟨l.F x,l.F (x⁻¹)⟩
theorem embed_image {x : ℂ} (hx : x^n=1) : (image l x).map l.ι=liftD x := by
  have hi : (x⁻¹)^n=1 := by rw [inv_pow,hx,inv_one]
  simp only [image,Dual.map,l.embed hx,l.embed hi,liftD]

theorem carry {a : Letter} {s r x : ℂ} (hs : s^n=1) (hr : r^n=1) (hx : x^n=1)
    (h : Rel s r 1 3 a (liftD x)) : Rel (l.F s) (l.F r) 1 3 a (image l x) := by
  rw [←embed_image l hx] at h
  constructor
  · apply l.inj
    simpa only [M.val,map_mul,map_pow,l.embed hs,l.embed hr,Dual.map] using h.1
  · apply l.inj
    simpa only [M.val,map_mul,map_pow,l.embed hs,l.embed hr,Dual.map] using h.2

include l in
theorem shifted_raw {x y z a b c t T : ℂ} (ht : t^n=1) (hT : T^n=1)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (he : raw (t+T) x y z a b c=0) :
    raw (t^2+T^2) (x^2) (y^2) (z^2) (a^2) (b^2) (c^2)=0 := by
  have h : raw (l.F t+l.F T) (l.F x) (l.F y) (l.F z) (l.F a) (l.F b) (l.F c)=0 := by
    apply l.inj
    rw [raw_map,map_add,l.embed ht,l.embed hT,l.embed hx,l.embed hy,l.embed hz,l.embed ha,
      l.embed hb,l.embed hc,map_zero,he]
  have e := congrArg l.ι (congrArg l.σ h)
  simpa only [raw_map,map_add,map_zero,l.shift,map_pow,l.embed ht,l.embed hT,
    l.embed hx,l.embed hy,l.embed hz,l.embed ha,l.embed hb,l.embed hc] using e

variable [CharP K 2] [IsDomain A] [CharZero A]
include l in
theorem mode_bound_lift {s r t T p q u v w y : ℂ} (hn : n≠0) (h3 : 3∣n)
    (hs : s^n=1) (hr : r^3=1) (hr1 : r≠1) (ht : t^n=1) (hT : T^n=1)
    (htt : t*T=1) (hne : t≠T)
    (hp : p^n=1) (hq : q^n=1) (hu : u^n=1) (hv : v^n=1) (hw : w^n=1) (hy : y^n=1)
    (h : Slice.modes [p,q,u,v,w,y] s r) (h₁ : p≠v) (h₂ : q≠w) (h₃ : u≠y)
    (he : eqn (t+T) (liftD p) (liftD q) (liftD u) (liftD v) (liftD w) (liftD y)=0) :
    s^315=1 := by
  have ns : s≠0 := by
    intro e;rw [e,zero_pow hn] at hs;exact zero_ne_one hs
  obtain ⟨L,a,b,c,x,j,z,first,hperm,ex,ej,ez,ap,bq,cu,xv,jw,zy⟩ :=
    mode_pick ns hr h h₁ h₂ h₃
  have hrn : r^n=1 := by obtain ⟨m,rfl⟩ := h3;rw [pow_mul,hr,one_pow]
  let d := l.F t+l.F T
  have H : Hits (l.F s) (l.F r) d 1 a b c x j z := by
    refine ⟨_,_,_,_,_,_,carry l hs hrn hp ap,carry l hs hrn hq bq,carry l hs hrn hu cu,
      carry l hs hrn hv xv,carry l hs hrn hw jw,carry l hs hrn hy zy,?_⟩
    apply l.inj
    rw [map_eqn,embed_image l hp,embed_image l hq,embed_image l hu,embed_image l hv,
      embed_image l hw,embed_image l hy,map_zero]
    simp only [d,map_add,l.embed ht,l.embed hT,he]
  have E := l.unit ht hT htt
  have Ed : l.σ d=nxt d := by
    unfold d nxt
    rw [map_add,l.shift,l.shift]
    calc
      _ = (l.F t+l.F T)^2-2*l.F t*l.F T := by ring
      _ = _ := by rw [mul_assoc,E,mul_one]
  have hr' : (l.F r)^2+l.F r+1=0 := by
    apply l.inj
    rw [map_add,map_add,map_pow,map_one,map_zero,l.embed hrn]
    exact (mul_eq_zero.mp (show (r-1)*(r^2+r+1)=0 by
      rw [show (r-1)*(r^2+r+1)=r^3-1 by ring,hr,sub_self])).resolve_left (sub_ne_zero.mpr hr1)
  have hφ : l.φ (l.F s)≠0 := by
    have e := l.unit hs (show (s⁻¹)^n=1 by rw [inv_pow,hs,inv_one]) (mul_inv_cancel₀ ns)
    exact left_ne_zero_of_mul_eq_one (by rw [←map_mul,e,map_one])
  have hφd : l.φ d≠0 := by
    intro e
    rw [show d=l.F t+l.F T from rfl,map_add] at e
    have h₂ : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
    have hh : l.φ (l.F T)+l.φ (l.F T)=0 := by rw [←two_mul,h₂,zero_mul]
    exact l.sep_ne ht hT hne (add_right_cancel (e.trans hh.symm))
  have h₀ := first.lift hperm hr' ex ej ez (H.build l.σ (l.shift s) (l.shift r) Ed) l.φ hφ hφd
  have G := l.pow_sep hs (one_pow n) 315 (by rw [l.one,map_one,one_pow,h₀])
  simpa only [one_pow] using G
end Young320.Wide

-- MODULE: WideRaw
namespace Young320.Wide
variable {F : Type} [Field F]
variable {d x y z a b c : F}

def minor (d x a y b : F) :=
  (2*a-d*x)*((d*b-2*y)*b*y)-(d*a-2*x)*a*x*(2*b-d*y)
def pieceD (d x y z a b c : F) :=
  piece d (liftD (x/a)) (liftD (b/c)) (liftD (y/b)) (liftD (z/c))

set_option maxHeartbeats 600000 in
theorem clear_piece (d : F) (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    x*a*y*b*z*c*pieceD d x y z a b c=(x^2-a^2)*minor d y b z c := by
  simp only [pieceD,piece,A,B,C,liftD,Dual.prod,Dual.flip,Dual.sk,inv_div,minor]
  field_simp
  ring

theorem scalar_raw (hd : d≠0) (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (he : raw d x y z a b c=0) :
    pieceD d x y z a b c + pieceD d y z x b c a + pieceD d z x y c a b=0 := by
  refine (mul_eq_zero.mp ?_).resolve_left
    (mul_ne_zero hd (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hx ha) hy) hb) hz) hc))
  calc
    _ = d*(x*a*y*b*z*c*pieceD d x y z a b c + y*b*z*c*x*a*pieceD d y z x b c a +
      z*c*x*a*y*b*pieceD d z x y c a b) := by ring
    _ = raw d x y z a b c := by
      rw [clear_piece d hx hy hz ha hb hc,clear_piece d hy hz hx hb hc ha,
        clear_piece d hz hx hy hc ha hb]
      simp only [raw,det,row,minor]
      ring
    _ = 0 := he

theorem lr_one (hx : x≠0) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    (liftD (L x a b c)).prod (liftD (R x a b c)).flip=liftD (x^2/a^2) := by
  simp only [liftD,L,R,Dual.prod,Dual.flip,mul_inv_rev,inv_div,Dual.mk.injEq]
  constructor <;> field_simp

theorem lr_two (hx : x≠0) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    (liftD (L x a b c)).prod (liftD (R x a b c))=liftD (b^2/c^2) := by
  simp only [liftD,L,R,Dual.prod,mul_inv_rev,inv_div,Dual.mk.injEq]
  constructor <;> field_simp

theorem six_eqn (hd : d≠0) (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (he : raw d (x^2) (y^2) (z^2) (a^2) (b^2) (c^2)=0) :
    eqn d (liftD (L x a b c)) (liftD (L y b c a)) (liftD (L z c a b))
      (liftD (R x a b c)) (liftD (R y b c a)) (liftD (R z c a b))=0 := by
  simp only [eqn,lr_one hx ha hb hc,lr_one hy hb hc ha,lr_one hz hc ha hb,
    lr_two hx ha hb hc,lr_two hy hb hc ha,lr_two hz hc ha hb]
  exact scalar_raw hd (pow_ne_zero _ hx) (pow_ne_zero _ hy) (pow_ne_zero _ hz)
    (pow_ne_zero _ ha) (pow_ne_zero _ hb) (pow_ne_zero _ hc) he

end Young320.Wide

-- MODULE: NewtonSix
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

end Young320.Newton

-- MODULE: SliceScene
namespace Young320
open Slice
section
variable {K : Type*} [Field K] [CharP K 2] {x y z a b c : K}
theorem leading_scene {n : ℕ} (ho : Odd n)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1)
    (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hxy : x≠y) (hyz : y≠z) (hzx : z≠x)
    (hab : a≠b) (hbc : b≠c) (hca : c≠a)
    (hrxy : a^2/x≠b^2/y) (hryz : b^2/y≠c^2/z) (hrzx : c^2/z≠a^2/x)
    (he : ∀ k : ℕ, n.Coprime k → leading (x^k) (y^k) (z^k) (a^k) (b^k) (c^k)=0) :
    Scene [L x a b c,L y b c a,L z c a b,R x a b c,R y b c a,R z c a b] := by
  have nn : n≠0 := by obtain ⟨k,e⟩ := ho;omega
  have nz {d : K} (e : d^n=1) : d≠0 := by
    intro h; rw [h,zero_pow nn] at e; exact zero_ne_one e
  have nx := nz hx
  have ny := nz hy
  have nz' := nz hz
  have na := nz ha
  have nb := nz hb
  have nc := nz hc
  have q := prod_six nx ny nz' na nb nc
  have w := leading_sum nx ny nz' na nb nc 1 (he 1 (Nat.coprime_one_right _))
  refine scene ho rfl ?_ ?_ ?_ ?_
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [L,R,mul_pow,div_pow,hx,hy,hz,ha,hb,hc]
  · simpa only [List.prod_cons,List.prod_nil,mul_one,mul_assoc] using q
  · intro k hk
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using
      leading_sum nx ny nz' na nb nc k (he k hk)
  · intro v hv hvi
    refine Newton.no_op q w ?_ v hv v⁻¹ hvi (mul_inv_cancel₀ ?_)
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
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact nz (by simp [L,R,mul_pow,div_pow,hx,hy,hz,ha,hb,hc])
end

section
variable {F K : Type*} [Field F] [Field K]
variable {n : ℕ} {f : F → K} (h : Transport n f)
include h
theorem Transport.sliced [DecidableEq F] [CharP K 2]
    (ho : Odd n) (h3 : 3∣n) {t u x y z a b c : F} (hpt : IsPrimitiveRoot t n)
    (ht : t^n=1) (hu : u^n=1) (htu : t≠u)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1)
    (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hxy : x≠y) (hyz : y≠z) (hzx : z≠x)
    (hab : a≠b) (hbc : b≠c) (hca : c≠a)
    (hrxy : a^2/x≠b^2/y) (hryz : b^2/y≠c^2/z) (hrzx : c^2/z≠a^2/x)
    (he : raw (t+u) x y z a b c=0)
    (ne : ¬∀ s,Even ([L x a b c,L y b c a,L z c a b,R x a b c,R y b c a,R z c a b].count s)) :
    let l := [L x a b c,L y b c a,L z c a b,R x a b c,R y b c a,R z c a b]
    (∀ z∈l,z^315=1) ∨ Param l n := by
  classical
  intro l
  have nn : n≠0 := by obtain ⟨k,e⟩ := ho;omega
  have hl : ∀ r∈l,r^n=1 := by
    intro r hr
    simp only [l,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [L,R,mul_pow,div_pow,hx,hy,hz,ha,hb,hc]
  have hl' : ∀ r∈l.map f,r^n=1 := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact h.roots (hl u hu)
  have ne' : ¬∀ s, Even ((l.map f).count s) := by
    intro e
    apply ne
    intro s
    change Even (l.count s)
    by_cases hs : s∈l
    · rw [←h.count hl (hl _ hs)]
      exact e _
    · rw [List.count_eq_zero.mpr hs]
      exact ⟨0,rfl⟩
  have sc : Scene (l.map f) := by
    simp only [l,List.map_cons,List.map_nil,h.mapL hx ha hb hc,h.mapL hy hb hc ha,
      h.mapL hz hc ha hb,h.mapR hx ha hb hc,h.mapR hy hb hc ha,h.mapR hz hc ha hb]
    have r {i j : F} (hi : i^n=1) (hj : j^n=1) : (j^2/i)^n=1 := by
      rw [div_pow,←pow_mul,Nat.mul_comm,pow_mul,hj,one_pow,hi,div_one]
    apply leading_scene ho (h.roots hx) (h.roots hy) (h.roots hz)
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
  rcases sc.final hl' ne' with j|j
  · left
    exact fun z hz => h.reflect nn (hl _ hz) (j _ (List.mem_map_of_mem hz))
  · exact .inr (h.modes_lift nn hpt h3 hl j)
end

end Young320

-- MODULE: FoldPack
namespace Young320.FoldPack
open Finset

def ones (n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 29 n)) 1) 536870911

def pack : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => 2^29 * pack n (fun i => f (i+1)) + f 0

def Fits (n : Nat) (f : Nat → Nat) := ∀ i< n, f i < 2^29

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

theorem pack_zero (n : Nat) : pack n (fun _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,ih,Nat.mul_zero,Nat.add_zero]

theorem ones_eq (n : Nat) : ones n = pack n (fun _ => 1) := by
  have e : 2^(29*n) = 536870911 * pack n (fun _ => 1) + 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,Nat.pow_add,ih,pack]
      omega
  change ((1 <<< (29*n))-1)/536870911=_
  rw [Nat.shiftLeft_eq,Nat.one_mul,e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem pack_const (n c : Nat) : c*ones n=pack n (fun _ => c) := by
  rw [ones_eq,pack_scale]
  exact pack_congr (fun _ _ => Nat.mul_one _)

theorem pack_bit {n : Nat} {f : Nat → Nat} (h : Fits n f) (i : Nat)
    {j : Nat} (hj : j<29) :
    (pack n f).testBit (i*29+j) = if i< n then (f i).testBit j else false := by
  induction n generalizing f i with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_two_pow_mul_add _ (h 0 (by omega))]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [if_neg (by omega),show i.succ*29+j-29=i*29+j by omega]
      have h' : Fits n (fun i => f (i+1)) := fun i hi => h (i+1) (by omega)
      rw [ih h']
      simp only [Nat.succ_lt_succ_iff]

theorem bits_ext {x y : Nat} (h : ∀ i j : Nat, j<29 →
    x.testBit (i*29+j)=y.testBit (i*29+j)) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro z
  have e := h (z/29) (z%29) (by omega)
  rwa [Nat.div_add_mod'] at e

theorem pack_inj {n : Nat} {f g : Nat → Nat} (hf : Fits n f) (hg : Fits n g)
    (e : pack n f=pack n g) {i : Nat} (hi : i< n) : f i=g i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<29
  · have e' := congrArg (fun x : Nat => x.testBit (i*29+j)) e
    simpa only [pack_bit hf i h, pack_bit hg i h,if_pos hi] using e'
  · have hh : (2:Nat)^29 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hf i hi) hh),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hg i hi) hh)]

theorem pack_shift {n k b : Nat} {f : Nat → Nat} (hf : Fits n f) (h : k+b ≤ 29) :
    ((pack n f >>> k) &&& ((2^b-1)*ones n)) =
      pack n (fun i => (f i >>> k)%2^b) := by
  have hb : (2:Nat)^b ≤ 2^29 := Nat.pow_le_pow_right (by decide) (by omega)
  have hb' := Nat.two_pow_pos b
  have h₁ : Fits n (fun _ => 2^b-1) := fun _ _ => by change 2^b-1<2^29; omega
  have h₂ : Fits n (fun i => (f i >>> k)%2^b) := fun _ _ =>
    Nat.lt_of_lt_of_le (Nat.mod_lt _ hb') hb
  rw [pack_const]
  apply bits_ext
  intro i j hj
  rw [Nat.testBit_and,Nat.testBit_shiftRight,pack_bit h₁ i hj,pack_bit h₂ i hj]
  by_cases hi : i< n
  · rw [if_pos hi,if_pos hi,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
    by_cases hj' : j< b
    · rw [show k+(i*29+j)=i*29+(k+j) by omega,pack_bit hf i (by omega),if_pos hi,
        Nat.testBit_shiftRight,decide_eq_true hj',Bool.true_and,Bool.and_true]
    · simp [hj']
  · simp [hi]

theorem pack_lt {n : ℕ} {f : ℕ → ℕ} (hf : Fits n f) :
    pack n f < 2^(29*n) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (f:=fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    have h₀ := hf 0 (by omega)
    rw [pack,Nat.mul_succ,Nat.pow_add]
    omega

theorem pack_sum (n : ℕ) (f : ℕ → ℕ) :
    pack n f = ∑ i ∈ range n, f i*2^(29*i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,ih,Finset.sum_range_succ',Finset.mul_sum]
    apply congrArg₂ Nat.add
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.mul_succ,Nat.pow_add]
      rw [Nat.mul_comm (2^29),Nat.mul_assoc]
    · simp

theorem represent {x n : ℕ} (h : x < 2^(29*n)) :
    ∃ f : ℕ → ℕ, Fits n f ∧ pack n f=x := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => 0,fun _ h => by omega,?_⟩
    simp [pack] at h ⊢
    omega
  | succ n ih =>
    have hi : x / 2^29 < 2^(29*n) := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0<(2:ℕ)^29)]
      rwa [Nat.mul_succ,Nat.pow_add] at h
    obtain ⟨f,hf,he⟩ := ih hi
    let g : ℕ → ℕ := fun i => if i=0 then x%2^29 else f (i-1)
    refine ⟨g,?_,?_⟩
    · rintro (_|i) hi
      · simp only [g,if_true]; omega
      · simpa only [g, Nat.succ_ne_zero,if_false,Nat.succ_sub_one] using hf i (by omega)
    · rw [pack]
      simp only [g,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,if_true,he]
      omega

def mask : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (Nat.shiftLeft (mask n) 1450) (Nat.mul 31 (ones 25))

theorem mask_zero {n i j : ℕ} (h : i%50 ≥ 25 ∨ i/50 ≥ n) (hj : j<29) :
    (mask n).testBit (i*29+j) = false := by
  have hf : Fits 25 (fun _ => 31) := fun _ _ => by change 31 < (2:ℕ)^29; decide
  have hb : 31 * ones 25 < 2^(29*50) := by
    rw [pack_const]
    exact (pack_lt hf).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  induction n generalizing i with
  | zero => simp [mask]
  | succ n ih =>
    change (((mask n <<< 1450) + 31 * ones 25).testBit _) = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm (mask n),Nat.testBit_two_pow_mul_add _ hb]
    by_cases hi : i<50
    · rw [if_pos (by omega),pack_const,pack_bit hf i hj,if_neg (by omega)]
    · rw [if_neg (by omega),show i*29+j-29*50=(i-50)*29+j by omega]
      exact ih (by omega)

theorem mask_lt (n : ℕ) : mask n < 2^(29*(50*n)) := by
  have hf : Fits 25 (fun _ => 31) := fun _ _ => by change 31 < (2:ℕ)^29; decide
  have hb : 31 * ones 25 < 2^(29*50) := by
    rw [pack_const]
    exact (pack_lt hf).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    change (mask n <<< 1450) + 31 * ones 25 < _
    rw [Nat.shiftLeft_eq,Nat.mul_succ,Nat.mul_add,Nat.pow_add]
    exact (Nat.add_lt_add_left hb _).trans_le (by
      rw [←Nat.succ_mul]
      exact Nat.mul_le_mul_right _ ih)

def block : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (Nat.shiftLeft (block n) 72500) (mask 25)

theorem block_zero {n i j : ℕ} (h : i%50 ≥25 ∨ i%2500 ≥1250 ∨ i/2500 ≥ n)
    (hj : j<29) : (block n).testBit (i*29+j) = false := by
  have hb : mask 25 < 2^(29*2500) :=
    (mask_lt 25).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  induction n generalizing i with
  | zero => simp [block]
  | succ n ih =>
    change (((block n <<< 72500) + mask 25).testBit _) = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm (block n),Nat.testBit_two_pow_mul_add _ hb]
    by_cases hi : i<2500
    · rw [if_pos (by omega)]
      exact mask_zero (by omega) hj
    · rw [if_neg (by omega),show i*29+j-29*2500=(i-2500)*29+j by omega]
      exact ih (by omega)

def Short (f : ℕ → ℕ) : Prop :=
  ∀ i < 365000, f i ≠ 0 → i%50 < 25 ∧ i%2500<1250 ∧ i/2500 < 73

theorem short_of_mask {f : ℕ → ℕ} (hf : Fits 365000 f)
    (hm : pack 365000 f &&& block 73 = pack 365000 f) : Short f := by
  intro i hi hn
  by_contra! hb
  apply hn
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<29
  · have h := congrArg (fun w : ℕ => w.testBit (i*29+j)) hm
    rw [Nat.testBit_and,block_zero (by omega) hj,Bool.and_false,
      pack_bit hf i hj,if_pos hi] at h
    simpa using h.symm
  · rw [Nat.testBit_lt_two_pow ((hf i hi).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp

end Young320.FoldPack

namespace Young320.FoldPack
open Finset

def Small (f : ℕ → ℕ) : Prop := ∀ i < 365000, f i < 32

theorem Small.fits {f : ℕ → ℕ} (h : Small f) : Fits 365000 f :=
  fun i hi => (h i hi).trans (by decide)

def conv (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range 365000, if i ≤ k then f i * g (k-i) else 0

theorem fits_conv {f g : ℕ → ℕ} (hf : Small f) (hg : Small g) :
    Fits 365000 (conv f g) := by
  intro k hk
  calc
    _ ≤ ∑ _i ∈ range 365000, (32:ℕ) * 32 := by
      refine Finset.sum_le_sum fun i hi => ?_
      split
      · exact Nat.mul_le_mul (hf i (mem_range.mp hi)).le (hg (k-i) (by omega)).le
      · omega
    _ < _ := by rw [sum_const,card_range]; decide

def val {R : Type} [Semiring R] (m : ℕ → R) (f : ℕ → ℕ) : R :=
  ∑ i ∈ range 365000, (f i:R) * m i

theorem conv_eq (f g : ℕ → ℕ) {k : ℕ} (hk : k < 365000) :
    conv f g k =
    ∑ i ∈ range 365000, ∑ j ∈ range 365000, if i+j=k then f i*g j else 0 := by
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_eq_single_of_mem (k-i) (mem_range.mpr (by omega))]
  · by_cases h : i≤ k
    · rw [if_pos h,if_pos (by omega)]
    · rw [if_neg h,if_neg (by omega)]
  · intro j _ hj
    rw [if_neg (by omega)]

theorem val_mul {R : Type} [Semiring R] (m : ℕ → R)
    {f g : ℕ → ℕ} (hf : Short f) (hg : Short g)
    (h : ∀ i j, i%50<25 → j%50<25 → i%2500<1250 → j%2500<1250 → m (i+j)=m i*m j) :
    val m f * val m g = val m (conv f g) := by
  unfold val
  calc
    _ = ∑ i ∈ range 365000, ∑ j ∈ range 365000, ∑ k ∈ range 365000,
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
      apply Eq.trans (b:=∑ k ∈ range 365000, ∑ i ∈ range 365000, ∑ j ∈ range 365000,
        ((if i+j=k then f i*g j else 0 : ℕ):R) * m k)
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [conv_eq _ _ (mem_range.mp hk)]
        simp only [Nat.cast_sum,sum_mul]
      · rw [sum_comm]
        exact Finset.sum_congr rfl (fun i _ => sum_comm)

theorem pack_mul {f g : ℕ → ℕ} (hf : Short f) (hg : Short g) :
    pack 365000 f * pack 365000 g = pack 365000 (conv f g) := by
  have h := val_mul (fun i => (2:ℕ)^(29*i)) hf hg
    (by intro i j _ _ _ _; rw [Nat.mul_add,Nat.pow_add])
  have E (w : ℕ → ℕ) : pack 365000 w = val (fun i => (2:ℕ)^(29*i)) w := by
    exact (pack_sum 365000 w).trans (Finset.sum_congr rfl (fun i _ => by rw [Nat.cast_id]))
  exact (congrArg₂ Nat.mul (E f) (E g)).trans (h.trans (E _).symm)

variable {R : Type} [CommRing R]
def mon (t y u : R) (i : ℕ) : R := t^(i%50)*y^(i/50%50)*u^(i/2500)

theorem mon_mul (t y u : R) (i j : ℕ) (hi : i%50<25) (hj : j%50<25)
    (ci : i%2500<1250) (cj : j%2500<1250) :
    mon t y u (i+j) = mon t y u i * mon t y u j := by
  unfold mon
  rw [show (i+j)%50 = i%50+j%50 by omega,show (i+j)/50%50 = i/50%50+j/50%50 by omega,
    show (i+j)/2500=i/2500+j/2500 by omega, pow_add,pow_add,pow_add]
  ring

end Young320.FoldPack

namespace Young320.FoldPack
open Finset
variable {R : Type} [CommRing R]

structure W where
  raw : ℕ
  ok : Bool := true

def red (x : ℕ) := Nat.land x (Nat.mul 31 (ones 365000))
def clean (x : ℕ) := Nat.beq (Nat.land x (block 73)) x
def even (x : ℕ) := Nat.beq (Nat.land x (ones 365000)) 0

def enc (i : ℕ) := W.mk (Nat.shiftLeft 1 (Nat.mul 29 i)) true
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
  a.ok = true → ∃ f : ℕ → ℕ, Small f ∧ a.raw = pack 365000 f ∧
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

theorem red_eq {f : ℕ → ℕ} (hf : Fits 365000 f) :
    red (pack 365000 f) = pack 365000 (fun i => f i%32) := by
  change pack 365000 f &&& 31*ones 365000 = _
  have h := pack_shift (k:=0) (b:=5) hf (by decide)
  simpa only [Nat.shiftRight_zero,show (2:ℕ)^5=32 by decide,show (32:ℕ)-1=31 by decide] using h

theorem sem_red (hb : b≤5) {f : ℕ → ℕ} (hf : Fits 365000 f)
    (he : a.raw = red (pack 365000 f))
    (hv : Div2 b (val (mon t y u) f) x) :
    ∃ g : ℕ → ℕ, Small g ∧ a.raw=pack 365000 g ∧ Div2 b (val (mon t y u) g) x :=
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
    change 31*f i<2^29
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

end Young320.FoldPack

namespace Young320.FoldPack
open Finset
variable {R : Type} [CommRing R]
variable {t y u : R} {b : ℕ} {a : W} {x : R}

theorem twice {f : ℕ → ℕ} (hf : Small f) (he : even (pack 365000 f) = true) :
    ∃ g : ℕ → ℕ, Small g ∧ pack 365000 f = 2*pack 365000 g ∧
      ∀ m : ℕ → R, val m f = 2*val m g := by
  simp only [even,Nat.beq_eq] at he
  have hh : pack 365000 (fun i => f i%2) = pack 365000 (fun _ => 0) := by
    have h := pack_shift (k:=0) (b:=1) hf.fits (by decide)
    rw [pack_zero,← he]
    symm
    change pack 365000 f &&& ones 365000 = _
    simpa only [Nat.shiftRight_zero,Nat.pow_one,show (2:ℕ)-1=1 by decide,Nat.one_mul] using h
  have hh' : ∀ i < 365000, f i=2*(f i/2) := by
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

theorem sem_enc (t y u : R) (b i : ℕ) (hi : i<365000) :
    Sem t y u b (enc i) (mon t y u i) := by
  intro _
  refine ⟨fun j => if j=i then 1 else 0,?_,?_,?_⟩
  · intro j _
    change (if j=i then 1 else 0 : ℕ) < 32
    split <;> decide
  · rw [pack_sum,Finset.sum_eq_single_of_mem i (mem_range.mpr hi)]
    · change 1 <<< (29*i)=_
      rw [Nat.shiftLeft_eq,if_pos rfl]
    · intro j _ hj
      simp [hj]
  · unfold val
    rw [Finset.sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp only [if_true,Nat.cast_one,one_mul]
      exact Div2.refl _ _
    · intro j _ hj
      simp [hj]

def witness (x : ℕ) : W := ⟨red x, decide (x < 1 <<< 10585000)⟩

theorem sem_witness (t y u : R) (x : ℕ) :
    ∃ r : R, Sem t y u 1 (witness x) r := by
  by_cases h : (witness x).ok=true
  · change decide (x < 1 <<< 10585000)=true at h
    have hh := of_decide_eq_true h
    rw [Nat.shiftLeft_eq,Nat.one_mul] at hh
    obtain ⟨f,hf,hp⟩ := represent (n:=365000) hh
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

end Young320.FoldPack

namespace Young320.FoldPack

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
  simpa only [mon,show (0:ℕ)%50=0 by decide,show (0:ℕ)/50=0 by decide,show (0:ℕ)/2500=0 by decide,pow_zero,one_mul]
    using sem_enc t y u b 0 (by decide)

theorem sem_t (t y u : R) (b : ℕ) : Sem t y u b (enc 1) t := by
  simpa only [mon,show (1:ℕ)%50=1 by decide,show (1:ℕ)/50=0 by decide,
    show (1:ℕ)/2500=0 by decide,Nat.zero_mod,pow_zero,pow_one,mul_one]
    using sem_enc t y u b 1 (by decide)

theorem sem_y (t y u : R) (b : ℕ) : Sem t y u b (enc 50) y := by
  simpa only [mon,show (50:ℕ)%50=0 by decide,show (50:ℕ)/50=1 by decide,
    show (1:ℕ)%50=1 by decide,show (50:ℕ)/2500=0 by decide,pow_zero,pow_one,one_mul,mul_one]
    using sem_enc t y u b 50 (by decide)

theorem sem_u (t y u : R) (b : ℕ) : Sem t y u b (enc 2500) u := by
  simpa only [mon,show (2500:ℕ)%50=0 by decide,show (2500:ℕ)/50=50 by decide,
    show (50:ℕ)%50=0 by decide,show (2500:ℕ)/2500=1 by decide,pow_zero,pow_one,one_mul]
    using sem_enc t y u b 2500 (by decide)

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

end Young320.FoldPack

-- MODULE: FoldAlu
namespace Young320.FoldCore

structure Vec (A : Type) where
  h : A
  g : A
  v : A
  d : A
  l : A
  z : A
  q : A

namespace Vec
def shift {A : Type} [OfNat A 2] [Mul A] [Sub A] (s : Vec A) : Vec A :=
  ⟨s.h*s.h-2*(s.g*s.z),s.g*s.g,s.v*s.v,s.d*s.d-2*(s.l*s.l),s.l*s.l,s.z*s.z,s.q*s.q⟩

def map {A B : Type} (φ : A → B) (s : Vec A) : Vec B :=
  ⟨φ s.h,φ s.g,φ s.v,φ s.d,φ s.l,φ s.z,φ s.q⟩
end Vec

inductive E
  | one | h | g | v | d | l | z | q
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
  | z => s.z
  | q => s.q
  | plus a b => ev s a + ev s b
  | times a b => ev s a * ev s b
  | neg a => -(ev s a)

def subE : E → E
  | one => 1
  | h => h*h-2*(g*z)
  | g => g*g
  | v => v*v
  | d => d*d-2*(l*l)
  | l => l*l
  | z => z*z
  | q => q*q
  | plus a b => subE a + subE b
  | times a b => subE a * subE b
  | neg a => -subE a

def delta : E → E
  | one | l | g | v | z | q => 1-1
  | h => g*z
  | d => l*l
  | plus a b => delta a + delta b + a*b
  | times a b => delta a * (b*b) + subE a * delta b
  | neg a => a*a-delta a

variable {A : Type} [CommRing A]

theorem ev_subE (s : Vec A) (e : E) : ev s (subE e)=ev s.shift e := by
  induction e with
  | h => change s.h*s.h + -((1+1)*(s.g*s.z)) = s.h*s.h-2*(s.g*s.z);ring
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
  | h => change (2:A)*(s.g*s.z) = s.h*s.h-(s.h*s.h-2*(s.g*s.z));ring
  | g => change (2:A)*(1 + -1) = s.g*s.g-s.g*s.g;ring
  | v => change (2:A)*(1 + -1) = s.v*s.v-s.v*s.v;ring
  | d => change 2*(s.l*s.l) = s.d*s.d-(s.d*s.d-2*(s.l*s.l));ring
  | z => change (2:A)*(1 + -1) = s.z*s.z-s.z*s.z;ring
  | q => change (2:A)*(1 + -1) = s.q*s.q-s.q*s.q;ring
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
end Young320.FoldCore

namespace Young320.FoldPack
open Young320.FoldCore

variable {R : Type} [CommRing R]
variable {t y u : R}

structure Valid (t y u : R) (w : Vec W) (s : Vec R) : Prop where
  h : Sem t y u 5 w.h s.h
  g : Sem t y u 5 w.g s.g
  v : Sem t y u 5 w.v s.v
  d : Sem t y u 5 w.d s.d
  l : Sem t y u 5 w.l s.l
  z : Sem t y u 5 w.z s.z
  q : Sem t y u 5 w.q s.q

def next (e : E) : ℕ → Vec W → W
  | 0,w => e.ev w
  | j+1,w => let v := next e j w; half (v*v-next e j w.shift)

theorem Valid.shift_ok {w : Vec W} {s : Vec R} (H : Valid t y u w s) :
    Valid t y u w.shift s.shift := by
  have hb : 5≤5 := le_rfl
  have h2 := sem_two t y u 5 hb
  exact ⟨sem_sub hb (sem_mul hb H.h H.h) (sem_mul hb h2 (sem_mul hb H.g H.z)),sem_mul hb H.g H.g,
    sem_mul hb H.v H.v,
    sem_sub hb (sem_mul hb H.d H.d) (sem_mul hb h2 (sem_mul hb H.l H.l)),
    sem_mul hb H.l H.l,sem_mul hb H.z H.z,sem_mul hb H.q H.q⟩

theorem Valid.ev_ok {w : Vec W} {s : Vec R} (H : Valid t y u w s) (e : E) :
    Sem t y u 5 (e.ev w) (e.ev s) := by
  induction e with
  | one => exact sem_one t y u 5
  | h => exact H.h
  | g => exact H.g
  | v => exact H.v
  | d => exact H.d
  | l => exact H.l
  | z => exact H.z
  | q => exact H.q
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

end Young320.FoldPack

namespace Young320.FoldCore

def expr : E :=
  let w := E.h
  let a := E.g
  let z0 := E.z
  let p := E.v
  let q0 := E.q
  let d0 := E.d
  let l0 := E.l
  let m := p-q0
  let n := p+q0
  let R := a+z0
  (2*w*l0*w*m)*(w*l0*n)+(w*a*d0*m)*(z0*d0*n)-(2*w*a*l0*m)*(2*z0*l0*n)+
    (d0*R*z0*p)*(l0*R*p)-(d0*R*a*q0)*(l0*R*q0)+
    (d0*w*q0)*(l0*w*(2*a+z0)*q0)-(d0*w*p)*(l0*w*(a+2*z0)*p)+
    (2*l0*w*p*(z0-a))*(l0*w*q0)-(2*l0*p*q0*R)*(l0*(z0-a)*R)

def start {A : Type} [OfNat A 1] [Mul A] [Add A] [Sub A] (w r e : A) : Vec A :=
  let a := e*e
  let s := w*w
  let p := r-e
  ⟨w,a,p,(s+1)*(r*r)+s,w*(a+a*a),1-a,1-p⟩

open FoldPack
def init : Vec W := start (enc 1) (enc 50) (enc 2500)
def raw (j : ℕ) := next expr j init

theorem init_ok {A : Type} [CommRing A] (w r e : A) : Valid w r e init (start w r e) := by
  have x := sem_t w r e 5
  have y := sem_y w r e 5
  have u := sem_u w r e 5
  have o := sem_one w r e 5
  have a := sem_mul le_rfl u u
  have s := sem_mul le_rfl x x
  have p := sem_sub le_rfl y u
  exact ⟨x,a,p,sem_add le_rfl (sem_mul le_rfl (sem_add le_rfl s o)
    (sem_mul le_rfl y y)) s,sem_mul le_rfl x (sem_add le_rfl a (sem_mul le_rfl a a)),
    sem_sub le_rfl o a,sem_sub le_rfl o p⟩

end Young320.FoldCore

-- MODULE: FoldVerify
namespace Young320.FoldCore
open FoldPack

def spaces : ℕ → ℕ → ℕ → ℕ
  | 0, _, z => z
  | k+1, n, z =>
    let w := Nat.shiftLeft 1 k
    let gap := Nat.mul w 29
    let mask := Nat.mul (Nat.sub (Nat.shiftLeft 1 w) 1)
      (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n gap)) 1)
        (Nat.sub (Nat.shiftLeft 1 gap) 1))
    spaces k (Nat.mul n 2) (Nat.land (Nat.lor z (Nat.shiftLeft z (Nat.mul 28 w))) mask)

def rows : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,z => Nat.add (Nat.land z 4294967295) (Nat.shiftLeft (rows n (Nat.shiftRight z 32)) 50)
def planes : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,z => Nat.add (spaces 11 2 (rows 22 z)) (Nat.shiftLeft (planes n (Nat.shiftRight z 704)) 72500)
def load28 (n z : ℕ) : W := witness (planes n z)

def g2 : W := load28 13 0x7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c000000780000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022000000780000006c0000001800000158000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066000000000000000000000000000001f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330000006600000044000000cc000000fc0000010800000058000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000660000000000000044000000cc000001f8000000f00000005800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000550000006600000066000001ba0000012600000024000001ec0000000800000160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe0000000000000022000000cc000001e0000000f000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005500000000000000bb00000088000001b00000011000000080000001a0000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000154000001fe0000017600000154000000a0000001e0000000e000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015400000198000001dc0000008800000138000001d000000040000001800000018000000100
def g3 : W := load28 29 0x7f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fc000007f80000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f800000000000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fa000007f80000044000000780000001e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe000000000000000000000000000001e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000001fe0000006600000000000000f0000001e000001520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe000000000000006600000000000006180000000000001f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080800001fe00000055000000660000071600000a1400001b780000107000006aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000181800000000000000000000000000005fa00000c0c000007f800000ff0000062200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0c0000181800000000000000000000303000017e800001cd000001be400003c4800006bb000002f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018180000000000000000000000000001a1a00000c0c000018d400000c0c000077600000033000001620000000000000000000000000000000000000000000000000000000000000000000000000000000a0a000018180000000000000000000028280001a1a00000752000004c8000044c6000048a000003950000038e0000046e0000000000000000000000000000000000000000000000000000000000000000000000000000001e1e0000000000000000000000000000b8b80001e1e00000c0c0000181800001ffe00002fd0000013200000264000006c6000000000000000000000000000000000000000000000000000000000000000f0f00001e1e00007e7e0000000000003c3c00015958000179780001b1b0000000f00006876000044f600004510000073b0000057e0000010a000000000000000000000000000000000000000000000000000000000000001e1e0000000000007e7e00000000000141400001e1e00001292800003030000405e00001fe000007e660000033000001d180000000000005100000000000000000000000000000000000000000000000777700001e1e0000414100007e7e00005c5c00018d8c00003c3c000767600005d2a0000637d00003ad100001cae000065c600004364000025f8000038f000007cd80000000000000000000000000000000000000000000006666000000000000000000000000000024240000cccc0006f6f00003c3c00004f2900007b7b0000000000004fb0000052ba00007c7c00003df8000078f0000047580000000000000000000000000000033330000666600001e1e0000000000000c0c000117160001d1d000032b280006ad9800003e5800041208000030300007aef00006bb000004700000000d40000243400005fc800000f800000000000000000000000000000066660000000000001e1e000000000001c5c40000cccc00023a3800033330000583e00002828000063028000737300007b72000075ec0000471400004b3c000018980000593000002d2000000000000005555000066660000111100001e1e000072720001c5c4000072720005e7e2000695c60005c7a400013c2c0004fae000038e0000027d10000704600005de00000486c000005a800005c90000035e000003680000000000000000000000000000000000000000000000aaaa0001fffe000533360005999c00077d7a0003fffc0003535000044440000366300004ab50000408c000031a800003ac000005fa000006d2000001540000037000000000000000000000000000000033330001555400003c3c00015554000465610001f5f4000543460005bdb8000004c8000537980004c8f000052f800000ffc00004890000062c000006d20000032c00000658000000a000000000000000000000000000000133320001fffe0007c3c40003333000019594000666600006585e000222200004d01800029d6000034080000437000006f2800000cc000002440000055000000290000005a0000000a000000000000000555500013332000188890006969000028d8f0005b7b20000c9c9000585800007aaf800032fe000053db0000096000007fd000002d48000068b000006620000057000000568000002d0000005a0000007800000000000000000000000000000026664000600060007696e0001fffe00023a380001111000063e38000666600000e6800001818000028d800002fd0000016e000002ec000005e000000550000001e00000044000000600000000000000000000000266640000000000003c3c000222200006b2b40001f1f00006b6b000045ba0000761000005f6c000045e000005a00000061e0000045c0000065800000090000005a0000000000000048000000300000000000000055550000000000005ddd80002aaa8000505000003bbb800072f280004b4b000062c800000000000013a800007ad00000486000003b800000128000004b00000048000000000000002800000050000000600000005555000033330000222200005a5a0000505000003f3f0000313100005e5e00002c8600002e480000145000001e000000280000002f400000510000001e000000060000004800000050000000000000000000000040000
def w1 : W := load28 9 0xcc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc000000cc000001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc00000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0000013200000088000001680000017c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000001fe00000154000001980000012c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0000000000000033000000000000012c000000cc00000170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000001fe0000016700000000000001e0000001e0000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe000002a80000039a00000088000003c0000002800000012000000080
def w2a : W := load28 25 0x55400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055400000554000002700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000554000005540000072400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055500000556000004cc000006bc00000304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055500000554000007750000008a000007080000031c000001a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055500000554000002210000008a0000025c0000034c000006440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400005540000033500000088000000f40000044a0000034c0000048c00000034000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000022400000550000006100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000140000553000002af00000194000005da00000759000006cc000001c4000007d4000002a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000140000552400002ad00000668000002220000020d000002800000002400000574000001340000000000000000000000000000000000000000000000000000000000000000000000000000000050000001600007f9c000055a40000336000007fd000002a900000418000005e0000006e60000022c0000043c000004d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000551000002a90000033d0000077e00000021000001300000046000000460000003c00000000000000000000000000000000000000000000000000000000000000000500000014000000710000001e0000003c000055d00000080c0000779800002c100000206000004d400000272000005f80000007c000002f00000000000000000000000000000000000000000000000000000000000000000500000014000000650000003e00007fa8000000580000112400000828000006f0000052c00000784000006620000028c000004cc000006d40000000000000000000000000000000000000000000000011000000140000006500000082000001fd00007fcc000000ac0000458c00000fbc00004d40000031a0000039c000004b9000001ca000006cc0000034c000004b00000000000000000000000000000000000000000000000000000000000000001100000000000000110000000000000020000000f000002a8000002a1000006e80000008600000500000001b000000504000001b00000078000000000000000000000000000000001100000000000000550000006c000001910000011200007dcf00002ad200004c100000777c0000042c00000aa8000058800000070000006580000073400000460000003e00000068000000000000000000000000000000001100000000000000550000004e000001ad0000016a00007dbd00002aea0000335400005d840000377000003138000013a000005f2000005a8000000e8000000a0000007a000000180000000000000000000000002200000069000000ee0000006c0000034800000093000002640000058a000055f200004d0000001c8000005428000000d0000067600000704000006f8000003b000000560000001400000030000000000000000000000000000000001100000000000000550000000a000001fd0000017e00007de100002a2400004c9800005d5800000c20000028c0000040c00000630000001600000048000000440000000800000050000000000000000044000000220000006c000001b00000023800000270000005ae000007cc00005d680000034c000000c800001e300000652000006fc00000038000000f0000000e0000003000000010000000000000004000000000000000004400000000000000140000015e00000298000001f4000004a00000047c0000242c000003f800007ea000003040000076000000148000006f0000001600000060000000700000005000000060000000400000000088000001e0000001c7000006280000011a000006b000000be8000078ba0000249400005e0800006760000034a0000027400000558000002c0000002200000044000000680000002000000020000000400000000000
def w2b : W := load28 25 0x2a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a0000002a0000004e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a0000002a0000006400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000006a0000001900000057000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000002a0000004e00000051000000e1000000e3000001350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000002a0000006400000051000000cb000000e90000014900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000002a000000c6000000110000009e000001c8000000e9000001100000018700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000002000000000000000c4000000aa000001c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000028000000ca000000b5000001b3000000fb000000cb00000158000000b80000017b000000ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000028000000e2000000f5000001cc00000004000000e100000050000000840000002e000000590000000000000000000000000000000000000000000000000000000000000000000000000000000a0000002c000000c7000001e2000000a60000005f0000007500000182000001bd0000001c0000003a00000007000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000008a00000075000001c60000012e00000125000001270000008c0000008c00000186000000000000000000000000000000000000000000000000000000000000000a00000028000000e20000003c000000780000010a00000109000001de0000027a00000181000002180000010f000001eb000000da00000092000000000000000000000000000000000000000000000000000000000000000a00000028000000ca0000007c000000af000000b00000006a00000141000002ef00000025000002720000008c0000017a0000014d000001c200000000000000000000000000000000000000000000002200000028000000ca00000104000003fa000000670000015800000390000001660000031900000526000003f00000054d0000032f0000023d000001bd00000078000000000000000000000000000000000000000000000000000000000000002200000000000000220000000000000040000001e00000005500000175000000dd000001d1000000a00000003600000121000001370000010e0000000000000000000000000000002200000000000000aa000000d8000003220000022400000461000000f1000001b900000016000007570000014400000cbd0000050b00000a3e00000536000004660000026f0000019a0000000000000000000000000000002200000000000000aa0000009c0000035a000002d40000048500000081000000ce000000b3000007890000011300000c6b000004fa00000a400000054d00000500000003e60000012f000000000000000000000044000000d2000001dc000000d80000069000000126000004c800000b140000014e0000039900000a33000002fa00000baa00001a1400000a6a0000193900000cc100000d2600000587000001f20000000000000000000000000000002200000000000000aa00000014000003fa000002fc0000043d0000011d000000a90000010b0000065e000001d000000f0e000004c2000008db000005c00000043700000357000000d8000000000000008800000044000000d80000036000000470000004e000000b5c00000f980000107a000006980000019000000f530000179d00000d5200002d2a00001e000000340a00001f6e00001d4f000009480000001a00000000000000880000000000000028000002bc00000530000003e800000940000008f800001d0d000007f0000002bf000006e6000013ff0000042d00003de30000123e0000203d0000145e0000176000000f35000000b500000110000003c00000038e00000c500000023400000d60000017d000000e8b00001c7d000025890000020c00000f26000027e900000ea500002870000049f200003300000056dc00002fe20000285200001ea800000127

def sqr {A : Type} [Mul A] (v : A) := v*v

def den {A : Type} [Mul A] [Add A] (e : A) := e+e*e

def unitP {A : Type} [OfNat A 1] [Mul A] [Add A] (w r e : A) :=
  (w+1)*(r*r+w*(den e+r*r+r))

def p1 {A : Type} [OfNat A 1] [Mul A] [Add A] (w r e : A) :=
  let t := den e
  let w2 := w*w
  let r2 := r*r
  let w3 := w2*w
  let r3 := r2*r
  let a := w*(w+1)
  let b := w2*r2+w3+r2
  let c := w3*r3+w*r3+w3+w2*r
  a*(t*t)+b*t+c

def w0 := enc 1
def r0 := enc 50
def e0 := enc 2500
def g1 : W := p1 w0 r0 e0
def uu : W := unitP w0 r0 e0
def tt : W := den e0
def fourth {A : Type} [Mul A] (a : A) := sqr (sqr a)
def eighth {A : Type} [Mul A] (a : A) := sqr (fourth a)
def rChk (i : ℕ) (q t : W) := zero (raw i - sqr (q*uu*t))
def allChecks := rChk 1 g1 (sqr tt) && rChk 2 g2 (fourth tt) && rChk 3 g3 (eighth tt)

set_option maxHeartbeats 1700000 in
theorem reduced : allChecks=true := by decide +kernel
end Young320.FoldCore

-- MODULE: Packed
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

-- MODULE: FoldBin
namespace Young320.Binary
open Finset Polynomial
open Young320.Packed (pack Fits ones pack_sum pack_bit bits_ext ones_eq)

def digit (x i : ℕ) : ℕ := if x.testBit (i*26) then 1 else 0
def low (n x : ℕ) : ℕ := Nat.land x (ones n)
def cut (n x : ℕ) : ℕ := Nat.shiftRight x (Nat.mul 26 n)
def ok (n x : ℕ) : Bool := Nat.beq (low n x) x
def plus (x y : ℕ) : ℕ := x ^^^ y
def mul (n m x y : ℕ) : ℕ := low (Nat.add n m) (Nat.mul x y)

theorem digit_le (x i : ℕ) : digit x i ≤ 1 := by unfold digit; split <;> omega
theorem digit_fits (x n : ℕ) : Fits n (digit x) :=
  fun i _ => (digit_le x i).trans_lt (by decide)

theorem low_eq (n x : ℕ) : low n x = pack n (digit x) := by
  apply bits_ext
  intro i j hj
  have hf : Fits n (fun _ => 1) := fun _ _ => by change 1<(2:ℕ)^26; decide
  change (x &&& ones n).testBit _ = _
  rw [Nat.testBit_and,ones_eq,pack_bit hf i hj,pack_bit (digit_fits x n) i hj]
  by_cases hi : i< n
  · rw [if_pos hi,if_pos hi]
    cases j with
    | zero =>
      simp only [Nat.add_zero,digit,Nat.testBit_zero]
      cases x.testBit (i*26) <;> decide
    | succ j =>
      have u : (1:ℕ)<2^(j+1) := Nat.one_lt_two_pow (by omega)
      rw [Nat.testBit_lt_two_pow u,Nat.testBit_lt_two_pow ((digit_le x i).trans_lt u)]
      simp
  · simp [hi]

theorem ok_iff (n x : ℕ) : ok n x=true ↔ low n x=x := by
  simp only [ok,Nat.beq_eq]

def convolution (n m : ℕ) (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range n, ∑ j ∈ range m, if i+j=k then f i*g j else 0

theorem fits_convolution {n : ℕ} (hn : n<2^26) (m x y : ℕ) :
    Fits (n+m) (convolution n m (digit x) (digit y)) := by
  intro k _
  calc
    _ ≤ ∑ _i ∈ range n, (1:ℕ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases h : i≤ k ∧ k-i< m
      · rw [Finset.sum_eq_single_of_mem (k-i) (mem_range.mpr h.2)]
        · rw [if_pos (by omega)]
          exact (Nat.mul_le_mul (digit_le x i) (digit_le y (k-i))).trans (by decide)
        · intro j _ e
          rw [if_neg (by omega)]
      · rw [Finset.sum_eq_zero]
        · omega
        · intro j hj
          have := mem_range.mp hj
          rw [if_neg (by omega)]
    _ < _ := by simpa only [sum_const,card_range,smul_eq_mul,mul_one] using hn

def value {A : Type} [Semiring A] (z : A) (n : ℕ) (f : ℕ → ℕ) : A :=
  ∑ i ∈ range n, (f i:A) * z^i

theorem value_mul {A : Type} [CommSemiring A] (z : A) (n m : ℕ) (f g : ℕ → ℕ) :
    value z n f * value z m g = value z (n+m) (convolution n m f g) := by
  unfold value
  calc
    _ = ∑ i ∈ range n, ∑ j ∈ range m, ∑ k ∈ range (n+m),
        ((if i+j=k then f i*g j else 0 : ℕ):A) * z^k := by
      rw [sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := mem_range.mp hi
      have := mem_range.mp hj
      rw [Finset.sum_eq_single_of_mem (i+j) (mem_range.mpr (by omega))]
      · rw [if_pos rfl,pow_add,Nat.cast_mul]
        ring
      · intro k _ hk
        simp [Ne.symm hk]
    _ = _ := by
      symm
      simp only [convolution,Nat.cast_sum,sum_mul]
      rw [sum_comm]
      exact Finset.sum_congr rfl (fun i _ => sum_comm)

theorem raw_mul {n m x y : ℕ} (hx : ok n x=true) (hy : ok m y=true) :
    x*y=pack (n+m) (convolution n m (digit x) (digit y)) := by
  have e (k : ℕ) (g : ℕ → ℕ) : pack k g = value ((2:ℕ)^26) k g := by
    rw [pack_sum]
    unfold value
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_id,←Nat.pow_mul]
  have ex : x=value ((2:ℕ)^26) n (digit x) :=
    ((ok_iff n x).mp hx).symm.trans ((low_eq n x).trans (e _ _))
  have ey : y=value ((2:ℕ)^26) m (digit y) :=
    ((ok_iff m y).mp hy).symm.trans ((low_eq m y).trans (e _ _))
  exact (congrArg₂ Nat.mul ex ey).trans ((value_mul _ _ _ _ _).trans (e _ _).symm)

variable (K : Type) [Field K]

noncomputable def poly (n x : ℕ) : K[X] :=
  ∑ i ∈ range n, if x.testBit (i*26) then X^i else 0

theorem poly_value (n x : ℕ) : poly K n x=value X n (digit x) := by
  unfold poly value
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold digit
  split <;> simp

theorem poly_low {n m : ℕ} (h : m≤ n) (x : ℕ) : poly K m (low n x)=poly K m x := by
  unfold poly
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : (low n x).testBit (i*26)=x.testBit (i*26) := by
    rw [low_eq]
    have q := pack_bit (digit_fits x n) i (show 0<26 by decide)
    rw [Nat.add_zero,if_pos ((mem_range.mp hi).trans_le h),Nat.testBit_zero] at q
    rw [q]
    unfold digit
    cases x.testBit (i*26) <;> decide
  rw [he]

theorem poly_zero (n : ℕ) : poly K n 0=0 := by simp [poly]

theorem poly_cut (n m x : ℕ) :
    poly K (n+m) x=poly K n x+X^n*poly K m (cut n x) := by
  unfold poly
  rw [Finset.sum_range_add,Finset.mul_sum]
  refine congrArg (fun p : K[X] => _ + p) (Finset.sum_congr rfl (fun i _ => ?_))
  change (if x.testBit ((n+i)*26) then X^(n+i) else 0)=
    X^n*(if (x >>> (26*n)).testBit (i*26) then X^i else 0)
  rw [Nat.testBit_shiftRight,show (n+i)*26=26*n+i*26 by omega,pow_add]
  split <;> simp

variable [CharP K 2]

theorem poly_pack {n : ℕ} {f : ℕ → ℕ} (hf : Fits n f) :
    poly K n (pack n f)=value X n f := by
  unfold poly value
  refine Finset.sum_congr rfl fun i hi => ?_
  have q := pack_bit hf i (show 0<26 by decide)
  rw [Nat.add_zero,if_pos (mem_range.mp hi),Nat.testBit_zero] at q
  have two : (2 : K[X])=0 := by
    simpa only [map_ofNat,map_zero,Nat.cast_ofNat] using
      congrArg (C : K →+* K[X]) (CharP.cast_eq_zero K 2)
  have hcast : (f i:K[X])=(↑(f i%2) : K[X]) := by
    calc
      _ = ↑(f i%2 + 2 * (f i/2) : ℕ) := congrArg Nat.cast (Nat.mod_add_div _ _).symm
      _ = _ := by rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,two,zero_mul,add_zero]
  rw [q,hcast]
  rcases (by omega : f i%2=0 ∨ f i%2=1) with e|e <;> simp [e]

theorem poly_plus (n x y : ℕ) :
    poly K n (plus x y)=poly K n x+poly K n y := by
  have two : (2 : K[X])=0 := by
    simpa only [map_ofNat,map_zero,Nat.cast_ofNat] using
      congrArg (C : K →+* K[X]) (CharP.cast_eq_zero K 2)
  unfold poly
  rw [← sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have dup (a : K[X]) : a+a=0 := by rw [←two_mul,two,zero_mul]
  unfold plus
  rw [Nat.testBit_xor]
  cases x.testBit (i*26) <;> cases y.testBit (i*26) <;> simp [dup]

theorem poly_mul {n m x y : ℕ} (hn : n<2^26) (hx : ok n x=true) (hy : ok m y=true) :
    poly K (n+m) (mul n m x y)=poly K n x*poly K m y := by
  change poly K (n+m) (low (n+m) (x*y))=_
  rw [poly_low K le_rfl,raw_mul hx hy,poly_pack K (fits_convolution hn m x y),
      poly_value K n,poly_value K m,value_mul]

end Young320.Binary

namespace Young320.Binary
open Polynomial
open Young320.Packed (pack pack_lt)

theorem ok_low (n x : ℕ) : ok n (low n x)=true := by
  rw [ok_iff]
  change ((x &&& _) &&& _) = _
  rw [Nat.and_assoc,Nat.and_self]
  rfl

theorem cut_ok {n x : ℕ} (h : ok n x=true) : cut n x=0 := by
  have hh := (ok_iff n x).mp h
  rw [low_eq] at hh
  change x >>> (26*n) = 0
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (hh ▸ pack_lt (digit_fits x n))

variable (K : Type) [Field K]

theorem poly_pad {n x : ℕ} (h : ok n x=true) (m : ℕ) :
    poly K (n+m) x=poly K n x := by
  rw [poly_cut,cut_ok h,poly_zero,mul_zero,add_zero]

theorem poly_widen {n m x : ℕ} (h : ok n x=true) (le : n≤ m) :
    poly K m x=poly K n x := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
  exact poly_pad K h a

structure Mod where
  d : ℕ
  p : ℕ
  r : ℕ

namespace Mod

def quo (m : Mod) (z : ℕ) : ℕ :=
  cut m.d (mul m.d (m.d+1) (cut m.d z) m.r)

def diff (m : Mod) (z : ℕ) : ℕ :=
  plus z (mul m.d (m.d+1) (m.quo z) m.p)

def okred (m : Mod) (z : ℕ) : Bool :=
  ok m.d (m.quo z) && ok (m.d+1) m.p && ok m.d (m.diff z)

def red (m : Mod) (z : ℕ) : ℕ := low m.d (m.diff z)
def product (m : Mod) (x y : ℕ) : ℕ := m.red (mul m.d m.d x y)
def okmul (m : Mod) (x y : ℕ) : Bool := ok m.d x && ok m.d y && m.okred (mul m.d m.d x y)

noncomputable def divisor (m : Mod) : K[X] := poly K (m.d+1) m.p
noncomputable def asPoly (m : Mod) (x : ℕ) : K[X] := poly K m.d x

variable [CharP K 2]

theorem red_eq (m : Mod) (hd : m.d < 2^26) (z : ℕ) (h : m.okred z=true) :
    m.asPoly K (m.red z)=poly K (m.d+(m.d+1)) z + m.asPoly K (m.quo z)*m.divisor K := by
  simp only [okred,Bool.and_eq_true] at h
  unfold asPoly divisor red
  rw [poly_low K le_rfl,←poly_widen K h.2 (show m.d≤ m.d+(m.d+1) by omega)]
  unfold diff
  rw [poly_plus,poly_mul K hd h.1.1 h.1.2]

theorem product_eq (m : Mod) (hd : m.d < 2^26) (x y : ℕ) (h : m.okmul x y=true) :
    m.asPoly K (m.product x y)=m.asPoly K x*m.asPoly K y +
      m.asPoly K (m.quo (mul m.d m.d x y))*m.divisor K := by
  simp only [okmul,Bool.and_eq_true] at h
  unfold product
  rw [red_eq K m hd _ h.2]
  have ho : ok (m.d+m.d) (mul m.d m.d x y)=true := ok_low _ _
  rw [poly_widen K ho (show m.d+m.d ≤ m.d+(m.d+1) by omega),poly_mul K hd h.1.1 h.1.2]
  rfl

theorem product_eval (m : Mod) (hd : m.d < 2^26) (c : K) (hc : eval c (m.divisor K)=0)
    (x y : ℕ) (h : m.okmul x y=true) :
    eval c (m.asPoly K (m.product x y))=eval c (m.asPoly K x)*eval c (m.asPoly K y) := by
  rw [product_eq K m hd x y h,eval_add,eval_mul,eval_mul,hc,mul_zero,add_zero]

end Mod
end Young320.Binary

-- MODULE: FoldBi
namespace Young320.Binary
open Polynomial Finset
open Young320.Packed (ones ones_eq pack_bit pack_lt pack Fits)

def repMask (D n : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul 26 D) n)) 1)
    (Nat.sub (Nat.shiftLeft 1 (Nat.mul 26 D)) 1)
def stripe (D n L : ℕ) : ℕ := Nat.mul (repMask D n) (ones L)
def select (D n L x : ℕ) : ℕ := Nat.land x (stripe D n L)
def narrow (D n L x : ℕ) : Bool := Nat.beq (select D n L x) x

theorem repMask_succ {D : ℕ} (hd : 0< D) (n : ℕ) :
    repMask D (n+1)=2^(26*D)*repMask D n+1 := by
  have hp : 1<(2:ℕ)^(26*D) := Nat.one_lt_two_pow (by omega)
  let b := (2:ℕ)^(26*D)
  let g : ℕ → ℕ := fun k => ∑ i ∈ range k, b^i
  have sg (k : ℕ) : g (k+1)=b*g k+1 := by
    unfold g
    rw [sum_range_succ',Finset.mul_sum]
    simp only [pow_succ',pow_zero]
  have hm (k : ℕ) : b^k=(b-1)*g k+1 := by
    induction k with
    | zero => simp [g]
    | succ k ih =>
      rw [Nat.pow_succ',ih,sg,Nat.mul_add,Nat.mul_one,Nat.mul_add (b-1),Nat.mul_one]
      rw [Nat.mul_left_comm b (b-1)]
      have : 0< b := Nat.zero_lt_of_lt hp
      omega
  have eq (k : ℕ) : repMask D k=g k := by
    change ((1 <<< (26*D*k))-1)/((1 <<< (26*D))-1)=_
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.one_mul,Nat.pow_mul]
    change (b^k-1)/(b-1)=g k
    rw [hm,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by unfold b; omega)]
  rw [eq,eq,sg]

theorem stripe_succ {D : ℕ} (hd : 0< D) (n L : ℕ) :
    stripe D (n+1) L=2^(26*D)*stripe D n L+ones L := by
  change repMask D (n+1) * ones L = 2^(26*D)*(repMask D n * ones L) + ones L
  rw [repMask_succ hd,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]

theorem stripe_bit {D L : ℕ} (hd : 0< D) (hl : L≤ D)
    {i n j : ℕ} (hi : i< n) (hj : j< D) :
    (stripe D n L).testBit ((D*i+j)*26)=decide (j< L) := by
  have fit : Fits L (fun _ => 1) := fun _ _ => by change 1<(2:ℕ)^26; decide
  have so : ones L < 2^(26*D) := by
    rw [ones_eq]
    exact (pack_lt fit).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [stripe_succ hd,Nat.testBit_two_pow_mul_add _ so]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,if_pos (by omega),ones_eq]
      have e := pack_bit fit j (show 0<26 by decide)
      rw [Nat.add_zero,Nat.testBit_zero] at e
      rw [e]; split <;> simp_all
    | succ i =>
      rw [Nat.mul_succ D i,if_neg (by omega),show (D*i+D+j)*26-26*D=(D*i+j)*26 by omega]
      exact ih (by omega)

theorem narrow_bit {D n L x : ℕ} (hd : 0< D) (hl : L≤ D) (h : narrow D n L x=true)
    {k : ℕ} (hk : k< D*n) (e : digit x k ≠ 0) : k%D< L := by
  have a : x &&& stripe D n L=x := Nat.eq_of_beq_eq_true h
  have b := congrArg (fun u : ℕ => u.testBit (k*26)) a
  rw [Nat.testBit_and] at b
  have q := stripe_bit hd hl
    (show k/D< n by rw [Nat.div_lt_iff_lt_mul hd,Nat.mul_comm];exact hk)
    (Nat.mod_lt k hd)
  rw [Nat.div_add_mod] at q
  rw [q] at b
  by_contra g
  rw [decide_eq_false g,Bool.and_false] at b
  exact e (by simp [digit,← b])

variable (K : Type) [Field K]
noncomputable def bi (D n x : ℕ) (t : K) : K[X] :=
  ∑ i ∈ range n, poly K D (cut (D*i) x) * (C t)^i

noncomputable def feat (D : ℕ) (t : K) (i : ℕ) : K[X] :=
  X^(i%D)*(C t)^(i/D)

noncomputable def fold (D n : ℕ) (t : K) (f : ℕ → ℕ) : K[X] :=
  ∑ i ∈ range n, (f i:K[X])*feat K D t i

theorem digit_cut (D i j x : ℕ) : digit (cut (D*i) x) j=digit x (D*i+j) := by
  unfold digit
  change (if (x >>> (26*(D*i))).testBit (j*26) then 1 else 0 : ℕ)=_
  rw [Nat.testBit_shiftRight,show (26*(D*i)+j*26)=(D*i+j)*26 by omega]

theorem bi_fold {D : ℕ} (hd : 0< D) (n x : ℕ) (t : K) :
    bi K D n x t=fold K D (D*n) t (digit x) := by
  induction n with
  | zero => simp [bi,fold]
  | succ n ih =>
    unfold bi fold at *
    rw [Finset.sum_range_succ,Nat.mul_succ,Finset.sum_range_add,ih,poly_value]
    refine congrArg (_ + ·) ?_
    unfold value
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have e := mem_range.mp hj
    rw [digit_cut,feat,Nat.mul_add_div hd,Nat.div_eq_of_lt e,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt e,mul_assoc]

theorem bi_pick {D n L x : ℕ} (hd : 0< D) (hl : L≤ D)
    {i : ℕ} (hi : i< n) :
    poly K D (cut (D*i) (select D n L x))=poly K L (cut (D*i) x) := by
  unfold poly
  rw [←Finset.sum_subset (Finset.range_mono hl)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have e := mem_range.mp hj
    have h : (cut (D*i) (select D n L x)).testBit (j*26)=
        (cut (D*i) x).testBit (j*26) := by
      change ((x &&& stripe D n L) >>> (26*(D*i))).testBit _ =
        (x >>> (26*(D*i))).testBit _
      rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_and,
        show 26*(D*i)+j*26=(D*i+j)*26 by omega,stripe_bit hd hl hi (e.trans_le hl),
        decide_eq_true e,Bool.and_true]
    rw [h]
  · intro j hj hn
    have g : ¬j< L := by simpa using hn
    have h : (cut (D*i) (select D n L x)).testBit (j*26)=false := by
      change ((x &&& stripe D n L) >>> (26*(D*i))).testBit _ = _
      rw [Nat.testBit_shiftRight,Nat.testBit_and,show 26*(D*i)+j*26=(D*i+j)*26 by omega,
        stripe_bit hd hl hi (mem_range.mp hj),decide_eq_false g,Bool.and_false]
    rw [h]; rfl

theorem feat_mul {D : ℕ} (hd : 0< D) (t : K) (i j : ℕ) (h : i%D+j%D< D) :
    feat K D t (i+j)=feat K D t i*feat K D t j := by
  have e : i+j=D*(i/D+j/D)+(i%D+j%D) := by
    rw [Nat.mul_add]
    have := Nat.div_add_mod i D
    have := Nat.div_add_mod j D
    omega
  unfold feat
  rw [e,Nat.mul_add_div hd,Nat.div_eq_of_lt h,Nat.add_zero,Nat.mul_add_mod,
    Nat.mod_eq_of_lt h,pow_add,pow_add]
  ring

theorem fold_mul {D n m L x y : ℕ} (hd : 0< D) (hl : L+L≤ D)
    (hx : narrow D n L x=true) (hy : narrow D m L y=true) (t : K) :
    fold K D (D*n) t (digit x)*fold K D (D*m) t (digit y) =
      fold K D (D*n+D*m) t (convolution (D*n) (D*m) (digit x) (digit y)) := by
  unfold fold
  calc
    _ = ∑ i ∈ range (D*n), ∑ j ∈ range (D*m), ∑ k ∈ range (D*n+D*m),
        ((if i+j=k then digit x i*digit y j else 0 : ℕ):K[X]) * feat K D t k := by
      rw [sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases a : digit x i=0
      · simp [a]
      by_cases b : digit y j=0
      · simp [b]
      have ai := narrow_bit hd (by omega) hx (mem_range.mp hi) a
      have bj := narrow_bit hd (by omega) hy (mem_range.mp hj) b
      have := mem_range.mp hi
      have := mem_range.mp hj
      rw [Finset.sum_eq_single_of_mem (i+j) (mem_range.mpr (by omega))]
      · rw [if_pos rfl,feat_mul K hd t i j (by omega),Nat.cast_mul]; ring
      · intro k _ hk
        simp [Ne.symm hk]
    _ = _ := by
      symm
      simp only [convolution,Nat.cast_sum,sum_mul]
      rw [sum_comm]
      exact Finset.sum_congr rfl (fun i _ => sum_comm)

variable [CharP K 2]

theorem fold_pack {n : ℕ} {f : ℕ → ℕ} (hf : Fits n f) (D : ℕ) (t : K) :
    fold K D n t (digit (pack n f))=fold K D n t f := by
  unfold fold
  refine Finset.sum_congr rfl fun i hi => ?_
  have q := pack_bit hf i (show 0<26 by decide)
  rw [Nat.add_zero,if_pos (mem_range.mp hi),Nat.testBit_zero] at q
  have two : (2 : K[X])=0 := by
    simpa only [map_ofNat,map_zero,Nat.cast_ofNat] using
      congrArg (C : K →+* K[X]) (CharP.cast_eq_zero K 2)
  have hcast : (f i:K[X])=(↑(f i%2) : K[X]) := by
    calc
      _ = ↑(f i%2 + 2 * (f i/2) : ℕ) := congrArg Nat.cast (Nat.mod_add_div _ _).symm
      _ = _ := by rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,two,zero_mul,add_zero]
  unfold digit
  rw [q,hcast]
  rcases (by omega : f i%2=0 ∨ f i%2=1) with e|e <;> simp [e]

theorem bi_mul {D n m L x y : ℕ} (hd : 0< D) (hl : L+L≤ D) (hn : D*n<2^26)
    (hx : narrow D n L x=true) (hy : narrow D m L y=true)
    (ax : ok (D*n) x=true) (ay : ok (D*m) y=true) (t : K) :
    bi K D (n+m) (x*y) t=bi K D n x t*bi K D m y t := by
  rw [bi_fold K hd,bi_fold K hd,bi_fold K hd,Nat.mul_add,raw_mul ax ay,
    fold_pack K (fits_convolution hn (D*m) x y),fold_mul K hd hl hx hy]

end Young320.Binary

namespace Young320.Binary

def spread : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k+1, n, x =>
    let w := Nat.shiftLeft 1 k
    let space := Nat.mul w 26
    let mask := Nat.mul (Nat.sub (Nat.shiftLeft 1 w) 1)
      (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n space)) 1)
        (Nat.sub (Nat.shiftLeft 1 space) 1))
    spread k (Nat.mul n 2) (Nat.land (Nat.lor x (Nat.shiftLeft x (Nat.mul 25 w))) mask)

def splitTape (h : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1,x =>
    let tail := splitTape h n (Nat.shiftRight x h)
    Nat.add (Nat.land x (Nat.sub (Nat.shiftLeft 1 h) 1))
      (Nat.shiftLeft tail (Nat.mul 2 h))

def scatter (k x : ℕ) : ℕ := spread k 2 x

def tape (k h n x : ℕ) : ℕ := scatter k (splitTape h n x)

end Young320.Binary

namespace Young320.Binary
open Polynomial Finset
open Young320.Packed (pack_lt)

theorem cut_zero (x : ℕ) : cut 0 x=x := by
  change x >>> (26*0)=x
  simp

theorem cut_cut (m n x : ℕ) : cut m (cut n x)=cut (m+n) x := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((x >>> (26*n)) >>> (26*m)).testBit i=(x >>> (26*(m+n))).testBit i
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  congr 1
  omega

theorem cut_plus (n x y : ℕ) : cut n (plus x y)=plus (cut n x) (cut n y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((x ^^^ y) >>> (26*n)).testBit i=((x >>> (26*n)) ^^^ (y >>> (26*n))).testBit i
  simp only [Nat.testBit_shiftRight,Nat.testBit_xor]

variable (K : Type) [Field K]

theorem bi_zero (D n : ℕ) (t : K) : bi K D n 0 t=0 := by
  have e (m : ℕ) : cut m 0=0 := by change (0:ℕ) >>> (26*m)=0; simp
  simp only [bi,e,poly_zero,zero_mul,Finset.sum_const_zero]

theorem bi_succ (D n x : ℕ) (t : K) :
    bi K D (n+1) x t=poly K D x + C t*bi K D n (cut D x) t := by
  unfold bi
  rw [Finset.sum_range_succ',Nat.mul_zero,cut_zero,pow_zero,mul_one,Finset.mul_sum,add_comm]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Nat.mul_succ,cut_cut,pow_succ',mul_left_comm]

theorem bi_one (D x : ℕ) (t : K) : bi K D 1 x t=poly K D x := by
  rw [bi_succ]
  simp [bi]

variable [CharP K 2]

theorem bi_plus (D n x y : ℕ) (t : K) :
    bi K D n (plus x y) t=bi K D n x t+bi K D n y t := by
  unfold bi
  simp only [cut_plus,poly_plus,add_mul,sum_add_distrib]

end Young320.Binary

-- MODULE: FoldTrace
namespace Young320.Fold
variable {K : Type*} [Field K] [CharP K 2]

def tr : ℕ → K → K
  | 0,_ => 0
  | k+1,x => tr k x ^ 2 + x

theorem two : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2

theorem sq_sum (x y : K) : (x+y)^2=x^2+y^2 := by
  rw [add_sq,two,zero_mul,zero_mul,add_zero]

theorem twist (x y : K) (k : ℕ) : (x+y)^(2^k)=x^(2^k)+y^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,pow_mul,ih,sq_sum,←pow_mul,←pow_mul]

theorem tr_telescope (a : K) (k : ℕ) : tr k (a^2+a)=a^(2^k)+a := by
  induction k with
  | zero => rw [tr,pow_zero,pow_one,←two_mul,two,zero_mul]
  | succ k ih =>
    rw [tr,ih,sq_sum,pow_succ (2:ℕ),pow_mul,add_assoc,←add_assoc (a^2),←two_mul,two,zero_mul,zero_add]

theorem tr_sq (x : K) (k : ℕ) : tr k (x^2)=tr k x ^ 2 := by
  induction k with
  | zero => simp [tr]
  | succ k ih => rw [tr,tr,ih,sq_sum]

theorem a_trace (x : K) (hx : 1+x≠0) (k : ℕ) :
    tr k (x/(1+x)^2) = x^(2^k)/(1+x^(2^k)) + x/(1+x) := by
  have e : x/(1+x)^2=(x/(1+x))^2+x/(1+x) := by
    field_simp
    conv_rhs => ring_nf
    simp [two]
  rw [e,tr_telescope,div_pow,twist,one_pow]

theorem one_of_add {x : K} (h : x+1=0) : x=1 := by
  have h' : x+1=1+1 := by rw [h,one_add_one_eq_two,two]
  exact add_right_cancel h'

theorem detect {x : K} {k : ℕ} (hx : 1+x≠0)
    (ht : tr k ((x/(1+x)^2)^2)=1) : x^(2^k)*x=1 := by
  have hz : 1+x^(2^k)≠0 := by rw [←one_pow (2^k),←twist];exact pow_ne_zero _ hx
  rw [tr_sq,a_trace x hx] at ht
  have e : x^(2^k)/(1+x^(2^k))+x/(1+x)=1 := by
    have hz' : (x^(2^k)/(1+x^(2^k))+x/(1+x)+1)^2=0 := by
      rw [sq_sum,ht,one_pow,←two_mul,two,zero_mul]
    have h0 := eq_zero_of_pow_eq_zero hz'
    exact one_of_add h0
  field_simp at e
  have h : x^(2^k)*x+1=0 := by
    calc
      _ = (1+x^(2^k))*(1+x)-(x^(2^k)*(1+x)+x*(1+x^(2^k)))+2*(x^(2^k)*x) := by ring
      _ = 0 := by rw [two,zero_mul,add_zero];exact sub_eq_zero.mpr (by rw [←e];ring)
  exact one_of_add h

theorem forced {n k : ℕ} {t : K} (ht : ∀ l : ℕ, t^l=1 → n∣l)
    (ht1 : 1+t≠0) (h : tr k ((t/(1+t)^2)^2)=1) : n∣2^k+1 :=
  ht _ (by rw [pow_succ];exact detect ht1 h)

theorem trace_forced {n k : ℕ} {y : K} (hy : y^n=1) (h1 : 1+y≠0)
    (hn : n∣2^k+1) : tr k (y/(1+y)^2)=1 := by
  have ey : y^(2^k)*y=1 := by
    rw [←pow_succ]
    obtain ⟨m,e⟩ := hn
    rw [e,pow_mul,hy,one_pow]
  have hz : 1+y^(2^k)≠0 := by rw [←one_pow (2^k),←twist];exact pow_ne_zero _ h1
  rw [a_trace y h1]
  field_simp
  linear_combination ey

theorem s_forced {n k : ℕ} {b c : K} (hb : b^n=1) (hc : c^n=1)
    (hn : n∣2^k+1) : ((b+c)^2/(1+b*c)^2)^(2^k)=(b+c)^2/(1+b*c)^2 := by
  have hp (x : K) (hh : x^n=1) : x^(2^k)*x=1 := by
    rw [←pow_succ]
    obtain ⟨m,e⟩ := hn
    rw [e,pow_mul,hh,one_pow]
  have eb := hp _ hb
  have ec := hp _ hc
  have en : b*c≠0 := mul_ne_zero (right_ne_zero_of_mul_eq_one eb) (right_ne_zero_of_mul_eq_one ec)
  rw [div_pow,←pow_mul,←pow_mul,mul_comm (2:ℕ),pow_mul,pow_mul,twist,twist,one_pow,mul_pow]
  rw [←div_pow,←div_pow,←mul_div_mul_right _ _ en]
  have eq : (b ^ (2 ^ k) + c ^ (2 ^ k)) * (b*c) = b+c := by
    calc
      _ = b^(2^k)*b*c+c^(2^k)*c*b := by ring
      _ = _ := by rw [eb,ec];ring
  have eq' : (1+b^(2^k)*c^(2^k))*(b*c) = 1+b*c := by
    calc
      _ = b*c+(b^(2^k)*b)*(c^(2^k)*c) := by ring
      _ = _ := by rw [eb,ec];ring
  rw [eq,eq']

def Terminal (s B I : K) : Prop :=
  (tr 3 I=1 ∧ s^8≠s) ∨ tr 6 I=1 ∨ (tr 19 I=1 ∧ tr 19 B=0) ∨ tr 24 I=1

theorem impossible {n : ℕ} {b c t : K} (h3 : 3∣n)
    (ht : ∀ l : ℕ, t^l=1 → n∣l) (ht1 : 1+t≠0)
    (hb : b^n=1) (hc : c^n=1) (hy : 1+b*c≠0) :
    ¬ Terminal ((b+c)^2/(1+b*c)^2) (b*c/(1+b*c)^2) ((t/(1+t)^2)^2) := by
  intro h
  rcases h with ⟨hi,hx⟩|hi|⟨hi,hx⟩|hi
  · exact hx (s_forced hb hc (forced ht ht1 hi))
  · exact (by decide : ¬3∣2^6+1) (h3.trans (forced ht ht1 hi))
  · have e := trace_forced (by rw [mul_pow,hb,hc,one_mul] : (b*c)^n=1) hy (forced ht ht1 hi)
    exact zero_ne_one (hx.symm.trans e)
  · exact (by decide : ¬3∣2^24+1) (h3.trans (forced ht ht1 hi))

end Young320.Fold

-- MODULE: FoldWord
namespace Young320.Fold
open Binary Polynomial
variable {K : Type} [Field K]

noncomputable def atX (s : K) (x : ℕ) : K := eval s (poly K 192 x)
noncomputable def atR (s r : K) (n x : ℕ) : K := eval s (bi K 192 n x r)

theorem atX_zero (s : K) : atX s 0=0 := by rw [atX,poly_zero,eval_zero]

theorem atX_one (s : K) : atX s 1=1 := by
  rw [atX,poly_widen K (n:=1) (by decide) (by decide)]
  simp [poly]

theorem atX_var (s : K) : atX s 67108864=s := by
  rw [atX,poly_widen K (n:=2) (by decide) (by decide)]
  have h : poly K 2 67108864 = X := by
    rw [poly,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,
        if_neg (by decide),if_pos (by decide)]
    simp
  rw [h,eval_X]

structure Context where
  p : ℕ
  r : ℕ

namespace Context
def m (u : Context) : Binary.Mod := ⟨192,u.p,u.r⟩

def covers (u : Context) (x a : ℕ) : Bool :=
  ok 192 x && ok 192 a && ok 193 u.p && Nat.beq (mul 192 192 x a) u.p

variable [CharP K 2]

theorem root {u : Context} {s : K} {x a : ℕ} (h : u.covers x a=true) (e : atX s x=0) :
    eval s (u.m.divisor K)=0 := by
  simp only [covers,Bool.and_eq_true,Nat.beq_eq] at h
  change eval s (poly K 193 u.p)=0
  rw [←poly_widen K h.1.2 (show 193≤192+192 by decide),←h.2,poly_mul K (by decide) h.1.1.1 h.1.1.2,
      eval_mul,show eval s (poly K 192 x)=0 from e,zero_mul]
end Context

structure Wd where
  x : ℕ
  pass : Bool

namespace Wd
def lit (x : ℕ) : Wd := ⟨x,true⟩
def add (a b : Wd) : Wd := ⟨plus a.x b.x, a.pass && b.pass⟩
def times (u : Context) (a b : Wd) : Wd :=
  ⟨u.m.product a.x b.x, a.pass && b.pass && u.m.okmul a.x b.x⟩
def trc (u : Context) (a : Wd) : ℕ → Wd
   | 0 => lit 0
   | k+1 =>
       let b := trc u a k
       add (times u b b) a
def go (u : Context) (a : Wd) : ℕ → ℕ → Wd
   | 0,_ => lit 0
   | n+1,x => add (lit (low 192 x)) (times u a (go u a n (cut 192 x)))
def done (a : Wd) : Bool := a.pass && Nat.beq a.x 0
def valid (s : K) (a : Wd) (x : K) : Prop := a.pass=true → atX s a.x=x

variable {s x y : K} {a b : Wd} {u : Context}

theorem lit_ok (s : K) (x : ℕ) : valid s (lit x) (atX s x) := fun _ => rfl

theorem finish (e : valid s a x) (h : done a=true) : x=0 := by
  simp only [done,Bool.and_eq_true,Nat.beq_eq] at h
  rw [←e h.1,h.2,atX_zero]

variable [CharP K 2]

theorem valid.plus' (h : valid s a x) (j : valid s b y) : valid s (add a b) (x+y) := by
  intro h0
  change (a.pass && b.pass)=true at h0
  rw [Bool.and_eq_true] at h0
  change eval s (poly K 192 (plus a.x b.x))=_
  rw [poly_plus,eval_add]
  exact congrArg₂ (· + ·) (h h0.1) (j h0.2)

theorem valid.times' (h : valid s a x) (j : valid s b y)
    (hu : eval s (u.m.divisor K)=0) : valid s (times u a b) (x*y) := by
  intro h0
  change (a.pass && b.pass && u.m.okmul a.x b.x)=true at h0
  simp only [Bool.and_eq_true] at h0
  change eval s (u.m.asPoly K (u.m.product a.x b.x))=_
  rw [Binary.Mod.product_eval K u.m (show 192<2^26 by decide) s hu _ _ h0.2]
  exact congrArg₂ (· * ·) (h h0.1.1) (j h0.1.2)

theorem valid.trc' (h : valid s a x) (hu : eval s (u.m.divisor K)=0) (k : ℕ) :
    valid s (trc u a k) (tr k x) := by
  induction k with
  | zero => exact fun _ => atX_zero s
  | succ k ih =>
    rw [trc,tr,sq]
    exact (ih.times' ih hu).plus' h

theorem valid.go' (h : valid s a x) (hu : eval s (u.m.divisor K)=0) (n i : ℕ) :
    valid s (go u a n i) (atR s x n i) := by
  induction n generalizing i with
  | zero =>
    intro _
    change atX s 0=_
    simp [atX_zero,atR,bi]
  | succ n ih =>
    rw [go,atR,bi_succ,eval_add,eval_mul,eval_C]
    refine valid.plus' ?_ (h.times' (ih _) hu)
    intro _
    exact congrArg (eval s) (poly_low K (n:=192) le_rfl i)
end Wd
end Young320.Fold

-- MODULE: FoldScalar
namespace Young320.Fold
open Binary Polynomial

def pS3 : ℕ := scatter 8 0xb
def pF3 : ℕ := scatter 8 0x1395
def pF6 : ℕ := scatter 8 0x5b
def pF19 : ℕ := scatter 8 0xee679
def pF24 : ℕ := scatter 8 0x1758b37
def pZ : ℕ := scatter 8 0x3f4b3926c3dda61d
def pSp : ℕ := scatter 8 0x1bb84825d5a8bdacf
def pIq : ℕ := scatter 8 0x97ac54a31e50e8f
def pBq : ℕ := scatter 8 0x17e04a535747604d
def pRr : ℕ := scatter 8 0x54484b38a5d5e913
def pU3 : ℕ := scatter 8 0xce9
def pZw : ℕ := scatter 8 0x16442c164eaeb679
def pG0 : ℕ := scatter 8 0x787800000
def pF0 : ℕ := scatter 8 0x22f3b873290a2a23a09000000
def m3_x : ℕ := scatter 8 0x1000000000000000000000000000000000000000000000
def m3_p : ℕ := scatter 8 0x1395000000000000000000000000000000000000000000000
def m3_r : ℕ := scatter 8 0x13cd18df92758a00279a31bf24eb14004f34637e49d628009
def m6_x : ℕ := scatter 8 0x40000000000000000000000000000000000000000000000
def m6_p : ℕ := scatter 8 0x16c0000000000000000000000000000000000000000000000
def m6_r : ℕ := scatter 8 0x17e5467bad3624382fca8cf75a6c48705f9519eeb4d890e0b
def m19_x : ℕ := scatter 8 0x20000000000000000000000000000000000000000000
def m19_p : ℕ := scatter 8 0x1dccf20000000000000000000000000000000000000000000
def m19_r : ℕ := scatter 8 0x1ace5462a0b6b6acdfc0506f5e87444e0f5cf16861027f382
def m24_x : ℕ := scatter 8 0x1000000000000000000000000000000000000000000
def m24_p : ℕ := scatter 8 0x1758b37000000000000000000000000000000000000000000
def m24_r : ℕ := scatter 8 0x1671652df8880096aed61a96f0d9c059093ea131635cfd39a
def ms_x : ℕ := scatter 8 0x200000000000000000000000000000000000000000000000
def ms_p : ℕ := scatter 8 0x1600000000000000000000000000000000000000000000000
def ms_r : ℕ := scatter 8 0x172e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb
def mz_x : ℕ := scatter 8 0x800000000000000000000000000000000
def mz_p : ℕ := scatter 8 0x1fa59c9361eed30e800000000000000000000000000000000
def mz_r : ℕ := scatter 8 0x184d07e2ea4f03d32cdfc3946bf29b874272b50147a1bc44b
def mp_x : ℕ := scatter 8 0x100000000000000000000000000000000
def mp_p : ℕ := scatter 8 0x1bb84825d5a8bdacf00000000000000000000000000000000
def mp_r : ℕ := scatter 8 0x1ceae35e9e0dc8f1521a033cc349d40602826173cd5d45926
def pU : ℕ := tape 13 96 9 0x404000000000000000000000101000000000000000000000d0d000000000000000000000d580000000000000000000006ac000000000000000000000bb0000000000000000000000dd00000000000000000000005000000000000000000000002c0
def pV : ℕ := tape 13 96 11 0x606000000000000000000000e0e000000000000000000000a0a0000000000000000000005fa0000000000000000000002a80000000000000000000000cc0000000000000000000005d8000000000000000000000960000000000000000000000c000000000000000000000001c0000000000000000000000580
def pC : ℕ := tape 13 96 23 0x660066000000000000000000303030300000000000000001be41be400000000000000001c8a1c8a000000000000000025382538000000000000000005600560000000000000000016ca16ca000000000000000019c419c40000000000000000495049500000000000000000606060600000000000000000ea6c26a0000000000000000014b3278000000000000000003000300000000000000000002d3c11000000000000000000943aae00000000000000000016223400000000000000000132a5f0000000000000000000c565a0000000000000000001849620000000000000000000f7d280000000000000000000e7fa00000000000000000000441d00000000000000000000004c0000
def pD : ℕ := tape 13 96 25 0x550055000000000000000000cc00cc000000000000000000f960f9600000000000000003b803b80000000000000000001c801c800000000000000002c582c58000000000000000078187818000000000000000023b423b40000000000000000745874580000000000000000f2e8f2e800000000000000000d0aa7a000000000000000000b9338a0000000000000000028957dc000000000000000002308ab800000000000000000fb1be0000000000000000001ee57b80000000000000000009782400000000000000000013a9f68000000000000000001d042a0000000000000000000e8c0a00000000000000000016439c0000000000000000000ef93800000000000000000009c180000000000000000000078ec0000000000000000000000980000
def pP : ℕ := tape 13 96 11 0x1010000000000000000000006f90000000000000000000007520000000000000000000007340000000000000000000007da0000000000000000000001e00000000000000000000006b80000000000000000000001a8000000000000000000000210000000000000000000000520000000000000000000000740
def pQ : ℕ := tape 13 96 35 0xf0f0f0f00000000000000001b1b1b1b0000000000000000000000000000000000000000060606060000000000000001db24db250000000000000004248e248a00000000000000044f4f4f4b0000000000000002851c851e00000000000000021ed21ed00000000000000006a22aa22c000000000000000290429040000000000000000f0d910d9e000000000000000849f849f000000000000000098a3d8a34000000000000000c1fcfe03c0000000000000008ef4a45e8000000000000000af8f0a2a0000000000000000264af19d0000000000000000539b18d0000000000000000041c7f67000000000000000002100ee300000000000000000390f9c0000000000000000000dc597a00000000000000000eac39a800000000000000000a5a61a800000000000000000ac3f7d0000000000000000004be3ce00000000000000000085f0940000000000000000007175c800000000000000000061c150000000000000000000d971800000000000000000002cb8400000000000000000004c8f000000000000000000000221000000000000000000000d4000000
def pZ0 : ℕ := tape 13 96 23 0x4b004b000000000000000001040104000000000000000000b400b40000000000000000020e020e000000000000000000a400a400000000000000000781f87e0000000000000000009155c40000000000000000085f3b6c0000000000000000059e27bc00000000000000000805252800000000000000000c5eb2e000000000000000000dacf15000000000000000000d4f4200000000000000000015876d0000000000000000000a46998000000000000000000f31f20000000000000000001c90b000000000000000000017936000000000000000000018d3d0000000000000000000004fb00000000000000000001580c000000000000000000001bf8000000000000000000009468000
def pMa : ℕ := tape 13 96 31 0x19ba01a0f6f8aaa24440000066e80683dbe295192e9000013f83ee9e3562501eb4600007049f8361bd58b5418fe000152232edf2c401af81f1000027e4705fac749dde69eef000293877b13e89bad31e9780001fd062b3aaf9282fd51f80002213c5bb16af87bbd61c00080dc542fb5ca1d1ae5a41e00626a17e62ca786b0cdc04900d33dcb2e1420016700fba201313895ac3d8872003d178900302e0e63b338634f2d0c0a0274942f7992e08f316f585e0081dae61b689e34ec99398204c124f66b51ff85e5a03ba802a899e768b952e75120b1320ec806cdfc521c6299b250b005c3ea120bf1e25fecc7dd2006afb047e094b54dbce93b780ff4f6ba69a5b15fcb5b77f01128bcc4102b19e3cd01a3c00f4f09b75332d03597ce52c0094ad58a67cc2a29ea788f000212786931a56e449cc621000f004bc1964ae458c3d3100000ba3b1348a927e54269bc0035cd3289a14208d2ab4d08000e7e8cfb5caf13aced0dc00011e4ff577245e5f13c0a4000
def pMb : ℕ := tape 13 96 7 0x284a802dedf9440000000000000000000000120000000000000000000000040000000000000000000000740000000000000000000000e400000000db7c1da5aeee5f06000000005178697bd994e7b6
def pMc : ℕ := tape 13 96 19 0x2a80000000000000000000002fd00000000000000000000034700000000000000000000035600000000000000000000017c00000000000000000000018900000000000000000000020300000000000000000000025400000000000000000000036e0000000000000000000001080000000000000000000af50d0000000000000000000b8eb50000063c337581d7679726410000066343b46a9f9c949247000004be3e9618ecbfd5be3e000005ba7a416ecdb13629b800000af30d291f6a7091ec1c00000f382ef3a52d0c9a419000000f3ab8bebd4b86a73620
def pNa : ℕ := tape 13 96 31 0xd0241d3f416ef87574000003409074fd05b8f6d6c7000008b6b3e9bf98baefbe2800003e5f6ce8ec445f2ee1dd0000ba44d3bdc360345361350001166419726f2e7f26e0e000016c8066c2216656f44ee20000e40f33ffb28f684f6b5600013d86917a6fd338ee2912004b9d77f44a91b57f0dcc8500361c3b846e53cf62ec69800066d8a8496d270222404035008cf1a72060580ec0e0f1e2001b959e9ef9f17a6e57340e011392f43132aaf5d385d062004b09af230d4f249a9c2314023163a8fa56273a1fd7f2c2017209fd8e09c8c0499b6d3007a567012ef320e7eceecb2802a7dc6056685218b7043ae8032e1ebe2416b7d40b3892c0072f8bb542f2a3e3f3e3f4e009fe770062043b92b883d1c0077a82c27abc7aed7949528004083e6cdf8df492e8bad900012799890ddef38ddd7ede000758006c673d0b868fccfc000055f2dd7f0b14e6c6d720001920d9b3be177cce9e72700007f6250de97aff88640880000996b1895aeb4f754b7a8000
def pNb : ℕ := tape 13 96 7 0x1660d8fd18c5bd00000000000000000000001e00000000000000000000000f00000000000000000000005300000000000000000000009c00000000624269d3c27b8a9a000000002c2cf10d20210376
def pNc : ℕ := tape 13 96 19 0x2fd0000000000000000000001fe0000000000000000000000cc00000000000000000000009900000000000000000000012c0000000000000000000000a500000000000000000000021000000000000000000000038700000000000000000000035f00000000000000000000026200000000000000000000e06b0000000000000000001d8a970000036d6fb644a2e548c93500000346887c0879e1828d9200000208499b025996123e4c0000029dc830560f48009fe4000005e4033639228ce6de48000007470ada53dbe20095600000074664f98eac7ba1a340

def m3 : Context := ⟨m3_p,m3_r⟩
def m6 : Context := ⟨m6_p,m6_r⟩
def m19 : Context := ⟨m19_p,m19_r⟩
def m24 : Context := ⟨m24_p,m24_r⟩
def ms : Context := ⟨ms_p,ms_r⟩
def mz : Context := ⟨mz_p,mz_r⟩
def mp : Context := ⟨mp_p,mp_r⟩

def m0 : Context := ⟨0,0⟩

namespace Wd
variable {K : Type} [Field K] [CharP K 2] {s x y : K} {a b : Wd}

theorem add_eq {x y : K} (h : x+y=0) : x=y := by
  have h' : x+y=y+y := by rw [h,←two_mul,two,zero_mul]
  exact add_right_cancel h'

theorem same (e : valid s a x) (f : valid s b y) (h : (add a b).done=true) : x=y :=
  add_eq (finish (e.plus' f) h)

omit [CharP K 2] in
theorem m0_root (s : K) : eval s (m0.m.divisor K)=0 := by
  change eval s (poly K 193 0)=0
  rw [poly_zero,eval_zero]

omit [CharP K 2] in
theorem valid.one' (s : K) : valid s (lit 1) 1 := fun _ => atX_one s

omit [CharP K 2] in
theorem valid.var (s : K) : valid s (lit 67108864) s := fun _ => atX_var s

def x0 := lit 67108864
def one := lit 1
def check (u : Context) (m : ℕ) (f : Wd) := done (times u (lit m) f)
def trCheck (k : ℕ) (u : Context) (m : ℕ) :=
  check u m (add (trc u (lit pIq) k) one)
def extra3 :=
  let z := times m3 x0 x0
  let w := times m3 z z
  check m3 m3_x (add (times m3 (lit pU3) (add (times m3 w w) x0)) one)
def extra19 := check m19 m19_x (trc m19 (lit pBq) 19)

theorem covered :
    (m3.covers pF3 m3_x && m6.covers pF6 m6_x && m19.covers pF19 m19_x &&
     m24.covers pF24 m24_x && ms.covers pS3 ms_x && mp.covers pSp mp_x &&
     mz.covers pZ mz_x && trCheck 3 m3 m3_x && trCheck 6 m6 m6_x && trCheck 19 m19 m19_x &&
     trCheck 24 m24 m24_x && extra3 && extra19)=true := by decide +kernel

omit [CharP K 2] in
theorem monomial (s : K) (k : ℕ) (h : k<192) : atX s (1<<<(26*k))=s^k := by
  rw [atX,poly,Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr h),Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_two_pow,Nat.mul_comm,if_pos (by simp),eval_pow,eval_X]
  intro j hj hjk
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
  exact if_neg (by simp only [decide_eq_true_eq];omega)

theorem justified {k i : ℕ} {u : Context} (hs : s≠0)
    (hu : eval s (u.m.divisor K)=0) (hi : i=1<<<(26*k)) (hk : k<192)
    (e : valid s a x) (h : check u i a=true) : x=0 := by
  have w := finish ((lit_ok s i).times' e hu) h
  rw [hi,monomial s k hk] at w
  exact (mul_eq_zero.mp w).resolve_left (pow_ne_zero _ hs)

theorem tr_implies {k i j : ℕ} {u : Context} (hs : s≠0)
    (hu : eval s (u.m.divisor K)=0) (hi : i=1<<<(26*j)) (hk : j<192)
    (h : trCheck k u i=true) : tr k (atX s pIq)=1 :=
  add_eq (justified hs hu hi hk (((lit_ok s pIq).trc' hu k).plus' (valid.one' s)) h)

theorem fromFactors (s : K) (hs : s≠0)
    (f : atX s pF3=0 ∨ atX s pF6=0 ∨ atX s pF19=0 ∨ atX s pF24=0) :
    Terminal s (atX s pBq) (atX s pIq) := by
  have data := covered
  simp only [Bool.and_eq_true] at data
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a3,a6⟩,a19⟩,a24⟩,_⟩,_⟩,_⟩,b3⟩,b6⟩,b19⟩,b24⟩,c3⟩,c19⟩ := data
  rcases f with h|h|h|h
  · have hu := Context.root a3 h
    have e : m3_x=1<<<(26*180) := by decide +kernel
    refine Or.inl ⟨tr_implies hs hu e (by decide) b3,?_⟩
    intro hx
    have z := (valid.var s).times' (valid.var s) hu
    have w := z.times' z hu
    have q := justified hs hu e (by decide)
      (((lit_ok s pU3).times' ((w.times' w hu).plus' (valid.var s)) hu).plus' (valid.one' s)) c3
    have h0 : s*s*(s*s)*(s*s*(s*s))+s=0 := by
      rw [show s*s*(s*s)*(s*s*(s*s))=s^8 by ring,hx,←two_mul,two,zero_mul]
    rw [h0,mul_zero,zero_add] at q
    exact one_ne_zero q
  · exact Or.inr (Or.inl (tr_implies hs (Context.root a6 h)
      (by decide +kernel : m6_x=1<<<(26*186)) (by decide) b6))
  · have hu := Context.root a19 h
    have e : m19_x=1<<<(26*173) := by decide +kernel
    exact Or.inr (Or.inr (Or.inl ⟨tr_implies hs hu e (by decide) b19,
      justified hs hu e (by decide) ((lit_ok s pBq).trc' hu 19) c19⟩))
  · exact Or.inr (Or.inr (Or.inr (tr_implies hs (Context.root a24 h)
      (by decide +kernel : m24_x=1<<<(26*168)) (by decide) b24)))

def wpow (u : Context) (a : Wd) : ℕ → Wd
   | 0 => one
   | k+1 => times u (wpow u a k) a

theorem valid.pow' (e : valid s a x) {u : Context}
    (hu : eval s (u.m.divisor K)=0) (k : ℕ) : valid s (wpow u a k) (x^k) := by
  induction k with
  | zero => rw [pow_zero];exact valid.one' s
  | succ k ih => rw [pow_succ];exact ih.times' e hu

def scalar :=
  let r := lit pRr
  let bg := lit pBq
  let g := add (times mz (add x0 one) r) x0
  let u := go mz r 42 pU
  let v := go mz r 42 pV
  done (add (times m0 (lit pZ) (lit pS3)) (lit pSp)) &&
  done (add (times m0 (times m0 (lit pF3) (lit pF6)) (times m0 (lit pF19) (lit pF24))) (lit pZ)) &&
  done (add (times m0 (wpow m0 x0 23) (wpow m0 (add x0 one) 11)) (lit pG0)) &&
  check mp mp_x (add (times mp (lit pG0) r) (lit pF0)) &&
  check ms ms_x (add (times ms (add x0 one) r) one) &&
  check mz mz_x (add (times mz u (lit pZw)) one) &&
  check mz mz_x (add (times mz u bg) v) &&
  check mz mz_x (add (times mz (lit pIq) (times mz g g)) (times mz x0 (times mz bg bg)))

set_option maxHeartbeats 900000 in
theorem scalar_yes : scalar=true := by decide +kernel

theorem terminal (s r B I : K) (hs : s≠0) (hs1 : s+1≠0) (h : (s+1)*r+1≠0)
    (hg : (s+1)*r+s≠0)
    (hi : I*((s+1)*r+s)^2=s*B^2)
    (ht : atR s r 42 pU*B+atR s r 42 pV=0)
    (h1 : atX s pG0 * atX s pSp=0)
    (h2 : atX s pG0 * r+atX s pF0=0) :
    Terminal s B I := by
  have hy := scalar_yes
  simp only [scalar,Bool.and_eq_true] at hy
  obtain ⟨⟨⟨⟨⟨⟨⟨j,z⟩,ga⟩,ra⟩,sa⟩,ua⟩,va⟩,ia⟩ := hy
  have o := m0_root s
  have eg := same (((valid.var s).pow' o 23).times' (((valid.var s).plus' (valid.one' s)).pow' o 11) o)
    (lit_ok s pG0) ga
  have nz : atX s pG0≠0 := eg ▸ mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ hs1)
  have e := (mul_eq_zero.mp h1).resolve_left nz
  have data := covered
  simp only [Bool.and_eq_true] at data
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,ass⟩,ap⟩,az⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := data
  have op := Context.root ap e
  have er := add_eq (justified hs op (by decide +kernel : mp_x=1<<<(26*128)) (by decide)
    (((lit_ok s pG0).times' (lit_ok s pRr) op).plus' (lit_ok s pF0)) ra)
  have hr := mul_left_cancel₀ nz ((add_eq h2).trans er.symm)
  subst r
  have ej := same ((lit_ok s pZ).times' (lit_ok s pS3) o) (lit_ok s pSp) j
  have ez : atX s pZ=0 := by
    apply (mul_eq_zero.mp (ej.trans e)).resolve_right
    intro es
    have os := Context.root ass es
    exact h (justified hs os (by decide +kernel : ms_x=1<<<(26*189)) (by decide)
      ((((valid.var s).plus' (valid.one' s)).times' (lit_ok s pRr) os).plus' (valid.one' s)) sa)
  have oz := Context.root az ez
  have cm : mz_x=1<<<(26*131) := by decide +kernel
  have hu := (lit_ok s pRr).go' oz 42 pU
  have hv := (lit_ok s pRr).go' oz 42 pV
  have un := add_eq (justified hs oz cm (by decide)
    ((hu.times' (lit_ok s pZw) oz).plus' (valid.one' s)) ua)
  have er' := add_eq (justified hs oz cm (by decide)
    ((hu.times' (lit_ok s pBq) oz).plus' hv) va)
  have eb := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one un) ((add_eq ht).trans er'.symm)
  subst B
  have hgv := (((valid.var s).plus' (valid.one' s)).times' (lit_ok s pRr) oz).plus' (valid.var s)
  have ei := add_eq (justified hs oz cm (by decide)
    (((lit_ok s pIq).times' (hgv.times' hgv oz) oz).plus'
      ((valid.var s).times' ((lit_ok s pBq).times' (lit_ok s pBq) oz) oz)) ia)
  rw [sq,sq] at hi
  have ei' := mul_right_cancel₀ (mul_ne_zero hg hg) (hi.trans ei.symm)
  subst I
  have ef := same (((lit_ok s pF3).times' (lit_ok s pF6) o).times'
    ((lit_ok s pF19).times' (lit_ok s pF24) o) o) (lit_ok s pZ) z
  have f := ef.trans ez
  simp only [mul_eq_zero] at f
  exact fromFactors s hs ((or_assoc).mp f)

end Wd
end Young320.Fold

-- MODULE: FoldTwo
namespace Young320.Fold
open Binary Polynomial Finset
variable {K : Type} [Field K]

theorem atR_pad {x n m : ℕ} (s r : K) (h : ok (192*n) x=true) (hl : n≤ m) :
    atR s r m x=atR s r n x := by
  unfold atR bi
  apply congrArg (eval s)
  symm
  refine Finset.sum_subset (Finset.range_mono hl) (fun i _ hi => ?_)
  have hi' : n≤ i := by simpa using hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi'
  rw [Nat.mul_add,Nat.add_comm,←cut_cut,cut_ok h,show cut (192*j) 0=0 by simp [cut],
    poly_zero,zero_mul]

theorem atR_low (s r : K) (n x : ℕ) :
    atR s r n (low (192*n) x)=atR s r n x := by
  rw [atR,atR,bi_fold K (by decide),bi_fold K (by decide)]
  apply congrArg (eval s)
  unfold Binary.fold
  refine sum_congr rfl fun i hi => ?_
  have en := mem_range.mp hi
  have e : digit (low (192*n) x) i=digit x i := by
    rw [low_eq]
    have q := Young320.Packed.pack_bit (digit_fits x (192*n)) i (show 0<26 by decide)
    rw [Nat.add_zero,if_pos en,Nat.testBit_zero] at q
    unfold digit at q ⊢
    rw [q]
    cases x.testBit (i*26) <;> decide
  rw [e]

structure Two where
  x : ℕ
  pass : Bool

namespace Two
def lit (x : ℕ) : Two := ⟨x,ok (192*42) x⟩
def lit1 (x : ℕ) : Two := ⟨x,ok 192 x⟩
def add (a b : Two) : Two := ⟨plus a.x b.x, a.pass && b.pass⟩
def sh (x : ℕ) := narrow 192 42 96 x && ok (192*42) x
def times (a b : Two) : Two :=
  ⟨low (192*84) (Nat.mul a.x b.x),a.pass && b.pass && sh a.x && sh b.x⟩
def wpow (a : Two) : ℕ → Two
  | 0 => lit1 1
  | k+1 => times (wpow a k) a
def check (a : Two) := a.pass && Nat.beq a.x 0
def valid (s r : K) (a : Two) (v : K) : Prop := a.pass=true → atR s r 84 a.x=v

variable {s r x y : K} {a b : Two}

theorem lit_ok (s r : K) (x : ℕ) : valid s r (lit x) (atR s r 42 x) :=
  fun h => atR_pad (n:=42) s r h (by decide)

theorem lit1_ok (s r : K) (x : ℕ) : valid s r (lit1 x) (atX s x) := by
  intro h
  change ok 192 x=true at h
  rw [show (lit1 x).x=x from rfl,atR_pad (n:=1) s r h (by decide),atR,bi_one]
  rfl

theorem var_ok (s r : K) : valid s r (lit1 67108864) s := by
  simpa only [atX_var] using lit1_ok s r 67108864

theorem one_ok (s r : K) : valid s r (lit1 1) 1 := by
  simpa only [atX_one] using lit1_ok s r 1

theorem r_ok (s r : K) : valid s r (lit (1<<<4992)) r := by
  intro _
  change atR s r 84 (1<<<4992)=r
  rw [atR_pad (n:=2) s r (by decide +kernel) (by decide),atR,bi_succ,bi_one,
    show cut 192 (1<<<4992)=1 from by decide +kernel,eval_add,eval_mul,eval_C,
    show eval s (poly K 192 1)=1 from atX_one s,mul_one]
  have e : poly K 192 (1<<<4992)=0 := by
    rw [←poly_low K (n:=192) le_rfl (1<<<4992),show low 192 (1<<<4992)=0 by decide +kernel,poly_zero]
  rw [e,eval_zero,zero_add]

theorem finish (e : valid s r a x) (h : check a=true) : x=0 := by
  simp only [check,Bool.and_eq_true,Nat.beq_eq] at h
  rw [←e h.1,h.2,atR,bi_zero,eval_zero]

variable [CharP K 2]

theorem valid.plus' (h : valid s r a x) (j : valid s r b y) : valid s r (add a b) (x+y) := by
  intro h0
  change (a.pass && b.pass)=true at h0
  rw [Bool.and_eq_true] at h0
  change eval s (bi K 192 84 (plus a.x b.x) r)=_
  rw [bi_plus,eval_add]
  exact congrArg₂ (· + ·) (h h0.1) (j h0.2)

theorem atR_mul {n m x y L : ℕ} (s r : K) (hl : L+L≤192) (hn : 192*n<2^26)
    (hx : narrow 192 n L x=true) (hy : narrow 192 m L y=true)
    (ax : ok (192*n) x=true) (ay : ok (192*m) y=true) :
    atR s r (n+m) (x*y)=atR s r n x * atR s r m y := by
  rw [atR,bi_mul K (by decide) hl hn hx hy ax ay,eval_mul]
  rfl

theorem valid.times' (h : valid s r a x) (j : valid s r b y) : valid s r (times a b) (x*y) := by
  intro h0
  change (a.pass && b.pass && sh a.x && sh b.x)=true at h0
  simp only [sh,Bool.and_eq_true] at h0
  obtain ⟨⟨⟨ha,hb⟩,⟨na,oa⟩⟩,⟨nb,ob⟩⟩ := h0
  change atR s r 84 (low (192*84) (a.x*b.x))=_
  rw [atR_low,←h ha,←j hb,atR_pad s r oa (by decide),atR_pad s r ob (by decide)]
  rw [show (84:ℕ)=42+42 by rfl]
  exact atR_mul s r (by decide) (by decide) na nb oa ob

theorem valid.pow' (e : valid s r a x) (k : ℕ) : valid s r (wpow a k) (x^k) := by
  induction k with
  | zero => rw [pow_zero];exact one_ok s r
  | succ k ih => rw [pow_succ];exact ih.times' e

theorem same (e : valid s r a x) (f : valid s r b y) (h : (add a b).check=true) : x=y :=
  Wd.add_eq (finish (e.plus' f) h)

def X := lit1 67108864
def Y := lit (1<<<4992)
def I := lit1 1
def ap := times X (add X I)
def bp := add (add (times (wpow X 2) (wpow Y 2)) (wpow X 3)) (wpow Y 2)
def cp := add (add (add (times (wpow X 3) (wpow Y 3)) (times X (wpow Y 3))) (wpow X 3))
              (times (wpow X 2) Y)
def res (u v : Two) :=
  add (add (times (times ap v) v) (times (times bp u) v)) (times (times cp u) u)
def flag (a b c : ℕ) :=
  let h := add (times (add X I) Y) I
  let g := add (times (add X I) Y) X
  times (times (times (times Y (wpow X a)) h) (wpow (add X I) b)) (wpow g c)
def cross := add (times (lit pU) (lit pD)) (times (lit pC) (lit pV))
def coeff (a b c : ℕ) :=
  add (add (times (lit pP) (lit a)) (times (lit pQ) (lit b))) (times (lit pZ0) (lit c))
def tests :=
  check (add (res (lit pU) (lit pV)) (times (flag 1 5 7) (lit pP))) &&
  check (add (res (lit pC) (lit pD)) (times (flag 4 10 11) (lit pQ))) &&
  check (add cross (times (flag 1 5 7) (lit pZ0))) &&
  check (add (coeff pMa pMb pMc) (times (lit1 pG0) (lit1 pSp))) &&
  check (add (coeff pNa pNb pNc) (add (times (lit1 pG0) Y) (lit1 pF0)))

set_option maxHeartbeats 1500000 in
theorem tests_ok : tests=true := by decide +kernel

def A (s : K) := s*(s+1)
def Bc (s r : K) := s^2*r^2+s^3+r^2
def Cc (s r : K) := s^3*r^3+s*r^3+s^3+s^2*r
def Obs (s r v : K) := A s*v^2+Bc s r*v+Cc s r
def Res (s r u v : K) := A s*v*v+Bc s r*u*v+Cc s r*u*u
def Flag (s r : K) (a b c : ℕ) := r*s^a*((s+1)*r+1)*(s+1)^b*((s+1)*r+s)^c

theorem vanish {s r t u v : K} (ho : Obs s r t=0) (hx : u*t+v=0) :
    Res s r u v=0 := by
  have e := Wd.add_eq hx
  rw [←e]
  calc
    _ = Obs s r t*u^2 := by unfold Obs Res;ring
    _ = 0 := by rw [ho,zero_mul]

theorem res_ok (s r : K) (u v : ℕ) :
    valid s r (res (lit u) (lit v)) (Res s r (atR s r 42 u) (atR s r 42 v)) := by
  have x := var_ok s r
  have y := r_ok s r
  have ua := lit_ok s r u
  have va := lit_ok s r v
  have aa : valid s r ap (A s) := x.times' (x.plus' (one_ok s r))
  have bb : valid s r bp (Bc s r) :=
    (((x.pow' 2).times' (y.pow' 2)).plus' (x.pow' 3)).plus' (y.pow' 2)
  have cc : valid s r cp (Cc s r) :=
    ((((x.pow' 3).times' (y.pow' 3)).plus' (x.times' (y.pow' 3))).plus' (x.pow' 3)).plus'
      ((x.pow' 2).times' y)
  exact (((aa.times' va).times' va).plus' ((bb.times' ua).times' va)).plus'
    ((cc.times' ua).times' ua)

theorem flag_ok (s r : K) (a b c : ℕ) : valid s r (flag a b c) (Flag s r a b c) := by
  have x := var_ok s r
  have y := r_ok s r
  have o := one_ok s r
  have p := x.plus' o
  have w := p.times' y
  exact (((y.times' (x.pow' a)).times' (w.plus' o)).times' (p.pow' b)).times' ((w.plus' x).pow' c)

omit [CharP K 2] in
theorem flag_ne {s r : K} (hs : s≠0) (hs1 : s+1≠0) (hr : r≠0)
    (hh : (s+1)*r+1≠0) (hg : (s+1)*r+s≠0) (a b c : ℕ) : Flag s r a b c≠0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr (pow_ne_zero _ hs)) hh)
    (pow_ne_zero _ hs1)) (pow_ne_zero _ hg)

theorem coeff_zero {s r : K} (hp : atR s r 42 pP=0) (hq : atR s r 42 pQ=0)
    (hz : atR s r 42 pZ0=0) (a b c : ℕ) : valid s r (coeff a b c) 0 := by
  have e := (((lit_ok s r pP).times' (lit_ok s r a)).plus'
    ((lit_ok s r pQ).times' (lit_ok s r b))).plus' ((lit_ok s r pZ0).times' (lit_ok s r c))
  simpa only [coeff,hp,hq,hz,zero_mul,add_zero] using e

theorem terminal {s r t I : K} (hs : s≠0) (hs1 : s+1≠0) (hr : r≠0)
    (hh : (s+1)*r+1≠0) (hg : (s+1)*r+s≠0) (hi : I*((s+1)*r+s)^2=s*t^2)
    (ho : Obs s r t=0)
    (h1 : atR s r 42 pU*t+atR s r 42 pV=0)
    (h2 : atR s r 42 pC*t+atR s r 42 pD=0) : Terminal s t I := by
  have e := tests_ok
  simp only [tests,Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨ep,eq⟩,ez⟩,ea⟩,eb⟩ := e
  have hflags := flag_ne hs hs1 hr hh hg
  have ap := same (res_ok s r pU pV) ((flag_ok s r 1 5 7).times' (lit_ok s r pP)) ep
  have aq := same (res_ok s r pC pD) ((flag_ok s r 4 10 11).times' (lit_ok s r pQ)) eq
  have az := same (((lit_ok s r pU).times' (lit_ok s r pD)).plus'
    ((lit_ok s r pC).times' (lit_ok s r pV))) ((flag_ok s r 1 5 7).times' (lit_ok s r pZ0)) ez
  rw [vanish ho h1] at ap
  rw [vanish ho h2] at aq
  have f : atR s r 42 pU*atR s r 42 pD+atR s r 42 pC*atR s r 42 pV=0 := by
    rw [←Wd.add_eq h1,←Wd.add_eq h2,mul_left_comm (atR s r 42 pU),←two_mul,two,zero_mul]
  rw [f] at az
  have hp := (mul_eq_zero.mp ap.symm).resolve_left (hflags 1 5 7)
  have hq := (mul_eq_zero.mp aq.symm).resolve_left (hflags 4 10 11)
  have hz := (mul_eq_zero.mp az.symm).resolve_left (hflags 1 5 7)
  have z := coeff_zero hp hq hz
  refine Wd.terminal s r t I hs hs1 hh hg hi h1 ?_ ?_
  · exact (same (z pMa pMb pMc) ((lit1_ok s r pG0).times' (lit1_ok s r pSp)) ea).symm
  · exact (same (z pNa pNb pNc)
      (((lit1_ok s r pG0).times' (r_ok s r)).plus' (lit1_ok s r pF0)) eb).symm

end Two
end Young320.Fold

-- MODULE: FoldExclude
namespace Young320.Fold.Two
open Binary
variable {K : Type} [Field K] [CharP K 2]

def pR : ℕ := tape 13 96 10 0xa0a000000000000000000001212000000000000000000001616000000000000000000000c0c000000000000000000001de2000000000000000000001be4000000000000000000000330000000000000000000000cc0000000000000000000000fa0000000000000000000000840
def pS : ℕ := tape 13 96 24 0xff00ff000000000000000001540154000000000000000001c7a1c7a00000000000000004a864a8600000000000000003590359000000000000000004dfc4dfc0000000000000000c258c25800000000000000006e1c6e1c0000000000000000b17cb17c000000000000000124b124b0000000000000000085bf7a400000000000000000dc7589200000000000000001ad67cb0000000000000000004c7fb38000000000000000016d2c400000000000000000026880ea00000000000000000090f39c00000000000000000363e5d0000000000000000000158c00000000000000000000b38aa0000000000000000000a56600000000000000000000df11800000000000000000006bdc00000000000000000000010e0000
def pH : ℕ := tape 13 96 10 0x1f514e0000000000000000000ac4ce000000000000000000064bb2000000000000000000023ec300000000000000000001e47c00000000000000000000ae040000000000000000000065c00000000000000000000026b0000000000000000000001840000000000000000000000c40

def aux (u v : ℕ) :=
  add (times (lit u) X) (times (lit v) (add X I))

def polyX (e : ℕ) := add (wpow X e) (add X I)
def endCheck (t u v e f : ℕ) := check (add (aux u v)
  (add (times Y (lit t)) (times (wpow X e) (polyX f))))
def endH :=
  let h := add (times (add X I) Y) I
  let j := add (times (lit pU) (add X I)) (times (lit pV) X)
  check (add j (add (times h (lit pH))
    (times (times (times (times (wpow Y 10) X) (polyX 2)) (polyX 3)) (wpow (add X I) 15))))

theorem exYes : (endCheck pR pU pV 8 3 && endCheck pS pC pD 20 4 && endH)=true :=
  by decide +kernel

theorem endCheck_ok (s r : K) (t u v e f : ℕ) (h : endCheck t u v e f=true) :
    atR s r 42 u*s+atR s r 42 v*(s+1)=r*atR s r 42 t+s^e*(s^f+(s+1)) := by
  have x := var_ok s r
  have a := x.plus' (one_ok s r)
  exact same (((lit_ok s r u).times' x).plus' ((lit_ok s r v).times' a))
    (((r_ok s r).times' (lit_ok s r t)).plus' ((x.pow' e).times' ((x.pow' f).plus' a))) h

theorem endH_ok (s r : K) :
    atR s r 42 pU*(s+1)+atR s r 42 pV*s=((s+1)*r+1)*atR s r 42 pH+
      r^10*s*(s^2+(s+1))*(s^3+(s+1))*(s+1)^15 := by
  have x := var_ok s r
  have a := x.plus' (one_ok s r)
  have y := r_ok s r
  have u := ((lit_ok s r pU).times' a).plus' ((lit_ok s r pV).times' x)
  have p := (((a.times' y).plus' (one_ok s r)).times' (lit_ok s r pH))
  have d := ((((y.pow' 10).times' x).times' ((x.pow' 2).plus' a)).times' ((x.pow' 3).plus' a)).times' (a.pow' 15)
  exact same u (p.plus' d) (Bool.and_eq_true_iff.mp exYes).2

theorem no_same {s r t : K} (hv : ((s+1)*r+s)^2*(t+r^2+r)+s*t^2≠0)
    (rh : r*((s+1)*r+1)=0) : s+t≠0 := by
  intro he
  have h := Wd.add_eq he
  subst t
  apply hv
  calc
    _ = r*((s+1)*r+1)*(s*r^2+s^2+s*r+r^2)+
      2*(r^3*s^2+r^3*s+2*r^2*s^2+r^2*s+r*s^3+r*s^2+s^3) := by ring
    _ = 0 := by rw [rh,two,zero_mul,zero_mul,add_zero]

theorem no_r {s r t : K} (hs : s≠0) (hs1 : s+1≠0)
    (hv : ((s+1)*r+s)^2*(t+r^2+r)+s*t^2≠0)
    (ho : Obs s r t=0)
    (h1 : atR s r 42 pU*t+atR s r 42 pV=0)
    (h2 : atR s r 42 pC*t+atR s r 42 pD=0) : r≠0 := by
  rintro rfl
  have ht := no_same hv (zero_mul _)
  have e : s*(s+t)*((s+1)*t+s)=0 := by
    calc
      _ = Obs s 0 t+2*s^2*t := by unfold Obs A Bc Cc;ring
      _ = 0 := by rw [ho,two,zero_mul,zero_mul,add_zero]
  have ht' := Wd.add_eq ((mul_eq_zero.mp e).resolve_left (mul_ne_zero hs ht))
  have calcAux {u v g : K} (hg : u*t+v=0) (hh : u*s+v*(s+1)=g) : g=0 := by
    rw [←hh,←congrArg (u*·) ht',←Wd.add_eq hg,show u*((s+1)*t)=u*t*(s+1) by ring,←two_mul,two,zero_mul]
  have hc := exYes
  simp only [Bool.and_eq_true] at hc
  have p := calcAux h1 (endCheck_ok s 0 _ _ _ _ _ hc.1.1)
  have q := calcAux h2 (endCheck_ok s 0 _ _ _ _ _ hc.1.2)
  rw [zero_mul,zero_add] at p q
  have f := Wd.add_eq ((mul_eq_zero.mp p).resolve_left (pow_ne_zero _ hs))
  have g := Wd.add_eq ((mul_eq_zero.mp q).resolve_left (pow_ne_zero _ hs))
  have j := mul_left_cancel₀ (pow_ne_zero 3 hs) (show s^3*s=s^3*1 by
    rw [←pow_succ,mul_one];exact g.trans f.symm)
  exact hs1 (by rw [j,one_add_one_eq_two,two])

theorem no_h {s r t : K} (hs : s≠0) (hs1 : s+1≠0) (hr : r≠0)
    (hv : ((s+1)*r+s)^2*(t+r^2+r)+s*t^2≠0)
    (hc : t+r^2+r≠0) (ho : Obs s r t=0)
    (h1 : atR s r 42 pU*t+atR s r 42 pV=0) : (s+1)*r+1≠0 := by
  intro hh
  have ht := no_same hv (by rw [hh,mul_zero])
  have e : (s+t)*(s*t+(s+1))*(s+1)=0 := by
    calc
      _ = Obs s r t +
        2*(r^3*s^2+r^2*s^2+r^2*s*t+r^2*s+r*s*t+r*s+r*t+s^2*t+s^2+s*t+s+t)-
        ((s+1)*r+1)*(s^2*r^2+s*t*r+s*r^2+s*r+t*r+s+t) := by unfold Obs A Bc Cc;ring
      _ = 0 := by rw [ho,two,hh,zero_mul,zero_mul,zero_add,sub_zero]
  have ht' := Wd.add_eq ((mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hs1)).resolve_left ht)
  have ea : s^2+(s+1)≠0 := by
    rw [←ht',sq,←mul_add];exact mul_ne_zero hs ht
  have eb : s^3+(s+1)≠0 := by
    have ej : s*(s+1)^2*(t+r^2+r)=s^3+(s+1) := by
      calc
        _ = (s+1)^2*(s*t)+s*((s+1)*r)^2+s*(s+1)*((s+1)*r) := by ring
        _ = s^3+(s+1)+2*(2*s^2+2*s) := by rw [ht',Wd.add_eq hh];ring
        _ = _ := by rw [two,zero_mul,add_zero]
    rw [←ej]
    exact mul_ne_zero (mul_ne_zero hs (pow_ne_zero _ hs1)) hc
  have ex := endH_ok s r
  have ez : atR s r 42 pU*(s+1)+atR s r 42 pV*s=0 := by
    rw [←congrArg (atR s r 42 pU*·) ht',←Wd.add_eq h1,
      show atR s r 42 pU*(s*t)=atR s r 42 pU*t*s by ring,←two_mul,two,zero_mul]
  rw [hh,zero_mul,zero_add,ez] at ex
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hr) hs)
    ea) eb) (pow_ne_zero _ hs1) ex.symm

theorem folded {s r t I : K} (hs : s≠0) (hs1 : s+1≠0)
    (hg : (s+1)*r+s≠0) (hi : I*((s+1)*r+s)^2=s*t^2)
    (hv : ((s+1)*r+s)^2*(t+r^2+r)+s*t^2≠0)
    (hc : t+r^2+r≠0)
    (ho : Obs s r t=0)
    (h1 : atR s r 42 pU*t+atR s r 42 pV=0)
    (h2 : atR s r 42 pC*t+atR s r 42 pD=0) : Terminal s t I := by
  have hr := no_r hs hs1 hv ho h1 h2
  exact terminal hs hs1 hr (no_h hs hs1 hr hv hc ho h1) hg hi ho h1 h2

end Young320.Fold.Two

-- MODULE: FoldGrid
namespace Young320.FoldCore
open FoldPack Binary Finset Polynomial
variable {A K : Type} [CommRing A] [Field K]

def line29 : ℕ → ℕ → ℕ
  | 0,_ => 0
  | i+1,x => Nat.add (line29 i x) (Nat.shiftLeft (digit x i) (Nat.mul 29 i))
def rows29 : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x => Nat.add (rows29 n x)
    (Nat.shiftLeft (line29 50 (cut (Nat.mul 192 n) x)) (Nat.mul 1450 n))

def cell (x i : ℕ) :=
  if i<2100 then digit (cut (192*(i/50)) x) (i%50) else 0

def poke (n : ℕ) : W := ⟨n,true⟩
theorem poke_raw (n : ℕ) : (poke n).raw=n := rfl

def grid (x : ℕ) : W := poke (rows29 42 x)
theorem grid_raw (x : ℕ) : (grid x).raw=rows29 42 x := by unfold grid;rw [poke_raw]

theorem split50 {R : Type} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (50*n), f i=∑ j ∈ range n, ∑ i ∈ range 50, f (50*j+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ (n:=n)]

theorem line29_sum (n x : ℕ) :
    line29 n x = ∑ i ∈ range n, digit x i*2^(29*i) := by
  induction n with
  | zero => simp [line29]
  | succ n ih =>
    rw [line29,sum_range_succ,ih]
    exact congrArg (_+·) (Nat.shiftLeft_eq _ _)

theorem rows29_sum (n x : ℕ) :
    rows29 n x = ∑ j ∈ range n, ∑ i ∈ range 50, digit (cut (192*j) x) i * 2^(29*(50*j+i)) := by
  induction n with
  | zero => simp [rows29]
  | succ n ih =>
    rw [rows29,sum_range_succ,ih,line29_sum]
    refine congrArg₂ Nat.add rfl ?_
    change (_ <<< (1450*n))=_
    rw [Nat.shiftLeft_eq,sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Nat.mul_assoc,←Nat.pow_add,show 29*i+1450*n=29*(50*n+i) by omega]
    rfl

theorem cell_small (x : ℕ) : Small (cell x) := by
  intro i hi
  unfold cell
  split
  · exact (digit_le _ _).trans_lt (by decide)
  · decide

theorem cell_val {R : Type} [Semiring R] (m : ℕ → R) (x : ℕ) :
    FoldPack.val m (cell x) = ∑ j ∈ range 42, ∑ i ∈ range 50,
      (digit (cut (192*j) x) i:R)*m (50*j+i) := by
  unfold FoldPack.val
  rw [←sum_subset (s₁:=range (50*42)) (range_mono (by decide)),split50]
  · refine sum_congr rfl (fun j hj => sum_congr rfl (fun i hi => ?_))
    have i0 := mem_range.mp hi
    have j0 := mem_range.mp hj
    rw [cell,if_pos (by omega),Nat.mul_add_div (by decide : 0<50),Nat.div_eq_of_lt i0,
      Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt i0]
  · intro i _ hi
    have h : ¬i<2100 := by simpa using hi
    rw [cell,if_neg h,Nat.cast_zero,zero_mul]

theorem grid_word (x : ℕ) : (grid x).raw = pack 365000 (cell x) := by
  have e := cell_val (fun i => (2:ℕ)^(29*i)) x
  simp only [FoldPack.val,Nat.cast_id] at e
  rw [grid_raw,rows29_sum,pack_sum,e]

theorem grid_sem (s r e : A) (x : ℕ) : Sem s r e 1 (grid x) (FoldPack.val (mon s r e) (cell x)) :=
  fun _ => ⟨cell x,cell_small x,grid_word x,Div2.refl _ _⟩

theorem grid_value (φ : A →+* K) (s r e : A) (x : ℕ) (h : narrow 192 42 50 x=true) :
    φ (FoldPack.val (mon s r e) (cell x))=Fold.atR (φ s) (φ r) 42 x := by
  rw [cell_val,map_sum,Fold.atR,bi,eval_finsetSum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have e1 := bi_pick K (by decide : 0<192) (by decide : 50≤192) (x:=x) (mem_range.mp hj)
  simp only [narrow,Nat.beq_eq] at h
  rw [h] at e1
  rw [e1,eval_mul,eval_pow,eval_C,poly_value,value,eval_finsetSum,map_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have i0 := mem_range.mp hi
  have j0 := mem_range.mp hj
  rw [mon,show (50*j+i)%50=i by omega,show (50*j+i)/50%50=j by omega,
    show (50*j+i)/2500=0 by omega,pow_zero,mul_one]
  simp only [map_mul,map_pow,map_natCast,eval_mul,eval_pow,eval_X,eval_natCast,mul_assoc]

open Fold

def under (w : W) : ℕ :=
  Nat.land w.raw (Nat.mul (ones 17) (Nat.div (Nat.sub (Nat.shiftLeft 1 60900) 1)
    (Nat.sub (Nat.shiftLeft 1 1450) 1)))
def overBound (w : W) : ℕ := Nat.shiftRight (Nat.sub w.raw (under w)) 493

def cl := witness (under (grid pC))
def ch := witness (overBound (grid pC))

def cubeP {R : Type} [Mul R] (a : R) := a*a*a
def fift {R : Type} [Mul R] (a : R) := (eighth a*fourth a)*cubeP a
def sevent {R : Type} [Mul R] (a : R) := eighth a*eighth a*a

def testC := zero (grid pC - (cl + sevent w0 * ch))
def test1 := zero (g2*cubeP (w0+1) + w1*g1 - w0*(grid pU*tt+grid pV))
def test2 := zero ((g3 + (e0*uu)*sqr g2)*eighth (w0+1) + (w2a*g1 + w2b*(fift w0*g1)) -
    (cl*tt+ch*(sevent w0*tt)+grid pD))

set_option maxHeartbeats 1800000 in
theorem poly_checks :
    (narrow 192 42 50 pU && narrow 192 42 50 pV && narrow 192 42 50 pC &&
      narrow 192 42 50 pD && testC && test1 && test2)=true := by decide +kernel

end Young320.FoldCore

-- MODULE: FoldExtract
namespace Young320.FoldCore
open FoldPack Fold
variable {A K : Type} [CommRing A] [Field K]

def Good (φ : A →+* K) (w r e : A) (x : W) (a : K) : Prop :=
  ∃ v, Sem w r e 1 x v ∧ φ v=a

namespace Good
variable {φ : A →+* K} {w r e : A} {x y : W} {a b : K}

theorem add (h : Good φ w r e x a) (j : Good φ w r e y b) : Good φ w r e (x+y) (a+b) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := j
  exact ⟨_,sem_add (by decide) hu hv,map_add _ _ _⟩

theorem mul (h : Good φ w r e x a) (j : Good φ w r e y b) : Good φ w r e (x*y) (a*b) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := j
  exact ⟨_,sem_mul (by decide) hu hv,map_mul _ _ _⟩

theorem eqv [CharP K 2] (h : Good φ w r e x a) (j : Good φ w r e y b)
    (hz : zero (x-y)=true) : a=b := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := j
  have q := (sem_sub (by decide) hu hv).vanish φ hz
  rwa [map_sub,sub_eq_zero] at q

theorem sq (h : Good φ w r e x a) : Good φ w r e (sqr x) (sqr a) := h.mul h

theorem pw4 (h : Good φ w r e x a) : Good φ w r e (fourth x) (fourth a) := h.sq.sq
theorem pw8 (h : Good φ w r e x a) : Good φ w r e (eighth x) (eighth a) := h.pw4.sq
theorem pw3 (h : Good φ w r e x a) : Good φ w r e (cubeP x) (cubeP a) := (h.mul h).mul h
theorem pw15 (h : Good φ w r e x a) : Good φ w r e (fift x) (fift a) :=
  (h.pw8.mul h.pw4).mul h.pw3
theorem pw17 (h : Good φ w r e x a) : Good φ w r e (sevent x) (sevent a) :=
  (h.pw8.mul h.pw8).mul h

theorem choice (φ : A →+* K) (w r e : A) (x : ℕ) :
    ∃ a, Good φ w r e (witness x) a := by
  obtain ⟨v,h⟩ := sem_witness w r e x
  exact ⟨_,_,h,rfl⟩

theorem cell_ok (φ : A →+* K) (w r e : A) {x : ℕ} (h : Binary.narrow 192 42 50 x=true) :
    Good φ w r e (grid x) (atR (φ w) (φ r) 42 x) :=
  ⟨_,grid_sem _ _ _ _,grid_value φ w r e x h⟩

theorem expressions (φ : A →+* K) (w r e : A) :
    Good φ w r e g1 (p1 (φ w) (φ r) (φ e)) ∧
    Good φ w r e uu (unitP (φ w) (φ r) (φ e)) ∧
    Good φ w r e tt (den (φ e)) := by
  have x : Good φ w r e w0 (φ w) := ⟨_,sem_t _ _ _ _,rfl⟩
  have y : Good φ w r e r0 (φ r) := ⟨_,sem_y _ _ _ _,rfl⟩
  have z : Good φ w r e e0 (φ e) := ⟨_,sem_u _ _ _ _,rfl⟩
  have o : Good φ w r e 1 1 := ⟨_,sem_one _ _ _ _,map_one _⟩
  have t := z.add (z.mul z)
  have x2 := x.mul x
  have y2 := y.mul y
  have x3 := x2.mul x
  have y3 := y2.mul y
  have b := ((x2.mul y2).add x3).add y2
  have c := (((x3.mul y3).add (x.mul y3)).add x3).add (x2.mul y)
  exact ⟨(((x.mul (x.add o)).mul (t.mul t)).add (b.mul t)).add c,
    (x.add o).mul (y2.add (x.mul ((t.add y2).add y))),t⟩

variable [CharP K 2] [CharZero A] [IsDomain A]

theorem cancel {i : ℕ} (hi : i≤4)
    (hf : φ (E.ev (start w r e) ((E.delta^[i]) expr))=0)
    (h : Good φ w r e x a) (j : Good φ w r e y b)
    (hu : unitP (φ w) (φ r) (φ e)≠0) (hb : b≠0)
    (hc : rChk i x y=true) : a=0 := by
  have p : Good φ w r e (raw i) 0 :=
    ⟨_,((init_ok w r e).next_ok expr i hi).weaken (by omega),hf⟩
  have z := p.eqv ((h.mul (expressions φ w r e).2.1).mul j).sq hc
  rw [sqr,eq_comm,mul_self_eq_zero] at z
  exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right hb)).resolve_right hu

set_option maxHeartbeats 1000000 in
theorem extract (φ : A →+* K) (w r e : A)
    (hf : ∀ i, φ (E.ev (start w r e) ((E.delta^[i]) expr))=0)
    (hw : φ w≠0) (hu : unitP (φ w) (φ r) (φ e)≠0) (ht : den (φ e)≠0) :
    Two.Obs (φ w) (φ r) (den (φ e))=0 ∧
    atR (φ w) (φ r) 42 pU*den (φ e)+atR (φ w) (φ r) 42 pV=0 ∧
    atR (φ w) (φ r) 42 pC*den (φ e)+atR (φ w) (φ r) 42 pD=0 := by
  obtain ⟨h1,hU,hT⟩ := expressions φ w r e
  obtain ⟨a,h2⟩ : ∃ a, Good φ w r e g2 a := choice φ w r e _
  obtain ⟨b,h3⟩ : ∃ b, Good φ w r e g3 b := choice φ w r e _
  have rawChecks := reduced
  simp only [allChecks,Bool.and_eq_true] at rawChecks
  have t2 := mul_ne_zero ht ht
  have t4 := mul_ne_zero t2 t2
  have t8 := mul_ne_zero t4 t4
  have q1 := cancel (by decide) (hf 1) h1 hT.sq hu t2 rawChecks.1.1
  have q2 := cancel (by decide) (hf 2) h2 hT.pw4 hu t4 rawChecks.1.2
  have q3 := cancel (by decide) (hf 3) h3 hT.pw8 hu t8 rawChecks.2
  have hy := poly_checks
  simp only [Bool.and_eq_true] at hy
  obtain ⟨⟨⟨⟨⟨⟨nU,nV⟩,nC⟩,nD⟩,cC⟩,c1⟩,c2⟩ := hy
  obtain ⟨u,hw1⟩ : ∃ u, Good φ w r e w1 u := choice φ w r e _
  obtain ⟨v,hw2⟩ : ∃ v, Good φ w r e w2a v := choice φ w r e _
  obtain ⟨p,hw3⟩ : ∃ p, Good φ w r e w2b p := choice φ w r e _
  obtain ⟨l,lo⟩ : ∃ l, Good φ w r e cl l := choice φ w r e _
  obtain ⟨k,up⟩ : ∃ k, Good φ w r e ch k := choice φ w r e _
  have x : Good φ w r e w0 (φ w) := ⟨_,sem_t _ _ _ _,rfl⟩
  have z : Good φ w r e e0 (φ e) := ⟨_,sem_u _ _ _ _,rfl⟩
  have o : Good φ w r e 1 1 := ⟨_,sem_one _ _ _ _,map_one _⟩
  have ec := (cell_ok φ w r e nC).eqv (lo.add (x.pw17.mul up)) cC
  have e1 := ((h2.mul (x.add o).pw3).add (hw1.mul h1)).eqv
    (x.mul (((cell_ok φ w r e nU).mul hT).add (cell_ok φ w r e nV))) c1
  have e2 := (((h3.add ((z.mul hU).mul h2.sq)).mul (x.add o).pw8).add
    ((hw2.mul h1).add (hw3.mul (x.pw15.mul h1)))).eqv
    (((lo.mul hT).add (up.mul (x.pw17.mul hT))).add (cell_ok φ w r e nD)) c2
  simp only [q1,q2,q3,sqr,zero_mul,mul_zero,add_zero] at e1 e2
  refine ⟨?_,(mul_eq_zero.mp e1.symm).resolve_left hw,?_⟩
  · simpa only [p1,Two.Obs,Two.A,Two.Bc,Two.Cc,pow_succ,pow_zero,one_mul] using q1
  · rw [ec,add_mul,mul_right_comm (sevent (φ w)),mul_comm (sevent (φ w)*_)]
    exact e2.symm
end Good
end Young320.FoldCore

-- MODULE: TripleForm
namespace Young320.One

variable {A : Type} [CommRing A]

def F (x y v d : A) :=
  d*v^2+x^3*(2*v^2-2)+x^2*y*(-d*v^2+2*d-2*v)+x^2*(-2*d*v^2+d+2*v)+
  x*y*(d^2*v^2-d^2-4*v^2+4)+y^3*(-d+2*v)+y^2*(d*v^2-2*d+2*v)+y*(2*d*v^2-d-2*v)-2*v

def N (x y v : A) := v^2+(v^2*y+1)*x^2+y^3+y^2*v^2+y
def L (x y v : A) := x*y*(1+v^2)
end Young320.One

-- MODULE: TripleCert
namespace Young320.One
variable {A : Type} [CommRing A] {K : Type} [Field K] [CharP K 2]

theorem F_map {R : Type} [CommRing R] (φ : A →+* R) (x y v d : A) :
    φ (F x y v d)=F (φ x) (φ y) (φ v) (φ d) := by
  simp only [F,map_pow,map_mul,map_add,map_sub,map_neg,map_ofNat]

theorem leading {x y v d : K} (hd : d≠0) (hf : F x y v d=0) : N x y v=L x y v*d := by
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show d*(N x y v-L x y v*d)=0 from ?_)).resolve_left hd
  calc
    _ = F x y v d - 2*(d^2*v^2*x*y-d*v^2*x^2*y-d*v^2*x^2+d*v^2*y+d*x^2*y-
          d*y^3-d*y^2-d*y+v^2*x^3-2*v^2*x*y-v*x^2*y+v*x^2+v*y^3+v*y^2-v*y-v-x^3+2*x*y) := by
      unfold N L F; ring
    _ = 0 := by rw [hf,h2,zero_mul,sub_zero]

end Young320.One

-- MODULE: FoldShift
namespace Young320.FoldCore
open Young320.One (F N L F_map leading)
variable {A K : Type} [CommRing A] [Field K]

namespace E

theorem vsub (s : Vec A) (x y : E) : ev s (x-y) = ev s x-ev s y := by rw [sub_eq_add_neg];rfl

end E

set_option maxHeartbeats 600000 in
theorem form_eq (x y v d l z q : A) :
    E.ev ⟨z*x,z*y,q*v,l*d,l,z,q⟩ expr=z^3*q^2*l^2*F x y v d := by
  simp only [expr,E.vsub,E.ev,F]
  ring

theorem shifted_vanish [CharZero A] [IsDomain A] (σ : A →+* A)
    {x y v d : A} (hx : σ x=x^2-2*y) (hy : σ y=y^2) (hv : σ v=v^2) (hd : σ d=d^2-2)
    (hf : F x y v d=0) (m : ℕ) (l z q : A) :
    E.ev ⟨z*x,z*y,q*v,l*d,l,z,q⟩ ((E.delta^[m]) expr)=0 := by
  induction m generalizing x y v d l z q with
  | zero => rw [Function.iterate_zero_apply,form_eq,hf,mul_zero]
  | succ m ih =>
    have hx' : σ (σ x)=(σ x)^2-2*σ y := by nth_rw 1 [hx];rw [map_sub,map_pow,map_mul,map_ofNat]
    have hy' : σ (σ y)=(σ y)^2 := by nth_rw 1 [hy];rw [map_pow]
    have hv' : σ (σ v)=(σ v)^2 := by nth_rw 1 [hv];rw [map_pow]
    have hd' : σ (σ d)=(σ d)^2-2 := by nth_rw 1 [hd];rw [map_sub,map_pow,map_ofNat]
    have hf' : F (σ x) (σ y) (σ v) (σ d) = 0 := by rw [←F_map,hf,map_zero]
    have e : (Vec.mk (z*x) (z*y) (q*v) (l*d) l z q).shift=
        ⟨z^2*σ x,z^2*σ y,q^2*σ v,l^2*σ d,l^2,z^2,q^2⟩ := by
      rw [hx,hy,hv,hd]
      simp only [Vec.shift,Vec.mk.injEq]
      exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩
    apply mul_left_cancel₀ (show (2:A)≠0 by simp)
    rw [Function.iterate_succ_apply',E.ev_delta,e,ih hx hy hv hd hf,
      ih hx' hy' hv' hd' hf',zero_mul,sub_zero,mul_zero]

theorem reduction [CharZero A] [IsDomain A] (φ : A →+* K) (σ : A →+* A)
    {x y v d : A} (hx : σ x=x^2-2*y) (hy : σ y=y^2) (hv : σ v=v^2) (hd : σ d=d^2-2)
    (hf : F x y v d=0) (w r e z q : A)
    (hw : φ w=φ z*φ x) (ha : φ e*φ e=φ z*φ y) (hp : φ r-φ e=φ q*φ v)
    (hz : 1-φ z*φ y=φ z) (hq : 1-φ q*φ v=φ q)
    (hn : (φ w*φ w+1)*(φ r*φ r)+φ w*φ w=φ w*(φ e*φ e+φ e*φ e*(φ e*φ e))*φ d)
    (m : ℕ) : φ (E.ev (start w r e) ((E.delta^[m]) expr))=0 := by
  let l := w*(e*e+e*e*(e*e))
  have a := congrArg φ (shifted_vanish σ hx hy hv hd hf m l z q)
  rw [E.ev_map,map_zero] at a
  have eq : (start w r e).map φ=(Vec.mk (z*x) (z*y) (q*v) (l*d) l z q).map φ := by
    simp only [Vec.map,start,Vec.mk.injEq,l,map_mul,map_add,map_sub,map_one]
    exact ⟨hw,ha,hp,hn,trivial,by rw [ha,hz],by rw [hp,hq]⟩
  rw [E.ev_map,eq]
  exact a

end Young320.FoldCore

-- MODULE: FoldActual
namespace Young320.FoldCore

open Fold
open Young320.One (N L F)
variable {A K : Type} [CommRing A] [Field K] [CharP K 2]

theorem add_self (x : K) : x+x=0 := by rw [←two_mul,two,zero_mul]
theorem add_sub (x y : K) : x-y=x+y := by
  rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_left (add_self y)]

theorem sq_injective : Function.Injective (fun x : K => x^2) := by
  intro x y h
  change x^2=y^2 at h
  exact Wd.add_eq (eq_zero_of_pow_eq_zero (show (x+y)^2=0 by rw [sq_sum,h,add_self]))

theorem term_square {s b i : K} (h : Terminal s b i) : Terminal (s^2) (b^2) (i^2) := by
  unfold Terminal at *
  simp only [tr_sq]
  rcases h with ⟨h,w⟩ | h | ⟨h,w⟩ | h
  · left
    refine ⟨by rw [h,one_pow],?_⟩
    rw [←pow_mul,mul_comm (2:ℕ),pow_mul]
    exact fun e => w (sq_injective (a₁:=s^8) (a₂:=s) e)
  · right;left;rw [h,one_pow]
  · right;right;left;rw [h,w,one_pow,zero_pow (by decide)]
    trivial
  · right;right;right;rw [h,one_pow]

def invOdd (y : A) : ℕ → A
  | 0 => 0
  | k+1 => y+y^2*invOdd y k

theorem inv_eq (y : K) (k : ℕ) : (1+y)^2*invOdd y k=y+y^(2*k+1) := by
  induction k with
  | zero => simp only [invOdd,mul_zero,Nat.zero_add,pow_one,add_self]
  | succ k ih =>
    rw [invOdd,mul_add,mul_left_comm ((1+y)^2) (y^2),ih,sq_sum,one_pow,
      show 2*(k+1)+1=2+(2*k+1) by omega,pow_add y 2]
    calc
      _ = y+y^2*y^(2*k+1)+2*y^3 := by ring
      _ = _ := by rw [two,zero_mul,add_zero]

theorem inv_image (φ : A →+* K) (y : A) {k : ℕ}
    (h : (φ y)^(2*k+1)=1) (hy : 1+φ y≠0) : φ (invOdd y k)=1/(1+φ y) := by
  have e (i : ℕ) : φ (invOdd y i)=invOdd (φ y) i := by
    induction i with
    | zero => rw [invOdd,invOdd,map_zero]
    | succ i ih => rw [invOdd,invOdd,map_add,map_mul,map_pow,ih]
  rw [e]
  apply mul_left_cancel₀ (pow_ne_zero 2 hy)
  rw [inv_eq,h]
  field_simp
  ring

theorem term_B {e y : K} (h : 1+y≠0) (he : e^2=y/(1+y)) :
    (den e)^2=y/(1+y)^2 := by
  rw [den,←sq,sq_sum,he]
  field_simp
  calc
    _ = y+2*y^2 := by ring
    _ = y := by rw [two,zero_mul,add_zero]

theorem term_C {e r v : K} (h : 1+v≠0) (hr : r=e+v/(1+v)) :
    den e+r^2+r=v/(1+v)^2 := by
  rw [den,←sq,hr,sq_sum]
  calc
    _ = (v/(1+v))^2+v/(1+v)+2*(e^2+e) := by ring
    _ = _ := by
      rw [two,zero_mul,add_zero]
      field_simp
      calc
        _ = v+2*v^2 := by ring
        _ = v := by rw [two,zero_mul,add_zero]

theorem norm_id (x y v : K) (hy : 1+y≠0) (hv : 1+v≠0) :
    ((x/(1+y))^2+1)*(y/(1+y)+(v/(1+v))^2)+(x/(1+y))^2 =
    N x y v / ((1+y)^3*(1+v)^2) := by
  field_simp
  unfold N
  have e3 : (3:K)=1 := by rw [show (3:K)=2+1 by ring,two,zero_add]
  have e4 : (4:K)=0 := by rw [show (4:K)=2+2 by ring,two,zero_add]
  have e5 : (5:K)=1 := by rw [show (5:K)=4+1 by ring,e4,zero_add]
  ring_nf
  simp only [two,e3,e4,e5,mul_zero,mul_one,add_zero]

theorem norm_l (x y v d : K) (hy : 1+y≠0) (hv : 1+v≠0) :
    Young320.One.L x y v*d/((1+y)^3*(1+v)^2) = x/(1+y)*(y/(1+y)^2)*d := by
  unfold Young320.One.L
  have e : (1+v)^2=1+v^2 := by rw [sq_sum,one_pow]
  rw [←e]
  field_simp

theorem norm_unit (b c v : K) (hy : 1+b*c≠0) (hv : 1+v≠0) :
    b*c/(1+b*c)+(v/(1+v))^2+(b+c)/(1+b*c)*(v/(1+v)^2) =
      (v+b)*(v+c)/((1+b*c)*(1+v)^2) := by
  field_simp
  ring_nf
  simp only [two,mul_zero,add_zero]

theorem norm_nz (t u v : K) (hv : 1+v≠0) (htu : t*u=1) :
    (t+u)*(v/(1+v)^2)+1=(v+t)*(v+u)/(1+v)^2 := by
  field_simp
  ring_nf
  simp only [two,mul_zero,add_zero,htu]

end Young320.FoldCore

-- MODULE: FoldReduced
namespace Young320.FoldCore
open Fold
open Young320.One (N L F)
variable {A K : Type} [CommRing A] [Field K] [CharP K 2]

theorem sum_ne {x y : K} (h : x≠y) : x+y≠0 := by
  rw [←add_sub]
  exact sub_ne_zero.mpr h

theorem reduced_case {n : ℕ} (h3 : 3∣n) {t u b c v w r e : K}
    (ht : ∀ l : ℕ, t^l=1 → n∣l) (ht1 : 1+t≠0) (htu : t*u=1) (hd : t+u≠0)
    (hb : b^n=1) (hc : c^n=1) (hy : 1+b*c≠0)
    (hb0 : b≠0) (hc0 : c≠0) (hv0 : v≠0)
    (hb1 : b≠1) (hc1 : c≠1) (hv1 : 1+v≠0)
    (hbc : b≠c) (hvb : v≠b) (hvc : v≠c) (hvt : v≠t) (hvu : v≠u)
    (hw : w=(b+c)/(1+b*c)) (he : e^2=b*c/(1+b*c)) (hr : r=e+v/(1+v))
    (hN : N (b+c) (b*c) v=Young320.One.L (b+c) (b*c) v*(t+u))
    (get : w≠0 → unitP w r e≠0 → den e≠0 →
      (w*w+1)*(r*r)+w*w=w*(e*e+e*e*(e*e))*(t+u) →
      Two.Obs w r (den e)=0 ∧
      atR w r 42 pU*den e+atR w r 42 pV=0 ∧
      atR w r 42 pC*den e+atR w r 42 pD=0) : False := by
  have hB := term_B hy he
  have hC := term_C hv1 hr
  have hC0 : den e+r^2+r≠0 := hC ▸ div_ne_zero hv0 (pow_ne_zero _ hv1)
  have hw0 : w≠0 := hw ▸ div_ne_zero (sum_ne hbc) hy
  have hw1 : w+1≠0 := by
    have j : w+1=(b+1)*(c+1)/(1+b*c) := by rw [hw];field_simp;ring
    rw [j];exact div_ne_zero (mul_ne_zero (sum_ne hb1) (sum_ne hc1)) hy
  have hT2 : den e ^ 2≠0 := by rw [hB];exact div_ne_zero (mul_ne_zero hb0 hc0) (pow_ne_zero _ hy)
  have hT : den e≠0 := by intro h;rw [h,zero_pow (by decide)] at hT2;exact hT2 rfl
  have hr2 : r^2=b*c/(1+b*c)+(v/(1+v))^2 := by rw [hr,sq_sum,he]
  have hU : unitP w r e≠0 := by
    rw [unitP,←sq,hC,hr2]
    apply mul_ne_zero hw1
    rw [hw,norm_unit b c v hy hv1]
    exact div_ne_zero (mul_ne_zero (sum_ne hvb) (sum_ne hvc)) (mul_ne_zero hy (pow_ne_zero _ hv1))
  have hnorm : (w^2+1)*r^2+w^2=w*(den e)^2*(t+u) := by
    rw [hB,hw,hr2,norm_id _ _ _ hy hv1,hN,norm_l _ _ _ _ hy hv1]
  have hg : ((w+1)*r+w)^2=w*(den e)^2*(t+u) := by
    rw [sq_sum,mul_pow,sq_sum,one_pow,hnorm]
  have hg0 : (w+1)*r+w≠0 := by
    have h := mul_ne_zero (mul_ne_zero hw0 hT2) hd
    rw [←hg] at h
    exact fun j => h (by rw [j,zero_pow (by decide)])
  have hi : t/(1+t)^2*((w+1)*r+w)^2=w*(den e)^2 := by
    rw [hg,mul_left_comm]
    have j : t/(1+t)^2*(t+u)=1 := by
      field_simp
      rw [sq_sum,one_pow,mul_add,htu]
      ring
    rw [j,mul_one]
  have hp : ((w+1)*r+w)^2*(den e+r^2+r)+w*(den e)^2≠0 := by
    rw [hg,hC,mul_assoc (w*(den e)^2),←mul_add_one, norm_nz _ _ _ hv1 htu]
    exact mul_ne_zero (mul_ne_zero hw0 hT2)
      (div_ne_zero (mul_ne_zero (sum_ne hvt) (sum_ne hvu)) (pow_ne_zero _ hv1))
  obtain ⟨ho,h1,h2⟩ := get hw0 hU hT (by
    rw [←sq,←sq,←sq,←sq,←sq_sum]
    simpa only [den,←sq] using hnorm)
  have j := term_square (Two.folded hw0 hw1 hg0 hi hp hC0 ho h1 h2)
  rw [hB,hw,div_pow] at j
  exact Fold.impossible h3 ht ht1 hb hc hy j

end Young320.FoldCore

-- MODULE: FoldLift
namespace Young320.FoldCore
open Fold
open Young320.One (N L F)
variable {A K : Type} [CommRing A] [Field K] [CharP K 2]

omit [CharP K 2] in
theorem inv_short {x : K} (h : 1+x≠0) : 1-1/(1+x)*x=1/(1+x) := by
  field_simp
  ring

theorem sq_root {k : ℕ} {x : K} (h : 1+x≠0) (hp : x^(2*k+1)=1) :
    (1/(1+x)*(x^(k+1)+x))^2=x/(1+x) := by
  rw [mul_pow,sq_sum,←pow_mul,show (k+1)*2=2*k+1+1 by omega,pow_add x (2*k+1),hp,
    one_mul,pow_one]
  field_simp

theorem transport [CharZero A] [IsDomain A] (φ : A →+* K) (σ : A →+* A) {k : ℕ}
    (h3 : 3∣2*k+1) {t u b c : K} {x y v d : A}
    (ht : ∀ l : ℕ, t^l=1 → 2*k+1∣l) (ht1 : 1+t≠0) (htu : t*u=1) (hd0 : t+u≠0)
    (hb : b^(2*k+1)=1) (hc : c^(2*k+1)=1) (hv' : (φ v)^(2*k+1)=1) (hy' : 1+b*c≠0)
    (hb0 : b≠0) (hc0 : c≠0) (hv0 : φ v≠0)
    (hb1 : b≠1) (hc1 : c≠1) (hv1 : 1+φ v≠0)
    (hbc : b≠c) (hvb : φ v≠b) (hvc : φ v≠c) (hvt : φ v≠t) (hvu : φ v≠u)
    (hN : N (b+c) (b*c) (φ v)=Young320.One.L (b+c) (b*c) (φ v)*(t+u))
    (hX : φ x=b+c) (hY : φ y=b*c) (hD : φ d=t+u)
    (hx : σ x=x^2-2*y) (hy : σ y=y^2) (hv : σ v=v^2) (hd : σ d=d^2-2)
    (hf : F x y v d=0) : False := by
  let z := invOdd y k
  let q := invOdd v k
  let w := z*x
  let e := z*(y^(k+1)+y)
  let r := e+q*v
  have yp : (φ y)^(2*k+1)=1 := by rw [hY,mul_pow,hb,hc,one_mul]
  have yn : 1+φ y≠0 := by rw [hY];exact hy'
  have q0 : φ q=1/(1+φ v) := inv_image φ v hv' hv1
  have z0 : φ z=1/(1+φ y) := inv_image φ y yp yn
  have wm : φ w=φ z*φ x := map_mul _ _ _
  have wn : φ w=(b+c)/(1+b*c) := by rw [wm,z0,hY,hX,div_mul_eq_mul_div,one_mul]
  have em : (φ e)^2=φ y/(1+φ y) := by
    rw [show e=z*(y^(k+1)+y) from rfl,map_mul,z0,map_add,map_pow,sq_root yn yp]
  have en : (φ e)^2=b*c/(1+b*c) := by rw [em,hY]
  have rm : φ r-φ e=φ q*φ v := by
    rw [show r=e+q*v from rfl,map_add,map_mul φ q v,add_sub_cancel_left]
  have rn : φ r=φ e+φ v/(1+φ v) := by
    rw [show r=e+q*v from rfl,map_add,map_mul φ q v,q0,div_mul_eq_mul_div,one_mul]
  refine reduced_case h3 ht ht1 htu hd0 hb hc hy' hb0 hc0 hv0 hb1 hc1 hv1
    hbc hvb hvc hvt hvu wn en rn hN ?_
  intro hw hu he hn
  rw [←hD] at hn
  exact Good.extract φ w r e
    (reduction φ σ hx hy hv hd hf w r e z q wm
      (by rw [←sq,em,z0,div_mul_eq_mul_div,one_mul]) rm
      (by rw [z0];exact inv_short yn) (by rw [q0];exact inv_short hv1) hn)
    hw hu he

end Young320.FoldCore

-- MODULE: TripleFactors
namespace Young320.One

variable {K : Type} [Field K] [CharP K 2]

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

end Young320.One

-- MODULE: Alu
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

-- MODULE: MixedForm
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

-- MODULE: MixedCheck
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

-- MODULE: MixedCert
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

-- MODULE: MixedOrders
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

-- MODULE: MixedExcluded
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

-- MODULE: FoldComplex
namespace Young320.One

theorem folded_excluded {n : ℕ} (ho : Odd n) (h3 : 3∣n)
    {b c v t u : ℂ} (hb : b^n=1) (hc : c^n=1) (hv : v^n=1) (ht : t^n=1) (hu : u^n=1)
    (htu : t*u=1) (hne : t≠u) (hb1 : b≠1) (hc1 : c≠1) (hv1 : v≠1)
    (hbc : b≠c) (hvb : v≠b) (hvc : v≠c) (hbt : b≠t) (hbu : b≠u)
    (hvt : v≠t) (hvu : v≠u) (hp : IsPrimitiveRoot t n) :
    F (b+c) (b*c) v (t+u)≠0 := by
  intro hf
  have hn : n≠0 := by obtain ⟨k,hk⟩ := ho;omega
  have nz {x : ℂ} (hx : x^n=1) : x≠0 := by
    intro h;rw [h,zero_pow hn] at hx;exact zero_ne_one hx
  obtain ⟨l⟩ := choose_lift ho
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
  have e := leading (x:=l.φ (l.F b+l.F c)) (y:=l.φ (l.F b*l.F c)) (v:=l.φ (l.F v)) hD
    (by rw [←F_map,he,map_zero])
  rw [map_add,map_mul,map_add] at e
  have ht1 : t≠1 := by
    intro e
    apply hne
    rw [e,one_mul] at htu
    exact e.trans htu.symm
  have primitive : ∀ i : ℕ, l.φ (l.F t)^i=1 → n∣i := by
    intro i h
    apply hp.dvd_of_pow_eq_one
    simpa only [one_pow] using l.pow_sep ht (one_pow n) i (by rw [l.one,map_one,one_pow,h])
  have unit : l.φ (l.F t)*l.φ (l.F u)=1 := by rw [←map_mul,l.unit ht hu htu,map_one]
  have non := nonunit rfl rfl (FoldCore.sum_ne (l.sep_ne hb hc hbc)) (l.sep_one hv hv1)
    (l.sep_ne hb ht hbt) (l.sep_ne hb hu hbu) unit e
  rw [add_comm] at non
  obtain ⟨k,rfl⟩ := ho
  exact FoldCore.transport l.φ l.σ h3 primitive (FoldCore.sum_ne (l.sep_one ht ht1).symm)
    unit (FoldCore.sum_ne (l.sep_ne ht hu hne)) (l.root hb) (l.root hc) (l.root hv) non
    (l.nonzero hb (nz hb)) (l.nonzero hc (nz hc)) (l.nonzero hv (nz hv))
    (l.sep_one hb hb1) (l.sep_one hc hc1) (FoldCore.sum_ne (l.sep_one hv hv1).symm)
    (l.sep_ne hb hc hbc) (l.sep_ne hv hb hvb) (l.sep_ne hv hc hvc)
    (l.sep_ne hv ht hvt) (l.sep_ne hv hu hvu) e
    (map_add _ _ _) (map_mul _ _ _) (map_add _ _ _) hx hy (l.shift v) hd he

end Young320.One

-- MODULE: TripleExcluded
namespace Young320.One

set_option maxHeartbeats 1200000 in
theorem raw_factor (r b c v d : ℂ) :
    raw d r (r*b^2) (r*c^2) (r*v) (r*b) (r*c) =
      (2*r^6*d*b*c*(c-b))*F (b+c) (b*c) v d := by
  simp only [raw,det,row,F]
  ring

end Young320.One

-- MODULE: ReflectedPolys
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

-- MODULE: ReflectedShift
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

-- MODULE: ReflectedResidue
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

-- MODULE: ReflectedCubes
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

-- MODULE: Pairs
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

-- MODULE: Arrangement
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

-- MODULE: ReflectedActual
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

-- MODULE: PairsFactor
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

-- MODULE: MixedDet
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

-- MODULE: MixedCD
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

-- MODULE: PairsUniform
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

-- MODULE: Separated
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

-- MODULE: Coprime
namespace Young320
theorem det_rot (x y z : ℂ × ℂ × ℂ) : det z x y = det x y z := by
  unfold det;ring

end Young320

-- MODULE: FoldPolygon
namespace Young320
open scoped ComplexConjugate
open Young320.Reflected

theorem One.not_folded {n : ℕ} (ho : Odd n) (h3 : 3∣n) {t r y z a b c : ℂ}
    (hp : IsPrimitiveRoot t n) (ht : t^n=1) (htn : t≠conj t)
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
  have atn : a/r≠t := by
    intro ha
    apply ga.two
    rw [(div_eq_iff dz).mp ha,←mul_assoc,mul_comm _ t,unit,one_mul]
  have aun : a/r≠conj t := by
    intro ha
    apply ga.one
    rw [(div_eq_iff dz).mp ha,←mul_assoc,unit,one_mul]
  have z := One.folded_excluded ho h3 (div hb) (div hc) (div ha) ht hu unit htn bb cc aa
    (dne hbc) (dne hab) (dne hac) bt bu atn aun hp
  apply z
  exact (mul_eq_zero.mp hh.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (pow_ne_zero _ dz)) hd) (nz (div hb))) (nz (div hc))) (sub_ne_zero.mpr (dne hbc.symm)))

variable {k : ℕ}

theorem folded_forces (hk : 0< k) (h3 : 3∣(2*k+1)) {i j l u v w : Fin (2*k+1)}
    (gi : Legal i u) (gj : Legal j v) (gl : Legal l w)
    (hij : i≠j)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (rij : ref k i u=ref k j v)
    (he : let n := 2*k+1
          det (line (vertex n i) (edgeMidpoint n u))
              (line (vertex n j) (edgeMidpoint n v))
              (line (vertex n l) (edgeMidpoint n w))=0) : ref k i u=ref k l w := by
  rcases polygon_reflected hk hij rij he with h | h
  · have ho : Odd (2*k+1) := ⟨k,rfl⟩
    have hn : 2*k+1≠0 := by omega
    simp only [midpoint_formula] at he
    exfalso
    exact One.not_folded ho h3 (tau_prim k) (tau_unit k) (tau_distinct hk)
      (vertex_unit hn l) (vertex_unit hn i) (vertex_unit hn j)
      (dir_unit k w) (dir_unit k u) (dir_unit k v)
      (dir_sep huw.symm) (dir_sep hvw.symm) (dir_sep huv)
      gl.good gi.good gj.good h.symm (rij.symm.trans h.symm) ((det_rot _ _ _).trans he)
  · exact h.symm

theorem reflected_H2 (hk : 0< k) (h3 : 3∣(2*k+1)) {i j l u v w : Fin (2*k+1)}
    (gi : Legal i u) (gj : Legal j v) (gl : Legal l w)
    (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (h : ref k i u=ref k j v ∨ ref k l w=ref k i u ∨ ref k j v=ref k l w)
    (he : let n := 2*k+1
          det (line (vertex n i) (edgeMidpoint n u))
              (line (vertex n j) (edgeMidpoint n v))
              (line (vertex n l) (edgeMidpoint n w))=0) : Reverse i j l u v w := by
  obtain ⟨h1,h2⟩ : ref k i u=ref k j v ∧ ref k i u=ref k l w := by
    rcases h with r | r | r
    · have z := folded_forces hk h3 gi gj gl hij huv huw hvw r he
      exact ⟨r,z⟩
    · have z := folded_forces hk h3 gl gi gj hil.symm huw.symm hvw.symm huv r
        ((det_rot _ _ _).trans he)
      exact ⟨r.symm.trans z,r.symm⟩
    · have z := folded_forces hk h3 gj gl gi hjl hvw huv.symm huw.symm r
        ((det_rot _ _ _).symm.trans he)
      exact ⟨z.symm,z.symm.trans r⟩
  exact all_reflected hk gi gj gl hij hil hjl huv huw hvw h1 h2 he

end Young320

-- MODULE: FoldResidual
namespace Young320
open scoped ComplexConjugate
open Young320.Reflected

def Residual : Prop := ∀ [DecidableEq ℂ] {k : ℕ} (_hk : 0< k) (_h3 : 3∣(2*k+1)) {i j l u v w : Fin (2*k+1)}
    (_gi : Legal i u) (_gj : Legal j v) (_gl : Legal l w)
    (_hij : i≠j) (_hil : i≠l) (_hjl : j≠l)
    (_huv : u≠v) (_huw : u≠w) (_hvw : v≠w)
    (_he : let n := 2*k+1
          det (line (vertex n i) (edgeMidpoint n u))
              (line (vertex n j) (edgeMidpoint n v))
              (line (vertex n l) (edgeMidpoint n w))=0),
    ref k i u≠ref k j v → ref k i u≠ref k l w → ref k j v≠ref k l w →
    (¬∀ s : ℂ, Even ((sixRoots k i j l u v w).count s)) → False

theorem H2_core (remaining : Residual) {k : ℕ} (hk : 0< k) (h3 : 3∣(2*k+1)) {i j l u v w : Fin (2*k+1)}
    (gi : Legal i u) (gj : Legal j v) (gl : Legal l w)
    (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (he : let n := 2*k+1
          det (line (vertex n i) (edgeMidpoint n u))
              (line (vertex n j) (edgeMidpoint n v))
              (line (vertex n l) (edgeMidpoint n w))=0) : Reverse i j l u v w := by
  classical
  by_cases pair : ref k i u=ref k j v ∨ ref k l w=ref k i u ∨ ref k j v=ref k l w
  · exact reflected_H2 hk h3 gi gj gl hij hil hjl huv huw hvw pair he
  exfalso
  apply remaining hk h3 gi gj gl hij hil hjl huv huw hvw he (fun e => pair (.inl e))
    (fun e => pair (.inr (.inl e.symm))) (fun e => pair (.inr (.inr e)))
  intro heven
  have ho : Odd (2*k+1) := ⟨k,rfl⟩
  have hn : 2*k+1≠0 := by omega
  have arr := four_arrangements heven
      (diag_ne ho (vertex_unit hn i) (dir_unit k u) (dir_unit k v) (dir_unit k w)
        gi.good.axis)
      (diag_ne ho (vertex_unit hn j) (dir_unit k v) (dir_unit k w) (dir_unit k u)
        gj.good.axis)
      (diag_ne ho (vertex_unit hn l) (dir_unit k w) (dir_unit k u) (dir_unit k v)
        gl.good.axis)

  apply impossible_pair ho (by omega) (tau_prim k)
    (vertex_unit hn i) (vertex_unit hn j) (vertex_unit hn l)
    (dir_unit k u) (dir_unit k v) (dir_unit k w)
    (dir_sep huv) (dir_sep huw) (dir_sep hvw)
    gi.good.axis gj.good.axis gl.good.axis _ arr
  simp only [midpoint_formula] at he
  rw [Mixed.T,inv_eq_of_mul_eq_one_left (tau_conj k)]
  exact raw_of_line hn (by rw [map_add,starRingEnd_self_apply,add_comm])
    (vertex_unit hn i) (vertex_unit hn j) (vertex_unit hn l)
    (dir_unit k u) (dir_unit k v) (dir_unit k w) he

-- Pending #261807, H2 by @treybeathard-jpg, OMA definitions by @prbuckley.
theorem H2_from_residual (remaining : Residual) : ∀ k : ℕ, 0 < k → 3 ∣ (2*k+1) →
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
    det (row c) (row e) (row f) = 0 →
    ∃ m : ℕ, 0 < m ∧ n=3*m ∧
      (((e.val.1-c.val.1).val=m ∧ (f.val.1-c.val.1).val=2*m) ∨
        ((f.val.1-c.val.1).val=m ∧ (e.val.1-c.val.1).val=2*m)) ∧
      c.val.1+c.val.2=e.val.1+e.val.2 ∧ c.val.1+c.val.2=f.val.1+f.val.2 := by
  intro k hk h3 n C ax row det c e f ac ae af ij il jl uv uw vw h
  exact H2_core remaining hk h3 (i:=c.val.1) (j:=e.val.1) (l:=f.val.1)
    (u:=c.val.2) (v:=e.val.2) (w:=f.val.2)
    ⟨c.property.1,c.property.2,ac⟩ ⟨e.property.1,e.property.2,ae⟩
    ⟨f.property.1,f.property.2,af⟩ ij il jl uv uw vw h

end Young320

-- MODULE: SlicePolygon
namespace Young320
open scoped ComplexConjugate
open Slice Reflected

def Orders (l : List ℂ) (n : ℕ) : Prop :=
  (∀ w∈l,w^315=1) ∨ ∃ z r, z^n=1 ∧ r^3=1 ∧ r≠1 ∧ z^315≠1 ∧ modes l z r

theorem strict_order {l : List ℂ} {n : ℕ}
    (h : (∀ w∈l,w^315=1) ∨ Param l n) : Orders l n := by
  rcases h with e|⟨z,r,hz,hr,hr1,p⟩
  · exact .inl e
  by_cases q : z^315=1
  · left
    have g : r^315=1 := Transport.third_pow (by decide) hr
    have x := Transport.nth_pow q 2
    have y := Transport.nth_pow q 3
    intro w hw
    rcases p with p|p|p <;> rw [p.mem_iff] at hw <;>
      simp only [trio,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
        Bool.false_eq_true,ite_false,ite_true] at hw <;>
      rcases hw with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;>
      simp only [mul_pow,div_pow,inv_pow,inv_inv,q,x,y,g,inv_one,one_mul,div_one,one_pow]
  · exact .inr ⟨z,r,hz,hr,hr1,q,p⟩

theorem line_sliced [DecidableEq ℂ] {n : ℕ} (ho : Odd n) (h3 : 3∣n)
    {t x y z a b c : ℂ} (hp : IsPrimitiveRoot t n) (ht : t^n=1) (htu : t≠conj t)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1)
    (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hxy : x≠y) (hyz : y≠z) (hzx : z≠x)
    (hab : a≠b) (hbc : b≠c) (hca : c≠a)
    (hrxy : a^2/x≠b^2/y) (hryz : b^2/y≠c^2/z) (hrzx : c^2/z≠a^2/x)
    (he : let d := t + conj t
          det (line x (d*a/2)) (line y (d*b/2)) (line z (d*c/2))=0)
    (ne : ¬∀ w : ℂ, Even ([L x a b c,L y b c a,L z c a b,R x a b c,R y b c a,R z c a b].count w)) :
    Orders [L x a b c,L y b c a,L z c a b,R x a b c,R y b c a,R z c a b] n := by
  obtain ⟨_,H⟩ := cyc_transport ho
  have hn : n≠0 := by obtain ⟨k,e⟩ := ho;omega
  have hu : (conj t)^n=1 := by rw [←map_pow,ht,map_one]
  apply strict_order
  exact H.sliced ho h3 hp ht hu htu hx hy hz ha hb hc hxy hyz hzx hab hbc hca hrxy hryz hrzx
    (raw_of_line hn (by rw [map_add,starRingEnd_self_apply,add_comm]) hx hy hz ha hb hc he) ne

variable {k : ℕ}
theorem polygon_sliced [DecidableEq ℂ] (hk : 0< k) (h3 : 3∣(2*k+1))
    {i j l u v w : Fin (2*k+1)} (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (rij : ref k i u ≠ ref k j v) (ril : ref k i u ≠ ref k l w) (rjl : ref k j v ≠ ref k l w)
    (he : let n := 2*k+1
          det (line (vertex n i) (edgeMidpoint n u))
              (line (vertex n j) (edgeMidpoint n v))
              (line (vertex n l) (edgeMidpoint n w))=0)
    (ne : ¬∀ s : ℂ, Even ((sixRoots k i j l u v w).count s)) :
    Orders (sixRoots k i j l u v w) (2*k+1) := by
  have ho : Odd (2*k+1) := ⟨k,rfl⟩
  have h : 2*k+1≠0 := by omega
  simp only [midpoint_formula] at he
  exact line_sliced ho h3 (tau_prim k) (tau_unit k) (tau_distinct hk)
    (vertex_unit h i) (vertex_unit h j) (vertex_unit h l)
    (dir_unit k u) (dir_unit k v) (dir_unit k w)
    (vertex_sep hij) (vertex_sep hjl) (vertex_sep hil.symm)
    (dir_sep huv) (dir_sep hvw) (dir_sep huw.symm) rij rjl ril.symm he ne

end Young320

-- MODULE: WidePolygon
namespace Young320
open scoped ComplexConjugate
open Slice Reflected
namespace Wide

theorem mode_bound_raw {n : ℕ} (ho : Odd n) (h3 : 3∣n)
    {t T x y z a b c s r : ℂ}
    (ht : t^n=1) (hT : T^n=1) (htt : t*T=1) (hne : t≠T)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hxa : x≠a) (hyb : y≠b) (hzc : z≠c) (he : raw (t+T) x y z a b c=0)
    (hs : s^n=1) (hr : r^3=1) (hr1 : r≠1)
    (hm : modes [L x a b c,L y b c a,L z c a b,R x a b c,R y b c a,R z c a b] s r) :
    s^315=1 := by
  obtain ⟨l⟩ := choose_lift ho
  have hn : n≠0 := by obtain ⟨_,e⟩ := ho; omega
  have nz {x : ℂ} (h : x^n=1) : x≠0 := by
    intro e;rw [e,zero_pow hn] at h;exact zero_ne_one h
  have h2 := Transport.nth_pow ht 2
  have h2' := Transport.nth_pow hT 2
  have hq : t^2≠T^2 := mt (odd_square_eq ho ht hT) hne
  have hd : t^2+T^2≠0 := by
    intro e
    exact hq (odd_square_eq ho h2 h2' (by rw [eq_neg_of_add_eq_zero_left e,neg_sq]))
  have lunit {x a b c : ℂ} (h : x^n=1) (u : a^n=1) (v : b^n=1) (w : c^n=1) :
      L x a b c ^ n=1 := by rw [L,mul_pow,div_pow,div_pow,h,u,v,w,div_one,one_mul]
  refine mode_bound_lift l hn h3 hs hr hr1 h2 h2' (by rw [←mul_pow,htt,one_pow]) hq
    (lunit hx ha hb hc) (lunit hy hb hc ha) (lunit hz hc ha hb)
    (lunit ha hx hb hc) (lunit hb hy hc ha) (lunit hc hz ha hb)
    hm (diag_ne ho hx ha hb hc hxa) (diag_ne ho hy hb hc ha hyb) (diag_ne ho hz hc ha hb hzc) ?_
  exact six_eqn hd (nz hx) (nz hy) (nz hz) (nz ha) (nz hb) (nz hc)
    (shifted_raw l ht hT hx hy hz ha hb hc he)

end Wide
variable {k : ℕ}
theorem polygon_order315 [DecidableEq ℂ] (hk : 0< k) (h3 : 3∣(2*k+1))
    {i j l u v w : Fin (2*k+1)} (gi : Legal i u) (gj : Legal j v) (gl : Legal l w)
    (hij : i≠j) (hil : i≠l) (hjl : j≠l) (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (he : let n := 2*k+1
          det (line (vertex n i) (edgeMidpoint n u))
              (line (vertex n j) (edgeMidpoint n v))
              (line (vertex n l) (edgeMidpoint n w))=0)
    (rij : ref k i u≠ref k j v) (ril : ref k i u≠ref k l w) (rjl : ref k j v≠ref k l w)
    (ne : ¬∀ s : ℂ, Even ((sixRoots k i j l u v w).count s)) :
    ∀ q ∈ sixRoots k i j l u v w, q^315=1 := by
  rcases polygon_sliced hk h3 hij hil hjl huv huw hvw rij ril rjl he ne with
    h|⟨s,r,hs,hr,hr1,hat,hm⟩
  · exact h
  exfalso
  have hn : 2*k+1≠0 := by omega
  have hT : (conj (tau k))^(2*k+1)=1 := by rw [←map_pow,tau_unit,map_one]
  simp only [midpoint_formula] at he
  refine hat (Wide.mode_bound_raw ⟨k,rfl⟩ h3 (tau_unit k) hT ((mul_comm ..).trans (tau_conj k))
    (tau_distinct hk) (vertex_unit hn i) (vertex_unit hn j) (vertex_unit hn l)
    (dir_unit k u) (dir_unit k v) (dir_unit k w) gi.good.1 gj.good.1 gl.good.1 ?_ hs hr hr1 hm)
  exact raw_of_line hn (by rw [map_add,starRingEnd_self_apply,add_comm])
    (vertex_unit hn i) (vertex_unit hn j) (vertex_unit hn l)
    (dir_unit k u) (dir_unit k v) (dir_unit k w) he

def Order315Remaining : Prop := ∀ [DecidableEq ℂ] {k : ℕ} (_hk : 0< k) (_h3 : 3∣(2*k+1)) {i j l u v w : Fin (2*k+1)}
    (_gi : Legal i u) (_gj : Legal j v) (_gl : Legal l w)
    (_hij : i≠j) (_hil : i≠l) (_hjl : j≠l)
    (_huv : u≠v) (_huw : u≠w) (_hvw : v≠w)
    (_he : let n := 2*k+1
          det (line (vertex n i) (edgeMidpoint n u))
              (line (vertex n j) (edgeMidpoint n v))
              (line (vertex n l) (edgeMidpoint n w))=0),
    ref k i u≠ref k j v → ref k i u≠ref k l w → ref k j v≠ref k l w →
    (¬∀ s : ℂ, Even ((sixRoots k i j l u v w).count s)) →
    (∀ q ∈ sixRoots k i j l u v w, q^315=1) → False

theorem residual_of_order315 (h : Order315Remaining) : Residual := by
  intro inst k hk h3 i j l u v w gi gj gl hij hil hjl huv huw hvw he rij ril rjl ne
  exact h hk h3 gi gj gl hij hil hjl huv huw hvw he rij ril rjl ne
    (polygon_order315 hk h3 gi gj gl hij hil hjl huv huw hvw he rij ril rjl ne)
end Young320

-- MODULE: FixedAssemble
namespace Young320.Fixed
open scoped ComplexConjugate
open Slice Reflected Wide

theorem label_dvd {n j i : ℕ} [NeZero n] {s : ℂ} (hs : IsPrimitiveRoot s 315)
    (h : IsPrimitiveRoot (s^j) n) (hi : i<315) (hp : (s^i)^n=1) : Nat.gcd j 315∣i := by
  obtain ⟨k,_,hk⟩ := h.eq_pow_of_pow_eq_one hp
  have e : s^((j*k)%315)=s^(j*k) := by
    simpa only [hs.eq_orderOf.symm] using pow_mod_orderOf s (j*k)
  rw [←pow_mul] at hk
  have hki := hs.pow_inj (Nat.mod_lt _ (by decide)) hi (e.trans hk)
  rw [←hki]
  exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)

theorem label_ne {s t : ℂ} {j a x : ℕ} (hs : IsPrimitiveRoot s 315) (hj : s^j=t)
    (h : s^a≠t*s^x) : a≠(j+x)%315 := by
  intro he
  apply h
  have hmod : s^((j+x)%315)=s^(j+x) := by
    simpa only [hs.eq_orderOf.symm] using pow_mod_orderOf s (j+x)
  rw [he,hmod,pow_add,hj]

theorem lr_ne {n : ℕ} (ho : Odd n) {t x a b c : ℂ} (ht : t^n=1)
    (hx : x^n=1) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1) (h : x≠t*a) :
    L x a b c ≠ t^2 * R x a b c := by
  have hn : n≠0 := by obtain ⟨k,e⟩ := ho;omega
  have nz {r : ℂ} (hr : r^n=1) : r≠0 := by
    intro e; rw [e,zero_pow hn] at hr;exact zero_ne_one hr
  intro he
  rw [L,R,←mul_assoc,←mul_div_assoc (t^2) a x] at he
  have hd := mul_right_cancel₀ (div_ne_zero (nz hb) (nz hc)) he
  apply h
  apply odd_square_eq ho hx (by rw [mul_pow,ht,ha,one_mul])
  rw [mul_pow,pow_two x,pow_two a,←mul_assoc]
  exact (div_eq_div_iff (nz ha) (nz hx)).mp hd

theorem lr_both {n : ℕ} (ho : Odd n) {t T x a b c : ℂ} (ht : t^n=1) (htt : t*T=1)
    (hx : x^n=1) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1) (h : Good t T x a) :
    L x a b c ≠ t^2 * R x a b c ∧ R x a b c ≠ t^2 * L x a b c := by
  refine ⟨lr_ne ho ht hx ha hb hc h.one,lr_ne ho ht ha hx hb hc ?_⟩
  intro he
  apply h.two
  rw [he,←mul_assoc,mul_comm T t,htt,one_mul]

theorem labels_contra {n : ℕ} (ho : Odd n) (h3 : 3∣n)
    {t s : ℂ} (ht : IsPrimitiveRoot t n) (hs : IsPrimitiveRoot s 315)
    {l : List ℕ} (hl : l∈canon) {a b c x y z : ℕ} (hp : [a,b,c,x,y,z].Perm l)
    (hu : ∀ i ∈ [a,b,c,x,y,z], (s^i)^n=1)
    (hx : a≠x) (hy : b≠y) (hz : c≠z)
    (hax : s^a≠t*s^x ∧ s^x≠t*s^a)
    (hby : s^b≠t*s^y ∧ s^y≠t*s^b)
    (hcz : s^c≠t*s^z ∧ s^z≠t*s^c)
    (he : F s a b c x y z (t+t⁻¹)=0) : False := by
  let _ : Fact (Nat.Prime 631) := ⟨by decide +kernel⟩
  let _ : NeZero n := ⟨by obtain ⟨k,e⟩ := ho;omega⟩
  obtain ⟨u,hU,k,hk⟩ := exists_nonzero hl hp hx hy hz
  have H {i : ℕ} : (s^i)^315=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hs.pow_eq_one,one_pow]
  have ht' := tau315 ho h3 ht (hu a (by simp)) (hu b (by simp)) (hu c (by simp))
    (hu x (by simp)) (hu y (by simp)) (hu z (by simp)) H H H H H H he
    ⟨s^k+(s^k)⁻¹, transport_ne hs hU a b c x y z k hk⟩
  obtain ⟨j,hj,e⟩ := hs.eq_pow_of_pow_eq_one ht'
  have hjn : j≠0 := by
    intro h
    apply ht.ne_one (by have := Nat.le_of_dvd (show 0< n by obtain ⟨k,e⟩ := ho;omega) h3;omega)
    rw [←e,h,pow_zero]
  have hdiv (i : ℕ) (hi : i∈l) : Nat.gcd j 315 ∣ i :=
    label_dvd hs (by rw [e];exact ht) (canon_bound l hl i hi) (hu i (hp.mem_iff.mpr hi))
  obtain ⟨v,hv,hv'⟩ := orient_nonzero hl hp hx hy hz hj hjn hdiv
    ⟨label_ne hs e hax.1,label_ne hs e hax.2⟩
    ⟨label_ne hs e hby.1,label_ne hs e hby.2⟩
    ⟨label_ne hs e hcz.1,label_ne hs e hcz.2⟩
  exact transport_ne hs hv a b c x y z j hv' (by rw [e];exact he)

theorem raw_contra (H : Canonical) [DecidableEq ℂ] {n : ℕ} (ho : Odd n) (h3 : 3∣n)
    {t T x y z a b c : ℂ} (htp : IsPrimitiveRoot t n)
    (ht : t^n=1) (hT : T^n=1) (htt : t*T=1) (hne : t≠T)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (hxa : Good t T x a) (hyb : Good t T y b) (hzc : Good t T z c)
    (hxy : x≠y) (hyz : y≠z) (hzx : z≠x)
    (hab : a≠b) (hbc : b≠c) (hca : c≠a)
    (hrxy : a^2/x≠b^2/y) (hryz : b^2/y≠c^2/z) (hrzx : c^2/z≠a^2/x)
    (he : raw (t+T) x y z a b c=0)
    (ne : ¬∀ u : ℂ, Even ([L x a b c,L y b c a,L z c a b,R x a b c,R y b c a,R z c a b].count u))
    (hall : ∀ u∈[L x a b c,L y b c a,L z c a b,R x a b c,R y b c a,R z c a b], u^315=1) :
    False := by
  have d₁ := diag_ne ho hx ha hb hc hxa.axis
  have d₂ := diag_ne ho hy hb hc ha hyb.axis
  have d₃ := diag_ne ho hz hc ha hb hzc.axis
  have hex : ∃ u∈[L x a b c,L y b c a,L z c a b,R x a b c,R y b c a,R z c a b], u≠1 := by
    by_cases hu : L x a b c=1
    · exact ⟨R x a b c,by simp,fun e => d₁ (hu.trans e.symm)⟩
    · exact ⟨_,List.mem_cons_self,hu⟩
  obtain ⟨s,hs,l,hl,m,hp,hm⟩ := H _ rfl hall hex ne
    (fun {_} hs {_} hl => trace_law ho ht hT hne hx hy hz ha hb hc hxy hyz hzx hab hbc hca hrxy hryz hrzx he hs hl)
  obtain ⟨u,m,rfl,eu,hm⟩ := List.map_eq_cons_iff.mp hm
  obtain ⟨v,m,rfl,ev,hm⟩ := List.map_eq_cons_iff.mp hm
  obtain ⟨w,m,rfl,ew,hm⟩ := List.map_eq_cons_iff.mp hm
  obtain ⟨p,m,rfl,ep,hm⟩ := List.map_eq_cons_iff.mp hm
  obtain ⟨q,m,rfl,eq,hm⟩ := List.map_eq_cons_iff.mp hm
  obtain ⟨r,rfl,er⟩ := List.map_eq_singleton_iff.mp hm
  have hn : n≠0 := by obtain ⟨_,e⟩ := ho; omega
  have nz {x : ℂ} (h : x^n=1) : x≠0 := by
    intro e;rw [e,zero_pow hn] at h;exact zero_ne_one h
  have lunit {x a b c : ℂ} (h : x^n=1) (u : a^n=1) (v : b^n=1) (w : c^n=1) :
      L x a b c ^ n=1 := by rw [L,mul_pow,div_pow,div_pow,h,u,v,w,div_one,one_mul]
  refine labels_contra ho h3 (htp.pow_of_coprime 2 (Nat.coprime_two_left.mpr ho)) hs hl hp
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [eu];exact lunit hx ha hb hc
    · rw [ev];exact lunit hy hb hc ha
    · rw [ew];exact lunit hz hc ha hb
    · rw [ep];exact lunit ha hx hb hc
    · rw [eq];exact lunit hb hy hc ha
    · rw [er];exact lunit hc hz ha hb
  · exact fun e => d₁ (eu.symm.trans ((congrArg (fun i : ℕ => s^i) e).trans ep))
  · exact fun e => d₂ (ev.symm.trans ((congrArg (fun i : ℕ => s^i) e).trans eq))
  · exact fun e => d₃ (ew.symm.trans ((congrArg (fun i : ℕ => s^i) e).trans er))
  · rw [eu,ep];exact lr_both ho ht htt hx ha hb hc hxa
  · rw [ev,eq];exact lr_both ho ht htt hy hb hc ha hyb
  · rw [ew,er];exact lr_both ho ht htt hz hc ha hb hzc
  · rw [F,eu,ev,ew,ep,eq,er,←inv_pow,unit_inv htt]
    obtain ⟨φ⟩ := choose_lift ho
    have hq : t^2≠T^2 := mt (odd_square_eq ho ht hT) hne
    have hd : t^2+T^2≠0 := by
      intro e
      exact hq (odd_square_eq ho (Transport.nth_pow ht 2) (Transport.nth_pow hT 2)
        (by rw [eq_neg_of_add_eq_zero_left e,neg_sq]))
    exact six_eqn hd (nz hx) (nz hy) (nz hz) (nz ha) (nz hb) (nz hc)
      (shifted_raw φ ht hT hx hy hz ha hb hc he)

theorem assemble (hc : Canonical) : Young320.Order315Remaining := by
  intro inst k hk h3 i j l u v w gi gj gl hij hil hjl huv huw hvw he rij ril rjl ne hall
  have hn : 2*k+1≠0 := by omega
  have hT : (conj (tau k))^(2*k+1)=1 := by rw [←map_pow,tau_unit,map_one]
  simp only [midpoint_formula] at he
  refine raw_contra hc ⟨k,rfl⟩ h3 (tau_prim k) (tau_unit k) hT ((mul_comm ..).trans (tau_conj k))
    (tau_distinct hk) (vertex_unit hn i) (vertex_unit hn j) (vertex_unit hn l)
    (dir_unit k u) (dir_unit k v) (dir_unit k w) gi.good gj.good gl.good
    (vertex_sep hij) (vertex_sep hjl) (vertex_sep hil.symm)
    (dir_sep huv) (dir_sep hvw) (dir_sep huw.symm) rij rjl ril.symm ?_ ne hall
  exact raw_of_line hn (by rw [map_add,starRingEnd_self_apply,add_comm])
    (vertex_unit hn i) (vertex_unit hn j) (vertex_unit hn l)
    (dir_unit k u) (dir_unit k v) (dir_unit k w) he

end Young320.Fixed

-- MODULE: CanonSeed
namespace Young320.Fixed

/-- Normalize a label by a unit, without enumerating units. -/
theorem normalize_seed {s : ℂ} (hs : IsPrimitiveRoot s 315) (x : ℕ) :
    ∃ u : ℂ, IsPrimitiveRoot u 315 ∧ u^(Nat.gcd x 315) = s^x := by
  let g := Nat.gcd x 315
  have hg : 0< g := Nat.gcd_pos_of_pos_right x (by decide)
  have hg' : g≤315 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
  have hm : 0<315/g := Nat.div_pos hg' hg
  have hc : Nat.Coprime (315/g) (x/g) := (Nat.coprime_div_gcd_div_gcd hg).symm
  have sm : Slice.Small 315 (315/g) 1 := by
    intro p hp _ h₁
    have := hp.two_le
    omega
  obtain ⟨b,hb⟩ := Slice.step (by decide) hm sm hc
  let k := x/g+315/g*b
  have hk : Nat.Coprime 315 k := by simpa only [Nat.mul_zero,add_zero,k] using hb 0 (by decide)
  have hk' : k*g = x+315*b := by
    unfold k
    rw [add_mul,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
        mul_right_comm (315/g) b g,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  refine ⟨s^k,hs.pow_of_coprime k hk.symm,?_⟩
  change (s^k)^g=s^x
  rw [←pow_mul,hk',pow_add,pow_mul,hs.pow_eq_one,one_pow,mul_one]

/-- The eleven possible nonzero seed divisors. -/
theorem seed_values {d : ℕ} (hd : 0< d) (h : d<315) (hg : d∣315) :
    d∈[1,3,5,7,9,15,21,35,45,63,105] := by
  have all : ∀ i : Fin 315, 0 < i.val → i.val∣315 →
      i.val∈[1,3,5,7,9,15,21,35,45,63,105] := by decide +kernel
  exact all ⟨d,h⟩ hd hg

/-- Pick a primitive generator minimizing the first available nonzero
    exponent over all possible primitive generators. -/
theorem seed {w : List ℂ} (h : ∀ x∈w,x^315=1) (hn : ∃ x∈w,x≠1) :
    ∃ (s : ℂ) (d : ℕ) (l : List ℕ), IsPrimitiveRoot s 315 ∧
      (d∈[1,3,5,7,9,15,21,35,45,63,105]) ∧ d∈l ∧
      (∀ x∈l, x<315 ∧ d≤ Nat.gcd x 315) ∧ l.map (fun a => s^a)=w := by
  classical
  let P := fun i : ℕ => 0 < i ∧ i<315 ∧ ∃ s : ℂ, IsPrimitiveRoot s 315 ∧ s^i∈w
  have hex : ∃ i, P i := by
    obtain ⟨x,hx,hx'⟩ := hn
    have hr := Complex.isPrimitiveRoot_exp 315 (by decide)
    obtain ⟨i,hi,hx''⟩ := hr.eq_pow_of_pow_eq_one (h x hx)
    refine ⟨i,?_,hi,_,hr,by rw [hx'']; exact hx⟩
    by_contra! h₀
    rw [show i=0 by omega,pow_zero] at hx''
    exact hx' hx''.symm
  let d := Nat.find hex
  have hd : P d := Nat.find_spec hex
  obtain ⟨hd₀,hd₁,s,hs,hds⟩ := hd
  have bound (x : ℕ) (hx : x<315) (hw : s^x∈w) : d ≤ Nat.gcd x 315 := by
    by_cases hz : x=0
    · rw [hz,Nat.gcd_zero_left];omega
    obtain ⟨u,hu,he⟩ := normalize_seed hs x
    apply Nat.find_min' hex
    exact ⟨Nat.gcd_pos_of_pos_right _ (by decide),
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.gcd_dvd_left x 315)).trans_lt hx,
      u,hu,he.symm ▸ hw⟩
  have hgd : d=Nat.gcd d 315 := le_antisymm (bound d hd₁ hds)
    (Nat.le_of_dvd hd₀ (Nat.gcd_dvd_left _ _))
  have hdiv : d∣315 := hgd.symm ▸ (Nat.gcd_dvd_right d 315)
  let j (x : ℂ) : ℕ :=
    if e : x^315=1 then Classical.choose (hs.eq_pow_of_pow_eq_one e) else 0
  have hj (x : ℂ) (hx : x∈w) : j x<315 ∧ s^(j x)=x := by
    unfold j
    rw [dif_pos (h x hx)]
    exact Classical.choose_spec (hs.eq_pow_of_pow_eq_one (h x hx))
  refine ⟨s,d,w.map j,hs,seed_values hd₀ hd₁ hdiv,?_,?_,?_⟩
  · exact List.mem_map.mpr ⟨s^d,hds,hs.pow_inj (hj _ hds).1 hd₁ (hj _ hds).2⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact ⟨(hj x hx).1,bound _ (hj x hx).1 (by rw [(hj x hx).2];exact hx)⟩
  · rw [List.map_map]
    conv => rhs; rw [←List.map_id (l:=w)]
    exact List.map_congr_left (fun x hx => (hj x hx).2)

end Young320.Fixed

-- MODULE: FixedPack
namespace Young320.Fixed

def rounds : List (List Nat) := [[0,3,3,6,99,204],[0,3,207,213,261,261],[0,3,108,153,153,213],[0,15,45,45,90,120],[0,15,15,30,75,180],[0,15,120,135,135,225],[0,21,21,42,63,168],[0,21,189,231,252,252],[0,21,126,126,126,231],[0,21,21,126,210,252],[21,21,21,63,84,105],[21,21,42,147,189,210],[21,63,105,105,105,231],[21,63,84,126,126,210],[15,15,90,105,135,270],[45,90,105,105,105,180],[0,21,84,105,147,273],[3,9,96,108,201,213],[15,30,45,105,195,240],[15,30,90,120,135,240],[21,45,63,90,180,231],[21,42,63,126,147,231],[0,1,1,2,103,208],[0,1,106,156,156,211],[0,5,5,10,95,200],[0,5,110,150,150,215],[0,7,7,14,91,196],[0,7,112,147,147,217],[0,35,35,35,70,140],[0,35,105,105,140,245],[1,3,102,106,207,211],[5,15,90,110,195,215],[7,21,84,112,189,217],[7,63,105,112,126,217]]

def bit (i : Nat) := Nat.shiftLeft 1 i
def neg (x : Nat) := Nat.mod (Nat.sub 315 x) 315
def blockBits : Nat := 0x1000000000008000200000000009000000000040001000000000008000000000000000000000000200000000001000040000000001200000000008000200000000001
def pulse (x : Nat) := Nat.land (Nat.shiftRight (Nat.shiftLeft blockBits x) 315) 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def key (x : Nat) := Nat.xor (pulse x) (pulse (Nat.sub 315 x))

def offsets : List Nat := [0,45,63,108,105,150,168,213]
def candidates (b : Nat) := offsets.flatMap fun i =>
  let x := Nat.mod (Nat.sub (Nat.add b 315) i) 315
  [x,neg x]
def picks (k : Nat) := if Nat.beq k 0 then List.range 315 else candidates (Nat.log2 k)

def hint (k : Nat) : Nat × Nat × Nat :=
  if decide (k<18177780) then
    (if decide (k<14113764) then
    (if decide (k<5084289) then
    (if decide (k<2597097) then
    (if decide (k<2581761) then
    (if decide (k<2581125) then
    ((1,1,10)) else
    ((19,199,24))) else
    (if decide (k<2586249) then
    ((13,97,26)) else
    ((68,227,0)))) else
    (if decide (k<2750517) then
    (if decide (k<2642625) then
    ((103,52,22)) else
    ((1,1,3))) else
    (if decide (k<3215625) then
    ((8,197,6)) else
    ((1,1,28))))) else
    (if decide (k<9460233) then
    (if decide (k<8286537) then
    (if decide (k<6287625) then
    ((1,1,6)) else
    ((1,1,4))) else
    (if decide (k<8858625) then
    ((1,1,26)) else
    ((1,1,24)))) else
    (if decide (k<10125000) then
    (if decide (k<10091649) then
    ((1,1,0)) else
    ((1,1,22))) else
    (if decide (k<12312000) then
    ((1,1,15)) else
    ((16,256,18)))))) else
    (if decide (k<17836686) then
    (if decide (k<16836498) then
    (if decide (k<16058574) then
    (if decide (k<15031632) then
    ((1,1,13)) else
    ((1,1,33))) else
    (if decide (k<16464000) then
    ((1,1,12)) else
    ((2,158,28)))) else
    (if decide (k<17653524) then
    (if decide (k<17131500) then
    ((2,158,6)) else
    ((2,158,4))) else
    (if decide (k<17807250) then
    ((2,158,26)) else
    ((2,158,24))))) else
    (if decide (k<18019500) then
    (if decide (k<17970336) then
    (if decide (k<17921250) then
    ((1,1,21)) else
    ((2,158,19))) else
    (if decide (k<17976630) then
    ((2,158,0)) else
    ((1,1,27)))) else
    (if decide (k<18086490) then
    (if decide (k<18042750) then
    ((1,1,25)) else
    ((1,1,5))) else
    (if decide (k<18142818) then
    ((1,1,2)) else
    ((2,158,22))))))) else
    (if decide (k<37897875) then
    (if decide (k<19808250) then
    (if decide (k<18976818) then
    (if decide (k<18771750) then
    (if decide (k<18336780) then
    ((1,1,23)) else
    ((1,1,8))) else
    (if decide (k<18948006) then
    ((1,1,19)) else
    ((4,79,10)))) else
    (if decide (k<19281402) then
    (if decide (k<19237824) then
    ((1,1,32)) else
    ((1,1,20))) else
    (if decide (k<19416750) then
    ((1,1,11)) else
    ((1,1,31))))) else
    (if decide (k<24036750) then
    (if decide (k<20515926) then
    (if decide (k<19929402) then
    ((1,1,29)) else
    ((1,1,17))) else
    (if decide (k<22518000) then
    ((1,1,30)) else
    ((1,1,18)))) else
    (if decide (k<27282906) then
    (if decide (k<25282530) then
    ((1,1,14)) else
    ((1,1,16))) else
    (if decide (k<34435125) then
    ((1,1,9)) else
    ((2,158,15)))))) else
    (if decide (k<51092937) then
    (if decide (k<44425017) then
    (if decide (k<39368511) then
    (if decide (k<38979549) then
    ((2,158,18)) else
    ((2,158,11))) else
    (if decide (k<40368699) then
    ((4,79,13)) else
    ((11,86,12)))) else
    (if decide (k<46119699) then
    (if decide (k<45847539) then
    ((2,158,21)) else
    ((32,128,17))) else
    (if decide (k<49520625) then
    ((26,206,20)) else
    ((4,79,28))))) else
    (if decide (k<53705625) then
    (if decide (k<51971625) then
    (if decide (k<51829875) then
    ((1,1,7)) else
    ((13,97,18))) else
    (if decide (k<53332041) then
    ((26,206,4)) else
    ((73,82,26)))) else
    (if decide (k<54492717) then
    (if decide (k<54092529) then
    ((103,52,24)) else
    ((1,1,1))) else
    (if decide (k<78292494) then
    ((208,262,22)) else
    ((22,43,11)))))))
def fingerprint (l : List Nat) := (l.map fun x => x*x*x).sum
def transform (t x : Nat) := t*x%315

def done (l : List Nat) : Bool :=
  if l.all fun x => Nat.beq (Nat.mod (l.count x) 2) 0 then true
  else
    let w := hint (fingerprint l)
    let L := rounds[w.2.2]?.getD []
    Nat.beq (w.1*w.2.1%315) 1 && Nat.beq (Nat.gcd w.2.1 315) 1 &&
      decide (L∈rounds) && decide ((l.map (transform w.1)).Perm L)

def halt (s k bad : Nat) (l : List Nat) : Bool :=
  let x := neg (Nat.mod s 315)
  if bad.testBit x then true
  else if Nat.beq k (key x) then done (x::l) else true

def mix (x s : Nat) := Nat.xor x (Nat.shiftRight x s)
def stamp (k : Nat) := Nat.land (mix (mix (mix (mix (mix (mix k 150) 86) 49) 22) 13) 8) 65535
def table : Nat := 0x5d2317d67965d9aea6efc7064b60747699b60bc18bd5d9815416dba70e8b41f4ad99cc0b538b42d8775797dc1301b85fbf9198b4c2a37ca385b43510751de5a54c85daed9429b8abb92a166a9ecb649965b59d289170f77004287cb540185c89574fd9b108f5cc21f6a7da3cafc1d25fe251e7d55e11f4fecd9289129b3e7370c7679e0cb478acc13b9b463b14f065a26d6509dafa3d80bf3b1d6b0ad88cb6556f0d5fc97f7b9e820d3e026008ce979aec37b9ee431d9e5a30846711cd2f9bd8b7732e877d3e6a641cc5de8c4f1ae73572ebba1658cca7e9c56bcc8bba3865e7c305026ec6eeecc4e905ca4c98bab765adc33a03c4c551eb4fe6e9d5e8a74cc8d75209c44038a9a947be050bcf2d7cc788c02927ce1dd212833015eba21200c7a3fe16c5061618623ae2f0d622a4a7cdbed885107670d2c93a863a86d2c976708510bed8a7cd22a4f0d63ae21862061616c5a3fe00c7a21215eb8330d212ce1d292788c07cc7cf2d050b47bea9a9403809c4d7524cc8e8a7e9d54fe651ebc4c53a03adc3b76598baca4ce905ecc4c6ee026ec30565e7ba38cc8bc56ba7e958ccba1672ebe7354f1ade8c1cc56a647d3e2e87b7739bd8cd2f671130849e5a431db9eeec37979a08ce02600d3e9e827f7b5fc96f0db655d88c6b0a3b1d80bffa3d09da6d6565a214f0463b3b9bacc1b4789e0cc76773709b3e8912cd92f4fe5e11e7d5e251d25fafc1da3cf6a7cc2108f5d9b1574f5c8940187cb50428f77091709d2865b564999ecb166ab92ab8ab9429daed4c85e5a5751d351085b47ca3c2a398b4bf91b85f130197dc775742d8538bcc0bad9941f40e8bdba75416d9818bd50bc199b674764b60c706a6efd9ae796517d65d2300005d2317d67965d9aea6efc7064b60747699b60bc18bd5d9815416dba70e8b41f4ad99cc0b538b42d8775797dc1301b85fbf9198b4c2a37ca385b43510751de5a54c85daed9429b8abb92a166a9ecb649965b59d289170f77004287cb540185c89574fd9b108f5cc21f6a7da3cafc1d25fe251e7d55e11f4fecd9289129b3e7370c7679e0cb478acc13b9b463b14f065a26d6509dafa3d80bf3b1d6b0ad88cb6556f0d5fc97f7b9e820d3e026008ce979aec37b9ee431d9e5a30846711cd2f9bd8b7732e877d3e6a641cc5de8c4f1ae73572ebba1658cca7e9c56bcc8bba3865e7c305026ec6eeecc4e905ca4c98bab765adc33a03c4c551eb4fe6e9d5e8a74cc8d75209c44038a9a947be050bcf2d7cc788c02927ce1dd212833015eba21200c7a3fe16c5061618623ae2f0d622a4a7cdbed885107670d2c93a863a86d2c976708510bed8a7cd22a4f0d63ae21862061616c5a3fe00c7a21215eb8330d212ce1d292788c07cc7cf2d050b47bea9a9403809c4d7524cc8e8a7e9d54fe651ebc4c53a03adc3b76598baca4ce905ecc4c6ee026ec30565e7ba38cc8bc56ba7e958ccba1672ebe7354f1ade8c1cc56a647d3e2e87b7739bd8cd2f671130849e5a431db9eeec37979a08ce02600d3e9e827f7b5fc96f0db655d88c6b0a3b1d80bffa3d09da6d6565a214f0463b3b9bacc1b4789e0cc76773709b3e8912cd92f4fe5e11e7d5e251d25fafc1da3cf6a7cc2108f5d9b1574f5c8940187cb50428f77091709d2865b564999ecb166ab92ab8ab9429daed4c85e5a5751d351085b47ca3c2a398b4bf91b85f130197dc775742d8538bcc0bad9941f40e8bdba75416d9818bd50bc199b674764b60c706a6efd9ae796517d65d230000
def ones : Nat := 0x100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
def smear (x n : Nat) := Nat.lor x (Nat.shiftRight x n)
def lanes (s k : Nat) : Nat :=
  let q := Nat.xor table (Nat.shiftRight table (Nat.mul 16 (Nat.mod s 315)))
  let r := Nat.xor q (Nat.mul (stamp k) ones)
  Nat.xor ones (Nat.land ones (smear (smear (smear (smear r 8) 4) 2) 1))

def seek : Nat → Nat → (Nat → Bool) → Bool
  | 0,x,_ => Nat.beq x 0
  | n+1,x,F => if Nat.beq x 0 then true else
      let i := Nat.log2 x
      F (Nat.div i 16) && seek n (Nat.xor x (bit i)) F

def pairs (s k bad : Nat) (l : List Nat) :=
  if Nat.beq (Nat.mod s 315) 0 then true
  else seek 20 (lanes s k) fun x =>
      if bad.testBit x then true
      else halt (Nat.add s x) (Nat.xor k (key x))
        (Nat.lor bad (bit (neg x))) (x::l)

def go : Nat → Nat → Nat → Nat → List Nat → Bool
  | 0,s,k,bad,l => pairs s k bad l
  | m+1,s,k,bad,l =>
    (picks k).all fun x =>
      if bad.testBit x then true
      else go m (Nat.add s x) (Nat.xor k (key x))
        (Nat.lor bad (bit (neg x))) (x::l)

def forbid (d : Nat) := (List.range 315).foldr (fun x r =>
  if decide (Nat.gcd x 315 < d) then Nat.lor r (bit x) else r) 0
def start (d : Nat) := go 3 d (key d) (Nat.lor (forbid d) (bit (neg d))) [d]

def try2 (d x : Nat) : Bool :=
  if x=d then true else if ((forbid d) ||| bit (neg d)).testBit x then true
  else go 2 (d+x) (key d ^^^ key x) (forbid d ||| bit (neg d) ||| bit (neg x)) [x,d]

def dup3 (d x : Nat) : Bool :=
  let bad := forbid d ||| bit (neg d)
  if bad.testBit x then true
  else go 1 (d+d+x) (key x) (bad ||| bit (neg x)) [x,d,d]

def strips (n w : Nat) : List (List Nat) := (List.range ((n+w-1)/w)).map fun i =>
  ((List.range n).drop (i*w)).take w
def chunks : List (List Nat) := strips 315 45
theorem chunks_ok : chunks.flatten=List.range 315 := by decide +kernel
theorem dedup {d : Nat} (h : (picks (key d)).all (try2 d)=true)
    (g : chunks.all (fun l => l.all (dup3 d))=true) : start d=true := by
  unfold start
  rw [go,List.all_eq_true]
  intro x hx
  by_cases q : x=d
  · subst x
    split
    · rfl
    · change go 2 (d+d) (key d ^^^ key d) (forbid d ||| bit (neg d) ||| bit (neg d)) [d,d]=true
      rw [Nat.xor_self,Nat.or_assoc,Nat.or_self,go,show picks 0=List.range 315 from rfl,←chunks_ok]
      rw [List.all_eq_true]
      intro a ha
      obtain ⟨L,hL,ha⟩ := List.mem_flatten.mp ha
      have H := List.all_eq_true.mp (List.all_eq_true.mp g L hL) a ha
      change (if (forbid d ||| bit (neg d)).testBit a then true else go 1 (d+d+a) (0 ^^^ key a) ((forbid d ||| bit (neg d)) ||| bit (neg a)) [a,d,d])=true
      rw [Nat.zero_xor]
      exact H
  · have H := List.all_eq_true.mp h x hx
    rw [try2,if_neg q] at H
    exact H

def part (d i : Nat) := (((picks (key d)).drop (i*4)).take 4).all (try2 d)
def duppart (d i : Nat) := (chunks[i]?.getD []).all (dup3 d)
theorem combine {d : Nat} (h0 : part d 0=true) (h1 : part d 1=true)
    (h2 : part d 2=true) (h3 : part d 3=true) (hl : (picks (key d)).length≤16)
    (g0 : duppart d 0=true) (g1 : duppart d 1=true) (g2 : duppart d 2=true)
    (g3 : duppart d 3=true) (g4 : duppart d 4=true) (g5 : duppart d 5=true)
    (g6 : duppart d 6=true) : start d=true := by
  apply dedup
  · unfold part at *
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp ha
    have claim {j : Nat} (h : (((picks (key d)).drop (j*4)).take 4).all (try2 d)=true)
        (hlo : j*4≤ i) (hhi : i< j*4+4) : try2 d a=true := by
      apply List.all_eq_true.mp h
      refine List.mem_iff_getElem.mpr ⟨i-j*4,by simp; omega,?_⟩
      simp only [List.getElem_take,List.getElem_drop,Nat.add_sub_of_le hlo,e]
    by_cases c : i<4
    · exact claim h0 (by omega) (by omega)
    by_cases c : i<8
    · exact claim h1 (by omega) (by omega)
    by_cases c : i<12
    · exact claim h2 (by omega) (by omega)
    exact claim h3 (by omega) (by omega)
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
    have hlen : chunks.length=7 := by decide
    have hi' : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases hi' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact g0
    · exact g1
    · exact g2
    · exact g3
    · exact g4
    · exact g5
    · exact g6
end Young320.Fixed

-- MODULE: FixedKey
namespace Young320.Fixed
def pulseAt (x i : ℕ) := bit ((x+i)%315)
def block (x : ℕ) :=
  pulseAt x 0 ^^^ pulseAt x 45 ^^^ pulseAt x 63 ^^^ pulseAt x 108 ^^^
  pulseAt x 105 ^^^ pulseAt x 150 ^^^ pulseAt x 168 ^^^ pulseAt x 213
set_option maxHeartbeats 1000000 in
theorem key_table : ∀ a : Fin 315, key a=block a ^^^ block (315-a.val) := by decide +kernel

def sig : List ℕ → ℕ
  | [] => 0
  | x::l => key x ^^^ sig l

theorem key_eq {a : ℕ} (ha : a<315) : key a=block a ^^^ block (315-a) :=
  key_table ⟨a,ha⟩
theorem testbit (i j : ℕ) : (bit i).testBit j=decide (i=j) := by
  change (1 <<< i : ℕ).testBit _=_
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
theorem sig_out {l : List ℕ} (h : ∀ a∈l,a<315) {j : ℕ} (hj : 315≤ j) :
    (sig l).testBit j=false := by
  induction l with
  | nil => simp [sig]
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    have hp (x i : ℕ) : (pulseAt x i).testBit j=false := by
      rw [pulseAt,testbit,decide_eq_false (by omega)]
    simp only [sig,key_eq h.1,block,Nat.testBit_xor,hp,ih h.2,Bool.false_xor]

theorem sig_perm {l m : List ℕ} (h : l.Perm m) : sig l=sig m := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [sig,sig,ih]
  | swap a b l => rw [sig,sig,sig,sig,←Nat.xor_assoc,Nat.xor_comm (key b),Nat.xor_assoc]
  | trans _ _ ih ig => exact ih.trans ig

theorem choices {x b : ℕ} (hx : x<315) (hb : (key x).testBit b=true) :
    x∈candidates b := by
  have exists_at (a : ℕ) (h : (block a).testBit b=true) :
      ∃ j∈offsets,(a+j)%315=b := by
    simp only [block,pulseAt,Nat.testBit_xor,testbit] at h
    by_contra! H
    have h0 : (a+0)%315≠b := H 0 (by decide)
    have h1 : (a+45)%315≠b := H 45 (by decide)
    have h2 : (a+63)%315≠b := H 63 (by decide)
    have h3 : (a+108)%315≠b := H 108 (by decide)
    have h4 : (a+105)%315≠b := H 105 (by decide)
    have h5 : (a+150)%315≠b := H 150 (by decide)
    have h6 : (a+168)%315≠b := H 168 (by decide)
    have h7 : (a+213)%315≠b := H 213 (by decide)
    simp only [decide_eq_false h0,decide_eq_false h1,decide_eq_false h2,decide_eq_false h3,
      decide_eq_false h4,decide_eq_false h5,decide_eq_false h6,decide_eq_false h7,
      Bool.false_xor] at h
    contradiction
  rw [key_eq hx,Nat.testBit_xor] at hb
  have hm : (block x).testBit b=true ∨ (block (315-x)).testBit b=true := by
    revert hb
    cases (block x).testBit b <;> cases (block (315-x)).testBit b <;> decide
  have bound {i : ℕ} (hi : i∈offsets) : i<315 := by
    have h : ∀ j∈offsets,j<315 := by decide
    exact h i hi
  rcases hm with h|h
  · obtain ⟨j,hj,e⟩ := exists_at x h
    have := bound hj
    refine List.mem_flatMap.mpr ⟨j,hj,List.mem_cons.mpr (.inl ?_)⟩
    change x=(b+315-j)%315
    omega
  · obtain ⟨j,hj,e⟩ := exists_at (315-x) h
    have := bound hj
    refine List.mem_flatMap.mpr ⟨j,hj,List.mem_cons.mpr (.inr (List.mem_singleton.mpr ?_))⟩
    change x=(315-(b+315-j)%315)%315
    omega

theorem any_bit {l : List ℕ} {i : ℕ} (h : (sig l).testBit i=true) :
    ∃ a∈l,(key a).testBit i=true := by
  induction l with
  | nil => simp [sig] at h
  | cons a l ih =>
    by_cases e : (key a).testBit i=true
    · exact ⟨a,List.mem_cons_self ..,e⟩
    rw [sig,Nat.testBit_xor,Bool.eq_false_iff.mpr e,Bool.false_xor] at h
    obtain ⟨x,hx,hb⟩ := ih h
    exact ⟨x,List.mem_cons_of_mem _ hx,hb⟩

theorem choose {l : List ℕ} (h : ∀ a∈l,a<315) (hn : l≠[]) :
    ∃ a∈l,a∈picks (sig l) := by
  by_cases e : sig l=0
  · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil l hn
    exact ⟨a,ha,by rw [e]; exact List.mem_range.mpr (h a ha)⟩
  · obtain ⟨a,ha,hb⟩ := any_bit (Nat.testBit_log2 e)
    refine ⟨a,ha,?_⟩
    rw [picks,if_neg (fun t => e (Nat.eq_of_beq_eq_true t))]
    exact choices (h a ha) hb
end Young320.Fixed

-- MODULE: FixedVanish
namespace Young320.Fixed
open Finset
variable {K : Type} [Field K] [CharP K 2]

def atW (t : K) (w : ℕ) : K :=
  ∑ i∈range 315, if w.testBit i then t^i else 0

theorem atW_add (t : K) (u v : ℕ) : atW t (u ^^^ v)=atW t u+atW t v := by
  unfold atW
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  rw [Nat.testBit_xor]
  cases u.testBit i <;> cases v.testBit i <;> simp [←two_mul,h2]

omit [CharP K 2] in
theorem atW_pulse {t : K} (ht : t^315=1) (x i : ℕ) : atW t (pulseAt x i)=t^x*t^i := by
  unfold atW pulseAt
  rw [Finset.sum_eq_single_of_mem ((x+i)%315) (mem_range.mpr (by omega))]
  · rw [testbit,if_pos (by simp),←pow_add]
    have e := congrArg (fun z : ℕ => t^z) (Nat.mod_add_div (x+i) 315)
    rw [pow_add,pow_mul,ht,one_pow,mul_one] at e
    exact e
  · intro j _ hj
    rw [testbit,if_neg (by simp [Ne.symm hj])]

def wipe (t : K) := (1+t^45)*(1+t^63)*(1+t^105)
theorem atW_block {t : K} (ht : t^315=1) (x : ℕ) :
    atW t (block x)=t^x*wipe t := by
  simp only [block,atW_add,atW_pulse ht,wipe]
  ring

theorem atW_key {t : K} (ht : t^315=1) {x : ℕ} (hx : x<315) :
    atW t (key x)=(t^x+(t^x)⁻¹)*wipe t := by
  have e : t^(315-x)=(t^x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_add,Nat.sub_add_cancel hx.le,ht]
  rw [key_eq hx,atW_add,atW_block ht,atW_block ht,e,add_mul]

theorem atW_sig {t : K} (ht : t^315=1) {l : List ℕ} (h : ∀ x∈l,x<315) :
    atW t (sig l)=(l.map (fun x => t^x+(t^x)⁻¹)).sum*wipe t := by
  induction l with
  | nil => simp [sig,atW]
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    rw [sig,atW_add,atW_key ht h.1,ih h.2,List.map_cons,List.sum_cons,←add_mul]

theorem atW_vanish {u : K} (hu : IsPrimitiveRoot u 315) {l : List ℕ}
    (h : ∀ x∈l,x<315) (hw : ∀ j : ℕ, Nat.Coprime 315 j →
      (l.map (fun a => (u^j)^a+((u^j)^a)⁻¹)).sum=0)
    (j : ℕ) (hj : j<315) : atW (u^j) (sig l)=0 := by
  have e := hu.pow_eq_one
  have ht : (u^j)^315=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,e,one_pow]
  rw [atW_sig ht h]
  have p : Nat.Coprime 315 j ∨ (3∣j ∨ 5∣j ∨ 7∣j) := by
    have p' : ∀ j : Fin 315, Nat.Coprime 315 j.val ∨ (3∣j.val ∨ 5∣j.val ∨ 7∣j.val) :=
      by decide +kernel
    exact p' ⟨j,hj⟩
  have h2 : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  rcases p with hp|p
  · rw [hw j hp,zero_mul]
  suffices wipe (u^j)=0 by rw [this,mul_zero]
  unfold wipe
  rcases p with ⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
  · rw [show (u^(3*k))^105=1 by
      rw [←pow_mul,show 3*k*105=315*k by omega,pow_mul,e,one_pow],
      one_add_one_eq_two,h2,mul_zero]
  · rw [show (u^(5*k))^63=1 by
      rw [←pow_mul,show 5*k*63=315*k by omega,pow_mul,e,one_pow],
      one_add_one_eq_two,h2,mul_zero,zero_mul]
  · rw [show (u^(7*k))^45=1 by
      rw [←pow_mul,show 7*k*45=315*k by omega,pow_mul,e,one_pow],
      one_add_one_eq_two,h2,zero_mul,zero_mul]

theorem sig_vanish {u : K} (hu : IsPrimitiveRoot u 315) {l : List ℕ}
    (h : ∀ x∈l,x<315) (hw : ∀ j : ℕ, Nat.Coprime 315 j →
      (l.map (fun a => (u^j)^a+((u^j)^a)⁻¹)).sum=0) : sig l=0 := by
  classical
  let r := (range 315).filter fun i => (sig l).testBit i=true
  let p : ℕ → K := fun i => u^i
  let s := r.image p
  have hr : ∀ i∈r,i<315 := fun _ hi => mem_range.mp (mem_filter.mp hi).1
  have sz : s.card≤315 :=
    card_image_le.trans ((card_filter_le _ _).trans (le_of_eq (card_range _)))
  have H (j : ℕ) (hj : j< s.card) : ∑ z∈s,(1:K)*z^j=0 := by
    rw [show s=r.image p from rfl,sum_image (fun a ha b hb e =>
      hu.pow_inj (hr a ha) (hr b hb) e)]
    simp only [one_mul]
    rw [←atW_vanish hu h hw j (hj.trans_le sz),atW,←sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (u^i)^j=(u^j)^i
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<315
  · by_cases e : (sig l).testBit i=true
    · have f : p i∈s := mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hi,e⟩)
      exact False.elim (one_ne_zero (Newton.isolated s (fun _ => 1) H f))
    · simp [e]
  · simp [sig_out h (le_of_not_gt hi)]
end Young320.Fixed

-- MODULE: FixedLane
namespace Young320.Fixed

def copies : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^16 * copies n + 1

theorem ones_eq : ones=copies 315 := by decide +kernel

theorem copies_bit {m n i j : ℕ} (hm : m<2^16) (hi : i< n) (hj : j<16) :
    (m*copies n).testBit (16*i+j)=m.testBit j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [copies,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm m (2^16),
      Nat.testBit_two_pow_mul_add _ hm]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [if_neg (by omega),show 16*(i+1)+j-16=16*i+j by omega]
      exact ih (by omega)

theorem stamp_lt (x : ℕ) : stamp x<2^16 := by
  exact (Nat.and_le_right ..).trans_lt (by decide : 65535<(2:ℕ)^16)
theorem mix_add (a b s : ℕ) : mix (a ^^^ b) s = mix a s ^^^ mix b s := by
  change (a ^^^ b) ^^^ ((a ^^^ b) >>> s) = (a ^^^ (a >>> s)) ^^^ (b ^^^ (b >>> s))
  rw [Nat.shiftRight_xor_distrib]
  ac_rfl
theorem stamp_add (a b : ℕ) : stamp (a ^^^ b)=stamp a ^^^ stamp b := by
  have h (u v : ℕ) : Nat.land (u ^^^ v) 65535=(Nat.land u 65535 ^^^ Nat.land v 65535) := by
    apply Nat.eq_of_testBit_eq
    intro i
    change ((u ^^^ v) &&& 65535).testBit i = ((u &&& 65535) ^^^ (v &&& 65535)).testBit i
    simp only [Nat.testBit_and,Nat.testBit_xor]
    cases u.testBit i <;> cases v.testBit i <;> cases (65535:ℕ).testBit i <;> decide
  simp only [stamp,mix_add,h]

set_option maxHeartbeats 1500000 in
theorem table_eq : ∀ i : Fin 630, ((table >>> (16*i.val)) &&& 65535) =
    stamp (key (i.val%315)) := by decide +kernel

theorem table_bit {i j : ℕ} (hi : i<630) (hj : j<16) :
    table.testBit (16*i+j)=(stamp (key (i%315))).testBit j := by
  rw [←table_eq ⟨i,hi⟩]
  change _=((table >>> (16*i)) &&& (2^16-1)).testBit j
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,decide_eq_true hj,
    Bool.and_true]

theorem smear_bit {x n i : ℕ} (h : ∀ j<2*n, x.testBit (i+j)=false) :
    ∀ j< n,(smear x n).testBit (i+j)=false := by
  intro j hj
  change (x ||| x >>> n).testBit _=_
  rw [Nat.testBit_or,Nat.testBit_shiftRight,h j (by omega),
      show n+(i+j)=i+(n+j) by omega,h (n+j) (by omega)]
  rfl

theorem key_flip {x y : ℕ} (hx : x<315) (hy : y<315) (h : (x+y)%315=0) :
    key x=key y := by
  by_cases e : x+y=0
  · rw [show x=y by omega]
  have hd : x+y=315 := by omega
  rw [key_eq hx,key_eq hy,show 315-x=y by omega,show 315-y=x by omega,Nat.xor_comm]

theorem lane_ok {s x y : ℕ} (hx : x<315) (hy : y<315) (h : (s+x+y)%315=0) :
    (lanes s (key x ^^^ key y)).testBit (16*x)=true := by
  let k := key x ^^^ key y
  let r := (table ^^^ table >>> (16*(s%315))) ^^^ (stamp k*ones)
  have er : ∀ j<16, r.testBit (16*x+j)=false := by
    intro j hj
    have ho : x+s%315<630 := by omega
    have hq : key ((x+s%315)%315)=key y := key_flip (by omega) hy (by omega)
    unfold r
    rw [Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_shiftRight,table_bit (i:=x) (by omega) hj,
      show 16*(s%315)+(16*x+j)=16*(x+s%315)+j by omega,table_bit ho hj,ones_eq,
      copies_bit (stamp_lt k) hx hj,Nat.mod_eq_of_lt hx,hq]
    rw [show k=key x ^^^ key y from rfl,stamp_add,Nat.testBit_xor,Bool.xor_self]
  have he := smear_bit (n:=1) (smear_bit (n:=2) (smear_bit (n:=4) (smear_bit (n:=8) er))) 0 (by decide)
  rw [Nat.add_zero] at he
  have hu : ones.testBit (16*x)=true := by
    have e := copies_bit (m:=1) (j:=0) (by decide) hx (by decide)
    rw [Nat.one_mul,←ones_eq,Nat.add_zero] at e
    exact e
  change (ones ^^^ (ones &&& (smear (smear (smear (smear r 8) 4) 2) 1))).testBit _=_
  rw [Nat.testBit_xor,Nat.testBit_and,he,hu]
  rfl

theorem seek_ok {n m : ℕ} {f : ℕ → Bool} (h : seek n m f=true) {x : ℕ}
    (hx : m.testBit (16*x)=true) : f x=true := by
  induction n generalizing m with
  | zero =>
    have hm : m=0 := Nat.eq_of_beq_eq_true h
    simp [hm] at hx
  | succ n ih =>
    rw [seek] at h
    split at h
    · rename_i hm
      rw [Nat.eq_of_beq_eq_true hm] at hx
      simp at hx
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : m.log2=16*x
    · change f (m.log2/16)=true at h₁
      rwa [he,Nat.mul_div_cancel_left _ (by decide : 0<16)] at h₁
    apply ih h₂
    change (m ^^^ bit m.log2).testBit _=_
    rw [Nat.testBit_xor,hx,testbit,decide_eq_false he]
    rfl

end Young320.Fixed

-- MODULE: FC1x0
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc1x0 : part 1 0=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC1x1
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc1x1 : part 1 1=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC1x2
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc1x2 : part 1 2=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC1x3
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc1x3 : part 1 3=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC1x4
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc1x4 : duppart 1 0=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC1x5
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc1x5 : duppart 1 1=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC1x6
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc1x6 : duppart 1 2=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC1x7
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc1x7 : duppart 1 3=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC1x8
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc1x8 : duppart 1 4=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC1x9
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc1x9 : duppart 1 5=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC1x10
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc1x10 : duppart 1 6=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC3x0
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc3x0 : part 3 0=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC3x1
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc3x1 : part 3 1=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC3x2
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc3x2 : part 3 2=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC3x3
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc3x3 : part 3 3=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC3x4
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc3x4 : duppart 3 0=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC3x5
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc3x5 : duppart 3 1=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC3x6
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc3x6 : duppart 3 2=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC3x7
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc3x7 : duppart 3 3=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC3x8
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc3x8 : duppart 3 4=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC3x9
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc3x9 : duppart 3 5=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC3x10
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc3x10 : duppart 3 6=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC5x0
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc5x0 : start 5=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC7x0
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc7x0 : start 7=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC9x0
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc9x0 : start 9=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC15x0
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc15x0 : start 15=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC21x0
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc21x0 : part 21 0=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC21x1
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc21x1 : part 21 1=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC21x2
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc21x2 : part 21 2=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC21x3
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc21x3 : part 21 3=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC21x4
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc21x4 : duppart 21 0=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC21x5
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc21x5 : duppart 21 1=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC21x6
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc21x6 : duppart 21 2=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC21x7
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc21x7 : duppart 21 3=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC21x8
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc21x8 : duppart 21 4=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC21x9
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc21x9 : duppart 21 5=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC21x10
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc21x10 : duppart 21 6=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC35x0
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc35x0 : start 35=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC45x0
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc45x0 : start 45=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC63x0
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc63x0 : start 63=true := by decide +kernel
end Young320.Fixed

-- MODULE: FC105x0
namespace Young320.Fixed
set_option maxHeartbeats 4000000 in
theorem fc105x0 : start 105=true := by decide +kernel
end Young320.Fixed

-- MODULE: FixedFinite
namespace Young320.Fixed
theorem at1 : start 1=true := combine fc1x0 fc1x1 fc1x2 fc1x3 (by decide) fc1x4 fc1x5 fc1x6 fc1x7 fc1x8 fc1x9 fc1x10
theorem at3 : start 3=true := combine fc3x0 fc3x1 fc3x2 fc3x3 (by decide) fc3x4 fc3x5 fc3x6 fc3x7 fc3x8 fc3x9 fc3x10
theorem at5 : start 5=true := fc5x0
theorem at7 : start 7=true := fc7x0
theorem at9 : start 9=true := fc9x0
theorem at15 : start 15=true := fc15x0
theorem at21 : start 21=true := combine fc21x0 fc21x1 fc21x2 fc21x3 (by decide) fc21x4 fc21x5 fc21x6 fc21x7 fc21x8 fc21x9 fc21x10
theorem at35 : start 35=true := fc35x0
theorem at45 : start 45=true := fc45x0
theorem at63 : start 63=true := fc63x0
theorem at105 : start 105=true := fc105x0

theorem certified {d : Nat} (hd : d∈[1,3,5,7,9,15,21,35,45,63,105]) : start d=true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact at1
  · exact at3
  · exact at5
  · exact at7
  · exact at9
  · exact at15
  · exact at21
  · exact at35
  · exact at45
  · exact at63
  · exact at105
end Young320.Fixed

-- MODULE: FixedSearch
namespace Young320.Fixed

def Covered (l : List ℕ) :=
  (∀ x:ℕ, Even (l.count x)) ∨
    ∃ t v : ℕ, ∃ L∈rounds, (t*v)%315=1 ∧ Nat.Coprime v 315 ∧ (l.map (transform t)).Perm L

theorem Covered.perm {l m : List ℕ} (h : Covered l) (p : l.Perm m) : Covered m := by
  rcases h with h|⟨t,v,L,hL,e,u,h⟩
  · exact .inl (fun x => (p.count_eq x) ▸ h x)
  · exact .inr ⟨t,v,L,hL,e,u,(p.symm.map _).trans h⟩

theorem done_ok {l : List ℕ} (h : done l=true) : Covered l := by
  unfold done at h
  split at h
  · rename_i e
    left
    intro x
    by_cases hx : x∈l
    · apply Nat.even_iff.mpr
      exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp e x hx)
    · rw [List.count_eq_zero.mpr hx]
      exact ⟨0,rfl⟩
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨he,hg⟩,hm⟩,hp⟩ := h
    exact .inr ⟨_,_,_,hm,Nat.eq_of_beq_eq_true he,Nat.eq_of_beq_eq_true hg,hp⟩

theorem halt_ok {s k bad x : ℕ} {l : List ℕ}
    (h : halt s k bad l=true) (hs : (s+x)%315=0) (hk : k=key x)
    (hx : x<315) (he : bad.testBit x=false) : Covered (x::l) := by
  have h₁ : neg (Nat.mod s 315)=x := by change (315-s%315)%315=x; omega
  unfold halt at h
  dsimp only at h
  rw [h₁,he,hk] at h
  have h₂ : Nat.beq (key x) (key x)=true := Nat.beq_refl _
  rw [h₂] at h
  exact done_ok h

theorem not_marked {x y bad : ℕ} (hx : x<315) (_hy : y<315)
    (hn : (x+y)%315≠0) (he : bad.testBit y=false) :
    (Nat.lor bad (bit (neg x))).testBit y=false := by
  have h : neg x≠y := by change (315-x)%315≠y;omega
  change (bad ||| bit (neg x)).testBit _=_
  rw [Nat.testBit_or,he,testbit,decide_eq_false h]
  rfl

theorem pairs_ok {s k bad x y : ℕ} {l : List ℕ}
    (h : pairs s k bad l=true) (hs : (s+x+y)%315=0) (hk : k=key x ^^^ key y)
    (hx : x<315) (hy : y<315) (hn : (x+y)%315≠0)
    (ex : bad.testBit x=false) (ey : bad.testBit y=false) :
    Covered (x::y::l) := by
  have nz : Nat.beq (Nat.mod s 315) 0≠true := by
    intro e
    have he : s%315=0 := Nat.eq_of_beq_eq_true e
    omega
  rw [pairs,if_neg nz] at h
  have he := seek_ok h (show (lanes s k).testBit (16*x)=true from hk.symm ▸ lane_ok hx hy hs)
  rw [ex] at he
  refine (halt_ok he hs ?_ hy (not_marked hx hy hn ey)).perm (List.Perm.swap ..)
  change k ^^^ key x=key y
  rw [hk,Nat.xor_comm (key x),Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem go_ok {s k bad m : ℕ} {l a : List ℕ}
    (h : go m s k bad a=true) (hl : l.length=m+2) (hs : (s+l.sum)%315=0)
    (hk : k=sig l) (hx : ∀ x∈l,x<315) (hn : l.Pairwise (fun x y => (x+y)%315≠0))
    (he : ∀ x∈l,bad.testBit x=false) : Covered (l++a) := by
  induction m generalizing l s k bad a with
  | zero =>
    rcases l with _|⟨x,_|⟨y,_|⟨z,u⟩⟩⟩
    · simp at hl
    · simp at hl
    case cons.cons.cons => simp at hl
    simp only [sig,Nat.xor_zero] at hk
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero,←Nat.add_assoc] at hs
    simp only [List.forall_mem_cons,List.pairwise_cons] at hx hn he
    exact pairs_ok h hs hk hx.1 hx.2.1 hn.1.1 he.1 he.2.1
  | succ m ih =>
    obtain ⟨x,hxl,hxp⟩ := choose hx (by intro e;rw [e] at hl;simp at hl)
    have p := List.perm_cons_erase hxl
    have hna := hn.perm p (fun {_ _} e => (Nat.add_comm ..) ▸ e)
    have ea : ∀ y∈x::l.erase x,bad.testBit y=false := fun y e => he y (p.mem_iff.mpr e)
    have xa : ∀ y∈x::l.erase x,y<315 := fun y e => hx y (p.mem_iff.mpr e)
    simp only [List.pairwise_cons,List.forall_mem_cons] at hna ea xa
    rw [p.sum_eq,List.sum_cons,←Nat.add_assoc] at hs
    rw [sig_perm p,sig] at hk
    rw [go] at h
    rw [sig_perm p,sig,←hk] at hxp
    have hg := List.all_eq_true.mp h x hxp
    rw [ea.1] at hg
    have hh := p.length_eq
    rw [List.length_cons] at hh
    have H := ih (l:=l.erase x) (s:=s+x) (k:=k ^^^ key x)
      (bad:=bad ||| bit (neg x)) (a:=x::a) hg (by omega) hs
      (by rw [hk,Nat.xor_comm (key x),Nat.xor_assoc,Nat.xor_self,Nat.xor_zero])
      xa.2 hna.2 (fun y hy => not_marked xa.1 (xa.2 _ hy) (hna.1 _ hy) (ea.2 _ hy))
    exact H.perm (List.perm_middle.trans (p.symm.append_right _))

theorem permitted {d x : ℕ} (h : d≤ x.gcd 315) : (forbid d).testBit x=false := by
  unfold forbid
  generalize List.range 315 = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons]
    split
    · rename_i e
      have ha : a ≠ x := by
        intro e'
        subst a
        exact Nat.not_lt_of_ge h (of_decide_eq_true e)
      change (_ ||| bit a).testBit _=_
      rw [Nat.testBit_or,ih,testbit,decide_eq_false ha]
      rfl
    · exact ih

theorem complete {d : ℕ} {l : List ℕ} (hd : d∈[1,3,5,7,9,15,21,35,45,63,105])
    (h : d∈l) (hl : l.length=6) (hs : l.sum%315=0) (hk : sig l=0)
    (hx : ∀ x∈l,x<315 ∧ d≤ x.gcd 315) (hn : l.Pairwise (fun x y => (x+y)%315≠0)) :
    Covered l := by
  have p := List.perm_cons_erase h
  have hna := hn.perm p (fun {_ _} e => (Nat.add_comm ..) ▸ e)
  have xa : ∀ y∈d::l.erase d,y<315 ∧ d≤ y.gcd 315 := fun y e => hx y (p.mem_iff.mpr e)
  simp only [List.pairwise_cons,List.forall_mem_cons] at hna xa
  have hg := certified hd
  unfold start at hg
  rw [p.sum_eq,List.sum_cons] at hs
  rw [sig_perm p,sig] at hk
  have hh := p.length_eq
  rw [List.length_cons] at hh
  have H := go_ok (l:=l.erase d) hg (by omega) hs
    (by simpa only [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero] using
      (congrArg (fun n => key d ^^^ n) hk).symm)
    (fun y hy => (xa.2 y hy).1) hna.2
    (fun y hy => not_marked xa.1.1 (xa.2 y hy).1 (hna.1 y hy) (permitted (xa.2 y hy).2))
  exact H.perm ((List.perm_middle (l₁:=l.erase d) (l₂:=[]) (a:=d)).trans
    (by rw [List.append_nil];exact p.symm))

end Young320.Fixed

-- MODULE: FixedFinal
namespace Young320.Fixed

theorem counts [DecidableEq ℂ] {s : ℂ} (hs : IsPrimitiveRoot s 315)
    {l : List ℕ} (hl : ∀ x∈l,x<315) {a : ℕ} (ha : a<315) :
    (l.map (fun x => s^x)).count (s^a)=l.count a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.forall_mem_cons] at hl
    rw [List.map_cons,List.count_cons,List.count_cons,ih hl.2]
    by_cases he : x=a
    · simp [he]
    · have hn : s^x≠s^a := mt (hs.pow_inj hl.1 ha) he
      simp [he,hn]

theorem canonical : Canonical := by
  intro inst w hw h hs ne root
  obtain ⟨s,d,l,ps,hd,mem,all,mapped⟩ := seed h hs
  obtain ⟨sum,pair,u,hu,hc⟩ := root ps mapped
  have low : ∀ x∈l,x<315 := fun x h => (all x h).1
  have hl : l.length=6 := by rw [←List.length_map (f:=fun j => s^j),mapped,hw]
  have H := complete hd mem hl sum (sig_vanish hu low hc) all pair
  rcases H with even|⟨t,v,L,hL,ht,huv,perm⟩
  · exfalso
    apply ne
    rw [←mapped]
    intro x
    by_cases hx : x∈l.map (fun x => s^x)
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      rw [counts ps low (low a ha)]
      exact even a
    · rw [List.count_eq_zero.mpr hx]
      exact ⟨0,rfl⟩
  · refine ⟨s^v,ps.pow_of_coprime v huv,L,hL,l.map (transform t),perm,?_⟩
    rw [List.map_map,←mapped]
    apply List.map_congr_left
    intro x hx
    change (s^v)^(t*x%315)=s^x
    have e (i : ℕ) : s^(i%315)=s^i := by
      simpa only [ps.eq_orderOf.symm] using pow_mod_orderOf s i
    rw [←pow_mul,Nat.mul_comm, pow_mul,e,←pow_mul,
      show t*x*v=t*v*x by ring,pow_mul,←e,ht,pow_one]
end Young320.Fixed

namespace Young320
open scoped ComplexConjugate
theorem H2 : ∀ k : ℕ, 0 < k → 3 ∣ (2*k+1) →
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
    det (row c) (row e) (row f) = 0 →
    ∃ m : ℕ, 0 < m ∧ n=3*m ∧
      (((e.val.1-c.val.1).val=m ∧ (f.val.1-c.val.1).val=2*m) ∨
        ((f.val.1-c.val.1).val=m ∧ (e.val.1-c.val.1).val=2*m)) ∧
      c.val.1+c.val.2=e.val.1+e.val.2 ∧ c.val.1+c.val.2=f.val.1+f.val.2 :=
    H2_from_residual (residual_of_order315 (Fixed.assemble Fixed.canonical))
end Young320

theorem OMA.solution : OMA.R_oeis_a320422_R1_H2_R1.H2 := by
  exact Young320.H2
