import OMAStatements.S_gegenbauer_turan_shifted_parameter_coefficient_positivity

/-!
# Shifted Gegenbauer Turán coefficient positivity

We prove Ding, Newton and Zeng, Conjecture 11.4 (arXiv 2612.09362).
Set T = 2t, a = T+3 and remove 4^k from M_k. The coefficients of the
normalized difference in u are called rows. Membership in the cone always
means that the result is a polynomial in t with nonnegative coefficients.

For k ≥ 14 the key step is row positivity when 3 ≤ j ≤ k-6. Set h = k-j
and z = i-l along the convolution i+l=j. We write the row as a weighted
sum of costs, with weights satisfying an adjacent balance identity. Thus
adding opposite charges on the two ends of each edge preserves the row.
The corrected costs are tested singly or in disjoint adjacent pairs. All
nonconstant denominators are removed using actual factors of the weights.

The finite checks of integer polynomials (including those with parameters
ranging over all natural numbers) are reduced in the kernel. The two
end ranges in j use different arguments, since row positivity need not
hold there. The last step uses precisely the two bounds on u.
-/

noncomputable section

/- 1. A coefficient test by Kronecker substitution and bounded integer digits. -/
namespace Turan
open Finset

/- A comparison by integer arithmetic. A word has L digits in radix
2^(b+1), with the high bit of each digit reserved for detecting borrows. -/

namespace Packed

def digit (B x k : ℕ) := x / B^k % B

def flags (b L : ℕ) :=
  let B := 2^(b+1)
  2^b * ((B^L - 1) / (B-1))

lemma flags_step (b L : ℕ) : flags b (L+1) = 2^b + 2^(b+1) * flags b L := by
  let B := 2^(b+1)
  have b2 : 1 < B := one_lt_pow₀ (by decide) (by omega)
  have s : B^(L+1) - 1 = B^L-1 + B^L * (B-1) := by
    have e : 1 ≤ B^L := one_le_pow₀ b2.le
    rw [pow_succ,Nat.mul_sub, mul_one]
    have := Nat.mul_le_mul_left (B^L) b2.le
    omega
  have q (i : ℕ) : (B^i-1)/(B-1) * (B-1) = B^i-1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have z : B^(i+1) - 1 = B^i-1 + B^i * (B-1) := by
        have e : 1 ≤ B^i := one_le_pow₀ b2.le
        rw [pow_succ,Nat.mul_sub,mul_one]
        have := Nat.mul_le_mul_left (B^i) b2.le
        omega
      rw [z,Nat.add_mul_div_right _ _ (by omega),add_mul,ih]
  change 2^b*((B^(L+1)-1)/(B-1)) = 2^b + B * (2^b*((B^L-1)/(B-1)))
  have u := q L
  rw [s,Nat.add_mul_div_right _ _ (by omega)]
  have t : (B^L-1)/(B-1)+B^L = 1+B*((B^L-1)/(B-1)) := by
    have h := Nat.mul_le_mul_right ((B^L-1)/(B-1)) b2.le
    rw [one_mul] at h
    have : 1 ≤ B^L := one_le_pow₀ b2.le
    rw [mul_comm,Nat.sub_mul,one_mul] at u
    omega
  rw [t]
  ring

lemma flags_digit (b : ℕ) {k L : ℕ} (h : k < L) :
    digit (2^(b+1)) (flags b L) k = 2^b := by
  have lt : 2^b < (2:ℕ)^(b+1) := pow_lt_pow_right₀ (by decide) (by omega)
  induction k generalizing L with
  | zero =>
    cases L with
    | zero => omega
    | succ L =>
      rw [flags_step,digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  | succ k ih =>
    cases L with
    | zero => omega
    | succ L =>
      rw [flags_step,digit,pow_succ' (2^(b+1):ℕ) k,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt lt,zero_add]
      exact ih (by omega)

lemma bit (b u k : ℕ) :
    (digit (2^(b+1)) u k).testBit b = u.testBit (b+(b+1)*k) := by
  rw [digit,← pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp

lemma clear_bit {b L k x : ℕ} (h : k < L) (z : x &&& flags b L = 0) :
    digit (2^(b+1)) x k < 2^b := by
  have t := congrArg (fun u : ℕ => u.testBit (b+(b+1)*k)) z
  change (x &&& flags b L).testBit _ = Nat.testBit 0 _ at t
  rw [Nat.testBit_and,← bit,← bit,flags_digit b h,Nat.testBit_two_pow_self] at t
  by_contra! w
  have e := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt w
    (Nat.mod_lt _ (show (0:ℕ)<2^(b+1) by positivity))
  simp [e] at t

lemma digit_le {b k x y : ℕ} (u : digit (2^(b+1)) y k < 2^b)
    (v : digit (2^(b+1)) x k < 2^b) :
    digit (2^(b+1)) y k ≤ digit (2^(b+1)) (y+x) k := by
  let B := 2^(b+1)
  have e : B = 2^b * 2 := pow_succ _ _
  change y / B^k % B < 2^b at u
  change x / B^k % B < 2^b at v
  change y / B^k % B ≤ (y+x) / B^k % B
  have z : 0 < B^k := by unfold B; positivity
  rw [Nat.add_div z]
  split
  · rw [Nat.add_mod _ 1, Nat.add_mod (y / B^k),Nat.mod_eq_of_lt (show 1<B by omega),
        Nat.mod_eq_of_lt (show y / B^k % B + x / B^k % B < B by omega),
        Nat.mod_eq_of_lt (show y / B^k % B + x / B^k % B + 1 < B by omega)]
    omega
  · rw [add_zero,Nat.add_mod,Nat.mod_eq_of_lt (show y / B^k % B + x / B^k % B < B by omega)]
    omega

end Packed

namespace Packed

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {c idx : ι → ℕ}

/-- A digit of the encoding. The bound on the sum of coefficients
ensures that all lower powers combined fit below the selected place. -/
lemma lookup {B : ℕ} (hB : 1 < B) (hc : ∑ j ∈ s, c j < B)
    (hi : Set.InjOn idx s) {i : ι} (h : i ∈ s) :
    digit B (∑ j ∈ s, c j * B ^ idx j) (idx i) = c i := by
  let L := (s.erase i).filter (fun j => idx j < idx i)
  let H := (s.erase i).filter (fun j => ¬ idx j < idx i)
  have z : 0 < B := by omega
  have a : (∑ j ∈ L, c j * B ^ idx j) < B ^ idx i := by
    by_cases e : idx i = 0
    · simp [L,e]
    calc
      _ ≤ (∑ j ∈ L, c j)*B^(idx i-1) := by
        rw [sum_mul]
        refine sum_le_sum fun j hj => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right z ?_)
        have := (mem_filter.mp hj).2
        omega
      _ < B * B^(idx i-1) := by
        have sub : L ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
        exact Nat.mul_lt_mul_of_pos_right
          ((sum_le_sum_of_subset sub).trans_lt hc) (by positivity)
      _ = _ := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have b : B^(idx i+1) ∣ ∑ j ∈ H, c j * B ^ idx j := by
    apply dvd_sum
    intro j hj
    obtain ⟨hs,hg⟩ := mem_filter.mp hj
    obtain ⟨ne,hj'⟩ := mem_erase.mp hs
    have r : idx j ≠ idx i := fun he => ne (hi hj' h he)
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  obtain ⟨t,ht⟩ := b
  have u : c i < B := (single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) h).trans_lt hc
  have eq : (∑ j ∈ s, c j * B ^ idx j) =
      (∑ j ∈ L, c j * B ^ idx j) + B ^ idx i * (c i + B*t) := by
    have decomp := sum_filter_add_sum_filter_not (s.erase i)
      (fun j => idx j < idx i) (fun j => c j * B ^ idx j)
    change (∑ j ∈ L, c j * B ^ idx j) + (∑ j ∈ H, c j * B ^ idx j) = _ at decomp
    rw [← sum_erase_add _ _ h,← decomp,ht,pow_succ]
    ring
  rw [eq,digit,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt a,
      zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u]

end Packed

namespace Packed

open MvPolynomial

abbrev V4 := Fin 4 → ℕ
abbrev Exp4 := Fin 4 →₀ ℕ
abbrev Poly4 := MvPolynomial (Fin 4) ℕ

def slots (r : V4) : ℕ := r 0 * (r 1 * (r 2 * r 3))
def index (r : V4) (d : Exp4) : ℕ :=
  d 0 + r 0 * (d 1 + r 1 * (d 2 + r 2 * d 3))
def place (r : V4) : V4 := ![1,r 0,r 0*r 1,r 0*r 1*r 2]

lemma slot_lt {r : V4} {d : Exp4} (h : ∀ i, d i < r i) : index r d < slots r := by
  have join {a b i j : ℕ} (x : a < i) (y : b < j) : a+i*b < i*j := by
    have g := Nat.mul_le_mul_left i (show b+1 ≤ j from y)
    rw [mul_add,mul_one] at g
    omega
  exact join (h 0) (join (h 1) (join (h 2) (h 3)))

lemma pair_eq {a b c d m : ℕ} (ha : a < m) (hc : c < m)
    (e : a+m*b = c+m*d) : a = c ∧ b = d := by
  have v := congrArg (· % m) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] at v
  rw [v] at e
  exact ⟨v,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel e)⟩

lemma distinct {r : V4} {s : Finset Exp4} (h : ∀ d ∈ s, ∀ i, d i < r i) :
    Set.InjOn (index r) s := by
  intro m hm n hn e
  obtain ⟨a,e⟩ := pair_eq (h m hm 0) (h n hn 0) e
  obtain ⟨b,e⟩ := pair_eq (h m hm 1) (h n hn 1) e
  obtain ⟨c,d⟩ := pair_eq (h m hm 2) (h n hn 2) e
  apply Finsupp.ext
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

lemma single_pow (B : ℕ) (r : V4) (d : Exp4) :
    ∏ i, (B ^ place r i) ^ d i = B ^ index r d := by
  rw [Fin.prod_univ_four,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      ← pow_add,← pow_add,← pow_add]
  change B ^ (1*d 0 + r 0*d 1 + r 0*r 1*d 2 + r 0*r 1*r 2*d 3) = _
  unfold index
  congr 1
  ring

lemma full_sum {R : Type} [CommSemiring R] (v : Fin 4 → R) (p : Poly4)
    {s : Finset Exp4} (h : p.support ⊆ s) :
    eval₂Hom (Nat.castRingHom R) v p = ∑ m ∈ s, ((p.coeff m : ℕ) : R) * ∏ i, v i ^ m i := by
  change eval₂ (Nat.castRingHom R) v p = _
  rw [eval₂_eq']
  change (∑ m ∈ p.support, ((p.coeff m : ℕ) : R) * ∏ i, v i ^ m i) = _
  apply sum_subset h
  intro m _ nm
  rw [notMem_support_iff.mp nm,Nat.cast_zero,zero_mul]

lemma packed_value (B : ℕ) (r : V4) (p : Poly4)
    {s : Finset Exp4} (h : p.support ⊆ s) :
    eval (fun i => B ^ place r i) p = ∑ m ∈ s, p.coeff m * B ^ index r m := by
  rw [eval_eq']
  simp only [single_pow]
  apply sum_subset h
  intro m _ nm
  rw [notMem_support_iff.mp nm,zero_mul]

lemma volume (p : Poly4) {s : Finset Exp4} (h : p.support ⊆ s) :
    eval (fun _ => 1) p = ∑ m ∈ s, p.coeff m := by
  simpa only [one_pow,mul_one] using packed_value 1 (fun _ => 1) p h

def fits (r : V4) (p : Poly4) := ∀ i, p.degreeOf i < r i

theorem compare {r : V4} {p q : Poly4} {b : ℕ}
    (hp : fits r p) (hq : fits r q)
    (vp : eval (fun _ => 1) p < 2^b) (vq : eval (fun _ => 1) q < 2^b)
    (ord : eval (fun i => (2^(b+1)) ^ place r i) q ≤
      eval (fun i => (2^(b+1)) ^ place r i) p)
    (test : (eval (fun i => (2^(b+1)) ^ place r i) p -
      eval (fun i => (2^(b+1)) ^ place r i) q) &&& flags b (slots r) = 0)
    (m : Exp4) : q.coeff m ≤ p.coeff m := by
  let s := p.support ∪ q.support
  have ap : p.support ⊆ s := subset_union_left
  have aq : q.support ⊆ s := subset_union_right
  by_cases w : m ∈ s
  · have ok : ∀ d ∈ s, ∀ i, d i < r i := by
      intro d hd i
      rcases mem_union.mp hd with u|u
      · exact (monomial_le_degreeOf i u).trans_lt (hp i)
      · exact (monomial_le_degreeOf i u).trans_lt (hq i)
    have z : 1 < (2:ℕ)^(b+1) := one_lt_pow₀ (by decide) (by omega)
    have v : 2^b < (2:ℕ)^(b+1) := pow_lt_pow_right₀ (by decide) (by omega)
    rw [volume _ ap] at vp
    rw [volume _ aq] at vq
    have pval := lookup z (vp.trans v) (distinct ok) w
    have qval := lookup z (vq.trans v) (distinct ok) w
    rw [← packed_value _ r p ap] at pval
    rw [← packed_value _ r q aq] at qval
    rw [← pval,← qval]
    have uq := qval.trans_lt ((single_le_sum (f:=q.coeff)
      (fun _ _ => Nat.zero_le _) w).trans_lt vq)
    have u := digit_le uq (clear_bit (slot_lt (ok m w)) test)
    rwa [Nat.add_sub_of_le ord] at u
  · rw [notMem_support_iff.mp (fun hh => w (aq hh))]
    exact Nat.zero_le _

end Packed

namespace Packed
open MvPolynomial

inductive Expr where
  | num : ℕ → Expr
  | var : Fin 4 → Expr
  | plus : Expr → Expr → Expr
  | diff : Expr → Expr → Expr
  | times : Expr → Expr → Expr

namespace Expr
instance (n : ℕ) : OfNat Expr n := ⟨num n⟩
instance : Add Expr := ⟨plus⟩
instance : Sub Expr := ⟨diff⟩
instance : Mul Expr := ⟨times⟩

def power (x : Expr) : ℕ → Expr
  | 0 => num 1
  | n+1 => times (power x n) x

instance : Pow Expr ℕ := ⟨power⟩

def bound (i : Fin 4) : Expr → ℕ
  | num _ => 0
  | var j => if i = j then 1 else 0
  | plus x y | diff x y => max (bound i x) (bound i y)
  | times x y => bound i x + bound i y

def parts {R : Type} [CommSemiring R] (c : ℕ → R) (v : Fin 4 → R) : Expr → R × R
  | num n => (c n,0)
  | var j => (v j,0)
  | plus x y =>
    let a := parts c v x
    let b := parts c v y
    (a.1+b.1,a.2+b.2)
  | diff x y =>
    let a := parts c v x
    let b := parts c v y
    (a.1+b.2,a.2+b.1)
  | times x y =>
    let a := parts c v x
    let b := parts c v y
    (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1)

def pair (e : Expr) : Poly4 × Poly4 := parts C X e

lemma deg (i : Fin 4) (e : Expr) :
    (pair e).1.degreeOf i ≤ bound i e ∧ (pair e).2.degreeOf i ≤ bound i e := by
  unfold pair
  induction e with
  | num n => simp only [parts,bound,degreeOf_C,degreeOf_zero,le_refl,and_self]
  | var j => simp [parts,bound,degreeOf_X]
  | plus a b ha hb =>
    simp only [parts,bound]
    exact ⟨(degreeOf_add_le _ _ _).trans (max_le_max ha.1 hb.1),
      (degreeOf_add_le _ _ _).trans (max_le_max ha.2 hb.2)⟩
  | diff a b ha hb =>
    simp only [parts,bound]
    exact ⟨(degreeOf_add_le _ _ _).trans (max_le_max ha.1 hb.2),
      (degreeOf_add_le _ _ _).trans (max_le_max ha.2 hb.1)⟩
  | times a b ha hb =>
    simp only [parts,bound]
    constructor
    · exact (degreeOf_add_le _ _ _).trans (max_le
        ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha.1 hb.1))
        ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha.2 hb.2)))
    · exact (degreeOf_add_le _ _ _).trans (max_le
        ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha.1 hb.2))
        ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha.2 hb.1)))

lemma pair_eval (e : Expr) (v : V4) :
    eval v (pair e).1 = (parts id v e).1 ∧ eval v (pair e).2 = (parts id v e).2 := by
  unfold pair
  induction e with
  | num n => simp [parts]
  | var j => simp [parts]
  | plus a b ha hb | diff a b ha hb | times a b ha hb =>
    simp only [parts,map_add,map_mul,ha.1,ha.2,hb.1,hb.2,and_self]

variable {R : Type} [CommRing R]

def val (v : Fin 4 → R) : Expr → R
  | num n => (n:R)
  | var j => v j
  | plus a b => val v a + val v b
  | diff a b => val v a - val v b
  | times a b => val v a * val v b

lemma val_pair (v : Fin 4 → R) (e : Expr) : val v e =
    eval₂Hom (Nat.castRingHom R) v (pair e).1 -
    eval₂Hom (Nat.castRingHom R) v (pair e).2 := by
  unfold pair
  induction e with
  | num n =>
    simp only [val, parts, eval₂Hom_C, map_zero, sub_zero]
    rfl
  | var j => simp only [val,parts,eval₂Hom_X',map_zero,sub_zero]
  | plus a b ha hb | diff a b ha hb | times a b ha hb =>
    simp only [val,parts,map_add,map_mul,ha,hb]
    ring

def width (e : Expr) : V4 := fun i => bound i e + 1

/-- All operations of the closed test reduce on natural numbers. -/
def check (e : Expr) (b : ℕ) : Bool :=
  let r := width e
  let mass := parts id (fun _ => 1) e
  let x := parts id (fun i => (2^(b+1)) ^ place r i) e
  decide (mass.1 < 2^b) && decide (mass.2 < 2^b) && decide (x.2 ≤ x.1) &&
    ((x.1-x.2) &&& flags b (slots r) == 0)

lemma check_ok {e : Expr} {b : ℕ} (p : check e b = true) (m : Exp4) :
    (pair e).2.coeff m ≤ (pair e).1.coeff m := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at p
  have h := pair_eval e (fun _ => 1)
  have w := pair_eval e (fun i => (2^(b+1)) ^ place (width e) i)
  apply compare (r:=width e) (b:=b) _ _ _ _ _ _ m
  · exact fun i => Nat.lt_succ_of_le (deg i e).1
  · exact fun i => Nat.lt_succ_of_le (deg i e).2
  · rw [h.1]; exact p.1.1.1
  · rw [h.2]; exact p.1.1.2
  · rw [w.1,w.2]; exact p.1.2
  · rw [w.1,w.2]; exact p.2

end Expr
end Packed

namespace Packed
open MvPolynomial
namespace Expr

variable {R : Type} [CommRing R]

theorem valid (S : Subsemiring R) (v : Fin 4 → R) (hv : ∀ i, v i ∈ S)
    {e : Expr} {b : ℕ} (p : check e b = true) : val v e ∈ S := by
  let s := (pair e).1.support ∪ (pair e).2.support
  have h : (pair e).1.support ⊆ s := subset_union_left
  have k : (pair e).2.support ⊆ s := subset_union_right
  rw [val_pair,full_sum _ _ h,full_sum _ _ k,← sum_sub_distrib]
  apply S.sum_mem
  intro m _
  rw [← sub_mul,← Nat.cast_sub (check_ok p m)]
  exact S.mul_mem (natCast_mem S _) (S.prod_mem fun i _ => S.pow_mem (hv i) _)

lemma val_num (v : Fin 4 → R) (n : ℕ) : val v (num n) = (n : R) := by rw [val]

lemma val_var (v : Fin 4 → R) (j : Fin 4) : val v (var j) = v j := by rw [val]

lemma val_add (v : Fin 4 → R) (a b : Expr) :
    val v (a+b) = val v a + val v b := by rfl

lemma val_sub (v : Fin 4 → R) (a b : Expr) :
    val v (a-b) = val v a - val v b := by rfl

lemma val_mul (v : Fin 4 → R) (a b : Expr) :
    val v (a*b) = val v a * val v b := by rfl

lemma val_pow (v : Fin 4 → R) (a : Expr) (n : ℕ) :
    val v (a^n) = val v a ^ n := by
  induction n with
  | zero => change val v (num 1) = _; rw [val,Nat.cast_one,pow_zero]
  | succ n ih =>
    change val v (a^n*a) = _
    rw [val_mul,ih,pow_succ]

end Expr
end Packed

end Turan

/- 2. The cone of nonnegative polynomials, placed in the fraction field. -/
namespace Turan
open Finset

open Polynomial

/-- Work in a field for the telescoping step. The cone consists of
actual polynomials and only nonnegative coefficients are allowed. -/
abbrev K := FractionRing ℝ[X]

def inc : ℝ[X] →+* K := algebraMap _ _
def realC : ℝ →+* K := inc.comp C
scoped instance kCharZero : CharZero K := ⟨by
  intro m n h
  have g : (m:ℝ) = (n:ℝ) := realC.injective (by rw [map_natCast,map_natCast]; exact h)
  exact_mod_cast g⟩

def param : K := 2*inc X
def alpha : K := param+3

def nonnegative : Subsemiring ℝ[X] where
  carrier := {q | ∀ i, (0:ℝ) ≤ q.coeff i}
  add_mem' := by
    intro x y hx hy i
    rw [coeff_add]
    exact add_nonneg (hx i) (hy i)
  mul_mem' := by
    intro x y hx hy i
    rw [coeff_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (hx _) (hy _)
  zero_mem' := by intro i; simp
  one_mem' := by intro i; simp [coeff_one]; split <;> norm_num

def cone : Subsemiring K := nonnegative.map inc

theorem inc_inj : Function.Injective inc := IsFractionRing.injective _ _

lemma in_cone (q : ℝ[X]) : inc q ∈ cone ↔ ∀ i, (0:ℝ) ≤ q.coeff i := by
  rw [cone,Subsemiring.mem_map]
  refine ⟨?_,fun h => ⟨q,h,rfl⟩⟩
  rintro ⟨p,hp,e⟩
  rw [← inc_inj e]
  exact hp

lemma real_mem {x : ℝ} (h : 0 ≤ x) : realC x ∈ cone := by
  apply (in_cone (C x)).mpr
  intro i
  rw [coeff_C]
  split <;> simp [h]

lemma real_ne {x : ℝ} (h : x ≠ 0) : realC x ≠ 0 := by
  intro e
  exact h (realC.injective (by rw [map_zero]; exact e))

lemma inv_nat (n : ℕ) : (n:K)⁻¹ ∈ cone := by
  have h := real_mem (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) n))
  rw [map_inv₀,map_natCast] at h
  exact h

lemma inv_fact (n : ℕ) : (n.factorial:K)⁻¹ ∈ cone := inv_nat _

lemma fact_ne (n : ℕ) : (n.factorial:K) ≠ 0 := by
  rw [← map_natCast realC, Ne, ← map_zero realC, realC.injective.eq_iff]
  exact_mod_cast Nat.factorial_ne_zero n

lemma param_mem : param ∈ cone := by
  apply cone.mul_mem (ofNat_mem cone 2)
  apply (in_cone X).mpr
  intro i
  rw [coeff_X]
  split <;> norm_num

lemma alpha_mem : alpha ∈ cone := cone.add_mem param_mem (ofNat_mem _ 3)

lemma shift_mem (i : ℕ) : alpha+i ∈ cone := cone.add_mem alpha_mem (natCast_mem _ _)

lemma shift_ne (i : ℕ) : alpha+i ≠ 0 := by
  intro e
  have f : inc (2*X+3+(i:ℝ[X])) = inc 0 := by
    rw [map_add,map_add,map_mul,map_natCast,map_ofNat,map_ofNat,map_zero]
    exact e
  have g := congrArg (eval (0:ℝ)) (inc_inj f)
  simp at g
  have : 0 ≤ (i:ℝ) := Nat.cast_nonneg i
  linarith

section Factors

variable {R : Type} [CommSemiring R]

def rise (x : R) (n : ℕ) := ∏ i ∈ range n, (x+i)
def evens (x : R) (n : ℕ) := ∏ i ∈ range n, (x+2*(i:R))
def odds (x : R) (n : ℕ) := ∏ i ∈ range n, (x+(2*(i:R)+1))

lemma rise_succ (x : R) (n : ℕ) : rise x (n+1) = rise x n * (x+n) := prod_range_succ _ _

lemma rise_add (x : R) (n m : ℕ) : rise x (n+m) = rise x n * rise (x+n) m := by
  unfold rise
  rw [prod_range_add]
  simp only [Nat.cast_add,add_assoc]

lemma evens_add (x : R) (n m : ℕ) :
    evens x (n+m) = evens x n * evens (x+2*(n:R)) m := by
  unfold evens
  rw [prod_range_add]
  simp only [Nat.cast_add,mul_add,add_assoc]

lemma rise_pair (x : R) (n : ℕ) : rise x (2*n) = evens x n * odds x n := by
  induction n with
  | zero => simp [rise,evens,odds]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,rise_succ,rise_succ,ih]
    unfold evens odds
    rw [prod_range_succ,prod_range_succ]
    push_cast
    ring

lemma rise_cancel (x : R) {i k : ℕ} (h : 2*i ≤ k) :
    rise x k = odds x i * (evens x i * rise (x+2*(i:R)) (k-2*i)) := by
  have w := rise_add x (2*i) (k-2*i)
  rw [Nat.add_sub_of_le h,rise_pair,Nat.cast_mul,Nat.cast_ofNat] at w
  rw [w]
  ring

/-- Both odd products divide separately, even at 2*i=k. -/
def bare (x : R) (k i : ℕ) := evens x i * evens x (2*i) *
  rise (x+2*(i:R)) (k-2*i) * rise (x+4*(i:R)) (k-2*i)

lemma bare_identity (x : R) {k i : ℕ} (h : 2*i ≤ k) :
    rise x k * rise x (k+2*i) = (odds x i * odds x (2*i)) * bare x k i := by
  have f := rise_cancel x (i:=2*i) (k:=k+2*i) (by omega)
  rw [show k+2*i-2*(2*i)=k-2*i by omega,Nat.cast_mul,Nat.cast_ofNat] at f
  rw [rise_cancel x h,f,bare]
  rw [show 2*(2*(i:R))=4*(i:R) by ring]
  ring

end Factors

lemma rise_mem (n m : ℕ) : rise (alpha+n) m ∈ cone := by
  exact cone.prod_mem (fun i _ => cone.add_mem (shift_mem n) (natCast_mem _ i))

lemma rise_ne (n m : ℕ) : rise (alpha+n) m ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  simpa only [Nat.cast_add,add_assoc] using shift_ne (n+i)

lemma evens_mem (n : ℕ) : evens alpha n ∈ cone := by
  apply cone.prod_mem
  intro i _
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using shift_mem (2*i)

lemma odds_ne (n : ℕ) : odds alpha n ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using shift_ne (2*i+1)

lemma bare_mem (k i : ℕ) : bare alpha k i ∈ cone := by
  unfold bare
  apply cone.mul_mem (cone.mul_mem (cone.mul_mem (evens_mem _) (evens_mem _)) _)
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using rise_mem (4*i) (k-2*i)
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using rise_mem (2*i) (k-2*i)

end Turan

/- 3. Exact cancellation in the problem statement and convolution along antidiagonals. -/
namespace Turan
open Finset

/-- A coefficient with the geometric factor four to the k removed. -/
def coeff (k i : ℕ) : K :=
  2^i * (k.descFactorial (2*i):K) / i.factorial * bare alpha k i

lemma coeff_zero {k i : ℕ} (h : k < 2*i) : coeff k i = 0 := by
  simp [coeff,Nat.descFactorial_eq_zero_iff_lt.mpr h]

lemma coeff_eq {k i : ℕ} (h : 2*i ≤ k) : coeff k i =
    2^i * (k.factorial:K) / ((i.factorial:K) * (k-2*i).factorial) * bare alpha k i := by
  have e : ((k-2*i).factorial:K) * k.descFactorial (2*i) = k.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial h
  rw [coeff,← e]
  field_simp [fact_ne i,fact_ne (k-2*i)]

def series (k : ℕ) (u : K) := ∑ i ∈ range (k/2+1), u^i * coeff k i

def difference (k : ℕ) (u : K) :=
  ((k:K)+1)^2 * series k u ^ 2 - (k:K)^2 * series (k-1) u * series (k+1) u

section Bridge
open Polynomial OMA.S_gegenbauer_turan_shifted_parameter_coefficient_positivity

def substU (u : ℝ) : ℚ[X][X] →+* K :=
  inc.comp (mapRingHom (aeval (R:=ℚ) u).toRingHom)

def substQ : ℚ[X] →+* K := inc.comp (mapRingHom (algebraMap ℚ ℝ))

lemma substQ_C (x : ℚ) : substQ (C x) = (x:K) := by
  change inc ((C x).map (algebraMap ℚ ℝ)) = _
  rw [map_C]
  change realC (algebraMap ℚ ℝ x) = _
  change realC (x:ℝ) = _
  rw [map_ratCast]

lemma substQ_a : substQ aPoly = alpha := by
  rw [aPoly,map_add,map_mul,map_ofNat,map_ofNat]
  change 2 * inc (Polynomial.map (algebraMap ℚ ℝ) X) + 3 = _
  rw [map_X]
  rfl

lemma substQ_bare (k i : ℕ) : substQ (bare aPoly k i) = bare alpha k i := by
  simp only [bare,evens,rise,map_mul,map_prod,map_add,map_natCast,map_ofNat,substQ_a]

lemma substQ_odds (n : ℕ) : substQ (odds aPoly n) = odds alpha n := by
  simp only [odds,map_prod,map_add,map_mul,map_natCast,map_ofNat,map_one,substQ_a]

lemma odds_ne_Q (n : ℕ) : odds aPoly n ≠ 0 := by
  intro e
  exact odds_ne n (by rw [← substQ_odds,e,map_zero])

lemma poch_comp (n : ℕ) (p : ℚ[X]) : (ascPochhammer ℚ n).comp p = rise p n := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [ascPochhammer_succ_right,mul_comp,ih,add_comp,X_comp,natCast_comp,rise_succ]

lemma quotient_exact {k i : ℕ} (h : 2*i ≤ k) :
    (ascPochhammer ℚ k).comp aPoly ^ 2 *
    (ascPochhammer ℚ (2*i)).comp (aPoly+k) /
    (odds aPoly i * odds aPoly (2*i)) = bare aPoly k i := by
  symm
  apply EuclideanDomain.eq_div_of_mul_eq_right (mul_ne_zero (odds_ne_Q _) (odds_ne_Q _))
  rw [← bare_identity aPoly h,rise_add,poch_comp,poch_comp]
  ring

lemma subst_coeff {k i : ℕ} (h : 2*i ≤ k) :
    substQ (coeffM k i) = 4^k * Turan.coeff k i := by
  unfold coeffM
  have q := quotient_exact h
  unfold odds at q
  rw [q,map_mul,substQ_C,substQ_bare,Turan.coeff]
  push_cast
  rw [pow_add,pow_mul,show (2:K)^2=4 by norm_num]
  ring

lemma subst_lift (u : ℝ) (p : ℚ[X]) :
    substU u (p.map (C : ℚ →+* ℚ[X])) = substQ p := by
  change inc ((p.map C).map (aeval (R:=ℚ) u).toRingHom) = inc (p.map _)
  rw [Polynomial.map_map]
  have h : (aeval (R:=ℚ) u).toRingHom.comp C = algebraMap ℚ ℝ := by
    apply RingHom.ext
    intro x
    exact aeval_C _ _
  rw [h]

lemma subst_X (u : ℝ) : substU u (C X) = realC u := by
  change inc ((C X).map (aeval (R:=ℚ) u).toRingHom) = _
  rw [map_C]
  change inc (C (aeval u (X:ℚ[X]))) = _
  rw [aeval_X]
  rfl

lemma subst_M (k : ℕ) (u : ℝ) : substU u (M k) = 4^k * series k (realC u) := by
  have e : (range (k+1)).filter (fun j => 2*j ≤ k) = range (k/2+1) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [M,e,map_sum,series,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [map_mul,map_pow,subst_X,subst_lift,subst_coeff (by omega)]
  ring

lemma subst_D {k : ℕ} (hk : 1 ≤ k) (u : ℝ) :
    substU u (D k) = (4^k)^2 * difference k (realC u) := by
  have he : (4:K)^(k-1)*4^(k+1) = (4^k)^2 := by
    rw [← pow_add,← pow_mul,show k-1+(k+1) = k*2 by omega]
  simp only [D,difference,map_sub,map_add,map_mul,map_pow,map_one,map_natCast,subst_M]
  rw [mul_pow]
  calc
    _ = (4^k)^2 * (((k:K)+1)^2 * series k (realC u)^2)
          - 4^(k-1)*4^(k+1)*((k:K)^2*series (k-1) (realC u)*series (k+1) (realC u)) := by ring
    _ = _ := by rw [he,mul_sub]

theorem transfer {k : ℕ} (hk : 1 ≤ k) {u : ℝ}
    (h : difference k (realC u) ∈ cone) (i : ℕ) : 0 ≤ aeval u ((D k).coeff i) := by
  have g : substU u (D k) ∈ cone := by
    rw [subst_D hk]
    exact cone.mul_mem (cone.pow_mem (cone.pow_mem (ofNat_mem _ _) _) _) h
  have h' := (in_cone ((D k).map (aeval (R:=ℚ) u).toRingHom)).mp g i
  rw [coeff_map] at h'
  exact h'

end Bridge

/-- Work on the antidiagonal, with a zero extension of each row. -/
def diag (j : ℕ) (f : ℕ → ℕ → K) := ∑ i ∈ range (j+1), f i (j-i)

lemma diag_congr (j : ℕ) {f g : ℕ → ℕ → K}
    (h : ∀ i l, i+l=j → f i l = g i l) : diag j f = diag j g := by
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  exact h _ _ (by omega)

lemma diag_add (j : ℕ) (f g : ℕ → ℕ → K) :
    diag j (fun i l => f i l + g i l) = diag j f + diag j g :=
  sum_add_distrib

lemma diag_sub (j : ℕ) (f g : ℕ → ℕ → K) :
    diag j (fun i l => f i l - g i l) = diag j f - diag j g :=
  sum_sub_distrib _ _

lemma diag_mul (j : ℕ) (v : K) (f : ℕ → ℕ → K) :
    diag j (fun i l => v * f i l) = v * diag j f :=
  (mul_sum _ _ _).symm

lemma diag_flip (j : ℕ) (f : ℕ → ℕ → K) :
    diag j (fun i l => f l i) = diag j f := by
  unfold diag
  rw [← sum_range_reflect (fun i => f i (j-i)) (j+1)]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  simp only [Nat.add_sub_cancel,Nat.sub_sub_self (show i ≤ j by omega)]

lemma diag_step (j : ℕ) (f : ℕ → ℕ → K) :
    diag (j+1) f = diag j (fun i l => f (i+1) l) + f 0 (j+1) := by
  unfold diag
  rw [sum_range_succ']
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]

lemma triangle (k : ℕ) (f : ℕ → ℕ → K) :
    ∑ j ∈ range (k+1), diag j f =
    ∑ i ∈ range (k+1), ∑ l ∈ range (k-i+1), f i l := by
  induction k generalizing f with
  | zero => simp [diag]
  | succ n ih =>
    rw [sum_range_succ',sum_range_succ' (fun i => ∑ l ∈ range (n+1-i+1), f i l)]
    simp only [diag_step,sum_add_distrib,ih,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    rw [sum_range_succ' (f 0)]
    simp [diag,add_assoc]

lemma extend (f : ℕ → K) (m n : ℕ) (h : ∀ i, m < i → f i = 0) (e : m ≤ n) :
    ∑ i ∈ range (n+1), f i = ∑ i ∈ range (m+1), f i := by
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ e))
  intro i _ g
  apply h
  rw [mem_range] at g
  omega

lemma convolve {a b k : ℕ} (h : a/2+b/2 ≤ k) (u : K) : series a u * series b u =
    ∑ j ∈ range (k+1), u^j * diag j (fun i l => coeff a i * coeff b l) := by
  let f := fun i l => (u^i*coeff a i)*(u^l*coeff b l)
  calc
    _ = ∑ i ∈ range (a/2+1), ∑ l ∈ range (b/2+1), f i l := sum_mul_sum _ _ _ _
    _ = ∑ i ∈ range (a/2+1), ∑ l ∈ range (k-i+1), f i l := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      symm
      apply extend _ _ _ _ (by omega)
      intro l hl
      simp [f,coeff_zero (k:=b) (i:=l) (by omega)]
    _ = ∑ i ∈ range (k+1), ∑ l ∈ range (k-i+1), f i l := by
      symm
      apply extend _ _ _ _ (by omega)
      intro i hi
      simp [f,coeff_zero (k:=a) (i:=i) (by omega)]
    _ = _ := by
      rw [← triangle]
      apply sum_congr rfl
      intro j _
      rw [← diag_mul]
      apply diag_congr
      rintro i l rfl
      dsimp only [f]
      rw [pow_add]
      ring

def row (k j : ℕ) : K :=
  ((k:K)+1)^2 * diag j (fun i l => coeff k i * coeff k l) -
  (k:K)^2 * diag j (fun i l => coeff (k-1) i * coeff (k+1) l)

theorem expansion {k : ℕ} (hk : 1 ≤ k) (u : K) :
    difference k u = ∑ j ∈ range (k+1), u^j * row k j := by
  rw [difference,sq (series k u),mul_assoc ((k:K)^2),convolve (k:=k) (by omega),
    convolve (k:=k) (by omega),mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [row]
  ring

namespace Packed.Expr

lemma val_0 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 0 = 0 := by
  change (((0 : ℕ) : R)) = _
  norm_num

lemma val_1 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 1 = 1 := by
  change (((1 : ℕ) : R)) = _
  norm_num

lemma val_2 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 2 = 2 := by
  change (((2 : ℕ) : R)) = _
  norm_num

lemma val_3 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 3 = 3 := by
  change (((3 : ℕ) : R)) = _
  norm_num

lemma val_4 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 4 = 4 := by
  change (((4 : ℕ) : R)) = _
  norm_num

lemma val_5 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 5 = 5 := by
  change (((5 : ℕ) : R)) = _
  norm_num

lemma val_6 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 6 = 6 := by
  change (((6 : ℕ) : R)) = _
  norm_num

lemma val_7 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 7 = 7 := by
  change (((7 : ℕ) : R)) = _
  norm_num

lemma val_8 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 8 = 8 := by
  change (((8 : ℕ) : R)) = _
  norm_num

lemma val_9 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 9 = 9 := by
  change (((9 : ℕ) : R)) = _
  norm_num

lemma val_10 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 10 = 10 := by
  change (((10 : ℕ) : R)) = _
  norm_num

lemma val_11 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 11 = 11 := by
  change (((11 : ℕ) : R)) = _
  norm_num

lemma val_12 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 12 = 12 := by
  change (((12 : ℕ) : R)) = _
  norm_num

lemma val_13 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 13 = 13 := by
  change (((13 : ℕ) : R)) = _
  norm_num

lemma val_14 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 14 = 14 := by
  change (((14 : ℕ) : R)) = _
  norm_num

lemma val_16 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 16 = 16 := by
  change (((16 : ℕ) : R)) = _
  norm_num

lemma val_30 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 30 = 30 := by
  change (((30 : ℕ) : R)) = _
  norm_num

lemma val_45 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 45 = 45 := by
  change (((45 : ℕ) : R)) = _
  norm_num

lemma val_60 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 60 = 60 := by
  change (((60 : ℕ) : R)) = _
  norm_num

lemma val_3600 {R : Type} [CommRing R] (v : Fin 4 → R) : val v 3600 = 3600 := by
  change (((3600 : ℕ) : R)) = _
  norm_num

def esum (f : ℕ → Expr) : ℕ → Expr
  | 0 => 0
  | i+1 => esum f i + f i

lemma val_esum {R : Type} [CommRing R] (v : Fin 4 → R) (f : ℕ → Expr) (n : ℕ) :
    val v (esum f n) = ∑ i ∈ range n, val v (f i) := by
  induction n with
  | zero => simp only [esum,val_0,range_zero,sum_empty]
  | succ n ih => rw [esum,val_add,ih,sum_range_succ]

def erise (x : Expr) : ℕ → Expr
  | 0 => 1
  | i+1 => erise x i * (x + num i)

def eeven (x : Expr) : ℕ → Expr
  | 0 => 1
  | i+1 => eeven x i * (x + num (2*i))

lemma val_rise (v : Fin 4 → K) (x : Expr) (n : ℕ) :
    val v (erise x n) = rise (val v x) n := by
  induction n with
  | zero => simp only [erise,val_1,rise,range_zero,prod_empty]
  | succ n ih => rw [erise,val_mul,ih,val_add,val_num,rise_succ]

lemma val_even (v : Fin 4 → K) (x : Expr) (n : ℕ) :
    val v (eeven x n) = evens (val v x) n := by
  induction n with
  | zero => simp only [eeven,val_1,evens,range_zero,prod_empty]
  | succ n ih =>
    rw [eeven,val_mul,ih,val_add,val_num,Nat.cast_mul,Nat.cast_ofNat]
    exact (prod_range_succ _ _).symm

def eBare (x : Expr) (k i : ℕ) := eeven x i * eeven x (2*i) *
  erise (x+num (2*i)) (k-2*i) * erise (x+num (4*i)) (k-2*i)

lemma val_bare (v : Fin 4 → K) (x : Expr) (k i : ℕ) :
    val v (eBare x k i) = bare (val v x) k i := by
  simp only [eBare,val_mul,val_even,val_rise,val_add,val_num,Nat.cast_mul,Nat.cast_ofNat,bare]

/-- Nonnegative arguments for the symbolic certificates. -/
def args (x y z : K) : Fin 4 → K := ![x,y,z,param]

lemma args_good {x y z : K} (hx : x ∈ cone) (hy : y ∈ cone) (hz : z ∈ cone) :
    ∀ i, args x y z i ∈ cone := by
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz
  · exact param_mem

theorem certify {x y z : K} (hx : x ∈ cone) (hy : y ∈ cone) (hz : z ∈ cone)
    {e : Expr} {w : ℕ} (he : check e w = true) : val (args x y z) e ∈ cone :=
  valid cone _ (args_good hx hy hz) he

lemma val_a (x y z : K) : val (args x y z) (var 3+3) = alpha := by
  rw [val_add,val_var,val_3]
  rfl

end Packed.Expr

end Turan

/- 4. Degrees 1 through 13. Homogenize on dyadic subintervals, and check the right endpoint separately. -/
namespace Turan
open Finset

section Small
open Packed Packed.Expr

/-- Integer constants permit a direct homogeneous expansion in the small degrees. -/
def cc (k i : ℕ) := 2^i * (k.descFactorial (2*i) / i.factorial)

lemma cc_eq (k i : ℕ) : (cc k i:K) = 2^i * (k.descFactorial (2*i):K) / i.factorial := by
  have h : i.factorial ∣ k.descFactorial (2*i) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial (by omega)) _
  rw [cc,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,eq_div_iff (fact_ne i),mul_assoc,
    ← Nat.cast_mul,Nat.div_mul_cancel h]

def polyM (k : ℕ) (x w : Expr) :=
  esum (fun i => x^i * w^(k/2-i) * num (cc k i) * eBare (var 3+3) k i) (k/2+1)

lemma val_M (k : ℕ) (x w : Expr) {z u t : K}
    (hx : val (args z 0 0) x = u*t) (hw : val (args z 0 0) w = t) :
    val (args z 0 0) (polyM k x w) = t^(k/2) * series k u := by
  rw [polyM,val_esum,series,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [val_mul,val_mul,val_mul,val_pow,val_pow,val_num,val_bare,val_a,hx,hw,coeff,cc_eq,mul_pow]
  have h : t^i * t^(k/2-i) = t^(k/2) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [← h]
  ring

def polyD (k : ℕ) (x w : Expr) :=
  (num k+1)^2 * polyM k x w ^ 2 * w^(k%2) -
  num k ^ 2 * polyM (k-1) x w * polyM (k+1) x w * w^(1-k%2)

lemma val_D {k : ℕ} (hk : 1 ≤ k) (x w : Expr) {z u t : K}
    (hx : val (args z 0 0) x = u*t) (hw : val (args z 0 0) w = t) :
    val (args z 0 0) (polyD k x w) = t^k * difference k u := by
  simp only [polyD,val_mul,val_sub,val_pow,val_add,val_1,val_num,
    val_M _ x w hx hw,hw,difference]
  have a : (t^(k/2))^2*t^(k%2) = t^k := by rw [← pow_mul,← pow_add,show k/2*2+k%2=k by omega]
  have b : t^((k-1)/2)*t^((k+1)/2)*t^(1-k%2) = t^k := by
    rw [← pow_add,← pow_add,show (k-1)/2+(k+1)/2+(1-k%2)=k by omega]
  rw [mul_sub]
  congr 1
  · rw [← a]
    ring
  · rw [← b]
    ring

def cellOK (k l d : ℕ) := check (polyD k (num l+num (l+1)*var 0) (num d*(1+var 0))) 414

def cover (k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,l,d => cellOK k l d
  | n+1,l,d => if cellOK k l d then true else
      cover k n (2*l) (2*d) && cover k n (2*l+1) (2*d)

def safeSmall (k : ℕ) := check (polyD k 1 1) 414 && cover k 7 0 1

lemma unscale {v : ℝ} (hv : 0 < v) {x : K} (q : realC v * x ∈ cone) : x ∈ cone := by
  have a := cone.mul_mem (real_mem (inv_nonneg.mpr hv.le)) q
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hv.ne',map_one,one_mul] at a
  exact a

lemma cell_ok {k l d : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (p : cellOK k l d = true)
    (u : ℝ) (lo : l ≤ (d:ℝ)*u) (hi : (d:ℝ)*u < l+1) : difference k (realC u) ∈ cone := by
  let z := ((d:ℝ)*u-l)/(l+1-(d:ℝ)*u)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi.le)
  let t := (d:ℝ)*(1+z)
  have ht : 0 < t := by dsimp only [t]; positivity
  have e : (l:ℝ)+(l+1)*z = u*t := by
    have f : z*(l+1-(d:ℝ)*u) = (d:ℝ)*u-l := div_mul_cancel₀ _ (sub_pos.mpr hi).ne'
    dsimp only [t]
    linarith
  let v := args (realC z) 0 0
  have hx : val v (num l+num (l+1)*var 0) = realC u * realC t := by
    rw [val_add,val_num,val_mul,val_num,val_var,← map_mul,← e,map_add,map_mul,map_add,map_one,
      map_natCast,Nat.cast_add,Nat.cast_one]
    rfl
  have hw : val v (num d*(1+var 0)) = realC t := by
    dsimp only [t]
    rw [val_mul,val_num,val_add,val_1,val_var,map_mul,map_natCast,map_add,map_one]
    rfl
  have a := certify (real_mem hz) cone.zero_mem cone.zero_mem p
  rw [val_D hk _ _ hx hw,← map_pow] at a
  exact unscale (pow_pos ht _) a

lemma cover_ok {k : ℕ} (hk : 1 ≤ k) (n l d : ℕ) (hd : 0 < d)
    (p : cover k n l d = true) (u : ℝ) (lo : l ≤ (d:ℝ)*u) (hi : (d:ℝ)*u < l+1) :
    difference k (realC u) ∈ cone := by
  induction n generalizing l d with
  | zero => exact cell_ok hk hd p _ lo hi
  | succ n ih =>
    rw [cover] at p
    split at p
    · exact cell_ok hk hd (by assumption) _ lo hi
    rw [Bool.and_eq_true] at p
    by_cases mid : 2*(d:ℝ)*u < 2*l+1
    · apply ih _ _ (by omega) p.1
      · push_cast; linarith
      · push_cast; linarith
    · apply ih _ _ (by omega) p.2
      · push_cast; linarith
      · push_cast; linarith

lemma small_ok {k : ℕ} (hk : 1 ≤ k) (p : safeSmall k = true) (u : ℝ)
    (lo : 0 ≤ u) (hi : u ≤ 1) : difference k (realC u) ∈ cone := by
  rw [safeSmall,Bool.and_eq_true] at p
  rcases hi.eq_or_lt with h|h
  · subst u
    rw [map_one]
    have a := certify cone.zero_mem cone.zero_mem cone.zero_mem p.1
    have hw := val_1 (args (0:K) 0 0)
    rw [val_D hk 1 1 (u:=1) (by rw [one_mul]; exact hw) hw,one_pow,one_mul] at a
    exact a
  · exact cover_ok hk _ _ _ (by decide) p.2 _ (by simpa) (by simpa)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small_1 : safeSmall 1 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small_2 : safeSmall 2 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small_3 : safeSmall 3 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small_4 : safeSmall 4 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small_5 : safeSmall 5 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small_6 : safeSmall 6 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small_7 : safeSmall 7 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small_8 : safeSmall 8 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small_9 : safeSmall 9 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small_10 : safeSmall 10 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small_11 : safeSmall 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small_12 : safeSmall 12 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small_13 : safeSmall 13 = true := by decide +kernel

theorem small_range {k : ℕ} (hk : 1 ≤ k) (hl : k ≤ 13)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : difference k (realC u) ∈ cone := by
  refine small_ok hk ?_ _ hu hu'
  have h : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact small_1
  · exact small_2
  · exact small_3
  · exact small_4
  · exact small_5
  · exact small_6
  · exact small_7
  · exact small_8
  · exact small_9
  · exact small_10
  · exact small_11
  · exact small_12
  · exact small_13

end Small

end Turan

/- 5. The lowest three powers. Complete a square in u after extracting the common factors. -/
namespace Turan
open Finset

lemma factorial_ratio (m n : ℕ) :
    ((m+n).factorial:K) = (m.factorial:K) * rise ((m:K)+1) n := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [← Nat.add_assoc,Nat.factorial_succ,Nat.cast_mul,ih,rise_succ]
    push_cast
    ring

lemma desc_ratio (m n : ℕ) (h : n ≤ m) :
    (m.descFactorial n:K) = rise ((m:K)+1-n) n := by
  apply mul_left_cancel₀ (fact_ne (m-n))
  rw [← Nat.cast_mul,Nat.factorial_mul_descFactorial h]
  have e := factorial_ratio (m-n) n
  rw [Nat.sub_add_cancel h,Nat.cast_sub h] at e
  rw [e,show (m:K)-n+1=m+1-n by ring]

namespace Low
open Packed Packed.Expr

def xk : Expr := var 0+14
def va (k : ℕ) := args ((k-14:ℕ):K) 0 0

lemma va_x {k : ℕ} (hk : 14 ≤ k) : val (va k) xk = k := by
  rw [xk,val_add,val_var,val_14]
  change ((k-14:ℕ):K)+14=k
  rw [Nat.cast_sub hk,Nat.cast_ofNat,sub_add_cancel]

def term (a : Expr) (d i : ℕ) :=
  num (2^i*(2/i.factorial)) * erise (xk+num d-num (2*i)) (2*i) *
    eeven a i * eeven a (2*i) * erise (a+num (2*i)) (8-2*i) *
    erise (a+num (4*i)) (8-4*i) * erise (a+xk-1) d * erise (a+xk-1) (d+2*i)

def common (k : ℕ) := rise (alpha+8) (k-9)

lemma common_mem (k : ℕ) : common k ∈ cone := by
  unfold common
  simpa only [Nat.cast_ofNat] using rise_mem 8 (k-9)

lemma split (k s n : ℕ) (hk : 14 ≤ k) (hs : s ≤ 8) :
    rise (alpha+s) (k-1+n-s) =
      rise (alpha+s) (8-s) * common k * rise (alpha+k-1) n := by
  have e : k-1+n-s = 8-s+(k-9)+n := by omega
  have f : alpha+(s:K)+↑(8-s+(k-9)) = alpha+k-1 := by
    rw [Nat.cast_add,Nat.cast_sub hs,Nat.cast_sub (by omega : 9 ≤ k)]
    push_cast
    ring
  rw [e,rise_add,rise_add (alpha+s) (8-s),f,common,Nat.cast_sub hs,Nat.cast_ofNat]
  rw [show alpha+(s:K)+(8-s)=alpha+8 by ring]

lemma val_term {k i : ℕ} (hk : 14 ≤ k) (hi : i ≤ 2) (d : ℕ) :
    coeff (k-1+d) i = (common k)^2 / 2 * val (va k) (term (var 3+3) d i) := by
  have c : ((2/i.factorial:ℕ):K) = 2/(i.factorial:K) := by
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl <;> norm_num [Nat.factorial]
  have v : val (va k) (var 3+3) = alpha := val_a _ _ _
  have r := split k (2*i) d hk (by omega)
  have s := split k (4*i) (d+2*i) hk (by omega)
  rw [show k-1+(d+2*i)-4*i = k-1+d-2*i by omega] at s
  rw [Nat.cast_mul,Nat.cast_ofNat] at r s
  rw [coeff,bare,r,s,desc_ratio _ _ (by omega),Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_one,show (k:K)-1+d+1=k+d by ring]
  unfold term
  simp only [val_mul,val_rise,val_even,v,val_sub,val_1,va_x hk,val_num,val_add]
  rw [Nat.cast_mul (2^i) (2/i.factorial),c]
  push_cast
  ring

def part (a : Expr) (j : ℕ) := esum (fun i =>
  (xk+1)^2 * (term a 1 i * term a 1 (j-i)) -
  xk^2 * (term a 0 i * term a 2 (j-i))) (j+1)

def P (j : ℕ) := part (var 3+3) j

lemma val_row {k j : ℕ} (hk : 14 ≤ k) (hj : j ≤ 2) :
    row k j = ((common k)^2/2)^2 * val (va k) (P j) := by
  rw [P,part,val_esum,row,diag,diag,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have l1 (r : ℕ) (hr : r ≤ 2) := val_term hk hr 1
  have l2 (r : ℕ) (hr : r ≤ 2) := val_term hk hr 2
  have l0 (r : ℕ) (hr : r ≤ 2) := val_term hk hr 0
  simp only [show k-1+1=k by omega,show k-1+2=k+1 by omega,Nat.add_zero] at l1 l2 l0
  rw [l1 i (by omega),l1 (j-i) (by omega),l0 i (by omega),l2 (j-i) (by omega)]
  simp only [val_sub,val_mul,val_pow,val_add,val_1,va_x hk]
  ring

def sqPart := part 3 0 * (1+5*var 3+10*var 3^2+10*var 3^3+6*var 3^4)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma signs :
    check sqPart 400 = true ∧
    check (P 0-sqPart) 400 = true ∧
    check (60*P 1+2*sqPart*xk^4) 400 = true ∧
    check (3600*P 2-sqPart*(xk^4)^2) 400 = true := by decide +kernel

theorem first {k : ℕ} (hk : 14 ≤ k) {u : ℝ} (hu : 0 ≤ u) :
    row k 0 + realC u * row k 1 + realC u ^ 2 * row k 2 ∈ cone := by
  have c {e : Expr} (h : check e 400 = true) : val (va k) e ∈ cone :=
    certify (natCast_mem cone _) cone.zero_mem cone.zero_mem h
  obtain ⟨a,b,d,e⟩ := signs
  have A := c a
  have B := c b
  have D := c d
  have E := c e
  rw [val_sub] at B
  rw [val_add,val_mul,val_60,val_mul,val_mul,val_2,val_pow,va_x hk] at D
  rw [val_sub,val_mul,val_3600,val_mul,val_pow,val_pow,va_x hk] at E
  have S : (60 - ((k:K)^4)*realC u)^2 ∈ cone := by
    have z := real_mem (sq_nonneg (60-(k:ℝ)^4*u))
    rw [map_pow,map_sub,map_ofNat,map_mul,map_pow,map_natCast] at z
    exact z
  have h := cone.add_mem (cone.add_mem (cone.add_mem
    (cone.mul_mem (ofNat_mem _ 3600) B)
    (cone.mul_mem (cone.mul_mem (ofNat_mem _ 60) (real_mem hu)) D))
    (cone.mul_mem (cone.pow_mem (real_mem hu) 2) E))
    (cone.mul_mem A S)
  have m : (common k)^2/2 ∈ cone := by
    rw [div_eq_mul_inv]
    apply cone.mul_mem (cone.pow_mem (common_mem k) _)
    simpa only [Nat.cast_ofNat] using inv_nat 2
  have inv : (3600:K)⁻¹ ∈ cone := by simpa only [Nat.cast_ofNat] using inv_nat 3600
  rw [val_row hk (by decide : 0 ≤ 2),val_row hk (by decide : 1 ≤ 2),val_row hk (by decide : 2 ≤ 2)]
  convert cone.mul_mem (cone.pow_mem m 2) (cone.mul_mem inv h) using 1
  ring

end Low

end Turan

/- 6. The top six powers. Extract a common product and combine adjacent terms using 0 ≤ u ≤ 1. -/
namespace Turan
open Finset

namespace Tail
open Packed Packed.Expr

/-- In this section k = 2r+12+e and r is positive. -/
def degree (r e : ℕ) := 2*r+12+e
def len (e d : ℕ) := 11+e+d
def offset (e h : ℕ) := 12+e-h

def base (r e : ℕ) : K :=
  2^r * ((degree r e-1).factorial:K) / (((r+7).factorial:K)*Nat.factorial 10) *
  evens alpha r * evens alpha (2*r)

lemma base_mem (r e : ℕ) : base r e ∈ cone := by
  rw [base,div_eq_mul_inv,mul_inv]
  exact cone.mul_mem (cone.mul_mem (cone.mul_mem
    (cone.mul_mem (cone.pow_mem (ofNat_mem _ 2) _) (natCast_mem _ _))
    (cone.mul_mem (inv_fact _) (inv_fact _))) (evens_mem r)) (evens_mem _)

def vr (r : ℕ) := args ((r-1:ℕ):K) 0 0
def xr := var 0+1
def xk (e : ℕ) := 2*xr+12+num e

lemma x_val {r : ℕ} (hr : 1 ≤ r) : val (vr r) xr = r := by
  rw [xr,val_add,val_1,val_var]
  change ((r-1:ℕ):K)+1=r
  rw [Nat.cast_sub hr,Nat.cast_one,sub_add_cancel]

lemma xk_val {r : ℕ} (hr : 1 ≤ r) (e : ℕ) : val (vr r) (xk e) = degree r e := by
  rw [xk,val_add,val_add,val_mul,val_2,val_12,x_val hr,val_num,degree]
  push_cast
  rfl

def term (e d s : ℕ) : Expr :=
  let q := len e d-2*s
  let a := var 3+3
  if 2*s ≤ len e d then
    num (2^s*(Nat.factorial 10/q.factorial)) * erise (xk e) d *
    erise (xr+num s+1) (7-s) * eeven (a+2*xr) s * eeven (a+4*xr) (2*s) *
    erise (a+2*(xr+num s)) q * erise (a+4*(xr+num s)) q
  else 0

lemma ext_fact (r s : ℕ) (hs : s ≤ 7) :
    ((r+7).factorial:K) =
    ((r+s).factorial:K) * rise ((r:K)+s+1) (7-s) := by
  have v := factorial_ratio (r+s) (7-s)
  rw [show r+s+(7-s)=r+7 by omega,Nat.cast_add] at v
  exact v

lemma top_fact (r e d : ℕ) :
    ((2*r+len e d).factorial:K) =
    ((degree r e-1).factorial:K) * rise (degree r e:K) d := by
  have v := factorial_ratio (degree r e-1) d
  rw [show degree r e-1+d = 2*r+len e d by unfold degree len; omega,
    Nat.cast_sub (by unfold degree; omega : 1 ≤ degree r e),Nat.cast_one,sub_add_cancel] at v
  exact v

lemma fact_div {q : ℕ} (hq : q ≤ 10) :
    ((Nat.factorial 10/q.factorial:ℕ):K) = (Nat.factorial 10:K) / q.factorial := by
  have h := Nat.factorial_dvd_factorial hq
  rw [eq_div_iff (fact_ne q),← Nat.cast_mul,Nat.div_mul_cancel h]

set_option maxHeartbeats 800000 in
lemma val_term {r e d s : ℕ} (hr : 1 ≤ r) (he : e ≤ 1) (hd : d ≤ 2)
    (hs : 2*s ≤ len e d) (hq : len e d-2*s ≤ 10) :
    coeff (2*r+len e d) (r+s) = base r e * val (vr r) (term e d s) := by
  have hs' : s ≤ 7 := by unfold len at hs; omega
  have v : val (vr r) (var 3+3) = alpha := val_a _ _ _
  have w : rise ((r:K)+s+1) (7-s) = ((r+7).factorial:K) / (r+s).factorial := by
    rw [eq_div_iff (fact_ne _),ext_fact r s hs',mul_comm]
  rw [coeff_eq (by omega),bare,show 2*r+len e d-2*(r+s)=len e d-2*s by omega,
      evens_add,show 2*(r+s)=2*r+2*s by omega,evens_add alpha (2*r) (2*s),
      top_fact,base,pow_add]
  unfold term
  simp only [if_pos hs,val_mul,val_rise,val_even,v,val_2,val_4,val_1,x_val hr,xk_val hr,val_num,
      val_add,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,fact_div hq,w]
  rw [show 2*(2*(r:K))=4*r by ring]
  field_simp [fact_ne 10,fact_ne (r+7),fact_ne (r+s),fact_ne (len e d-2*s)]

lemma both {r e h d a s t : ℕ} (hr : 1 ≤ r) (he : e ≤ 1) (hh : h ≤ 5)
    (hda : d+a=2) (hst : s+t=offset e h) :
    coeff (2*r+len e d) (r+s) * coeff (2*r+len e a) (r+t) =
    base r e ^ 2 * val (vr r) (term e d s * term e a t) := by
  rw [val_mul]
  by_cases hs : 2*s ≤ len e d
  · by_cases ht : 2*t ≤ len e a
    · rw [val_term hr he (by omega : d ≤ 2) hs (by unfold len offset at *; omega),
          val_term hr he (by omega : a ≤ 2) ht (by unfold len offset at *; omega)]
      ring
    · rw [coeff_zero (k:=2*r+len e a) (i:=r+t) (by omega)]
      simp only [term,if_neg ht,val_0,mul_zero]
  · rw [coeff_zero (k:=2*r+len e d) (i:=r+s) (by omega)]
    simp only [term,if_neg hs,val_0,zero_mul,mul_zero]

lemma trim (n r : ℕ) (f : ℕ → ℕ → K)
    (hf : ∀ i l, i+l=2*r+n → i < r ∨ l < r → f i l = 0) :
    diag (2*r+n) f = diag n (fun i l => f (r+i) (r+l)) := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    have a := hf 0 (2*r+n+2) (by omega) (by omega)
    have b := hf (2*r+n+2) 0 (by omega) (by omega)
    rw [show 2*(r+1)+n=2*r+n+1+1 by omega,diag_step,a,add_zero,
      ← diag_flip,diag_step,b,add_zero,← diag_flip]
    rw [ih _ (by
      intro i l he hh
      apply hf <;> omega)]
    simp only [Nat.add_assoc,Nat.add_comm 1]

def layer (e h d a : ℕ) := esum (fun s =>
    term e d s * term e a (offset e h-s)) (offset e h+1)

lemma val_layer {r e h d a : ℕ} (hr : 1 ≤ r) (he : e ≤ 1) (hh : h ≤ 5)
    (hda : d+a=2) :
    diag (degree r e-h) (fun i l => coeff (2*r+len e d) i * coeff (2*r+len e a) l) =
    base r e ^ 2 * val (vr r) (layer e h d a) := by
  have hzero : ∀ i l, i+l=2*r+offset e h → i<r ∨ l<r →
      coeff (2*r+len e d) i * coeff (2*r+len e a) l = 0 := by
    intro i l e' hh'
    unfold offset at e'
    rcases hh' with g|g
    · rw [coeff_zero (i:=l) (by unfold len; omega),mul_zero]
    · rw [coeff_zero (i:=i) (by unfold len; omega),zero_mul]
  rw [show degree r e-h=2*r+offset e h by unfold degree offset; omega,
    trim _ _ _ hzero,layer,val_esum,diag,mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [mem_range] at hs
  exact both hr he hh hda (by omega)

def P (e h : ℕ) := (xk e+1)^2 * layer e h 1 1 - (xk e)^2 * layer e h 0 2

lemma val_row {r e h : ℕ} (hr : 1 ≤ r) (he : e ≤ 1) (hh : h ≤ 5) :
    row (degree r e) (degree r e-h) = base r e ^ 2 * val (vr r) (P e h) := by
  have a := val_layer hr he hh (d:=1) (a:=1) rfl
  have b := val_layer hr he hh (d:=0) (a:=2) rfl
  rw [show 2*r+len e 1=degree r e by unfold len degree; omega] at a
  rw [show 2*r+len e 0=degree r e-1 by unfold len degree; omega,
      show 2*r+len e 2=degree r e+1 by unfold len degree; omega] at b
  rw [row,a,b,P,val_sub,val_mul,val_pow,val_add,val_1,val_mul,val_pow,xk_val hr]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
lemma check_0 :
    check (P 0 0) 516 = true ∧
    check (P 0 2) 516 = true ∧
    check (P 0 1+P 0 2) 516 = true ∧
    check (P 0 3) 516 = true ∧
    check (P 0 4) 516 = true ∧
    check (P 0 5) 516 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
lemma check_1 :
    check (P 1 1) 516 = true ∧
    check (P 1 0+P 1 1) 516 = true ∧
    check (P 1 3) 516 = true ∧
    check (P 1 2+P 1 3) 516 = true ∧
    check (P 1 4) 516 = true ∧
    check (P 1 5) 516 = true := by decide +kernel

def block (k : ℕ) (u : ℝ) (h : ℕ) := realC u ^ (k-h) * row k (k-h)

lemma one {r e h : ℕ} {u : ℝ} (hu : 0 ≤ u) (hr : 1 ≤ r) (he : e ≤ 1) (hh : h ≤ 5)
    (p : check (P e h) 516 = true) : block (degree r e) u h ∈ cone := by
  rw [block,val_row hr he hh]
  exact cone.mul_mem (cone.pow_mem (real_mem hu) _)
    (cone.mul_mem (cone.pow_mem (base_mem _ _) 2)
      (certify (natCast_mem _ _) cone.zero_mem cone.zero_mem p))

lemma two {r e h : ℕ} {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hr : 1 ≤ r) (he : e ≤ 1) (hh : h+1 ≤ 5)
    (p : check (P e (h+1)) 516 = true) (q : check (P e h+P e (h+1)) 516 = true) :
    block (degree r e) u (h+1) + block (degree r e) u h ∈ cone := by
  have a : val (vr r) (P e (h+1)) ∈ cone :=
    certify (natCast_mem _ _) cone.zero_mem cone.zero_mem p
  have b : val (vr r) (P e h+P e (h+1)) ∈ cone :=
    certify (natCast_mem _ _) cone.zero_mem cone.zero_mem q
  rw [val_add] at b
  have c := real_mem (sub_nonneg.mpr hu')
  rw [map_sub,map_one] at c
  have v := cone.add_mem (cone.mul_mem c a) (cone.mul_mem (real_mem hu) b)
  rw [block,block,val_row hr he hh,val_row hr he (show h ≤ 5 by omega)]
  have z : degree r e - h = degree r e - (h+1) + 1 := by unfold degree; omega
  rw [z,pow_succ]
  convert cone.mul_mem (cone.pow_mem (real_mem hu) (degree r e-(h+1)))
      (cone.mul_mem (cone.pow_mem (base_mem r e) 2) v) using 1
  ring

def lastSix (k : ℕ) (u : ℝ) :=
  block k u 5 + block k u 4 + block k u 3 + block k u 2 + block k u 1 + block k u 0

lemma last_even {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    lastSix (degree r 0) u ∈ cone := by
  obtain ⟨a,b,c,d,e,f⟩ := check_0
  have he : 0 ≤ 1 := by decide
  have v := two (h:=1) hu hu' hr he (by decide) b c
  have w := cone.add_mem (cone.add_mem (one hu hr he (by decide : 5 ≤ 5) f)
    (one hu hr he (by decide : 4 ≤ 5) e)) (one hu hr he (by decide : 3 ≤ 5) d)
  rw [lastSix,add_assoc _ (block _ _ 2)]
  exact cone.add_mem (cone.add_mem w v) (one hu hr he (by decide : 0 ≤ 5) a)

lemma last_odd {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    lastSix (degree r 1) u ∈ cone := by
  obtain ⟨a,b,c,d,e,f⟩ := check_1
  have he : 1 ≤ 1 := by decide
  have v := two (h:=0) hu hu' hr he (by decide) a b
  have w := two (h:=2) hu hu' hr he (by decide) c d
  have t := cone.add_mem (one hu hr he (by decide : 5 ≤ 5) f)
    (one hu hr he (by decide : 4 ≤ 5) e)
  rw [lastSix,add_assoc _ (block _ _ 3),add_assoc _ (block _ _ 1)]
  exact cone.add_mem (cone.add_mem t w) v

theorem last {k : ℕ} (hk : 14 ≤ k) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    lastSix k u ∈ cone := by
  have g : 1 ≤ k/2-6 := by omega
  have h : k = degree (k/2-6) 0 ∨ k = degree (k/2-6) 1 := by unfold degree; omega
  rcases h with a|a
  · rw [a]
    exact last_even g hu hu'
  · rw [a]
    exact last_odd g hu hu'

end Tail

end Turan

/- 7. The middle range. Polynomial expressions, their evaluation, and the sign tests in free parameters. -/
namespace Turan
open Finset

namespace Middle

def peak (h j : K) : K :=
  alpha+h+2*j

def origin (h j : K) : K :=
  h+2*j+3

def slope (h j : K) : K :=
  2*(h+j)^2+6*h+4*j+2+(2*h+j+1)*param

def gain (h j b : K) : K :=
  (origin h j-b)*slope h j

def lead (h j b : K) : K :=
  h*j*origin h j*(peak h j-b)

def scale (h j b : K) : K :=
  lead h j b * (param+2*j) * (param+2*j+2)

def thin (h j : K) : K :=
  2*(h-1)*j

def wide (j : K) : K :=
  4*j*j

def gate (B z : K) : K :=
  B+3*z*(z+2)

def fall (h z : K) : K :=
  (h+1-z)*(h-z)

def jump (h j z : K) : K :=
  (peak h j-1+z)*(peak h j+z)

def edge (h j z : K) : K :=
  fall h z * jump h j z

def back (j z : K) : K :=
  (j-z)*(alpha+j-z-1)*(alpha+2*j-2*z-1)*(alpha+2*j-2*z-3)

def flux (h j z : K) : K :=
  edge h j z * back j z

def hit (h j z : K) : K :=
  fall h z * jump h j (-z)

def cross (h j z : K) : K :=
  (peak h j - 1 + z) * (h+1-z)

def cost (h j z : K) : K :=
  2*(h+j+1)*(alpha+(h+j)-1)*cross h j z*cross h j (-z) -
    (h+j)*(alpha+(h+j))*(hit h j z+hit h j (-z))

def interior (h j z b B : K) : K :=
  cost h j z * scale h j b * gate B z * gate B (-z) -
    B*gain h j b*((1+z)*flux h j z*gate B (-z)+(1-z)*flux h j (-z)*gate B z)

def shortOne (h j : K) : K :=
  h*(h-1)*(peak h j+1)*(j-1)*(alpha+j-2)*(param+2*j-2)

def firstQ (h j b B : K) : K :=
  (cost h j 1 * flux h j (-3) + cost h j 3 * flux h j 1) *
    (B+45) * (h*j*origin h j*(param+2*j+2)) * (1+b*(peak h j-2)) -
    4*flux h j 3*shortOne h j*(1+b*(peak h j-1))*B*gain h j b

def shortCap (h j r : K) : K :=
  fall h r * (peak h j+h-2) * back j r

def endBack0 (h j : K) : K :=
  (2*h+1)*(2*h)*(alpha+2*j)*(h+j)*(alpha+(h+j)-1)

def endBack1 (h j : K) : K :=
  (2*h+2)*(2*h+1)*(alpha+2*j-2)*(h+j+1)

def endCost0 (h j : K) : K :=
  2*(h+j+1)*(alpha+(h+j)-1)*(alpha+2*j-1)*(2*h+1) -
    (h+j)*(alpha+(h+j))*(2*h+1)*(2*h)*(alpha+2*(h+j))

def endCost1 (h j : K) : K :=
  -((h+j)*(2*h+2)*(2*h+1)*(alpha+2*(h+j)))

def cap (h j r b y c : K) : K :=
  (cost h j r*y*scale h j b + c*shortCap h j r*lead h j b*(param+2*j))*
    gate (thin h j) (-r) + (r-1)*flux h j (-r)*y*gain h j b*thin h j

def endQ0 (h j b : K) : K :=
  cap h j (h-2) b (endBack0 h j) (endCost0 h j)

def endQ1 (h j b : K) : K :=
  cap h j (h-1) b (endBack1 h j) (endCost1 h j)

end Middle

namespace Middle
namespace Formal
open Packed Packed.Expr

def eAlpha : Expr := var 3+3

section
variable {v : Fin 4 → K} (hp : v 3 = param)
include hp

lemma val_alpha : val v eAlpha = alpha := by
  rw [eAlpha,val_add,val_3,val_var,hp]
  rfl

lemma val_par : val v (var 3) = param := by rw [val_var,hp]

def peak (h j : Expr) : Expr :=
  eAlpha+h+2*j

lemma val_peak (h j : Expr) :
    val v (peak h j) = Middle.peak (val v h) (val v j) := by
  simp only [peak, Middle.peak, val_add, val_mul, val_2, val_alpha hp]

def origin (h j : Expr) : Expr :=
  h+2*j+3

omit hp in
lemma val_origin (h j : Expr) :
    val v (origin h j) = Middle.origin (val v h) (val v j) := by
  simp only [origin, Middle.origin, val_add, val_mul, val_2, val_3]

def slope (h j : Expr) : Expr :=
  2*(h+j)^2+6*h+4*j+2+(2*h+j+1)*(var 3)

lemma val_slope (h j : Expr) :
    val v (slope h j) = Middle.slope (val v h) (val v j) := by
  simp only [slope, Middle.slope, val_add, val_mul, val_pow, val_2, val_6, val_4, val_1, val_par hp]

def gain (h j b : Expr) : Expr :=
  (origin h j-b)*slope h j

lemma val_gain (h j b : Expr) :
    val v (gain h j b) = Middle.gain (val v h) (val v j) (val v b) := by
  simp only [gain, Middle.gain, val_sub, val_mul, val_origin, val_slope hp]

def lead (h j b : Expr) : Expr :=
  h*j*origin h j*(peak h j-b)

lemma val_lead (h j b : Expr) :
    val v (lead h j b) = Middle.lead (val v h) (val v j) (val v b) := by
  simp only [lead, Middle.lead, val_sub, val_mul, val_peak hp, val_origin]

def scale (h j b : Expr) : Expr :=
  lead h j b * ((var 3)+2*j) * ((var 3)+2*j+2)

lemma val_scale (h j b : Expr) :
    val v (scale h j b) = Middle.scale (val v h) (val v j) (val v b) := by
  simp only [scale, Middle.scale, val_add, val_mul, val_2, val_par hp, val_lead hp]

def thin (h j : Expr) : Expr :=
  2*(h-1)*j

omit hp in
lemma val_thin (h j : Expr) :
    val v (thin h j) = Middle.thin (val v h) (val v j) := by
  simp only [thin, Middle.thin, val_sub, val_mul, val_2, val_1]

def wide (j : Expr) : Expr :=
  4*j*j

omit hp in
lemma val_wide (j : Expr) :
    val v (wide j) = Middle.wide (val v j) := by
  simp only [wide, Middle.wide, val_mul, val_4]

def gate (B z : Expr) : Expr :=
  B+3*z*(z+2)

omit hp in
lemma val_gate (B z : Expr) :
    val v (gate B z) = Middle.gate (val v B) (val v z) := by
  simp only [gate, Middle.gate, val_add, val_mul, val_3, val_2]

def fall (h z : Expr) : Expr :=
  (h+1-z)*(h-z)

omit hp in
lemma val_fall (h z : Expr) :
    val v (fall h z) = Middle.fall (val v h) (val v z) := by
  simp only [fall, Middle.fall, val_add, val_sub, val_mul, val_1]

def jump (h j z : Expr) : Expr :=
  (peak h j-1+z)*(peak h j+z)

lemma val_jump (h j z : Expr) :
    val v (jump h j z) = Middle.jump (val v h) (val v j) (val v z) := by
  simp only [jump, Middle.jump, val_add, val_sub, val_mul, val_1, val_peak hp]

def edge (h j z : Expr) : Expr :=
  fall h z * jump h j z

lemma val_edge (h j z : Expr) :
    val v (edge h j z) = Middle.edge (val v h) (val v j) (val v z) := by
  simp only [edge, Middle.edge, val_mul, val_fall, val_jump hp]

def back (j z : Expr) : Expr :=
  (j-z)*(eAlpha+j-z-1)*(eAlpha+2*j-2*z-1)*(eAlpha+2*j-2*z-3)

lemma val_back (j z : Expr) :
    val v (back j z) = Middle.back (val v j) (val v z) := by
  simp only [back, Middle.back, val_add, val_sub, val_mul, val_1, val_2, val_3, val_alpha hp]

def flux (h j z : Expr) : Expr :=
  edge h j z * back j z

lemma val_flux (h j z : Expr) :
    val v (flux h j z) = Middle.flux (val v h) (val v j) (val v z) := by
  simp only [flux, Middle.flux, val_mul, val_edge hp, val_back hp]

def hit (h j z : Expr) : Expr :=
  fall h z * jump h j (0-z)

lemma val_hit (h j z : Expr) :
    val v (hit h j z) = Middle.hit (val v h) (val v j) (val v z) := by
  simp only [hit, Middle.hit, val_sub, val_mul, val_0, val_fall, val_jump hp, zero_sub]

def cross (h j z : Expr) : Expr :=
  (peak h j - 1 + z) * (h+1-z)

lemma val_cross (h j z : Expr) :
    val v (cross h j z) = Middle.cross (val v h) (val v j) (val v z) := by
  simp only [cross, Middle.cross, val_add, val_sub, val_mul, val_1, val_peak hp]

def cost (h j z : Expr) : Expr :=
  2*(h+j+1)*(eAlpha+(h+j)-1)*cross h j z*cross h j (0-z) -
    (h+j)*(eAlpha+(h+j))*(hit h j z+hit h j (0-z))

lemma val_cost (h j z : Expr) :
    val v (cost h j z) = Middle.cost (val v h) (val v j) (val v z) := by
  simp only [cost, Middle.cost, val_add, val_sub, val_mul, val_2, val_1, val_0, val_alpha hp, val_hit hp, val_cross hp, zero_sub]

def interior (h j z b B : Expr) : Expr :=
  cost h j z * scale h j b * gate B z * gate B (0-z) -
    B*gain h j b*((1+z)*flux h j z*gate B (0-z)+(1-z)*flux h j (0-z)*gate B z)

lemma val_interior (h j z b B : Expr) :
    val v (interior h j z b B) = Middle.interior (val v h) (val v j) (val v z) (val v b) (val v B) := by
  simp only [interior, Middle.interior, val_add, val_sub, val_mul, val_0, val_1, val_gain hp, val_scale hp, val_gate, val_flux hp, val_cost hp, zero_sub]

def shortOne (h j : Expr) : Expr :=
  h*(h-1)*(peak h j+1)*(j-1)*(eAlpha+j-2)*((var 3)+2*j-2)

lemma val_shortOne (h j : Expr) :
    val v (shortOne h j) = Middle.shortOne (val v h) (val v j) := by
  simp only [shortOne, Middle.shortOne, val_add, val_sub, val_mul, val_1, val_2, val_alpha hp, val_par hp, val_peak hp]

def firstQ (h j b B : Expr) : Expr :=
  (cost h j 1 * flux h j (0-3) + cost h j 3 * flux h j 1) *
    (B+45) * (h*j*origin h j*((var 3)+2*j+2)) * (1+b*(peak h j-2)) -
    4*flux h j 3*shortOne h j*(1+b*(peak h j-1))*B*gain h j b

lemma val_firstQ (h j b B : Expr) :
    val v (firstQ h j b B) = Middle.firstQ (val v h) (val v j) (val v b) (val v B) := by
  simp only [firstQ, Middle.firstQ, val_add, val_sub, val_mul, val_1, val_0, val_3, val_45, val_2, val_4, val_par hp, val_peak hp, val_origin, val_gain hp, val_flux hp, val_cost hp, val_shortOne hp, zero_sub]

def shortCap (h j r : Expr) : Expr :=
  fall h r * (peak h j+h-2) * back j r

lemma val_shortCap (h j r : Expr) :
    val v (shortCap h j r) = Middle.shortCap (val v h) (val v j) (val v r) := by
  simp only [shortCap, Middle.shortCap, val_add, val_sub, val_2, val_mul, val_peak hp, val_fall, val_back hp]

def endBack0 (h j : Expr) : Expr :=
  (2*h+1)*(2*h)*(eAlpha+2*j)*(h+j)*(eAlpha+(h+j)-1)

lemma val_endBack0 (h j : Expr) :
    val v (endBack0 h j) = Middle.endBack0 (val v h) (val v j) := by
  simp only [endBack0, Middle.endBack0, val_add, val_sub, val_mul, val_2, val_1, val_alpha hp]

def endBack1 (h j : Expr) : Expr :=
  (2*h+2)*(2*h+1)*(eAlpha+2*j-2)*(h+j+1)

lemma val_endBack1 (h j : Expr) :
    val v (endBack1 h j) = Middle.endBack1 (val v h) (val v j) := by
  simp only [endBack1, Middle.endBack1, val_add, val_sub, val_mul, val_2, val_1, val_alpha hp]

def endCost0 (h j : Expr) : Expr :=
  2*(h+j+1)*(eAlpha+(h+j)-1)*(eAlpha+2*j-1)*(2*h+1) -
    (h+j)*(eAlpha+(h+j))*(2*h+1)*(2*h)*(eAlpha+2*(h+j))

lemma val_endCost0 (h j : Expr) :
    val v (endCost0 h j) = Middle.endCost0 (val v h) (val v j) := by
  simp only [endCost0, Middle.endCost0, val_add, val_sub, val_mul, val_2, val_1, val_alpha hp]

def endCost1 (h j : Expr) : Expr :=
  0-(h+j)*(2*h+2)*(2*h+1)*(eAlpha+2*(h+j))

lemma val_endCost1 (h j : Expr) :
    val v (endCost1 h j) = Middle.endCost1 (val v h) (val v j) := by
  simp only [endCost1, Middle.endCost1, val_add, val_sub, val_mul, val_0, val_2, val_1, val_alpha hp, zero_sub]

def cap (h j r b y c : Expr) : Expr :=
  (cost h j r*y*scale h j b + c*shortCap h j r*lead h j b*((var 3)+2*j))*
    gate (thin h j) (0-r) + (r-1)*flux h j (0-r)*y*gain h j b*thin h j

lemma val_cap (h j r b y c : Expr) :
    val v (cap h j r b y c) = Middle.cap (val v h) (val v j) (val v r) (val v b) (val v y) (val v c) := by
  simp only [cap, Middle.cap, val_add, val_sub, val_mul, val_2, val_0, val_1, val_par hp, val_gain hp, val_lead hp, val_scale hp, val_thin, val_gate, val_flux hp, val_cost hp, val_shortCap hp, zero_sub]

def endQ0 (h j b : Expr) : Expr :=
  cap h j (h-2) b (endBack0 h j) (endCost0 h j)

lemma val_endQ0 (h j b : Expr) :
    val v (endQ0 h j b) = Middle.endQ0 (val v h) (val v j) (val v b) := by
  simp only [endQ0, Middle.endQ0, val_sub, val_2, val_endBack0 hp, val_endCost0 hp, val_cap hp]

def endQ1 (h j b : Expr) : Expr :=
  cap h j (h-1) b (endBack1 h j) (endCost1 h j)

lemma val_endQ1 (h j b : Expr) :
    val v (endQ1 h j b) = Middle.endQ1 (val v h) (val v j) (val v b) := by
  simp only [endQ1, Middle.endQ1, val_sub, val_1, val_endBack1 hp, val_endCost1 hp, val_cap hp]

end
end Formal
end Middle

namespace Middle
open Packed Packed.Expr
namespace Formal

def inA (b : ℕ) : Expr :=
  interior (var 2+2+1+var 0) (var 2+2+1+var 0+var 1) (var 2+2) (num b) (thin (var 2+2+1+var 0) (var 2+2+1+var 0+var 1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma inA_test : check (inA 0) 150 = true ∧ check (inA 1) 150 = true :=
  by decide +kernel

def inB (b : ℕ) : Expr :=
  interior (var 2+2+var 0+var 1+var 0) (var 2+2+var 0+var 1) (var 2+2+var 0) (num b) (thin (var 2+2+var 0+var 1+var 0) (var 2+2+var 0+var 1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma inB_test : check (inB 0) 150 = true ∧ check (inB 1) 150 = true :=
  by decide +kernel

def inC (b : ℕ) : Expr :=
  interior (var 2+2+var 0+var 1+(var 2+1+var 0)) (var 2+2+var 0+var 1) (var 2+2) (num b) (thin (var 2+2+var 0+var 1+(var 2+1+var 0)) (var 2+2+var 0+var 1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma inC_test : check (inC 0) 150 = true ∧ check (inC 1) 150 = true :=
  by decide +kernel

def inD (b : ℕ) : Expr :=
  interior (2*(var 2+2+var 1)+var 0) (var 2+2+var 1) (var 2+2) (num b) (wide (var 2+2+var 1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma inD_test : check (inD 0) 150 = true ∧ check (inD 1) 150 = true :=
  by decide +kernel

def oddA (b : ℕ) : Expr :=
  firstQ (6+num b+2*var 0) (4+var 0+var 1) (num b) (thin (6+num b+2*var 0) (4+var 0+var 1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma oddA_test : check (oddA 0) 150 = true ∧ check (oddA 1) 150 = true :=
  by decide +kernel

def oddB (b : ℕ) : Expr :=
  firstQ (2*(4+var 1)+var 0) (4+var 1) (num b) (wide (4+var 1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma oddB_test : check (oddB 0) 150 = true ∧ check (oddB 1) 150 = true :=
  by decide +kernel

def oddC (b : ℕ) : Expr :=
  firstQ (11+var 0) (3) (num b) (wide (3))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma oddC_test : check (oddC 0) 150 = true ∧ check (oddC 1) 150 = true :=
  by decide +kernel

def topA (b : ℕ) : Expr :=
  endQ0 (6+var 0) (6+var 0+var 1) (num b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma topA_test : check (topA 0) 150 = true ∧ check (topA 1) 150 = true :=
  by decide +kernel

def topB (b : ℕ) : Expr :=
  endQ1 (6+var 0) (6+var 0+1+var 1) (num b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma topB_test : check (topB 0) 150 = true ∧ check (topB 1) 150 = true :=
  by decide +kernel

end Formal
end Middle

namespace Middle
open Packed Packed.Expr

lemma inA (x y z b : ℕ) (hb : b ≤ 1) :
    interior ↑(z+2+1+x : ℕ) ↑(z+2+1+x+y : ℕ) ↑(z+2 : ℕ) ↑b (thin ↑(z+2+1+x : ℕ) ↑(z+2+1+x+y : ℕ)) ∈ cone := by
  have hg : check (Formal.inA b) 150 = true := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact Formal.inA_test.1
    · exact Formal.inA_test.2
  have a := certify (natCast_mem cone x) (natCast_mem cone y) (natCast_mem cone z) hg
  have hp : (args ↑x ↑y ↑z) 3 = param := rfl
  have vx : val (args ↑x ↑y ↑z) (var 0) = ↑x := rfl
  have vy : val (args ↑x ↑y ↑z) (var 1) = ↑y := rfl
  have vz : val (args ↑x ↑y ↑z) (var 2) = ↑z := rfl
  simp only [Formal.inA, Formal.val_interior hp, Formal.val_thin, val_num, val_add, val_2, val_1, vx, vy, vz] at a
  push_cast
  exact a

lemma inB (x y z b : ℕ) (hb : b ≤ 1) :
    interior ↑(z+2+x+y+x : ℕ) ↑(z+2+x+y : ℕ) ↑(z+2+x : ℕ) ↑b (thin ↑(z+2+x+y+x : ℕ) ↑(z+2+x+y : ℕ)) ∈ cone := by
  have hg : check (Formal.inB b) 150 = true := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact Formal.inB_test.1
    · exact Formal.inB_test.2
  have a := certify (natCast_mem cone x) (natCast_mem cone y) (natCast_mem cone z) hg
  have hp : (args ↑x ↑y ↑z) 3 = param := rfl
  have vx : val (args ↑x ↑y ↑z) (var 0) = ↑x := rfl
  have vy : val (args ↑x ↑y ↑z) (var 1) = ↑y := rfl
  have vz : val (args ↑x ↑y ↑z) (var 2) = ↑z := rfl
  simp only [Formal.inB, Formal.val_interior hp, Formal.val_thin, val_num, val_add, val_2, vx, vy, vz] at a
  push_cast
  exact a

lemma inC (x y z b : ℕ) (hb : b ≤ 1) :
    interior ↑(z+2+x+y+(z+1+x) : ℕ) ↑(z+2+x+y : ℕ) ↑(z+2 : ℕ) ↑b (thin ↑(z+2+x+y+(z+1+x) : ℕ) ↑(z+2+x+y : ℕ)) ∈ cone := by
  have hg : check (Formal.inC b) 150 = true := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact Formal.inC_test.1
    · exact Formal.inC_test.2
  have a := certify (natCast_mem cone x) (natCast_mem cone y) (natCast_mem cone z) hg
  have hp : (args ↑x ↑y ↑z) 3 = param := rfl
  have vx : val (args ↑x ↑y ↑z) (var 0) = ↑x := rfl
  have vy : val (args ↑x ↑y ↑z) (var 1) = ↑y := rfl
  have vz : val (args ↑x ↑y ↑z) (var 2) = ↑z := rfl
  simp only [Formal.inC, Formal.val_interior hp, Formal.val_thin, val_num, val_add, val_2, val_1, vx, vy, vz] at a
  push_cast
  exact a

lemma inD (x y z b : ℕ) (hb : b ≤ 1) :
    interior ↑(2*(z+2+y)+x : ℕ) ↑(z+2+y : ℕ) ↑(z+2 : ℕ) ↑b (wide ↑(z+2+y : ℕ)) ∈ cone := by
  have hg : check (Formal.inD b) 150 = true := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact Formal.inD_test.1
    · exact Formal.inD_test.2
  have a := certify (natCast_mem cone x) (natCast_mem cone y) (natCast_mem cone z) hg
  have hp : (args ↑x ↑y ↑z) 3 = param := rfl
  have vx : val (args ↑x ↑y ↑z) (var 0) = ↑x := rfl
  have vy : val (args ↑x ↑y ↑z) (var 1) = ↑y := rfl
  have vz : val (args ↑x ↑y ↑z) (var 2) = ↑z := rfl
  simp only [Formal.inD, Formal.val_interior hp, Formal.val_wide, val_num, val_add, val_mul, val_2, vx, vy, vz] at a
  push_cast
  exact a

lemma oddA (x y b : ℕ) (hb : b ≤ 1) :
    firstQ ↑(6+b+2*x : ℕ) ↑(4+x+y : ℕ) ↑b (thin ↑(6+b+2*x : ℕ) ↑(4+x+y : ℕ)) ∈ cone := by
  have hg : check (Formal.oddA b) 150 = true := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact Formal.oddA_test.1
    · exact Formal.oddA_test.2
  have a := certify (natCast_mem cone x) (natCast_mem cone y) cone.zero_mem hg
  have hp : (args ↑x ↑y 0) 3 = param := rfl
  have vx : val (args ↑x ↑y 0) (var 0) = ↑x := rfl
  have vy : val (args ↑x ↑y 0) (var 1) = ↑y := rfl
  simp only [Formal.oddA, Formal.val_firstQ hp, Formal.val_thin, val_num, val_add, val_mul, val_6, val_2, val_4, vx, vy] at a
  push_cast
  exact a

lemma oddB (x y b : ℕ) (hb : b ≤ 1) :
    firstQ ↑(2*(4+y)+x : ℕ) ↑(4+y : ℕ) ↑b (wide ↑(4+y : ℕ)) ∈ cone := by
  have hg : check (Formal.oddB b) 150 = true := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact Formal.oddB_test.1
    · exact Formal.oddB_test.2
  have a := certify (natCast_mem cone x) (natCast_mem cone y) cone.zero_mem hg
  have hp : (args ↑x ↑y 0) 3 = param := rfl
  have vx : val (args ↑x ↑y 0) (var 0) = ↑x := rfl
  have vy : val (args ↑x ↑y 0) (var 1) = ↑y := rfl
  simp only [Formal.oddB, Formal.val_firstQ hp, Formal.val_wide, val_num, val_add, val_mul, val_2, val_4, vx, vy] at a
  push_cast
  exact a

lemma oddC (x b : ℕ) (hb : b ≤ 1) :
    firstQ ↑(11+x : ℕ) ↑(3 : ℕ) ↑b (wide ↑(3 : ℕ)) ∈ cone := by
  have hg : check (Formal.oddC b) 150 = true := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact Formal.oddC_test.1
    · exact Formal.oddC_test.2
  have a := certify (natCast_mem cone x) cone.zero_mem cone.zero_mem hg
  have hp : (args ↑x 0 0) 3 = param := rfl
  have vx : val (args ↑x 0 0) (var 0) = ↑x := rfl
  simp only [Formal.oddC, Formal.val_firstQ hp, Formal.val_wide, val_num, val_add, val_11, val_3, vx] at a
  push_cast
  exact a

lemma topA (x y b : ℕ) (hb : b ≤ 1) :
    endQ0 ↑(6+x : ℕ) ↑(6+x+y : ℕ) ↑b ∈ cone := by
  have hg : check (Formal.topA b) 150 = true := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact Formal.topA_test.1
    · exact Formal.topA_test.2
  have a := certify (natCast_mem cone x) (natCast_mem cone y) cone.zero_mem hg
  have hp : (args ↑x ↑y 0) 3 = param := rfl
  have vx : val (args ↑x ↑y 0) (var 0) = ↑x := rfl
  have vy : val (args ↑x ↑y 0) (var 1) = ↑y := rfl
  simp only [Formal.topA, Formal.val_endQ0 hp, val_num, val_add, val_6, vx, vy] at a
  push_cast
  exact a

lemma topB (x y b : ℕ) (hb : b ≤ 1) :
    endQ1 ↑(6+x : ℕ) ↑(6+x+1+y : ℕ) ↑b ∈ cone := by
  have hg : check (Formal.topB b) 150 = true := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact Formal.topB_test.1
    · exact Formal.topB_test.2
  have a := certify (natCast_mem cone x) (natCast_mem cone y) cone.zero_mem hg
  have hp : (args ↑x ↑y 0) 3 = param := rfl
  have vx : val (args ↑x ↑y 0) (var 0) = ↑x := rfl
  have vy : val (args ↑x ↑y 0) (var 1) = ↑y := rfl
  simp only [Formal.topB, Formal.val_endQ1 hp, val_num, val_add, val_6, val_1, vx, vy] at a
  push_cast
  exact a

end Middle

namespace Middle

/-- At h=2j take the second polynomial, a choice allowed by cancellation. -/
def widthB (h j : ℕ) : K := if h < 2*j then thin h j else wide j

lemma bsmall (h : ℕ) : h%2 ≤ 1 := by omega

lemma solo {h j z : ℕ} (hz : 2 ≤ z) (hzj : z ≤ j) (hzh : z < h) :
    interior h j z (h%2:ℕ) (widthB h j) ∈ cone := by
  rw [widthB]
  split
  · rename_i m
    by_cases hj : h ≤ j
    · have v := inA (h-z-1) (j-h) (z-2) _ (bsmall h)
      rw [show z-2+2=z by omega,show z+1+(h-z-1)=h by omega,show h+(j-h)=j by omega] at v
      exact v
    by_cases r : h-j+2 ≤ z
    · have v := inB (h-j) (j-z) (z-2-(h-j)) _ (bsmall h)
      rw [show z-2-(h-j)+2+(h-j)=z by omega,show z+(j-z)=j by omega,show j+(h-j)=h by omega] at v
      exact v
    · let x := h-j-(z-1)
      have v := inC x (j-z-x) (z-2) _ (bsmall h)
      rw [show z-2+2=z by omega,show z+x+(j-z-x)=j by dsimp [x]; omega,
        show j+(z-2+1+x)=h by dsimp [x]; omega] at v
      exact v
  · have v := inD (h-2*j) (j-z) (z-2) _ (bsmall h)
    rw [show z-2+2=z by omega,show z+(j-z)=j by omega,show 2*j+(h-2*j)=h by omega] at v
    exact v

lemma first_sign {h j : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j) (hk : 14 ≤ h+j) :
    firstQ h j (h%2:ℕ) (widthB h j) ∈ cone := by
  rw [widthB]
  split
  · have v := oddA (h/2-3) (j-(h/2+1)) _ (bsmall h)
    rw [show 6+h%2+2*(h/2-3)=h by omega,show 4+(h/2-3)+(j-(h/2+1))=j by omega] at v
    exact v
  · by_cases h3 : j = 3
    · have v := oddC (h-11) _ (bsmall h)
      rw [show 11+(h-11)=h by omega,← h3] at v
      exact v
    · have v := oddB (h-2*j) (j-4) _ (bsmall h)
      rw [show 4+(j-4)=j by omega,show 2*j+(h-2*j)=h by omega] at v
      exact v

lemma last_sign0 {h j : ℕ} (hh : 6 ≤ h) (hj : h ≤ j) : endQ0 h j (h%2:ℕ) ∈ cone := by
  have v := topA (h-6) (j-h) _ (bsmall h)
  rw [show 6+(h-6)=h by omega,show h+(j-h)=j by omega] at v
  exact v

lemma last_sign1 {h j : ℕ} (hh : 6 ≤ h) (hj : h+1 ≤ j) : endQ1 h j (h%2:ℕ) ∈ cone := by
  have v := topB (h-6) (j-(h+1)) _ (bsmall h)
  rw [show 6+(h-6)=h by omega,show h+1+(j-(h+1))=j by omega] at v
  exact v

end Middle

end Turan

/- 8. Symmetrization of the convolution and an exact telescoping correction. -/
namespace Turan
open Finset

namespace Middle

def strip (n i : ℕ) : K :=
  2^i * rise alpha (n+2*i) / ((i.factorial:K)*odds alpha i*odds alpha (2*i))

def wt (k i : ℕ) : K :=
  if 2*i ≤ k+1 then strip (k-1) i / ((k+1-2*i).factorial:K) else 0

def mass (k i l : ℕ) : K :=
  rise alpha (k-1)*rise alpha k * wt k i * wt k l

lemma mass_swap (k i l : ℕ) : mass k l i = mass k i l := by unfold mass; ring

lemma wt_zero {k i : ℕ} (h : k+1 < 2*i) : wt k i = 0 :=
  if_neg (not_le.mpr h)

lemma mass_zero {k i l : ℕ} (h : k+1 < 2*i ∨ k+1 < 2*l) : mass k i l = 0 := by
  rcases h with h|h <;> simp [mass,wt_zero h]

lemma strip_succ (n i : ℕ) :
    strip (n+1) i = strip n i * (alpha+n+2*i) := by
  rw [strip,strip,show n+1+2*i=n+2*i+1 by omega,rise_succ]
  push_cast
  ring

lemma full_coeff {n i : ℕ} (h : 2*i ≤ n) : coeff n i =
    ((n.factorial:K)*rise alpha n)*(strip n i / ((n-2*i).factorial:K)) := by
  have a := bare_identity alpha h
  have b : bare alpha n i = rise alpha n*rise alpha (n+2*i) /
      (odds alpha i*odds alpha (2*i)) := by
    rw [eq_div_iff (mul_ne_zero (odds_ne _) (odds_ne _)),mul_comm,← a]
  rw [coeff_eq h,strip,b]
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma fact_fall {n i : ℕ} (hn : 2*i ≤ n) :
    ((n+1-2*i).factorial:K) = ((n:K)+1-2*i)*((n-2*i).factorial:K) := by
  rw [show n+1-2*i=n-2*i+1 by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub hn,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma wt_down {k i : ℕ} (h : 2*i ≤ k) :
    wt k i * ((k:K)+1-2*i) = strip (k-1) i / ((k-2*i).factorial:K) := by
  rw [wt,if_pos (by omega),div_mul_eq_mul_div,div_eq_div_iff (fact_ne _) (fact_ne _),
      fact_fall h,mul_assoc]

lemma nat_pre {k : ℕ} (hk : 1 ≤ k) : ((k-1:ℕ):K) = (k:K)-1 := by
  rw [Nat.cast_sub hk,Nat.cast_one]

lemma at_bound {k i : ℕ} (h : 2*i=k+1) : (k:K)+1-2*i=0 := by
  have e := congrArg (fun q : ℕ => (q:K)) h
  push_cast at e
  exact sub_eq_zero.mpr e.symm

lemma wt_low {k : ℕ} (hk : 1 ≤ k) (i : ℕ) : coeff (k-1) i =
    ((k-1).factorial:K)*rise alpha (k-1) *
      (wt k i * (((k:K)+1-2*i)*((k:K)-2*i))) := by
  by_cases h : 2*i ≤ k-1
  · have a := fact_fall h
    rw [Nat.sub_add_cancel hk,nat_pre hk,sub_add_cancel] at a
    rw [full_coeff h,← mul_assoc (wt k i),wt_down (by omega)]
    congr 1
    rw [div_mul_eq_mul_div,div_eq_div_iff (fact_ne _) (fact_ne _),a,mul_assoc]
  rw [coeff_zero (by omega)]
  rcases (show k+1 < 2*i ∨ 2*i=k+1 ∨ 2*i=k by omega) with z|z|z
  · simp [wt_zero z]
  · simp [at_bound z]
  · have e : (2:K)*i=k := by exact_mod_cast z
    simp [e]

lemma wt_mid {k : ℕ} (hk : 1 ≤ k) (i : ℕ) : coeff k i =
    (k.factorial:K)*rise alpha k *
      (wt k i * ((alpha+k+2*i-1)*((k:K)+1-2*i))) := by
  by_cases h : 2*i ≤ k
  · have e := strip_succ (k-1) i
    rw [Nat.sub_add_cancel hk,nat_pre hk] at e
    rw [full_coeff h,e,mul_left_comm (wt k i),wt_down h]
    ring
  rw [coeff_zero (by omega)]
  rcases (show k+1 < 2*i ∨ 2*i=k+1 by omega) with z|z
  · simp [wt_zero z]
  · simp [at_bound z]

lemma wt_high {k : ℕ} (hk : 1 ≤ k) (i : ℕ) : coeff (k+1) i =
    ((k+1).factorial:K)*rise alpha (k+1) *
      (wt k i * ((alpha+k+2*i-1)*(alpha+k+2*i))) := by
  by_cases h : 2*i ≤ k+1
  · have e := strip_succ (k-1) i
    rw [Nat.sub_add_cancel hk,nat_pre hk] at e
    rw [full_coeff h,wt,if_pos h,strip_succ,e]
    ring
  simp [coeff_zero (not_le.mp h),wt_zero (not_le.mp h)]

end Middle

namespace Middle

def delta (k i l : ℕ) : K :=
  ((k:K)+1)^2 * (coeff k i * coeff k l) - (k:K)^2 * (coeff (k-1) i * coeff (k+1) l)

def pref (k : ℕ) : K := ((k:K)+1)*(k.factorial:K)^2

lemma pref_mem (k : ℕ) : pref k ∈ cone :=
  cone.mul_mem (cone.add_mem (natCast_mem _ _) cone.one_mem) (cone.pow_mem (natCast_mem _ _) _)

def gap (i l : ℕ) : K := (i:K)-l

lemma gap_swap (i l : ℕ) : gap l i = -gap i l := (neg_sub _ _).symm

lemma delta_diag (k j : ℕ) : diag j (delta k) = row k j := by
  unfold delta
  rw [diag_sub,diag_mul,diag_mul]
  rfl

lemma equations {h j i l : ℕ} (hij : i+l=j) :
    (h:K)+1-gap i l = ((h+j:ℕ):K)+1-2*i ∧
    (h:K)-gap i l = ((h+j:ℕ):K)-2*i ∧
    peak h j + gap i l = alpha + ((h+j:ℕ):K)+2*i ∧
    peak h j - 1 + gap i l = alpha + ((h+j:ℕ):K)+2*i-1 := by
  subst j
  unfold peak gap
  push_cast
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

lemma m_low {h j i l : ℕ} (hk : 1 ≤ h+j) (hij : i+l=j) :
    coeff (h+j-1) i = ((h+j-1).factorial:K)*rise alpha (h+j-1) *
      (wt (h+j) i * fall h (gap i l)) := by
  obtain ⟨a,b,_⟩ := equations (h:=h) hij
  rw [wt_low hk,fall,a,b]

lemma m_mid {h j i l : ℕ} (hk : 1 ≤ h+j) (hij : i+l=j) :
    coeff (h+j) i = ((h+j).factorial:K)*rise alpha (h+j) *
      (wt (h+j) i * cross h j (gap i l)) := by
  obtain ⟨a,_,_,d⟩ := equations (h:=h) hij
  rw [wt_mid hk,cross,a,d]

lemma m_high {h j i l : ℕ} (hk : 1 ≤ h+j) (hij : i+l=j) :
    coeff (h+j+1) i = ((h+j+1).factorial:K)*rise alpha (h+j+1) *
      (wt (h+j) i * jump h j (gap i l)) := by
  obtain ⟨_,_,c,d⟩ := equations (h:=h) hij
  rw [wt_high hk,jump,d,c]

lemma fact_prev {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial:K) = (k:K) * ((k-1).factorial:K) := by
  have h := Nat.factorial_succ (k-1)
  rw [Nat.sub_add_cancel hk] at h
  exact_mod_cast h

lemma rise_prev {k : ℕ} (hk : 1 ≤ k) :
    rise alpha k = rise alpha (k-1) * (alpha+k-1) := by
  have a := rise_succ alpha (k-1)
  rw [Nat.sub_add_cancel hk,nat_pre hk,← add_sub_assoc] at a
  exact a

def halfCost (h j z : K) :=
  (h+j+1)*(alpha+(h+j)-1)*cross h j z*cross h j (-z) -
  (h+j)*(alpha+(h+j))*hit h j z

set_option maxHeartbeats 600000 in
lemma delta_formula {h j i l : ℕ} (hk : 1 ≤ h+j) (hij : i+l=j) :
    delta (h+j) i l =
      pref (h+j) * (mass (h+j) i l * halfCost h j (gap i l)) := by
  have hji : l+i=j := by omega
  rw [delta,m_mid hk hij,m_mid hk hji,m_low hk hij,m_high hk hji,gap_swap i l]
  unfold pref mass halfCost hit
  rw [Nat.factorial_succ,Nat.cast_mul,rise_succ,rise_prev hk,fact_prev hk]
  push_cast
  ring

lemma row_formula {h j : ℕ} (hk : 1 ≤ h+j) :
    2 * row (h+j) j = pref (h+j) *
    diag j (fun i l => mass (h+j) i l * cost h j (gap i l)) := by
  rw [two_mul,← delta_diag]
  calc
    _ = diag j (fun i l => delta (h+j) i l + delta (h+j) l i) := by
      rw [diag_add,diag_flip]
    _ = _ := by
      rw [← diag_mul]
      apply diag_congr
      intro i l hij
      rw [delta_formula hk hij,delta_formula hk (show l+i=j by omega),mass_swap _ i l,
        gap_swap i l,halfCost,halfCost,cost,neg_neg]
      ring

end Middle

namespace Middle

def denom (i : ℕ) : K := (i.factorial:K)*odds alpha i*odds alpha (2*i)
def pivot (i : ℕ) : K :=
  2*((i:K)+1)*(alpha+2*i+1)*(alpha+4*i+1)*(alpha+4*i+3)

lemma denom_ne (i : ℕ) : denom i ≠ 0 :=
  mul_ne_zero (mul_ne_zero (fact_ne _) (odds_ne _)) (odds_ne _)

lemma denom_up (i : ℕ) : 2 * denom (i+1) = denom i * pivot i := by
  have e (n : ℕ) : odds alpha (n+1) = odds alpha n * (alpha+(2*n+1)) :=
    prod_range_succ _ _
  rw [denom,denom,pivot,e,show 2*(i+1)=2*i+1+1 by omega,e,e,Nat.factorial_succ]
  push_cast
  ring

lemma strip_pivot {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    strip (k-1) (i+1) * pivot i =
      4 * strip (k-1) i * ((alpha+k+2*i-1)*(alpha+k+2*i)) := by
  have a : rise alpha (k-1+2*(i+1)) =
      rise alpha (k-1+2*i) * ((alpha+k+2*i-1)*(alpha+k+2*i)) := by
    rw [show k-1+2*(i+1)=k-1+2*i+1+1 by omega,rise_succ,rise_succ]
    push_cast
    rw [nat_pre hk]
    ring
  change (2^(i+1)*rise alpha (k-1+2*(i+1))/denom (i+1))*pivot i =
    4*(2^i*rise alpha (k-1+2*i)/denom i)*_
  rw [a,pow_succ,div_mul_eq_mul_div,← mul_div_assoc,div_mul_eq_mul_div,
    div_eq_div_iff (denom_ne _) (denom_ne _)]
  calc
    _ = (2:K)^i*2*rise alpha (k-1+2*i)*((alpha+k+2*i-1)*(alpha+k+2*i))*
        (denom i*pivot i) := by ring
    _ = _ := by rw [← denom_up]; ring

lemma wt_pivot {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    wt k (i+1) * pivot i =
      4 * wt k i * ((((k:K)+1-2*i)*((k:K)-2*i))*((alpha+k+2*i-1)*(alpha+k+2*i))) := by
  by_cases h : 2*i ≤ k-1
  · have a := fact_fall h
    rw [Nat.sub_add_cancel hk,nat_pre hk,sub_add_cancel] at a
    have b : wt k i * (((k:K)+1-2*i)*((k:K)-2*i)) =
        strip (k-1) i / ((k-1-2*i).factorial:K) := by
      rw [← mul_assoc,wt_down (by omega),div_mul_eq_mul_div,
        div_eq_div_iff (fact_ne _) (fact_ne _),a,mul_assoc]
    rw [wt,if_pos (by omega),show k+1-2*(i+1)=k-1-2*i by omega,
      div_mul_eq_mul_div,strip_pivot hk,mul_assoc 4 (wt k i),
      ← mul_assoc (wt k i),b]
    ring
  rw [wt_zero (k:=k) (i:=i+1) (by omega),zero_mul]
  rcases (show k+1 < 2*i ∨ 2*i=k+1 ∨ 2*i=k by omega) with z|z|z
  · simp [wt_zero z]
  · simp [at_bound z]
  · have e : (2:K)*i=k := by exact_mod_cast z
    simp [e]

lemma wt_edge {h j i l : ℕ} (hk : 1 ≤ h+j) (hij : i+l=j) :
    wt (h+j) (i+1) * pivot i =
    4 * wt (h+j) i * edge h j (gap i l) := by
  obtain ⟨a,b,c,d⟩ := equations (h:=h) hij
  rw [wt_pivot hk,edge,fall,jump,a,b,d,c]

lemma back_pivot (i l : ℕ) :
    back (i+(l+1):ℕ) (gap i (l+1)) = pivot l := by
  unfold back pivot gap
  push_cast
  ring

lemma balance {h j i l : ℕ} (hk : 1 ≤ h+j) (hij : i+(l+1)=j) :
    mass (h+j) i (l+1)*flux h j (gap i (l+1)) =
    mass (h+j) l (i+1)*flux h j (gap l (i+1)) := by
  have hji : l+(i+1)=j := by omega
  have a := back_pivot i l
  have b := back_pivot l i
  rw [hij] at a
  rw [hji] at b
  rw [flux,flux,a,b,mass,mass]
  apply mul_left_cancel₀ (show (4:K) ≠ 0 by norm_num)
  calc
    _ = rise alpha (h+j-1)*rise alpha (h+j) *
      (4*wt (h+j) i * edge h j (gap i (l+1))) *
      (wt (h+j) (l+1)*pivot l) := by ring
    _ = _ := by rw [← wt_edge hk hij,wt_edge hk hji]; ring

end Middle

namespace Middle

def bill (h j B z : K) := (1+z)*flux h j z / gate B z

def adjust (h j b B z : K) := cost h j z -
  B*gain h j b/scale h j b * (bill h j B z + bill h j B (-z))

def entry (h j i l : ℕ) := mass (h+j) i l *
  adjust h j (h%2:ℕ) (widthB h j) (gap i l)

lemma cost_swap (h j z : K) : cost h j (-z) = cost h j z := by
  rw [cost,cost,neg_neg]
  ring

lemma entry_swap (h j i l : ℕ) : entry h j l i = entry h j i l := by
  rw [entry,entry,mass_swap _ i l,gap_swap i l,adjust,adjust,cost_swap,neg_neg,
    add_comm (bill _ _ _ (-gap i l))]

def current (h j i l : ℕ) := mass (h+j) i l * bill h j (widthB h j) (gap i l)

lemma reverse_gate (B z : K) : gate B (-z-2) = gate B z := by
  rw [gate,gate]
  ring

lemma cycle {h j i l : ℕ} (hk : 1 ≤ h+j) (hij : i+(l+1)=j) :
    current h j i (l+1) + current h j l (i+1) = 0 := by
  have e : gap l (i+1) = -gap i (l+1)-2 := by unfold gap; push_cast; ring
  have a := balance hk hij
  rw [e] at a
  rw [current,current,bill,bill,e,reverse_gate,← mul_div_assoc,← mul_div_assoc,
    ← add_div,mul_left_comm (mass _ i _),mul_left_comm (mass _ l _),a]
  suffices ∀ (z t d : K), ((1+z)*t + (1+(-z-2))*t)/d=0 by apply this
  intro z t d
  ring

lemma diag_end (j : ℕ) (f : ℕ → ℕ → K) :
    diag (j+1) f = diag j (fun i l => f i (l+1)) + f (j+1) 0 := by
  rw [← diag_flip,diag_step,← diag_flip]

lemma current_zero (h j : ℕ) : diag j (current h j) + diag j (current h j) = 0 := by
  have last : current h j j 0 = 0 := by
    simp [current,bill,flux,back,gap]
  cases j with
  | zero => simpa [diag] using congrArg (fun x : K => x+x) last
  | succ n =>
    rw [diag_end,last,add_zero]
    let g := fun i l => current h (n+1) i (l+1)
    change diag n g + diag n g = _
    calc
      _ = diag n (fun i l => g i l + g l i) := by rw [diag_add,diag_flip]
      _ = diag n (fun _ _ => 0) := by
        apply diag_congr
        intro i l hij
        exact cycle (h:=h) (j:=n+1) (by omega) (by omega)
      _ = _ := by simp [diag]

lemma adjusted {h j : ℕ} (hk : 1 ≤ h+j) :
    2*row (h+j) j = pref (h+j) * diag j (entry h j) := by
  have e : diag j (entry h j) =
      diag j (fun i l => mass (h+j) i l * cost h j (gap i l)) -
      (widthB h j * gain h j (h%2:ℕ)/scale h j (h%2:ℕ)) *
      (diag j (current h j)+diag j (current h j)) := by
    conv_rhs =>
      rhs
      rhs
      rhs
      rw [← diag_flip]
    rw [← diag_add,← diag_mul,← diag_sub]
    apply diag_congr
    intro i l _
    rw [entry,adjust,current,current,mass_swap _ i l,gap_swap i l]
    ring
  rw [row_formula hk,e,current_zero,mul_zero,sub_zero]

end Middle

end Turan

/- 9. Extraction of individual linear factors, the interior singletons and the central term. -/
namespace Turan
open Finset

namespace Middle

/-- Taking a factor requires a nonzero divisor and a polynomial in the cone
as quotient. No closure under arbitrary divisions is assumed. -/
structure Slice (p f : K) : Prop where
  nz : f ≠ 0
  out : ∃ q ∈ cone, p = f*q

def Positive (c : K) := ∃ x : ℝ, 0 < x ∧ realC x = c

lemma Positive.nz {c : K} (h : Positive c) : c ≠ 0 := by
  obtain ⟨x,hx,rfl⟩ := h
  exact real_ne hx.ne'

lemma Positive.inv {c : K} (h : Positive c) : c⁻¹ ∈ cone := by
  obtain ⟨x,hx,rfl⟩ := h
  rw [← map_inv₀]
  exact real_mem (inv_nonneg.mpr hx.le)

lemma Positive.mul {x y : K} (a : Positive x) (b : Positive y) : Positive (x*y) := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  exact ⟨u*v,mul_pos hu hv,map_mul _ _ _⟩

lemma Positive.add {x y : K} (a : Positive x) (b : Positive y) : Positive (x+y) := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  exact ⟨u+v,add_pos hu hv,map_add _ _ _⟩

lemma pos_cast {n : ℕ} (h : 0 < n) : Positive (n:K) :=
  ⟨n,by exact_mod_cast h,map_natCast _ _⟩

namespace Slice

variable {x y f g c : K}

lemma none (hx : x ∈ cone) : Slice x 1 := ⟨one_ne_zero,x,hx,(one_mul x).symm⟩

lemma mul (p : Slice x f) (q : Slice y g) : Slice (x*y) (f*g) := by
  obtain ⟨a,ha,ea⟩ := p.out
  obtain ⟨b,hb,eb⟩ := q.out
  exact ⟨mul_ne_zero p.nz q.nz,a*b,cone.mul_mem ha hb,by rw [ea,eb]; ring⟩

lemma extra (p : Slice x f) (hy : y ∈ cone) : Slice (y*x) f := by
  simpa only [one_mul] using (none hy).mul p

lemma scalar (p : Slice x f) (hc : Positive c) : Slice x (c*f) := by
  obtain ⟨a,ha,ea⟩ := p.out
  refine ⟨mul_ne_zero hc.nz p.nz,c⁻¹*a,cone.mul_mem hc.inv ha,?_⟩
  rw [ea,mul_mul_mul_comm c f, mul_inv_cancel₀ hc.nz,one_mul]

lemma replace (p : Slice x f) (e : f=g) : Slice x g := e ▸ p

lemma finish {z w : K} (p : Slice x f) (e : z*f=x*w) (hw : w ∈ cone) : z ∈ cone := by
  obtain ⟨a,ha,ea⟩ := p.out
  have r : z = a*w := by
    apply mul_right_cancel₀ p.nz
    rw [e,ea]
    ring
  rw [r]
  exact cone.mul_mem ha hw

lemma cancel {z w : K} (p : Slice x f) (hc : c ≠ 0)
    (e : z*(c*f)=x*(c*w)) (hw : w ∈ cone) : z ∈ cone := by
  apply p.finish _ hw
  apply mul_left_cancel₀ hc
  rw [← mul_assoc,mul_comm c z,mul_assoc,e,mul_left_comm x c]

end Slice

def tile (m n : ℕ) := evens alpha m * rise (alpha+2*(m:K)) (n-2*m)

lemma tile_mem (m n : ℕ) : tile m n ∈ cone := by
  apply cone.mul_mem (evens_mem _)
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using rise_mem (2*m) (n-2*m)

lemma tile_seq (m n : ℕ) :
    tile m n = evens alpha m * ∏ u ∈ Ico (2*m) n, (alpha+u) := by
  rw [tile,prod_Ico_eq_prod_range]
  simp only [rise,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_assoc]

lemma sub_seq {s t : Finset ℕ} (f : ℕ → ℕ) (h : s ⊆ t) :
    Slice (∏ i ∈ t, (alpha+f i)) (∏ i ∈ s, (alpha+f i)) := by
  refine ⟨prod_ne_zero_iff.mpr (fun i _ => shift_ne _),
    ∏ i ∈ t \ s, (alpha+f i),cone.prod_mem (fun i _ => shift_mem _),?_⟩
  rw [mul_comm,prod_sdiff h]

lemma segment {m n : ℕ} {s : Finset ℕ} (hs : s ⊆ Ico (2*m) n) :
    Slice (tile m n) (∏ i ∈ s, (alpha+i)) := by
  rw [tile_seq]
  exact (sub_seq id hs).extra (evens_mem _)

lemma pick1 {m n x : ℕ} (hx : 2*m ≤ x ∧ x < n) : Slice (tile m n) (alpha+x) := by
  have h : ({x} : Finset ℕ) ⊆ Ico (2*m) n := singleton_subset_iff.mpr (mem_Ico.mpr hx)
  simpa only [prod_singleton] using segment h

lemma pick2 {m n x y : ℕ} (hx : 2*m ≤ x ∧ x < y ∧ y < n) :
    Slice (tile m n) ((alpha+x)*(alpha+y)) := by
  have h : ({x,y} : Finset ℕ) ⊆ Ico (2*m) n := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_Ico]
    omega
  have a : x ≠ y := by omega
  simpa only [prod_insert (show x ∉ ({y} : Finset ℕ) by simp [a]),prod_singleton] using segment h

lemma pick3 {m n x y z : ℕ} (hx : 2*m ≤ x ∧ x < y ∧ y < z ∧ z < n) :
    Slice (tile m n) ((alpha+x)*((alpha+y)*(alpha+z))) := by
  have h : ({x,y,z} : Finset ℕ) ⊆ Ico (2*m) n := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_Ico]
    omega
  have a : x ∉ ({y,z} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  have b : y ∉ ({z} : Finset ℕ) := by simp only [mem_singleton]; omega
  simpa only [prod_insert a,prod_insert b,prod_singleton] using segment h

lemma pick_even {m n x : ℕ} (he : x%2=0) (hx : x < n) :
    Slice (tile m n) (alpha+x) := by
  by_cases h : 2*m ≤ x
  · exact pick1 ⟨h,hx⟩
  have w : ({x/2} : Finset ℕ) ⊆ range m := singleton_subset_iff.mpr (mem_range.mpr (by omega))
  have z := sub_seq (fun i => 2*i) w
  rw [prod_singleton,show 2*(x/2)=x by omega] at z
  simp only [Nat.cast_mul,Nat.cast_ofNat] at z
  rw [tile,mul_comm]
  apply z.extra
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using rise_mem (2*m) (n-2*m)

end Middle

namespace Middle

def factor (k i : ℕ) : K := 2^i / (i.factorial:K) / ((k+1-2*i).factorial:K)

lemma factor_mem (k i : ℕ) : factor k i ∈ cone := by
  simp only [factor,div_eq_mul_inv]
  exact cone.mul_mem (cone.mul_mem (cone.pow_mem (ofNat_mem _ _) _) (inv_fact _)) (inv_fact _)

lemma column {n k i : ℕ} (hi : 2*i ≤ k-1) (hn : 2*i ≤ n) :
    rise alpha n * wt k i =
    factor k i * (tile i n * tile (2*i) (k-1+2*i)) := by
  have a : rise alpha n = odds alpha i * tile i n := rise_cancel _ hn
  have b : rise alpha (k-1+2*i) = odds alpha (2*i) * tile (2*i) (k-1+2*i) :=
    rise_cancel _ (by omega)
  rw [wt,if_pos (by omega),strip,a,b,factor]
  field_simp [odds_ne i,odds_ne (2*i),fact_ne i,fact_ne (k+1-2*i)]

lemma mass_form {k i l : ℕ} (hi : 2*i ≤ k-1) (hl : 2*l ≤ k-1) :
    mass k i l = (factor k i * factor k l) *
      (tile i (k-1)*tile l k*(tile (2*i) (k-1+2*i)*tile (2*l) (k-1+2*l))) := by
  calc
    _ = (rise alpha (k-1) * wt k i) * (rise alpha k * wt k l) := by rw [mass]; ring
    _ = _ := by rw [column hi hi,column hl (by omega)]; ring

lemma mass_slice {k i l : ℕ} {a b c d : K} (hi : 2*i ≤ k-1) (hl : 2*l ≤ k-1)
    (ha : Slice (tile i (k-1)) a) (hb : Slice (tile l k) b)
    (hc : Slice (tile (2*i) (k-1+2*i)) c) (hd : Slice (tile (2*l) (k-1+2*l)) d) :
    Slice (mass k i l) (a*b*(c*d)) := by
  rw [mass_form hi hl]
  exact ((ha.mul hb).mul (hc.mul hd)).extra (cone.mul_mem (factor_mem _ _) (factor_mem _ _))

lemma mass_mem {k i l : ℕ} (hi : 2*i ≤ k-1) (hl : 2*l ≤ k-1) :
    mass k i l ∈ cone := by
  rw [mass_form hi hl]
  exact cone.mul_mem (cone.mul_mem (factor_mem _ _) (factor_mem _ _))
    (cone.mul_mem (cone.mul_mem (tile_mem _ _) (tile_mem _ _))
      (cone.mul_mem (tile_mem _ _) (tile_mem _ _)))

def size (h j : ℕ) : ℝ := if h < 2*j then 2*((h:ℝ)-1)*j else 4*(j:ℝ)*j

lemma size_bound {h j : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j) : 3 < size h j := by
  have a : (6:ℝ) ≤ h := by exact_mod_cast hh
  have b : (3:ℝ) ≤ j := by exact_mod_cast hj
  rw [size]
  split
  · nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  · nlinarith [sq_nonneg ((j:ℝ)-3)]

lemma size_eq (h j : ℕ) : realC (size h j) = widthB h j := by
  rw [size,widthB,thin,wide]
  split <;> simp only [map_mul,map_ofNat,map_sub,map_one,map_natCast]

lemma width_pos {h j : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j) : Positive (widthB h j) :=
  ⟨size h j,lt_trans (by norm_num) (size_bound hh hj),size_eq _ _⟩

lemma gate_pos {h j : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j) (z : ℝ) :
    Positive (gate (widthB h j) (realC z)) := by
  refine ⟨size h j+3*z*(z+2),?_,?_⟩
  · nlinarith [size_bound hh hj,sq_nonneg (z+1)]
  · rw [gate,map_add,map_mul,map_add,map_mul,size_eq,map_ofNat,map_ofNat]

lemma gate_pair {h j : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j) (z : ℕ) :
    Positive (gate (widthB h j) z) ∧ Positive (gate (widthB h j) (-(z:K))) := by
  have a := gate_pos hh hj z
  have b := gate_pos hh hj (-(z:ℝ))
  rw [map_natCast] at a
  rw [map_neg,map_natCast] at b
  exact ⟨a,b⟩

lemma origin_pos (h j : ℕ) : Positive (origin h j) := by
  have a := pos_cast (n:=h+2*j+3) (by omega)
  rw [origin]
  push_cast at a
  exact a

lemma length_pos {h j : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j) :
    Positive ((h:K)*j*origin h j) :=
  ((pos_cast (n:=h) (by omega)).mul (pos_cast (n:=j) (by omega))).mul (origin_pos _ _)

lemma peak_eq (h j : ℕ) : peak h j - (↑(h%2) : K) = alpha + ↑(h + 2*j - h%2) := by
  rw [peak,Nat.cast_sub (by omega)]
  push_cast
  ring

lemma shift_down (j : ℕ) (h : 3 ≤ j) :
    param+2*(j:K) = alpha + ↑(2*j-3:ℕ) ∧
    param+2*(j:K)+2 = alpha + ↑(2*j-1:ℕ) := by
  rw [alpha,Nat.cast_sub (by omega : 3 ≤ 2*j),Nat.cast_sub (by omega : 1 ≤ 2*j)]
  push_cast
  constructor <;> ring

lemma scale_ne {h j : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j) :
    scale h j (h%2:ℕ) ≠ 0 := by
  rw [scale,lead,peak_eq,(shift_down j hj).2,(shift_down j hj).1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (length_pos hh hj).nz (shift_ne _))
    (shift_ne _)) (shift_ne _)

end Middle

namespace Middle

lemma gap_of {i l z : ℕ} (e : i=l+z) : gap i l = z := by
  subst i
  rw [gap,Nat.cast_add,add_comm,add_sub_cancel_right]

lemma adjust_mul {h j b B z : K}
    (hd : scale h j b ≠ 0) (hu : gate B z ≠ 0) (hv : gate B (-z) ≠ 0) :
    adjust h j b B z * (scale h j b * gate B z * gate B (-z)) =
    interior h j z b B := by
  rw [adjust,interior,bill,bill]
  field_simp
  ring

lemma interior_slice {h j i l z : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j)
    (hij : i+l=j) (hi : i=l+z) (hz : 2 ≤ z) (hs : z < h) :
    Slice (mass (h+j) i l)
      (scale h j (h%2:ℕ) * gate (widthB h j) z * gate (widthB h j) (-(z:K))) := by
  have c := pick_even (m:=2*i) (n:=h+j-1+2*i) (x:=h+2*j-h%2) (by omega) (by omega)
  have d := pick2 (m:=2*l) (n:=h+j-1+2*l) (x:=2*j-3) (y:=2*j-1) (by omega)
  have a := mass_slice (k:=h+j) (i:=i) (l:=l) (by omega) (by omega)
    (Slice.none (tile_mem _ _)) (Slice.none (tile_mem _ _)) c d
  obtain ⟨u,v⟩ := gate_pair hh hj z
  apply (((a.scalar (length_pos hh hj)).scalar u).scalar v).replace
  rw [scale,lead,peak_eq,(shift_down j hj).2,(shift_down j hj).1]
  ring

lemma isolated {h j i l z : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j)
    (hij : i+l=j) (hi : i=l+z) (hz : 2 ≤ z) (hs : z < h) :
    entry h j i l ∈ cone := by
  obtain ⟨u,v⟩ := gate_pair hh hj z
  apply (interior_slice hh hj hij hi hz hs).finish _ (solo (j:=j) hz (by omega) hs)
  rw [entry,gap_of hi,mul_assoc,adjust_mul (scale_ne hh hj) u.nz v.nz]

end Middle

namespace Middle

def cent (h j : K) := 2*(h+1)*(param+j+2)
def product (h j : K) := h*j*(param+2*j)*(param+2*j+2)

lemma center_cost (h j : K) :
    cost h j 0 = cent h j*slope h j*(peak h j-1) := by
  have a : (h+j+1)*(alpha+(h+j)-1)*(peak h j-1)*(h+1) -
      (h+j)*(alpha+(h+j))*h*peak h j = (param+j+2)*slope h j := by
    unfold peak alpha slope
    ring
  simp only [cost,cross,hit,fall,jump,neg_zero,sub_zero,add_zero,cent]
  calc
    _ = 2*(h+1)*(peak h j-1)*
      ((h+j+1)*(alpha+(h+j)-1)*(peak h j-1)*(h+1) -
      (h+j)*(alpha+(h+j))*h*peak h j) := by ring
    _ = _ := by rw [a]; ring

lemma center_flux (h j : K) :
    2*flux h j 0 = cent h j*(peak h j-1)*peak h j*product h j := by
  simp only [flux,edge,fall,jump,back,mul_zero,sub_zero,add_zero,cent,product]
  rw [show alpha+j-1=param+j+2 by unfold alpha; ring,
    show alpha+2*j-1=param+2*j+2 by unfold alpha; ring,
    show alpha+2*j-3=param+2*j by unfold alpha; ring]
  ring

lemma center_core {h j b B : K} (hu : B ≠ 0) (hd : scale h j b ≠ 0) :
    adjust h j b B 0 * scale h j b =
      cent h j*slope h j * (peak h j-1) * product h j * (b*param) := by
  have a : (bill h j B 0 + bill h j B (-0))*B = 2*flux h j 0 := by
    simp only [neg_zero,bill,gate,mul_zero,zero_mul,add_zero,one_mul]
    rw [add_mul,div_mul_cancel₀ _ hu,two_mul]
  have f : adjust h j b B 0 * scale h j b =
      cost h j 0 * scale h j b - gain h j b * (2*flux h j 0) := by
    rw [adjust,← a,sub_mul]
    field_simp
  have s : scale h j b = product h j * origin h j * (peak h j-b) := by
    rw [scale,lead,product]
    ring
  rw [f,center_cost,center_flux,gain,s]
  have v : peak h j = param+origin h j := by rw [peak,alpha,origin]; ring
  rw [v]
  ring

lemma center_eq {h j b B : K} (hu : B ≠ 0) (hd : scale h j b ≠ 0)
    (hb : b=0 ∨ b=1) : adjust h j b B 0 * origin h j = cent h j*slope h j*(b*param) := by
  apply mul_right_cancel₀ hd
  rw [mul_right_comm,center_core hu hd]
  have s : scale h j b = product h j * origin h j * (peak h j-b) := by
    rw [scale,lead,product]
    ring
  rw [s]
  rcases hb with rfl|rfl <;> ring

lemma center_entry {h j i : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j) (hij : i+i=j) :
    entry h j i i ∈ cone := by
  have a : (h:K) ∈ cone := natCast_mem _ _
  have b : (j:K) ∈ cone := natCast_mem _ _
  have c : cent h j ∈ cone := by
    unfold cent
    exact cone.mul_mem (cone.mul_mem (ofNat_mem _ 2) (cone.add_mem a cone.one_mem))
      (cone.add_mem (cone.add_mem param_mem b) (ofNat_mem _ 2))
  have d : slope h j ∈ cone := by
    unfold slope
    repeat' first | exact a | exact b | exact param_mem | exact cone.one_mem |
      exact ofNat_mem cone _ | apply cone.add_mem | apply cone.mul_mem
  have e : (↑(h%2):K) = 0 ∨ (↑(h%2):K) = 1 := by
    rcases (show h%2=0 ∨ h%2=1 by omega) with g|g <;> simp [g]
  have p := center_eq (width_pos hh hj).nz (scale_ne hh hj) e
  rw [entry,gap,sub_self]
  apply cone.mul_mem (mass_mem (by omega) (by omega))
  have z := cone.mul_mem (cone.mul_mem (cone.mul_mem c d)
    (cone.mul_mem (natCast_mem _ (h%2)) param_mem)) (origin_pos h j).inv
  rw [← p,mul_inv_cancel_right₀ (origin_pos _ _).nz] at z
  exact z

end Middle

end Turan

/- 10. Cancellation on an edge of the antidiagonal, and the pair with gaps 1 and 3. -/
namespace Turan
open Finset

namespace Middle

def together (h j b B r s : K) :=
  cost h j r * flux h j (-s) + cost h j s * flux h j r -
    B * gain h j b / scale h j b *
      (flux h j (-s) * bill h j B (-r) + flux h j r * bill h j B s)

lemma together_eq (h j b B r s : K) (e : s=r+2) :
    adjust h j b B r * flux h j (-s) + adjust h j b B s * flux h j r =
      together h j b B r s := by
  have a : bill h j B r * flux h j (-s) + bill h j B (-s) * flux h j r = 0 := by
    have f : -s = -r-2 := by rw [e]; ring
    rw [bill,bill,f,reverse_gate]
    ring
  rw [adjust,adjust,together]
  calc
    _ = cost h j r * flux h j (-s) + cost h j s * flux h j r -
        B * gain h j b / scale h j b *
        (flux h j (-s) * bill h j B (-r) + flux h j r * bill h j B s +
          (bill h j B r * flux h j (-s) + bill h j B (-s) * flux h j r)) := by ring
    _ = _ := by rw [a,add_zero]

lemma gap_step (i l : ℕ) : gap (i+1) l = gap i (l+1)+2 := by
  unfold gap
  push_cast
  ring

lemma nearby {h j i l : ℕ} (hk : 1 ≤ h+j) (hij : i+(l+1)=j)
    {r s : K} (hr : gap i (l+1)=r) (hs : s=r+2) :
    (entry h j i (l+1) + entry h j (i+1) l) * flux h j (-s) =
    mass (h+j) i (l+1)*together h j (h%2:ℕ) (widthB h j) r s := by
  have a := balance hk hij
  have b := gap_step i l
  rw [hr,← hs] at b
  rw [hr,gap_swap (i+1) l,b,mass_swap _ (i+1) l] at a
  rw [entry,entry,hr,b,← together_eq h j (↑(h%2)) (widthB h j) r s hs,add_mul,
    mul_right_comm (mass _ (i+1) l),← a]
  ring

end Middle

namespace Middle
open scoped Classical

def cut (h j b : K) := (param+2*j)*(if b=0 then peak h j else 1)
def left (h j b : K) := if b=0 then 1 else peak h j-1

lemma bit (h : ℕ) : (↑(h%2):K) = 0 ∨ (↑(h%2):K) = 1 := by
  rcases (show h%2=0 ∨ h%2=1 by omega) with g|g <;> simp [g]

lemma cut_ne {h j : ℕ} (hj : 3 ≤ j) (b : K) : cut h j b ≠ 0 := by
  rw [cut,(shift_down j hj).1]
  apply mul_ne_zero (shift_ne _)
  split
  · have e := shift_ne (h+2*j)
    rw [peak]
    push_cast at e
    rwa [← add_assoc] at e
  · exact one_ne_zero

lemma scale_split {h j b : K} (hb : b=0 ∨ b=1) :
    scale h j b = cut h j b * (h*j*origin h j*(param+2*j+2)) * left h j b := by
  unfold scale lead cut left
  rcases hb with rfl|rfl <;> simp only [if_true,if_false,one_ne_zero] <;> ring

lemma one_flux (h j : K) :
    flux h j 1 = (param+2*j)*peak h j*shortOne h j := by
  rw [flux,edge,fall,jump,back,shortOne,add_sub_cancel_right,sub_add_cancel]
  rw [show alpha+j-1-1=alpha+j-2 by ring,
      show alpha+2*j-2*1-1=param+2*j by unfold alpha; ring,
      show alpha+2*j-2*1-3=param+2*j-2 by unfold alpha; ring]
  ring

lemma cut_flux {h j b : K} (hb : b=0 ∨ b=1) :
    flux h j 1 = cut h j b * shortOne h j * (1+b*(peak h j-1)) := by
  rw [one_flux,cut]
  rcases hb with rfl|rfl <;> simp only [if_true,if_false,one_ne_zero] <;> ring

lemma together_first {h j b B : K} (hb : b=0 ∨ b=1)
    (hd : scale h j b ≠ 0) (hg : B+45 ≠ 0) :
    together h j b B 1 3 * (scale h j b * (B+45)) =
      cut h j b * firstQ h j b B := by
  have g : bill h j B 3 = 4*flux h j 3 / (B+45) := by
    rw [bill,gate]
    norm_num
  have r : bill h j B (-1) = 0 := by simp [bill]
  have a : together h j b B 1 3 * (scale h j b * (B+45)) =
      (cost h j 1 * flux h j (-3) + cost h j 3 * flux h j 1)*(B+45)*scale h j b -
        4*flux h j 3*flux h j 1*B*gain h j b := by
    rw [together,r,g]
    field_simp
    ring
  have c : left h j b = 1+b*(peak h j-2) := by
    rw [left]
    rcases hb with rfl|rfl <;> simp only [if_true,if_false,one_ne_zero] <;> ring
  rw [a,scale_split hb,c,firstQ,cut_flux hb]
  ring

end Middle

namespace Middle

def firstNum (h j : K) := (h+4)*(h+3)*(j+3)
def firstC (h j b : K) :=
  (alpha+(2*j+3))*((alpha+(2*j+5))*left h j b)
def firstD (h j : K) :=
  (param+2*j+2)*((peak h j-4)*(peak h j-3))

def firstDiv (h j b B : K) :=
  (B+45)*(firstNum h j*(h*j*origin h j)) *
    ((alpha+(j+2))*1*(firstC h j b*firstD h j))

lemma three_flux (h j : K) : flux h j (-3) =
    firstNum h j * ((peak h j-4)*(peak h j-3)) * (alpha+(j+2)) *
    ((alpha+(2*j+3))*(alpha+(2*j+5))) := by
  rw [flux,edge,fall,jump,back,firstNum]
  rw [show h+1- -3=h+4 by ring,show h- -3=h+3 by ring,
    show peak h j-1+ -3=peak h j-4 by ring,show peak h j+ -3=peak h j-3 by ring,
    show j- -3=j+3 by ring,show alpha+j- -3-1=alpha+(j+2) by ring,
    show alpha+2*j-2*(-3)-1=alpha+(2*j+5) by ring,
    show alpha+2*j-2*(-3)-3=alpha+(2*j+3) by ring]
  ac_rfl

lemma first_div {h j b : K} (hb : b=0 ∨ b=1) (B : K) :
    flux h j (-3) * (scale h j b * (B+45)) =
      cut h j b * firstDiv h j b B := by
  rw [three_flux,scale_split hb,firstDiv,firstC,firstD,mul_one]
  ac_rfl

lemma firstNum_pos (h j : ℕ) : Positive (firstNum h j) := by
  have a := pos_cast (n:=(h+4)*(h+3)*(j+3)) (by positivity)
  push_cast at a
  exact a

lemma plus45 {h j : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j) : Positive (widthB h j + 45) := by
  have a := pos_cast (n:=45) (by decide)
  rw [Nat.cast_ofNat] at a
  exact (width_pos hh hj).add a

lemma firstC_slice {h j i l : ℕ} (hh : 6 ≤ h) (hij : i+l=j) (hi : i=l+1) :
    Slice (tile (2*i) (h+j-1+2*i)) (firstC h j (h%2:ℕ)) := by
  rw [firstC,left]
  rcases (show h%2=0 ∨ h%2=1 by omega) with v|v
  · rw [v,Nat.cast_zero,if_pos rfl,mul_one]
    have c := pick2 (m:=2*i) (n:=h+j-1+2*i) (x:=2*j+3) (y:=2*j+5) (by omega)
    push_cast at c
    exact c
  · rw [v,Nat.cast_one,if_neg one_ne_zero]
    have c := pick3 (m:=2*i) (n:=h+j-1+2*i) (x:=2*j+3) (y:=2*j+5) (z:=h+2*j-1) (by omega)
    have e := peak_eq h j
    rw [v,Nat.cast_one] at e
    rw [e]
    exact c.replace (by push_cast; rfl)

lemma firstD_slice {h j i l : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j) (hij : i+l=j) (hi : i=l+1) :
    Slice (tile (2*l) (h+j-1+2*l)) (firstD h j) := by
  have c := pick3 (m:=2*l) (n:=h+j-1+2*l) (x:=2*j-1) (y:=h+2*j-4) (z:=h+2*j-3) (by omega)
  apply c.replace
  rw [firstD,(shift_down j hj).2,peak,Nat.cast_sub (by omega : 4 ≤ h+2*j),
    Nat.cast_sub (by omega : 3 ≤ h+2*j)]
  push_cast
  ring

lemma first_slice {h j i l : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j) (hij : i+l=j) (hi : i=l+1) :
    Slice (mass (h+j) i l) (firstDiv h j (h%2:ℕ) (widthB h j)) := by
  have a := pick1 (m:=i) (n:=h+j-1) (x:=j+2) (by omega)
  push_cast at a
  have b := mass_slice (k:=h+j) (i:=i) (l:=l) (by omega) (by omega) a
    (Slice.none (tile_mem _ _)) (firstC_slice hh hij hi) (firstD_slice hh hj hij hi)
  exact b.scalar ((plus45 hh hj).mul ((firstNum_pos h j).mul (length_pos hh hj)))

lemma paired_first {h j i l : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j) (hk : 14 ≤ h+j)
    (hij : i+(l+1)=j) (hi : i=l+1+1) :
    entry h j i (l+1) + entry h j (i+1) l ∈ cone := by
  have hd := scale_ne hh hj
  have hg := (plus45 hh hj).nz
  have eg : gap i (l+1) = 1 := by simpa only [Nat.cast_one] using gap_of (z:=1) hi
  apply (first_slice hh hj hij hi).cancel (cut_ne (h:=h) hj (↑(h%2))) _ (first_sign hh hj hk)
  rw [← first_div (bit h),← mul_assoc,nearby (h:=h) (by omega) hij eg (by norm_num : (3:K)=1+2),
    mul_assoc,together_first (bit h) hd hg]

end Middle

end Turan

/- 11. End pairs at gaps h or h+1. Both parities are handled by exact factorization. -/
namespace Turan
open Finset

namespace Middle

def capFactor0 (h j : K) :=
  (alpha+2*(h+j)-1)*(alpha+2*(h+j)-3)
def capFactor1 (h j : K) :=
  (alpha+(h+j))*(alpha+2*(h+j)+1)*(alpha+2*(h+j)-1)

lemma cap_back0 (h j : K) :
    flux h j (-h) = (param+2*j+2)*capFactor0 h j*endBack0 h j := by
  rw [flux,edge,fall,jump,back,capFactor0,endBack0,peak]
  rw [show h+1- -h=2*h+1 by ring,show h- -h=2*h by ring,
      show alpha+h+2*j-1+ -h=param+2*j+2 by unfold alpha; ring,
      show alpha+h+2*j+ -h=alpha+2*j by ring,show j- -h=h+j by ring,
      show alpha+j- -h-1=alpha+(h+j)-1 by ring,
      show alpha+2*j-2*(-h)-1=alpha+2*(h+j)-1 by ring,
      show alpha+2*j-2*(-h)-3=alpha+2*(h+j)-3 by ring]
  ac_rfl

lemma cap_back1 (h j : K) :
    flux h j (-(h+1)) = (param+2*j+2)*capFactor1 h j*endBack1 h j := by
  rw [flux,edge,fall,jump,back,capFactor1,endBack1,peak]
  rw [show h+1- -(h+1)=2*h+2 by ring,show h- -(h+1)=2*h+1 by ring,
      show alpha+h+2*j-1+ -(h+1)=alpha+2*j-2 by ring,
      show alpha+h+2*j+ -(h+1)=param+2*j+2 by unfold alpha; ring,
      show j- -(h+1)=h+j+1 by ring,
      show alpha+j- -(h+1)-1=alpha+(h+j) by ring,
      show alpha+2*j-2*(-(h+1))-1=alpha+2*(h+j)+1 by ring,
      show alpha+2*j-2*(-(h+1))-3=alpha+2*(h+j)-1 by ring]
  ac_rfl

lemma cap_cost0 (h j : K) :
    cost h j h = (alpha+2*(h+j)-1)*endCost0 h j := by
  simp only [cost,cross,hit,fall,jump,neg_neg,sub_self,mul_zero,zero_mul,zero_add,
    add_sub_cancel_left,endCost0,peak]
  rw [show alpha+h+2*j-1+h=alpha+2*(h+j)-1 by ring,
      show alpha+h+2*j-1+ -h=alpha+2*j-1 by ring,
      show alpha+h+2*j+h=alpha+2*(h+j) by ring,
      show h+1- -h=2*h+1 by ring,show h- -h=2*h by ring]
  ring

lemma cap_cost1 (h j : K) :
    cost h j (h+1) = (alpha+(h+j))*(alpha+2*(h+j)+1)*endCost1 h j := by
  simp only [cost,cross,hit,fall,jump,neg_neg,sub_self,mul_zero,zero_mul,zero_add,
    endCost1,peak]
  rw [show alpha+h+2*j-1+(h+1)=alpha+2*(h+j) by ring,
      show alpha+h+2*j+(h+1)=alpha+2*(h+j)+1 by ring,
      show h+1- -(h+1)=2*h+2 by ring,show h- -(h+1)=2*h+1 by ring]
  ring

lemma cap_short0 (h j : K) :
    flux h j (h-2) = (alpha+2*(h+j)-3)*shortCap h j (h-2) := by
  rw [flux,edge,jump,shortCap,show peak h j-1+(h-2)=alpha+2*(h+j)-3 by rw [peak]; ring,
    show peak h j+(h-2)=peak h j+h-2 by ring]
  ac_rfl

lemma cap_short1 (h j : K) :
    flux h j (h-1) = (alpha+2*(h+j)-1)*shortCap h j (h-1) := by
  rw [flux,edge,jump,shortCap,show peak h j-1+(h-1)=peak h j+h-2 by ring,
    show peak h j+(h-1)=alpha+2*(h+j)-1 by rw [peak]; ring]
  ac_rfl

lemma cap_prod0 (h j : K) : cost h j h * flux h j (h-2) =
    capFactor0 h j * endCost0 h j * shortCap h j (h-2) := by
  rw [cap_cost0,cap_short0,capFactor0]
  ring

lemma cap_prod1 (h j : K) : cost h j (h+1) * flux h j (h-1) =
    capFactor1 h j * endCost1 h j * shortCap h j (h-1) := by
  rw [cap_cost1,cap_short1,capFactor1]
  ring

end Middle

namespace Middle

lemma cap_core {h j r s b q y c : K}
    (he : flux h j s = 0) (hy : flux h j (-s) = (param+2*j+2)*q*y)
    (ha : cost h j s * flux h j r = q*c*shortCap h j r)
    (hd : scale h j b ≠ 0) (hv : gate (thin h j) (-r) ≠ 0) :
    together h j b (thin h j) r s * (scale h j b * gate (thin h j) (-r)) =
      (param+2*j+2)*q*cap h j r b y c := by
  have a : bill h j (thin h j) s = 0 := by simp [bill,he]
  have f : together h j b (thin h j) r s * (scale h j b * gate (thin h j) (-r)) =
      (cost h j r*flux h j (-s) + cost h j s*flux h j r) *
        scale h j b * gate (thin h j) (-r) +
        (r-1)*flux h j (-r)*flux h j (-s)*gain h j b*thin h j := by
    rw [together,a,bill]
    field_simp
    ring
  rw [f,hy,ha,cap,scale]
  ring

lemma cap_pair {h j i l : ℕ} (hh : 6 ≤ h) (hj : h ≤ j) (hij : i+(l+1)=j)
    {r s q y c : K} (hr : gap i (l+1)=r) (hs : s=r+2)
    (hq : q ≠ 0) (he : flux h j s = 0) (hy : flux h j (-s) = (param+2*j+2)*q*y)
    (ha : cost h j s * flux h j r = q*c*shortCap h j r)
    (hv : Positive (gate (thin h j) (-r)))
    (hf : Slice (mass (h+j) i (l+1)) (y*scale h j (h%2:ℕ)))
    (hc : cap h j r (h%2:ℕ) y c ∈ cone) :
    entry h j i (l+1)+entry h j (i+1) l ∈ cone := by
  have hj3 : 3 ≤ j := by omega
  have a : widthB h j = thin h j := if_pos (by omega)
  have g : param+2*(j:K)+2 ≠ 0 := by rw [(shift_down j hj3).2]; exact shift_ne _
  apply (hf.scalar hv).cancel (mul_ne_zero g hq) _ hc
  have t : (param+2*(j:K)+2)*q * (gate (thin h j) (-r)*(y*scale h j (h%2:ℕ))) =
      flux h j (-s) * (scale h j (h%2:ℕ) * gate (thin h j) (-r)) := by
    rw [hy]; ring
  rw [t,← mul_assoc,nearby (h:=h) (by omega) hij hr hs,mul_assoc,a,
    cap_core he hy ha (scale_ne hh hj3) hv.nz]

lemma cap_nz0 (h j : ℕ) (hh : 6 ≤ h) : capFactor0 h j ≠ 0 := by
  have a := mul_ne_zero (shift_ne (2*(h+j)-1)) (shift_ne (2*(h+j)-3))
  rw [Nat.cast_sub (by omega : 1 ≤ 2*(h+j)),Nat.cast_sub (by omega : 3 ≤ 2*(h+j))] at a
  push_cast at a
  rwa [← add_sub_assoc,← add_sub_assoc] at a

lemma cap_nz1 (h j : ℕ) (hh : 6 ≤ h) : capFactor1 h j ≠ 0 := by
  have a := mul_ne_zero (mul_ne_zero (shift_ne (h+j)) (shift_ne (2*(h+j)+1)))
    (shift_ne (2*(h+j)-1))
  rw [Nat.cast_sub (by omega : 1 ≤ 2*(h+j))] at a
  push_cast at a
  rwa [← add_sub_assoc,← add_assoc alpha (2*((h:K)+j)) 1] at a

end Middle

namespace Middle

set_option maxHeartbeats 1200000 in
lemma cap_slice0 {h j i l : ℕ} (hh : 6 ≤ h) (hij : i+l=j) (hi : i=l+(h-2)) :
    Slice (mass (h+j) i l) (endBack0 h j * scale h j (h%2:ℕ)) := by
  have hj : 3 ≤ j := by omega
  have b := pick1 (m:=l) (n:=h+j) (x:=h+j-1) (by omega)
  have c := pick_even (m:=2*i) (n:=h+j-1+2*i) (x:=h+2*j-h%2) (by omega) (by omega)
  have d := pick3 (m:=2*l) (n:=h+j-1+2*l) (x:=2*j-3) (y:=2*j-1) (z:=2*j) (by omega)
  have a := mass_slice (k:=h+j) (i:=i) (l:=l) (by omega) (by omega)
    (Slice.none (tile_mem _ _)) b c d
  have hp : 0 < h := by omega
  have p := pos_cast (n:=(2*h+1)*(2*h)*(h+j)) (by positivity)
  push_cast at p
  apply ((a.scalar (length_pos hh hj)).scalar p).replace
  rw [scale,lead,peak_eq,(shift_down j hj).2,(shift_down j hj).1,endBack0,
    Nat.cast_sub (by omega : 1 ≤ h+j),Nat.cast_one,Nat.cast_add (R:=K) h j,
    Nat.cast_mul (α:=K) 2 j,Nat.cast_ofNat,← add_sub_assoc,one_mul]
  ring

set_option maxHeartbeats 1200000 in
lemma cap_slice1 {h j i l : ℕ} (hh : 6 ≤ h) (hij : i+l=j) (hi : i=l+(h-1)) :
    Slice (mass (h+j) i l) (endBack1 h j * scale h j (h%2:ℕ)) := by
  have hj : 3 ≤ j := by omega
  have c := pick_even (m:=2*i) (n:=h+j-1+2*i) (x:=h+2*j-h%2) (by omega) (by omega)
  have d := pick3 (m:=2*l) (n:=h+j-1+2*l) (x:=2*j-3) (y:=2*j-2) (z:=2*j-1) (by omega)
  have a := mass_slice (k:=h+j) (i:=i) (l:=l) (by omega) (by omega)
    (Slice.none (tile_mem _ _)) (Slice.none (tile_mem _ _)) c d
  have p := pos_cast (n:=(2*h+2)*(2*h+1)*(h+j+1)) (by positivity)
  push_cast at p
  apply ((a.scalar (length_pos hh hj)).scalar p).replace
  rw [scale,lead,peak_eq,(shift_down j hj).2,(shift_down j hj).1,endBack1,
    Nat.cast_sub (by omega : 2 ≤ 2*j),Nat.cast_mul,Nat.cast_ofNat,
    ← add_sub_assoc,one_mul,one_mul]
  ring

lemma paired_last0 {h j i l : ℕ} (hh : 6 ≤ h) (hj : h ≤ j)
    (hij : i+(l+1)=j) (hi : i=l+1+(h-2)) :
    entry h j i (l+1)+entry h j (i+1) l ∈ cone := by
  have g := gap_of hi
  rw [Nat.cast_sub (by omega : 2 ≤ h),Nat.cast_ofNat] at g
  have v := (gate_pair hh (show 3 ≤ j by omega) (h-2)).2
  rw [widthB,if_pos (by omega),Nat.cast_sub (by omega : 2 ≤ h),Nat.cast_ofNat] at v
  have he : flux h j h = 0 := by simp [flux,edge,fall]
  exact cap_pair hh hj hij g (show (h:K)=h-2+2 by ring) (cap_nz0 h j hh) he (cap_back0 _ _)
    (cap_prod0 _ _) v (cap_slice0 hh hij hi) (last_sign0 hh hj)

lemma paired_last1 {h j i l : ℕ} (hh : 6 ≤ h) (hj : h+1 ≤ j)
    (hij : i+(l+1)=j) (hi : i=l+1+(h-1)) :
    entry h j i (l+1)+entry h j (i+1) l ∈ cone := by
  have g := gap_of hi
  rw [Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_one] at g
  have v := (gate_pair hh (show 3 ≤ j by omega) (h-1)).2
  rw [widthB,if_pos (by omega),Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_one] at v
  have he : flux h j ((h:K)+1) = 0 := by simp [flux,edge,fall]
  exact cap_pair hh (by omega) hij g (by ring : (h:K)+1=h-1+2) (cap_nz1 h j hh) he (cap_back1 _ _)
    (cap_prod1 _ _) v (cap_slice1 hh hij hi) (last_sign1 hh hj)

end Middle

end Turan

/- 12. Disjointness of the selected edges, summation, and transfer back to the original statement. -/
namespace Turan
open Finset

namespace Middle

/-- Endpoints of the disjoint edges in the antidiagonal. Each edge goes
from (i,l) to (i+1,l-1). The last three alternatives treat negative gaps. -/
def starts (h i l : ℕ) : Prop :=
  0 < l ∧ (i=l+1 ∨ i+2=l+h ∨ i+1=l+h ∨ l=i+3 ∨ l=i+h ∨ l=i+h+1)

lemma disjoint {h i l : ℕ} (hh : 6 ≤ h) (a : starts h i l) : ¬ starts h l i := by
  unfold starts at *
  omega

lemma start_flip (h i l : ℕ) : starts h i (l+1) ↔ starts h l (i+1) := by
  unfold starts
  omega

lemma selected {h j i l : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j) (hk : 14 ≤ h+j)
    (hij : i+(l+1)=j) (a : starts h i (l+1)) :
    entry h j i (l+1)+entry h j (i+1) l ∈ cone := by
  have hji : l+(i+1)=j := by omega
  rcases a.2 with b|b|b|b|b|b
  · exact paired_first hh hj hk hij b
  · exact paired_last0 hh (by omega) hij (by omega)
  · exact paired_last1 hh (by omega) hij (by omega)
  · rw [entry_swap _ _ _ i,entry_swap _ _ _ (i+1),add_comm]
    exact paired_first hh hj hk hji (by omega)
  · rw [entry_swap _ _ _ i,entry_swap _ _ _ (i+1),add_comm]
    exact paired_last0 hh (by omega) hji (by omega)
  · rw [entry_swap _ _ _ i,entry_swap _ _ _ (i+1),add_comm]
    exact paired_last1 hh (by omega) hji (by omega)

lemma free_right {h j i l : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j)
    (hij : i+l=j) (hil : l ≤ i) (a : ¬ starts h i l) (b : ¬ starts h l i) :
    entry h j i l ∈ cone := by
  by_cases x : i=l
  · subst l
    exact center_entry hh hj hij
  by_cases y : h+j+1 < 2*i
  · rw [entry,mass_zero (Or.inl y),zero_mul]
    exact cone.zero_mem
  unfold starts at a b
  exact isolated hh hj hij (z:=i-l) (by omega) (by omega) (by omega)

lemma free {h j i l : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j)
    (hij : i+l=j) (a : ¬ starts h i l) (b : ¬ starts h l i) : entry h j i l ∈ cone := by
  rcases le_total l i with e|e
  · exact free_right hh hj hij e a b
  · rw [entry_swap _ _ l i]
    exact free_right hh hj (by omega) e b a

open scoped Classical

def startTerm (h j i l : ℕ) := if starts h i l then entry h j i l else 0

def restTerm (h j i l : ℕ) :=
  if starts h i l ∨ starts h l i then (0:K) else entry h j i l

lemma parts_entry {h : ℕ} (hh : 6 ≤ h) (j i l : ℕ) :
    entry h j i l = restTerm h j i l + (startTerm h j i l + startTerm h j l i) := by
  rw [restTerm,startTerm,startTerm,entry_swap h j i l]
  by_cases a : starts h i l
  · simp [a,disjoint hh a]
  by_cases b : starts h l i <;> simp [a,b]

lemma start_sum (h n j : ℕ) :
    diag (n+1) (startTerm h j) = diag n (fun i l => startTerm h j i (l+1)) := by
  rw [diag_end]
  simp [startTerm,starts]

lemma selected_sum {h j n : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j) (hk : 14 ≤ h+j)
    (hn : j=n+1) : diag j (startTerm h j)+diag j (startTerm h j) ∈ cone := by
  have a : diag j (startTerm h j) = diag n (fun i l => startTerm h j i (l+1)) := by
    subst j; exact start_sum _ _ _
  rw [a]
  let g := fun i l => startTerm h j i (l+1)
  have b : diag n g + diag n g = diag n (fun i l => g i l + g l i) := by rw [diag_add,diag_flip]
  rw [b]
  apply cone.sum_mem
  intro i hi
  rw [mem_range] at hi
  dsimp only [g]
  by_cases e : starts h i (n-i+1)
  · rw [startTerm,startTerm,if_pos e,if_pos ((start_flip _ _ _).mp e),entry_swap h j (i+1) (n-i)]
    exact selected hh hj hk (by omega) e
  · have f := mt (start_flip h i (n-i)).mpr e
    rw [startTerm,startTerm,if_neg e,if_neg f,add_zero]
    exact cone.zero_mem

theorem all_entries {h j : ℕ} (hh : 6 ≤ h) (hj : 3 ≤ j) (hk : 14 ≤ h+j) :
    diag j (entry h j) ∈ cone := by
  have a : diag j (entry h j) = diag j (restTerm h j) +
      (diag j (startTerm h j) + diag j (startTerm h j)) := by
    calc
      _ = diag j (fun i l => restTerm h j i l + (startTerm h j i l+startTerm h j l i)) :=
        diag_congr j (fun i l _ => parts_entry hh j i l)
      _ = _ := by rw [diag_add,diag_add,diag_flip j (startTerm h j)]
  rw [a]
  apply cone.add_mem _ (selected_sum hh hj hk (n:=j-1) (by omega))
  apply cone.sum_mem
  intro i hi
  rw [mem_range] at hi
  rw [restTerm]
  split
  · exact cone.zero_mem
  · rename_i e
    obtain ⟨x,y⟩ := not_or.mp e
    exact free hh hj (by omega) x y

theorem row_mem {k j : ℕ} (hk : 14 ≤ k) (hj : 3 ≤ j) (hl : j+6 ≤ k) : row k j ∈ cone := by
  have h : 6 ≤ k-j := by omega
  have v := all_entries h hj (by omega)
  have c := cone.mul_mem (pref_mem (k-j+j)) v
  rw [← adjusted (by omega),Nat.sub_add_cancel (by omega : j ≤ k)] at c
  have e := cone.mul_mem (inv_nat 2) c
  rw [Nat.cast_ofNat,← mul_assoc,inv_mul_cancel₀ (by norm_num : (2:K) ≠ 0),one_mul] at e
  exact e

end Middle

lemma low_and_middle {k : ℕ} (hk : 14 ≤ k) {u : ℝ} (hu : 0 ≤ u) :
    (∑ j ∈ range (k-5), realC u ^ j * row k j) ∈ cone := by
  rw [show k-5=3+(k-8) by omega,sum_range_add]
  apply cone.add_mem
  · rw [sum_range_succ,sum_range_succ,sum_range_one,pow_zero,one_mul,pow_one]
    exact Low.first hk hu
  · apply cone.sum_mem
    intro j hj
    rw [mem_range] at hj
    exact cone.mul_mem (cone.pow_mem (real_mem hu) _)
      (Middle.row_mem hk (by omega) (by omega))

lemma last_six {k : ℕ} (hk : 14 ≤ k) (u : ℝ) :
    (∑ j ∈ range 6, realC u ^ (k-5+j) * row k (k-5+j)) = Tail.lastSix k u := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_one,
    Nat.add_zero,show k-5+1=k-4 by omega,show k-5+2=k-3 by omega,show k-5+3=k-2 by omega,
    show k-5+4=k-1 by omega,show k-5+5=k-0 by omega]
  rfl

theorem shifted {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    difference k (realC u) ∈ cone := by
  by_cases hl : k ≤ 13
  · exact small_range hk hl u hu hu'
  have h : 14 ≤ k := by omega
  rw [expansion hk,show k+1=k-5+6 by omega,sum_range_add,last_six h]
  exact cone.add_mem (low_and_middle h hu) (Tail.last h hu hu')

theorem result : ∀ k : ℕ, 1 ≤ k → ∀ i : ℕ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    0 ≤ Polynomial.aeval u ((OMA.S_gegenbauer_turan_shifted_parameter_coefficient_positivity.D k).coeff i) := by
  intro k hk i u hu hu'
  exact transfer hk (shifted hk hu hu') i

end Turan

end

theorem OMA.solution : type_of% @OMA.S_gegenbauer_turan_shifted_parameter_coefficient_positivity.main := by
  exact Turan.result
