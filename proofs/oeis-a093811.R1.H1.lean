import OMAReductions.R_oeis_a093811_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from proofs/oeis-a093811.R2.H1.lean (blob 6def34ed6fda0a76d072aec79acc371c4985d844).
-- The H1 propositions of R1 and R2 are identical.
-- Compose the merged two-part reduction.

/-!
The parent uses a single exponent 50 to establish a large finite cutoff.
A digit moment of 459 can instead be paired with twenty divisor-count
moments of 23. The resulting power of n is 20 + 438 = 458.

The local divisor-count argument is the specialization at 23 of the argument
in the merged parent reduction (following Radcliffe's argument in A093811).
Credit: @kimihiro64
-/

namespace OMA.R_oeis_a093811_R2_H1_R1

open Finset OMA.S_oeis_a093811

private def divisorConstant : ℕ := ((23 : ℕ)^23)^(2^23)

private theorem divisor23 (n : ℕ) (hn : 0 < n) :
    n.divisors.card ^ 23 ≤ divisorConstant * n := by
  let h : ℕ := 23
  let D := h^h
  let S := n.primeFactors
  have hh : 0 < h := by decide
  have hlocal (p : ℕ) (hp : p ∈ S) (e : ℕ) :
      (e+1)^h ≤ (if p < 2^h then D else 1)*p^e := by
    by_cases hsmall : p < 2^h
    · rw [if_pos hsmall]
      have hpart : e+1 ≤ h*(e/h+1) := by
        have hu := Nat.mod_lt e hh
        have hd := Nat.mod_add_div e h
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hlin := hpart.trans (Nat.mul_le_mul_left h (e/h).lt_two_pow_self)
      calc
        (e+1)^h ≤ (h*2^(e/h))^h := Nat.pow_le_pow_left hlin h
        _ = D*2^(e/h*h) := by rw [mul_pow, pow_mul]
        _ ≤ D*2^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _)
    · rw [if_neg hsmall, one_mul]
      calc
        (e+1)^h ≤ (2^e)^h := Nat.pow_le_pow_left e.lt_two_pow_self h
        _ = (2^h)^e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ p^e := Nat.pow_le_pow_left (by omega) _
  have hcard : (S.filter (· < 2^h)).card ≤ 2^h := by
    apply (card_le_card (t := range (2^h)) ?_).trans_eq (card_range _)
    exact fun p hp => mem_range.mpr (mem_filter.mp hp).2
  change n.divisors.card ^ h ≤ D^(2^h)*n
  rw [Nat.card_divisors hn.ne', ← prod_pow]
  calc
    _ ≤ ∏ p ∈ S, (if p < 2^h then D else 1)*p^(n.factorization p) :=
      prod_le_prod' fun p hp => hlocal p hp _
    _ = (∏ p ∈ S, if p < 2^h then D else 1)*n := by
      rw [prod_mul_distrib]
      exact congrArg (_ * ·) (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    _ ≤ _ := by
      rw [← Finset.prod_filter, Finset.prod_const]
      exact Nat.mul_le_mul_right n (Nat.pow_le_pow_right (pow_pos hh _) hcard)

private theorem mulFour (a b c d : ℕ) : (a*b)*(c*d) = (a*c)*(b*d) := by
  ac_rfl

private theorem powerFromDivCount (C : ℕ) (divCount : ∀ n : ℕ, 0 < n →
    n.divisors.card^23 ≤ C*n) (n : ℕ) (hn : 0 < n) :
    (digitProductSum n)^459 ≤ (C^20*10^438)*n^458 := by
  let L := (Nat.digits 10 n).length
  have hsum : digitProductSum n ≤ n.divisors.card*9^L := by
    unfold digitProductSum
    apply Finset.sum_le_card_nsmul
    intro d hd
    calc
      _ ≤ 9^(Nat.digits 10 d).length :=
        List.prod_le_pow_card _ _ fun a ha =>
          Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) ha)
      _ ≤ 9^L := Nat.pow_le_pow_right (by decide)
        (Nat.le_length_digits_le _ _ _ (Nat.divisor_le hd))
  have hc : 0 < n.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩⟩
  have hdiv : n.divisors.card^459 ≤ C^20*n^20 := by
    calc
      _ ≤ n.divisors.card^(23*20) := Nat.pow_le_pow_right hc (by decide)
      _ = (n.divisors.card^23)^20 := pow_mul _ _ _
      _ ≤ (C*n)^20 := Nat.pow_le_pow_left (divCount n hn) _
      _ = _ := mul_pow _ _ _
  have hd : (9^L)^459 ≤ (10*n)^438 := by
    calc
      _ = (9^459)^L := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (10^438)^L := Nat.pow_le_pow_left (by decide +kernel : (9 : ℕ)^459 ≤ 10^438) _
      _ = (10^L)^438 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.base_pow_length_digits_le 10 n (by decide) hn.ne') _
  calc
    _ ≤ (n.divisors.card*9^L)^459 := Nat.pow_le_pow_left hsum _
    _ ≤ (C^20*n^20)*(10*n)^438 := by rw [mul_pow]; exact Nat.mul_le_mul hdiv hd
    _ = (C^20*10^438)*n^458 := by
      rw [mul_pow, show n^458 = n^20*n^438 from pow_add n 20 438]
      exact mulFour _ _ _ _

set_option maxRecDepth 4096 in
private theorem strictFromPower {K n : ℕ} (hb : (digitProductSum n)^459 ≤ K*n^458)
    (hn : K < n) : digitProductSum n < n := by
  have hnpos : 0 < n := Nat.zero_lt_of_lt hn
  by_contra! hge
  have hle : n^459 ≤ (digitProductSum n)^459 := Nat.pow_le_pow_left hge 459
  have hlt : (digitProductSum n)^459 < n^459 := calc
    _ ≤ K*n^458 := hb
    _ < n*n^458 := Nat.mul_lt_mul_of_pos_right hn (pow_pos hnpos 458)
    _ = n^459 := (pow_succ' n 458).symm
  exact (Nat.not_lt_of_ge hle) hlt

private theorem strictFromDivCount (C : ℕ)
    (divCount : ∀ n : ℕ, 0 < n → n.divisors.card^23 ≤ C*n)
    (n : ℕ) (hn : C^20 * 10^438 < n) : digitProductSum n < n :=
  strictFromPower (powerFromDivCount C divCount n (Nat.zero_lt_of_lt hn)) hn

/-- The original lower part of the remaining finite interval. -/
def H1 : Prop := ∀ n : ℕ, 798 < n → n < 1000000 → digitProductSum n < n

/-- Only indices at or below the new cutoff still require a check. -/
def H2 : Prop := ∀ n : ℕ, 1000000 ≤ n → n ≤ divisorConstant^20 * 10^438 → digitProductSum n < n

theorem main : H1 → H2 → OMA.R_oeis_a093811_R1.H1 := by
  intro small middle n hn _
  by_cases hc : divisorConstant^20 * 10^438 < n
  · exact strictFromDivCount divisorConstant divisor23 n hc
  by_cases h : n < 1000000
  · exact small n hn h
  · exact middle n (le_of_not_gt h) (le_of_not_gt hc)

end OMA.R_oeis_a093811_R2_H1_R1



namespace Compose093811Child1
/-! A decimal divisor sieve for A093811
   Credit: @jmillertasirio

Partition the divisors d of n into two classes at 1000. In the first class
we enumerate d directly. In the second we enumerate k = n/d, which is
less than 1000 since n < 10^6. For each k the possible digit products
are obtained ten at a time. Multiplying the packed prefix values by a
fixed pattern appends each possible last digit, including zero.

Within a block we pack consecutive indices into base 2^32. Even if all
1998 contributions occurred in one column, their sum would be less than
2^31. This leaves one bit to test the bound on every column at once.
Adding 22 before the comparison gives the sharp gap, attained at 998.
The general lemmas justify these operations. Only the final finite list
of block checks uses large integer computation in the kernel. -/

namespace DivisorSieve093811
open OMA.S_oeis_a093811 Finset

def top (n : Nat) : Nat :=
 let a := Nat.mod n 10
 let b := Nat.div n 10
 let c := Nat.div n 100
 if Nat.beq b 0 then a else
 if Nat.beq c 0 then Nat.mul a b else Nat.mul (Nat.mul a (Nat.mod b 10)) c

def decade (n : Nat) : Nat :=
  let x := Nat.div n 100
  Nat.mul (top x) (Nat.mul (Nat.mod n 10) (Nat.mod (Nat.div n 10) 10))

def decSeq (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | c+1, n => Nat.add (decade n) (Nat.shiftLeft (decSeq w c (Nat.succ n)) w)

def geom (w : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => Nat.add (Nat.shiftLeft i (Nat.mul i w)) (geom w i)

def tile (w n count : Nat) : Nat :=
  let a := Nat.div n 10
  let b := Nat.div (Nat.add (Nat.add n count) 9) 10
  let x := Nat.mul (decSeq (Nat.mul 10 w) (Nat.sub b a) a) (geom w 10)
  Nat.shiftRight x (Nat.mul (Nat.mod n 10) w)

def large (s len k : Nat) : Nat :=
  let n := let q := Nat.div (Nat.sub (Nat.add s k) 1) k; if Nat.ble 1000 q then q else 1000
  let h := Nat.div (Nat.sub (Nat.add (Nat.add s len) k) 1) k
  let offset := Nat.sub (Nat.mul n k) s
  if Nat.ble h n then 0 else Nat.shiftLeft (tile (Nat.mul 32 k) n (Nat.sub h n)) (Nat.mul 32 offset)

def copies (w x c : Nat) : Nat :=
  Nat.mul x (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul w c)) 1) (Nat.sub (Nat.shiftLeft 1 w) 1))

def small (s len k : Nat) : Nat :=
  let n := Nat.div (Nat.sub (Nat.add s k) 1) k
  let h := Nat.div (Nat.sub (Nat.add (Nat.add s len) k) 1) k
  let offset := Nat.sub (Nat.mul n k) s
  Nat.shiftLeft (copies (Nat.mul 32 k) (top k) (Nat.sub h n)) (Nat.mul 32 offset)

def total (s len : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => Nat.add (total s len m) (Nat.add (small s len (m+1)) (large s len (m+1)))

def valid (s len : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.add (total s len 999) (copies 32 (Nat.sub 2147483670 s) len))
    (copies 32 2147483648 len)) 0



def cell (x i : ℕ) := x / (4294967296 : ℕ)^i % (4294967296 : ℕ)

lemma sh (x k : ℕ) : Nat.shiftLeft x (32 * k) = x * (4294967296 : ℕ)^k := by
  change x <<< (32*k) = _
  rw [Nat.shiftLeft_eq, pow_mul]
  rfl

lemma shR (x k i : ℕ) : cell (Nat.shiftRight x (32*k)) i = cell x (k+i) := by
  change cell (x >>> (32*k)) i = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul, cell, cell, Nat.div_div_eq_div_mul, pow_add]
  rfl

lemma lo {x y k i : ℕ} (hi : i < k) :
    cell (x+y*(4294967296 : ℕ)^k) i = cell x i := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k from hi)
  rw [hm, pow_add, pow_succ, show y*((4294967296 : ℕ)^i*(4294967296 : ℕ)*(4294967296 : ℕ)^m)=(4294967296 : ℕ)^i*((4294967296 : ℕ)*(y*(4294967296 : ℕ)^m)) by ring,
      cell, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  rfl

lemma high {x y k i : ℕ} (hx : x < (4294967296 : ℕ)^k) (hi : k ≤ i) :
    cell (x+y*(4294967296 : ℕ)^k) i = cell y (i-k) := by
  rw [cell, show (4294967296 : ℕ)^i = (4294967296 : ℕ)^k*(4294967296 : ℕ)^(i-k) by rw [←pow_add, Nat.add_sub_of_le hi],
      ←Nat.div_div_eq_div_mul, Nat.mul_comm y, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hx, zero_add]
  rfl

lemma shifted {k i : ℕ} (x : ℕ) :
    cell (Nat.shiftLeft x (32*k)) i = if k ≤ i then cell x (i-k) else 0 := by
  rw [sh, ←zero_add (x * (4294967296 : ℕ)^k)]
  split
  · exact high (by positivity) ‹_›
  · rw [lo (by omega : i < k)]
    simp [cell]

lemma cell_add (x y i : ℕ) (h : ∀ j ≤ i, cell x j + cell y j < (4294967296 : ℕ)) :
    cell (x+y) i = cell x i + cell y i := by
  have carry : ∀ k ≤ i, x % (4294967296 : ℕ)^k + y % (4294967296 : ℕ)^k < (4294967296 : ℕ)^k := by
    intro k hk
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      have ih' := ih (by omega)
      rw [pow_succ, Nat.mod_mul, Nat.mod_mul (x:=y)]
      change x % (4294967296 : ℕ)^k + (4294967296 : ℕ)^k * cell x k + (y % (4294967296 : ℕ)^k + (4294967296 : ℕ)^k * cell y k) < (4294967296 : ℕ)^k * (4294967296 : ℕ)
      have b := Nat.mul_le_mul_left ((4294967296 : ℕ)^k) (show cell x k + cell y k + 1 ≤ (4294967296 : ℕ) from h k (by omega))
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at b
      omega
  rw [cell, Nat.add_div (by positivity), if_neg (by have := carry i le_rfl;omega), add_zero,
      Nat.add_mod]
  exact Nat.mod_eq_of_lt (h i le_rfl)

lemma bound_append {x y m n : ℕ} (hx : x < (4294967296 : ℕ)^m) (hy : y < (4294967296 : ℕ)^n) :
    x + y * (4294967296 : ℕ)^m < (4294967296 : ℕ)^(m+n) := by
  rw [pow_add, Nat.mul_comm y]
  have b := Nat.mul_le_mul_left ((4294967296 : ℕ)^m) (show y+1 ≤ (4294967296 : ℕ)^n from hy)
  rw [Nat.mul_succ] at b
  omega

def prod (n : ℕ) := (Nat.digits 10 n).prod

lemma dig {n : ℕ} (h : 0 < n) : prod n = (n%10)*prod (n/10) := by
  simp [prod,Nat.digits_def' (by decide : 1 < 10) h]

lemma top_ok (n : ℕ) (hp : 0 < n) (hl : n < 1000) : top n = prod n := by
  change (if Nat.beq (n/10) 0 then n%10 else if Nat.beq (n/100) 0 then n%10*(n/10)
    else n%10*(n/10%10)*(n/100)) = _
  simp only [Nat.beq_eq]
  rw [dig hp]
  split
  · rename_i h
    simp [h,prod]
  · rw [dig (show 0 < n/10 by omega), Nat.div_div_eq_div_mul, show 10*10=100 by rfl]
    split
    · rename_i h
      rw [show n/10%10=n/10 by omega, h]
      simp [prod]
    · rw [dig (show 0 < n/100 by omega)]
      rw [show n/100%10=n/100 by omega,show n/100/10=0 by omega]
      simp [prod, mul_assoc]

lemma decade_ok {n : ℕ} (hp : 100 ≤ n) (hl : n < 100000) :
    decade n = prod n := by
  change top (n/100) * (n%10*(n/10%10)) = _
  rw [dig (show 0 < n by omega), dig (show 0 < n/10 by omega), Nat.div_div_eq_div_mul,
      top_ok _ (by omega) (by omega)]
  ring

lemma prod_lt (n : ℕ) (hp : 0 < n) : prod n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [dig hp]
    by_cases e : n/10=0
    · simp [e,prod,Nat.mod_eq_of_lt (by omega : n<10)]
    · have b := Nat.mul_le_mul (show n%10 ≤ 10 by omega)
        (ih (n/10) (Nat.div_lt_self hp (by decide)) (by omega))
      omega


/-- Consecutive values are separated by k columns. -/
def Seq (x k c : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ j < c, ∀ t < k, cell x (j*k+t) = if t = 0 then f j else 0

lemma cell_single {x : ℕ} (hx : x < (4294967296 : ℕ)) (i : ℕ) :
    cell x i = if i = 0 then x else 0 := by
  by_cases e : i = 0
  · simp [e,cell,Nat.mod_eq_of_lt hx]
  · have h : x < (4294967296 : ℕ)^i := hx.trans_le (by simpa using Nat.pow_le_pow_right (show 0 < (4294967296 : ℕ) by decide) (show 1 ≤ i by omega))
    simp [e,cell,Nat.div_eq_of_lt h]

lemma seq_bound {x k c M i : ℕ} {f : ℕ → ℕ} (hx : Seq x k c f)
    (hk : 0 < k) (hi : i < c*k) (hf : ∀ j < c, f j < M) :
    cell x i < M := by
  have hj := (Nat.div_lt_iff_lt_mul hk).mpr hi
  have v := hx _ hj _ (Nat.mod_lt i hk)
  rw [Nat.mul_comm, Nat.div_add_mod] at v
  rw [v]
  specialize hf _ hj
  split <;> omega

lemma geom_ok {x k c : ℕ} (hk : 0 < k) (hx : x < 100000) (hc : c ≤ 10) :
    x * geom (32*k) c < (4294967296 : ℕ)^(c*k) ∧
    Seq (x * geom (32*k) c) k c (fun j => x*j) := by
  induction c with
  | zero =>
    constructor
    · simp [geom]
    · intro j hj; omega
  | succ c ih =>
    obtain ⟨hb,hs⟩ := ih (by omega)
    have hx' : x*c < (4294967296 : ℕ) := by
      have := Nat.mul_le_mul_left x (show c ≤ 9 by omega)
      omega
    have e : x * geom (32*k) (c+1) =
        x * geom (32*k) c + x*c * (4294967296 : ℕ)^(c*k) := by
      change x * (Nat.shiftLeft c (c*(32*k)) + geom (32*k) c) = _
      rw [show c*(32*k)=32*(c*k) by ring, sh]; ring
    rw [e]
    constructor
    · rw [Nat.succ_mul c k]
      exact bound_append hb (hx'.trans_le (by simpa using Nat.pow_le_pow_right (show 0 < (4294967296 : ℕ) by decide) hk))
    · intro j hj t ht
      by_cases h : j = c
      · subst j
        rw [high hb (by omega), Nat.add_sub_cancel_left, cell_single hx']
      · have lt : j*k+t < c*k := by
          have b := Nat.mul_le_mul_right k (show j+1 ≤ c by omega)
          rw [Nat.succ_mul] at b
          omega
        rw [lo lt]
        exact hs j (by omega) t ht

def rows (k a c : ℕ) := decSeq (10*(32*k)) c a * geom (32*k) 10

lemma rows_ok {k a c : ℕ} (hk : 0 < k) (ha : 100 ≤ a) (hc : a+c ≤ 100000) :
    Seq (rows k a c) k (10*c) (fun j => prod (10*a+j)) := by
  induction c generalizing a with
  | zero => intro j hj; omega
  | succ c ih =>
    have hd := decade_ok ha (show a < 100000 by omega)
    have hu : decade a < 100000 := hd ▸ (prod_lt _ (by omega : 0 < a)).trans_lt (by omega)
    obtain ⟨hb, hs⟩ := geom_ok hk hu (le_refl 10)
    have e : rows k a (c+1) =
        decade a * geom (32*k) 10 + rows k (a+1) c * (4294967296 : ℕ)^(10*k) := by
      unfold rows
      change (decade a + Nat.shiftLeft (decSeq (10*(32*k)) c (a+1)) (10*(32*k))) *
        geom (32*k) 10 = _
      rw [show 10*(32*k)=32*(10*k) by ring, sh]
      ring
    rw [e]
    intro j hj t ht
    by_cases h : j < 10
    · have lt : j*k+t < 10*k := by
        have b := Nat.mul_le_mul_right k (show j+1 ≤ 10 by omega)
        rw [Nat.succ_mul] at b
        omega
      rw [lo lt,hs j h t ht,hd]
      dsimp only
      rw [dig (show 0 < 10*a+j by omega),
        show (10*a+j)%10=j by omega,show (10*a+j)/10=a by omega,Nat.mul_comm (prod a)]
    · have b := Nat.mul_le_mul_right k (show 10 ≤ j by omega)
      rw [high hb (by omega : 10*k ≤ j*k+t), show j*k+t-10*k=(j-10)*k+t by
        rw [Nat.sub_mul];omega]
      have v := ih (a:=a+1) (by omega) (by omega) (j-10) (by omega) t ht
      dsimp only at v
      rw [show 10*(a+1)+(j-10)=10*a+j by omega] at v
      exact v

lemma tile_ok {k n c : ℕ} (hk : 0 < k) (hn : 1000 ≤ n) (hc : n+c ≤ 1000000) :
    Seq (tile (32*k) n c) k c (fun j => prod (n+j)) := by
  intro j hj t ht
  change cell (Nat.shiftRight
    (rows k (n/10) ((n+c+9)/10-n/10)) ((n%10)*(32*k))) _ = _
  rw [show (n%10)*(32*k)=32*((n%10)*k) by ring, shR,
    show n%10*k+(j*k+t)=(n%10+j)*k+t by ring]
  have v := rows_ok (a:=n/10) (c:=(n+c+9)/10-n/10) hk (by omega) (by omega)
    (n%10+j) (by omega) t ht
  dsimp only at v
  rw [show 10*(n/10)+(n%10+j)=n+j by omega] at v
  exact v


lemma copies_ok {x k : ℕ} (hk : 0 < k) (hx : x < (4294967296 : ℕ)) (c : ℕ) :
    Seq (copies (32*k) x c) k c (fun _ => x) := by
  let z := (4294967296 : ℕ)^k
  have hz : 1 < z := Nat.one_lt_pow hk.ne' (by decide)
  have formula (m : ℕ) : copies (32*k) x m = x * ∑ i ∈ range m, z^i := by
    change x * ((Nat.shiftLeft 1 (32*k*m) - 1)/(Nat.shiftLeft 1 (32*k)-1)) = _
    rw [Nat.mul_assoc, sh, sh, one_mul, one_mul, pow_mul]
    have hm := (geom_sum_mul_of_one_le (show 1 ≤ z by omega) m).symm
    change x * ((z^m-1)/(z-1)) = _
    rw [hm, Nat.mul_div_cancel _ (by omega)]
  induction c with
  | zero => intro j hj; omega
  | succ c ih =>
    have e : copies (32*k) x (c+1) = x + copies (32*k) x c * (4294967296 : ℕ)^k := by
      rw [formula,formula,sum_range_succ']
      simp_rw [pow_succ]
      rw [←sum_mul]
      change x * ((∑ i ∈ range c, z ^ i) * z + 1) = x + x * (∑ i ∈ range c, z^i) * z
      ring
    have hu : x < (4294967296 : ℕ)^k := hx.trans_le (by simpa using Nat.pow_le_pow_right (show 0 < (4294967296 : ℕ) by decide) hk)
    rw [e]
    intro j hj t ht
    cases j with
    | zero =>
      rw [Nat.zero_mul,zero_add,lo ht,cell_single hx]
    | succ j =>
      rw [Nat.succ_mul j k, high hu (by omega : k ≤ j*k+k+t),
        show j*k+k+t-k=j*k+t by omega]
      exact ih j (by omega) t ht

def up (s k : ℕ) := (s+k-1)/k

lemma up_le {s t k : ℕ} (hk : 0 < k) : up s k ≤ t ↔ s ≤ t*k := by
  have h := Nat.div_lt_iff_lt_mul (x:=s+k-1) (y:=t+1) hk
  rw [Nat.succ_mul] at h
  unfold up
  omega

lemma up_first (s : ℕ) {k : ℕ} (hk : 0 < k) : s ≤ up s k * k :=
  (up_le hk).mp le_rfl

lemma up_before {s t k : ℕ} (hk : 0 < k) : t < up s k ↔ t*k < s :=
  lt_iff_lt_of_le_iff_le (up_le hk)

lemma range_bound {x s len k a : ℕ} {f : ℕ → ℕ} (hk : 0 < k)
    (hs : s ≤ a*k) (h : Seq x k (up (s+len) k - a) f)
    (hu : ∀ j < up (s+len) k - a, f j < 1000000) (i : ℕ) (hi : i < len) :
    cell (Nat.shiftLeft x (32*(a*k-s))) i < 1000000 := by
  rw [shifted]
  split
  · apply seq_bound h hk _ hu
    rw [Nat.sub_mul]
    have := up_first (s+len) hk
    omega
  · decide

lemma range_value {x s len k a t : ℕ} {f : ℕ → ℕ} (hk : 0 < k)
    (hs : s ≤ a*k) (h : Seq x k (up (s+len) k - a) f)
    (ht : a ≤ t) (i : ℕ) (hi : i < len) (he : s+i=t*k) :
    cell (Nat.shiftLeft x (32*(a*k-s))) i = f (t-a) := by
  have hlt := (up_before (s:=s+len) (t:=t) hk).mpr (by omega)
  have b := Nat.mul_le_mul_right k ht
  rw [shifted, if_pos (by omega), show i-(a*k-s)=(t-a)*k+0 by rw [Nat.sub_mul];omega,
    h (t-a) (by omega) 0 hk,if_pos rfl]


lemma small_spec {s len k : ℕ} (hk : 0 < k) (ku : k < 1000) (i : ℕ) (hi : i < len) :
    cell (small s len k) i < 1000000 ∧ (k ∣ s+i → cell (small s len k) i = prod k) := by
  have hu : top k < 1000 := by rw [top_ok k hk ku];exact (prod_lt k hk).trans_lt ku
  let a := up s k
  have hc := copies_ok hk (show top k < (4294967296 : ℕ) by omega) (up (s+len) k - a)
  have hs := up_first s hk
  constructor
  · exact range_bound hk hs hc (by intros;omega) i hi
  · intro hd
    have he := (Nat.div_mul_cancel hd).symm
    have le : a ≤ (s+i)/k := (up_le hk).mpr (by omega)
    exact (range_value hk hs hc le i hi he).trans (top_ok k hk ku)

lemma large_spec {s len k : ℕ} (hsz : s+len ≤ 1000000) (hk : 0 < k) (i : ℕ) (hi : i < len) :
    cell (large s len k) i < 1000000 ∧
    (∀ t, 1000 ≤ t → s+i = t*k → cell (large s len k) i = prod t) := by
  let a := max 1000 (up s k)
  let u := up (s+len) k
  have hs : s ≤ a*k := (up_le hk).mp (le_max_right _ _)
  have ha : 1000 ≤ a := le_max_left _ _
  have hu : u ≤ 1000000 :=
    (up_le hk).mpr (hsz.trans (Nat.le_mul_of_pos_right _ hk))
  have eq : large s len k =
      if u ≤ a then 0 else Nat.shiftLeft (tile (32*k) a (u-a)) (32*(a*k-s)) := by
    change (let n := if Nat.ble 1000 (up s k) then up s k else 1000
            if Nat.ble u n then 0 else Nat.shiftLeft (tile (32*k) n (u-n)) (32*(n*k-s))) = _
    simp only [Nat.ble_eq, a, max_def]
  rw [eq]
  have bounds (t : ℕ) (ht : 1000 ≤ t) (he : s+i = t*k) : a ≤ t ∧ t < u :=
    ⟨max_le ht ((up_le hk).mpr (by omega)), (up_before hk).mpr (by omega)⟩
  split
  · constructor
    · simp [cell]
    · intro t ht he
      have := bounds t ht he
      omega
  · have ht := tile_ok (k:=k) (n:=a) (c:=u-a) hk ha (by omega)
    constructor
    · apply range_bound hk hs ht _ i hi
      intro j hj
      change j < u-a at hj
      exact (prod_lt (a+j) (by omega)).trans_lt (by omega)
    · intro t hb he
      obtain ⟨hl,_⟩ := bounds t hb he
      have v := range_value hk hs ht hl i hi he
      simpa only [Nat.add_sub_of_le hl] using v

lemma total_spec {s len m : ℕ} (hsz : s+len ≤ 1000000) (hm : m ≤ 999)
    (i : ℕ) (hi : i < len) :
    cell (total s len m) i ≤ 2000000*m ∧
    cell (total s len m) i = (∑ j ∈ range m, cell (small s len (j+1)) i) +
      (∑ j ∈ range m, cell (large s len (j+1)) i) := by
  induction m generalizing i with
  | zero => simp [total,cell]
  | succ m ih =>
    have h (j : ℕ) (hj : j < len) :
        cell (small s len (m+1)) j + cell (large s len (m+1)) j < 2000000 := by
      have := (small_spec (s:=s) (k:=m+1) (by omega) (by omega) j hj).1
      have := (large_spec (k:=m+1) hsz (by omega) j hj).1
      omega
    have inner (j : ℕ) (hj : j < len) := cell_add (small s len (m+1)) (large s len (m+1)) j
      (fun l hl => (h l (by omega)).trans (by decide))
    change cell (total s len m + (small s len (m+1) + large s len (m+1))) i ≤ _ ∧
      cell (total s len m + (small s len (m+1) + large s len (m+1))) i = _
    rw [cell_add, inner i hi, sum_range_succ,sum_range_succ]
    · have v := ih (by omega) i hi
      have := h i hi
      constructor <;> omega
    · intro j hj
      have := (ih (by omega) j (by omega)).1
      rw [inner j (by omega)]
      have := h j (by omega)
      omega


/-- Each input divisor has a distinct place in one of the two sums. -/
lemma mapped (D : Finset ℕ) (f g : ℕ → ℕ)
    (ok : ∀ d ∈ D, 0 < g d ∧ g d < 1000 ∧ f (g d - 1) = prod d)
    (inj : Set.InjOn g D) :
    ∑ d ∈ D, prod d ≤ ∑ j ∈ range 999, f j := by
  let u (d : ℕ) := g d - 1
  have sub : D.image u ⊆ range 999 := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    apply mem_range.mpr
    have := ok d hd
    unfold u
    omega
  have h : Set.InjOn u D := by
    intro x hx y hy e
    have := ok x hx
    have := ok y hy
    apply inj hx hy
    unfold u at e
    omega
  refine le_trans ?_ (sum_le_sum_of_subset (f:=f) sub)
  rw [sum_image h]
  exact le_of_eq (sum_congr rfl (fun d hd => (ok d hd).2.2.symm))

lemma covers {s len : ℕ} (hp : 0 < s) (hsz : s+len ≤ 1000000) (i : ℕ) (hi : i < len) :
    digitProductSum (s+i) ≤ cell (total s len 999) i := by
  rw [(total_spec hsz (le_refl 999) i hi).2]
  change ∑ d ∈ (s+i).divisors, prod d ≤ _
  rw [←sum_filter_add_sum_filter_not (s+i).divisors (fun d => d<1000)]
  apply Nat.add_le_add
  · apply mapped _ _ (fun x => x)
    · intro d hd
      obtain ⟨hd,hl⟩ := mem_filter.mp hd
      have hv := (Nat.mem_divisors.mp hd).1
      have pos := Nat.pos_of_dvd_of_pos hv (by omega)
      refine ⟨pos,hl,?_⟩
      rw [Nat.sub_add_cancel pos]
      exact (small_spec pos hl i hi).2 hv
    · exact fun _ _ _ _ e => e
  · apply mapped _ _ (fun x => (s+i)/x)
    · intro d hd
      obtain ⟨hd,hl⟩ := mem_filter.mp hd
      have hv := (Nat.mem_divisors.mp hd).1
      have pos := Nat.div_pos (Nat.le_of_dvd (by omega) hv) (by omega)
      have lt : (s+i)/d < 1000 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      refine ⟨pos,lt,?_⟩
      rw [Nat.sub_add_cancel pos]
      exact (large_spec hsz pos i hi).2 d (by omega) (Nat.mul_div_cancel' hv).symm
    · intro x hx y hy e
      have hx' := (Nat.mem_divisors.mp (mem_filter.mp hx).1).1
      have hy' := (Nat.mem_divisors.mp (mem_filter.mp hy).1).1
      have h := congrArg (fun d => (s+i)/d) e
      exact (Nat.div_div_self hx' (by omega)).symm.trans (h.trans (Nat.div_div_self hy' (by omega)))

lemma bit_cell (x i : ℕ) : x.testBit (32*i+31) = (cell x i).testBit 31 := by
  have h : cell x i = (x >>> (32*i)) % 2^32 := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul,cell];rfl
  rw [h,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  rfl

lemma mask_cell {len x i : ℕ} (h : x < (4294967296 : ℕ)) (hi : i < len) :
    cell (copies 32 x len) i = x := by
  simpa using copies_ok (k:=1) (by decide) h len i hi 0 (by decide)

def Good (a b : ℕ) : Prop := ∀ n, a ≤ n → n < b → digitProductSum n + 22 < n

lemma block (s len : ℕ) (hp : 0 < s) (hsz : s+len ≤ 1000000)
    (ok : valid s len = true) : Good s (s+len) := by
  intro n hlo hhi
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hlo
  have hi : i < len := by omega
  have coeff := covers hp hsz i hi
  let a := total s len 999
  let b := copies 32 ((2147483670 : ℕ)-s) len
  let mask := copies 32 (2147483648 : ℕ) len
  have hz : (a+b) &&& mask = 0 := Nat.eq_of_beq_eq_true ok
  have low := congrArg (fun x : ℕ => x.testBit (32*i+31)) hz
  simp only [Nat.zero_testBit] at low
  have mask_eq : cell mask i = (2147483648 : ℕ) := mask_cell (by decide) hi
  rw [Nat.testBit_and,bit_cell,bit_cell,mask_eq,show ((2147483648 : ℕ)).testBit 31 = true by decide,
    Bool.and_true] at low
  have val (j : ℕ) (hj : j ≤ i) : cell a j + cell b j < (4294967296 : ℕ) := by
    have t : cell a j ≤ 2000000*999 := (total_spec hsz (le_refl 999) j (by omega)).1
    have m : cell b j = (2147483670 : ℕ)-s := mask_cell (by omega) (by omega)
    omega
  rw [cell_add a b i val,show cell b i = (2147483670 : ℕ)-s from mask_cell (by omega) hi,
      Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at low
  have e : cell b i = (2147483670 : ℕ)-s := mask_cell (by omega) hi
  have u := val i le_rfl
  change digitProductSum (s+i) ≤ cell a i at coeff
  norm_num at low
  omega

lemma cat {a b c : ℕ} (x : Good a b) (y : Good b c) : Good a c := by
  intro n h g
  rcases lt_or_ge n b with l | l
  · exact x n h l
  · exact y n l g

/- The first excluded value does exceed its index. -/
set_option maxHeartbeats 0 in
lemma boundary : digitProductSum 798 = 933 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b0 : Good 799 888 :=
  block 799 89 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b1 : Good 888 988 :=
  block 888 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b2 : Good 988 998 :=
  block 988 10 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b3 : Good 998 1584 :=
  block 998 586 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b4 : Good 1584 1998 :=
  block 1584 414 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b5 : Good 1998 2988 :=
  block 1998 990 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b6 : Good 2988 3996 :=
  block 2988 1008 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b7 : Good 3996 4998 :=
  block 3996 1002 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b8 : Good 4998 5988 :=
  block 4998 990 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b9 : Good 5988 7996 :=
  block 5988 2008 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b10 : Good 7996 9996 :=
  block 7996 2000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b11 : Good 9996 15996 :=
  block 9996 6000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b12 : Good 15996 22996 :=
  block 15996 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b13 : Good 22996 29988 :=
  block 22996 6992 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b14 : Good 29988 36988 :=
  block 29988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b15 : Good 36988 43988 :=
  block 36988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b16 : Good 43988 50988 :=
  block 43988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b17 : Good 50988 57988 :=
  block 50988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b18 : Good 57988 64988 :=
  block 57988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b19 : Good 64988 71988 :=
  block 64988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b20 : Good 71988 78988 :=
  block 71988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b21 : Good 78988 85988 :=
  block 78988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b22 : Good 85988 92988 :=
  block 85988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b23 : Good 92988 99988 :=
  block 92988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b24 : Good 99988 106988 :=
  block 99988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b25 : Good 106988 113988 :=
  block 106988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b26 : Good 113988 120988 :=
  block 113988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b27 : Good 120988 127988 :=
  block 120988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b28 : Good 127988 134988 :=
  block 127988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b29 : Good 134988 141988 :=
  block 134988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b30 : Good 141988 148988 :=
  block 141988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b31 : Good 148988 155988 :=
  block 148988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b32 : Good 155988 162988 :=
  block 155988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b33 : Good 162988 169988 :=
  block 162988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b34 : Good 169988 176988 :=
  block 169988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b35 : Good 176988 183988 :=
  block 176988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b36 : Good 183988 190988 :=
  block 183988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b37 : Good 190988 197988 :=
  block 190988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b38 : Good 197988 204988 :=
  block 197988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b39 : Good 204988 211988 :=
  block 204988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b40 : Good 211988 218988 :=
  block 211988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b41 : Good 218988 225988 :=
  block 218988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b42 : Good 225988 232988 :=
  block 225988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b43 : Good 232988 239988 :=
  block 232988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b44 : Good 239988 246988 :=
  block 239988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b45 : Good 246988 253988 :=
  block 246988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b46 : Good 253988 260988 :=
  block 253988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b47 : Good 260988 267988 :=
  block 260988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b48 : Good 267988 274988 :=
  block 267988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b49 : Good 274988 281988 :=
  block 274988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b50 : Good 281988 288988 :=
  block 281988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b51 : Good 288988 295988 :=
  block 288988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b52 : Good 295988 302988 :=
  block 295988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b53 : Good 302988 309988 :=
  block 302988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b54 : Good 309988 316988 :=
  block 309988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b55 : Good 316988 323988 :=
  block 316988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b56 : Good 323988 330988 :=
  block 323988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b57 : Good 330988 337988 :=
  block 330988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b58 : Good 337988 344988 :=
  block 337988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b59 : Good 344988 351988 :=
  block 344988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b60 : Good 351988 358988 :=
  block 351988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b61 : Good 358988 365988 :=
  block 358988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b62 : Good 365988 372988 :=
  block 365988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b63 : Good 372988 379988 :=
  block 372988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b64 : Good 379988 386988 :=
  block 379988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b65 : Good 386988 393988 :=
  block 386988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b66 : Good 393988 400988 :=
  block 393988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b67 : Good 400988 407988 :=
  block 400988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b68 : Good 407988 414988 :=
  block 407988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b69 : Good 414988 421988 :=
  block 414988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b70 : Good 421988 428988 :=
  block 421988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b71 : Good 428988 435988 :=
  block 428988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b72 : Good 435988 442988 :=
  block 435988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b73 : Good 442988 449988 :=
  block 442988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b74 : Good 449988 456988 :=
  block 449988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b75 : Good 456988 463988 :=
  block 456988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b76 : Good 463988 470988 :=
  block 463988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b77 : Good 470988 477988 :=
  block 470988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b78 : Good 477988 484988 :=
  block 477988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b79 : Good 484988 491988 :=
  block 484988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b80 : Good 491988 498988 :=
  block 491988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b81 : Good 498988 505988 :=
  block 498988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b82 : Good 505988 512988 :=
  block 505988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b83 : Good 512988 519988 :=
  block 512988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b84 : Good 519988 526988 :=
  block 519988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b85 : Good 526988 533988 :=
  block 526988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b86 : Good 533988 540988 :=
  block 533988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b87 : Good 540988 547988 :=
  block 540988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b88 : Good 547988 554988 :=
  block 547988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b89 : Good 554988 561988 :=
  block 554988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b90 : Good 561988 568988 :=
  block 561988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b91 : Good 568988 575988 :=
  block 568988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b92 : Good 575988 582988 :=
  block 575988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b93 : Good 582988 589988 :=
  block 582988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b94 : Good 589988 596988 :=
  block 589988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b95 : Good 596988 603988 :=
  block 596988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b96 : Good 603988 610988 :=
  block 603988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b97 : Good 610988 617988 :=
  block 610988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b98 : Good 617988 624988 :=
  block 617988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b99 : Good 624988 631988 :=
  block 624988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b100 : Good 631988 638988 :=
  block 631988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b101 : Good 638988 645988 :=
  block 638988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b102 : Good 645988 652988 :=
  block 645988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b103 : Good 652988 659988 :=
  block 652988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b104 : Good 659988 666988 :=
  block 659988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b105 : Good 666988 673988 :=
  block 666988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b106 : Good 673988 680988 :=
  block 673988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b107 : Good 680988 687988 :=
  block 680988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b108 : Good 687988 694988 :=
  block 687988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b109 : Good 694988 701988 :=
  block 694988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b110 : Good 701988 708988 :=
  block 701988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b111 : Good 708988 715988 :=
  block 708988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b112 : Good 715988 722988 :=
  block 715988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b113 : Good 722988 729988 :=
  block 722988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b114 : Good 729988 736988 :=
  block 729988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b115 : Good 736988 743988 :=
  block 736988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b116 : Good 743988 750988 :=
  block 743988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b117 : Good 750988 757988 :=
  block 750988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b118 : Good 757988 764988 :=
  block 757988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b119 : Good 764988 771988 :=
  block 764988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b120 : Good 771988 778988 :=
  block 771988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b121 : Good 778988 785988 :=
  block 778988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b122 : Good 785988 792988 :=
  block 785988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b123 : Good 792988 799988 :=
  block 792988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b124 : Good 799988 806988 :=
  block 799988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b125 : Good 806988 813988 :=
  block 806988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b126 : Good 813988 820988 :=
  block 813988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b127 : Good 820988 827988 :=
  block 820988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b128 : Good 827988 834988 :=
  block 827988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b129 : Good 834988 841988 :=
  block 834988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b130 : Good 841988 848988 :=
  block 841988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b131 : Good 848988 855988 :=
  block 848988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b132 : Good 855988 862988 :=
  block 855988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b133 : Good 862988 869988 :=
  block 862988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b134 : Good 869988 876988 :=
  block 869988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b135 : Good 876988 883988 :=
  block 876988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b136 : Good 883988 890988 :=
  block 883988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b137 : Good 890988 897988 :=
  block 890988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b138 : Good 897988 904988 :=
  block 897988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b139 : Good 904988 911988 :=
  block 904988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b140 : Good 911988 918988 :=
  block 911988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b141 : Good 918988 925988 :=
  block 918988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b142 : Good 925988 932988 :=
  block 925988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b143 : Good 932988 939988 :=
  block 932988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b144 : Good 939988 946988 :=
  block 939988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b145 : Good 946988 953988 :=
  block 946988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b146 : Good 953988 960988 :=
  block 953988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b147 : Good 960988 967988 :=
  block 960988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b148 : Good 967988 974988 :=
  block 967988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b149 : Good 974988 981988 :=
  block 974988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b150 : Good 981988 988988 :=
  block 981988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b151 : Good 988988 995988 :=
  block 988988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b152 : Good 995988 1000000 :=
  block 995988 4012 (by decide) (by decide) (by decide +kernel)

theorem interval : Good 799 1000000 :=
  (cat (cat (cat (cat (cat (cat (cat b0 b1) (cat b2 b3)) (cat (cat b4 b5) (cat b6 (cat b7 b8)))) (cat (cat (cat b9 b10) (cat b11 (cat b12 b13))) (cat (cat b14 b15) (cat b16 (cat b17 b18))))) (cat (cat (cat (cat b19 b20) (cat b21 b22)) (cat (cat b23 b24) (cat b25 (cat b26 b27)))) (cat (cat (cat b28 b29) (cat b30 (cat b31 b32))) (cat (cat b33 b34) (cat b35 (cat b36 b37))))))
    (cat (cat (cat (cat (cat b38 b39) (cat b40 b41)) (cat (cat b42 b43) (cat b44 (cat b45 b46)))) (cat (cat (cat b47 b48) (cat b49 (cat b50 b51))) (cat (cat b52 b53) (cat b54 (cat b55 b56))))) (cat (cat (cat (cat b57 b58) (cat b59 b60)) (cat (cat b61 b62) (cat b63 (cat b64 b65)))) (cat (cat (cat b66 b67) (cat b68 (cat b69 b70))) (cat (cat b71 b72) (cat b73 (cat b74 b75)))))))
    (cat (cat (cat (cat (cat (cat b76 b77) (cat b78 b79)) (cat (cat b80 b81) (cat b82 (cat b83 b84)))) (cat (cat (cat b85 b86) (cat b87 (cat b88 b89))) (cat (cat b90 b91) (cat b92 (cat b93 b94))))) (cat (cat (cat (cat b95 b96) (cat b97 b98)) (cat (cat b99 b100) (cat b101 (cat b102 b103)))) (cat (cat (cat b104 b105) (cat b106 (cat b107 b108))) (cat (cat b109 b110) (cat b111 (cat b112 b113))))))
    (cat (cat (cat (cat (cat b114 b115) (cat b116 b117)) (cat (cat b118 b119) (cat b120 (cat b121 b122)))) (cat (cat (cat b123 b124) (cat b125 (cat b126 b127))) (cat (cat b128 b129) (cat b130 (cat b131 b132))))) (cat (cat (cat (cat b133 b134) (cat b135 (cat b136 b137))) (cat (cat b138 b139) (cat b140 (cat b141 b142)))) (cat (cat (cat b143 b144) (cat b145 (cat b146 b147))) (cat (cat b148 b149) (cat b150 (cat b151 b152))))))))

/- The best uniform additive margin in this interval is 23. -/
set_option maxHeartbeats 0 in
theorem sharp : IsLeast {g : ℕ | ∃ n, 799 ≤ n ∧ n < 1000000 ∧
    g = n - digitProductSum n} 23 := by
  constructor
  · refine ⟨998, by decide, by decide, ?_⟩
    decide +kernel
  · rintro _ ⟨n, hn, hu, rfl⟩
    have h := interval n hn hu
    omega

end DivisorSieve093811

theorem result : OMA.R_oeis_a093811_R2_H1_R1.H1 := by
  intro n hn hu
  have h := DivisorSieve093811.interval n hn hu
  omega

end Compose093811Child1

namespace Compose093811Child2

/- Adapted from DhruRules/oeis-a397257@a1bb5c644c32a3afc29190e080d7695d6ce65ef7 (Dhruvik Patel, with OpenAI Codex), Apache-2.0.
   Changes: joined into one file and cut down to the range from 10^6 up; a sharper tail estimate (floor quotients with
   the same leading digits have spaced last digits); a new, much shorter interval list; evaluation functions rewritten
   for the kernel; the tail bounds are recomputed instead of stored. -/
-- Credit: @DhruRules (method and certificates), @Pampasgras (port)

/-! The sum over the divisors d of n of the digit product of d is below n for every n ≥ 10^6.
On an interval a ≤ n < b, the divisors n/m with m ≤ k are bounded one by one through the largest digit product
between (a-1)/m+1 and (b-1)/m; the divisors n/m with m > k are bounded together by a recursion on the last digit
of n. Interval lists cover 10^6 ≤ n < 10^9 for divisors and 10^9 ≤ n < 10^10 for all floor quotients; in the second
form the bound passes from n/10 to n, which covers all larger n. -/

namespace A397257

def digitProduct (n : ℕ) : ℕ := (Nat.digits 10 n).prod

def mass (s : Finset ℕ) : ℕ := ∑ q ∈ s, digitProduct q

def quotients (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).image (n / ·)

def quotientSum (n : ℕ) : ℕ := mass (quotients n)

def initialSum (x : ℕ) : ℕ := mass (Finset.Icc 1 x)

theorem mass_mono {s t : Finset ℕ} (h : s ⊆ t) : mass s ≤ mass t :=
  Finset.sum_le_sum_of_subset h

theorem mass_union (s t : Finset ℕ) : mass (s ∪ t) ≤ mass s + mass t := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := digitProduct)
  unfold mass
  omega

theorem mass_image (s : Finset ℕ) (f : ℕ → ℕ) :
    mass (s.image f) ≤ ∑ i ∈ s, digitProduct (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases h : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem h]
      omega
    · simpa [mass, Finset.sum_insert h] using Nat.add_le_add_left ih (digitProduct (f a))

theorem divisorSum_le (n : ℕ) : mass n.divisors ≤ quotientSum n := by
  apply mass_mono
  intro d hd
  obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
  exact Finset.mem_image.mpr ⟨n / d,
    Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hpos,
      Nat.div_le_self _ _⟩, Nat.div_div_self hd hn⟩

theorem append_digit {p j : ℕ} (hp : 0 < p) (hj : j < 10) :
    digitProduct (10*p+j) = j * digitProduct p := by
  rw [digitProduct, Nat.add_comm, Nat.digits_add 10 (by decide) j p hj (Or.inr hp.ne')]
  rfl

theorem initialSum_succ (x : ℕ) :
    initialSum (x+1) = initialSum x + digitProduct (x+1) :=
  Finset.sum_Icc_succ_top (by omega) _

theorem initialSum_mono {x y : ℕ} (h : x ≤ y) : initialSum x ≤ initialSum y :=
  mass_mono (Finset.Icc_subset_Icc_right h)

theorem initialSum_children (x : ℕ) : initialSum (10*x+9) = 45*(1+initialSum x) := by
  induction x with
  | zero => decide
  | succ x ih =>
    have hstep (k : ℕ) (hk : k < 10) :
        initialSum ((10*x+9)+k+1) =
          initialSum ((10*x+9)+k) + k*digitProduct (x+1) := by
      rw [initialSum_succ]
      congr 1
      convert append_digit (p := x+1) (Nat.succ_pos _) hk using 2
      omega
    have aux (k : ℕ) (hk : k ≤ 10) : initialSum (10*x+9+k) =
        initialSum (10*x+9) + (∑ j ∈ Finset.range k, j) * digitProduct (x+1) := by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [show 10*x+9+(k+1) = (10*x+9+k)+1 by omega,
          hstep k (by omega), ihk (by omega), Finset.sum_range_succ, Nat.add_mul]
        omega
    have ten : (∑ j ∈ Finset.range 10, j) = 45 := by decide
    have hz := aux 10 (by decide)
    rw [ten, ih] at hz
    rw [show 10*(x+1)+9 = 10*x+9+10 by omega, hz, initialSum_succ]
    omega

theorem floor_append_le {t j m : ℕ} (hj : j < 10) (hm : 0 < m) (hmt : m ≤ t) :
    digitProduct ((10*t+j)/m) ≤ 9 * digitProduct (t/m) := by
  let y := (10*t+j)/m
  have hquot : y/10 = t/m := by
    change (10*t+j)/m/10 = t/m
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm m 10, ← Nat.div_div_eq_div_mul]
    congr 1
    omega
  have hd : digitProduct y = y%10 * digitProduct (t/m) := by
    conv_lhs => rw [← Nat.mod_add_div y 10]
    rw [Nat.add_comm, hquot, append_digit (Nat.div_pos hmt hm) (Nat.mod_lt _ (by decide))]
  exact hd.trans_le (Nat.mul_le_mul_right _ (by omega))

def tailSet (n K : ℕ) : Finset ℕ := (Finset.Icc (K+1) n).image (n / ·)

def tailMass (n K : ℕ) : ℕ := mass (tailSet n K)

theorem tail_range {n K q : ℕ} (hq : q ∈ tailSet n K) :
    0 < q ∧ q ≤ n/(K+1) := by
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hm
  exact ⟨Nat.div_pos hu (by omega), Nat.div_le_div_left hl (by omega)⟩

theorem tail_naive (n K : ℕ) : tailMass n K ≤ initialSum (n/(K+1)) :=
  mass_mono (fun _ hq => Finset.mem_Icc.mpr (tail_range hq))

private theorem mass_cover (s : Finset ℕ) (f : ℕ → Finset ℕ) :
    mass (s.biUnion f) ≤ ∑ q ∈ s, mass (f q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (mass_union _ _).trans (Nat.add_le_add_left ih _)

private def indices (t q : ℕ) := Finset.Icc (t/(q+1)+1) (t/q)
private def fiber (t r q : ℕ) := (indices t q).image (fun m => (10*t+r)/m)

private theorem mem_indices {t q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    m ∈ indices t q ↔ t/m=q := by
  constructor
  · intro h
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp h
    have a := (Nat.le_div_iff_mul_le hq).mp hi
    have b := (Nat.div_lt_iff_lt_mul (by omega : 0<q+1)).mp (show t/(q+1)< m by omega)
    exact Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using a)
      (by simpa [Nat.mul_comm] using b)
  · intro h
    have a := Nat.div_mul_le_self t m
    have b := Nat.lt_mul_div_succ t hm
    rw [h] at a b
    apply Finset.mem_Icc.mpr
    refine ⟨(Nat.div_lt_iff_lt_mul (by omega : 0<q+1)).mpr b,
      (Nat.le_div_iff_mul_le hq).mpr ?_⟩
    simpa [Nat.mul_comm] using a

private theorem parent_quot (t m : ℕ) {r : ℕ} (hr : r < 10) :
    (10*t+r)/m/10=t/m := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm m 10, ← Nat.div_div_eq_div_mul]
  congr 1
  omega

private theorem fiber_suffixes {t r q : ℕ} (hr : r < 10) (hq : 0<q) :
    fiber t r q ⊆ (Finset.range 10).image (10*q+·) := by
  intro v hv
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hv
  have hpos : 0< m := (Nat.succ_pos _).trans_le (Finset.mem_Icc.mp hm).1
  have hp := (mem_indices hq hpos).mp hm
  have hv := (parent_quot t m hr).trans hp
  refine Finset.mem_image.mpr ⟨(10*t+r)/m%10, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  omega

private def cut (x q : ℕ) := if q ≤ x then digitProduct q else 0

/-- children with last digit at least j: at most 10-j, and more than k of them force q to be small -/
private theorem count_children {t r q j : ℕ} (hr : r < 10) (hq : 0 < q) (hj : 0 < j) (hj9 : j < 10) :
    ((fiber t r q).filter (10*q+j ≤ ·)).card ≤ 10-j ∧
    ∀ k, 0 < k → k+1 ≤ ((fiber t r q).filter (10*q+j ≤ ·)).card → 10*k*(q*q) ≤ (10-j)*t := by
  constructor
  · have sub : (fiber t r q).filter (10*q+j ≤ ·) ⊆ Finset.Icc (10*q+j) (10*q+9) := by
      intro v hv
      obtain ⟨hv, lo⟩ := Finset.mem_filter.mp hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (fiber_suffixes hr hq hv)
      have := Finset.mem_range.mp hi
      exact Finset.mem_Icc.mpr ⟨lo, by omega⟩
    have := Finset.card_le_card sub
    rw [Nat.card_Icc] at this
    omega
  · intro k hk hc
    let a := t/(q+1)+1
    have sub : (fiber t r q).filter (10*q+j ≤ ·) ⊆
        (Finset.Icc a ((10*t+r)/(10*q+j))).image (fun m => (10*t+r)/m) := by
      intro v hv
      obtain ⟨hv, lo⟩ := Finset.mem_filter.mp hv
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
      have ha := (Finset.mem_Icc.mp hm).1
      have hpos : 0 < m := (Nat.succ_pos _).trans_le ha
      refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨ha, ?_⟩, rfl⟩
      have h1 := (Nat.le_div_iff_mul_le hpos).mp lo
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])
    have c1 := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Nat.card_Icc] at c1
    have c2 : a+k ≤ (10*t+r)/(10*q+j) := by omega
    have c3 := (Nat.le_div_iff_mul_le (by omega : 0 < 10*q+j)).mp c2
    have c4 : t < (q+1)*a := Nat.lt_mul_div_succ t (by omega)
    obtain ⟨u, hu⟩ : ∃ u, u = 10-j := ⟨_, rfl⟩
    have hju : j+u = 10 := by omega
    rw [← hu]
    have e0 : r*(q+1) ≤ 9*(q+1) := Nat.mul_le_mul_right _ (by omega)
    have e1 := Nat.mul_le_mul_right (q+1) c3
    have e2 := Nat.mul_le_mul_right (10*q+j) (Nat.succ_le_of_lt c4)
    have e3 : t*j+t*u = 10*t := by rw [← Nat.mul_add, hju, Nat.mul_comm]
    have e4 : 0 < k*q := Nat.mul_pos hk hq
    have e5 := Nat.zero_le (k*j*q)
    have e6 := Nat.zero_le (k*j)
    rw [Nat.succ_eq_add_one] at e2
    nlinarith

private theorem count_le {t r q j k C D : ℕ} (hr : r < 10) (hq : 0 < q) (hj : 0 < j) (hj9 : j < 10)
    (hk : 0 < k) (h : ¬ q*q*D ≤ C*t) (hd : (10-j)*D ≤ 10*k*C) :
    ((fiber t r q).filter (10*q+j ≤ ·)).card ≤ k := by
  by_contra hc
  have f := (count_children (t := t) hr hq hj hj9).2 k hk (by omega)
  have a := Nat.mul_le_mul_right C f
  have b := Nat.mul_le_mul_left (q*q) hd
  have c := Nat.mul_lt_mul_of_pos_left (show C*t < q*q*D by omega) (show 0 < 10-j by omega)
  nlinarith

private theorem digit_sum_count (s : Finset ℕ) {q : ℕ} (hq : 0 < q) (hs : s ⊆ (Finset.range 10).image (10*q+·)) :
    mass s = (∑ j ∈ Finset.Icc 1 9, (s.filter (10*q+j ≤ ·)).card) * digitProduct q := by
  have one : ∀ v ∈ s, digitProduct v = (∑ j ∈ Finset.Icc 1 9, if 10*q+j ≤ v then 1 else 0) * digitProduct q := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hs hv)
    have hi := Finset.mem_range.mp hi
    rw [append_digit hq hi]
    congr 1
    simp only [Nat.add_le_add_iff_left]
    have tab : ∀ i : Fin 10, i.val = ∑ j ∈ Finset.Icc 1 9, if j ≤ i.val then 1 else 0 := by decide +kernel
    exact tab ⟨i, hi⟩
  unfold mass
  rw [Finset.sum_congr rfl one, ← Finset.sum_mul, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => (Finset.card_filter _ _).symm)

private theorem cut_eq {t q C D : ℕ} (hD : 0 < D) :
    cut (C*t/D).sqrt q = (if q*q*D ≤ C*t then 1 else 0)*digitProduct q := by
  have h : q ≤ (C*t/D).sqrt ↔ q*q*D ≤ C*t := Nat.le_sqrt.trans (Nat.le_div_iff_mul_le hD)
  unfold cut
  simp only [h]
  split <;> simp

private theorem weigh {X t : ℕ} (c : ℕ → ℕ) (top : ∀ j, 0 < j → j < 10 → c j ≤ 10-j)
    (le : ∀ j k C D, 0 < j → j < 10 → 0 < k → ¬ X*D ≤ C*t → (10-j)*D ≤ 10*k*C → c j ≤ k) :
    ∑ j ∈ Finset.Icc 1 9, c j ≤ 9 + (3*(if X*10 ≤ 9*t then 1 else 0) + 3*(if X*10 ≤ 6*t then 1 else 0) +
      3*(if X*10 ≤ 4*t then 1 else 0) + 7*(if X*10 ≤ 3*t then 1 else 0) + 8*(if X*10 ≤ 2*t then 1 else 0) +
      12*(if X*20 ≤ 3*t then 1 else 0)) := by
  have ex : ∑ j ∈ Finset.Icc 1 9, c j = c 1+c 2+c 3+c 4+c 5+c 6+c 7+c 8+c 9 := by
    simp [Finset.sum_Icc_succ_top]
  rw [ex]
  have t1 := top 1 (by decide) (by decide)
  have t2 := top 2 (by decide) (by decide)
  have t3 := top 3 (by decide) (by decide)
  have t4 := top 4 (by decide) (by decide)
  have t5 := top 5 (by decide) (by decide)
  have t6 := top 6 (by decide) (by decide)
  have t7 := top 7 (by decide) (by decide)
  have t8 := top 8 (by decide) (by decide)
  have t9 := top 9 (by decide) (by decide)
  by_cases h6 : X*20 ≤ 3*t
  · rw [if_pos h6, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    clear le top
    omega
  rw [if_neg h6]
  by_cases h5 : X*10 ≤ 2*t
  · rw [if_pos h5, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    have b1 := le 1 6 3 20 (by decide) (by decide) (by decide) h6 (by decide)
    have b2 := le 2 6 3 20 (by decide) (by decide) (by decide) h6 (by decide)
    have b3 := le 3 5 3 20 (by decide) (by decide) (by decide) h6 (by decide)
    have b4 := le 4 4 3 20 (by decide) (by decide) (by decide) h6 (by decide)
    have b5 := le 5 4 3 20 (by decide) (by decide) (by decide) h6 (by decide)
    have b6 := le 6 3 3 20 (by decide) (by decide) (by decide) h6 (by decide)
    have b7 := le 7 2 3 20 (by decide) (by decide) (by decide) h6 (by decide)
    clear le top
    omega
  rw [if_neg h5]
  by_cases h4 : X*10 ≤ 3*t
  · rw [if_pos h4, if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    have b1 := le 1 5 2 10 (by decide) (by decide) (by decide) h5 (by decide)
    have b2 := le 2 4 2 10 (by decide) (by decide) (by decide) h5 (by decide)
    have b3 := le 3 4 2 10 (by decide) (by decide) (by decide) h5 (by decide)
    have b4 := le 4 3 2 10 (by decide) (by decide) (by decide) h5 (by decide)
    have b5 := le 5 3 2 10 (by decide) (by decide) (by decide) h5 (by decide)
    have b6 := le 6 2 2 10 (by decide) (by decide) (by decide) h5 (by decide)
    have b7 := le 7 2 2 10 (by decide) (by decide) (by decide) h5 (by decide)
    have b8 := le 8 1 2 10 (by decide) (by decide) (by decide) h5 (by decide)
    clear le top
    omega
  rw [if_neg h4]
  by_cases h3 : X*10 ≤ 4*t
  · rw [if_pos h3, if_pos (by omega), if_pos (by omega)]
    have b1 := le 1 3 3 10 (by decide) (by decide) (by decide) h4 (by decide)
    have b2 := le 2 3 3 10 (by decide) (by decide) (by decide) h4 (by decide)
    have b3 := le 3 3 3 10 (by decide) (by decide) (by decide) h4 (by decide)
    have b4 := le 4 2 3 10 (by decide) (by decide) (by decide) h4 (by decide)
    have b5 := le 5 2 3 10 (by decide) (by decide) (by decide) h4 (by decide)
    have b6 := le 6 2 3 10 (by decide) (by decide) (by decide) h4 (by decide)
    have b7 := le 7 1 3 10 (by decide) (by decide) (by decide) h4 (by decide)
    have b8 := le 8 1 3 10 (by decide) (by decide) (by decide) h4 (by decide)
    clear le top
    omega
  rw [if_neg h3]
  by_cases h2 : X*10 ≤ 6*t
  · rw [if_pos h2, if_pos (by omega)]
    have b1 := le 1 3 4 10 (by decide) (by decide) (by decide) h3 (by decide)
    have b2 := le 2 2 4 10 (by decide) (by decide) (by decide) h3 (by decide)
    have b3 := le 3 2 4 10 (by decide) (by decide) (by decide) h3 (by decide)
    have b4 := le 4 2 4 10 (by decide) (by decide) (by decide) h3 (by decide)
    have b5 := le 5 2 4 10 (by decide) (by decide) (by decide) h3 (by decide)
    have b6 := le 6 1 4 10 (by decide) (by decide) (by decide) h3 (by decide)
    have b7 := le 7 1 4 10 (by decide) (by decide) (by decide) h3 (by decide)
    have b8 := le 8 1 4 10 (by decide) (by decide) (by decide) h3 (by decide)
    clear le top
    omega
  rw [if_neg h2]
  by_cases h1 : X*10 ≤ 9*t
  · rw [if_pos h1]
    have b1 := le 1 2 6 10 (by decide) (by decide) (by decide) h2 (by decide)
    have b2 := le 2 2 6 10 (by decide) (by decide) (by decide) h2 (by decide)
    have b3 := le 3 2 6 10 (by decide) (by decide) (by decide) h2 (by decide)
    have b4 := le 4 1 6 10 (by decide) (by decide) (by decide) h2 (by decide)
    have b5 := le 5 1 6 10 (by decide) (by decide) (by decide) h2 (by decide)
    have b6 := le 6 1 6 10 (by decide) (by decide) (by decide) h2 (by decide)
    have b7 := le 7 1 6 10 (by decide) (by decide) (by decide) h2 (by decide)
    have b8 := le 8 1 6 10 (by decide) (by decide) (by decide) h2 (by decide)
    clear le top
    omega
  rw [if_neg h1]
  have b1 := le 1 1 9 10 (by decide) (by decide) (by decide) h1 (by decide)
  have b2 := le 2 1 9 10 (by decide) (by decide) (by decide) h1 (by decide)
  have b3 := le 3 1 9 10 (by decide) (by decide) (by decide) h1 (by decide)
  have b4 := le 4 1 9 10 (by decide) (by decide) (by decide) h1 (by decide)
  have b5 := le 5 1 9 10 (by decide) (by decide) (by decide) h1 (by decide)
  have b6 := le 6 1 9 10 (by decide) (by decide) (by decide) h1 (by decide)
  have b7 := le 7 1 9 10 (by decide) (by decide) (by decide) h1 (by decide)
  have b8 := le 8 1 9 10 (by decide) (by decide) (by decide) h1 (by decide)
  clear le top
  omega

private theorem fiber_estimate {t r q : ℕ} (hr : r<10) (hq : 0<q) :
    mass (fiber t r q) ≤ 9*digitProduct q + (3*cut (9*t/10).sqrt q + 3*cut (6*t/10).sqrt q +
      3*cut (4*t/10).sqrt q + 7*cut (3*t/10).sqrt q + 8*cut (2*t/10).sqrt q + 12*cut (3*t/20).sqrt q) := by
  rw [digit_sum_count _ hq (fiber_suffixes hr hq), cut_eq (by decide), cut_eq (by decide), cut_eq (by decide),
    cut_eq (by decide), cut_eq (by decide), cut_eq (by decide)]
  apply (Nat.mul_le_mul_right _ (weigh (X := q*q) (t := t) _
    (fun j h1 h2 => (count_children (t := t) hr hq h1 h2).1)
    (fun j k C D h1 h2 h3 h4 h5 => count_le hr hq h1 h2 h3 h4 h5))).trans_eq
  ring

private theorem cut_sum_le (t K x : ℕ) :
    ∑ q ∈ tailSet t K, cut x q ≤ initialSum (min (t/(K+1)) x) := by
  rw [show (∑ q ∈ tailSet t K, cut x q) =
      mass ((tailSet t K).filter (· ≤ x)) by simp [cut, mass, Finset.sum_filter]]
  apply mass_mono
  intro q hq
  obtain ⟨ht,hx⟩ := Finset.mem_filter.mp hq
  obtain ⟨hp,hb⟩ := tail_range ht
  exact Finset.mem_Icc.mpr ⟨hp,le_min hb hx⟩

def tailError (t K : ℕ) := 45 + (
  3*initialSum (min (t/(K+1)) (9*t/10).sqrt) + 3*initialSum (min (t/(K+1)) (6*t/10).sqrt) +
  3*initialSum (min (t/(K+1)) (4*t/10).sqrt) + 7*initialSum (min (t/(K+1)) (3*t/10).sqrt) +
  8*initialSum (min (t/(K+1)) (2*t/10).sqrt) + 12*initialSum (min (t/(K+1)) (3*t/20).sqrt))

theorem tail_children (t K : ℕ) {r : ℕ} (hr : r<10) :
    tailMass (10*t+r) K ≤ 9*tailMass t K + tailError t K := by
  have sub : tailSet (10*t+r) K ⊆ Finset.Icc 1 9 ∪
      (tailSet t K).biUnion (fiber t r) := by
    intro v hv
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hm
    have hpos : 0< m := by omega
    by_cases h : m≤t
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      exact ⟨t/m, Finset.mem_image.mpr ⟨m,Finset.mem_Icc.mpr ⟨hlo,h⟩,rfl⟩,
        Finset.mem_image.mpr ⟨m,(mem_indices (Nat.div_pos h hpos) hpos).mpr rfl,rfl⟩⟩
    · apply Finset.mem_union_left
      have hp := parent_quot t m hr
      rw [Nat.div_eq_of_lt (by omega : t< m)] at hp
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos hhi hpos, by omega⟩
  have b := (mass_mono sub).trans (mass_union _ _)
  have c := mass_cover (tailSet t K) (fiber t r)
  have d := Finset.sum_le_sum (s := tailSet t K)
    (fun q hq => fiber_estimate (t := t) hr (tail_range hq).1)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at d
  have z : mass (Finset.Icc 1 9) = 45 := by decide
  have c1 := cut_sum_le t K (9*t/10).sqrt
  have c2 := cut_sum_le t K (6*t/10).sqrt
  have c3 := cut_sum_le t K (4*t/10).sqrt
  have c4 := cut_sum_le t K (3*t/10).sqrt
  have c5 := cut_sum_le t K (2*t/10).sqrt
  have c6 := cut_sum_le t K (3*t/20).sqrt
  change mass (tailSet (10*t+r) K) ≤
    9*(∑ q ∈ tailSet t K, digitProduct q) + _
  unfold tailError
  omega

theorem digit_step {n : ℕ} (hn : 0<n) :
    digitProduct n = n%10 * digitProduct (n/10) := by
  unfold digitProduct
  rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) hn.ne', List.prod_cons]

private theorem digit_small {n : ℕ} (h : n<10) : digitProduct n = max 1 n := by
  have tab : ∀ i : Fin 10, digitProduct i = max 1 i.val := by decide +kernel
  exact tab ⟨n,h⟩

theorem digit_le (n : ℕ) : digitProduct n ≤ max 1 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sm : n<10
    · exact (digit_small sm).le
    · have qpos : 0<n/10 := by omega
      have hq := ih (n/10) (by omega)
      rw [max_eq_right qpos] at hq
      rw [digit_step (by omega : 0<n), max_eq_right (by omega)]
      have m : n%10 ≤ 10 := by omega
      calc
        n%10 * digitProduct (n/10) ≤ 10 * (n/10) := Nat.mul_le_mul m hq
        _ ≤ n := by omega

def tri (r : ℕ) : ℕ := Nat.div (Nat.mul r (Nat.succ r)) 2

private theorem partial_children {q r : ℕ} (hq : 0<q) (hr : r<10) :
    initialSum (10*q+r) = initialSum (10*q-1) + tri r * digitProduct q := by
  induction r with
  | zero =>
    have h := initialSum_succ (10*q-1)
    rw [show 10*q-1+1 = 10*q by omega] at h
    have pd : digitProduct (10*q) = 0 := by simpa using append_digit (p := q) (j := 0) hq (by decide)
    simpa [show tri 0 = 0 from rfl, pd] using h
  | succ r ih =>
    have tab : ∀ s : Fin 10, tri (s.val+1) = tri s.val+(s.val+1) := by decide +kernel
    have ht : tri (r+1) = tri r + (r+1) := tab ⟨r,by omega⟩
    rw [show 10*q+(r+1) = (10*q+r)+1 by omega, initialSum_succ, ih (by omega),
      show 10*q+r+1=10*q+(r+1) by omega, append_digit hq hr, ht, Nat.add_mul, Nat.add_assoc]
    simp [Nat.add_mul]

def packedProducts : ℕ := 14215474538921952444608970781737013971345036389299639028230539119231774577162088177506033134600460897917856834246119905493079677169119414462057598143530374826312088488251504286846111269298613411173559178614288933994929019623200262036222104430166943411110874443229855314841250745028993955170541148849289217266278760448685860299571084103188523520410273862196921879416948486369177730048654383332822496304249648944649681834991238832401896138256782192990255832628543278762847101641557212790790293616987291979704717570727063811299406512508456585830518618855236502389664450680300556649072945914738301424499810204055330513383145363915572089261505520413971007799842530491813695480314320927923365929928812118417584368903342905111833336804858572901932903677631284904262212497577649686496475969432532660904441565007813627473854039228107199523566503170306413917273404266311904275403623975442496670516354398612935834171634179466206549815568703318709600271865554344229236391935292262479915170433844509264320108293710229505270045224513224610997816385366869286160255156060389082612871938338832305533146270814344741453395101907638692743646615802422143955663211231617963013345137001703105077236373011765826618002674308757448424670395427418755833445829852649132759712376457823958977841667558508894356452964063098642994417899116649365544852629508031516778513720502702120067718249270787216634245824859089420127862073824284638029078304569853597895762204417899291722291693967912617127188158900958244657018799954537477985500420746576650589899415629538081467257749936731278060716911487113257240142734231666002028442642573232277935603928276370764597386712492384602130665387949795411773623072766869383290231888217864443220027017469883428673696026844774009753465626427379695781661655536561581244194473842133309641903990662559947472671468109294470936214186978361270695436275857905516892686839796953636811288255099274586749929766793921287623990690018749727638647469338489564227639516485418957989383993035124047112174887375295295524934161498431884308324085395330061423776897789398349519611373156949933797234330476823882386381453237005369932014388960588355194413372942850591327321624572004801099891328080460659718663972389327652564089226562733769579158507230145525137083877820369603190840323023063464603076840645034257064886024136031324489386139283987232870498889417965447890039015852731567111850152554683364387126189057008002565190217832083199375343901237787639920099186263590706828405157115184514235634352494389380837517811348667227721073188769042602798447137213693347952958850505350495993421800582031732552937997419906428361351423814780955972573317471734293406141635618462354832475530625740506947303303984544535869229924532307250413414296723315421926350757022638526891703764074758892926169669912090716245961989735895645002623929670809408518178155157751534221663188409233607988950317517776283901091174170779226887622513492730489654130922054702309456931780692580844912347736354388705957551038102850244123363755649750709603347037854332664939521

/-! ## Evaluation functions for the kernel

Only recursors and the `Nat` operations that the kernel computes natively are used: no type class
arithmetic and no `Decidable` instances. A choice is written with `Bool.rec` (value for `false` first).
Every function comes with the upper bound it is used for. -/

theorem sel_ble (a b x y : ℕ) :
    @Bool.rec (fun _ => ℕ) x y (Nat.ble a b) = if a ≤ b then y else x := by
  by_cases h : a ≤ b
  · rw [if_pos h, Nat.ble_eq_true_of_le h]
  · rw [if_neg h, Bool.eq_false_iff.mpr (fun t => h (Nat.le_of_ble_eq_true t))]

theorem sel_beq (a b x y : ℕ) :
    @Bool.rec (fun _ => ℕ) x y (Nat.beq a b) = if a = b then y else x := by
  by_cases h : a = b
  · rw [if_pos h, h, Nat.beq_refl]
  · rw [if_neg h, Bool.eq_false_iff.mpr (fun t => h (Nat.eq_of_beq_eq_true t))]

def lookupProduct (n : ℕ) : ℕ := Nat.mod (Nat.shiftRight packedProducts (Nat.mul 10 n)) 1024

theorem lookup_eq {n : ℕ} (hn : n < 1000) : lookupProduct n = digitProduct n := by
  have table : ∀ i : Fin 1000, lookupProduct i = digitProduct i := by decide +kernel
  exact table ⟨n, hn⟩

/-- digit product, three digits per table lookup -/
def pR (f n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun n => digitProduct n)
    (fun _ ih n => @Bool.rec (fun _ => ℕ) (lookupProduct n)
      (@Bool.rec (fun _ => ℕ) 0
        (Nat.mul (lookupProduct (Nat.mod n 1000)) (ih (Nat.div n 1000)))
        (Nat.ble 100 (Nat.mod n 1000)))
      (Nat.ble 1000 n)) f n

theorem pR_succ (f n : ℕ) : pR (f+1) n = if 1000 ≤ n then
    (if 100 ≤ n % 1000 then lookupProduct (n % 1000) * pR f (n / 1000) else 0)
    else lookupProduct n := by
  rw [← sel_ble 100, ← sel_ble 1000]
  rfl

theorem pR_eq (f n : ℕ) : pR f n = digitProduct n := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    rw [pR_succ]
    by_cases big : 1000 ≤ n
    · have expand : digitProduct n =
          (n%10)*((n/10%10)*((n/100%10)*digitProduct (n/1000))) := by
        rw [digit_step (by omega : 0<n), digit_step (by omega : 0<n/10),
          show n/10/10=n/100 by omega, digit_step (by omega : 0<n/100),
          show n/100/10=n/1000 by omega]
      rw [if_pos big]
      by_cases low : 100 ≤ n % 1000
      · rw [if_pos low, lookup_eq (Nat.mod_lt _ (by decide)), ih, expand,
          digit_step (by omega : 0<n%1000), digit_step (by omega : 0<n%1000/10),
          digit_small (by omega : n%1000/10/10 < 10), show n%1000/10/10=n/100%10 by omega,
          show n%1000/10%10=n/10%10 by omega, show n%1000%10=n%10 by omega,
          max_eq_right (by omega : 1 ≤ n/100%10)]
        ring
      · rw [if_neg low, expand, show n/100%10=0 by omega]
        simp
    · rw [if_neg big, lookup_eq (by omega)]

/-- upper bound for every digit product on the closed interval [l,h] -/
def maxR (f l h : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ) (fun _ h => Nat.succ h)
    (fun _ ih l h => @Bool.rec (fun _ => ℕ) (Nat.add 1 (Nat.sub h 1))
      (@Bool.rec (fun _ => ℕ)
        (Nat.add (pR 4 h) (Nat.sub
          (Nat.mul 9 (ih (Nat.div l 10) (Nat.sub (Nat.div h 10) 1))) (pR 4 h)))
        (pR 4 h)
        (Nat.beq (Nat.div l 10) (Nat.div h 10)))
      (Nat.ble 10 h)) f l h

theorem maxR_succ (f l h : ℕ) : maxR (f+1) l h = if 10 ≤ h then
    (if l/10 = h/10 then pR 4 h else pR 4 h + (9 * maxR f (l/10) (h/10-1) - pR 4 h))
    else 1 + (h - 1) := by
  rw [← sel_beq, ← sel_ble 10]
  rfl

theorem maxR_spec (f : ℕ) {l h n : ℕ} (lo : l ≤ n) (hi : n ≤ h) :
    digitProduct n ≤ maxR f l h := by
  induction f generalizing l h n with
  | zero =>
    have h1 := digit_le n
    change _ ≤ h + 1
    omega
  | succ f ih =>
    rw [maxR_succ, pR_eq]
    by_cases big : 10 ≤ h
    · rw [if_pos big]
      by_cases same : n/10 = h/10
      · have d : digitProduct n ≤ digitProduct h := by
          rw [digit_step (by omega : 0<n), digit_step (by omega : 0<h), same]
          exact Nat.mul_le_mul_right _ (by omega)
        split <;> omega
      · rw [if_neg (by omega : l/10 ≠ h/10)]
        have r := ih (l := l/10) (h := h/10-1) (n := n/10) (by omega) (by omega)
        have t : digitProduct n ≤ 9 * digitProduct (n/10) := by
          rcases Nat.eq_zero_or_pos n with z | z
          · subst z
            decide
          · rw [digit_step z]
            exact Nat.mul_le_mul_right _ (by omega)
        omega
    · rw [if_neg big]
      have h1 := digit_le n
      omega

/-- sum of the digit products of 1..n -/
def sR (f n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun n => initialSum n)
    (fun _ ih n => @Bool.rec (fun _ => ℕ) (tri n)
      (Nat.add (Nat.mul 45 (Nat.succ (ih (Nat.sub (Nat.div n 10) 1))))
        (Nat.mul (tri (Nat.mod n 10)) (pR 4 (Nat.div n 10))))
      (Nat.ble 10 n)) f n

theorem sR_succ (f n : ℕ) : sR (f+1) n = if 10 ≤ n then
    45*(sR f (n/10-1) + 1) + tri (n%10) * pR 4 (n/10) else tri n := by
  rw [← sel_ble 10]
  rfl

theorem sR_eq (f n : ℕ) : sR f n = initialSum n := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    rw [sR_succ]
    by_cases h : 10 ≤ n
    · have b := partial_children (by omega : 0 < n/10) (Nat.mod_lt n (by decide : 0<10))
      rw [show 10*(n/10)+n%10=n by omega,
        show 10*(n/10)-1=10*(n/10-1)+9 by omega, initialSum_children] at b
      rw [if_pos h, ih, pR_eq, b, Nat.add_comm 1]
    · have tab : ∀ i : Fin 10, tri i = initialSum i := by decide +kernel
      rw [if_neg h]
      exact tab ⟨n, by omega⟩

/-- one Newton step for the square root of t -/
def newton (t s : ℕ) : ℕ := Nat.div (Nat.add s (Nat.div t s)) 2

/-- square root of t: a power of ten, six Newton steps, a correction by one, a final test -/
def rootR (t : ℕ) : ℕ :=
  (fun s => @Bool.rec (fun _ => ℕ) (Nat.sqrt t) s (Nat.ble (Nat.succ t) (Nat.mul (Nat.succ s) (Nat.succ s))))
    ((fun s => Nat.sub s (Nat.sub 1 (Nat.sub (Nat.succ t) (Nat.mul s s))))
      (newton t (newton t (newton t (newton t (newton t (newton t
        (@Bool.rec (fun _ => ℕ) (@Bool.rec (fun _ => ℕ) 100 1000 (Nat.ble 10000 t))
          (@Bool.rec (fun _ => ℕ) 10000 100000 (Nat.ble 100000000 t)) (Nat.ble 1000000 t)))))))))

theorem root_le (t : ℕ) : t.sqrt ≤ rootR t := by
  have key (s : ℕ) : t.sqrt ≤ @Bool.rec (fun _ => ℕ) (Nat.sqrt t) s
      (Nat.ble (Nat.succ t) (Nat.mul (Nat.succ s) (Nat.succ s))) := by
    rw [sel_ble]
    split
    · rename_i h
      exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h)
    · exact le_rfl
  exact key _

def errorR (t K : ℕ) : ℕ :=
  (fun c g => Nat.add 45 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 3 (g c (rootR (Nat.div (Nat.mul 9 t) 10))))
      (Nat.mul 3 (g c (rootR (Nat.div (Nat.mul 6 t) 10))))) (Nat.mul 3 (g c (rootR (Nat.div (Nat.mul 4 t) 10)))))
      (Nat.mul 7 (g c (rootR (Nat.div (Nat.mul 3 t) 10))))) (Nat.mul 8 (g c (rootR (Nat.div (Nat.mul 2 t) 10)))))
      (Nat.mul 12 (g c (rootR (Nat.div (Nat.mul 3 t) 20))))))
    (Nat.div t (Nat.succ K)) (fun c r => sR 10 (Nat.sub c (Nat.sub c r)))

theorem error_le {t u : ℕ} (h : t ≤ u) (K : ℕ) : tailError t K ≤ errorR u K := by
  have one (C D : ℕ) : initialSum (min (t/(K+1)) (C*t/D).sqrt) ≤
      sR 10 (u/(K+1) - (u/(K+1) - rootR (C*u/D))) := by
    rw [sR_eq]
    apply initialSum_mono
    have a : t/(K+1) ≤ u/(K+1) := Nat.div_le_div_right h
    have b := (Nat.sqrt_le_sqrt (Nat.div_le_div_right (c := D) (Nat.mul_le_mul_left C h))).trans (root_le (C*u/D))
    omega
  have a1 := one 9 10
  have a2 := one 6 10
  have a3 := one 4 10
  have a4 := one 3 10
  have a5 := one 2 10
  have a6 := one 3 20
  change _ ≤ 45 + (3*sR 10 (u/(K+1) - (u/(K+1) - rootR (9*u/10))) +
    3*sR 10 (u/(K+1) - (u/(K+1) - rootR (6*u/10))) +
    3*sR 10 (u/(K+1) - (u/(K+1) - rootR (4*u/10))) +
    7*sR 10 (u/(K+1) - (u/(K+1) - rootR (3*u/10))) +
    8*sR 10 (u/(K+1) - (u/(K+1) - rootR (2*u/10))) +
    12*sR 10 (u/(K+1) - (u/(K+1) - rootR (3*u/20))))
  unfold tailError
  omega

/-- upper bound for the terms with index above K -/
def tailR (f u K : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun u => sR 10 (Nat.div u (Nat.succ K)))
    (fun _ ih u => @Bool.rec (fun _ => ℕ)
      (Nat.sub (sR 10 (Nat.div u (Nat.succ K))) (Nat.sub (sR 10 (Nat.div u (Nat.succ K)))
        (Nat.add (Nat.mul 9 (ih (Nat.div u 10))) (errorR (Nat.div u 10) K))))
      (sR 10 (Nat.div u (Nat.succ K)))
      (Nat.ble u (Nat.mul K K))) f u

theorem tailR_succ (f u K : ℕ) : tailR (f+1) u K = if u ≤ K*K then sR 10 (u/(K+1)) else
    sR 10 (u/(K+1)) - (sR 10 (u/(K+1)) - (9 * tailR f (u/10) K + errorR (u/10) K)) := by
  rw [← sel_ble]
  rfl

theorem tailR_spec (f : ℕ) {n u : ℕ} (h : n ≤ u) (K : ℕ) : tailMass n K ≤ tailR f u K := by
  have naive {n u : ℕ} (h : n ≤ u) : tailMass n K ≤ sR 10 (u/(K+1)) := by
    rw [sR_eq]
    exact (tail_naive n K).trans (initialSum_mono (Nat.div_le_div_right h))
  induction f generalizing n u with
  | zero => exact naive h
  | succ f ih =>
    have a := naive h
    have child := tail_children (n/10) K (Nat.mod_lt n (by decide : 0<10))
    rw [Nat.add_comm (10*(n/10)), Nat.mod_add_div] at child
    have b := ih (Nat.div_le_div_right (c := 10) h)
    have c := error_le (Nat.div_le_div_right (c := 10) h) K
    rw [tailR_succ]
    split <;> omega

/-- upper bound for the terms with index 1..K. For the divisor sum take a = l-1 and e = 1 (the smallest
multiple of m in [l,u] has quotient (l-1)/m+1), for all floor quotients a = l and e = 0. -/
def headR (a e u K : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0
    (fun m ih => Nat.add ih (@Bool.rec (fun _ => ℕ) 0
      (maxR 10 (Nat.add (Nat.div a (Nat.succ m)) e) (Nat.div u (Nat.succ m)))
      (Nat.ble (Nat.add (Nat.div a (Nat.succ m)) e) (Nat.div u (Nat.succ m))))) K

def headTerm (a e u m : ℕ) : ℕ := if a/m+e ≤ u/m then maxR 10 (a/m+e) (u/m) else 0

theorem headR_eq (a e u K : ℕ) : headR a e u K = ∑ m ∈ Finset.Icc 1 K, headTerm a e u m := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K+1), ← ih, headTerm, ← sel_ble]
    rfl

theorem term_spec {d : Bool} {e l n u m : ℕ} (he : e = cond d 1 0) (hl : 0<l) (hn : l≤n) (hu : n≤u)
    (hm : 0< m) (hd : d = true → m ∣ n) :
    digitProduct (n/m) ≤ headTerm (l-e) e u m := by
  have high : n/m ≤ u/m := Nat.div_le_div_right hu
  have low : (l-e)/m+e ≤ n/m := by
    subst he
    cases d with
    | false => exact Nat.div_le_div_right hn
    | true =>
      have div := Nat.div_mul_cancel (hd rfl)
      exact (Nat.div_lt_iff_lt_mul hm).mpr (by change l - 1 < _; omega)
  unfold headTerm
  rw [if_pos (low.trans high)]
  exact maxR_spec _ low high

/-- headR in blocks: the terms with index s+1..s+n -/
def headB (a e u s n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0
    (fun m ih => Nat.add ih (@Bool.rec (fun _ => ℕ) 0
      (maxR 10 (Nat.add (Nat.div a (Nat.add s (Nat.succ m))) e) (Nat.div u (Nat.add s (Nat.succ m))))
      (Nat.ble (Nat.add (Nat.div a (Nat.add s (Nat.succ m))) e) (Nat.div u (Nat.add s (Nat.succ m)))))) n

theorem headB_eq (a e u s n : ℕ) : headR a e u s + headB a e u s n = headR a e u (s+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change headR a e u s + (headB a e u s n + _) = headR a e u (s+n) + _
    rw [← ih, Nat.add_assoc]
    rfl

def headS (a e u K : ℕ) : ℕ :=
  Nat.add (@Nat.rec (fun _ => ℕ) 0 (fun j ih => Nat.add ih (headB a e u (Nat.mul 512 j) 512)) (Nat.div K 512))
    (headB a e u (Nat.mul 512 (Nat.div K 512)) (Nat.mod K 512))

theorem headS_eq (a e u K : ℕ) : headS a e u K = headR a e u K := by
  have blocks (j : ℕ) : @Nat.rec (fun _ => ℕ) 0
      (fun j ih => Nat.add ih (headB a e u (Nat.mul 512 j) 512)) j = headR a e u (512*j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change Nat.add _ (headB a e u (512*j) 512) = _
      rw [ih]
      exact headB_eq a e u (512*j) 512
  change Nat.add _ (headB a e u (512*(K/512)) (K%512)) = _
  rw [blocks]
  exact (headB_eq _ _ _ _ _).trans (congrArg (headR a e u) (Nat.div_add_mod K 512))

def targetSet (divisorsOnly : Bool) (n : ℕ) : Finset ℕ :=
  if divisorsOnly then n.divisors else quotients n

theorem interval_spec {l n u e : ℕ} (d : Bool) (K : ℕ) (he : e = cond d 1 0) (hl : 0<l) (hn : l≤n)
    (hu : n≤u) : mass (targetSet d n) ≤ headR (l-e) e u K + tailR 10 u K := by
  let idx := (Finset.Icc 1 K).filter (fun m => d = true → m ∣ n)
  have rep {v : ℕ} (hv : v ∈ targetSet d n) :
      ∃ m, 0< m ∧ m≤n ∧ n/m=v ∧ (d = true → m ∣ n) := by
    cases d with
    | false =>
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨m,(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2,rfl,by simp⟩
    | true =>
      obtain ⟨hvn,nn⟩ := Nat.mem_divisors.mp hv
      have hp := Nat.pos_of_dvd_of_pos hvn (Nat.pos_of_ne_zero nn)
      exact ⟨n/v,Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero nn) hvn) hp,
        Nat.div_le_self _ _, Nat.div_div_self hvn nn,fun _ => Nat.div_dvd_of_dvd hvn⟩
  have cover : targetSet d n ⊆ idx.image (n / ·) ∪ tailSet n K := by
    intro v hv
    obtain ⟨m,hm,hmt,rfl,hd⟩ := rep hv
    by_cases h : m≤K
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm,h⟩,hd⟩,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m,
        Finset.mem_Icc.mpr ⟨by omega,hmt⟩,rfl⟩)
  have head : mass (idx.image (n / ·)) ≤ headR (l-e) e u K := by
    rw [headR_eq]
    apply (mass_image _ _).trans
    apply (Finset.sum_le_sum (g := headTerm (l-e) e u) ?_).trans
    · exact Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
    · intro m hm
      obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hm
      exact term_spec he hl hn hu (Finset.mem_Icc.mp hm).1 hd
  exact (mass_mono cover).trans ((mass_union _ _).trans
    (Nat.add_le_add head (tailR_spec 10 hu K)))

/-! ## Interval lists -/

def Good (d : Bool) (first stop : ℕ) : Prop :=
  ∀ n, first ≤ n → n < stop → mass (targetSet d n) < n

theorem Good.append {d : Bool} {a b c : ℕ} (left : Good d a b) (right : Good d b c) :
    Good d a c := by
  intro n lo hi
  by_cases h : n < b
  · exact left n lo h
  · exact right n (by omega) hi

/-- Each entry (b, k) says: on a ≤ n < b the head up to k plus the tail bound stays below a. The next
interval starts at b. Use e = 1 for divisors and e = 0 for all floor quotients. -/
def rowsR (e : ℕ) : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | a, [], stop => Nat.beq a stop
  | a, (b, k) :: rest, stop =>
    (Nat.ble 1 a && Nat.ble (Nat.succ a) b && Nat.ble (Nat.succ (Nat.add
      (headS (Nat.sub a e) e (Nat.sub b 1) k) (tailR 10 (Nat.sub b 1) k))) a) && rowsR e b rest stop

theorem rowsR_sound {e : ℕ} (d : Bool) (he : e = cond d 1 0) (a : ℕ) (rows : List (ℕ × ℕ)) (stop : ℕ)
    (ok : rowsR e a rows stop = true) : Good d a stop := by
  induction rows generalizing a with
  | nil =>
    have h : a = stop := Nat.eq_of_beq_eq_true ok
    intro n lo hi
    omega
  | cons r rest ih =>
    obtain ⟨b, k⟩ := r
    simp only [rowsR, Bool.and_eq_true, Nat.ble_eq] at ok
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ok
    refine Good.append (b := b) ?_ (ih _ h4)
    intro n lo hi
    have total := interval_spec d k he h1 lo (show n ≤ b - 1 by omega)
    rw [headS_eq] at h3
    change headR (a-e) e (b-1) k + tailR 10 (b-1) k + 1 ≤ a at h3
    omega

/-! ## Induction on the last digit -/

theorem quotient_injective_below_sqrt (t : ℕ) :
    Set.InjOn (t / ·) (Finset.Icc 1 t.sqrt : Finset ℕ) := by
  have strict {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j ≤ t.sqrt) :
      t / j < t / i := by
    have hjt : j*j ≤ t := Nat.le_sqrt.mp hj
    have hjp : 0 < j := by omega
    have hjq : j ≤ t/j := (Nat.le_div_iff_mul_le hjp).mpr hjt
    have hdiv := Nat.div_mul_le_self t j
    apply (Nat.le_div_iff_mul_le hi).mpr
    calc
      (t/j+1)*i ≤ (t/j)*i + t/j := by rw [Nat.add_mul]; omega
      _ = (t/j)*(i+1) := by simp [Nat.mul_add]
      _ ≤ (t/j)*j := Nat.mul_le_mul_left _ hij
      _ ≤ t := hdiv
  intro i hi j hj heq
  obtain ⟨hi1,hi2⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj1,hj2⟩ := Finset.mem_Icc.mp hj
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((strict hi1 h hj2).ne heq.symm)
  · exact h
  · exact False.elim ((strict hj1 h hi2).ne heq)

theorem quotient_children {t j : ℕ} (hj : j < 10) :
    quotientSum (10*t+j) ≤ 9*quotientSum t + initialSum (10*t.sqrt+9) := by
  let a := Finset.Icc 1 t.sqrt
  let z := 10*t+j
  have sub : quotients z ⊆ a.image (z / ·) ∪ Finset.Icc 1 (10*t.sqrt+9) := by
    intro v hv
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hm1,hmz⟩ := Finset.mem_Icc.mp hm
    by_cases h : m ≤ t.sqrt
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1,h⟩,rfl⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_Icc.mpr
      refine ⟨Nat.div_pos hmz hm1, ?_⟩
      have h1 := Nat.lt_succ_sqrt t
      have h2 := Nat.mul_le_mul_left (10*(t.sqrt+1)) (show t.sqrt+1 ≤ m by omega)
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hm1).mpr
      dsimp [z]
      nlinarith
  have sa : a ⊆ Finset.Icc 1 t := Finset.Icc_subset_Icc_right (Nat.sqrt_le_self _)
  have old : ∑ m ∈ a, digitProduct (t/m) ≤ quotientSum t := by
    rw [← Finset.sum_image (quotient_injective_below_sqrt t)]
    exact mass_mono (Finset.image_subset_image sa)
  have head : mass (a.image (z / ·)) ≤ 9*quotientSum t := by
    apply (mass_image _ _).trans
    calc
      ∑ m ∈ a, digitProduct (z/m) ≤ ∑ m ∈ a, 9 * digitProduct (t/m) :=
        Finset.sum_le_sum (fun m hm => floor_append_le hj (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp (sa hm)).2)
      _ = 9 * ∑ m ∈ a, digitProduct (t/m) := (Finset.mul_sum ..).symm
      _ ≤ 9*quotientSum t := Nat.mul_le_mul_left _ old
  exact (mass_mono sub).trans ((mass_union _ _).trans (Nat.add_le_add_right head _))

private def block (s : ℕ) := 45*(1+s)

private theorem block_mono {a b : ℕ} (h : a ≤ b) : block a ≤ block b := by
  unfold block
  omega

private theorem three_digits (q : ℕ) :
    initialSum (1000*q+999) = block (block (block (initialSum q))) := by
  rw [show 1000*q+999 = 10*(10*(10*q+9)+9)+9 by omega]
  simp only [initialSum_children, block]

private theorem small_square_table {q : ℕ} (hlo : 31 ≤ q) (hhi : q < 310) :
    block (block (block (block (initialSum q)))) ≤ (1000*q)^2 := by
  have step (a b : ℕ) (ha : a ≤ q) (hb : q ≤ b)
      (hc : block (block (block (block (initialSum b)))) ≤ (1000*a)^2) :
      block (block (block (block (initialSum q)))) ≤ (1000*q)^2 :=
    (block_mono (block_mono (block_mono (block_mono (initialSum_mono hb))))).trans
      (hc.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ha) _))
  by_cases h35 : q ≤ 35
  · exact step 31 35 (by omega) h35 (by decide +kernel)
  by_cases h40 : q ≤ 40
  · exact step 36 40 (by omega) h40 (by decide +kernel)
  by_cases h46 : q ≤ 46
  · exact step 41 46 (by omega) h46 (by decide +kernel)
  by_cases h53 : q ≤ 53
  · exact step 47 53 (by omega) h53 (by decide +kernel)
  by_cases h58 : q ≤ 58
  · exact step 54 58 (by omega) h58 (by decide +kernel)
  by_cases h66 : q ≤ 66
  · exact step 59 66 (by omega) h66 (by decide +kernel)
  by_cases h74 : q ≤ 74
  · exact step 67 74 (by omega) h74 (by decide +kernel)
  by_cases h83 : q ≤ 83
  · exact step 75 83 (by omega) h83 (by decide +kernel)
  by_cases h93 : q ≤ 93
  · exact step 84 93 (by omega) h93 (by decide +kernel)
  by_cases h125 : q ≤ 125
  · exact step 94 125 (by omega) h125 (by decide +kernel)
  by_cases h195 : q ≤ 195
  · exact step 126 195 (by omega) h195 (by decide +kernel)
  exact step 196 309 (by omega) (by omega) (by decide +kernel)

theorem initialSum_square (x : ℕ) (hx : 31000 ≤ x) :
    45*(1+initialSum x) ≤ x^2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hsmall : x < 310000
    · let q := x / 1000
      have hq : 31 ≤ q := by dsimp [q]; omega
      have hq' : q < 310 := by dsimp [q]; omega
      have upper : x ≤ 1000*q+999 := by dsimp [q]; omega
      have lower : 1000*q ≤ x := by dsimp [q]; omega
      calc
        45*(1+initialSum x) ≤ block (initialSum (1000*q+999)) :=
          block_mono (initialSum_mono upper)
        _ = block (block (block (block (initialSum q)))) := by rw [three_digits]
        _ ≤ (1000*q)^2 := small_square_table hq hq'
        _ ≤ x^2 := Nat.pow_le_pow_left lower _
    · let y := x/10
      have hy : y < x := by dsimp [y]; omega
      have hy' : 31000 ≤ y := by dsimp [y]; omega
      have up : x ≤ 10*y+9 := by dsimp [y]; omega
      have lo : 10*y ≤ x := by dsimp [y]; omega
      have hrec := ih y hy hy'
      have bound := initialSum_mono up
      rw [initialSum_children] at bound
      have sq := Nat.pow_le_pow_left lo 2
      nlinarith

theorem quotient_propagates {t r : ℕ} (ht : 10^9 ≤ t) (hr : r < 10)
    (h : quotientSum t < t) : quotientSum (10*t+r) < 10*t+r := by
  have hs : 31000 ≤ t.sqrt := Nat.le_sqrt.mpr (by omega)
  have b := initialSum_square t.sqrt hs
  have s := Nat.sqrt_le' t
  have q := quotient_children (t := t) hr
  rw [initialSum_children] at q
  omega

/-- Removing the last digit reduces the entire infinite tail to one finite decade. -/
theorem all_large_of_decade
    (base : ∀ n : ℕ, 10^9 ≤ n → n < 10^10 → quotientSum n < n)
    (n : ℕ) (hn : 10^9 ≤ n) : quotientSum n < n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 10^10
    · exact base n hn small
    · have ht : 10^9 ≤ n/10 := by omega
      have lt : n/10 < n := by omega
      have step := quotient_propagates ht (Nat.mod_lt n (by decide : 0 < 10)) (ih _ lt ht)
      rwa [Nat.add_comm, Nat.mod_add_div] at step

/-! ## The intervals -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows0 : PLift (rowsR 1 1000000 [
  (1014000,59),(1020000,36),(1029000,33),(1036000,64),(1040000,38),(1045000,27),(1050000,37),(1058000,36),
  (1064000,37),(1068000,38),(1072000,42),(1074000,46),(1076000,67),(1077000,38),(1078000,63),(1079000,34),
  (1080000,168),(1089000,30),(1095000,49),(1098000,80),(1100000,126),(1104000,61),(1106000,24),(1110000,48),
  (1115000,69),(1116000,74),(1118000,69),(1119000,39),(1120000,164),(1127000,32),(1131000,51),(1134000,70),
  (1136000,45),(1137000,34),(1138000,45),(1139000,51),(1139600,99),(1140000,219),(1148000,67),(1150000,42),
  (1152000,79),(1155000,80),(1157000,91),(1159000,120),(1159400,39),(1160000,123),(1165000,44),(1167000,61),
  (1168000,35),(1169000,41),(1169600,44),(1170000,148),(1174000,65),(1175000,30),(1176000,87),(1179000,93),
  (1180000,119),(1183000,31),(1185000,65),(1187000,47),(1188000,204),(1190000,121),(1191000,33),(1192000,42),
  (1193000,32),(1194000,183),(1195000,37),(1195500,66),(1196000,151),(1197000,137),(1197700,49),(1198000,74),
  (1198500,38),(1198800,66),(1199000,35),(1199200,77),(1199400,139),(1199500,33),(1199600,136),(1199700,82),
  (1199760,47),(1199800,79),(1199900,148),(1199970,302),(1199990,244),(1200000,166),(1230000,36),(1240000,59),
  (1246000,42),(1250000,44),(1254000,27),(1258000,40),(1260000,78),(1273000,53),(1276000,37),(1280000,49),
  (1288000,55),(1290000,35),(1295000,47),(1298000,68),(1300000,86),(1311000,46),(1316000,95),(1319000,77),
  (1319500,37),(1320000,90),(1326000,28),(1330000,47)] 1330000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1 : PLift (rowsR 1 1330000 [
  (1335000,53),(1338000,49),(1340000,115),(1344000,47),(1347000,36),(1349000,56),(1350000,158),(1354000,37),
  (1357000,94),(1358000,75),(1359000,35),(1360000,154),(1365000,27),(1368000,40),(1370000,39),(1372000,39),
  (1375000,85),(1376000,57),(1377000,38),(1378000,86),(1379000,53),(1379700,140),(1380000,308),(1386000,65),
  (1389000,73),(1390000,63),(1392000,94),(1394000,96),(1395000,58),(1396000,82),(1397000,49),(1397500,51),
  (1398000,258),(1398600,41),(1399000,58),(1399300,51),(1399500,73),(1399600,60),(1399700,41),(1399800,177),
  (1399900,97),(1399990,327),(1400000,144),(1410000,40),(1422000,40),(1426000,40),(1430000,52),(1434000,79),
  (1436000,55),(1438000,99),(1439000,92),(1439500,89),(1439700,59),(1439900,92),(1440000,214),(1450000,49),
  (1456000,32),(1460000,52),(1464000,40),(1467000,56),(1469000,86),(1469600,40),(1470000,107),(1474000,39),
  (1476000,64),(1478000,46),(1479000,77),(1480000,95),(1485000,70),(1488000,57),(1490000,59),(1493000,90),
  (1493600,45),(1494000,109),(1495000,42),(1496000,101),(1497000,83),(1498000,93),(1498800,83),(1499000,55),
  (1499200,40),(1499400,71),(1499600,83),(1499700,57),(1499800,65),(1499900,117),(1499930,45),(1500000,412),
  (1509000,33),(1513000,48),(1518000,88),(1520000,84),(1530000,40),(1536000,61),(1539000,53),(1540000,57),
  (1548000,55),(1550000,36),(1552000,41),(1555000,67)] 1555000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows2 : PLift (rowsR 1 1555000 [
  (1556000,59),(1557000,33),(1558000,97),(1559000,55),(1559600,138),(1559800,82),(1559900,45),(1560000,243),
  (1566000,31),(1570000,49),(1575000,62),(1577000,96),(1578000,105),(1579000,46),(1579500,50),(1580000,243),
  (1584000,87),(1587000,46),(1588000,66),(1589000,40),(1589700,56),(1590000,102),(1592000,95),(1593000,31),
  (1594000,69),(1595000,61),(1595700,102),(1596000,295),(1597000,44),(1597600,59),(1598000,234),(1598500,34),
  (1599000,97),(1599500,119),(1599600,111),(1599800,207),(1599900,108),(1599930,45),(1600000,438),(1617000,47),
  (1625000,41),(1640000,63),(1647000,43),(1650000,93),(1656000,35),(1660000,42),(1666000,50),(1670000,112),
  (1672000,37),(1674000,66),(1676000,57),(1677000,52),(1678000,62),(1679000,79),(1679400,59),(1679700,98),
  (1680000,351),(1688000,49),(1690000,88),(1692000,31),(1695000,49),(1697000,65),(1698000,146),(1699000,65),
  (1699700,77),(1700000,232),(1708000,47),(1710000,47),(1716000,45),(1720000,45),(1728000,66),(1730000,35),
  (1734000,120),(1736000,110),(1737000,48),(1738000,64),(1739000,62),(1739500,69),(1740000,358),(1747000,60),
  (1749000,69),(1750000,54),(1755000,121),(1757000,97),(1757800,76),(1758000,67),(1759000,46),(1759500,48),
  (1760000,314)] 1760000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows3 : PLift (rowsR 1 1760000 [
  (1765000,51),(1767000,50),(1769000,76),(1770000,208),(1775000,106),(1776000,100),(1777000,37),(1777500,36),
  (1778000,111),(1779000,98),(1779600,77),(1780000,329),(1782000,32),(1785000,66),(1787000,100),(1787600,54),
  (1788000,190),(1789000,63),(1789500,47),(1789800,68),(1790000,125),(1791000,48),(1792000,71),(1793000,47),
  (1793600,103),(1794000,399),(1795000,56),(1795500,52),(1796000,211),(1796600,48),(1797000,206),(1797500,69),
  (1797600,71),(1797800,99),(1797900,66),(1798000,246),(1798500,69),(1798800,206),(1799000,233),(1799100,36),
  (1799300,97),(1799400,191),(1799500,49),(1799600,216),(1799660,47),(1799700,107),(1799750,49),(1799800,276),
  (1799860,74),(1799880,81),(1799900,132),(1799920,69),(1799930,46),(1799940,71),(1799950,48),(1799960,122),
  (1799970,119),(1799976,51),(1799980,98),(1799986,74),(1799990,81),(1799993,69),(1799995,69),(1799997,64),
  (1799998,36),(1800000,62),(1825000,46),(1837000,48),(1843000,68),(1850000,68),(1856000,33),(1860000,74),
  (1865000,33),(1869000,81),(1870000,49),(1874000,53),(1876000,81),(1878000,67),(1879000,56),(1879500,45),
  (1880000,145),(1885000,55),(1887000,49),(1888000,57),(1889000,55),(1889900,143),(1889980,82),(1890000,59)] 1890000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows4 : PLift (rowsR 1 1890000 [
  (1895000,70),(1896000,54),(1898000,120),(1899000,86),(1899700,90),(1900000,345),(1911000,50),(1914000,51),
  (1917000,68),(1919000,76),(1919600,51),(1920000,145),(1930000,49),(1934000,56),(1936000,84),(1938000,80),
  (1939000,39),(1940000,108),(1944000,52),(1946000,54),(1947000,43),(1948000,51),(1949000,49),(1949500,45),
  (1950000,234),(1953000,50),(1955000,51),(1956000,100),(1957000,34),(1957500,36),(1958000,109),(1959000,78),
  (1959600,118),(1959800,100),(1959900,59),(1960000,288),(1967000,56),(1968000,70),(1969000,41),(1970000,85),
  (1972000,57),(1973000,34),(1974000,136),(1975000,42),(1975700,54),(1976000,85),(1977000,70),(1977800,103),
  (1978000,112),(1978900,89),(1979000,58),(1979500,160),(1979600,102),(1979700,58),(1979770,54),(1979800,79),
  (1979880,73),(1979900,59),(1979940,89),(1979960,111),(1979970,54),(1979980,107),(1979990,86),(1979996,82),
  (1980000,115),(1987000,121),(1987500,36),(1988000,94),(1989000,71),(1989700,56),(1990000,145),(1992000,103),
  (1993000,34),(1994000,120),(1994900,119),(1995000,90),(1995900,143),(1996000,118),(1997000,105),(1997500,83),
  (1997700,125),(1997800,114),(1997900,76),(1997960,112),(1998000,363),(1998700,83),(1998900,135),(1998960,45),
  (1999000,114),(1999200,60)] 1999200 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows5 : PLift (rowsR 1 1999200 [
  (1999400,71),(1999500,71),(1999600,134),(1999700,54),(1999760,86),(1999800,270),(1999880,107),(1999900,112),
  (1999930,55),(1999950,83),(1999960,83),(1999970,52),(1999976,54),(1999980,79),(1999986,51),(1999990,54),
  (1999996,135),(1999997,74),(2000000,90),(2014000,35),(2030000,46),(2040000,42),(2057000,35),(2065000,46),
  (2070000,57),(2083000,46),(2093000,49),(2099000,59),(2100000,63),(2139000,38),(2150000,39),(2160000,86),
  (2176000,32),(2190000,53),(2200000,91),(2213000,38),(2225000,49),(2236000,60),(2240000,67),(2250000,60),
  (2262000,38),(2270000,49),(2275000,63),(2277000,52),(2279000,48),(2280000,128),(2291000,43),(2296000,60),
  (2300000,95),(2304000,41),(2310000,51),(2320000,82),(2329000,50),(2335000,93),(2337000,63),(2339000,64),
  (2339900,126),(2340000,132),(2350000,90),(2356000,60),(2360000,81),(2366000,56),(2368000,55),(2370000,91),
  (2376000,103),(2380000,125),(2385000,91),(2387000,45),(2388000,85),(2390000,70),(2392000,99),(2394000,179),
  (2395000,42),(2396000,70),(2397000,99),(2398000,99),(2398500,64),(2398800,92),(2399000,63),(2399200,63),
  (2399400,95),(2399600,123),(2399700,68),(2399800,68),(2399880,126),(2399900,55),(2399920,54),(2399940,64),
  (2399960,99),(2399970,53),(2399980,68),(2399990,123),(2399996,104),(2400000,61),(2438000,59),(2450000,68),
  (2466000,50),(2475000,66),(2480000,65),(2485000,38),(2490000,99),(2496000,99),(2500000,132),(2516000,51)] 2516000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows6 : PLift (rowsR 1 2516000 [
  (2520000,54),(2540000,55),(2548000,56),(2553000,56),(2561000,56),(2570000,75),(2574000,54),(2578000,99),
  (2580000,175),(2587000,78),(2590000,115),(2593000,38),(2596000,61),(2598000,89),(2599000,57),(2599800,89),
  (2600000,99),(2610000,44),(2627000,54),(2632000,71),(2637000,105),(2639000,67),(2640000,169),(2650000,57),
  (2656000,57),(2660000,148),(2666000,74),(2668000,83),(2670000,136),(2676000,65),(2679000,111),(2680000,99),
  (2685000,74),(2687000,65),(2688000,142),(2690000,99),(2691000,36),(2694000,99),(2695000,47),(2696000,61),
  (2697000,147),(2698000,81),(2698800,116),(2699000,84),(2699400,99),(2699600,72),(2699700,93),(2699800,71),
  (2699870,71),(2699900,112),(2699950,99),(2699970,84),(2699990,156),(2699996,74),(2700000,72),(2720000,108),
  (2730000,41),(2740000,58),(2748000,78),(2750000,49),(2756000,78),(2759000,102),(2760000,119),(2770000,106),
  (2772000,35),(2776000,56),(2779000,111),(2780000,99),(2784000,75),(2786000,59),(2788000,149),(2789000,77),
  (2789700,75),(2790000,188),(2793000,66),(2795000,75),(2796000,99),(2797000,57),(2797600,51),(2798000,99),
  (2798600,75),(2799000,195),(2799400,75),(2799600,115),(2799800,177),(2799870,77),(2799900,119),(2799940,63),
  (2799960,75),(2799980,111),(2799990,107),(2799996,77)] 2799996 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows7 : PLift (rowsR 1 2799996 [
  (2800000,68),(2820000,46),(2838000,65),(2844000,86),(2848000,74),(2850000,98),(2860000,105),(2864000,39),
  (2868000,79),(2870000,75),(2873000,51),(2875000,62),(2877000,115),(2878000,59),(2878800,99),(2879000,61),
  (2879500,82),(2879700,82),(2879900,174),(2879970,144),(2880000,171),(2888000,68),(2890000,115),(2896000,99),
  (2898000,166),(2899000,76),(2899800,107),(2900000,155),(2910000,40),(2924000,64),(2930000,86),(2935000,104),
  (2937000,101),(2939000,104),(2939500,66),(2939900,113),(2940000,213),(2948000,105),(2950000,79),(2955000,67),
  (2957000,68),(2958000,105),(2959000,60),(2960000,165),(2964000,60),(2967000,105),(2969000,130),(2969700,118),
  (2969900,106),(2969960,67),(2970000,178),(2976000,82),(2979000,132),(2980000,167),(2984000,72),(2985000,62),
  (2987000,124),(2987600,82),(2987900,124),(2987960,63),(2988000,168),(2989000,114),(2989800,137),
  (2990000,215),(2992000,72),(2993000,46),(2994000,191),(2995000,68),(2996000,173),(2996900,156),(2997000,189),
  (2997700,81),(2998000,209),(2998500,111),(2998700,78),(2998770,78),(2998800,123),(2999000,241),(2999200,52),
  (2999400,153)] 2999400 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows8 : PLift (rowsR 1 2999400 [
  (2999500,62),(2999600,111),(2999670,69),(2999700,131),(2999770,66),(2999800,119),(2999860,115),(2999880,111),
  (2999900,179),(2999940,159),(2999950,62),(2999960,83),(2999970,111),(2999976,52),(2999980,78),(2999986,103),
  (2999990,119),(2999991,27),(2999995,81),(2999997,62),(3000000,121),(3040000,64),(3060000,36),(3082000,47),
  (3108000,47),(3120000,69),(3140000,47),(3150000,55),(3160000,57),(3174000,49),(3180000,70),(3187000,49),
  (3190000,57),(3192000,49),(3196000,65),(3199000,72),(3200000,88),(3220000,35),(3240000,48),(3267000,48),
  (3281000,59),(3290000,74),(3298000,67),(3300000,73),(3320000,44),(3332000,48),(3344000,81),(3350000,93),
  (3354000,45),(3358000,62),(3360000,124),(3375000,59),(3380000,86),(3387000,59),(3390000,75),(3395000,96),
  (3397000,65),(3399000,117),(3399600,70),(3400000,174),(3420000,72),(3430000,45),(3441000,59),(3450000,53),
  (3461000,61),(3468000,96),(3471000,65),(3474000,66),(3476000,52),(3478000,64),(3479000,82),(3480000,175),
  (3486000,53),(3490000,74),(3493000,50),(3496000,81),(3498000,99),(3499000,89),(3499800,124),(3500000,196),
  (3510000,44),(3520000,53),(3536000,51),(3542000,64),(3553000,77),(3558000,93),(3560000,101),(3565000,41),
  (3570000,81),(3576000,111),(3579000,85),(3580000,102),(3584000,73),(3587000,94),(3588000,180),(3590000,112),
  (3592000,64),(3595000,142)] 3595000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows9 : PLift (rowsR 1 3595000 [
  (3596000,164),(3597000,74),(3597600,66),(3598000,128),(3598500,64),(3598800,112),(3599000,81),(3599400,138),
  (3599600,128),(3599700,64),(3599800,146),(3599870,81),(3599900,124),(3599940,102),(3599960,92),(3599980,140),
  (3599990,145),(3599995,79),(3600000,78),(3640000,47),(3658000,46),(3675000,89),(3680000,96),(3687000,47),
  (3690000,81),(3696000,63),(3700000,190),(3720000,54),(3736000,65),(3740000,81),(3745000,47),(3750000,72),
  (3757000,83),(3760000,174),(3768000,81),(3770000,72),(3775000,67),(3778000,159),(3779000,87),(3779600,80),
  (3779900,145),(3779960,67),(3780000,134),(3788000,108),(3790000,135),(3795000,111),(3796000,65),
  (3798000,160),(3799000,146),(3799600,97),(3799900,224),(3799970,102),(3800000,220),(3828000,115),
  (3837000,91),(3840000,154),(3850000,89),(3860000,104),(3864000,50),(3868000,82),(3870000,151),(3872000,32),
  (3876000,94),(3879000,158),(3879700,79),(3880000,173),(3885000,66),(3887000,79),(3888000,99),(3890000,217),
  (3894000,134),(3896000,157),(3897000,88),(3897600,59),(3898000,108),(3898500,59),(3898800,102),(3899000,149),
  (3899500,99),(3899700,114)] 3899700 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows10 : PLift (rowsR 1 3899700 [
  (3899800,142),(3899860,68),(3899900,147),(3899950,86),(3899970,88),(3899990,202),(3899996,79),(3900000,79),
  (3916000,118),(3920000,103),(3937000,103),(3940000,140),(3945000,74),(3948000,146),(3950000,106),
  (3954000,84),(3956000,85),(3958000,116),(3959000,154),(3959600,145),(3959800,104),(3959900,136),
  (3959960,109),(3960000,242),(3968000,82),(3970000,104),(3975000,88),(3976000,86),(3978000,147),(3979000,104),
  (3979800,153),(3980000,310),(3984000,104),(3986000,84),(3987000,88),(3987900,200),(3988000,128),(3988600,63),
  (3989000,160),(3989600,162),(3989800,147),(3989900,211),(3989960,113),(3989990,203),(3989996,83),
  (3990000,69),(3992000,60),(3994000,102),(3995000,142),(3995900,174),(3996000,212),(3997000,92),(3997600,88),
  (3997900,148),(3997970,83),(3998000,160),(3998500,85),(3998800,148),(3998900,108),(3998970,102),
  (3999000,201),(3999200,53),(3999500,142),(3999600,171),(3999700,83),(3999770,93),(3999800,202),(3999850,67),
  (3999880,105),(3999900,202)] 3999900 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows11 : PLift (rowsR 1 3999900 [
  (3999930,68),(3999960,167),(3999970,83),(3999980,161),(3999986,85),(3999990,83),(3999993,81),(3999997,150),
  (4000000,86),(4050000,53),(4080000,55),(4110000,27),(4130000,55),(4140000,53),(4161000,48),(4183000,90),
  (4199000,135),(4200000,89),(4240000,28),(4272000,55),(4290000,76),(4300000,58),(4320000,53),(4350000,73),
  (4370000,75),(4380000,78),(4390000,99),(4395000,65),(4398000,74),(4400000,162),(4420000,50),(4440000,68),
  (4455000,75),(4466000,75),(4470000,61),(4478000,97),(4480000,121),(4485000,56),(4490000,118),(4495000,77),
  (4498000,99),(4499000,115),(4499900,177),(4500000,197),(4541000,66),(4550000,72),(4554000,30),(4560000,86),
  (4582000,99),(4590000,148),(4597000,77),(4600000,172),(4620000,53),(4640000,61),(4656000,89),(4668000,126),
  (4670000,60),(4676000,126),(4679000,146),(4679800,101),(4680000,193),(4688000,74),(4690000,97),(4696000,70),
  (4698000,72),(4700000,130),(4720000,79),(4731000,69),(4737000,81),(4740000,135),(4746000,55),(4750000,84),
  (4752000,31),(4758000,105),(4760000,128),(4768000,97),(4770000,103),(4776000,97),(4779000,103),(4780000,144),
  (4784000,72),(4787000,132),(4787300,28),(4788000,186),(4790000,176),(4792000,54),(4794000,111)] 4794000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows12 : PLift (rowsR 1 4794000 [
  (4795000,69),(4796000,99),(4797000,175),(4797600,71),(4798000,126),(4798500,74),(4798800,133),(4799000,163),
  (4799400,123),(4799600,111),(4799700,109),(4799800,196),(4799870,129),(4799900,186),(4799940,85),
  (4799960,102),(4799980,187),(4799986,72),(4799990,82),(4799996,104),(4800000,81),(4837000,66),(4850000,86),
  (4860000,88),(4870000,113),(4875000,55),(4879000,139),(4880000,90),(4886000,106),(4889000,175),(4890000,197),
  (4893000,50),(4896000,148),(4898000,176),(4898600,65),(4899000,136),(4899700,139),(4899900,192),
  (4899970,108),(4900000,205),(4928000,75),(4936000,71),(4940000,107),(4948000,89),(4950000,145),(4960000,110),
  (4968000,67),(4970000,84),(4977000,160),(4979000,182),(4979800,131),(4980000,209),(4986000,84),(4988000,94),
  (4989000,116),(4989600,67),(4990000,173),(4992000,29),(4995000,116),(4997000,146),(4997900,181),
  (4998000,186),(4998400,29),(4999000,204),(4999500,75),(4999800,179),(4999900,170),(4999990,297),(4999996,80),
  (5000000,94)] 5000000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows13 : PLift (rowsR 1 5000000 [
  (5040000,75),(5074000,46),(5100000,73),(5135000,61),(5160000,95),(5170000,36),(5180000,67),(5195000,76),
  (5200000,79),(5220000,32),(5251000,63),(5274000,99),(5280000,155),(5300000,96),(5313000,61),(5328000,91),
  (5340000,118),(5355000,79),(5360000,109),(5368000,83),(5370000,77),(5376000,114),(5380000,109),(5385000,80),
  (5388000,114),(5390000,128),(5394000,114),(5396000,70),(5398000,158),(5399000,119),(5399400,81),
  (5399800,154),(5399900,98),(5399950,88),(5400000,225),(5445000,74),(5460000,83),(5480000,119),(5490000,144),
  (5496000,69),(5500000,144),(5510000,34),(5520000,82),(5540000,100),(5550000,73),(5560000,118),(5568000,81),
  (5572000,97),(5577000,150),(5579000,143),(5580000,199),(5586000,82),(5590000,155),(5593000,71),(5596000,116),
  (5597000,76),(5598000,216),(5598600,64),(5599000,98),(5599400,84),(5599800,255),(5599900,143),(5599970,155),
  (5600000,299),(5641000,85),(5660000,89),(5664000,29),(5670000,123),(5676000,43),(5681000,120),(5688000,107),
  (5690000,86),(5695000,91),(5697000,121),(5698000,96),(5699000,123),(5699900,248),(5699930,33),(5700000,211)] 5700000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows14 : PLift (rowsR 1 5700000 [
  (5727000,60),(5742000,108),(5751000,88),(5757000,100),(5759000,151),(5759600,74),(5760000,204),(5770000,86),
  (5777000,101),(5780000,207),(5787000,75),(5790000,215),(5796000,204),(5798000,165),(5799000,123),
  (5799800,172),(5800000,358),(5822000,41),(5832000,41),(5846000,129),(5850000,104),(5860000,124),
  (5868000,130),(5870000,81),(5874000,79),(5877000,130),(5878000,104),(5879000,197),(5879700,150),
  (5879900,207),(5879960,93),(5880000,247),(5888000,101),(5890000,130),(5896000,122),(5898000,173),
  (5899000,128),(5899700,93),(5900000,258),(5911000,50),(5920000,131),(5929000,88),(5934000,109),(5937000,92),
  (5939000,152),(5939800,177),(5940000,261),(5950000,135),(5955000,76),(5958000,124),(5960000,215),
  (5964000,49),(5967000,91),(5969000,135),(5969600,70),(5970000,216),(5975000,124),(5976000,208),(5977000,70),
  (5978000,222),(5979000,157),(5979600,94),(5979900,209),(5979930,25)] 5979930 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows15 : PLift (rowsR 1 5979930 [
  (5980000,263),(5982000,26),(5985000,124),(5987000,110),(5987800,133),(5988000,222),(5989000,122),
  (5989800,171),(5990000,215),(5992000,82),(5994000,235),(5995000,77),(5995500,68),(5996000,214),(5996800,166),
  (5997000,214),(5997600,171),(5997900,204),(5997960,79),(5998000,224),(5998500,107),(5998700,105),
  (5998800,227),(5998900,107),(5998960,79),(5999000,232),(5999400,228),(5999600,235),(5999700,242),
  (5999760,105),(5999800,342),(5999850,83),(5999880,178),(5999900,225),(5999940,153),(5999960,205),
  (5999970,157),(5999972,24),(5999980,229),(5999986,105),(5999990,210),(5999995,162),(5999998,162),
  (6000000,153),(6080000,31),(6120000,32),(6162000,41),(6210000,82),(6241000,97),(6278000,82),(6294000,116),
  (6300000,116),(6336000,27),(6368000,87),(6380000,99),(6394000,108),(6400000,110),(6440000,26),(6468000,74),
  (6486000,96),(6500000,112),(6545000,38),(6560000,89)] 6560000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows16 : PLift (rowsR 1 6560000 [
  (6575000,115),(6580000,134),(6590000,119),(6597000,99),(6600000,279),(6647000,74),(6660000,88),(6675000,87),
  (6683000,101),(6690000,126),(6696000,76),(6700000,191),(6720000,75),(6734000,24),(6751000,116),(6760000,116),
  (6766000,29),(6770000,83),(6777000,99),(6780000,201),(6784000,37),(6788000,141),(6790000,229),(6796000,144),
  (6798000,178),(6798400,26),(6799000,128),(6799600,94),(6799900,235),(6799940,37),(6800000,235),(6837000,80),
  (6840000,89),(6856000,110),(6860000,105),(6864000,21),(6870000,95),(6877000,89),(6880000,185),(6885000,40),
  (6888000,101),(6890000,140),(6896000,116),(6898000,191),(6899000,197),(6899400,40),(6899900,267),
  (6900000,278),(6920000,55),(6931000,91),(6944000,113),(6950000,102),(6956000,91),(6958000,110),(6960000,193),
  (6966000,49),(6970000,142),(6975000,88),(6978000,126),(6979000,126),(6980000,202),(6984000,71),(6986000,91),
  (6988000,131),(6989000,179),(6989700,104),(6990000,306),(6993000,90),(6995000,92),(6996000,127)] 6996000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows17 : PLift (rowsR 1 6996000 [
  (6997000,127),(6997600,90),(6998000,263),(6998600,102),(6999000,274),(6999300,59),(6999700,234),(6999730,26),
  (6999800,208),(6999860,89),(6999900,207),(6999950,111),(6999980,273),(6999985,41),(6999990,127),(6999994,78),
  (7000000,145),(7040000,50),(7082000,28),(7111000,41),(7120000,28),(7144000,87),(7160000,105),(7170000,55),
  (7180000,112),(7185000,42),(7192000,135),(7196000,98),(7198000,130),(7199000,98),(7199600,128),(7200000,387),
  (7269000,27),(7290000,33),(7315000,45),(7350000,102),(7363000,75),(7372000,49),(7380000,94),(7395000,127),
  (7400000,157),(7428000,29),(7442000,46),(7463000,113),(7470000,109),(7476000,46),(7480000,109),(7490000,131),
  (7497000,102),(7500000,320),(7520000,53),(7540000,100),(7548000,31),(7557000,112),(7560000,204),(7568000,31),
  (7579000,140),(7580000,102),(7585000,29),(7590000,176),(7596000,116),(7598000,124),(7599000,113),
  (7599900,214),(7600000,220),(7644000,60),(7650000,54),(7656000,29),(7667000,102),(7672000,116),(7678000,119),
  (7680000,178),(7686000,30),(7690000,101),(7697000,116)] 7697000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows18 : PLift (rowsR 1 7697000 [
  (7699000,171),(7700000,286),(7722000,67),(7737000,117),(7740000,146),(7750000,123),(7752000,24),
  (7758000,117),(7760000,189),(7767000,87),(7770000,220),(7776000,161),(7779000,162),(7780000,222),
  (7784000,33),(7787000,136),(7788000,125),(7790000,266),(7794000,185),(7795000,66),(7796000,181),
  (7797000,205),(7797600,105),(7798000,232),(7798800,185),(7799000,165),(7799400,116),(7799600,173),
  (7799700,127),(7799750,55),(7799800,181),(7799850,48),(7799900,222),(7799970,326),(7799975,48),(7799980,119),
  (7799985,41),(7799990,136),(7799993,45),(7800000,233),(7830000,55),(7840000,60),(7863000,103),(7870000,124),
  (7877000,138),(7880000,268),(7885000,41),(7888000,121),(7890000,207),(7893000,29),(7896000,167),
  (7898000,171),(7899000,202),(7899500,56),(7899900,240),(7899950,46),(7900000,238),(7913000,49),(7920000,228),
  (7935000,46),(7940000,144),(7947000,63)] 7947000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows19 : PLift (rowsR 1 7947000 [
  (7950000,149),(7956000,152),(7959000,180),(7960000,230),(7965000,41),(7968000,169),(7970000,166),
  (7974000,120),(7976000,231),(7977000,104),(7977700,102),(7978000,177),(7978600,63),(7979000,229),
  (7979400,101),(7979700,230),(7979800,219),(7979900,222),(7979970,213),(7979990,311),(7979994,49),
  (7980000,189),(7984000,68),(7987000,140),(7988000,215),(7988500,31),(7989000,194),(7989600,119),
  (7989900,229),(7989940,33),(7990000,299),(7992000,95),(7995000,222),(7996000,287),(7997000,236),
  (7997600,150),(7997800,181),(7997900,153),(7997940,57),(7997990,243),(7997993,33),(7998000,173),(7998400,44),
  (7998900,321),(7998970,119),(7999000,229),(7999200,61),(7999500,140),(7999600,190),(7999700,142),
  (7999780,232),(7999800,325),(7999870,137),(7999900,353)] 7999900 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows20 : PLift (rowsR 1 7999900 [
  (7999920,47),(7999960,225),(7999970,140),(7999971,20),(7999980,218),(7999985,94),(7999990,137),(7999993,97),
  (7999997,142),(8000000,214),(8060000,23),(8100000,35),(8200000,65),(8260000,66),(8280000,55),(8300000,34),
  (8330000,55),(8355000,108),(8360000,37),(8374000,99),(8388000,110),(8390000,31),(8398000,195),(8400000,252),
  (8450000,32),(8473000,56),(8499000,134),(8500000,60),(8538000,31),(8557000,100),(8576000,120),(8580000,147),
  (8595000,111),(8600000,136),(8626000,25),(8640000,101),(8666000,127),(8670000,152),(8676000,36),
  (8680000,127),(8685000,36),(8690000,244),(8694000,51),(8697000,126),(8699000,181),(8699600,74),(8700000,319),
  (8734000,51),(8740000,36),(8750000,54),(8760000,116),(8770000,121),(8775000,46),(8778000,107),(8780000,117),
  (8784000,31),(8789000,240),(8790000,154),(8793000,26),(8796000,114),(8798000,253),(8798500,33),(8799000,187),
  (8799700,159),(8799900,247),(8799950,51),(8800000,269),(8820000,31),(8840000,55),(8858000,130),(8870000,201),
  (8874000,38),(8877000,103),(8879000,164),(8879500,35),(8880000,238)] 8880000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows21 : PLift (rowsR 1 8880000 [
  (8888000,153),(8890000,318),(8892000,23),(8896000,102),(8898000,197),(8899000,185),(8899800,197),
  (8900000,257),(8911000,30),(8932000,139),(8940000,190),(8946000,47),(8950000,101),(8955000,77),(8958000,159),
  (8960000,267),(8964000,47),(8967000,109),(8969000,183),(8969700,119),(8970000,364),(8976000,116),
  (8979000,258),(8980000,300),(8985000,121),(8987000,132),(8988000,253),(8989000,187),(8989800,204),
  (8990000,335),(8992000,40),(8994000,134),(8995000,101),(8995500,34),(8996000,138),(8996400,34),(8997000,243),
  (8997700,132),(8998000,365),(8998500,103),(8998800,204),(8998900,142),(8998940,33),(8999000,267),
  (8999400,157),(8999600,239),(8999640,34),(8999700,199),(8999750,59),(8999800,268),(8999840,52),(8999880,191),
  (8999900,311),(8999920,37),(8999960,259)] 8999960 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows22 : PLift (rowsR 1 8999960 [
  (8999970,163),(8999974,39),(8999980,138),(8999983,35),(8999990,209),(8999992,37),(8999998,204),(9000000,134),
  (9120000,50),(9180000,39),(9200000,57),(9250000,24),(9288000,34),(9310000,62),(9344000,51),(9352000,44),
  (9361000,62),(9380000,105),(9390000,42),(9396000,49),(9400000,136),(9440000,62),(9450000,41),(9464000,52),
  (9475000,65),(9481000,139),(9490000,79),(9497000,73),(9500000,206),(9522000,50),(9546000,103),(9555000,68),
  (9560000,113),(9568000,68),(9570000,77),(9576000,73),(9580000,154),(9585000,34),(9588000,107),(9590000,121),
  (9594000,96),(9596000,112),(9598000,271),(9599000,188),(9599400,56),(9599800,262),(9599900,145),
  (9599990,295),(9600000,141),(9650000,56),(9660000,68),(9673000,64),(9680000,142),(9690000,164),(9696000,40),
  (9700000,249),(9724000,37),(9740000,114),(9750000,124),(9757000,60),(9760000,141),(9768000,71),(9770000,82),
  (9775000,67),(9778000,212),(9779000,126),(9780000,254),(9786000,67),(9789000,217),(9790000,277),(9793000,37),
  (9796000,199),(9797000,111),(9797500,42),(9798000,289)] 9798000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows23 : PLift (rowsR 1 9798000 [
  (9798700,65),(9799000,181),(9799600,160),(9799800,265),(9799900,199),(9799980,272),(9800000,378),
  (9834000,37),(9843000,69),(9850000,61),(9856000,37),(9860000,110),(9867000,68),(9870000,137),(9875000,41),
  (9878000,176),(9880000,360),(9885000,36),(9889000,235),(9890000,176),(9895000,112),(9897000,219),
  (9898000,275),(9898500,36),(9899000,292),(9899700,263),(9899800,206),(9899850,36),(9899900,219),
  (9899970,210),(9899990,295),(9899991,20),(9900000,183),(9925000,34),(9940000,134),(9950000,155),(9954000,35),
  (9958000,153),(9960000,350),(9966000,35),(9970000,231),(9975000,120),(9978000,351),(9979000,191),
  (9979200,23),(9979800,188),(9980000,417),(9985000,66),(9988000,340),(9989000,227),(9989500,62),(9989900,361)] 9989900 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows24 : PLift (rowsR 1 9989900 [
  (9989940,35),(9990000,378),(9994000,151),(9995000,117),(9996000,404),(9997000,135),(9997700,131),
  (9998000,401),(9998800,175),(9999000,362),(9999600,268),(9999700,113),(9999740,35),(9999800,295),
  (9999900,342),(9999950,126),(9999980,373),(9999986,62),(9999990,129),(9999991,25),(9999997,169),
  (10000000,251),(10140000,46),(10200000,29),(10290000,30),(10360000,60),(10400000,37),(10450000,27),
  (10500000,37),(10580000,33),(10640000,36),(10680000,33),(10720000,42),(10740000,44),(10760000,67),
  (10770000,38),(10780000,56),(10790000,30),(10800000,168),(10890000,30),(10950000,47),(10980000,76),
  (11000000,123),(11040000,61),(11060000,24),(11100000,46),(11150000,65),(11160000,73),(11180000,65),
  (11190000,39),(11200000,151),(11270000,31),(11310000,49),(11340000,66),(11360000,45),(11370000,33),
  (11380000,43),(11390000,49),(11396000,85),(11400000,219),(11480000,67),(11500000,42),(11520000,76),
  (11550000,76),(11570000,83),(11590000,119),(11600000,181),(11640000,40),(11670000,64),(11680000,34),
  (11690000,41),(11696000,43),(11700000,140),(11750000,123),(11760000,82),(11790000,86),(11800000,92),
  (11840000,62)] 11840000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows25 : PLift (rowsR 1 11840000 [
  (11850000,31),(11870000,47),(11880000,188),(11900000,95),(11910000,32),(11920000,42),(11930000,32),
  (11940000,180),(11950000,36),(11955000,62),(11960000,151),(11970000,131),(11976000,46),(11980000,74),
  (11985000,36),(11988000,63),(11990000,34),(11994000,226),(11996000,181),(11997000,77),(11998000,139),
  (11999000,139),(11999700,338),(11999900,255),(11999990,418),(12000000,157),(12310000,37),(12400000,51),
  (12460000,38),(12500000,37),(12580000,87),(12600000,74),(12730000,48),(12760000,36),(12800000,47),
  (12880000,51),(12900000,33),(12950000,44),(12980000,56),(13000000,81),(13110000,39),(13160000,84),
  (13190000,73),(13200000,151),(13260000,28),(13300000,42),(13350000,49),(13380000,47),(13400000,93),
  (13440000,47),(13490000,97),(13500000,155),(13560000,88),(13570000,28),(13580000,64),(13590000,32),
  (13600000,146),(13670000,35),(13700000,91),(13720000,38),(13750000,80),(13760000,55),(13770000,37),
  (13780000,81),(13790000,49),(13797000,102),(13800000,286),(13860000,57),(13890000,60),(13900000,55),
  (13920000,84),(13940000,88),(13950000,53),(13960000,77),(13970000,48),(13975000,49),(13980000,236),
  (13986000,38),(13990000,51),(13993000,49),(13995000,73),(13998000,291),(13999000,85),(13999300,42),
  (13999900,308),(14000000,321)] 14000000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows26 : PLift (rowsR 1 14000000 [
  (14100000,38),(14220000,38),(14260000,38),(14300000,49),(14340000,57),(14360000,51),(14380000,89),
  (14390000,84),(14393000,36),(14397000,99),(14399000,79),(14400000,248),(14500000,45),(14580000,50),
  (14620000,54),(14670000,91),(14690000,77),(14696000,38),(14700000,93),(14750000,54),(14770000,50),
  (14790000,109),(14800000,89),(14850000,54),(14880000,55),(14900000,57),(14930000,82),(14938000,59),
  (14940000,71),(14950000,41),(14960000,91),(14970000,62),(14980000,88),(14988000,71),(14990000,53),
  (14994000,118),(14996000,68),(14997000,53),(14998000,55),(14999000,102),(14999400,59),(14999600,57),
  (15000000,451),(15080000,31),(15130000,44),(15180000,84),(15200000,66),(15310000,40),(15360000,52),
  (15400000,121),(15480000,53),(15510000,45),(15540000,88),(15560000,74),(15570000,32),(15580000,91),
  (15590000,48),(15596000,104),(15600000,348),(15660000,30),(15700000,44),(15750000,60),(15770000,90),
  (15780000,96),(15790000,43),(15795000,46),(15800000,207),(15840000,71),(15870000,45),(15880000,61),
  (15890000,40),(15897000,49),(15900000,98),(15920000,90),(15930000,30),(15940000,63),(15950000,54),
  (15955000,46),(15960000,331),(15970000,43),(15976000,57),(15980000,210),(15985000,34),(15990000,91),
  (15995000,105),(15996000,101),(15998000,190),(15999000,98),(15999900,341),(16000000,350)] 16000000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows27 : PLift (rowsR 1 16000000 [
  (16170000,43),(16250000,36),(16400000,56),(16490000,74),(16500000,47),(16560000,35),(16600000,38),
  (16660000,46),(16700000,101),(16730000,59),(16740000,44),(16760000,49),(16770000,49),(16780000,59),
  (16790000,67),(16796000,119),(16800000,360),(16880000,46),(16900000,73),(16940000,52),(16970000,104),
  (16980000,110),(16990000,62),(16997000,67),(17000000,215),(17080000,44),(17100000,44),(17160000,38),
  (17200000,39),(17280000,59),(17300000,32),(17340000,105),(17360000,102),(17370000,46),(17380000,62),
  (17390000,52),(17395000,64),(17400000,316),(17470000,49),(17490000,62),(17500000,48),(17550000,105),
  (17570000,91),(17578000,70),(17580000,62),(17590000,45),(17595000,46),(17600000,283),(17650000,47),
  (17670000,47),(17690000,68),(17700000,188),(17750000,98),(17760000,93),(17770000,36),(17780000,113),
  (17790000,93),(17797000,98),(17800000,269),(17820000,31),(17850000,55),(17870000,85),(17878000,97),
  (17880000,113),(17890000,55),(17898000,130),(17900000,108),(17910000,47),(17920000,66),(17930000,43),
  (17937000,122),(17940000,320),(17950000,52),(17955000,49),(17960000,193),(17964000,33),(17970000,195),
  (17976000,140),(17978000,85),(17979000,64),(17980000,239),(17985000,64),(17988000,191),(17990000,211),
  (17991000,33)] 17991000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows28 : PLift (rowsR 1 17991000 [
  (17993000,78),(17994000,183),(17995000,47),(17996000,216),(17996400,32),(17997000,109),(17998000,335),
  (17998500,47),(17998800,108),(17999000,116),(17999300,108),(17999400,141),(17999500,46),(17999600,187),
  (17999700,143),(17999800,281),(17999860,64),(17999880,71),(17999900,109),(17999920,64),(17999940,113),
  (17999950,47),(17999960,106),(17999970,106),(17999976,48),(17999980,93),(17999986,66),(17999990,74),
  (17999993,66),(17999995,66),(17999997,62),(17999998,34),(18000000,56),(18240000,37),(18370000,39),
  (18430000,59),(18500000,52),(18590000,54),(18620000,71),(18680000,53),(18700000,81),(18720000,31),
  (18760000,78),(18780000,55),(18790000,52),(18795000,41),(18800000,118),(18850000,49),(18880000,115),
  (18890000,52),(18898000,82),(18900000,212),(18950000,57),(18960000,51),(18980000,107),(18990000,75),
  (18996000,57),(19000000,333),(19110000,41),(19150000,54),(19170000,51),(19190000,71),(19200000,165),
  (19300000,41),(19350000,87),(19370000,52),(19390000,108),(19400000,88),(19450000,84),(19470000,67),
  (19490000,108),(19499000,112),(19500000,124),(19540000,69),(19560000,118),(19570000,34),(19580000,146),
  (19590000,69),(19596000,107),(19598000,78),(19600000,410),(19670000,50),(19690000,127)] 19690000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows29 : PLift (rowsR 1 19690000 [
  (19700000,78),(19720000,51),(19740000,154),(19750000,41),(19760000,136),(19770000,59),(19778000,82),
  (19780000,103),(19790000,153),(19795000,126),(19796000,82),(19797000,53),(19798000,126),(19799000,119),
  (19799500,110),(19799600,73),(19799700,53),(19799800,117),(19799900,111),(19799990,426),(19799998,127),
  (19800000,50),(19870000,104),(19880000,122),(19890000,60),(19896000,45),(19900000,126),(19920000,82),
  (19930000,33),(19940000,106),(19948000,86),(19950000,86),(19958000,86),(19960000,133),(19970000,83),
  (19975000,71),(19977000,115),(19978000,95),(19979000,71),(19979700,134),(19980000,429),(19987000,74),
  (19989000,118),(19990000,135),(19992000,57),(19994000,60),(19995000,58),(19996000,115),(19997000,52),
  (19997600,76),(19998000,307),(19998800,83),(19999000,115),(19999500,136),(19999600,86),(19999800,281),
  (19999900,136),(19999990,502),(19999993,55),(19999997,134),(20000000,74),(20150000,35),(20300000,38),
  (20400000,38),(20580000,36),(20650000,36),(20700000,49),(20800000,36),(20930000,45),(21000000,124),
  (21360000,33),(21500000,39),(21600000,63),(21780000,34),(21930000,49),(22000000,62),(22110000,32),
  (22250000,48)] 22250000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows30 : PLift (rowsR 1 22250000 [
  (22360000,49),(22400000,60),(22500000,52),(22620000,35),(22710000,50),(22760000,66),(22780000,49),
  (22800000,133),(22910000,40),(22960000,47),(23000000,85),(23040000,40),(23110000,50),(23200000,62),
  (23300000,50),(23350000,64),(23370000,54),(23390000,59),(23395000,51),(23400000,158),(23500000,65),
  (23560000,51),(23600000,67),(23660000,51),(23680000,51),(23700000,74),(23760000,81),(23800000,95),
  (23850000,74),(23870000,41),(23880000,72),(23900000,64),(23920000,85),(23940000,135),(23950000,40),
  (23960000,64),(23970000,92),(23980000,85),(23986000,70),(23988000,70),(23990000,54),(23992000,55),
  (23994000,82),(23996000,95),(23997000,63),(23998000,63),(23999000,177),(23999400,126),(23999600,85),
  (23999800,146),(23999900,145),(23999990,445),(23999996,92),(24000000,53),(24380000,45),(24500000,54),
  (24700000,72),(24800000,99),(24860000,42),(24900000,73),(24960000,75),(25000000,99),(25120000,36),
  (25200000,59),(25410000,51),(25500000,72),(25600000,67),(25700000,69),(25740000,49),(25760000,38),
  (25800000,170),(25870000,66),(25900000,95),(25960000,96),(25980000,72),(25990000,55),(26000000,191),
  (26100000,40),(26260000,45),(26320000,59),(26370000,94),(26390000,56),(26400000,136),(26500000,49),
  (26570000,68),(26600000,94),(26660000,63),(26680000,72),(26700000,111),(26760000,56),(26790000,95),
  (26800000,92),(26860000,110),(26880000,150),(26900000,81)] 26900000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows31 : PLift (rowsR 1 26900000 [
  (26920000,46),(26940000,72),(26950000,43),(26960000,57),(26970000,112),(26980000,70),(26988000,99),
  (26990000,72),(26994000,87),(26996000,69),(26997000,72),(26998000,62),(26999000,174),(26999500,77),
  (26999800,171),(27000000,554),(27200000,75),(27360000,66),(27450000,65),(27500000,78),(27560000,62),
  (27590000,81),(27600000,102),(27700000,72),(27750000,60),(27790000,120),(27800000,79),(27840000,64),
  (27860000,53),(27880000,116),(27890000,71),(27896000,53),(27900000,159),(27930000,59),(27950000,63),
  (27960000,82),(27970000,49),(27972000,31),(27980000,99),(27986000,63),(27990000,156),(27993000,48),
  (27996000,111),(27998000,140),(27998600,57),(27999000,119),(27999600,124),(27999800,99),(27999900,157),
  (27999970,158),(27999990,148),(27999996,71),(28000000,60),(28200000,42),(28380000,54),(28440000,63),
  (28480000,60),(28500000,74),(28600000,79),(28680000,110),(28700000,63),(28740000,75),(28770000,145),
  (28780000,53),(28788000,77),(28790000,54),(28795000,68),(28797000,75),(28799000,144),(28800000,488),
  (28880000,60),(28900000,93),(28960000,80),(28980000,120),(28990000,64),(28998000,85),(29000000,120),
  (29140000,44),(29250000,62),(29300000,55),(29350000,81),(29370000,77),(29390000,81)] 29390000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows32 : PLift (rowsR 1 29390000 [
  (29398000,117),(29400000,214),(29480000,75),(29500000,67),(29550000,60),(29570000,61),(29580000,82),
  (29590000,51),(29600000,118),(29640000,51),(29670000,82),(29690000,106),(29698000,152),(29700000,390),
  (29760000,69),(29790000,110),(29800000,124),(29840000,62),(29850000,55),(29870000,102),(29876000,71),
  (29880000,355),(29890000,103),(29898000,110),(29900000,159),(29920000,63),(29930000,44),(29940000,154),
  (29950000,62),(29960000,131),(29968000,85),(29970000,168),(29977000,68),(29980000,162),(29985000,88),
  (29988000,344),(29990000,172),(29992000,49),(29994000,119),(29995000,53),(29996000,85),(29997000,193),
  (29998000,185),(29998500,65),(29998800,153),(29999000,151),(29999400,150),(29999600,127),(29999700,129),
  (29999800,160),(29999850,63),(29999880,115),(29999900,150),(29999940,115),(29999960,130),(29999970,88),
  (29999980,132),(29999986,81),(29999990,107),(29999991,21),(29999995,73),(29999997,55),(30000000,107),
  (30480000,59),(30600000,23),(30810000,41),(31110000,45),(31200000,56),(31360000,39),(31500000,57),
  (31600000,50),(31740000,45),(31820000,70),(31900000,109),(31950000,81),(31980000,76)] 31980000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows33 : PLift (rowsR 1 31980000 [
  (32000000,96),(32300000,42),(32500000,47),(32800000,66),(32930000,86),(33000000,94),(33120000,22),
  (33320000,61),(33440000,68),(33500000,72),(33580000,98),(33600000,95),(33660000,22),(33800000,91),
  (33840000,39),(33900000,70),(33950000,75),(33970000,58),(33990000,89),(33996000,60),(34000000,130),
  (34200000,51),(34320000,47),(34450000,59),(34560000,78),(34650000,70),(34700000,80),(34740000,70),
  (34770000,70),(34790000,108),(34800000,128),(34860000,47),(34900000,63),(34950000,83),(34970000,62),
  (34990000,137),(34992000,37),(35000000,203),(35100000,41),(35260000,60),(35400000,82),(35550000,101),
  (35600000,135),(35640000,27),(35700000,72),(35760000,83),(35800000,164),(35840000,57),(35870000,74),
  (35880000,132),(35900000,85),(35920000,55),(35950000,108),(35960000,133),(35970000,64),(35976000,60),
  (35980000,99),(35986000,74),(35988000,78),(35990000,69),(35994000,116),(35996000,94),(35998000,208),
  (35998800,99),(35999000,64),(35999400,83),(35999600,81),(35999800,133),(35999900,185),(35999940,78),
  (35999970,128),(35999990,201),(35999996,79),(36000000,66),(36360000,24),(36580000,58),(36750000,66),
  (36800000,75),(36900000,108),(36960000,54),(37000000,132),(37260000,56),(37410000,120),(37500000,113),
  (37570000,69),(37600000,134),(37660000,43),(37700000,81),(37760000,99),(37790000,160)] 37790000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows34 : PLift (rowsR 1 37790000 [
  (37797000,82),(37799000,89),(37800000,224),(37880000,80),(37900000,99),(37950000,86),(37970000,82),
  (37980000,99),(37990000,111),(37996000,79),(37999000,158),(37999900,165),(38000000,258),(38280000,69),
  (38370000,73),(38400000,119),(38500000,71),(38610000,87),(38680000,110),(38700000,113),(38760000,133),
  (38790000,125),(38800000,216),(38860000,84),(38880000,134),(38900000,149),(38940000,99),(38960000,121),
  (38970000,79),(38980000,163),(38988000,149),(38990000,118),(38996000,134),(38998000,157),(38998800,99),
  (38999000,86),(38999500,72),(38999800,148),(38999900,163),(38999950,70),(38999990,222),(39000000,160),
  (39160000,79),(39200000,79),(39360000,72),(39400000,106),(39450000,60),(39480000,106),(39500000,85),
  (39540000,69),(39560000,74),(39580000,87),(39590000,116),(39596000,109),(39599000,172),(39599900,230),
  (39599960,86),(39600000,166),(39680000,68),(39700000,86),(39750000,73),(39760000,70),(39780000,110),
  (39790000,84),(39798000,124),(39800000,215),(39840000,84),(39850000,45),(39870000,92),(39879000,146),
  (39880000,102),(39888000,104)] 39888000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows35 : PLift (rowsR 1 39888000 [
  (39890000,84),(39895000,75),(39897000,86),(39899000,254),(39899600,90),(39899900,225),(39899980,162),
  (39900000,225),(39920000,53),(39940000,81),(39950000,110),(39957000,78),(39960000,213),(39970000,81),
  (39978000,156),(39980000,270),(39985000,71),(39988000,124),(39989000,86),(39989600,68),(39990000,239),
  (39992000,50),(39995000,111),(39996000,146),(39997000,71),(39997600,67),(39998000,213),(39998800,153),
  (39999000,217),(39999500,142),(39999600,105),(39999800,224),(39999880,137),(39999900,148),(39999960,223),
  (39999980,170),(39999986,74),(39999990,72),(39999993,70),(39999997,121),(40000000,78),(40600000,54),
  (40910000,29),(41300000,65),(41400000,48),(41710000,70),(41890000,85),(42000000,131),(42500000,35),
  (42880000,57),(43000000,76),(43200000,46),(43500000,55),(43700000,58),(43810000,67),(43900000,78),
  (43960000,69),(44000000,169),(44280000,56),(44500000,123),(44660000,70),(44750000,101),(44800000,131),
  (44850000,50),(44900000,86),(44960000,80),(44990000,164),(44998000,99),(45000000,189),(45440000,59),
  (45540000,73),(45600000,69),(45820000,77),(45900000,95)] 45900000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows36 : PLift (rowsR 1 45900000 [
  (45970000,61),(46000000,131),(46200000,48),(46400000,53),(46580000,71),(46680000,84),(46700000,54),
  (46760000,89),(46790000,106),(46800000,190),(46900000,146),(46980000,134),(47000000,99),(47250000,85),
  (47360000,86),(47400000,105),(47450000,29),(47500000,87),(47530000,31),(47580000,72),(47600000,97),
  (47680000,75),(47700000,83),(47760000,73),(47800000,178),(47850000,92),(47880000,189),(47900000,133),
  (47920000,49),(47940000,87),(47960000,174),(47970000,129),(47976000,62),(47980000,99),(47985000,63),
  (47988000,104),(47990000,123),(47995000,154),(47997000,145),(47998000,164),(47998800,165),(47999000,114),
  (47999500,106),(47999800,203),(47999870,85),(47999900,129),(47999960,149),(47999990,313),(47999996,87),
  (48000000,70),(48360000,54),(48510000,72),(48640000,74),(48720000,83),(48780000,84),(48800000,128),
  (48860000,84),(48880000,67),(48900000,191),(48930000,32),(48960000,111),(48980000,132),(48990000,192),
  (48996000,83),(48999000,182),(48999600,73),(49000000,316),(49320000,102),(49400000,91),(49480000,71),
  (49500000,107),(49600000,85),(49700000,130),(49770000,108)] 49770000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows37 : PLift (rowsR 1 49770000 [
  (49790000,134),(49794000,33),(49800000,193),(49860000,72),(49890000,173),(49896000,59),(49900000,131),
  (49920000,20),(49950000,89),(49970000,111),(49977000,74),(49980000,188),(49990000,179),(49997000,131),
  (49999000,230),(49999900,210),(50000000,340),(50400000,53),(50700000,26),(51000000,59),(51330000,46),
  (51620000,78),(51800000,77),(51910000,37),(52000000,78),(52230000,23),(52510000,54),(52740000,76),
  (52800000,97),(53000000,76),(53100000,33),(53200000,40),(53400000,95),(53550000,64),(53600000,82),
  (53700000,137),(53760000,83),(53800000,84),(53830000,31),(53880000,109),(53900000,96),(53950000,114),
  (53980000,163),(53990000,96),(53992000,33),(53999000,208),(53999500,73),(54000000,331),(54450000,57),
  (54600000,64),(54800000,81),(54900000,85),(54960000,59),(55000000,98),(55210000,96),(55320000,26),
  (55500000,95),(55610000,88),(55700000,101),(55760000,105),(55790000,150),(55800000,146),(55860000,64),
  (55900000,107),(55930000,62),(55960000,87),(55980000,219),(55990000,143),(55995000,87),(55998000,159),
  (55999000,99),(55999900,228),(55999950,73),(56000000,209),(56440000,64),(56660000,85)] 56660000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows38 : PLift (rowsR 1 56660000 [
  (56700000,85),(56800000,107),(56850000,33),(56900000,129),(56960000,109),(56980000,126),(56990000,98),
  (56998000,121),(57000000,225),(57250000,31),(57420000,85),(57550000,106),(57590000,130),(57600000,207),
  (57750000,122),(57800000,193),(57850000,26),(57900000,178),(57960000,125),(57980000,120),(57990000,95),
  (57997000,86),(58000000,225),(58200000,30),(58410000,89),(58500000,104),(58600000,88),(58680000,91),
  (58700000,69),(58740000,68),(58770000,93),(58790000,210),(58797000,106),(58799000,150),(58799600,79),
  (58800000,347),(58880000,81),(58900000,103),(58960000,89),(58980000,125),(58990000,101),(58995000,45),
  (59000000,204),(59110000,32),(59200000,89),(59290000,67),(59370000,164),(59390000,104),(59398000,126),
  (59400000,182),(59500000,94),(59570000,104),(59600000,213),(59640000,35),(59680000,121),(59700000,260),
  (59750000,90),(59760000,153),(59780000,185),(59790000,122),(59797000,101),(59800000,355),(59850000,124),
  (59870000,90),(59880000,266),(59890000,93),(59895000,45)] 59895000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows39 : PLift (rowsR 1 59895000 [
  (59900000,236),(59920000,68),(59940000,166),(59950000,67),(59960000,236),(59965000,39),(59970000,231),
  (59976000,124),(59980000,392),(59985000,88),(59988000,217),(59990000,267),(59994000,171),(59996000,171),
  (59997000,181),(59997600,89),(59998000,226),(59998500,70),(59998800,157),(59999000,171),(59999400,127),
  (59999600,157),(59999700,162),(59999760,88),(59999800,217),(59999880,211),(59999900,166),(59999940,111),
  (59999960,153),(59999970,122),(59999971,20),(59999980,171),(59999986,89),(59999990,162),(59999995,127),
  (60000000,262),(61200000,63),(61620000,25),(62100000,50),(62430000,65),(62700000,32),(62920000,82),
  (63000000,86),(63460000,27),(63720000,82),(63840000,65),(64000000,136),(64600000,75),(64800000,68),
  (65000000,83),(65570000,53),(65700000,95),(65800000,102),(65900000,86),(65970000,77),(66000000,178),
  (66400000,34),(66660000,86),(66800000,102),(66900000,99),(66960000,51),(67000000,126),(67200000,44),
  (67500000,102),(67600000,86),(67700000,102),(67760000,48),(67800000,150)] 67800000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows40 : PLift (rowsR 1 67800000 [
  (67870000,101),(67900000,193),(67960000,101),(67980000,121),(67990000,125),(67998000,144),(68000000,285),
  (68250000,21),(68400000,92),(68580000,90),(68640000,122),(68770000,156),(68800000,122),(68880000,116),
  (68900000,97),(68970000,153),(68990000,209),(68997000,99),(69000000,387),(69250000,46),(69300000,49),
  (69440000,87),(69520000,106),(69580000,128),(69600000,133),(69660000,30),(69700000,105),(69760000,95),
  (69790000,155),(69800000,148),(69840000,43),(69870000,110),(69890000,188),(69895000,38),(69900000,219),
  (69940000,120),(69960000,122),(69970000,97),(69975000,43),(69980000,194),(69986000,88),(69990000,194),
  (69993000,41),(69996000,101),(69998000,252),(69998600,79),(69999000,159),(69999300,36),(69999800,257),
  (69999900,243),(69999960,120),(69999990,305),(69999994,53),(70000000,118),(70500000,30),(71100000,50),
  (71250000,28),(71520000,91),(71700000,95),(71820000,108),(71920000,107),(71970000,104),(71990000,126),
  (71996000,99),(72000000,218),(72800000,40),(73100000,28),(73500000,74)] 73500000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows41 : PLift (rowsR 1 73500000 [
  (73720000,95),(73800000,61),(73920000,55),(74000000,127),(74360000,29),(74520000,55),(74700000,109),
  (74760000,29),(74800000,84),(74900000,89),(74980000,105),(75000000,163),(75240000,35),(75400000,57),
  (75570000,100),(75600000,130),(75690000,29),(75800000,157),(75860000,30),(75900000,114),(75960000,89),
  (75990000,165),(76000000,278),(76440000,31),(76560000,78),(76700000,119),(76780000,103),(76800000,130),
  (76900000,108),(76960000,51),(77000000,287),(77350000,120),(77400000,120),(77510000,91),(77560000,55),
  (77600000,168),(77640000,20),(77700000,172),(77760000,102),(77800000,224),(77850000,45),(77880000,169),
  (77900000,173),(77940000,121),(77960000,169),(77970000,139),(77976000,87),(77980000,169),(77985000,31),
  (77990000,230),(77996000,214),(77997000,103),(77998000,210),(77999000,223),(77999700,245),(77999800,181),
  (77999900,205),(77999970,209),(77999990,302),(77999993,32),(78000000,185),(78300000,31),(78400000,35),
  (78570000,30),(78700000,103),(78760000,60),(78800000,183),(78850000,29),(78880000,92)] 78880000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows42 : PLift (rowsR 1 78880000 [
  (78900000,138),(78960000,161),(78990000,274),(78996000,79),(79000000,321),(79130000,30),(79210000,141),
  (79400000,124),(79500000,147),(79560000,104),(79600000,310),(79650000,28),(79680000,117),(79700000,118),
  (79740000,92),(79760000,166),(79770000,83),(79780000,217),(79790000,236),(79795000,102),(79798000,296),
  (79799000,166),(79799800,298),(79799900,150),(79799990,311),(79799993,29),(79800000,145),(79840000,42),
  (79880000,286),(79890000,177),(79898000,204),(79900000,313),(79920000,59),(79950000,142),(79960000,185),
  (79970000,166),(79976000,119),(79979000,221),(79979500,59),(79980000,484),(79984000,30),(79988000,135),
  (79990000,350),(79992000,44),(79996000,240),(79997000,115),(79997600,96),(79998000,334),(79998400,29),
  (79999000,312),(79999200,31),(79999700,297)] 79999700 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows43 : PLift (rowsR 1 79999700 [
  (79999800,338),(79999850,44),(79999900,238),(79999960,210),(79999980,304),(79999986,93),(79999990,102),
  (79999993,80),(80000000,289),(81000000,33),(82060000,30),(82650000,31),(82880000,31),(83200000,59),
  (83400000,39),(83600000,55),(83700000,44),(83860000,59),(83990000,182),(84000000,147),(84630000,33),
  (84810000,33),(85000000,99),(85500000,64),(85680000,37),(85800000,126),(86000000,165),(86400000,89),
  (86580000,33),(86710000,139),(86800000,107),(86860000,36),(86900000,140),(86970000,155),(86990000,117),
  (87000000,262),(87380000,36),(87500000,67),(87680000,116),(87700000,35),(87750000,31),(87800000,179),
  (87850000,32),(87890000,144),(87900000,114),(87950000,51),(87980000,225),(87984000,23),(87990000,137),
  (87997000,117),(88000000,384),(88270000,30),(88530000,116),(88700000,143),(88750000,35),(88780000,103),
  (88800000,233),(88860000,32),(88900000,233),(88960000,120),(88990000,264),(88996000,55),(89000000,255),
  (89120000,24),(89300000,68),(89400000,137),(89470000,35),(89500000,55),(89570000,114),(89600000,232),
  (89640000,32)] 89640000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows44 : PLift (rowsR 1 89640000 [
  (89680000,122),(89700000,364),(89760000,90),(89790000,163),(89800000,191),(89850000,93),(89880000,253),
  (89890000,130),(89896000,64),(89900000,265),(89940000,155),(89950000,59),(89960000,136),(89965000,33),
  (89970000,160),(89976000,64),(89980000,239),(89985000,64),(89988000,152),(89990000,266),(89994000,118),
  (89996000,160),(89997000,214),(89997600,64),(89998000,199),(89998500,59),(89998800,138),(89999000,247),
  (89999500,155),(89999700,257),(89999800,238),(89999840,33),(89999900,322),(89999920,31),(89999970,322),
  (89999974,32),(89999980,115),(89999983,31),(89999990,157),(89999992,32),(89999998,157),(90000000,109),
  (91300000,32),(92000000,61),(92800000,48),(93100000,34),(93500000,51),(93600000,38),(93870000,72),
  (94000000,149),(94430000,33),(94600000,71),(94810000,143),(94940000,79),(95000000,150),(95280000,38),
  (95420000,41),(95550000,39),(95600000,68),(95700000,109),(95760000,41),(95800000,111),(95880000,118),
  (95900000,68),(95950000,68),(95980000,218),(95990000,127)] 95990000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows45 : PLift (rowsR 1 95990000 [
  (95994000,35),(95999000,268),(95999500,39),(96000000,410),(96560000,35),(96660000,40),(96800000,116),
  (96930000,127),(97000000,183),(97370000,51),(97400000,34),(97510000,70),(97600000,131),(97700000,125),
  (97750000,40),(97790000,251),(97800000,171),(97860000,40),(97900000,354),(97930000,27),(97970000,222),
  (97980000,253),(97990000,184),(97995000,64),(97999000,365),(97999900,328),(97999910,16),(98000000,352),
  (98470000,76),(98560000,71),(98600000,57),(98670000,42),(98700000,103),(98780000,149),(98800000,214),
  (98880000,135),(98900000,190),(98960000,131),(98980000,263),(98990000,268),(98997000,176),(98999000,362),
  (98999900,456),(98999990,335),(99000000,176),(99370000,45),(99400000,55),(99500000,104),(99560000,55),
  (99600000,278),(99650000,21),(99700000,146),(99750000,66),(99780000,212)] 99780000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows46 : PLift (rowsR 1 99780000 [
  (99790000,133),(99795000,38),(99800000,347),(99850000,38),(99880000,203),(99890000,156),(99899000,290),
  (99900000,376),(99940000,109),(99950000,74),(99960000,253),(99970000,107),(99975000,37),(99980000,271),
  (99990000,386),(99996000,181),(99998000,287),(99999000,253),(99999800,436),(99999900,212),(99999980,289),
  (99999990,175),(99999997,172),(100000000,181),(101400000,25),(102000000,24),(103400000,39),(104000000,43),
  (105000000,45),(106000000,29),(106800000,39),(107300000,38),(107600000,67),(107800000,78),(108000000,143),
  (109200000,40),(109800000,42),(110000000,61),(110500000,32),(111000000,39),(111600000,76),(111900000,82),
  (112000000,86),(112800000,31),(113400000,70),(113700000,59),(113900000,78),(114000000,207),(115000000,79),
  (115200000,41),(115500000,41),(115700000,46),(115900000,48),(116000000,88),(116700000,68),(116900000,46),
  (117000000,120),(117500000,45),(117600000,45),(117900000,45),(118000000,49),(118500000,51),(118800000,177),
  (119000000,47),(119200000,62),(119400000,151),(119500000,29),(119550000,35),(119600000,79),(119700000,62),
  (119800000,86)] 119800000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows47 : PLift (rowsR 1 119800000 [
  (119900000,127),(119950000,173),(119960000,82),(119970000,47),(119980000,78),(119990000,74),(119999000,405),
  (119999900,272),(120000000,357),(122500000,21),(124200000,37),(125000000,34),(125800000,33),(126000000,34),
  (127500000,41),(128000000,35),(129000000,58),(129600000,40),(130000000,51),(131100000,27),(131600000,37),
  (132000000,91),(133000000,47),(133600000,41),(134000000,60),(134400000,31),(134900000,43),(135000000,71),
  (135700000,56),(135800000,41),(136000000,93),(136800000,35),(137200000,52),(137500000,39),(137700000,76),
  (137800000,41),(137900000,36),(137970000,55),(138000000,164),(138700000,39),(139000000,63),(139200000,42),
  (139400000,48),(139500000,35),(139600000,43),(139700000,31),(139790000,104),(139800000,73),(139900000,87),
  (139950000,77),(139980000,179),(139990000,49),(139995000,55),(140000000,352),(141300000,29),(142600000,41),
  (143200000,51),(143700000,91),(143900000,55),(143960000,55),(144000000,228),(145100000,31),(146000000,42),
  (146700000,54),(146900000,40),(147000000,77),(147600000,52),(147900000,54),(148000000,52),(148500000,34),
  (149000000,99),(149300000,41),(149400000,67),(149500000,31),(149600000,51),(149700000,41),(149800000,51),
  (149900000,83),(149950000,93),(149970000,65),(149990000,113),(150000000,377),(151300000,43),(152000000,104),
  (153000000,28),(153600000,34),(154000000,45),(155000000,53),(155400000,47),(155600000,42),(155800000,70),
  (155900000,34),(155970000,67),(156000000,207)] 156000000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows48 : PLift (rowsR 1 156000000 [
  (157000000,60),(157600000,68),(157800000,65),(157900000,32),(157960000,43),(158000000,92),(158500000,46),
  (158800000,66),(159000000,110),(159200000,45),(159400000,66),(159500000,36),(159600000,234),(159700000,33),
  (159770000,44),(159800000,101),(159900000,101),(159960000,137),(159980000,95),(159990000,59),(160000000,411),
  (162000000,41),(164300000,36),(165000000,49),(166000000,51),(166600000,30),(167000000,47),(167400000,66),
  (167700000,88),(167900000,96),(167960000,59),(168000000,215),(169000000,70),(169500000,48),(169800000,98),
  (169900000,40),(169980000,62),(170000000,77),(171100000,47),(172000000,46),(173000000,52),(173400000,49),
  (173600000,51),(173800000,109),(173900000,36),(173950000,44),(174000000,183),(174800000,48),(175000000,47),
  (175500000,47),(175700000,47),(175800000,73),(175900000,32),(175960000,46),(176000000,137),(176400000,32),
  (176800000,50),(177000000,111),(177500000,46),(177600000,49),(177800000,74),(177900000,49),(177970000,52),
  (178000000,140),(178500000,97),(178700000,48),(178800000,109),(178900000,38),(178940000,30),(179000000,96),
  (179100000,33),(179200000,40),(179300000,32),(179360000,49),(179400000,211),(179500000,38),(179550000,37),
  (179600000,96),(179700000,154),(179760000,71),(179800000,264),(179850000,41),(179880000,96),(179900000,103),
  (179920000,49),(179940000,123),(179950000,34),(179960000,107),(179970000,97),(179977000,49),(179980000,125),
  (179988000,111)] 179988000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows49 : PLift (rowsR 1 179988000 [
  (179990000,66),(179993000,66),(179994000,74),(179995000,33),(179996000,99),(179997000,74),(179997600,47),
  (179998000,117),(179998800,94),(179999000,64),(179999400,134),(179999600,131),(179999700,71),(179999800,185),
  (179999870,49),(179999900,113),(179999970,383),(179999980,106),(179999986,48),(179999990,52),(179999995,115),
  (179999997,46),(180000000,101),(182700000,32),(184000000,39),(185100000,40),(186300000,77),(187000000,64),
  (187500000,39),(187800000,75),(188000000,150),(188700000,78),(188900000,67),(189000000,115),(189600000,67),
  (189800000,52),(189900000,49),(189980000,70),(190000000,129),(191400000,51),(191900000,66),(192000000,71),
  (193200000,41),(193800000,112),(194000000,74),(194500000,42),(194700000,42),(194900000,57),(195000000,115),
  (195500000,52),(195600000,51),(195800000,81),(195900000,42),(195960000,55),(196000000,292),(196800000,56),
  (197000000,70),(197300000,50),(197400000,59),(197600000,143),(197700000,42),(197800000,109),(197900000,73),
  (197950000,70),(197970000,113),(197980000,73),(197990000,70),(197996000,111),(197997000,41),(197998000,70),
  (197999000,59),(197999600,102),(198000000,551),(198500000,33),(198800000,70),(198900000,42),(199000000,106),
  (199200000,51),(199400000,83),(199500000,104),(199600000,115),(199700000,51),(199760000,76),(199780000,83),
  (199800000,417)] 199800000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows50 : PLift (rowsR 1 199800000 [
  (199880000,79),(199900000,104),(199920000,41),(199950000,83),(199960000,71),(199980000,294),(199990000,122),
  (199995000,79),(199998000,266),(199999000,79),(199999600,114),(199999800,119),(200000000,515),(203000000,36),
  (205400000,46),(207000000,57),(209000000,54),(210000000,51),(215100000,37),(216200000,37),(219000000,40),
  (220100000,37),(222300000,45),(224000000,67),(225000000,34),(226800000,39),(227800000,66),(228000000,65),
  (229600000,54),(230000000,42),(231000000,50),(232200000,50),(233500000,59),(233800000,50),(234000000,119),
  (235200000,65),(236000000,50),(236800000,52),(237000000,49),(237600000,43),(238000000,50),(238500000,44),
  (238800000,68),(239000000,43),(239200000,45),(239400000,66),(239600000,68),(239700000,53),(239800000,52),
  (239870000,53),(239900000,88),(239940000,114),(239960000,63),(239980000,95),(239990000,92),(239995000,95),
  (239997000,82),(239999000,114),(239999400,66),(240000000,532),(243300000,30),(245100000,38),(247500000,52),
  (248400000,50),(249000000,46),(249600000,43),(250000000,58),(252200000,52),(254400000,37),(255200000,43),
  (256600000,54),(257600000,111),(258000000,73),(258800000,56),(259200000,99),(259800000,74),(260000000,99),
  (262200000,54),(263500000,59),(263900000,71),(264000000,71),(265500000,68),(266000000,60),(266800000,78),
  (267000000,65),(267800000,56),(268000000,95),(268600000,57),(268800000,70),(269000000,56),(269400000,79)] 269400000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows51 : PLift (rowsR 1 269400000 [
  (269600000,70),(269700000,69),(269800000,49),(269900000,103),(269950000,72),(269970000,81),(269990000,112),
  (270000000,475),(272100000,46),(273800000,43),(275000000,83),(275800000,70),(276000000,72),(277300000,72),
  (277800000,57),(278000000,77),(278500000,59),(278800000,116),(279000000,177),(279400000,60),(279600000,96),
  (279800000,111),(279860000,48),(279900000,84),(279960000,107),(279980000,75),(279990000,115),(279995000,54),
  (280000000,486),(282900000,40),(284400000,63),(285000000,81),(286400000,75),(287000000,81),(287500000,59),
  (287700000,58),(287900000,99),(287980000,127),(288000000,331),(289100000,124),(289800000,120),
  (290000000,147),(292000000,59),(292900000,45),(293700000,104),(293900000,52),(294000000,157),(295000000,105),
  (295700000,67),(295900000,89),(296000000,67),(296700000,122),(296900000,63),(296980000,80),(297000000,157),
  (297700000,55),(298000000,114),(298500000,69),(298700000,60),(298770000,62),(298800000,124),(298900000,60),
  (299000000,180),(299200000,46),(299400000,106),(299500000,45),(299600000,73),(299700000,124),(299800000,172),
  (299850000,58),(299880000,124),(299900000,103),(299940000,115),(299960000,111),(299970000,107),
  (299980000,103)] 299980000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows52 : PLift (rowsR 1 299980000 [
  (299988000,153),(299990000,85),(299994000,85),(299996000,81),(299997000,83),(299998000,88),(299998800,119),
  (299999000,83),(299999500,111),(299999700,124),(299999800,83),(299999880,107),(299999900,85),(299999950,115),
  (299999970,111),(299999980,85),(299999986,61),(299999990,76),(299999996,119),(300000000,103),(306000000,41),
  (308000000,21),(312000000,59),(315000000,49),(316800000,50),(318200000,48),(319000000,48),(319600000,60),
  (320000000,84),(324000000,42),(326800000,27),(329100000,59),(330000000,52),(333700000,52),(335000000,76),
  (336000000,134),(338300000,80),(339300000,70),(339700000,61),(340000000,138),(342200000,40),(344200000,59),
  (345600000,50),(347000000,78),(347600000,75),(347900000,66),(348000000,72),(349000000,74),(349500000,52),
  (349800000,72),(350000000,144),(352000000,61),(354000000,49),(355500000,53),(356000000,64),(357000000,63),
  (357600000,51),(358000000,79),(358600000,73),(358800000,77),(359000000,56),(359400000,97),(359600000,83),
  (359800000,164),(359880000,94),(359900000,52),(359940000,66),(359960000,64),(359980000,99),(359990000,99),
  (359996000,109),(359999000,165),(359999600,94),(359999900,157),(359999970,133),(360000000,235),
  (365800000,46),(368000000,83),(369000000,55),(369600000,41),(370000000,67),(372600000,41),(374300000,64),
  (375200000,69),(376000000,101),(377000000,80),(377600000,56),(377900000,82),(377910000,13)] 377910000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows53 : PLift (rowsR 1 377910000 [
  (378000000,160),(378400000,15),(379000000,78),(379600000,82),(379900000,153),(379970000,67),(380000000,242),
  (382800000,43),(384000000,106),(385000000,49),(386400000,80),(387000000,101),(387700000,88),(388000000,166),
  (388600000,53),(388800000,74),(389000000,84),(389400000,58),(389600000,74),(389800000,148),(389880000,84),
  (389900000,81),(389970000,114),(389990000,173),(389997000,99),(390000000,534),(391000000,20),(392000000,71),
  (393800000,59),(394200000,69),(394800000,106),(395000000,59),(395600000,89),(395900000,119),(395990000,178),
  (396000000,269),(397000000,88),(397600000,88),(397900000,142),(398000000,171),(398400000,57),(398700000,86),
  (398800000,142),(398900000,142),(398960000,81),(398990000,149),(399000000,474),(399300000,58),
  (399500000,117),(399600000,146),(399700000,59),(399760000,57),(399800000,153),(399880000,170),
  (399900000,167),(399950000,117),(399960000,88),(399980000,211),(399988000,102),(399990000,121),
  (399996000,155),(399998000,137),(399999000,168),(399999600,137),(399999800,114),(399999900,156)] 399999900 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows54 : PLift (rowsR 1 399999900 [
  (399999970,160),(399999990,224),(399999996,102),(400000000,105),(408000000,49),(414000000,75),(418000000,67),
  (420000000,85),(427000000,30),(430000000,59),(432100000,22),(435500000,45),(438100000,67),(439600000,89),
  (440000000,81),(442400000,23),(445000000,59),(447200000,78),(448000000,79),(448800000,56),(449900000,160),
  (450000000,136),(455000000,52),(456000000,54),(459000000,97),(460000000,124),(462400000,24),(465500000,75),
  (467000000,83),(467700000,69),(468000000,129),(469200000,86),(470000000,138),(473000000,100),(474000000,96),
  (475200000,105),(476000000,108),(477000000,99),(477600000,54),(478000000,91),(478500000,62),(478800000,99),
  (479000000,82),(479400000,84),(479600000,92),(479700000,77),(479800000,111),(479880000,114),(479900000,78),
  (479950000,88),(479980000,181),(479990000,181),(479997000,145),(479999000,186),(479999700,129),
  (479999900,179),(479999990,287),(480000000,145),(484000000,54),(486000000,74),(487500000,77),(488000000,90),
  (488800000,108),(489000000,108),(489600000,106),(489900000,182),(489970000,74),(490000000,208),
  (492800000,35),(494000000,83),(495000000,83),(496800000,85),(497700000,130),(498000000,193),(498800000,101),
  (499000000,142)] 499000000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows55 : PLift (rowsR 1 499000000 [
  (499500000,79),(499800000,187),(499900000,104),(499980000,131),(500000000,284),(506000000,31),(510000000,31),
  (514800000,54),(518000000,92),(520000000,69),(525100000,64),(528000000,83),(530000000,35),(532000000,57),
  (534300000,62),(536000000,78),(537300000,97),(538000000,109),(538800000,105),(539000000,68),(539600000,96),
  (539900000,138),(539980000,112),(540000000,194),(544500000,24),(546300000,44),(549000000,107),(550000000,98),
  (552000000,56),(555000000,104),(556800000,97),(557700000,121),(558000000,150),(558600000,37),(559000000,71),
  (559500000,73),(559800000,147),(559900000,86),(559980000,169),(560000000,314),(564400000,29),(567000000,99),
  (568100000,68),(569000000,99),(569400000,29),(569800000,107),(570000000,210),(574200000,77),(575800000,88),
  (576000000,130),(577600000,80),(578200000,105),(579000000,111),(579600000,76),(579800000,80),(580000000,245),
  (583200000,38),(585000000,112),(586800000,102),(587000000,50),(587600000,78),(587900000,150),(587950000,39),
  (588000000,252),(589100000,128),(589800000,163),(590000000,199),(592000000,88),(592800000,32),(593700000,89),
  (594000000,199),(595500000,129),(596000000,135)] 596000000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows56 : PLift (rowsR 1 596000000 [
  (596800000,108),(597000000,129),(597600000,127),(597800000,104),(597900000,81),(598000000,251),
  (598500000,72),(598800000,171),(599000000,216),(599200000,39),(599400000,101),(599600000,200),(599650000,23),
  (599700000,136),(599760000,84),(599800000,176),(599850000,64),(599880000,133),(599900000,157),
  (599940000,105),(599960000,109),(599970000,113),(599976000,68),(599980000,142),(599988000,162),
  (599990000,111),(599994000,90),(599997000,229),(599998000,217),(599998800,133),(599999000,107),
  (599999600,187),(599999700,103),(599999800,207),(599999880,130),(599999900,111),(599999940,84),
  (599999970,184),(599999980,174),(599999986,70),(599999990,113),(599999995,92),(600000000,166),(613200000,21),
  (621000000,64),(624500000,27),(627900000,27),(630000000,80),(636200000,33),(638100000,37),(640000000,82),
  (646000000,23),(648000000,29),(650000000,43),(656600000,46),(658000000,87),(659600000,90),(660000000,99),
  (665000000,31),(667500000,51),(669600000,136),(670000000,77),(672600000,24),(675000000,48),(676900000,99),
  (678000000,161),(678600000,37),(679000000,119),(679500000,35),(679900000,174),(680000000,239),(684400000,69)] 684400000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows57 : PLift (rowsR 1 684400000 [
  (686200000,91),(687600000,92),(688000000,90),(688500000,19),(689000000,111),(689500000,28),(689900000,156),
  (689940000,19),(690000000,197),(693000000,59),(694200000,36),(695700000,112),(696000000,126),(697000000,91),
  (697500000,36),(698000000,192),(698600000,85),(698900000,118),(699000000,162),(699300000,38),(699600000,93),
  (699800000,237),(699860000,49),(699900000,122),(699930000,24),(699980000,197),(699986000,43),(699990000,107),
  (699993000,24),(699999000,270),(699999900,260),(699999990,234),(699999994,33),(700000000,89),(708000000,30),
  (712200000,27),(715500000,39),(718100000,98),(719100000,51),(719800000,110),(720000000,218),(730000000,31),
  (735000000,28),(738300000,111),(740000000,117),(744800000,29),(747500000,98),(748000000,49),(748900000,28),
  (750000000,170),(752500000,20),(754800000,44),(756000000,104),(758000000,120),(759000000,105),(759600000,47),
  (760000000,255),(765400000,33),(767200000,91),(768000000,119),(769700000,130),(770000000,135),(773600000,51),
  (774000000,59),(775200000,66),(776000000,115),(777000000,115),(777600000,57),(778000000,131),(778500000,25),
  (778800000,99),(779000000,114),(779400000,82),(779600000,103),(779700000,93),(779760000,45),(779800000,114),
  (779900000,177)] 779900000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows58 : PLift (rowsR 1 779900000 [
  (779960000,134),(779980000,205),(779990000,144),(779997000,159),(779999000,238),(779999900,362),
  (779999990,285),(780000000,173),(784400000,60),(787500000,106),(788000000,123),(788700000,41),
  (789000000,133),(789600000,90),(789900000,141),(790000000,223),(792000000,101),(794000000,81),(795000000,90),
  (795600000,56),(796000000,165),(796700000,41),(797000000,142),(797400000,46),(797600000,103),(797800000,204),
  (797900000,139),(797940000,36),(797990000,312),(797999000,251),(797999900,214),(798000000,308),
  (798500000,38),(798800000,135),(798900000,117),(798960000,53),(799000000,210),(799200000,30),(799500000,96),
  (799600000,117),(799700000,105),(799760000,85),(799800000,337),(799850000,30),(799900000,240),(799920000,27),
  (799960000,145),(799980000,323),(799984000,22),(799990000,186),(799996000,170),(799998000,227),
  (799999000,210),(799999200,22),(799999800,291),(799999900,205)] 799999900 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows59 : PLift (rowsR 1 799999900 [
  (799999980,301),(799999985,44),(799999990,86),(799999993,42),(800000000,186),(812000000,21),(826000000,29),
  (830000000,30),(835000000,46),(837000000,55),(839900000,111),(840000000,95),(847000000,30),(850000000,49),
  (855700000,30),(858600000,99),(860000000,63),(864700000,34),(867500000,105),(868800000,135),(869000000,54),
  (869700000,90),(870000000,189),(874500000,36),(876000000,62),(877800000,112),(878000000,48),(878600000,31),
  (879000000,148),(879600000,54),(879900000,231),(879970000,65),(880000000,204),(884400000,55),(885800000,35),
  (887800000,143),(888000000,130),(889000000,164),(889500000,34),(889800000,105),(890000000,228),
  (892800000,67),(894000000,102),(895000000,73),(895700000,59),(896000000,122),(896700000,71),(897000000,218),
  (897600000,39),(898000000,187),(898500000,40),(898800000,142),(899000000,250),(899400000,102),
  (899600000,138),(899700000,157),(899760000,35),(899800000,152),(899850000,35),(899900000,306),
  (899950000,121),(899970000,214),(899980000,187),(899985000,34),(899990000,243),(899997000,276),
  (899998000,155),(899999000,267),(899999700,241)] 899999700 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows60 : PLift (rowsR 1 899999700 [
  (899999800,157),(899999900,257),(899999930,32),(899999980,330),(899999983,24),(899999990,118),(899999992,24),
  (900000000,195),(912800000,20),(920000000,24),(931000000,62),(936000000,58),(938700000,33),(940000000,62),
  (945200000,32),(948300000,111),(950000000,139),(954000000,63),(956000000,70),(957000000,50),(957600000,28),
  (958000000,53),(958800000,53),(959000000,36),(959500000,35),(959900000,218),(959930000,20),(960000000,347),
  (966600000,35),(968000000,50),(969500000,64),(970000000,78),(974000000,57),(975100000,36),(976100000,65),
  (977000000,54),(977600000,40),(978000000,222),(978700000,36),(979000000,165),(979500000,51),(979800000,217),
  (979900000,116),(979980000,181),(980000000,417),(985300000,72),(986700000,117),(987000000,51),(987800000,71),
  (988000000,126),(988500000,21),(989000000,154),(989600000,65),(989800000,145),(989900000,152),
  (989990000,333),(989998000,152),(990000000,523),(994000000,62),(995400000,101),(996000000,158),
  (997000000,114),(997600000,73),(997900000,178),(997960000,38),(998000000,188),(998500000,26),(998900000,217),
  (998920000,16)] 998920000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows61 : PLift (rowsR 1 998920000 [
  (999000000,287),(999500000,117),(999600000,144),(999800000,300),(999900000,212),(999960000,121),
  (999980000,178),(999990000,156),(999999000,392),(999999900,281),(999999990,265),(999999996,73),
  (1000000000,169)] 1000000000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows62 : PLift (rowsR 0 1000000000 [
  (1024000000,29),(1040000000,47),(1050000000,24),(1067000000,30),(1075000000,39),(1078000000,46),
  (1080000000,46),(1092000000,24),(1100000000,42),(1106000000,25),(1113000000,31),(1118000000,41),
  (1120000000,62),(1131000000,28),(1137000000,45),(1139000000,39),(1140000000,115),(1150000000,31),
  (1155000000,48),(1158000000,60),(1160000000,42),(1169000000,76),(1170000000,44),(1176000000,51),
  (1180000000,47),(1185000000,28),(1188000000,62),(1190000000,31),(1193000000,42),(1194000000,45),
  (1196000000,137),(1197000000,35),(1198000000,44),(1199000000,49),(1199600000,173),(1199700000,32),
  (1199800000,44),(1199900000,42),(1199940000,47),(1200000000,430),(1242000000,26),(1250000000,24),
  (1261000000,46),(1280000000,58),(1292000000,33),(1300000000,49),(1316000000,37),(1320000000,35),
  (1333000000,40),(1340000000,55),(1345000000,24),(1350000000,43),(1358000000,46),(1360000000,46),
  (1365000000,19),(1372000000,42),(1377000000,50),(1379000000,51),(1380000000,97),(1386000000,26),
  (1391000000,39),(1393000000,35),(1395000000,39),(1397000000,53),(1398000000,90),(1399000000,41),
  (1399700000,84),(1400000000,313),(1425000000,52),(1434000000,39),(1439000000,59),(1440000000,154),
  (1452000000,26),(1464000000,41),(1470000000,77),(1476000000,30),(1480000000,56),(1485000000,26),
  (1490000000,42),(1494000000,51),(1496000000,59),(1498000000,83),(1499000000,40),(1499500000,44),
  (1500000000,313),(1513000000,27),(1520000000,37),(1537000000,41),(1543000000,35),(1554000000,59),
  (1558000000,57),(1560000000,185),(1573000000,43),(1578000000,94),(1580000000,106),(1587000000,54),
  (1590000000,95),(1593000000,35),(1595000000,45),(1596000000,91),(1598000000,95),(1599000000,49),
  (1599600000,59)] 1599600000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows63 : PLift (rowsR 0 1599600000 [
  (1600000000,324),(1628000000,33),(1650000000,49),(1666000000,66),(1673000000,52),(1677000000,57),
  (1679000000,45),(1679700000,45),(1680000000,88),(1692000000,60),(1698000000,60),(1700000000,101),
  (1711000000,30),(1725000000,46),(1734000000,55),(1737000000,64),(1739000000,51),(1740000000,102),
  (1750000000,60),(1756000000,39),(1758000000,47),(1760000000,99),(1767000000,39),(1770000000,70),
  (1776000000,47),(1779000000,97),(1780000000,105),(1786000000,77),(1788000000,66),(1790000000,99),
  (1791000000,27),(1793000000,57),(1794000000,110),(1795000000,30),(1796000000,78),(1797000000,66),
  (1797600000,46),(1798000000,107),(1798800000,99),(1799000000,52),(1799400000,114),(1799600000,99),
  (1799700000,51),(1799800000,99),(1799900000,124),(1799940000,78),(1799960000,74),(1799970000,48),
  (1799980000,96),(1799990000,99),(1799994000,69),(1799996000,69),(1799997000,47),(1799998000,74),
  (1799999000,97),(1799999200,32),(1800000000,2153),(1836000000,33),(1850000000,49),(1862000000,34),
  (1870000000,38),(1876000000,35),(1880000000,78),(1888000000,57),(1890000000,59),(1898000000,86),
  (1900000000,115),(1914000000,32),(1920000000,54),(1937000000,56),(1940000000,55),(1947000000,44),
  (1950000000,102),(1956000000,51),(1959000000,85)] 1959000000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows64 : PLift (rowsR 0 1959000000 [
  (1960000000,137),(1970000000,82),(1974000000,56),(1976000000,61),(1978000000,125),(1979000000,43),
  (1979700000,104),(1979900000,104),(1980000000,436),(1988000000,55),(1990000000,79),(1994000000,113),
  (1995000000,52),(1996000000,58),(1997000000,35),(1997600000,45),(1998000000,262),(1999000000,118),
  (1999500000,103),(1999600000,45),(1999800000,127),(1999900000,68),(1999950000,52),(2000000000,543),
  (2040000000,32),(2070000000,35),(2081000000,17),(2100000000,40),(2160000000,37),(2200000000,39),
  (2223000000,27),(2244000000,43),(2268000000,59),(2280000000,67),(2300000000,53),(2310000000,32),
  (2322000000,35),(2338000000,49),(2340000000,49),(2350000000,29),(2360000000,41),(2370000000,52),
  (2380000000,74),(2388000000,66),(2392000000,113),(2395000000,66),(2397000000,72),(2399000000,136),
  (2399500000,72),(2399700000,63),(2399900000,68),(2400000000,425),(2450000000,37),(2479000000,36),
  (2492000000,56),(2500000000,55),(2538000000,55),(2560000000,69),(2576000000,52),(2581000000,50),
  (2592000000,89),(2600000000,99),(2627000000,41),(2640000000,109),(2660000000,120),(2670000000,95),
  (2680000000,72),(2688000000,74),(2690000000,40),(2695000000,61),(2697000000,59),(2699000000,74),
  (2699600000,58),(2700000000,402),(2730000000,53),(2750000000,47),(2760000000,72),(2774000000,44),
  (2780000000,63),(2786000000,48),(2788000000,42),(2790000000,73)] 2790000000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows65 : PLift (rowsR 0 2790000000 [
  (2796000000,116),(2798000000,58),(2799000000,77),(2799600000,58),(2799900000,99),(2800000000,314),
  (2842000000,45),(2850000000,49),(2864000000,42),(2873000000,65),(2879000000,115),(2879800000,61),
  (2880000000,110),(2891000000,48),(2898000000,55),(2900000000,64),(2926000000,44),(2938000000,66),
  (2940000000,77),(2950000000,46),(2958000000,60),(2960000000,53),(2967000000,51),(2970000000,123),
  (2976000000,38),(2980000000,63),(2986000000,56),(2988000000,114),(2990000000,124),(2994000000,124),
  (2996000000,85),(2997000000,66),(2998000000,78),(2998800000,119),(2999000000,61),(2999500000,107),
  (2999700000,111),(2999800000,62),(2999900000,169),(2999950000,78),(2999970000,83),(2999990000,204),
  (2999997000,169),(3000000000,895),(3066000000,18),(3120000000,45),(3150000000,24),(3182000000,61),
  (3192000000,43),(3200000000,57),(3268000000,48),(3300000000,74),(3330000000,23),(3351000000,45),
  (3360000000,47),(3384000000,49),(3397000000,62),(3400000000,64),(3422000000,20),(3450000000,60),
  (3474000000,75),(3480000000,119),(3492000000,55),(3498000000,61),(3500000000,72),(3512000000,14),
  (3540000000,57),(3561000000,64),(3575000000,54),(3580000000,61),(3588000000,96),(3591000000,54),
  (3596000000,94),(3598000000,74),(3599000000,81),(3599600000,78),(3599800000,62),(3600000000,522)] 3600000000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows66 : PLift (rowsR 0 3600000000 [
  (3640000000,12),(3686000000,56),(3700000000,80),(3726000000,14),(3750000000,70),(3762000000,64),
  (3777000000,82),(3780000000,96),(3792000000,77),(3798000000,79),(3800000000,158),(3828000000,20),
  (3840000000,51),(3854000000,42),(3870000000,89),(3876000000,45),(3880000000,82),(3888000000,69),
  (3890000000,57),(3895000000,57),(3898000000,108),(3899000000,95),(3899900000,149),(3900000000,265),
  (3920000000,52),(3942000000,63),(3950000000,101),(3956000000,52),(3959000000,67),(3960000000,167),
  (3975000000,90),(3978000000,75),(3980000000,104),(3985000000,51),(3988000000,90),(3989000000,71),
  (3989700000,67),(3990000000,212),(3995000000,121),(3996000000,72),(3998000000,148),(3998800000,85),
  (3999000000,88),(3999600000,129),(3999800000,102),(3999900000,117),(3999960000,88),(3999990000,158),
  (3999999000,251),(4000000000,528),(4109000000,21),(4160000000,46),(4200000000,65),(4300000000,55),
  (4328000000,14),(4380000000,59),(4400000000,74),(4440000000,46),(4470000000,60),(4488000000,99),
  (4500000000,121),(4560000000,53),(4599000000,67),(4600000000,32),(4650000000,70),(4676000000,74),
  (4680000000,64),(4690000000,48),(4700000000,71),(4725000000,18),(4740000000,58),(4752000000,53),
  (4760000000,55),(4774000000,71),(4780000000,75),(4785000000,29),(4788000000,56),(4790000000,55),
  (4795000000,74),(4797000000,72),(4798000000,65),(4799000000,126)] 4799000000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows67 : PLift (rowsR 0 4799000000 [
  (4799600000,82),(4799900000,173),(4799990000,171),(4800000000,403),(4843000000,22),(4865000000,52),
  (4884000000,85),(4890000000,108),(4897000000,75),(4900000000,205),(4933000000,18),(4950000000,88),
  (4972000000,76),(4980000000,134),(4986000000,21),(4990000000,87),(4995000000,56),(4998000000,87),
  (5000000000,224),(5100000000,31),(5162000000,30),(5200000000,62),(5250000000,19),(5280000000,35),
  (5320000000,81),(5347000000,29),(5370000000,99),(5380000000,68),(5390000000,94),(5397000000,70),
  (5400000000,154),(5475000000,62),(5500000000,85),(5527000000,24),(5550000000,39),(5576000000,97),
  (5580000000,83),(5592000000,105),(5598000000,99),(5600000000,232),(5658000000,22),(5681000000,87),
  (5696000000,101),(5700000000,129),(5746000000,31),(5760000000,84),(5780000000,86),(5790000000,68),
  (5796000000,38),(5800000000,131),(5841000000,34),(5859000000,62),(5876000000,104),(5880000000,180),
  (5896000000,122),(5900000000,128),(5920000000,36),(5934000000,39),(5940000000,102),(5957000000,78),
  (5964000000,116),(5970000000,106),(5976000000,67),(5978000000,67),(5980000000,153),(5985000000,35),
  (5988000000,88),(5990000000,103),(5994000000,90),(5996000000,92),(5997000000,96),(5997600000,60),
  (5998000000,98),(5998800000,130),(5999000000,90),(5999500000,89),(5999700000,130),(5999800000,130)] 5999800000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows68 : PLift (rowsR 0 5999800000 [
  (5999900000,200),(5999940000,64),(5999980000,242),(5999990000,162),(5999995000,74),(6000000000,2084),
  (6161000000,17),(6255000000,26),(6300000000,41),(6383000000,26),(6400000000,22),(6480000000,23),
  (6513000000,26),(6588000000,70),(6600000000,74),(6675000000,50),(6700000000,98),(6725000000,17),
  (6768000000,83),(6786000000,101),(6795000000,121),(6800000000,158),(6846000000,24),(6868000000,42),
  (6888000000,116),(6898000000,102),(6900000000,125),(6930000000,20),(6958000000,74),(6960000000,43),
  (6975000000,88),(6980000000,90),(6986000000,36),(6990000000,120),(6994000000,27),(6998000000,179),
  (6999000000,122),(6999900000,243),(6999950000,27),(7000000000,300),(7130000000,28),(7172000000,29),
  (7193000000,55),(7200000000,116),(7310000000,18),(7379000000,29),(7400000000,52),(7458000000,21),
  (7480000000,57),(7500000000,91),(7544000000,22),(7568000000,50),(7590000000,97),(7600000000,116),
  (7668000000,31),(7682000000,91),(7700000000,106),(7744000000,51),(7760000000,94),(7774000000,93),
  (7780000000,99),(7787000000,28),(7790000000,96),(7796000000,106),(7798000000,173),(7799000000,99),
  (7799700000,113)] 7799700000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows69 : PLift (rowsR 0 7799700000 [
  (7799900000,144),(7799960000,58),(7800000000,456),(7850000000,34),(7880000000,103),(7890000000,99),
  (7896000000,30),(7900000000,151),(7923000000,29),(7954000000,124),(7960000000,107),(7970000000,104),
  (7976000000,89),(7979000000,177),(7979400000,22),(7980000000,339),(7987000000,57),(7990000000,237),
  (7993000000,24),(7996000000,111),(7997000000,47),(7997600000,33),(7998000000,148),(7999000000,181),
  (7999400000,36),(7999800000,229),(7999900000,137),(7999980000,225),(8000000000,1094),(8190000000,22),
  (8333000000,33),(8382000000,38),(8400000000,59),(8510000000,56),(8580000000,64),(8602000000,30),
  (8645000000,19),(8685000000,98),(8694000000,66),(8700000000,111),(8750000000,30),(8778000000,51),
  (8790000000,137),(8797000000,35),(8800000000,204),(8851000000,38),(8880000000,132),(8890000000,55),
  (8897000000,35),(8900000000,128),(8932000000,30),(8947000000,49),(8957000000,49),(8960000000,52),
  (8965000000,19),(8970000000,109),(8980000000,154),(8988000000,132),(8990000000,121),(8995000000,71),
  (8997000000,134),(8998000000,115),(8998500000,23),(8999000000,140),(8999700000,191),(8999900000,303)] 8999900000 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows70 : PLift (rowsR 0 8999900000 [
  (8999980000,236),(9000000000,1507),(9127000000,15),(9250000000,20),(9360000000,35),(9400000000,36),
  (9455000000,20),(9480000000,27),(9500000000,36),(9555000000,35),(9574000000,56),(9581000000,41),
  (9590000000,39),(9597000000,38),(9600000000,199),(9680000000,53),(9700000000,60),(9753000000,40),
  (9779000000,132),(9780000000,44),(9790000000,116),(9796000000,37),(9798000000,75),(9800000000,328),
  (9864000000,71),(9878000000,70),(9880000000,51),(9890000000,83),(9898000000,115),(9900000000,369),
  (9954000000,62),(9960000000,62),(9970000000,38),(9976000000,32),(9980000000,175),(9988000000,72),
  (9990000000,169),(9996000000,128),(9998000000,136),(9999000000,114),(9999700000,103),(10000000000,537)] 10000000000 = true) :=
  ⟨by decide +kernel⟩

theorem divisor_rows : Good true 1000000 1000000000 :=
  (rowsR_sound true rfl _ _ _ rows0.down).append <|
  (rowsR_sound true rfl _ _ _ rows1.down).append <|
  (rowsR_sound true rfl _ _ _ rows2.down).append <|
  (rowsR_sound true rfl _ _ _ rows3.down).append <|
  (rowsR_sound true rfl _ _ _ rows4.down).append <|
  (rowsR_sound true rfl _ _ _ rows5.down).append <|
  (rowsR_sound true rfl _ _ _ rows6.down).append <|
  (rowsR_sound true rfl _ _ _ rows7.down).append <|
  (rowsR_sound true rfl _ _ _ rows8.down).append <|
  (rowsR_sound true rfl _ _ _ rows9.down).append <|
  (rowsR_sound true rfl _ _ _ rows10.down).append <|
  (rowsR_sound true rfl _ _ _ rows11.down).append <|
  (rowsR_sound true rfl _ _ _ rows12.down).append <|
  (rowsR_sound true rfl _ _ _ rows13.down).append <|
  (rowsR_sound true rfl _ _ _ rows14.down).append <|
  (rowsR_sound true rfl _ _ _ rows15.down).append <|
  (rowsR_sound true rfl _ _ _ rows16.down).append <|
  (rowsR_sound true rfl _ _ _ rows17.down).append <|
  (rowsR_sound true rfl _ _ _ rows18.down).append <|
  (rowsR_sound true rfl _ _ _ rows19.down).append <|
  (rowsR_sound true rfl _ _ _ rows20.down).append <|
  (rowsR_sound true rfl _ _ _ rows21.down).append <|
  (rowsR_sound true rfl _ _ _ rows22.down).append <|
  (rowsR_sound true rfl _ _ _ rows23.down).append <|
  (rowsR_sound true rfl _ _ _ rows24.down).append <|
  (rowsR_sound true rfl _ _ _ rows25.down).append <|
  (rowsR_sound true rfl _ _ _ rows26.down).append <|
  (rowsR_sound true rfl _ _ _ rows27.down).append <|
  (rowsR_sound true rfl _ _ _ rows28.down).append <|
  (rowsR_sound true rfl _ _ _ rows29.down).append <|
  (rowsR_sound true rfl _ _ _ rows30.down).append <|
  (rowsR_sound true rfl _ _ _ rows31.down).append <|
  (rowsR_sound true rfl _ _ _ rows32.down).append <|
  (rowsR_sound true rfl _ _ _ rows33.down).append <|
  (rowsR_sound true rfl _ _ _ rows34.down).append <|
  (rowsR_sound true rfl _ _ _ rows35.down).append <|
  (rowsR_sound true rfl _ _ _ rows36.down).append <|
  (rowsR_sound true rfl _ _ _ rows37.down).append <|
  (rowsR_sound true rfl _ _ _ rows38.down).append <|
  (rowsR_sound true rfl _ _ _ rows39.down).append <|
  (rowsR_sound true rfl _ _ _ rows40.down).append <|
  (rowsR_sound true rfl _ _ _ rows41.down).append <|
  (rowsR_sound true rfl _ _ _ rows42.down).append <|
  (rowsR_sound true rfl _ _ _ rows43.down).append <|
  (rowsR_sound true rfl _ _ _ rows44.down).append <|
  (rowsR_sound true rfl _ _ _ rows45.down).append <|
  (rowsR_sound true rfl _ _ _ rows46.down).append <|
  (rowsR_sound true rfl _ _ _ rows47.down).append <|
  (rowsR_sound true rfl _ _ _ rows48.down).append <|
  (rowsR_sound true rfl _ _ _ rows49.down).append <|
  (rowsR_sound true rfl _ _ _ rows50.down).append <|
  (rowsR_sound true rfl _ _ _ rows51.down).append <|
  (rowsR_sound true rfl _ _ _ rows52.down).append <|
  (rowsR_sound true rfl _ _ _ rows53.down).append <|
  (rowsR_sound true rfl _ _ _ rows54.down).append <|
  (rowsR_sound true rfl _ _ _ rows55.down).append <|
  (rowsR_sound true rfl _ _ _ rows56.down).append <|
  (rowsR_sound true rfl _ _ _ rows57.down).append <|
  (rowsR_sound true rfl _ _ _ rows58.down).append <|
  (rowsR_sound true rfl _ _ _ rows59.down).append <|
  (rowsR_sound true rfl _ _ _ rows60.down).append <|
  rowsR_sound true rfl _ _ _ rows61.down

theorem quotient_rows : Good false 1000000000 10000000000 :=
  (rowsR_sound false rfl _ _ _ rows62.down).append <|
  (rowsR_sound false rfl _ _ _ rows63.down).append <|
  (rowsR_sound false rfl _ _ _ rows64.down).append <|
  (rowsR_sound false rfl _ _ _ rows65.down).append <|
  (rowsR_sound false rfl _ _ _ rows66.down).append <|
  (rowsR_sound false rfl _ _ _ rows67.down).append <|
  (rowsR_sound false rfl _ _ _ rows68.down).append <|
  (rowsR_sound false rfl _ _ _ rows69.down).append <|
  rowsR_sound false rfl _ _ _ rows70.down

theorem all_from_million (n : ℕ) (hn : 1000000 ≤ n) : mass n.divisors < n := by
  by_cases h : n < 1000000000
  · exact divisor_rows n hn h
  · exact (divisorSum_le n).trans_lt (all_large_of_decade
      (fun m lo hi => quotient_rows m (by omega) (by omega)) n (by omega))

end A397257

theorem result : OMA.R_oeis_a093811_R2_H1_R1.H2 := by
  intro n hn _
  exact A397257.all_from_million n hn

end Compose093811Child2

theorem OMA.solution : OMA.R_oeis_a093811_R1.H1 :=
  OMA.R_oeis_a093811_R2_H1_R1.main Compose093811Child1.result Compose093811Child2.result

