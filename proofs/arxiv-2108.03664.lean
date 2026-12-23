-- Credit: @0xfuturistic
import OMAStatements.S_arxiv_2108_03664

/-!
Two blocks determine the Trott base.

Read Trott.disjoint_lt first. For two inputs sharing the same entries,
Trott.shared_shape forces the second entry to fit in one digit. For one
common input, Trott.length_strict would require at least two.

The key is corrected spacing. Pade.gap27 and Pade.large27 handle k ≥ 27.
For smaller k, Close.complete checks all residue classes in the kernel.
No external tables, preselected primes or exponent cutoff are needed.
-/

/-!
Convert the exact list predicate into the two real intervals used below.
Only lengths one and two of the sequence of partial quotients are tested.
-/
noncomputable section
namespace Trott
open OMA.S_arxiv_2108_03664

variable {b n : ℕ} {x : ℝ}

def agrees (b : ℕ) (x : ℝ) (n : ℕ) : Prop :=
  let digits := concatenatedPrefix b x n
  digits = List.ofFn (fun j : Fin digits.length => positionalDigit b x j.val)

def Two (b : ℕ) (x : ℝ) : Prop :=
  2 ≤ b ∧ 0 < x ∧ x < 1 ∧ Irrational x ∧ agrees b x 1 ∧ agrees b x 2

theorem two_of_trott (h : IsTrott b x) : Two b x :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2 1,h.2.2.2.2 2⟩

def word (b : ℕ) (x : ℝ) (n : ℕ) :=
  List.ofFn (fun i : Fin n => positionalDigit b x i.val)

theorem word_more (b : ℕ) (x : ℝ) (n : ℕ) :
    word b x (n+1) = word b x n ++ [positionalDigit b x n] := by
  unfold word
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

theorem floor_mono_digits (b : ℕ) (x : ℝ) (n : ℕ) :
    (b : ℤ)*⌊x*(b:ℝ)^n⌋ ≤ ⌊x*(b:ℝ)^(n+1)⌋ := by
  rw [Int.le_floor,Int.cast_mul,Int.cast_natCast,pow_succ,mul_comm (b:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Int.floor_le _) (Nat.cast_nonneg _)

theorem read (b : ℕ) (hx : 0 < x) (h1 : x < 1) (n : ℕ) :
    ((Nat.ofDigits b (word b x n).reverse : ℕ) : ℤ) = ⌊x*(b:ℝ)^n⌋ := by
  induction n with
  | zero =>
    simp [word,Int.floor_eq_zero_iff.mpr (show x ∈ Set.Ico (0:ℝ) 1 from ⟨hx.le,h1⟩)]
  | succ n ih =>
    rw [word_more,List.reverse_append,List.reverse_singleton,List.singleton_append,
      Nat.ofDigits_cons,Nat.cast_add,Nat.cast_mul,ih,positionalDigit,
      Int.toNat_of_nonneg (sub_nonneg.mpr (floor_mono_digits b x n))]
    ring

theorem value (hx : 0 < x) (h1 : x < 1) (h : agrees b x n) :
    ((Nat.ofDigits b (concatenatedPrefix b x n).reverse : ℕ) : ℤ) =
      ⌊x*(b:ℝ)^(concatenatedPrefix b x n).length⌋ := by
  rw [← read b hx h1]
  have e : word b x (concatenatedPrefix b x n).length = concatenatedPrefix b x n := h.symm
  rw [e]

def first (x : ℝ) := continuedDigit x 0
def second (x : ℝ) := continuedDigit x 1
def len (b : ℕ) (x : ℝ) := (Nat.digits b (second x)).length

theorem first_list (b : ℕ) (x : ℝ) :
    concatenatedPrefix b x 1 = (Nat.digits b (first x)).reverse := by
  simp [concatenatedPrefix,first,List.ofFn_succ]

theorem second_list (b : ℕ) (x : ℝ) :
    concatenatedPrefix b x 2 =
      (Nat.digits b (first x)).reverse ++ (Nat.digits b (second x)).reverse := by
  simp [concatenatedPrefix,first,second,List.ofFn_succ]

theorem first_floor (h : Two b x) :
    (first x : ℤ) = ⌊x*(b:ℝ)^(Nat.digits b (first x)).length⌋ := by
  have he := value h.2.1 h.2.2.1 h.2.2.2.2.1
  rwa [first_list,List.reverse_reverse,Nat.ofDigits_digits,List.length_reverse] at he

theorem second_floor (h : Two b x) (hk : 0 < first x) (hb : first x < b) :
    ((second x + b^len b x * first x : ℕ) : ℤ) = ⌊x*(b:ℝ)^(len b x+1)⌋ := by
  have he := value h.2.1 h.2.2.1 h.2.2.2.2.2
  rw [second_list,List.reverse_append,List.reverse_reverse,List.reverse_reverse,
    Nat.ofDigits_append,Nat.ofDigits_digits,Nat.ofDigits_digits,List.length_append,
    List.length_reverse,List.length_reverse,Nat.digits_of_lt b (first x) hk.ne' hb,
    Nat.add_comm (List.length _)] at he
  exact he

end Trott
end

/-!
The first two continued-fraction intervals. All endpoints are strict
because the source is irrational.
-/
noncomputable section
namespace Trott
open OMA.S_arxiv_2108_03664

variable {b c k a L : ℕ} {x : ℝ}

structure CF (x : ℝ) (k a : ℕ) : Prop where
  pos : 0 < x
  one : x < 1
  kp : 0 < k
  ap : 0 < a
  lo : k*x < 1
  hi : 1 < (k+1:ℝ)*x
  inner : (a:ℝ) < x*(k*(a:ℝ)+1)
  outer : x*(k*((a:ℝ)+1)+1) < (a:ℝ)+1

theorem floor_interval {y : ℝ} (hy : 1 < y) (hi : Irrational y) :
    let i := ⌊y⌋.toNat
    0 < i ∧ (i:ℝ) < y ∧ y < (i:ℝ)+1 := by
  have hp : (1:ℤ) ≤ ⌊y⌋ := Int.le_floor.mpr (by simpa using hy.le)
  have he : (⌊y⌋.toNat:ℝ) = (⌊y⌋:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ ⌊y⌋ by omega)
  dsimp only
  rw [he]
  exact ⟨by omega, lt_of_le_of_ne (Int.floor_le _) (hi.ne_int _).symm,Int.lt_floor_add_one _⟩

theorem Two.cf (h : Two b x) : CF x (first x) (second x) := by
  have hx := h.2.1
  have h1 := h.2.2.1
  have hi := h.2.2.2.1
  have hz : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.le,h1⟩
  have e : completeQuotientStep x = x⁻¹ := by simp [completeQuotientStep,hz]
  have fk : first x = ⌊x⁻¹⌋.toNat := by simp [first,continuedDigit,e]
  have k1 : (first x : ℝ) = (⌊x⁻¹⌋:ℝ) := by
    rw [fk]
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity : 0 ≤ x⁻¹))
  have fa : second x = ⌊(x⁻¹ - (first x:ℝ))⁻¹⌋.toNat := by
    change ⌊completeQuotientStep (completeQuotientStep x)⌋.toNat = _
    rw [e,k1]
    rfl
  have hk : 0 < first x ∧ (first x:ℝ) < x⁻¹ ∧ x⁻¹ < (first x:ℝ)+1 := by
    rw [fk]
    exact floor_interval ((one_lt_inv₀ hx).mpr h1) hi.inv
  have hp := sub_pos.mpr hk.2.1
  have ha : 0 < second x ∧ (second x:ℝ) < (x⁻¹ - (first x:ℝ))⁻¹ ∧
      (x⁻¹ - (first x:ℝ))⁻¹ < (second x:ℝ)+1 := by
    rw [fa]
    exact floor_interval ((one_lt_inv₀ hp).mpr (by linarith [hk.2.2]))
      (hi.inv.sub_natCast _).inv
  refine ⟨hx,h1,hk.1,ha.1,?_,(inv_lt_iff_one_lt_mul₀ hx).mp hk.2.2,?_,?_⟩
  · have hh := mul_lt_mul_of_pos_right hk.2.1 hx
    rwa [inv_mul_cancel₀ hx.ne'] at hh
  · have hh := mul_lt_mul_of_pos_right ha.2.1 hp
    rw [inv_mul_cancel₀ hp.ne'] at hh
    have hu := mul_lt_mul_of_pos_right hh hx
    rw [mul_assoc,sub_mul,inv_mul_cancel₀ hx.ne'] at hu
    linarith only [hu]
  · have hh := (inv_lt_iff_one_lt_mul₀ hp).mp ha.2.2
    have hu := mul_lt_mul_of_pos_right hh hx
    rw [mul_assoc,sub_mul,inv_mul_cancel₀ hx.ne'] at hu
    linarith only [hu]

end Trott
end

/-!
Both positional digits and their integer length constraints, including
the reduction to one initial digit.
-/
noncomputable section
namespace Trott
open OMA.S_arxiv_2108_03664

variable {b c k a L m r s : ℕ} {x : ℝ}

theorem extract {y : ℝ} {a : ℕ} (h : (a:ℤ) = ⌊y⌋) : (a:ℝ) ≤ y ∧ y < (a:ℝ)+1 := by
  simpa only [Int.cast_natCast] using Int.floor_eq_iff.mp h.symm

theorem limit_first (h : Two b x) : first x < b := by
  let k := first x
  let p := (Nat.digits b k).length
  have hk : 0 < k := h.cf.kp
  have hu : b^p ≤ b*k := Nat.base_pow_length_digits_le b k h.1 hk.ne'
  have hl : (k:ℝ) ≤ x*(b:ℝ)^p := (extract (first_floor h)).1
  have hv : (k:ℝ)*k < (b:ℝ)^p := calc
    _ ≤ k * (x*(b:ℝ)^p) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ < (b:ℝ)^p := by
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left (by have := h.1; positivity) h.cf.lo
  have hs : k*k < b^p := by exact_mod_cast hv
  exact Nat.lt_of_mul_lt_mul_right (hs.trans_le hu)

structure Window (b k a L : ℕ) (x : ℝ) : Prop where
  base : 2 ≤ b
  cf : CF x k a
  start : (k:ℝ) ≤ x*b
  stop : x*b < (k:ℝ)+1
  low : (a:ℝ)+(b:ℝ)^L*k ≤ x*(b:ℝ)^(L+1)
  high : x*(b:ℝ)^(L+1) < (a:ℝ)+(b:ℝ)^L*k+1
  size : L = (Nat.digits b a).length

theorem Two.window (h : Two b x) : Window b (first x) (second x) (len b x) x := by
  have hkb := limit_first h
  have hi := extract (first_floor h)
  rw [Nat.digits_of_lt _ _ h.cf.kp.ne' hkb,List.length_singleton,pow_one] at hi
  have he := extract (second_floor h h.cf.kp hkb)
  push_cast at he
  exact ⟨h.1,h.cf,hi.1,hi.2,he.1,he.2,rfl⟩

namespace Window
variable (h : Window b k a L x)
include h

theorem base_pos : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) h.base

theorem sq_lt : k^2 < b := by
  have hu := mul_lt_of_lt_one_left (Nat.cast_pos.mpr h.base_pos : (0:ℝ)<b) h.cf.lo
  have hl := mul_le_mul_of_nonneg_left h.start (Nat.cast_nonneg k)
  have he : (k:ℝ)^2 < b := by linarith only [hu,hl]
  exact_mod_cast he

theorem lt_sq : b < (k+1)^2 := by
  have hu := mul_lt_mul_of_pos_right h.cf.hi (Nat.cast_pos.mpr h.base_pos : (0:ℝ)<b)
  have hl := mul_lt_mul_of_pos_left h.stop (show 0 < (k:ℝ)+1 by positivity)
  have he : (b:ℝ) < ((k:ℝ)+1)^2 := by linarith only [hu,hl]
  exact_mod_cast he

theorem upper_power : a < b^L := by
  rw [h.size]
  exact Nat.lt_base_pow_length_digits h.base

theorem lower_power : b^L ≤ b*a := by
  rw [h.size]
  exact Nat.base_pow_length_digits_le b a h.base h.cf.ap.ne'

theorem short (ha : a < b) : L = 1 := by
  rw [h.size,Nat.digits_of_lt _ _ h.cf.ap.ne' ha]
  rfl

theorem positive : 0 < L := by
  by_contra! hz
  have h1 := h.upper_power
  rw [show L = 0 by omega,pow_zero] at h1
  exact (not_lt_of_ge h.cf.ap) h1

theorem first_ineq : b*a < (k+1)*(k*a+1) := by
  have hu := mul_lt_mul_of_pos_left h.cf.inner (Nat.cast_pos.mpr h.base_pos : (0:ℝ)<b)
  have hl := mul_lt_mul_of_pos_right h.stop (show 0 < k*(a:ℝ)+1 by positivity)
  have he : (b:ℝ)*a < (k+1:ℝ)*(k*(a:ℝ)+1) := by linarith only [hu,hl]
  exact_mod_cast he

theorem inner_ineq : b^(L+1)*a < (a+b^L*k+1)*(k*a+1) := by
  have hu := mul_lt_mul_of_pos_left h.cf.inner
    (show 0 < (b:ℝ)^(L+1) by have := h.base_pos; positivity)
  have hl := mul_lt_mul_of_pos_right h.high (show 0 < k*(a:ℝ)+1 by positivity)
  have he : (b:ℝ)^(L+1)*a < (a+(b:ℝ)^L*k+1)*(k*(a:ℝ)+1) := by
    linarith only [hu,hl]
  exact_mod_cast he

end Window
end Trott
end

/-!
Exclude a shared leading 1 and bound the offset from a square.
-/
noncomputable section
namespace Trott
open OMA.S_arxiv_2108_03664

variable {b c k a L m r s : ℕ} {x : ℝ}

theorem beyond (hk : 2 ≤ k) (ha : 1 ≤ a) (hak : a ≤ k) (hb : k^2+k+1 ≤ b) :
    (a+b*k+1)*(k*a+1) ≤ b^2*a := by
  have hb' : (a+1)*(k*a+1) ≤ b*a + b*k*(a-1) := by
    rcases eq_or_lt_of_le ha with e|hl
    · subst a
      simp
      nlinarith
    · have h1 := Nat.mul_le_mul_right a hb
      have h2 := Nat.mul_le_mul_left (k*a) hak
      have h3 : 1 ≤ b*k*(a-1) := Nat.succ_le_of_lt (by
        have := Nat.sub_pos_of_lt hl
        have hbp : 0 < b := by omega
        positivity)
      nlinarith only [h1,h2,h3]
  have h4 := Nat.mul_le_mul_left (b*a) hb
  have h5 : b*k*(a-1) + b*k = b*k*a := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ha]
  nlinarith only [hb',h4,h5]

theorem Window.base_upper (h : Window b k a L x) (hk : 2 ≤ k) : b ≤ k^2+k := by
  by_contra! hbig
  have hi := h.first_ineq
  have hak : a ≤ k := by
    have hu := Nat.mul_le_mul_right a (show k^2+k+1 ≤ b from hbig)
    nlinarith only [hu,hi]
  have ha : a < b := by omega
  have he := h.inner_ineq
  rw [h.short ha,pow_one] at he
  exact (not_lt_of_ge (beyond hk h.cf.ap hak hbig)) he

/-- For one real number, L ≤ m would put both scaled tails in
[a,a+1) despite a difference of at least c^m x ≥ 1. -/
theorem length_strict (h : Window b k a L x) (g : Window c k a m x) (hbc : b < c) :
    m < L := by
  by_contra! hle
  have hm := g.positive
  have hk := h.cf.kp
  have h1 : (b:ℝ)^L ≤ (c:ℝ)^m := by
    exact_mod_cast (Nat.pow_le_pow_right h.base_pos hle).trans (Nat.pow_le_pow_left hbc.le m)
  have hl := h.low
  have hu := g.high
  have hd : (a:ℝ)+(c:ℝ)^m*k+1 ≤ x*(c:ℝ)^(m+1) := by
    have hw : (b:ℝ)+1 ≤ c := by exact_mod_cast hbc
    have hx : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hp := mul_le_mul_of_nonneg_right hw (show (0:ℝ) ≤ c^m by positivity)
    rw [pow_succ] at hl ⊢
    have hq : (1:ℝ) ≤ (c:ℝ)^m*x := by
      have w : (b:ℝ) ≤ (c:ℝ)^m := by
        exact_mod_cast (hbc.le.trans (Nat.le_self_pow (by omega) c))
      exact hx.trans (h.start.trans (by rw [mul_comm];exact mul_le_mul_of_nonneg_right w h.cf.pos.le))
    have hj : (a:ℝ) ≤ (b:ℝ)^L*(x*b-k) := by linarith only [hl]
    have hr := mul_le_mul_of_nonneg_right
      h1 (sub_nonneg.mpr h.start)
    have hs := mul_le_mul_of_nonneg_right hp h.cf.pos.le
    linarith only [hj,hr,hs,hq]
  exact (not_le_of_gt hu) hd

end Trott
end

/-!
The needed closeness of the two integer powers follows from just two
strict interval inequalities. No estimates on later digits are used.
-/
noncomputable section
namespace Trott
open OMA.S_arxiv_2108_03664

variable {b c k a L m r s : ℕ} {x : ℝ}

theorem Window.left_error (h : Window b k a L x) (hb : b = k^2+r) :
    k*a < r*b^L := by
  have hh := mul_le_mul_of_nonneg_left h.low (Nat.cast_nonneg k)
  have he := mul_lt_of_lt_one_left (show 0 < (b:ℝ)^(L+1) by have := h.base_pos; positivity)
    h.cf.lo
  have hi : (k:ℝ)*(a+(b:ℝ)^L*k) < (b:ℝ)^(L+1) := by linarith only [hh,he]
  have hi' : k*(a+b^L*k) < b^(L+1) := by exact_mod_cast hi
  rw [pow_succ] at hi'
  nlinarith only [hi',congrArg (fun z => b^L * z) hb]

theorem Window.right_error (h : Window b k a L x) (hb : b = k^2+r) :
    k*(r*b^L) < k*(k*a) + (k^2+b^2) := by
  have hu := h.inner_ineq
  have hstrict := Nat.mul_lt_mul_of_pos_left hu h.cf.kp
  have hpow : b^(L+1) ≤ b^2 * a := by
    rw [pow_succ]
    nlinarith only [Nat.mul_le_mul_right b h.lower_power]
  have eq : b^(L+1) = b^L*k^2+r*b^L := by
    rw [pow_succ,Nat.mul_comm r,← Nat.mul_add,← hb]
  by_contra! hbad
  have h0 : k*a+k ≤ r*b^L := by
    apply Nat.le_of_mul_le_mul_left _ h.cf.kp
    nlinarith only [hbad,Nat.zero_le (b^2)]
  have h1 := Nat.mul_le_mul_right a hbad
  have h2 : (r*b^L)*(k*a+1) + (b^L*k^2)*(k*a+1) < (k*(a+b^L*k+1))*(k*a+1) + b^(L+1) := by
    rw [← Nat.add_mul,Nat.add_comm (r*b^L),← eq]
    nlinarith only [hstrict]
  nlinarith only [h2,h1,h0,hpow]

theorem Window.unscaled (h : Window b k a L x) (hk : 2 ≤ k) (hb : b = k^2+r) :
    r*b^L < k*a + b^2 := by
  have hle : k^2 ≤ b^2 := by
    apply Nat.pow_le_pow_left
    nlinarith only [h.sq_lt, hk]
  suffices k*(r*b^L) < k*(k*a+b^2) from Nat.lt_of_mul_lt_mul_left this
  nlinarith only [Nat.mul_le_mul_right (b^2) hk,h.right_error hb,hle]

theorem growth (hk : 2 ≤ k) (hb : k^2 < b) : b^2 + (k^2+k)*k^2 ≤ k*b^2 := by
  have hh := Nat.pow_le_pow_left (show k^2+1 ≤ b from hb) 2
  have he := Nat.mul_le_mul_left (k-1) hh
  have hu : (k-1)*(k^2+1)^2 ≥ (k^2+k)*k^2 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [show 2+t-1 = 1+t by omega]
    ring_nf
    omega
  have hx : (k-1)*b^2 + b^2 = k*b^2 := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  omega

theorem Window.large_second (h : Window b k a L x) (hk : 2 ≤ k)
    (hl : 2 ≤ L) : k^2+k ≤ a := by
  obtain ⟨r,hb⟩ := Nat.exists_eq_add_of_le h.sq_lt.le
  have hr : 1 ≤ r := by have := h.sq_lt; omega
  have he := h.right_error hb
  have hp : b^2 ≤ r*b^L := by
    exact (Nat.pow_le_pow_right h.base_pos hl).trans (Nat.le_mul_of_pos_left _ hr)
  have hu := Nat.mul_le_mul_left k hp
  have hg := growth hk h.sq_lt
  by_contra! hh
  nlinarith only [hg,hu,he,Nat.mul_le_mul_left (k^2) (show a+1 ≤ k^2+k from hh)]

end Trott
end

/-!
The entire digit argument terminates at the following purely integer problem.
The separation is expressed as negation of two simultaneous strict inequalities.
-/
noncomputable section
namespace Trott
open OMA.S_arxiv_2108_03664

variable {b c k a L m r s : ℕ} {x : ℝ}

structure Candidate (k r s b c L m : ℕ) : Prop where
  large : 2 ≤ k
  pos : 1 ≤ r
  lift : r < s
  small : s ≤ k
  left : b = k^2+r
  right : c = k^2+s
  digits : 2 ≤ m
  order : m < L
  band₁ : r*b^L < s*c^m + c^2
  band₂ : s*c^m < r*b^L + c^2

end Trott
end

/-!
For a Trott two-block prefix, the integer error E = r b^L − k a
satisfies b < r E ≤ b + k r.  The bounds use the integrality of E,
both continued-fraction inequalities, and length at least four.
-/
namespace Trott
variable {b c k a L m r s : ℕ} {x : ℝ}

theorem Window.outer_ineq (h : Window b k a L x) :
    (a+b^L*k)*(k*(a+1)+1) < b^(L+1)*(a+1) := by
  have hu := mul_lt_mul_of_pos_left h.cf.outer
    (show 0 < (b:ℝ)^(L+1) by have := h.base_pos; positivity)
  have hl := mul_le_mul_of_nonneg_right h.low
    (show 0 ≤ k*((a:ℝ)+1)+1 by positivity)
  have he : (a+(b:ℝ)^L*k)*(k*((a:ℝ)+1)+1) < (b:ℝ)^(L+1)*(a+1) := by
    linarith only [hu,hl]
  exact_mod_cast he

theorem Window.tight_residual (h : Window b k a L x) (hb : b = k^2+r)
    (hk : 2 ≤ k) (hr : 1 ≤ r) (ht : r ≤ k) (hL : 4 ≤ L) :
    ∃ E : ℕ, r*b^L = k*a + E ∧ b < r*E ∧ r*E ≤ b + k*r := by
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le (h.left_error hb).le
  have HE : b^(L+1) = k*(a+b^L*k)+E := by
    rw [pow_succ]
    nlinarith only [hE,congrArg (fun z => b^L * z) hb]
  have He : r*b^(L+1) = b*(k*a+E) := by
    rw [pow_succ,← hE]
    ring
  refine ⟨E,hE,?_,?_⟩
  · have hlo := Nat.mul_lt_mul_of_pos_left h.outer_ineq h.cf.kp
    rw [← Nat.mul_assoc k] at hlo
    have H : b^(L+1) < E*(k*(a+1)+1) := by
      rw [HE] at hlo ⊢
      nlinarith only [hlo]
    have HH := Nat.mul_lt_mul_of_pos_left H hr
    rw [He] at HH
    have hk' : r*(k+1) ≤ b := by
      nlinarith only [hb,Nat.mul_le_mul_right k ht]
    by_contra! hbad
    nlinarith only [HH,Nat.mul_le_mul_right (k*a) hbad,Nat.mul_le_mul_right E hk']
  · have hhi := Nat.mul_lt_mul_of_pos_left h.inner_ineq h.cf.kp
    have H : E*(k*a+1) < b^(L+1) + k*(k*a+1) := by
      rw [HE] at hhi ⊢
      nlinarith only [hhi]
    have HH := Nat.mul_lt_mul_of_pos_left H hr
    rw [Nat.mul_add r,He] at HH
    have hE' : E < b^2 := by
      have := h.unscaled hk hb
      omega
    have ha : b^3 ≤ a := by
      have hpow := Nat.pow_le_pow_right h.base_pos hL
      rw [show (4:ℕ) = 3+1 by rfl,pow_succ'] at hpow
      exact Nat.le_of_mul_le_mul_left (hpow.trans h.lower_power) h.base_pos
    have hEB : b*E ≤ a := by
      refine le_trans ?_ ha
      rw [show (3:ℕ) = 2+1 by rfl,pow_succ']
      exact Nat.mul_le_mul_left b hE'.le
    by_contra! hbad
    have hge : b + k*r + 1 ≤ r*E := hbad
    nlinarith only [HH,hEB,Nat.mul_le_mul_right (k*a+1) hge,
      Nat.le_mul_of_pos_left a h.cf.kp,Nat.zero_le b]

/-- For lengths two and three it suffices to compare the two ends of the
base interval. Expanding in k−2 gives only nonnegative coefficients. -/
theorem Candidate.four (h : Candidate k r s b c L m) : 4 ≤ m := by
  by_contra! hsmall
  have hk := h.large
  have hm := h.digits
  have he : k*(k^2+k)^m + (k^2+k)^2 ≤ (k^2+1)^(m+1) := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
    rcases (show m = 2 ∨ m = 3 by omega) with rfl|rfl <;> ring_nf <;> omega
  have hc : c ≤ k^2+k := by rw [h.right]; exact Nat.add_le_add_left h.small _
  have hb : k^2+1 ≤ b := by rw [h.left]; exact Nat.add_le_add_left h.pos _
  have hs := h.small
  apply h.band₁.not_ge
  calc
    _ ≤ k*(k^2+k)^m + (k^2+k)^2 := by gcongr
    _ ≤ (k^2+1)^(m+1) := he
    _ ≤ b^(m+1) := Nat.pow_le_pow_left hb _
    _ ≤ b^L := Nat.pow_le_pow_right (by omega) h.order
    _ ≤ r*b^L := Nat.le_mul_of_pos_left _ h.pos

end Trott

noncomputable section

/-!
Elementary Hermite–Padé auxiliary polynomial for close powers.
The coefficients come from applying (t d/dt − h) for a list of omitted powers h
to (t − 1)^E. Everything below is finite algebra, including the recurrence
which replaces differentiation.
-/
namespace Pade
open Finset Nat

def wt (hs : List ℕ) (i : ℕ) : ℤ := (hs.map fun h => (i:ℤ)-h).prod

def term (E i : ℕ) (x : ℝ) : ℝ :=
  (1+x)^i * (-1:ℝ)^(E-i) * (E.choose i:ℝ)

def F (hs : List ℕ) (E : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (E+1), term E i x * wt hs i

/-- At each step the removed exponent lies below the current degree and has
enough room below it for all subsequent removals. Descending distinct holes suffice. -/
def Good : ℕ → List ℕ → Prop
  | _, [] => True
  | E, h::hs => h ≤ E ∧ hs.length ≤ h ∧ Good (E-1) hs

end Pade

namespace Pade

def seg (a w : ℕ) : List ℕ := (List.range w).map (fun i => a-i)

def holes (m l : ℕ) : List ℕ :=
  seg (2*m-1) (m-l-1) ++ seg (m-1) (m-l-1)

end Pade

namespace Pade
open Finset Nat

theorem Good.mono {E E' : ℕ} (hE : E ≤ E') {hs : List ℕ} (hg : Good E hs) :
    Good E' hs := by
  induction hs generalizing E E' with
  | nil => trivial
  | cons h hs ih =>
    rw [Good] at hg ⊢
    exact ⟨le_trans hg.1 hE, hg.2.1, ih (by omega) hg.2.2⟩

theorem F_nil (E : ℕ) (x : ℝ) : F [] E x = x^E := by
  have h := add_pow (1+x) (-1) E
  rw [show (1+x+ -1:ℝ)=x by ring] at h
  simp [F, wt, term, h]

theorem term_eq (E i : ℕ) (hi : i ≤ E) (x : ℝ) :
    term (E+1) i x * ((i:ℝ)-(E+1)) = (E+1:ℝ) * term E i x := by
  have hw : (E.choose i:ℝ) * (E+1:ℝ) =
      ((E+1).choose i:ℝ) * (E+1-(i:ℝ)) := by
    have hu := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq E i)
    push_cast [Nat.cast_sub (show i ≤ E+1 by omega)] at hu
    exact hu
  unfold term
  rw [show E+1-i=E-i+1 by omega,pow_succ]
  linear_combination - ((1+x)^i * (-1:ℝ)^(E-i)) * hw

theorem F_cons (E h : ℕ) (hs : List ℕ) (x : ℝ) :
    F (h::hs) (E+1) x = (E+1:ℝ)*F hs E x + (E+1-(h:ℝ))*F hs (E+1) x := by
  rw [← sub_eq_iff_eq_add]
  unfold F
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.mul_sum]
  have hw (i : ℕ) : wt (h::hs) i = ((i:ℤ)-h) * wt hs i := by simp [wt]
  rw [hw (E+1), Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_add,
    Nat.cast_one, show term (E+1) (E+1) x * (((E:ℝ)+1-h) * wt hs (E+1)) -
    (E+1-(h:ℝ)) * (term (E+1) (E+1) x * wt hs (E+1)) = 0 by ring, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hw, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  linear_combination (wt hs i : ℝ) * term_eq E i (by have := Finset.mem_range.mp hi; omega) x

theorem desc_id (E d : ℕ) :
    (E+1).descFactorial (d+1) = (E+1)*E.descFactorial d := by
  rw [Nat.descFactorial_eq_prod_range,Finset.prod_range_succ',Nat.descFactorial_eq_prod_range]
  simp [mul_comm]

/-- The factor 1+x for each omitted exponent follows from the lower
bound on that exponent in Good, with no restriction on E/(E−hs.length). -/
theorem estimate (hs : List ℕ) (E : ℕ) (x : ℝ) (hx : 0 < x)
    (hg : Good E hs) (hn : hs.length ≤ E) :
    (E.descFactorial hs.length:ℝ) * x^(E-hs.length) ≤ F hs E x ∧
    F hs E x ≤ (E.descFactorial hs.length:ℝ) * x^(E-hs.length) * (1+x)^hs.length := by
  induction hs generalizing E with
  | nil => simp [F_nil]
  | cons h hs ih =>
    cases E with
    | zero => simp at hn
    | succ E =>
      rw [Good] at hg
      simp only [List.length_cons, Nat.add_sub_add_right] at hn ⊢
      have hh := hg.1
      have ge : Good E hs := hg.2.2
      have h₁ := ih E ge (by omega)
      have h₂ := ih (E+1) (Good.mono (by omega) ge) (by omega)
      have h₃ : (0:ℝ) ≤ E+1-(h:ℝ) := sub_nonneg.mpr (by exact_mod_cast hh)
      rw [F_cons]
      constructor
      · rw [desc_id,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h₁.1 (by positivity))
          (mul_nonneg h₃ (le_trans (by positivity) h₂.1))
      · have hb : ((E:ℝ)+1-h)*((E+1).descFactorial hs.length) ≤
            (((E+1).descFactorial (hs.length+1)):ℝ) := by
          rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (show hs.length ≤ E+1 by omega),
            Nat.cast_add, Nat.cast_one]
          exact mul_le_mul_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hg.2.1) _) (by positivity)
        have hbase : ((E:ℝ)+1)*(E.descFactorial hs.length:ℝ) =
            ((E+1).descFactorial (hs.length+1):ℝ) := by
          rw [desc_id]
          push_cast
          rfl
        rw [show E+1-hs.length=E-hs.length+1 by omega,pow_succ x] at h₂
        rw [pow_succ (1+x)]
        apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁.2 (by positivity))
          (mul_le_mul_of_nonneg_left h₂.2 h₃))
        have hmul := mul_le_mul_of_nonneg_right hb
          (show 0 ≤ x^(E-hs.length) * x * (1+x)^hs.length by positivity)
        linear_combination hmul + (x^(E-hs.length) * (1+x)^hs.length) * hbase

end Pade

namespace Pade
theorem seg_succ (a w : ℕ) : seg a (w+1) = a :: seg (a-1) w := by
  rw [seg,seg,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.sub_zero]
  congr 1
  apply congrArg (fun f => List.map f (List.range w))
  funext i
  simp only [Function.comp_apply]
  omega

theorem good_seg (hs : List ℕ) (E a w : ℕ) (hle : a ≤ E) (hw : hs.length+w ≤ a+1)
    (ht : Good (E-w) hs) : Good E (seg a w ++ hs) := by
  induction w generalizing E a with
  | zero => exact ht
  | succ w ih =>
    rw [seg_succ,List.cons_append,Good]
    have hlen : (seg (a-1) w ++ hs).length = w + hs.length := by simp [seg]
    exact ⟨hle, by omega, ih (E-1) (a-1) (by omega) (by omega)
      (by rwa [show E-1-w=E-(w+1) by omega])⟩

theorem good_holes (m l : ℕ) : Good (2*m+l) (holes m l) := by
  unfold holes
  apply good_seg _ _ _ _ (by omega) (by simp only [seg,List.length_map,List.length_range]; omega)
  rw [← List.append_nil (seg (m-1) (m-l-1))]
  apply good_seg _ _ _ _ (by omega) (by simp only [List.length_nil]; omega)
  trivial

theorem holes_estimate (m l : ℕ) (x : ℝ) (hx : 0 < x)
    (hl : l+1 ≤ m) :
    ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * x^(3*l+2) ≤ F (holes m l) (2*m+l) x ∧
    F (holes m l) (2*m+l) x ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * x^(3*l+2) * (1+x)^(2*(m-l-1)) := by
  have he : (holes m l).length = 2*(m-l-1) := by simp [holes,seg,two_mul]
  have hw := estimate (holes m l) (2*m+l) x hx (good_holes m l) (by omega)
  rw [he,show 2*m+l-2*(m-l-1)=3*l+2 by omega] at hw
  exact hw
end Pade

namespace Pade
open Finset Nat
lemma weighted_choose (E w : ℕ) (h : w ≤ E) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^w * y^(E-w) * (E.choose w:ℝ) ≤ (x+y)^E := by
  rw [add_pow]
  exact Finset.single_le_sum (f:=fun i => x^i * y^(E-i) * (E.choose i:ℝ))
    (fun i _ => by positivity) (Finset.mem_range.mpr (by omega : w < E+1))

end Pade

/-!
The omitted exponents form two intervals of consecutive integers.  Each interval
contributes a factorial dividing every coefficient.  Outside the three retained
blocks one of the factors in the product vanishes.
-/
namespace Pade

private theorem wt_segment (a w i : ℕ) (ha : w ≤ a) :
    wt (seg a w) i = ∏ j ∈ Finset.range w, ((i:ℤ)-a + j) := by
  have hw (hs : List ℕ) : wt hs i = (hs.map fun h : ℕ => (i:ℤ)-(h:ℤ)).prod := by
    induction hs with
    | nil => rfl
    | cons h hs ih =>
      unfold wt at *
      simp only [List.map_cons, List.prod_cons]
      rw [← ih]
      rfl
  rw [hw,seg]
  rw [List.map_map, ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  apply Finset.prod_congr rfl
  intro j hj
  have hja : j ≤ a := (Finset.mem_range.mp hj).le.trans ha
  change (i:ℤ) - ↑(a-j) = _
  rw [Nat.cast_sub hja]
  ring

private theorem wt_append (u v : List ℕ) (i : ℕ) :
    wt (u++v) i = wt u i * wt v i := by
  simp [wt]

theorem wt_div (m l i : ℕ) (hl : l+1 ≤ m) :
    (Nat.factorial (m-l-1):ℤ)^2 ∣ wt (holes m l) i := by
  rw [holes, wt_append, wt_segment _ _ _ (by omega), wt_segment _ _ _ (by omega), sq]
  exact mul_dvd_mul (Nat.factorial_coe_dvd_prod _ _) (Nat.factorial_coe_dvd_prod _ _)

private theorem wt_segment_zero (a w i : ℕ) (ha : w ≤ a) (hi : i ≤ a) (hw : a-i < w) :
    wt (seg a w) i = 0 := by
  rw [wt_segment a w i ha]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hw)
  rw [Nat.cast_sub hi]
  ring

theorem wt_zero (m l i : ℕ) (hl : l+1 ≤ m) (hi : i ≤ 2*m+l) (hr : l < i%m) :
    wt (holes m l) i = 0 := by
  rw [holes, wt_append]
  have hdiv : i/m ≤ 2 := by rw [Nat.div_le_iff_le_mul (by omega)]; omega
  have e := Nat.div_add_mod i m
  have lt := Nat.mod_lt i (by omega : 0 < m)
  have hnn := Nat.zero_le (i/m)
  rcases (show i/m = 0 ∨ i/m = 1 ∨ i/m = 2 by omega) with hz|ho|ht
  · rw [hz, mul_zero] at e
    rw [wt_segment_zero (m-1) _ i (by omega) (by omega) (by omega), mul_zero]
  · rw [ho, mul_one] at e
    rw [wt_segment_zero (2*m-1) _ i (by omega) (by omega) (by omega), zero_mul]
  · rw [ht, mul_comm m 2] at e
    omega

end Pade

end

noncomputable section
namespace Pade

/-- A retained group of exponents with its common power of t factored out. -/
def block27 (m l offset : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (l+1), t^j * (-1:ℝ)^(2*m+l-(offset+j)) *
    ((2*m+l).choose (offset+j):ℝ) * (wt (holes m l) (offset+j):ℝ)

end Pade
end

noncomputable section

namespace Pade

/-- The integral of x^i (1-x)^l on the unit interval. -/
def moment (i l : ℕ) : ℝ :=
  (i.factorial : ℝ) * l.factorial / (i+l+1).factorial

/-- Coefficients obtained by integrating the expansion of (a-buv)^l. -/
def betaBlock (m l : ℕ) (a b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (l+1),
    (l.choose j : ℝ) * a^(l-j) * (-b)^j *
      moment (m-l-1+j) l * moment (m+(m-l-1)+j) l

end Pade
end

noncomputable section

namespace Pade

open Finset

/-- The beta integral at natural exponents. The recurrence follows by
expanding one factor of (1-x). -/
theorem integral_moment (i l : ℕ) :
    (∫ x in (0:ℝ)..1, x^i * (1-x)^l) = moment i l := by
  induction l generalizing i with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero i),
      sub_zero, moment, Nat.factorial_zero, Nat.cast_one, Nat.add_zero]
    rw [Nat.factorial_succ]
    push_cast
    have hi : (i.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  | succ l ih =>
    have integ (k : ℕ) :
        IntervalIntegrable (fun x : ℝ => x^k * (1-x)^l) MeasureTheory.volume 0 1 :=
      (show Continuous (fun x : ℝ => x^k * (1-x)^l) by fun_prop).intervalIntegrable 0 1
    have hsplit (x : ℝ) :
        x^i * (1-x)^(l+1) = x^i * (1-x)^l - x^(i+1) * (1-x)^l := by
      rw [pow_succ, pow_succ]
      ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub (integ i) (integ (i+1)), ih i, ih (i+1)]
    unfold moment
    rw [show i+1+l = i+l+1 by omega, show i+l.succ = i+l+1 by omega,
      Nat.factorial_succ l, Nat.factorial_succ i, Nat.factorial_succ (i+l+1)]
    push_cast
    have hfac : ((i+l+1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

private theorem integral_moment_sum (s : Finset ℕ) (w l : ℕ) (c : ℕ → ℝ) :
    (∫ x in (0:ℝ)..1, ∑ j ∈ s, c j * (x^(w+j) * (1-x)^l)) =
      ∑ j ∈ s, c j * moment (w+j) l := by
  have hi (j : ℕ) (_ : j ∈ s) :
      IntervalIntegrable (fun x : ℝ => c j * (x^(w+j) * (1-x)^l))
        MeasureTheory.volume 0 1 :=
    (show Continuous (fun x : ℝ => c j * (x^(w+j) * (1-x)^l)) by
      fun_prop).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hi]
  simp_rw [intervalIntegral.integral_const_mul, integral_moment]

/-- A common signed integral representation for either outer block. -/
theorem betaBlock_integral (m l : ℕ) (a b : ℝ) :
    betaBlock m l a b =
      ∫ v in (0:ℝ)..1, ∫ u in (0:ℝ)..1,
        u^(m-l-1) * v^(m+(m-l-1)) * (1-u)^l * (1-v)^l * (a-b*(u*v))^l := by
  let w := m-l-1
  let c (j : ℕ) := (l.choose j : ℝ) * a^(l-j) * (-b)^j
  change (∑ j ∈ range (l+1), c j * moment (w+j) l * moment (m+w+j) l) = _
  rw [← integral_moment_sum (range (l+1)) (m+w) l (fun j => c j * moment (w+j) l)]
  apply intervalIntegral.integral_congr
  intro v _
  trans ∑ j ∈ range (l+1), c j * (v^(m+w+j) * (1-v)^l) * moment (w+j) l
  · apply sum_congr rfl
    intro j _
    ring
  rw [← integral_moment_sum (range (l+1)) w l (fun j => c j * (v^(m+w+j) * (1-v)^l))]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [show a - b*(u*v) = -b*(u*v) + a by ring, add_pow, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  dsimp only [c, w]
  simp only [pow_add, mul_pow]
  ring

private theorem unit_integral_abs_le (f : ℝ → ℝ) (r D : ℝ) (hr : 0 ≤ r)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → r * |f x| ≤ D) :
    r * |∫ x in (0:ℝ)..1, f x| ≤ D := by
  have hb : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖r * f x‖ ≤ D := by
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr]
    exact h x hx.1.le hx.2
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => r * f x) hb
  simpa only [intervalIntegral.integral_const_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hr, sub_zero, abs_one, mul_one] using hi

/-- A uniform integrand estimate bounds the signed block without taking
absolute values of its individual coefficients. -/
theorem beta_bound (m l : ℕ) (a b D : ℝ)
    (h : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      (27:ℝ)^l * (u^(m-l-1) * v^(m+(m-l-1)) * (1-u)^l * (1-v)^l *
        |a-b*(u*v)|^l) ≤ D) :
    (27:ℝ)^l * |betaBlock m l a b| ≤ D := by
  rw [betaBlock_integral]
  apply unit_integral_abs_le _ _ _ (by positivity)
  intro v hv hv'
  apply unit_integral_abs_le _ _ _ (by positivity)
  intro u hu hu'
  rw [abs_mul, abs_of_nonneg (show
    0 ≤ u^(m-l-1) * v^(m+(m-l-1)) * (1-u)^l * (1-v)^l from by
      have := sub_nonneg.mpr hu'
      have := sub_nonneg.mpr hv'
      positivity), abs_pow]
  exact h u v hu hu' hv hv'

end Pade
end

/-!
The two outer coefficient blocks are mirror images. Their signs agree:
to the left, each of the two omitted segments contributes (-1)^w.
The factorial ratios common to the blocks give two beta moments.
-/

namespace Pade

private lemma segment_step27 (a w i : ℕ) :
    (wt (seg a (w+1)) i : ℝ) = ((i:ℝ) - a) * wt (seg (a-1) w) i := by
  simp [seg_succ, wt]

private lemma left_segment27 (a w i : ℕ) (h : i+w ≤ a) :
    (wt (seg a w) i : ℝ) = (-1:ℝ)^w * (a-i).descFactorial w := by
  induction w generalizing a with
  | zero => simp [seg, wt]
  | succ w ih =>
    rw [segment_step27, ih (a-1) (by omega), show a-i = (a-1-i)+1 by omega,
      desc_id, Nat.cast_mul, show a-1-i+1 = a-i by omega, Nat.cast_sub (by omega), pow_succ]
    ring

private lemma right_segment27 (a w i : ℕ) (ha : w ≤ a) (hi : a < i) :
    (wt (seg a w) i : ℝ) = ((i+w-a-1).descFactorial w : ℝ) := by
  induction w generalizing a with
  | zero => simp [seg, wt]
  | succ w ih =>
    rw [segment_step27, ih (a-1) (by omega) (by omega), Nat.descFactorial_succ,
      show i+w.succ-a-1-w = i-a by omega, show i+w.succ-a-1 = i+w-(a-1)-1 by omega,
      Nat.cast_mul, Nat.cast_sub hi.le]

private lemma holes_prod27 (m l i : ℕ) :
    (wt (holes m l) i : ℝ) =
      (wt (seg (2*m-1) (m-l-1)) i : ℝ) * wt (seg (m-1) (m-l-1)) i := by
  simp [holes, wt]

private lemma choose_real27 {a b : ℕ} (h : b ≤ a) :
    (a.choose b : ℝ) = (a.factorial : ℝ) / (b.factorial * ((a-b).factorial : ℝ)) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private lemma falling_real27 {a w : ℕ} (h : w ≤ a) :
    (a.descFactorial w : ℝ) = (a.factorial : ℝ) / (a-w).factorial := by
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast Nat.factorial_mul_descFactorial h

private lemma outer_coeff27 (m l j : ℕ) (hl : l+1 ≤ m) (hj : j ≤ l) :
    ((2*m+l).choose (l-j) : ℝ) * ((m-l-1+j).descFactorial (m-l-1) : ℝ) *
      (m+(m-l-1)+j).descFactorial (m-l-1) =
    ((2*m+l).factorial : ℝ) / (l.factorial : ℝ)^3 * (l.choose j : ℝ) *
      moment (m-l-1+j) l * moment (m+(m-l-1)+j) l := by
  rw [choose_real27 (by omega : l-j ≤ 2*m+l), choose_real27 hj, falling_real27 (by omega),
    falling_real27 (by omega), moment, moment,
    show 2*m+l-(l-j) = 2*m+j by omega, show m-l-1+j-(m-l-1) = j by omega,
    show m+(m-l-1)+j-(m-l-1) = m+j by omega, show m-l-1+j+l+1 = m+j by omega,
    show m+(m-l-1)+j+l+1 = 2*m+j by omega]
  field_simp

theorem left_coeff27 (m l j : ℕ) (hl : l+1 ≤ m) (hj : j ≤ l) :
    ((2*m+l).choose (l-j) : ℝ) * (wt (holes m l) (l-j) : ℝ) =
    ((2*m+l).factorial : ℝ) / (l.factorial : ℝ)^3 * (l.choose j : ℝ) *
      moment (m-l-1+j) l * moment (m+(m-l-1)+j) l := by
  rw [← outer_coeff27 m l j hl hj, holes_prod27, left_segment27 _ _ _ (by omega),
    left_segment27 _ _ _ (by omega), show 2*m-1-(l-j) = m+(m-l-1)+j by omega,
    show m-1-(l-j) = m-l-1+j by omega, mul_mul_mul_comm ((-1:ℝ)^(m-l-1)),
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, mul_comm _ (↑((m-l-1+j).descFactorial (m-l-1)):ℝ),
    ← mul_assoc]

theorem right_coeff27 (m l j : ℕ) (hl : l+1 ≤ m) (hj : j ≤ l) :
    ((2*m+l).choose (2*m+j) : ℝ) * (wt (holes m l) (2*m+j) : ℝ) =
    ((2*m+l).factorial : ℝ) / (l.factorial : ℝ)^3 * (l.choose j : ℝ) *
      moment (m-l-1+j) l * moment (m+(m-l-1)+j) l := by
  rw [← outer_coeff27 m l j hl hj, holes_prod27, right_segment27 _ _ _ (by omega) (by omega),
    right_segment27 _ _ _ (by omega) (by omega),
    show 2*m+j+(m-l-1)-(2*m-1)-1 = m-l-1+j by omega,
    show 2*m+j+(m-l-1)-(m-1)-1 = m+(m-l-1)+j by omega,
    Nat.choose_symm_of_eq_add (by omega : 2*m+l = 2*m+j + (l-j)), ← mul_assoc]

end Pade

/-!
Pointwise upper bound for the outer-block beta integrand. Three weighted
log inequalities reduce the endpoint estimate to a comparison of integers.
-/
noncomputable section
namespace Pade
open Real

private theorem density_tangent (a x z : ℝ) (ha : 0 < a) (hx : 0 < x) (hz : 0 < z) :
    a * (log x + log z - log a) ≤ x*z - a := by
  have h := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (by positivity : 0 < x*z/a)) ha.le
  rw [log_div (by positivity) ha.ne', log_mul hx.ne' hz.ne', sub_mul _ (1:ℝ) a,
    div_mul_cancel₀ _ ha.ne', one_mul, mul_comm _ a] at h
  exact h

private theorem density_max (a b x y : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (h : x+y=1) :
    a * log x + b * log y ≤ a * log a + b * log b - (a+b)*log (a+b) := by
  have h₁ := density_tangent a x (a+b) ha hx (by positivity)
  have h₂ := density_tangent b y (a+b) hb hy (by positivity)
  linarith only [h₁,h₂,congrArg (· * (a+b)) h]

/-- At the endpoint l/(m-1) = 16/25, raise the required constant
comparison to the 200th power. -/
private theorem density_constant :
    128*(log 27 + log 16 + log 8 + log 4) + 240*log 15 + 32*log 30 ≤
    19*log 2 + 120*log 5 + 168*log 21 + 368*log 23 + 32*log 29 := by
  have h : ((27:ℝ)*16*8*4)^128 * 15^240 * 30^32 ≤
      2^19 * 5^120 * 21^168 * (23^2)^184 * 29^32 := by norm_num
  have k := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at k
  simp only [log_pow] at k
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at k
  push_cast at k
  linarith only [k]

private theorem density_endpoint (u v t : ℝ)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (ht : 1 ≤ t) (ht' : t ≤ 30/29) :
    25 * (log u + 2*log v) +
      16 * (log 27 + log (1-u) + log (1-v) + log (t-u*v) - log t - log u - log v) ≤
    25 * 0.095 * log 2 := by
  have tp : 0 < t := by linarith
  have tup : 0 < t-u*v :=
    sub_pos.mpr ((mul_lt_one_of_nonneg_of_lt_one_left hu.le hu' hv'.le).trans_le ht)
  have hu₁ := density_max 5 16 u (1-u) (by norm_num) (by norm_num)
    hu (sub_pos.mpr hu') (by ring)
  have hv₁ := density_max 15 8 v (1-v) (by norm_num) (by norm_num)
    hv (sub_pos.mpr hv') (by ring)
  have hz := density_max 1 4 (u*v/t) ((t-u*v)/t) (by norm_num) (by norm_num)
    (by positivity) (by positivity) (by rw [← add_div, add_sub_cancel, div_self tp.ne'])
  have ht₁ := log_le_log tp ht'
  rw [log_div (by positivity) (by positivity)] at ht₁
  rw [show (5:ℝ)+16=21 by norm_num] at hu₁
  rw [show (15:ℝ)+8=23 by norm_num] at hv₁
  rw [show (1:ℝ)+4=5 by norm_num, log_one, log_div (by positivity) tp.ne',
    log_div tup.ne' tp.ne', log_mul hu.ne' hv.ne'] at hz
  linarith only [density_constant,hu₁,hv₁,hz,ht₁]

/-- For fixed u, v, t the logarithm is affine in l. The two endpoints
are 0 and 16(m-1)/25. -/
private theorem density_linear (m l x y p : ℝ)
    (hl : 0 ≤ l) (hl' : 25*l ≤ 16*(m-1)) (hx : x ≤ 0) (hy : y ≤ 0)
    (h : 25*(x+2*y)+16*(p-x-y) ≤ 25*0.095*log 2) :
    l*p+(m-l-1)*x+(m+(m-l-1))*y ≤ 0.095*m*log 2 := by
  have ht : 0 ≤ log 2 := log_nonneg (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left h hl,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl') (show x+2*y ≤ 0 by linarith),
    mul_le_mul_of_nonneg_right hl' ht, hy, ht]

/-- Pointwise majorant of the two outer blocks, over the whole range
1 ≤ t ≤ 30/29 needed for the uniform approximation theorem. -/
theorem density27_uniform (m l : ℕ) (u v t : ℝ) (hm : 96 ≤ m)
    (hl : 100*l ≤ 64*(m-1)) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ht : 1 ≤ t) (ht' : t ≤ 30/29) :
    (27:ℝ)^l * (u^(m-l-1)*v^(m+(m-l-1))*(1-u)^l*(1-v)^l*(t-u*v)^l) ≤
      (2:ℝ)^((0.095:ℝ)*m)*t^l := by
  have tp : 0 < t := by linarith
  by_cases hl0 : l = 0
  · subst l
    simp only [pow_zero,mul_one,one_mul]
    exact (mul_le_one₀ (pow_le_one₀ hu hu') (by positivity) (pow_le_one₀ hv hv')).trans
      (one_le_rpow (by norm_num) (by positivity))
  have hw : m-l-1 ≠ 0 := by omega
  have hmw : m+(m-l-1) ≠ 0 := by omega
  have hr : 0 ≤ (2:ℝ)^((0.095:ℝ)*m)*t^l := by positivity
  rcases hu.eq_or_lt with rfl | hu
  · simpa only [zero_pow hw,zero_mul,mul_zero] using hr
  rcases hv.eq_or_lt with rfl | hv
  · simpa only [zero_pow hmw,zero_mul,mul_zero] using hr
  rcases hu'.eq_or_lt with rfl | hu'
  · simpa only [sub_self,zero_pow hl0,zero_mul,mul_zero] using hr
  rcases hv'.eq_or_lt with rfl | hv'
  · simpa only [sub_self,zero_pow hl0,zero_mul,mul_zero] using hr
  have up : 0 < 1-u := sub_pos.mpr hu'
  have vp : 0 < 1-v := sub_pos.mpr hv'
  have tup : 0 < t-u*v :=
    sub_pos.mpr ((mul_lt_one_of_nonneg_of_lt_one_left hu.le hu' hv'.le).trans_le ht)
  have hl' : 25*(l:ℝ) ≤ 16*((m:ℝ)-1) := by
    have h : 25*l ≤ 16*(m-1) := by omega
    have h' := (Nat.cast_le (α:=ℝ)).mpr h
    push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at h'
    exact h'
  have h := density_linear m l _ _ _ (by positivity) hl'
    (log_nonpos hu.le hu'.le) (log_nonpos hv.le hv'.le)
    (density_endpoint u v t hu hu' hv hv' ht ht')
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (by positivity)]
  simp only [log_pow]
  push_cast [Nat.cast_sub (show 1 ≤ m-l by omega), Nat.cast_sub (show l ≤ m by omega)]
  linarith only [h]

theorem density27 (m l : ℕ) (u v t : ℝ) (hm : 96 ≤ m) (hl : 100*l ≤ 64*(m-1))
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ht : 1 ≤ t) (ht' : t ≤ 754/729) :
    (27:ℝ)^l * (u^(m-l-1)*v^(m+(m-l-1))*(1-u)^l*(1-v)^l*(t-u*v)^l) ≤
      (2:ℝ)^((0.095:ℝ)*m)*t^l :=
  density27_uniform m l u v t hm hl hu hu' hv hv' ht (ht'.trans (by norm_num))

end Pade
end

/-!
Two factorial estimates for the three-block polynomial. Both inductions
take place in the natural numbers, before passing to the real coefficients.
-/
namespace Pade

/-- After w = 21 the ratio of successive central binomial coefficients
is bounded by four, so the factor of eight persists. -/
private theorem central27 (w : ℕ) (hw : 21 ≤ w) :
    8 * Nat.centralBinom w ≤ 4^w := by
  induction w, hw using Nat.le_induction with
  | base =>
    rw [Nat.centralBinom, Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  | succ w _ ih =>
    have step : Nat.centralBinom (w+1) ≤ 4 * Nat.centralBinom w := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos w)
      rw [Nat.succ_mul_centralBinom_succ, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ]
    omega

theorem factbound27 (E w : ℕ) (h : 2*w ≤ E) (hw : 21 ≤ w) :
    (E.descFactorial (2*w):ℝ) ≤ ((7:ℝ)^E / (8*5^(E-2*w))) * (Nat.factorial w:ℝ)^2 := by
  have hc : 8 * ((2*w).choose w : ℝ) ≤ (2:ℝ)^(2*w) := by
    rw [pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    have hn := central27 w hw
    rw [Nat.centralBinom] at hn
    exact_mod_cast hn
  have hid : ((2*w).choose w:ℝ) * (w.factorial:ℝ)^2 = ((2*w).factorial:ℝ) := by
    have hh := Nat.choose_mul_factorial_mul_factorial (show w ≤ 2*w by omega)
    rw [show 2*w-w=w by omega, mul_assoc, ← pow_two] at hh
    exact_mod_cast hh
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← hid, mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 8 * ((2*w).choose w:ℝ) * (5^(E-2*w) * (E.choose (2*w):ℝ)) := by ring
    _ ≤ 2^(2*w) * (5^(E-2*w) * (E.choose (2*w):ℝ)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (7:ℝ)^E := by
      rw [← mul_assoc, show (7:ℝ) = 2+5 by norm_num]
      exact weighted_choose E (2*w) h 2 5 (by norm_num) (by norm_num)

/-- A bound for the central trinomial term of (x+y+z)^(3l). -/
private theorem trinomial27 (l : ℕ) :
    (3*l).factorial * (2*l+1) ≤ 27^l * l.factorial^3 := by
  induction l with
  | zero => decide
  | succ l ih =>
    have step : (3*l+1)*(3*l+2)*(2*l+3) ≤ 9*(l+1)^2*(2*l+1) := by nlinarith
    calc
      _ = (3*l).factorial * (3*(l+1)) * ((3*l+1)*(3*l+2)*(2*l+3)) := by
        rw [show 3*l.succ = 3*l+2+1 by omega, Nat.factorial_succ,
          Nat.factorial_succ (3*l+1), Nat.factorial_succ (3*l)]
        ring
      _ ≤ (3*l).factorial * (3*(l+1)) * (9*(l+1)^2*(2*l+1)) :=
        Nat.mul_le_mul_left _ step
      _ = ((3*l).factorial * (2*l+1)) * (27*(l+1)^3) := by ring
      _ ≤ 27^l * l.factorial^3 * (27*(l+1)^3) := Nat.mul_le_mul_right _ ih
      _ = 27^l.succ * l.succ.factorial^3 := by rw [pow_succ 27 l, Nat.factorial_succ]; ring

private theorem outer_nat27 (m l : ℕ) (h : 3*l+2 ≤ 2*m) :
    (3*l+2).factorial ≤ 3*m*27^l * l.factorial^3 := by
  have edge : (3*l+1)*(3*l+2) ≤ 3*m*(2*l+1) :=
    (Nat.mul_le_mul_left (3*l+1) h).trans (by nlinarith)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*l+1 by omega)
  calc
    _ = ((3*l).factorial * (2*l+1)) * ((3*l+1)*(3*l+2)) := by
      rw [Nat.factorial_succ, Nat.factorial_succ (3*l)]
      ring
    _ ≤ (27^l * l.factorial^3) * (3*m*(2*l+1)) := Nat.mul_le_mul (trinomial27 l) edge
    _ = _ := by ring

theorem outer_factor27 (m l : ℕ) (hm : 96 ≤ m) (hl : 100*l ≤ 64*(m-1)) :
    ((2*m+l).factorial:ℝ)/(l.factorial:ℝ)^3 ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * (3*m*27^l) := by
  apply (div_le_iff₀ (by positivity)).mpr
  suffices (2*m+l).factorial ≤ (2*m+l).descFactorial (2*(m-l-1)) * (3*m*27^l) *
      l.factorial^3 by exact_mod_cast this
  rw [← Nat.factorial_mul_descFactorial (by omega : 2*(m-l-1) ≤ 2*m+l),
    show 2*m+l-2*(m-l-1) = 3*l+2 by omega, Nat.mul_comm, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (outer_nat27 m l (by omega))

end Pade

/-!
Group the retained exponents by their quotient on division by m.
After substitution each block has degree at most l in c/b and uses
at most two powers of p/s. The same multiplier clears all three.
-/
namespace Pade
open Finset

theorem groups27 (m l : ℕ) (x : ℝ) (hl : l+1 ≤ m) :
    F (holes m l) (2*m+l) x =
      block27 m l 0 (1+x) + (1+x)^m * block27 m l m (1+x) +
        ((1+x)^m)^2 * block27 m l (2*m) (1+x) := by
  let f := fun i => term (2*m+l) i x * wt (holes m l) i
  have block (q : ℕ) :
      ∑ j ∈ range (l+1), f (q+j) = (1+x)^q * block27 m l q (1+x) := by
    rw [block27, mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [f, term, pow_add, mul_assoc]
  have trim (q : ℕ) (hq : q = 0 ∨ q = m) :
      ∑ j ∈ range m, f (q+j) = (1+x)^q * block27 m l q (1+x) := by
    rw [← block q]
    symm
    apply sum_subset (range_mono hl)
    intro j hj hj'
    have hlt := mem_range.mp hj
    have hg : l < j := by rw [mem_range] at hj'; omega
    have rem : (q+j)%m = j := by
      rcases hq with rfl | rfl <;> simp [Nat.mod_eq_of_lt hlt]
    simp only [f, wt_zero m l (q+j) hl (by omega) (by rwa [rem]), Int.cast_zero, mul_zero]
  have lo := trim 0 (Or.inl rfl)
  simp only [zero_add, pow_zero, one_mul] at lo
  have first : ∑ i ∈ range (2*m), f i =
      block27 m l 0 (1+x) + (1+x)^m * block27 m l m (1+x) := by
    rw [two_mul, sum_range_add, lo, trim m (Or.inr rfl)]
  change ∑ i ∈ range (2*m+l+1), f i = _
  rw [Nat.add_assoc, sum_range_add, first, block (2*m), Nat.mul_comm 2 m, pow_mul]

private theorem clear_block27 (m l b c s q a : ℕ) (p : ℤ) (x : ℝ)
    (hl : l+1 ≤ m) (hs : 1 ≤ s) (hcx : (c:ℝ) = b*(1+x)) (ha : a ≤ 2) :
    ∃ z : ℤ, ((p:ℝ)/s)^a * block27 m l q (1+x) * ((b:ℝ)^l*s^2) =
      ((m-l-1).factorial:ℝ)^2 * z := by
  have coeff : ∀ i : ℕ, ∃ d : ℤ, wt (holes m l) i = ((m-l-1).factorial:ℤ)^2 * d :=
    fun i => wt_div m l i hl
  obtain ⟨d, hd⟩ := Classical.axiomOfChoice coeff
  refine ⟨∑ j ∈ range (l+1), p^a * (s:ℤ)^(2-a) * (c:ℤ)^j * (b:ℤ)^(l-j) *
    (-1:ℤ)^(2*m+l-(q+j)) * ((2*m+l).choose (q+j):ℤ) * d (q+j), ?_⟩
  rw [block27, mul_sum, sum_mul, Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ l := Nat.le_of_lt_succ (mem_range.mp hj)
  have bp : (b:ℝ)^l = (b:ℝ)^j * (b:ℝ)^(l-j) := by rw [← pow_add, Nat.add_sub_of_le hj']
  have sp : (s:ℝ)^2 = (s:ℝ)^a * (s:ℝ)^(2-a) := by rw [← pow_add, Nat.add_sub_of_le ha]
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  rw [hd]
  push_cast
  rw [hcx, mul_pow, div_pow, bp, sp]
  field_simp

theorem clear27 (m l b c s : ℕ) (p : ℤ) (x : ℝ) (hl : l+1 ≤ m) (hs : 1 ≤ s)
    (hcx : (c:ℝ) = b*(1+x)) :
    ∃ z : ℤ, (block27 m l 0 (1+x) + ((p:ℝ)/s) * block27 m l m (1+x) +
      ((p:ℝ)/s)^2 * block27 m l (2*m) (1+x)) * ((b:ℝ)^l*s^2) =
        ((m-l-1).factorial:ℝ)^2 * z := by
  obtain ⟨z₀, h₀⟩ := clear_block27 m l b c s 0 0 p x hl hs hcx (by omega)
  obtain ⟨z₁, h₁⟩ := clear_block27 m l b c s m 1 p x hl hs hcx (by omega)
  obtain ⟨z₂, h₂⟩ := clear_block27 m l b c s (2*m) 2 p x hl hs hcx le_rfl
  rw [pow_zero, one_mul] at h₀
  rw [pow_one] at h₁
  exact ⟨z₀+z₁+z₂, by rw [add_mul, add_mul, h₀, h₁, h₂, Int.cast_add, Int.cast_add,
    mul_add, mul_add]⟩

end Pade

/-!
The left and right blocks come from the same beta moments. Their integrands
differ only in the last factor, which is bounded by (t-uv)^l in both cases.
-/
noncomputable section
namespace Pade
open Finset

private theorem outer_left27 (m l : ℕ) (t : ℝ) (hl : l+1 ≤ m) :
    block27 m l 0 t =
    ((2*m+l).factorial:ℝ)/(l.factorial:ℝ)^3 * betaBlock m l t 1 := by
  unfold block27 betaBlock
  rw [← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ l := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.zero_add, mul_assoc (t^(l-j) * _), left_coeff27 m l j hl h,
    show 2*m+l-(l-j)=2*m+j by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  ring

private theorem outer_right27 (m l : ℕ) (t : ℝ) (hl : l+1 ≤ m) :
    block27 m l (2*m) t =
    ((2*m+l).factorial:ℝ)/(l.factorial:ℝ)^3 * betaBlock m l (-1) (-t) := by
  unfold block27 betaBlock
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ l := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [mul_assoc (t^j * _), right_coeff27 m l j hl h, show 2*m+l-(2*m+j)=l-j by omega, neg_neg]
  ring

private theorem outer_bound27 (m l : ℕ) (t a b : ℝ) (hm : 96 ≤ m)
    (hl : 100*l ≤ 64*(m-1)) (ht : 1 ≤ t) (ht' : t ≤ 30/29)
    (fac : ((2*m+l).factorial:ℝ)/(l.factorial:ℝ)^3 ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * (3*m*27^l))
    (h : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → |a-b*z| ≤ t-z) :
    |((2*m+l).factorial:ℝ)/(l.factorial:ℝ)^3 * betaBlock m l a b| ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * (3*m*(2:ℝ)^((0.095:ℝ)*m)*t^l) := by
  have hb : (27:ℝ)^l * |betaBlock m l a b| ≤ (2:ℝ)^((0.095:ℝ)*m)*t^l := by
    refine beta_bound m l a b _ ?_
    intro u v hu hu' hv hv'
    have hlast := h (u*v) (by positivity) (mul_le_one₀ hu' hv hv')
    have hup := sub_nonneg.mpr hu'
    have hvp := sub_nonneg.mpr hv'
    refine le_trans ?_ (density27_uniform m l u v t hm hl hu hu' hv hv' ht ht')
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hlast l) (by positivity)) (by positivity)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2*m+l).factorial:ℝ)/(l.factorial:ℝ)^3)]
  refine le_trans (mul_le_mul_of_nonneg_right fac (abs_nonneg _)) ?_
  let D := ((2*m+l).descFactorial (2*(m-l-1)):ℝ)
  calc
    _ = D*(3*(m:ℝ)) * ((27:ℝ)^l * |betaBlock m l a b|) := by unfold D; ring
    _ ≤ D*(3*(m:ℝ)) * ((2:ℝ)^((0.095:ℝ)*m)*t^l) :=
        mul_le_mul_of_nonneg_left hb (by unfold D; positivity)
    _ = _ := by unfold D; ring

/-- Uniform outer-block bounds by integration of a single majorant. -/
theorem outer27_uniform (m l : ℕ) (t : ℝ) (hm : 96 ≤ m) (hl : 100*l ≤ 64*(m-1))
    (ht : 1 ≤ t) (ht' : t ≤ 30/29)
    (fac : ((2*m+l).factorial:ℝ)/(l.factorial:ℝ)^3 ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * (3*m*27^l)) :
    |block27 m l 0 t| ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * (3*m*(2:ℝ)^((0.095:ℝ)*m)*t^l) ∧
    |block27 m l (2*m) t| ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * (3*m*(2:ℝ)^((0.095:ℝ)*m)*t^l) := by
  have h : l+1 ≤ m := by omega
  rw [outer_left27 m l t h, outer_right27 m l t h]
  constructor
  · apply outer_bound27 m l t _ _ hm hl ht ht' fac
    intro z _ hz
    rw [one_mul, abs_of_nonneg (sub_nonneg.mpr (hz.trans ht))]
  · apply outer_bound27 m l t _ _ hm hl ht ht' fac
    intro z hz hz'
    rw [abs_le]
    constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1+z by linarith)]
    · linarith only [mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ 1+t by linarith)]

theorem outer27 (m l : ℕ) (t : ℝ) (hm : 96 ≤ m) (hl : 100*l ≤ 64*(m-1))
    (ht : 1 ≤ t) (ht' : t ≤ 754/729)
    (fac : ((2*m+l).factorial:ℝ)/(l.factorial:ℝ)^3 ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * (3*m*27^l)) :
    |block27 m l 0 t| ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * (3*m*(2:ℝ)^((0.095:ℝ)*m)*t^l) ∧
    |block27 m l (2*m) t| ≤
      ((2*m+l).descFactorial (2*(m-l-1)):ℝ) * (3*m*(2:ℝ)^((0.095:ℝ)*m)*t^l) :=
  outer27_uniform m l t hm hl ht (ht'.trans (by norm_num)) fac

end Pade
end

/-!
Degree choice for the three-block approximation at k ≥ 27.
Write B = log₂ b and X = −log₂ x. The degree l is the largest integer
with (3l+2)X ≤ 0.958 Bm. The two bounds below control the denominator
after substitution and the error from the two outer groups.
-/

namespace Pade
open Real

/-- At the least exponent, a quadratic in B and X is already negative.
Products of the four domain inequalities certify this uniformly. -/
private theorem endpoint27 (B X m : ℝ) (hb : 9.5 ≤ B) (hx : 4.86 ≤ X)
    (hl : X ≤ B) (hu : B ≤ 2*X) (hm : 96 ≤ m) :
    X*(1.04 - 2*B + 9*X) + m*(17.148*X - 0.958*B*(3*X-B+4.252)) < 0 := by
  let R := X*(1.04 - 2*B + 9*X)
  let K := 17.148*X - 0.958*B*(3*X-B+4.252)
  have hr : 0 ≤ R := mul_nonneg (by linarith) (by linarith)
  have he : R + 96*K < 0 := by
    unfold R K
    linarith only [hx, hu, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hl),
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hx)]
  have hk : K < 0 := by linarith only [he,hr]
  exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonpos_right hm hk.le) R) he

private theorem degree27 (m B X : ℝ) (hm : 96 ≤ m) (hb : 9.5 ≤ B)
    (hx : 4.86 ≤ X) (hl : X ≤ B) (hu : B ≤ 2*X) :
    ∃ l : ℕ, (l:ℝ)+1 ≤ m ∧ 100*(l:ℝ) ≤ 64*(m-1) ∧ 21 ≤ m-l-1 ∧
      1 + (2*m+l)*2.808 - 3 - (3*(l:ℝ)+2)*2.32 + (m-l-1)/10 +
        ((l:ℝ)+1)*B - (3*(l:ℝ)+2)*X < 0 ∧
      0.115*m + (m+l)*0.05 + 0.095*m - (m-1)*B + (3*(l:ℝ)+2)*X < 0 := by
  let y := (0.958*B*m-2*X)/(3*X)
  let l := ⌊y⌋₊
  have hp : 0 < 3*X := by linarith
  have mp : 0 ≤ m := by linarith
  have hpos : 0 ≤ y := div_nonneg
    (by linarith only [hl,hb,mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ B)]) hp.le
  have lo : (3*(l:ℝ)+2)*X ≤ 0.958*B*m := by
    have e := (le_div_iff₀ hp).mp (Nat.floor_le hpos)
    unfold l y
    linarith only [e]
  have hi : 0.958*B*m < (3*(l:ℝ)+5)*X := by
    have e := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one y)
    unfold l
    linarith only [e]
  have cap : 3*(l:ℝ)+2 ≤ 1.916*m := by
    apply le_of_mul_le_mul_right _ (show 0 < X by linarith)
    linarith only [lo,mul_le_mul_of_nonneg_right hu mp]
  refine ⟨l, by linarith, by linarith, by linarith, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_right _ hp.le
    have gap := mul_lt_mul_of_pos_right hi (show 0 < 3*X-B+4.252 by linarith)
    linarith only [gap, endpoint27 B X m hb hx hl hu hm]
  · linarith only [lo,cap,hb,hm,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hm)]

/-- Bound log₂(18m) by the tangent line at m = 96. -/
private theorem log18_bound (m : ℝ) (hm : 96 ≤ m) :
    log (18*m) ≤ 0.115*m*log 2 := by
  have mp : 0 < m := by linarith
  have ht := log_le_sub_one_of_pos (by positivity : 0 < (18*m)/1728)
  rw [log_div (by positivity) (by positivity)] at ht
  have h := log_le_log (by norm_num : (0:ℝ) < 1728) (by norm_num : (1728:ℝ) ≤ 2^11)
  rw [log_pow, Nat.cast_ofNat] at h
  linarith only [h,ht,hm,log_two_lt_d9,mul_le_mul_of_nonneg_left log_two_gt_d9.le mp.le]

private theorem constants27 :
    log 7 ≤ 2.808*log 2 ∧ 2.32*log 2 ≤ log 5 ∧ log 8 = 3*log 2 := by
  have h₁ := log_le_log (by positivity : 0 < (7:ℝ)^52)
    (by norm_num : (7:ℝ)^52 ≤ 2^146)
  have h₂ := log_le_log (by positivity : (0:ℝ) < 2^58)
    (by norm_num : (2:ℝ)^58 ≤ 5^25)
  rw [log_pow, log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h₁ h₂
  refine ⟨by linarith only [h₁, log_two_gt_d9], by linarith only [h₂], ?_⟩
  rw [show (8:ℝ) = 2^3 by norm_num, log_pow, Nat.cast_ofNat]

private theorem lower27 {b x : ℝ} (hb : 730 ≤ b) (hx : 0 < x)
    (hx' : x ≤ 25/729) :
    9.5 * log 2 ≤ log b ∧ 4.86 * log 2 ≤ -log x ∧ log (1+x) ≤ 0.05 * log 2 := by
  have bp : 0 < b := by linarith
  have b2 : (2:ℝ)^19 ≤ b^2 := by nlinarith only [hb]
  have h := log_le_log (by positivity) b2
  rw [log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at h
  have hs := log_le_log hx hx'
  rw [log_div (by positivity) (by positivity)] at hs
  have hw := log_le_log (by positivity : 0 < (2:ℝ)^243 * 25^50)
    (by norm_num : (2:ℝ)^243 * 25^50 ≤ 729^50)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
    Nat.cast_ofNat,Nat.cast_ofNat] at hw
  refine ⟨by linarith only [h], by linarith only [hw,hs], ?_⟩
  linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+x), hx', log_two_gt_d9]

/-- Simultaneous quantitative bounds for the corrected spacing problem. -/
theorem sizes27 (m : ℕ) (b x s : ℝ) (hm : 96 ≤ m) (hb : 730 ≤ b)
    (hs : 1 ≤ s) (hsb : s^2 ≤ b) (hx : 0 < x) (hxb : b*x^2 ≤ 1) (hl : 1 ≤ b*x)
    (hx' : x ≤ 25/729) :
    ∃ l : ℕ, l+1 ≤ m ∧ 100*l ≤ 64*(m-1) ∧ 21 ≤ m-l-1 ∧
      ((7:ℝ)^(2*m+l)/(8*5^(3*l+2))) * x^(3*l+2) * (1+x)^(2*(m-l-1)) * (b^l*s^2) < 1/2 ∧
      18*(m:ℝ)*(1/b^(m-1))*(1+x)^(m+l)*(2:ℝ)^((0.095:ℝ)*m) < x^(3*l+2) := by
  have bp : 0 < b := by linarith
  have sp : 0 < s := by linarith
  have mp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have lp : 0 < log 2 := by linarith only [log_two_gt_d9]
  obtain ⟨hb',hx₀,ht⟩ := lower27 hb hx hx'
  have lh : log b + 2*log x ≤ 0 := by
    have h := log_le_log (by positivity : 0 < b*x^2) hxb
    rwa [log_mul bp.ne' (by positivity), log_pow, Nat.cast_ofNat, log_one] at h
  have ll : 0 ≤ log b + log x := by rwa [← log_mul bp.ne' hx.ne', log_nonneg_iff (by positivity)]
  let B := log b / log 2
  let X := -log x / log 2
  have eb : B * log 2 = log b := div_mul_cancel₀ _ lp.ne'
  have ex : X * log 2 = -log x := div_mul_cancel₀ _ lp.ne'
  obtain ⟨l,hlt,hcap,hw,hu,hd⟩ := degree27 m B X (by exact_mod_cast hm)
    (by apply le_of_mul_le_mul_right _ lp; linarith only [hb',eb])
    (by apply le_of_mul_le_mul_right _ lp; linarith only [hx₀,ex])
    (by apply le_of_mul_le_mul_right _ lp; linarith only [ll,eb,ex])
    (by apply le_of_mul_le_mul_right _ lp; linarith only [lh,eb,ex])
  have hm' : l+1 ≤ m := by exact_mod_cast hlt
  have hw' : 21 ≤ m-l-1 := by
    have h : 21 + l + 1 ≤ m := by
      exact_mod_cast (show 21 + (l:ℝ) + 1 ≤ m by linarith only [hw])
    omega
  have hc : 100*l ≤ 64*(m-1) := by
    have h : 100*l+64 ≤ 64*m := by
      exact_mod_cast (show 100*(l:ℝ)+64 ≤ 64*m by linarith only [hcap])
    omega
  refine ⟨l,hm',hc,hw',?_,?_⟩
  · have hup := mul_neg_of_neg_of_pos hu lp
    rw [sub_mul _ _ (log 2), add_mul _ _ (log 2),mul_assoc _ B,mul_assoc _ X,eb,ex] at hup
    have hsb' := log_le_log (by positivity : 0 < s^2) hsb
    rw [log_pow, Nat.cast_ofNat] at hsb'
    obtain ⟨h7,h5,h8⟩ := constants27
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_one,h8,
      log_pow,log_pow,log_pow,log_pow,log_pow,log_pow]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ m-l),Nat.cast_sub (by omega : l ≤ m),Nat.cast_one]
    linarith only [hup,hsb',
      mul_le_mul_of_nonneg_left h7 (by positivity : (0:ℝ) ≤ 2*(m:ℝ)+l),
      mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ 3*(l:ℝ)+2),
      mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 2*((m:ℝ)-l-1) by linarith only [hw])]
  · have hlo := mul_neg_of_neg_of_pos hd lp
    rw [add_mul _ _ (log 2),sub_mul _ _ (log 2),mul_assoc _ B,mul_assoc _ X,eb,ex] at hlo
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_one,log_pow,log_pow,log_pow, Real.log_rpow (by positivity)]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
    linarith only [hlo,log18_bound m (by exact_mod_cast hm),
      mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ (m:ℝ)+l)]

end Pade

namespace Pade

/-- Eliminate the middle coefficient G before estimating the substitution error.
A perturbation of size less than the positive value P cannot move P*T to an
integer multiple of W when P*T lies strictly below W/2. -/
theorem perturb27 (A G C U V ε D X W T K : ℝ) (z : ℤ)
    (hU : 1 ≤ U) (hv : |U-V| ≤ ε) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hd : 0 < D) (hx : 0 < X) (hw : 0 < W) (ht : 0 < T) (hk : 0 ≤ K)
    (ha : |A| ≤ D*K) (hc : |C| ≤ D*K)
    (hl : D*X ≤ A+U*G+U^2*C) (hh : (A+U*G+U^2*C)*T < W/2)
    (err : 6*ε*U*K < X) (hz : (A+V*G+V^2*C)*T = W*z) : False := by
  let P := A+U*G+U^2*C
  let Q := A+V*G+V^2*C
  change D*X ≤ P at hl
  change P*T < W/2 at hh
  change Q*T = W*z at hz
  have hp : 0 < P := (mul_pos hd hx).trans_le hl
  have hu : 0 < U := by linarith only [hU]
  have hV : |V| ≤ 2*U := by
    obtain ⟨hl',hu'⟩ := abs_le.mp hv
    exact abs_le.mpr ⟨by linarith only [hu',hU,he'], by linarith only [hl',hU,he']⟩
  have elimG : U*(Q-P) = (V-U)*(P-A+U*V*C) := by
    unfold P Q
    ring
  have bound : |P-A+U*V*C| ≤ P + 3*U^2*(D*K) := by
    calc
      _ ≤ |P-A| + |U*V*C| := abs_add_le _ _
      _ ≤ |P| + |A| + |U*V*C| := add_le_add_left (abs_sub _ _) _
      _ ≤ P + D*K + U*(2*U)*(D*K) := by
        rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hu]
        gcongr
      _ ≤ _ := by
        have hsq : 1 ≤ U^2 := one_le_pow₀ hU
        linarith only [mul_le_mul_of_nonneg_right hsq (mul_nonneg hd.le hk)]
  have loss : ε*(P + 3*U^2*(D*K)) < U*P := by
    linarith only [mul_lt_mul_of_pos_left err (mul_pos hu hd),
      mul_le_mul_of_nonneg_right he' hp.le, mul_le_mul_of_nonneg_right hU hp.le,
      mul_le_mul_of_nonneg_left hl hu.le]
  have close : |Q-P| < P := by
    apply lt_of_mul_lt_mul_left _ hu.le
    calc
      U*|Q-P| = |U*(Q-P)| := by rw [abs_mul,abs_of_pos hu]
      _ = |U-V| * |P-A+U*V*C| := by rw [elimG,abs_mul,abs_sub_comm V U]
      _ ≤ ε*(P + 3*U^2*(D*K)) := mul_le_mul hv bound (abs_nonneg _) he.le
      _ < U*P := loss
  obtain ⟨hlo,hhi⟩ := abs_lt.mp close
  have hq : 0 < Q := by linarith only [hlo]
  have hq' := mul_lt_mul_of_pos_right (show Q < 2*P by linarith only [hhi]) ht
  have hz0 : (0:ℝ) < z := pos_of_mul_pos_right (hz ▸ mul_pos hq ht) hw.le
  have hz1 : (z:ℝ) < 1 := by
    apply lt_of_mul_lt_mul_left _ hw.le
    linarith only [hz,hq',hh]
  have : 0 < z := by exact_mod_cast hz0
  have : z < 1 := by exact_mod_cast hz1
  omega

end Pade

namespace Pade

/-- Rational approximation in the range needed for corrected spacing. -/
def Gap27 : Prop :=
  ∀ (m b c s : ℕ) (p : ℤ), 96 ≤ m → 730 ≤ b → b < c → 1 ≤ s →
    s^2 ≤ b → c-b ≤ s → 729*(c-b) ≤ 25*b →
    (1:ℝ)/(b:ℝ)^(m-1) < |((c:ℝ)/b)^m-(p:ℝ)/s|

/-- At the two extreme offsets, reducing the difference of the powers modulo
k² rules out a spacing violation regardless of the size of the exponents. -/
private theorem extremes27 {k b c L m : ℕ} (hk : 27 ≤ k) (hb : b = k^2+1)
    (hc : c = k^2+k) (hm : 2 ≤ m)
    (h₁ : k*c^m+b < b^L+c/k+k) (h₂ : b^L+c/k < k*c^m+b+k) : False := by
  have kp : 0 < k := by omega
  have hdiv : c/k = k+1 := by
    rw [hc, pow_two, ← Nat.succ_mul, Nat.mul_div_cancel _ kp]
  have hsq : 2*k+1 < k^2 := by nlinarith
  let d := b^L-k*c^m
  have hlo : 1 < d := by unfold d; omega
  have hhi : d < k^2 := by unfold d; omega
  have hdvd : k^2 ∣ k*c^m := by
    rw [pow_two]
    apply Nat.mul_dvd_mul_left
    have e : k ∣ c := by rw [hc, pow_two, ← Nat.succ_mul]; exact Nat.dvd_mul_left _ _
    exact e.trans (dvd_pow_self _ (by omega))
  have he : b^L % k^2 = 1 := by
    rw [Nat.pow_mod, hb, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : 1 < k^2), one_pow, Nat.mod_eq_of_lt (by omega)]
  have he' : b^L % k^2 = d := by
    rw [show b^L = d+k*c^m by unfold d; omega, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hhi]
  omega

/-- Below exponent 96, the ratio raised to the exponent is at most 27. -/
private theorem short27 {m b c : ℕ} (hm : m < 96) (hx : 729*(c-b) ≤ 25*b) :
    c^m ≤ 27*b^m := by
  have hratio : 754^m ≤ 27*729^m := by
    have hp := Nat.pow_le_pow_left (by decide : 729 ≤ 754) (95-m)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 729^(95-m) by positivity)
    rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : m ≤ 95)]
    refine le_trans (Nat.mul_le_mul_left _ hp) ?_
    rw [← pow_add, Nat.add_sub_of_le (by omega : m ≤ 95)]
    decide +kernel
  have hpow := Nat.pow_le_pow_left (show 729*c ≤ 754*b by omega) m
  rw [mul_pow, mul_pow] at hpow
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 729^m by positivity)
  exact hpow.trans ((Nat.mul_le_mul_right _ hratio).trans (by ring_nf; exact le_rfl))

private theorem clearGap27 {m b c s p : ℕ} (hm : 2 ≤ m) (hb : 0 < b) (hs : 0 < s)
    (h : (1:ℝ)/(b:ℝ)^(m-1) < |((c:ℝ)/b)^m-(p:ℝ)/s|) :
    (s:ℝ)*b < |(s:ℝ)*c^m-(p:ℝ)*b^m| := by
  have bp : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have sp : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have eb : (b:ℝ)^m = (b:ℝ)^(m-1)*b := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  calc
    _ = (1:ℝ)/(b:ℝ)^(m-1) * ((b:ℝ)^m*s) := by
      rw [eb]
      field_simp
    _ < _ := by
      apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right h (by positivity : 0 < (b:ℝ)^m*(s:ℝ)))
      rw [← abs_of_pos (by positivity : 0 < (b:ℝ)^m*(s:ℝ)), ← abs_mul, sub_mul, div_pow]
      congr 1
      field_simp

/-- Corrected spacing at k ≥ 27 follows from the indicated approximation
theorem. The short range only needs the second exponent to be at least two. -/
theorem large27 (gap : Gap27) {k r s b c L m : ℕ} (hk : 27 ≤ k) (hr : 1 ≤ r)
    (hrs : r < s) (hs : s ≤ k) (hb : b = k^2+r) (hc : c = k^2+s)
    (hm : 2 ≤ m) (hL : m < L) :
    r*b^L+c/s+k ≤ s*c^m+b/r ∨ s*c^m+b/r+k ≤ r*b^L+c/s := by
  by_contra! h
  have hd : c-b+2 ≤ k := by
    by_contra! hn
    have hr' : r = 1 := by omega
    have hs' : s = k := by omega
    rw [hr', hs', Nat.div_one, one_mul] at h
    exact extremes27 hk (by omega) (by omega) hm h.1 h.2
  have hsize : 730 ≤ b := by
    have := Nat.pow_le_pow_left hk 2
    omega
  have hkb : 2*k < b := by nlinarith only [hk, hr, hb]
  have hratio : 729*(c-b) ≤ 25*b := by
    have hprod := Nat.mul_le_mul_right k hk
    nlinarith only [hd, hb, hr, hk, hprod]
  let p := r*b^(L-m)
  have he : p*b^m = r*b^L := by
    rw [show p = r*b^(L-m) from rfl, Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hL.le]
  have hbr := Nat.div_le_self b r
  have hcs := Nat.div_le_self c s
  have hbr0 : 0 ≤ b/r := Nat.zero_le _
  have hcs0 : 0 ≤ c/s := Nat.zero_le _
  have hup : p*b^m < s*c^m+b+k := by omega
  by_cases hm' : 96 ≤ m
  · have hsb : s^2 ≤ b := (Nat.pow_le_pow_left hs 2).trans (by omega)
    have hg := gap m b c s p hm' hsize (by omega) (by omega) hsb (by omega) hratio
    rw [Int.cast_natCast] at hg
    have hw := clearGap27 hm (by omega) (by omega) hg
    apply (not_le.mpr hw)
    have htwo : 2*b ≤ s*b := Nat.mul_le_mul_right _ (by omega)
    have hlow : s*c^m ≤ p*b^m+s*b := by omega
    have hhigh : p*b^m ≤ s*c^m+s*b := by omega
    have h₁ : (s:ℝ)*c^m ≤ (p:ℝ)*b^m+s*b := by exact_mod_cast hlow
    have h₂ : (p:ℝ)*b^m ≤ (s:ℝ)*c^m+s*b := by exact_mod_cast hhigh
    exact abs_sub_le_iff.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩
  · have hp : b ≤ p := (Nat.le_self_pow (by omega : L-m ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ hr)
    have hsmall := short27 (by omega : m < 96) hratio
    have hpower : b+k ≤ b^m := (show b+k ≤ b^2 by nlinarith).trans
      (Nat.pow_le_pow_right (by omega) hm)
    have hmul : s*27+1 ≤ p := by
      have hsk := Nat.mul_le_mul hs hk
      rw [← pow_two] at hsk
      omega
    have hbound : s*c^m+b^m ≤ p*b^m := by
      calc
        _ ≤ s*(27*b^m)+b^m := Nat.add_le_add_right (Nat.mul_le_mul_left s hsmall) _
        _ = (s*27+1)*b^m := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hmul
    omega

end Pade

/-!
The substitution in the three blocks gives an integer after scaling.
The middle block cancels from the error estimate, and the two outer
blocks are controlled by beta integrals.
-/
noncomputable section
namespace Pade

private theorem relative27 (b c s : ℕ) (hb : 730 ≤ b) (hbc : b < c)
    (hsb : s^2 ≤ b) (hd : c-b ≤ s) (hx : 729*(c-b) ≤ 25*b) :
    ∃ x : ℝ, (c:ℝ)=b*(1+x) ∧ 0 < x ∧ (b:ℝ)*x^2 ≤ 1 ∧ x ≤ 25/729 ∧ 1 ≤ (b:ℝ)*x := by
  have bp : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  let d := ((c-b:ℕ):ℝ)
  have dp : 0 < d := Nat.cast_pos.mpr (by omega)
  have ds : d^2 ≤ (b:ℝ) := by
    unfold d
    exact_mod_cast (show (c-b)^2 ≤ b from (Nat.pow_le_pow_left hd 2).trans hsb)
  refine ⟨d/b,?_,div_pos dp bp,?_,?_,?_⟩
  · rw [mul_add,mul_one,mul_div_cancel₀ _ bp.ne',show d = (c:ℝ)-b from Nat.cast_sub hbc.le]
    ring
  · rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul,pow_two (b:ℝ)]
    exact mul_le_mul_of_nonneg_left ds bp.le
  · rw [div_le_div_iff₀ bp (by norm_num : (0:ℝ) < 729),mul_comm d]
    unfold d
    exact_mod_cast hx
  · rw [mul_div_cancel₀ _ bp.ne']
    unfold d
    exact_mod_cast (show 1 ≤ c-b by omega)

private theorem half27 (m b : ℕ) (hm : 96 ≤ m) (hb : 730 ≤ b) :
    (1:ℝ)/(b:ℝ)^(m-1) ≤ 1/2 := by
  have h : 2 ≤ b^(m-1) :=
    (show 2 ≤ b by omega).trans (Nat.le_self_pow (by omega : m-1 ≠ 0) _)
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)

set_option maxHeartbeats 1200000 in
/-- Uniform rational separation at the exact precision needed for k ≥ 27. -/
theorem gap27 : Gap27 := by
  intro m b c s p hm hb hbc hs hsb hd hx
  obtain ⟨x,hcx,hxp,hxb,hx',hl⟩ := relative27 b c s hb hbc hsb hd hx
  have bp : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  have sp : (0:ℝ) < s := Nat.cast_pos.mpr hs
  obtain ⟨l,hlt,hdeg,hw,hsize,herr⟩ := sizes27 m b x s hm (by exact_mod_cast hb)
    (by exact_mod_cast hs) (by exact_mod_cast hsb) hxp hxb hl hx'
  have hc := factbound27 (2*m+l) (m-l-1) (by omega) hw
  rw [show 2*m+l-2*(m-l-1)=3*l+2 by omega] at hc
  have ht : 1 ≤ 1+x := by linarith
  obtain ⟨left,right⟩ := outer27 m l (1+x) hm hdeg ht (by linarith)
    (outer_factor27 m l hm hdeg)
  have hF := holes_estimate m l x hxp hlt
  rw [groups27 m l x hlt] at hF
  obtain ⟨z,hz⟩ := clear27 m l b c s p x hlt hs hcx
  by_contra! h
  rw [hcx, mul_div_cancel_left₀ _ bp.ne'] at h
  let D := ((2*m+l).descFactorial (2*(m-l-1)):ℝ)
  let W := (Nat.factorial (m-l-1):ℝ)^2
  let T := (b:ℝ)^l * (s:ℝ)^2
  let R := (7:ℝ)^(2*m+l)/(8*5^(3*l+2))
  have Dp : 0 < D := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have Wp : 0 < W := pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) 2
  have Tp : 0 < T := by unfold T; positivity
  refine perturb27 _ _ _ _ _ _ D _ W T _ z (one_le_pow₀ ht) h
    (by positivity) (half27 m b hm hb) Dp (by positivity) Wp Tp
    (by positivity) left right hF.1 ?_ ?_ hz
  · calc
      _ ≤ D * x^(3*l+2) * (1+x)^(2*(m-l-1)) * T :=
        mul_le_mul_of_nonneg_right hF.2 Tp.le
      _ ≤ R * W * x^(3*l+2) * (1+x)^(2*(m-l-1)) * T := by
        have hdc : D ≤ R * W := hc
        gcongr
      _ = W * (R * x^(3*l+2) * (1+x)^(2*(m-l-1)) * T) := by ring
      _ < W / 2 := by rw [div_eq_mul_one_div]; exact mul_lt_mul_of_pos_left hsize Wp
  · rw [pow_add] at herr
    convert herr using 1
    ring

end Pade
end

/-!
For a divisor p of b the equation x a^L − y b^m = D forces
(x a^L)^z ≡ D^z modulo p. A direct period check makes the left
side depend only on L modulo 60. The choice of p and z is a heuristic.
Every required divisibility, period and mismatch is checked.
-/

namespace Close
def M : ℕ := 6814407600
end Close

namespace CRT

def res (a : ℤ) (p : ℕ) := (a % p).toNat

def mismatch (a b x i : ℕ) (D : ℤ) (p z : ℕ) : Bool :=
  (b%p == 0) && (a^(60*z)%p == 1%p) && !((x*a^i)^z%p == (res D p)^z%p)

/-- Strip small factors shared with the period modulus. Squaring M
accounts for repeated factors, for example 3³ in 459. -/
def direct (a b x i : ℕ) (D : ℤ) : Bool :=
  let p := Nat.minFac (b / Nat.gcd b (Close.M^2))
  mismatch a b x i D p ((p-1)/Nat.gcd (p-1) 60)

def check (k r s i j : ℕ) (D : ℤ) : Bool :=
  direct (k^2+r) (k^2+s) r i D || direct (k^2+s) (k^2+r) s j (-D)

theorem basic_res {a b x y L m p : ℕ} {D : ℤ} (hm : 2 ≤ m)
    (hb : b%p=0) (he : (x:ℤ)*a^L - (y:ℤ)*b^m = D) :
    (x*a^L)%p = res D p := by
  have hd : p ∣ b := Nat.dvd_of_mod_eq_zero hb
  have hv : y*b^m%p = 0 := Nat.mod_eq_zero_of_dvd
    (hd.trans ((dvd_pow_self b (by omega : m ≠ 0)).trans (Nat.dvd_mul_left _ y)))
  have he' : (↑(x*a^L:ℕ):ℤ) - ↑(y*b^m:ℕ) = D := by
    simpa only [Int.natCast_mul,Int.natCast_pow] using he
  unfold res
  rw [← he', Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, hv, Int.natCast_zero,
      sub_zero, ← Int.natCast_emod, Nat.mod_mod, Int.toNat_natCast]

theorem mismatch_false {a b x y i L m p z : ℕ} {D : ℤ}
    (h : mismatch a b x i D p z = true) (hm : 2 ≤ m)
    (hi : L%60=i) (he : (x:ℤ)*a^L - (y:ℤ)*b^m = D) : False := by
  simp only [mismatch, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at h
  obtain ⟨⟨hb, ha⟩, hne⟩ := h
  have hper : a^(60*z) ≡ 1 [MOD p] := ha
  have hstep := (hper.pow (L/60)).mul_left ((x*a^i)^z)
  rw [one_pow, mul_one, ← pow_mul, Nat.mul_assoc 60 z, Nat.mul_comm z (L/60),
    ← Nat.mul_assoc, pow_mul a (60*(L/60)), ← mul_pow, Nat.mul_assoc x, ← pow_add,
    ← hi, Nat.mod_add_div] at hstep
  apply hne
  rw [← hi, ← hstep, Nat.pow_mod, basic_res hm hb he]

theorem kill {L m : ℕ} (k r s i j : ℕ) (D : ℤ)
    (ok : check k r s i j D = true)
    (hL : 2 ≤ L) (hm : 2 ≤ m) (hi : L % 60 = i) (hj : m % 60 = j)
    (eq : (r:ℤ)*(↑(k^2+r:ℕ):ℤ)^L - (s:ℤ)*(↑(k^2+s:ℕ):ℤ)^m = D) : False := by
  simp only [check, direct, Bool.or_eq_true] at ok
  rcases ok with h|h
  · exact mismatch_false h hm hi eq
  · exact mismatch_false h hL hj (by rw [← eq, neg_sub])

end CRT

/-!
Generic finite verification with a sorted index list.
Equality of two bit masks proves coverage.
Adjacent order lets each inner scan stop at the first key too large.
A verified row handles both orientations of each distinct close pair.
-/
namespace Sieve

def mask : List Nat → Nat
  | [] => 0
  | i::xs => (1 <<< i) ||| mask xs

def headOK (key : Nat → Nat) (i : Nat) : List Nat → Bool
  | [] => true
  | j::_ => Nat.ble (key i) (key j)

def ordered (key : Nat → Nat) : List Nat → Bool
  | [] => true
  | i::xs => headOK key i xs && ordered key xs

def scan (k : Nat) (key : Nat → Nat) (test : Nat → Nat → Bool) (i : Nat) :
    List Nat → Bool
  | [] => true
  | j::xs =>
    bif Nat.ble (key j) (key i + k) then
      (test i j && test j i) && scan k key test i xs
    else true

def scans (k : Nat) (key : Nat → Nat) (test : Nat → Nat → Bool) :
    List Nat → Bool
  | [] => true
  | i::xs => scan k key test i xs && scans k key test xs

variable {n k i j : ℕ} {key : ℕ → ℕ} {test : ℕ → ℕ → Bool} {xs : List ℕ}

theorem mem_mask (h : (mask xs).testBit i = true) : i ∈ xs := by
  induction xs with
  | nil => simp [mask] at h
  | cons j xs ih =>
    rw [mask,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_iff] at h
    rcases h with e|e
    · exact List.mem_cons.mpr (.inl e.symm)
    · exact List.mem_cons.mpr (.inr (ih e))

theorem covered (h : mask xs = (1 <<< n)-1) (hi : i < n) : i ∈ xs := by
  apply mem_mask
  rw [h,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

theorem lower (h : ordered key xs = true) (hh : headOK key i xs = true)
    (hj : j ∈ xs) : key i ≤ key j := by
  induction xs generalizing i with
  | nil => simp at hj
  | cons a xs ih =>
    rw [headOK,Nat.ble_eq] at hh
    rw [ordered,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hj with e|e
    · exact e.symm ▸ hh
    · exact Nat.le_trans hh (ih h.2 h.1 e)

theorem scanned (ho : ordered key xs = true) (hs : scan k key test i xs = true)
    (hj : j ∈ xs) (hc : key j ≤ key i + k) :
    test i j = true ∧ test j i = true := by
  induction xs with
  | nil => simp at hj
  | cons a xs ih =>
    rw [ordered,Bool.and_eq_true] at ho
    have ha : key a ≤ key i + k := by
      rcases List.mem_cons.mp hj with e|e
      · exact e ▸ hc
      · exact Nat.le_trans (lower ho.2 ho.1 e) hc
    rw [scan,Nat.ble_eq.mpr ha] at hs
    change (test i a && test a i && scan k key test i xs) = true at hs
    rw [Bool.and_eq_true,Bool.and_eq_true] at hs
    rcases List.mem_cons.mp hj with e|e
    · exact e.symm ▸ hs.1
    · exact ih ho.2 hs.2 e

theorem all_close (ho : ordered key xs = true) (hs : scans k key test xs = true)
    (hi : i ∈ xs) (hj : j ∈ xs) (hne : i ≠ j)
    (hclose : Nat.dist (key i) (key j) ≤ k) : test i j = true := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    rw [ordered,Bool.and_eq_true] at ho
    rw [scans,Bool.and_eq_true] at hs
    unfold Nat.dist at hclose
    rcases List.mem_cons.mp hi with ei|ei
    · subst a
      have hh := (List.mem_cons.mp hj).resolve_left (Ne.symm hne)
      exact (scanned ho.2 hs.1 hh (by omega)).1
    rcases List.mem_cons.mp hj with ej|ej
    · subst a
      exact (scanned ho.2 hs.1 ei (by omega)).2
    exact ih ho.2 hs.2 ei ej

end Sieve
/-!
Comparison sorting only suggests the index order. Kernel-checked scans
then verify the coverage, the order and every required close pair.
The merge fuel and sort key need no correctness hypotheses.
-/
namespace Sieve

def verifyPlain (n k : Nat) (key : Nat → Nat) (test : Nat → Nat → Bool) (xs : List Nat) : Bool :=
  Nat.beq (mask xs) ((1 <<< n)-1) && ordered key xs && scans k key test xs

theorem verifyPlain_sound {n k i j : ℕ} {key : ℕ → ℕ} {test : ℕ → ℕ → Bool} {xs : List ℕ}
    (h : verifyPlain n k key test xs = true)
    (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (hclose : Nat.dist (key i) (key j) ≤ k) : test i j = true := by
  rw [verifyPlain,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq] at h
  exact all_close h.1.2 h.2 (covered h.1.1 hi) (covered h.1.1 hj) hne hclose

noncomputable def merge (key : Nat → Nat) := Nat.rec
  (motive := fun _ => List Nat → List Nat → List Nat)
  (fun _ _ => [])
  (fun _ go xs ys =>
    match xs, ys with
    | [], other => other
    | other, [] => other
    | x::xt, y::yt =>
      bif Nat.ble (key x) (key y) then x :: go xt (y::yt)
      else y :: go (x::xt) yt)

noncomputable def propose (key : Nat → Nat) := Nat.rec
  (motive := fun _ => Nat → Nat → List Nat)
  (fun a _ => [a])
  (fun _ go a n =>
    bif Nat.ble n 1 then [a]
    else
      let m := Nat.div n 2
      merge key n (go a m) (go (Nat.add a m) (Nat.sub n m)))

end Sieve
namespace Close
def off (I : ℕ) := Nat.add (Nat.div I 60) 1
def base (k I : ℕ) := k*k + off I
/-- The sort and the verified scan share this arithmetic expression. -/
def residue (k I : ℕ) : ℕ :=
  Nat.mod (Nat.sub (Nat.add (Nat.mul (off I) (Nat.pow (base k I) (Nat.add 60 (I % 60)))) M)
    (Nat.div (base k I) (off I))) M
def key (k I : ℕ) : ℕ :=
  let v := residue k I
  Nat.min v (M - v)

def delta (k I J : ℕ) := (residue k I + M + k - residue k J) % M
def gap (k I J : ℕ) : ℤ :=
  (delta k I J : ℤ) - k + ↑(base k I / off I) - ↑(base k J / off J)
def period (k : ℕ) : ℕ → Bool
  | 0 => true
  | r+1 =>
    let b := k*k + (r+1)
    Nat.beq (b^4 % M) (b^64 % M) && period k r

/-- A close pair matters only if its offsets are increasing and the
centered difference is strictly between −k and k. -/
def test (k I J : ℕ) : Bool :=
  bif Nat.blt (off I) (off J) then
    bif Nat.blt 0 (delta k I J) && Nat.blt (delta k I J) (k+k) then
      CRT.check k (off I) (off J) (I%60) (J%60) (gap k I J)
    else true
  else true

/-- At most 60·26 indices. Eleven levels of bisection suffice.
The scan checks the proposed order and coverage independently. -/
noncomputable def result (k : ℕ) :=
  period k k && Sieve.verifyPlain (60*k) (k-1) (key k) (test k)
    (Sieve.propose (key k) 11 0 (60*k))

def Good (k : ℕ) : Prop := result k = true

def Complete (n : ℕ) : Prop := ∀ k, 2 ≤ k → k < n → Good k

theorem init : Complete 2 := by intro k hk he; omega

theorem nextCase {k : ℕ} (h : Complete k) (e : Good k) : Complete (k+1) := by
  intro i hi hl
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with he|he
  · exact he.symm ▸ e
  · exact h i hi he
end Close

namespace Close

/- Each kernel computation verifies one entire row, including its
period, all phases of each offset, and the direct modular exclusions. -/
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem complete : Complete 27 := by
  iterate 25
    refine nextCase ?_ (by change result _ = true; decide +kernel)
  exact init

end Close

namespace Close
open Trott
variable {k r s b c a L m : ℕ} {x : ℝ}

theorem period_sound {n : ℕ} (h : period k n = true) (hr : 1 ≤ r) (ht : r ≤ n) :
    (k*k+r)^4 ≡ (k*k+r)^64 [MOD M] := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [period, Bool.and_eq_true, Nat.beq_eq] at h
    rcases Nat.eq_or_lt_of_le ht with he|he
    · subst r
      exact h.1
    · exact ih h.2 (by omega)

/-- The stored exponent is always 60 + the phase. The period already
starts at 4, so the same table applies to every block of length at least 4. -/
theorem power_residue (hb : b^4 ≡ b^64 [MOD M]) (hl : 4 ≤ L) :
    b^(60+L%60) ≡ b^L [MOD M] := by
  have step (n : ℕ) (hn : 4 ≤ n) : b^n ≡ b^(n+60) [MOD M] := by
    have e := hb.mul_right (b^(n-4))
    rwa [← pow_add, ← pow_add, show 4+(n-4)=n by omega,
      show 64+(n-4)=n+60 by omega] at e
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases small : L < 60
    · rw [Nat.mod_eq_of_lt small, Nat.add_comm]
      exact (step L hl).symm
    by_cases mid : L < 64
    · rw [show 60+L%60=L by omega]
    have prev := ih (L-60) (by omega) (by omega)
    rw [show (L-60)%60=L%60 by omega] at prev
    have nxt := step (L-60) (by omega)
    rw [Nat.sub_add_cancel (by omega : 60 ≤ L)] at nxt
    exact prev.trans nxt

def index (r L : ℕ) := (r-1)*60 + L%60
theorem offset (hr : 1 ≤ r) : off (index r L) = r := by
  change ((r-1)*60 + L%60) / 60 + 1 = r
  omega
theorem phase : index r L % 60 = L % 60 := by
  unfold index
  omega
theorem index_lt (hr : 1 ≤ r) (ht : r ≤ k) : index r L < 60*k := by
  unfold index
  omega
theorem base_eq (hr : 1 ≤ r) : base k (index r L) = k^2+r := by
  rw [base, offset hr, pow_two]

theorem meet {z u v I J : ℕ} (hk : k < 27)
    (hu : 1 ≤ u) (hu' : u ≤ k) (hv : 1 ≤ v) (hv' : v ≤ k)
    (h : residue k I ≡ z+u [MOD M]) (g : residue k J ≡ z+v [MOD M]) :
    Nat.dist (key k I) (key k J) ≤ k-1 ∧ delta k I J = k+u-v := by
  have hw : residue k I < M := Nat.mod_lt _ (by decide)
  have hy : residue k J < M := Nat.mod_lt _ (by decide)
  have e : residue k I + v ≡ residue k J + u [MOD M] := by
    refine (h.add_right v).trans ?_
    rw [add_right_comm]
    exact (g.add_right u).symm
  have ed : delta k I J = k+u-v := by
    unfold delta
    have hu0 : k+u-v < M := by unfold M; omega
    refine (Nat.ModEq.eq_of_lt_of_lt ?_ (Nat.mod_lt _ (by decide)) hu0)
    apply (Nat.mod_modEq _ M).trans
    apply Nat.ModEq.add_right_cancel' (residue k J+v)
    rw [show (residue k I + M + k - residue k J) + (residue k J+v) =
      residue k I + v + (k+M) by omega]
    apply (e.add_right _).trans
    rw [← add_assoc, show residue k J + u + k = k+u-v + (residue k J+v) by omega]
    exact Nat.add_mod_right _ M
  refine ⟨?_,ed⟩
  have ez := Nat.mod_add_div (residue k I + M + k - residue k J) M
  unfold delta at ed
  rw [ed] at ez
  unfold key Nat.dist
  dsimp only [Nat.min_def]
  unfold M at *
  split_ifs <;> omega

private theorem moved (hb : b = k^2+r) (hk' : k < 27) (hr : 1 ≤ r)
    (ht : r ≤ k) (hL : 4 ≤ L) (hp : period k k = true) :
    residue k (index r L) + b/r ≡ r*b^L + M [MOD M] := by
  have hh := Nat.pow_le_pow_left (show k ≤ 26 by omega) 2
  have hd : b/r ≤ M := by
    refine (Nat.div_le_self _ _).trans ?_
    unfold M
    omega
  have hper := period_sound hp hr ht
  rw [← pow_two,← hb] at hper
  rw [residue, offset hr, base_eq hr, phase, ← hb]
  apply ((Nat.mod_modEq _ M).add_right (b/r)).trans
  change r * b ^ (60 + L % 60) + M - b / r + b / r ≡ r*b^L + M [MOD M]
  rw [Nat.sub_add_cancel (by omega)]
  exact ((power_residue hper hL).mul_left r).add_right M

private theorem finite (h : Candidate k r s b c L m) (hk' : k < 27) (row : Good k)
    (h₁ : r*b^L+c/s < s*c^m+b/r+k) (h₂ : s*c^m+b/r < r*b^L+c/s+k) : False := by
  have hb := h.left
  have hc := h.right
  have hr := h.pos
  have hrs := h.lift
  have hs := h.small
  have hm := h.four
  have hL := h.order
  have hrow := row
  rw [Good, result, Bool.and_eq_true] at hrow
  have hs' : 1 ≤ s := by omega
  let A := r*b^L+c/s
  let B := s*c^m+b/r
  let u := A+1-min A B
  let v := B+1-min A B
  let z := min A B+M-(b/r+c/s+1)
  have hu : 1 ≤ u := by unfold u; omega
  have hv : 1 ≤ v := by unfold v; omega
  have hu' : u ≤ k := by unfold u A B; omega
  have hv' : v ≤ k := by unfold v A B; omega
  have hsize : b/r+c/s+1 ≤ M := by
    have := Nat.pow_le_pow_left (show k ≤ 26 by omega) 2
    have := Nat.div_le_self b r
    have := Nat.div_le_self c s
    unfold M
    omega
  have hmin : 0 ≤ min A B := Nat.zero_le _
  have hzu : u + min A B = r*b^L+c/s+1 := Nat.sub_add_cancel ((min_le_left A B).trans (Nat.le_succ _))
  have hzv : v + min A B = s*c^m+b/r+1 := Nat.sub_add_cancel ((min_le_right A B).trans (Nat.le_succ _))
  have hu0 : residue k (index r L) ≡ z+u [MOD M] := by
    apply Nat.ModEq.add_right_cancel' (b/r)
    apply (moved hb hk' hr (by omega) (by omega : 4 ≤ L) hrow.1).trans
    rw [show z+u+b/r = r*b^L+M by unfold z; omega]
  have hv0 : residue k (index s m) ≡ z+v [MOD M] := by
    apply Nat.ModEq.add_right_cancel' (c/s)
    apply (moved hc hk' hs' hs hm hrow.1).trans
    rw [show z+v+c/s = s*c^m+M by unfold z; omega]
  obtain ⟨hnear,he⟩ := meet hk' hu hu' hv hv' hu0 hv0
  have hlt : off (index r L) < off (index s m) := by rw [offset hr,offset hs']; exact hrs
  have hne : index r L ≠ index s m := by intro eq; rw [eq] at hlt; omega
  have hd0 : 0 < delta k (index r L) (index s m) := by omega
  have hd1 : delta k (index r L) (index s m) < k+k := by omega
  have ht := Sieve.verifyPlain_sound hrow.2 (index_lt hr (hrs.le.trans hs)) (index_lt hs' hs) hne hnear
  rw [test, Nat.blt_eq.mpr hlt, Nat.blt_eq.mpr hd0, Nat.blt_eq.mpr hd1] at ht
  change CRT.check k (off (index r L)) (off (index s m))
    (index r L % 60) (index s m % 60) (gap k (index r L) (index s m)) = true at ht
  rw [offset hr, offset hs', phase, phase] at ht
  apply CRT.kill _ _ _ _ _ _ ht (by omega : 2 ≤ L) (by omega : 2 ≤ m) rfl rfl
  rw [gap, he, base_eq hr, base_eq hs', offset hr, offset hs', ← hb, ← hc]
  rw [← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_pow,← Nat.cast_mul]
  unfold u v A B at he
  omega

/-- Two offsets cannot give corrected powers at distance less than k.
Writing the comparison by cross-addition avoids truncated subtraction. -/
theorem spacing_of_rows (rows : Complete 27) (hk : 2 ≤ k)
    (hr : 1 ≤ r) (hrs : r < s) (hs : s ≤ k)
    (hb : b = k^2+r) (hc : c = k^2+s) (hm : 1 ≤ m) :
    r*b^L+c/s+k ≤ s*c^m+b/r ∨ s*c^m+b/r+k ≤ r*b^L+c/s := by
  by_contra! h
  obtain ⟨h₂,h₁⟩ := h
  have hsq : k < k^2 := by nlinarith
  have hbc : b < c := by omega
  have hdiv : c/s ≤ b/r := by
    have he (d : ℕ) (hd : 0 < d) : (k^2+d)/d = k^2/d+1 := by
      simpa using Nat.add_mul_div_right (k^2) 1 hd
    rw [hc,hb,he s (by omega),he r hr]
    exact Nat.add_le_add_right (Nat.div_le_div_left hrs.le hr) _
  have hL : m < L := by
    by_contra! bad
    have ht : b^L ≤ c^m := (Nat.pow_le_pow_left hbc.le L).trans
      (Nat.pow_le_pow_right (by omega) bad)
    have hu : r*b^L + c^m ≤ s*c^m := by
      calc
        _ ≤ r*c^m+c^m := Nat.add_le_add_right (Nat.mul_le_mul_left r ht) _
        _ ≤ _ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hrs
    have hv : c ≤ c^m := Nat.le_self_pow (by omega) _
    omega
  have hbr := Nat.div_le_self b r
  have hcs := Nat.div_le_self c s
  have hcn : 0 ≤ c/s := Nat.zero_le _
  have hbn : 0 ≤ b/r := Nat.zero_le _
  have hm2 : 2 ≤ m := by
    by_contra! hm2
    rw [show m=1 by omega, pow_one] at h₁
    have hpow : b^2 ≤ r*b^L := (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ L)).trans
      (Nat.le_mul_of_pos_left _ hr)
    have hz : k*(k^2+k)+(k^2+k)+k ≤ (k^2+1)^2 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
      ring_nf
      omega
    have := Nat.pow_le_pow_left (show k^2+1 ≤ b by omega) 2
    have := Nat.mul_le_mul hs (show c ≤ k^2+k by omega)
    omega
  have hcc : c+k ≤ c^2 := by nlinarith
  have cand : Candidate k r s b c L m :=
    ⟨hk,hr,hrs,hs,hb,hc,hm2,hL,by omega,by omega⟩
  by_cases hsmall : k < 27
  · exact finite cand hsmall (rows _ hk hsmall) h₁ h₂
  have no := Pade.large27 Pade.gap27 (by omega : 27 ≤ k) hr hrs hs hb hc hm2 hL
  omega

end Close

namespace Trott
variable {b c a k r s L m : ℕ} {x y : ℝ}

/-- Two second blocks of length at least four would put two corrected
powers in the same interval [ka + 1, ka + k], contradicting spacing.
The preliminary size comparisons reduce all longer overlaps to this case. -/
private theorem long_impossible (rows : Close.Complete 27) (hk : 2 ≤ k)
    (h : Window b k a L x) (g : Window c k a m y)
    (hb : b = k^2+r) (hc : c = k^2+s) (hr : 1 ≤ r) (hrs : r < s) (hs : s ≤ k)
    (hL : 2 ≤ L) : False := by
  have ha := h.large_second hk hL
  have hbc : b < c := by omega
  have hm : 2 ≤ m := by
    have := g.positive
    by_contra! hsmall
    have hu := g.upper_power
    rw [show m=1 by omega,pow_one] at hu
    omega
  have hh := h.left_error hb
  have hg := g.left_error hc
  have hlu := h.unscaled hk hb
  have hgu := g.unscaled hk hc
  have hpow := Nat.pow_le_pow_left hbc.le 2
  have hord : m < L := by
    by_contra! bad
    have hle : b^L ≤ c^m := (Nat.pow_le_pow_left hbc.le _).trans
      (Nat.pow_le_pow_right g.base_pos bad)
    have hgap : r*b^L+c^2 ≤ s*c^m := by
      calc
        _ ≤ r*c^m+c^m := Nat.add_le_add (Nat.mul_le_mul_left r hle)
            (Nat.pow_le_pow_right g.base_pos hm)
        _ ≤ _ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hrs
    omega
  have cand : Candidate k r s b c L m :=
    ⟨hk,hr,hrs,hs,hb,hc,hm,hord,by omega,by omega⟩
  have hm' := cand.four
  have corr {B t j : ℕ} {z : ℝ} (f : Window B k a j z) (eq : B = k^2+t)
      (ht : 1 ≤ t) (ht' : t ≤ k) (hj : 4 ≤ j) :
      k*a+B/t < t*B^j ∧ t*B^j ≤ k*a+B/t+k := by
    obtain ⟨E,hE,hlo,hhi⟩ := f.tight_residual eq hk ht ht' hj
    have hmin : B/t < E := (Nat.div_lt_iff_lt_mul ht).mpr (by rwa [Nat.mul_comm])
    have hu := (Nat.le_div_iff_mul_le ht).mpr (show E*t ≤ B+k*t by rwa [Nat.mul_comm E])
    rw [Nat.add_mul_div_right _ _ ht] at hu
    omega
  have h1 := corr h hb hr (by omega) (by omega)
  have h2 := corr g hc (by omega) hs hm'
  have sep := Close.spacing_of_rows (L:=L) rows hk hr hrs hs hb hc (by omega : 1 ≤ m)
  omega

/-- Common reduction for the classification and the original question.
The inputs x and y need not coincide. In the smaller base, the second
entry must fit into one digit. Its offsets identify both bases. -/
theorem shared_shape (rows : Close.Complete 27) (hk : 1 ≤ k)
    (hbc : b < c) (h : Window b k a L x) (g : Window c k a m y) :
    2 ≤ k ∧ L = 1 ∧ ∃ r s, b = k^2+r ∧ c = k^2+s ∧ 1 ≤ r ∧ r < s ∧ s ≤ k := by
  have hk' : 2 ≤ k := by
    by_contra! bad
    obtain rfl : k = 1 := by omega
    have hb := h.base
    have hc := g.lt_sq
    norm_num at hc
    obtain rfl : b = 2 := by omega
    obtain rfl : c = 3 := by omega
    have hi := g.first_ineq
    have ha := h.cf.ap
    simp at hi
    obtain rfl : a = 1 := by omega
    have he := h.outer_ineq
    rw [h.short (by decide)] at he
    norm_num at he
  have h0 := h.sq_lt
  have hmax := g.base_upper hk'
  obtain ⟨r,hb⟩ := Nat.exists_eq_add_of_le h0.le
  obtain ⟨s,hc⟩ := Nat.exists_eq_add_of_le g.sq_lt.le
  have hr : 1 ≤ r := by omega
  have hs : s ≤ k := by omega
  have hrs : r < s := by omega
  have hL : L = 1 := by
    have := h.positive
    by_contra! bad
    exact long_impossible rows hk' h g hb hc hr hrs hs (by omega)
  exact ⟨hk',hL,r,s,hb,hc,hr,hrs,hs⟩

end Trott

/-!
The shared-pair lemma forces one digit. For a common input, the strict
comparison of the positional tails rules out that remaining possibility.
-/
namespace Trott
open OMA.S_arxiv_2108_03664

/-- The corrected powers for distinct offsets are k-separated.
Cross-add the floor terms to avoid subtraction in the natural numbers. -/
theorem corrected_spacing {k r s b c L m : ℕ} (hk : 2 ≤ k)
    (hr : 1 ≤ r) (hrs : r < s) (hs : s ≤ k)
    (hb : b = k^2+r) (hc : c = k^2+s) (hm : 1 ≤ m) :
    r*b^L+c/s+k ≤ s*c^m+b/r ∨ s*c^m+b/r+k ≤ r*b^L+c/s :=
  Close.spacing_of_rows Close.complete hk hr hrs hs hb hc hm

/-- The smaller base needs a longer second block, but has length one. -/
theorem disjoint_lt {b c : ℕ} {x : ℝ} (hbc : b < c) (hb : Two b x) (hc : Two c x) : False := by
  obtain ⟨_,one,_⟩ := shared_shape Close.complete hb.cf.kp hbc hb.window hc.window
  have pos := hc.window.positive
  have ord := length_strict hb.window hc.window hbc
  omega

theorem two_blocks_unique {b c : ℕ} {x : ℝ}
    (hb : Two b x) (hc : Two c x) : b = c := by
  rcases lt_trichotomy b c with h|h|h
  · exact (disjoint_lt h hb hc).elim
  · exact h
  · exact (disjoint_lt h hc hb).elim

theorem disjoint (b c : ℕ) (x : ℝ) :
    b ≠ c → IsTrott b x → IsTrott c x → False := by
  intro h hx hy
  exact h (two_blocks_unique (two_of_trott hx) (two_of_trott hy))
end Trott

/-!
The single endpoint condition at n = 2 suffices for uniqueness.
The comparison through the first block follows by taking a prefix.
-/
namespace Trott
open OMA.S_arxiv_2108_03664

theorem agrees_first_of_second {b : ℕ} {x : ℝ} (h : agrees b x 2) :
    agrees b x 1 := by
  change concatenatedPrefix b x 2 = word b x (concatenatedPrefix b x 2).length at h
  change concatenatedPrefix b x 1 = word b x (concatenatedPrefix b x 1).length
  rw [first_list]
  rw [second_list,List.length_append,word,List.ofFn_add] at h
  have he := congrArg (List.take (Nat.digits b (first x)).reverse.length) h
  rw [List.take_left, List.take_left' List.length_ofFn] at he
  exact he

theorem single_endpoint_unique {x : ℝ} {b c : ℕ} (hx : 0 < x) (h1 : x < 1)
    (hi : Irrational x) (hb : 2 ≤ b) (hc : 2 ≤ c) (h : agrees b x 2)
    (g : agrees c x 2) : b = c :=
  two_blocks_unique
    ⟨hb,hx,h1,hi,agrees_first_of_second h,h⟩
    ⟨hc,hx,h1,hi,agrees_first_of_second g,g⟩

end Trott

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03664.main :=
  Trott.disjoint
