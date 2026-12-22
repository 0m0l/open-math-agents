import OMAReductions.R_oeis_a241492_R1_H2_R1_H1_R1
import Mathlib

/-!
Sun's pronic primitive roots, https://oeis.org/A241492 and https://arxiv.org/abs/1405.0290.
This refines the adjacent-pair obstruction in the parent reduction.

When q > 3, we have p = 1 mod 8 and p = 2 mod 3. By quadratic reciprocity
2 is a square and 3 is not. If neither 6 nor 12 passes both tests then both
have e-th power -1. Dividing gives 2^e = 1 and then 3^e = -1 modulo p.
For 5 ≤ t ≤ 14 the gcd is at most 257. When q = 3 the only eligible prime in
this range is 12289, where 18 * 19 passes both tests.
-/

namespace OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H2_R1

set_option maxHeartbeats 2000000 in
theorem gcdTest (t : ℕ) (lo : 5 ≤ t) (hi : t ≤ 14) :
    Nat.gcd (2^(2^t) - 1) (3^(2^t) + 1) ≤ 257 := by
  interval_cases t <;> decide +kernel

theorem pair (p e q : ℕ) [Fact p.Prime] (big : 1000 < p)
    (hq : q.Prime) (h : p-1=2*e*q)
    (two : (2 : ZMod p)^((p-1)/2)=1) (three : (3 : ZMod p)^((p-1)/2)≠1)
    (miss : ¬∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧
        ((k*(k+1):ℕ):ZMod p)^((p-1)/q) ≠ 1) :
    p ∣ Nat.gcd (2^e - 1) (3^e + 1) := by
  have half : (p-1)/2=e*q := by rw [h,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have rem : (p-1)/q=2*e := by rw [h,Nat.mul_div_cancel _ hq.pos]
  have force (k : ℕ) (hk : 0<k) (lt : k*(k+1)<p)
      (bad : ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1) :
      ((k*(k+1):ℕ):ZMod p)^e= -1 := by
    have d : ((k*(k+1):ℕ):ZMod p)^(2*e)=1 := by
      rw [← rem]
      exact by_contra fun v => miss ⟨k,hk,lt,bad,v⟩
    rw [mul_comm 2 e,pow_mul,sq_eq_one_iff] at d
    rcases d with d|d
    · rw [half,pow_mul,d,one_pow] at bad
      contradiction
    · exact d
  have a : (6:ZMod p)^e = -1 := by
    have x := force 2 (by decide) (by omega) (by
      rw [show ((2*(2+1):ℕ):ZMod p)=2*3 by norm_num,mul_pow,two,one_mul]
      exact three)
    norm_num at x
    exact x
  have b : (12:ZMod p)^e = -1 := by
    have x := force 3 (by decide) (by omega) (by
      rw [show ((3*(3+1):ℕ):ZMod p)=3*(2*2) by norm_num,mul_pow,mul_pow,two,one_mul,mul_one]
      exact three)
    norm_num at x
    exact x
  rw [show (12:ZMod p) = 6*2 by norm_num,mul_pow,a,neg_one_mul,neg_inj] at b
  rw [show (6:ZMod p) = 2*3 by norm_num,mul_pow,b,one_mul] at a
  apply Nat.dvd_gcd
  · rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide))]
    push_cast
    rw [b,sub_self]
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [a,neg_add_cancel]


theorem threeTest {p q e t : ℕ} (big : p > 1000) (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < q) (h : p-1=2*e*q) (et : e=2^t) (lo : 5 ≤ t) :
    (2 : ZMod p)^((p-1)/2)=1 ∧ (3 : ZMod p)^((p-1)/2)≠1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h8 : 8 ∣ p-1 := by
    rw [h,et]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (show 8 ∣ 2^t from pow_dvd_pow 2 (show 3 ≤ t by omega)) _) _
  have m : p % 3 = 2 := by
    have nn : ¬ 3 ∣ p := fun d => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp d
      omega
    have ne : ¬ 3 ∣ p-1 := by
      rw [h,et]
      have ft : Nat.Prime 3 := by decide
      intro d
      rcases ft.dvd_mul.mp d with d|d
      · rcases ft.dvd_mul.mp d with d|d
        · norm_num at d
        · have := ft.dvd_of_dvd_pow d
          omega
      · have := (Nat.prime_dvd_prime_iff_eq ft hq).mp d
        omega
    omega
  rw [show (p-1)/2=p/2 by omega]
  constructor
  · have hn : (2:ZMod p) ≠ 0 := by
      intro z
      have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
      have := Nat.le_of_dvd (by decide : 0<2) this
      omega
    exact (ZMod.euler_criterion p hn).mp ((ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inl (by omega)))
  · have l := legendreSym.quadratic_reciprocity (p:=p) (q:=3) (by omega) (by decide) (by omega)
    have neg : legendreSym 3 p = -1 := by
      rw [legendreSym.mod,show (p:ℤ)%((3:ℕ):ℤ)=2 by omega]
      norm_num
    rw [neg,neg_one_mul,show p/2*(3/2)=p/2 by simp,Even.neg_one_pow (show Even (p/2) by rw [Nat.even_iff];omega)] at l
    have wrong := legendreSym.eq_pow p 3
    rw [show legendreSym p 3 = -1 by norm_num at l; omega] at wrong
    norm_num at wrong
    intro same
    have zero : ((2:ℕ):ZMod p) = 0 := by push_cast;linear_combination -same - wrong
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 p).mp zero)
    omega

theorem rangeTest (p q e t : ℕ) (big : 1000 < p) (hp : p.Prime) (hq : q.Prime)
    (odd : 2 < q) (h : p-1=2*e*q) (ht : e=2^t) (lo : 5 ≤ t) (hi : t ≤ 14) :
    ∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧
        ((k*(k+1):ℕ):ZMod p)^((p-1)/q) ≠ 1 := by
  by_cases q3 : q=3
  · subst q
    have ph : p = 2 * (2^t) * 3 + 1 := by rw [← ht];omega
    subst p
    interval_cases t <;> (norm_num at big <;> norm_num at hp)
    refine ⟨18,by decide,by decide,?_,?_⟩ <;>
      (rw [← Nat.cast_pow,← Nat.cast_one (R:=ZMod _), Ne, ZMod.natCast_eq_natCast_iff]
       unfold Nat.ModEq
       decide +kernel)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨two, three⟩ := threeTest big hp hq (by omega) h ht lo
  by_contra miss
  have d := pair p e q big hq h two three miss
  have pos : 0 < Nat.gcd (2^e - 1) (3^e + 1) := Nat.gcd_pos_of_pos_right _ (by positivity)
  have le := Nat.le_of_dvd pos d
  rw [ht] at le
  have := gcdTest t lo hi
  omega

/-- The prime 3 in the odd part of p-1. -/
def H1 : Prop :=
  ∀ p e t : ℕ, 1000 < p → p.Prime → p-1 = 6*e → e=2^t → 15 ≤ t →
    p ≤ 5^e →
    (∃ u : ZMod p, u^e = -1 ∧ ∃ j<2*e, Odd j ∧ (u-u^j)^2=2*(u+u^j)) →
    ∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧
        ((k*(k+1):ℕ):ZMod p)^((p-1)/3) ≠ 1

/-- For larger odd primes only common divisors of these two integers survive. -/
def H2 : Prop :=
  ∀ p q e t : ℕ, 1000 < p → p.Prime → q.Prime → 3 < q → p-1=2*e*q →
    e=2^t → 15 ≤ t → p ∣ Nat.gcd (2^e - 1) (3^e + 1) →
    (∃ u : ZMod p, u^e = -1 ∧ ∃ j<2*e, Odd j ∧ (u-u^j)^2=2*(u+u^j)) →
    ∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧
        ((k*(k+1):ℕ):ZMod p)^((p-1)/q) ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a241492_R1_H2_R1_H1_R1.H2 := by
  intro special common p q e t big hp hq odd h ht lo upper roots
  have t5 : 5 ≤ t := by
    by_contra! small
    interval_cases t <;> norm_num at ht <;> omega
  by_cases bound : t ≤ 14
  · exact rangeTest p q e t big hp hq odd h ht t5 bound
  by_cases q3 : q = 3
  · subst q
    exact special p e t big hp (by omega) ht (by omega) upper roots
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨two, three⟩ := threeTest big hp hq (by omega) h ht t5
  by_contra miss
  have div := pair p e q big hq h two three miss
  exact miss (common p q e t big hp hq (by omega) h ht (by omega) div roots)

end OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H2_R1

