import OMAReductions.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
# An exponent restriction for A376337

Write m = 2b+2. The support argument in the quartic case by @sashaMSU
in PR #285136 extends to every even exponent here. In particular every
odd prime divisor of p^m+1 exceeds p and is 2 modulo 3.

We use these constraints on two proper factors of p^m+1. If m is twice
an odd number, the odd part of p^2+1 would have to be a prime that is
1 modulo 3. If 3 divides m, the factor x^2-x+1 with x=p^(m/3) would
have a prime divisor admitting a nonidentity cube root of unity.

The surviving exponent is a multiple of four. Then every odd prime
divisor is 1 modulo eight, so four such divisors force 2^13 to divide
the proposed left side. This leaves H2 below.
-/

namespace OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1_H2_R1
open Finset


private lemma four_dvd {p m : ℕ} (hp : 11 ≤ p) (h16 : p % 16 = 11)
    (h3 : p % 3 = 1) (hm : 2 ∣ m)
    (h : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p^m+1 → p < q ∧ q % 3 = 2) :
    4 ∣ m := by
  by_contra hn
  obtain ⟨d,rfl⟩ := hm
  have hd : Odd d := Nat.odd_iff.mpr (by omega)
  have dvd : p^2+1 ∣ p^(2*d)+1 := by
    have e := hd.add_dvd_pow_add_pow ((p:ℤ)^2) (1:ℤ)
    rw [one_pow, ← pow_mul] at e
    exact_mod_cast e
  let v := (p^2+1)/2
  have r4 : p^2%4 = 1 := by rw [Nat.pow_mod, show p%4 = 3 by omega]
  have r3 : p^2%3 = 1 := by rw [Nat.pow_mod, h3]
  have eq : p^2+1 = 2*v := by unfold v; omega
  have pv : 1 < v := by have := Nat.pow_le_pow_left hp 2; omega
  have odd : ¬2 ∣ v := by omega
  have dv : v ∣ p^(2*d)+1 := dvd_trans (by rw [eq]; exact dvd_mul_left _ _) dvd
  have q := Nat.minFac_prime (show v ≠ 1 by omega)
  have ne : v.minFac ≠ 2 := fun e => odd (e ▸ Nat.minFac_dvd v)
  obtain ⟨gt,res⟩ := h _ q ne ((Nat.minFac_dvd v).trans dv)
  by_cases hv : v.Prime
  · have := (h v hv (fun he => odd (by rw [he])) dv).2
    omega
  · have hs := Nat.minFac_sq_le_self (by omega : 0 < v) hv
    have := Nat.pow_le_pow_left gt.le 2
    omega

private lemma not_three {p m : ℕ} (hp : 11 ≤ p) (hm : 3 ≤ m)
    (h : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p^m+1 → p < q ∧ q % 3 = 2) :
    ¬ 3 ∣ m := by
  rintro ⟨d,rfl⟩
  let x := p^d
  have hx : 11 ≤ x := hp.trans (Nat.le_self_pow (by omega : d ≠ 0) p)
  let v := x*x+1-x
  have hv : v + x = x*x+1 := Nat.sub_add_cancel (by nlinarith)
  have huge : v ≠ 1 := by nlinarith
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd huge
  have q2 : q ≠ 2 := by
    rintro rfl
    have : 2 ∣ x*x+1-x := dq
    rcases Nat.even_or_odd x with ⟨t,ht⟩|⟨t,ht⟩ <;> rw [ht] at hv <;> ring_nf at hv <;> omega
  have he : p^(3*d)+1 = v*(x+1) := by
    rw [mul_comm 3, pow_mul]
    change x^3+1 = v*(x+1)
    nlinarith [congrArg (fun z : ℕ => z*x) hv]
  obtain ⟨gt,eq⟩ := h q hq q2 (he.symm ▸ dvd_mul_of_dvd_left dq (x+1))
  let : Fact q.Prime := ⟨hq⟩
  let y := -(x : ZMod q)
  have rel : y^2+y+1 = 0 := by
    have r := congrArg (Nat.cast : ℕ → ZMod q) hv
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_one, (ZMod.natCast_eq_zero_iff v q).mpr dq] at r
    unfold y
    linear_combination -r
  have cub : y^3=1 := by linear_combination (y-1)*rel
  have sq : y^2 = y := by
    have e := ZMod.pow_card y
    conv_lhs at e => rhs; rw [show q = 3*(q/3)+2 by omega]
    rwa [pow_add, pow_mul, cub, one_pow, one_mul] at e
  have one : y = 1 := by
    have m2 : y^3 = y := by rw [pow_succ, sq, ← pow_two, sq]
    exact m2.symm.trans cub
  have z : ((3:ℕ) : ZMod q) = 0 := by rw [one] at rel; norm_num at rel ⊢; exact rel
  have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff 3 q).mp z)
  omega

private lemma eight {q p m : ℕ} (hq : q.Prime) (big : 2 < q) (dm : 4 ∣ m)
    (hd : q ∣ p^m + 1) : 8 ∣ q-1 := by
  obtain ⟨d,rfl⟩ := dm
  let : Fact q.Prime := ⟨hq⟩
  let y := (p : ZMod q)^d
  have neg : y^4 = -1 := by
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, mul_comm 4, pow_mul] at e
    exact eq_neg_of_add_eq_zero_left e
  have ne : y ≠ 0 := by
    intro hz
    rw [hz] at neg
    simp at neg
  have h4 : y^(2^2) ≠ 1 := by
    change y^4 ≠ 1
    rw [neg]
    intro h
    have hz : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ q).mp hz)
    omega
  have h8 : y^(2^(2+1)) = 1 := by
    change y^(4*2) = 1
    rw [pow_mul, neg]
    ring
  have ho : orderOf y = 8 := orderOf_eq_prime_pow h4 h8
  rw [← ho]
  exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one ne)

/-- Restrictions on the odd prime divisors, before restricting the exponent. -/
def H1 : Prop :=
  ∀ p b : ℕ, p.Prime → p % 16 = 11 → 2 ≤ b → Squarefree (p^(2*b+2)+1) →
    p^(2*b+1)*(p-1)+2 = 2 * ∏ q ∈ (p^(2*b+2)+1).primeFactors, (q-1) →
    p % 3 = 1 ∧ 4 ≤ ((p^(2*b+2)+1).primeFactors.erase 2).card ∧
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p^(2*b+2)+1 → p < q ∧ q % 3 = 2

/-- The remaining exponents and congruences. -/
def H2 : Prop :=
  ∀ p b : ℕ, p.Prime → p % 48 = 43 → 2 ≤ b →
    4 ∣ 2*b+2 → ¬ 3 ∣ 2*b+2 → 8192 ∣ p^(2*b+1)*(p-1)+2 →
    Squarefree (p^(2*b+2)+1) →
    p^(2*b+1)*(p-1)+2 ≠ 2 * ∏ q ∈ (p^(2*b+2)+1).primeFactors, (q-1)

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro first rest p b pr pm b2 sf he
  obtain ⟨r,c,h⟩ := first p b pr pm b2 sf he
  have dm := four_dvd (by omega : 11 ≤ p) pm r (by omega : 2 ∣ 2*b+2) h
  have nd := not_three (by omega : 11 ≤ p) (by omega : 3 ≤ 2*b+2) h
  apply rest p b pr (by omega) b2 dm nd _ sf he
  let S := (p^(2*b+2)+1).primeFactors.erase 2
  have hd : 8^S.card ∣ ∏ q ∈ S, (q-1) := by
    rw [← prod_const]
    apply prod_dvd_prod_of_dvd
    intro q hq
    obtain ⟨q2,hq'⟩ := mem_erase.mp hq
    obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp hq'
    have := (h q pq q2 dq).1
    exact eight pq (by omega) dm dq
  have h2 : 2 ∈ (p^(2*b+2)+1).primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, by positivity⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, show p%2 = 1 by omega, one_pow]
    decide
  rw [he, ← mul_prod_erase _ (fun t => t-1) h2, show 2-1 = 1 by decide, one_mul]
  exact Nat.mul_dvd_mul_left 2 ((pow_dvd_pow 8 c).trans hd)

end OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1_H2_R1
