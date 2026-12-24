import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2
import Mathlib

/-!
# A simultaneous congruence sieve for the asymmetric totient and divisor-sum jumps

An odd-exponent prime power with prime coprime to six contributes a multiple of
24 to the product of the totient and the divisor sum. The two jumps therefore
impose one congruence modulo 13824. Pairing divisors independently shows that
the odd-power prime at the right endpoint must be 1 modulo 3.

For the cubic shape the congruence forces the simple prime into one residue
class modulo 27 for each repeated prime. The remaining power-of-two test uses
only the two primes. Higher exponents retain the full product congruence.

Credit: @kumagi. The divisor-pairing lemma is credited at its declaration.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H1_R1

/-- Residual cubic case after the joint 2-adic and 3-adic sieve. -/
def H1 : Prop := ∀ u r s : ℕ, Odd u → ¬3 ∣ u →
    r.Prime → s.Prime → r ≠ s → 7 ≤ r → 11 ≤ s → r%4 = 3 → s%8 = 3 →
    r%3 = 2 → s%3 = 1 → r*(r-1)*(s-1)%27 = 12 →
    512 ∣ (r*(r-1)*(s-1)-12)*((1+r+r^2)*(1+s)-4) →
    u+6 = r^2*s → (u+6).totient = u.totient+12 → σ 1 (u+6) = σ 1 u+4 →
    3 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card →
    (∀ B J : ℕ, B^3 ≤ u → J ≤ r^3 → J ≤ s^2 →
      J*(B*u) ≤ 2*(u+6)^2+7*J*(u+6)) → False

/-- Higher-power case with an independent sieve in the right-hand primes and exponents. -/
def H2 : Prop := ∀ u r s j d : ℕ, Odd u → ¬3 ∣ u →
    r.Prime → s.Prime → r ≠ s → 7 ≤ r → 11 ≤ s → r%4 = 3 → s%8 = 3 →
    1 ≤ j → d%4 = 1 → (2 ≤ j ∨ 5 ≤ d) → s%3 = 1 →
    13824 ∣ (r^(2*j-1)*(r-1)*(s^(d-1)*(s-1))-12) *
      ((∑ i ∈ range (2*j+1), r^i) * (∑ i ∈ range (d+1), s^i)-4) →
    u+6 = r^(2*j)*s^d → (u+6).totient = u.totient+12 → σ 1 (u+6) = σ 1 u+4 →
    3 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card →
    (∀ B J : ℕ, B^3 ≤ u → J ≤ r^(2*j+1) → J ≤ s^(d+1) →
      J*(B*u) ≤ 2*(u+6)^2+7*J*(u+6)) → False

private theorem sqmod {p : ℕ} (hp2 : ¬ 2 ∣ p) (hp3 : ¬ 3 ∣ p) :
    p ^ 2 ≡ 1 [MOD 24] := by
  have small (a : ℕ) (ha : a < 24) (h2 : a % 2 ≠ 0) (h3 : a % 3 ≠ 0) :
      a ^ 2 % 24 = 1 := by interval_cases a <;> norm_num at *
  change p ^ 2 % 24 = 1
  rw [Nat.pow_mod]
  apply small _ (Nat.mod_lt _ (by decide)) <;> omega

theorem joint {u : ℕ} (odd : Odd u) (h3 : ¬ 3 ∣ u) :
    24 ^ (u.primeFactors.filter fun p => Odd (u.factorization p)).card ∣ u.totient * σ 1 u := by
  have hn : u ≠ 0 := by rintro rfl; simp at h3
  let S := u.primeFactors.filter fun p => Odd (u.factorization p)
  let A (p : ℕ) := p ^ (u.factorization p - 1) * (p - 1)
  let B (p : ℕ) := ∑ i ∈ range (u.factorization p + 1), p ^ i
  have hp (p : ℕ) (h : p ∈ S) : 24 ∣ A p * B p := by
    obtain ⟨mem, k, he⟩ := mem_filter.mp h
    have hd := Nat.dvd_of_mem_primeFactors mem
    have htwo : ¬ 2 ∣ p := fun h => odd.not_two_dvd_nat (h.trans hd)
    have ht := sqmod htwo (fun h => h3 (h.trans hd))
    have hpow : p ^ (u.factorization p + 1) ≡ 1 [MOD 24] := by
      rw [show u.factorization p + 1 = 2 * (k + 1) by omega, pow_mul]
      simpa using ht.pow (k+1)
    have hpos : 1 ≤ p := (Nat.prime_of_mem_primeFactors mem).one_le
    have hdiv : 24 ∣ p ^ (u.factorization p + 1) - 1 := by
      have := Nat.modEq_iff_dvd' (n := 24) (one_le_pow₀ hpos (n := u.factorization p + 1))
      exact this.mp hpow.symm
    have eq : A p * B p = p ^ (u.factorization p - 1) * (p ^ (u.factorization p + 1) - 1) := by
      rw [← geom_sum_mul_of_one_le hpos]
      dsimp [A,B]; ac_rfl
    rw [eq]
    exact dvd_mul_of_dvd_right hdiv _
  have hprod : 24 ^ S.card ∣ ∏ p ∈ S, A p * B p := by
    rw [← prod_const]; apply prod_dvd_prod_of_dvd; exact hp
  apply dvd_trans hprod
  rw [Nat.totient_eq_prod_factorization hn, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [Nat.mul_one]
  change (∏ p ∈ S, A p * B p) ∣ (∏ p ∈ u.primeFactors, A p) * ∏ p ∈ u.primeFactors, B p
  rw [← prod_mul_distrib]
  exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da5ae3526968841b473df86eb083fc3fa60c1684/reductions/oeis-a076481.R1.lean (via LTS Wiki)
private theorem a076481_three_dvd_sigma_of_mod_two (n : ℕ) (htwo : n % 3 = 2) :
    3 ∣ ArithmeticFunction.sigma 1 n := by
  have residues (x y : ℕ) (hx : x < 3) (hy : y < 3) (hxy : (x * y) % 3 = 2) :
      (x + y) % 3 = 0 := by
    interval_cases x <;> interval_cases y <;> norm_num at *
  have hAdd (d : ℕ) (hd : d ∈ n.divisors) : 3 ∣ d + n / d := by
    have hDiv := (Nat.mem_divisors.mp hd).1
    have hProd : ((d % 3) * ((n / d) % 3)) % 3 = 2 := by
      rw [← Nat.mul_mod, Nat.mul_div_cancel' hDiv, htwo]
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod]
    exact residues _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hProd
  have hSum : 3 ∣ ∑ d ∈ n.divisors, (d + n / d) := Finset.dvd_sum hAdd
  have hSwap : (∑ d ∈ n.divisors, n / d) = ∑ d ∈ n.divisors, d :=
    Nat.sum_div_divisors n id
  rw [Finset.sum_add_distrib, hSwap, ← ArithmeticFunction.sigma_one_apply] at hSum
  omega

theorem leftResidue {u : ℕ} (h3 : ¬ 3 ∣ u) (jump : σ 1 (u+6) = σ 1 u + 4) :
    u % 3 = 1 := by
  by_contra hn
  have ht : u % 3 = 2 := by omega
  have a := a076481_three_dvd_sigma_of_mod_two u ht
  have b := a076481_three_dvd_sigma_of_mod_two (u+6) (by omega)
  omega





theorem cubeFilter {u r s : ℕ} (ou : Odd u) (nu : ¬3 ∣ u)
    (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) (shape : u+6 = r^2*s)
    (hφ : (u+6).totient = u.totient+12) (hσ : σ 1 (u+6) = σ 1 u+4)
    (hcard : 3 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card) :
    s % 3 = 1 ∧ r % 3 = 2 ∧
    r * (r-1) * (s-1) % 27 = 12 ∧
    512 ∣ (r*(r-1)*(s-1)-12) * ((1+r+r^2)*(1+s)-4) := by
  have ru := leftResidue nu hσ
  have co := ((Nat.coprime_primes hr hs).2 hrs).pow_left 2
  rw [shape, Nat.totient_mul co, Nat.totient_prime_pow_succ hr 1,
    Nat.totient_prime hs, pow_one] at hφ
  rw [shape, isMultiplicative_sigma.map_mul_of_coprime co, sigma_one_apply_prime_pow hr] at hσ
  have sg : σ 1 s = 1+s := by
    simpa [sum_range_succ] using (sigma_one_apply_prime_pow (i := 1) hs)
  rw [sg] at hσ
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one] at hσ
  have dv : 13824 ∣ u.totient * σ 1 u := (pow_dvd_pow 24 hcard).trans (joint ou nu)
  have zpair : ((u.totient : ZMod 27) * (σ 1 u : ℕ)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact dvd_trans (by decide : 27 ∣ 13824) dv
  have cφ := congrArg (fun a : ℕ => (a : ZMod 27)) hφ
  have cσ := congrArg (fun a : ℕ => (a : ZMod 27)) hσ
  have cr := congrArg (fun a : ℕ => (a : ZMod 27)) shape
  push_cast [Nat.cast_sub hr.one_le, Nat.cast_sub hs.one_le] at cφ cσ cr
  have mask : ∀ x y : ZMod 27, (x^2*y).val % 3 = 1 →
      (x*(x-1)*(y-1)-12)*((1+x+x^2)*(1+y)-4)=0 →
      y.val % 3 = 1 ∧ x.val % 3 = 2 ∧ x*(x-1)*(y-1) = 12 := by decide
  have a := mask (r : ZMod 27) (s : ZMod 27)
    (by rw [← cr, ← Nat.cast_ofNat (R := ZMod 27) (n := 6), ← Nat.cast_add]; change (u+6)%27%3 = 1; omega)
    (by rw [cφ,cσ]; simpa using zpair)
  have classes : s%27%3 = 1 ∧ r%27%3=2 := ⟨a.1,a.2.1⟩
  have eq27 : ((r * (r-1)*(s-1) : ℕ) : ZMod 27) = 12 := by
    push_cast [Nat.cast_sub hr.one_le, Nat.cast_sub hs.one_le]; exact a.2.2
  refine ⟨by omega, by omega, congrArg ZMod.val eq27, ?_⟩
  rw [hφ,hσ, Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact dvd_trans (by decide : 512 ∣ 13824) dv






theorem rightResidue {u r s j d : ℕ} (hr : r.Prime) (hs : s.Prime)
    (rr : 7 ≤ r) (ss : 11 ≤ s) (de : d % 4 = 1)
    (form : u+6 = r^(2*j)*s^d) (hu : u % 3 = 1) : s % 3 = 1 := by
  have square (p : ℕ) (prim : p.Prime) (big : 7 ≤ p) : p^2 ≡ 1 [MOD 3] := by
    apply Nat.ModEq.of_dvd (by decide : 3 ∣ 24)
    apply sqmod
    · exact fun h => absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two prim).1 h) (by omega)
    · exact fun h => absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prim).1 h) (by omega)
  have a := (square r hr rr).pow j
  have b := ((square s hs (by omega)).pow (d/2)).mul_right s
  have e : r ^ (2*j) * s^d ≡ s [MOD 3] := by
    rw [show d = 2*(d/2)+1 by omega, pow_succ, pow_mul, pow_mul]
    simpa using a.mul b
  rw [← form] at e
  change (u+6)%3 = s%3 at e
  omega

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2.H1 := by
  intro cubic higher u r s j d ou nu hr hs hrs rr ss rm sm jj dd shape hφ hσ three bound
  by_cases small : j = 1 ∧ d = 1
  · obtain ⟨rfl,rfl⟩ := small
    simp only [mul_one, pow_one] at shape
    obtain ⟨s3,r3,eq27,dv⟩ := cubeFilter ou nu hr hs hrs shape hφ hσ three
    exact cubic u r s ou nu hr hs hrs rr ss rm sm r3 s3 eq27 dv shape hφ hσ three bound
  · apply higher u r s j d ou nu hr hs hrs rr ss rm sm jj dd (by omega)
      (rightResidue hr hs rr ss dd shape (leftResidue nu hσ)) _ shape hφ hσ three bound
    have co := (((Nat.coprime_primes hr hs).2 hrs).pow_left (2*j)).pow_right d
    rw [shape, Nat.totient_mul co, Nat.totient_prime_pow hr (by omega),
      Nat.totient_prime_pow hs (by omega)] at hφ
    rw [shape, isMultiplicative_sigma.map_mul_of_coprime co,
      sigma_one_apply_prime_pow hr, sigma_one_apply_prime_pow hs] at hσ
    rw [hφ,hσ,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact (pow_dvd_pow 24 three).trans (joint ou nu)

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H1_R1
