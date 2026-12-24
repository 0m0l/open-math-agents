import OMAReductions.R_oeis_a064807_R1
import Mathlib

-- Reduction oeis-a064807.R1.H3.R2 of step oeis-a064807.R1.H3
-- Credit: @TexanJimBo

namespace OMA.R_oeis_a064807_R1_H3_R2
open ArithmeticFunction

/- Here k is the abundancy, so sigma 1 n = n * k. The split isolates the
   multiple-of-nine obstruction, strips off one exceptional prime power
   at residue five, and forces all primes congruent to two modulo three
   to occur to even order at residue seven in the other cases. -/

/-- The large 3-adic valuation case, common to both residues. -/
def H1 : Prop :=
  ∀ n j : ℕ, 0 < n → 0 < j → sigma 1 n = n * (9 * j) →
    (n % 9 = 5 → 5 ∣ n) ∧ (n % 9 = 7 → 7 ∣ n)

/-- Only one prime power can supply the factor of three. After removing it
    and cancelling the three, both divisor-sum factors are units modulo three. -/
def H2 : Prop :=
  ∀ p e m u j : ℕ, p.Prime → p ≠ 5 → p % 3 = 2 → Odd e →
    0 < m → p.Coprime m → m % 3 = 1 → ¬ 3 ∣ sigma 1 m →
    (p ^ e * m) % 9 = 5 → sigma 1 (p ^ e) = 3 * u →
    ¬ 3 ∣ u → ¬ 3 ∣ j → u * sigma 1 m = p ^ e * m * j → 5 ∣ m

/-- At residue seven the remaining inputs have even exponents at all
    primes congruent to two modulo three and a prescribed cubic divisor sum. -/
def H3 : Prop :=
  ∀ n k : ℕ, 0 < n → n % 9 = 7 → ¬ 9 ∣ k → (Odd n ∨ k ≠ 2) →
    (∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p)) →
    sigma 3 n % 9 = 4 * k % 9 → sigma 1 n = n * k → 7 ∣ n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a064807.R1.H2.R2.lean#L8-L20 (via LTS Wiki)
theorem three_dvd_sigma (n : ℕ) (hn : n % 3 = 2) : 3 ∣ sigma 1 n := by
  have hlocal : ∀ x y : ZMod 3, x * y = 2 → x + y = 0 := by decide
  have hterm (d : ℕ) (hd : d ∈ n.divisors) :
      (d : ZMod 3) + ((n / d : ℕ) : ZMod 3) = 0 := by
    apply hlocal
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1,
      ← ZMod.natCast_mod n 3, hn]
    rfl
  have hsum := Finset.sum_eq_zero hterm
  rw [Finset.sum_add_distrib, Nat.sum_div_divisors] at hsum
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [sigma_one_apply, Nat.cast_sum]
  exact (show ∀ x : ZMod 3, x + x = 0 → x = 0 by decide) _ hsum

theorem nine_cancel {n k : ℕ} (h : ¬ 3 ∣ n) (hd : 9 ∣ n * k) : 9 ∣ k := by
  have hc : Nat.Coprime 3 n := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h
  have hc' : Nat.Coprime 9 n := hc.pow_left 2
  exact hc'.dvd_of_dvd_mul_left hd

/-- A product equal to minus one modulo three has at least one full
    prime-power factor equal to minus one. -/
theorem exceptional_power (n : ℕ) (hn : 0 < n) (h : n % 3 = 2) :
    ∃ p ∈ n.primeFactors, p ^ n.factorization p % 3 = 2 := by
  by_contra! hnone
  have hprod : (n : ZMod 3) = 1 := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn.ne', Nat.cast_prod]
    apply Finset.prod_eq_one
    intro p hp
    have hd : p ^ n.factorization p ∣ n :=
      ⟨n / p ^ n.factorization p, (Nat.ordProj_mul_ordCompl_eq_self n p).symm⟩
    have h0 : ¬ 3 ∣ p ^ n.factorization p := fun h0 => (show ¬ 3 ∣ n by omega) (h0.trans hd)
    have h1 : p ^ n.factorization p % 3 = 1 := by have := hnone p hp; omega
    rw [← ZMod.natCast_mod _ 3, h1, Nat.cast_one]
  have hv := congrArg ZMod.val hprod
  rw [ZMod.val_natCast, h] at hv
  exact (by decide : (2 : ℕ) ≠ (1 : ZMod 3).val) hv

theorem power_sign (p e : ℕ) (hp : p % 3 = 2) (he : Odd e) : p ^ e % 3 = 2 := by
  obtain ⟨t, rfl⟩ := he
  have hs : p ^ 2 ≡ 1 [MOD 3] := by
    change p ^ 2 % 3 = 1 % 3
    rw [sq, Nat.mul_mod, hp]
  have ht : (p ^ 2) ^ t % 3 = 1 ^ t % 3 := hs.pow t
  rw [pow_succ, pow_mul, Nat.mul_mod, ht, one_pow, hp]
  decide

theorem sign_power (p e : ℕ) (h : p ^ e % 3 = 2) : p % 3 = 2 ∧ Odd e := by
  have ho : Odd e := by
    rcases Nat.even_or_odd e with he | he
    · obtain ⟨a, rfl⟩ := he
      rw [pow_add, Nat.mul_mod] at h
      have ha : p ^ a % 3 = 0 ∨ p ^ a % 3 = 1 ∨ p ^ a % 3 = 2 := by omega
      rcases ha with ha | ha | ha <;> rw [ha] at h <;> contradiction
    · exact he
  refine ⟨?_, ho⟩
  have he : e ≠ 0 := by rintro rfl; contradiction
  have h0 : ¬ 3 ∣ p := fun hd => (show ¬ 3 ∣ p ^ e by omega) (dvd_pow hd he)
  have h1 : p % 3 ≠ 1 := by
    intro h1
    have hp : p ≡ 1 [MOD 3] := h1
    have ht : p ^ e % 3 = 1 ^ e % 3 := hp.pow e
    rw [one_pow, h] at ht
    contradiction
  omega

/-- A prime of negative sign occurring to odd order would put a factor
    of three in each of two coprime parts of the divisor sum. -/
theorem even_orders (n k : ℕ) (hn : 0 < n) (hr : n % 9 = 7)
    (hk : ¬ 9 ∣ k) (hs : sigma 1 n = n * k) :
    ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p) := by
  intro p hp hp3
  rcases Nat.even_or_odd (n.factorization p) with he | he
  · exact he
  let m := n / p ^ n.factorization p
  have hfac : p ^ n.factorization p * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hpow := power_sign p _ hp3 he
  have hmr : m % 3 = 2 := by
    have hr' : n % 3 = 1 := by omega
    rw [← hfac, Nat.mul_mod, hpow] at hr'
    omega
  have hc : Nat.Coprime p m := Nat.coprime_ordCompl hp hn.ne'
  exfalso
  apply hk
  apply nine_cancel (n := n) (by omega)
  rw [← hs, ← hfac, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _)]
  exact Nat.mul_dvd_mul (three_dvd_sigma _ hpow) (three_dvd_sigma _ hmr)

/- For complementary divisors x and y the sum is minus the cube of x
    modulo nine. Each divisor occurs twice on summing the left side. -/
set_option maxHeartbeats 1000000 in
theorem cubic_constraint (n k : ℕ) (hr : n % 9 = 7) (hs : sigma 1 n = n * k) :
    sigma 3 n % 9 = 4 * k % 9 := by
  have hlocal : ∀ x y : ZMod 9, x * y = 7 → x + y = 8 * x ^ 3 := by decide
  have hterm (d : ℕ) (hd : d ∈ n.divisors) :
      (d : ZMod 9) + ((n / d : ℕ) : ZMod 9) = 8 * (d : ZMod 9) ^ 3 := by
    apply hlocal
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1,
      ← ZMod.natCast_mod n 9, hr]
    rfl
  have hsum := Finset.sum_congr rfl hterm
  rw [Finset.sum_add_distrib, Nat.sum_div_divisors, ← Finset.mul_sum] at hsum
  have hs' : (sigma 1 n : ZMod 9) = 7 * k := by
    rw [hs, Nat.cast_mul, ← ZMod.natCast_mod n 9, hr]
    rfl
  have hcast : (sigma 1 n : ZMod 9) + sigma 1 n = 8 * (sigma 3 n : ZMod 9) := by
    rw [sigma_one_apply, sigma_apply, Nat.cast_sum, Nat.cast_sum]
    simp only [Nat.cast_pow]
    exact hsum
  rw [hs'] at hcast
  have aux : ∀ x y : ZMod 9, 7 * x + 7 * x = 8 * y → y = 4 * x := by decide
  rw [← ZMod.val_natCast 9 (sigma 3 n), ← ZMod.val_natCast 9 (4 * k), Nat.cast_mul,
    Nat.cast_ofNat, aux _ _ hcast]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a064807_R1.H3 := by
  intro high five seven n hn hd hc
  obtain ⟨k, hs⟩ := hd
  by_cases h9 : 9 ∣ k
  · obtain ⟨j, rfl⟩ := h9
    have hpos := sigma_pos 1 n hn.ne'
    have hj : 0 < j := by
      by_contra! h
      rw [show j = 0 by omega, mul_zero, mul_zero] at hs
      omega
    exact high n j hn hj hs
  constructor
  · intro hr
    have hr3 : n % 3 = 2 := by omega
    obtain ⟨p, hp, hpow⟩ := exceptional_power n hn hr3
    by_cases h5 : p = 5
    · exact h5 ▸ (Nat.mem_primeFactors.mp hp).2.1
    have hpr := Nat.prime_of_mem_primeFactors hp
    let e := n.factorization p
    let m := n / p ^ e
    have hfac : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hpm : Nat.Coprime p m := Nat.coprime_ordCompl hpr hn.ne'
    have hm : 0 < m := Nat.ordCompl_pos p hn.ne'
    have hmr : m % 3 = 1 := by
      rw [← hfac, Nat.mul_mod, hpow] at hr3
      omega
    have hsig : sigma 1 (p ^ e) * sigma 1 m = n * k := by
      rw [← isMultiplicative_sigma.map_mul_of_coprime (hpm.pow_left e), hfac, hs]
    have h3 : 3 ∣ n * k := hs ▸ three_dvd_sigma _ hr3
    obtain ⟨j, rfl⟩ := ((show Nat.Prime 3 by decide).dvd_mul.mp h3).resolve_left (by omega)
    obtain ⟨u, hu⟩ := three_dvd_sigma _ hpow
    have heq : u * sigma 1 m = n * j := by
      rw [hu, mul_assoc, mul_left_comm n] at hsig
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hsig
    have hj : ¬ 3 ∣ j := by omega
    have hunit : ¬ 3 ∣ u * sigma 1 m := by
      rw [heq]
      exact (show Nat.Prime 3 by decide).not_dvd_mul (by omega) hj
    obtain ⟨hp3, he⟩ := sign_power p e hpow
    have hm5 := five p e m u j hpr h5 hp3 he hm hpm hmr
      (fun hx => hunit (dvd_mul_of_dvd_right hx u)) (by rw [hfac, hr]) hu
      (fun hx => hunit (dvd_mul_of_dvd_left hx _)) hj (by rw [hfac, heq])
    rw [← hfac]
    exact dvd_mul_of_dvd_right hm5 _
  · intro hr
    refine seven n k hn hr h9 ?_ (even_orders n k hn hr h9 hs) (cubic_constraint n k hr hs) hs
    exact hc.imp_right (fun h hk => h (by rw [hs, hk, mul_comm]))

end OMA.R_oeis_a064807_R1_H3_R2
