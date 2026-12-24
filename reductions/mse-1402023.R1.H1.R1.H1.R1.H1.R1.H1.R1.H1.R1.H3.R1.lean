import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Truncation

private theorem geom_pair (p e : ℕ) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) =
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range e, (p ^ 2) ^ j := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 2 * (e + 1) + 1 = (2 * e + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      pow_succ p (2 * e), pow_succ p (2 * e + 1), pow_mul]
    ring

private theorem geom_binomial (d e : ℕ) :
    (∑ i ∈ Finset.range e, (d + 1) ^ i) =
      ∑ i ∈ Finset.range e, e.choose (i + 1) * d ^ i := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases e with _ | e
    · simp
    · rw [Finset.sum_range_succ' (fun i => (e + 1).choose (i + 1) * (0 : ℕ) ^ i)]
      simp
  · apply Nat.eq_of_mul_eq_mul_left hd
    apply Nat.add_right_cancel (m := 1)
    have h := geom_sum_mul_add d e
    rw [mul_comm d, h]
    conv_lhs => rw [add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, one_mul,
      pow_succ, Finset.mul_sum]
    simp only [Nat.cast_id, mul_comm, mul_assoc, add_comm]

theorem factor_mod (p e r : ℕ) (hpo : Odd p) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) ≡
    (1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j) [MOD 2 ^ (3 * r + 1)] := by
  rw [geom_pair]
  have hp : 1 ≤ p ^ 2 := one_le_pow₀ hpo.pos
  have hgeom := geom_binomial (p ^ 2 - 1) e
  rw [Nat.sub_add_cancel hp] at hgeom
  rw [hgeom]
  let d := p ^ 2 - 1
  let c := p + p ^ 2
  have hd : 8 ∣ d := Nat.eight_dvd_sq_sub_one_of_odd hpo
  have hc : 2 ∣ c := even_iff_two_dvd.mp (hpo.add_odd hpo.pow)
  have hcd : 2 ^ (3 * r + 1) ∣ c * d ^ r := by
    rw [Nat.add_comm (3 * r), pow_add, pow_one, pow_mul]
    exact Nat.mul_dvd_mul hc (pow_dvd_pow_of_dvd hd r)
  change 1 + c * (∑ i ∈ Finset.range e, e.choose (i + 1) * d ^ i) ≡
    1 + c * (∑ i ∈ Finset.range r, e.choose (i + 1) * d ^ i) [MOD 2 ^ (3 * r + 1)]
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  let term (i : ℕ) : ZMod (2 ^ (3 * r + 1)) := (c : ZMod (2 ^ (3 * r + 1))) * ↑(e.choose (i + 1) * d ^ i)
  change ∑ i ∈ Finset.range e, term i = ∑ i ∈ Finset.range r, term i
  calc
    _ = ∑ i ∈ Finset.range (max e r), term i := by
      apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
      intro i _ hei
      have hz : e.choose (i + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range, not_lt] at hei; omega)
      simp [term, hz]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
      intro i _ hei
      have hi : r ≤ i := by simpa only [Finset.mem_range, not_lt] using hei
      have hdiv := hcd.trans (Nat.mul_dvd_mul_left c (pow_dvd_pow d hi))
      change (c : ZMod (2 ^ (3 * r + 1))) * ↑(e.choose (i + 1) * d ^ i) = 0
      rw [← Nat.cast_mul, mul_left_comm, Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hdiv, mul_zero]

theorem sigma_mod (b t r : ℕ) (hb : Odd b) (ht : t ≠ 0) :
    σ 1 (b ^ (2 * t)) ≡
    (∏ p ∈ b.primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, (b.factorization p * t).choose (j + 1) * (p ^ 2 - 1) ^ j)) [MOD 2 ^ (3 * r + 1)] := by
  have he : 2 * t ≠ 0 := Nat.mul_ne_zero (by decide) ht
  rw [sigma_one_apply, Nat.sum_divisors (pow_ne_zero _ hb.pos.ne'), Nat.primeFactors_pow _ he]
  apply Nat.ModEq.prod
  intro p hp
  have hpo := hb.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hpow : (b ^ (2 * t)).factorization p = 2 * (b.factorization p * t) := by
    simp [Nat.factorization_pow, mul_comm, mul_left_comm, mul_assoc]
  rw [hpow]
  exact factor_mod p _ r hpo

theorem filter (b t : ℕ) (hb : Odd b) (ht : t ≠ 0)
    (h : σ 1 (b ^ (2 * t)) % 2 ^ (2 * t + 1) = 1) :
    (∏ p ∈ b.primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5, (b.factorization p * t).choose (j + 1) * (p ^ 2 - 1) ^ j)) % 2 ^ min 16 (2 * t + 1) = 1 := by
  have hm : (2 : ℕ) ^ min 16 (2 * t + 1) ∣ 2 ^ (2 * t + 1) :=
    pow_dvd_pow 2 (min_le_right _ _)
  have hm' : (2 : ℕ) ^ min 16 (2 * t + 1) ∣ 65536 :=
    pow_dvd_pow 2 (min_le_left _ _)
  have h' : σ 1 (b ^ (2 * t)) ≡ 1 [MOD 2 ^ (2 * t + 1)] :=
    h.trans (Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))).symm
  have ht' := ((sigma_mod b t 5 hb ht).of_dvd hm').symm.trans (h'.of_dvd hm)
  have hsmall : 1 < (2 : ℕ) ^ min 16 (2 * t + 1) :=
    one_lt_pow₀ (by decide) (by omega)
  exact (show _ % _ = _ % _ from ht').trans (Nat.mod_eq_of_lt hsmall)

end Truncation


namespace Composite

theorem factor_minus (u v : ℕ) : (2 ^ v - 1) * (∑ i ∈ Finset.range u, (2 ^ v) ^ i) = 2 ^ (u * v) - 1 := by
  rw [Nat.mul_comm u v, pow_mul, mul_comm]
  exact geom_sum_mul_of_one_le Nat.one_le_two_pow u

theorem least_factor (t : ℕ) (ht : 5 ≤ t) (htodd : Odd t) (hnp : ¬ t.Prime) :
    let u := t.minFac
    let v := t / u
    u.Prime ∧ 1 < v ∧ t = u * v ∧ Nat.Coprime (2 ^ v - 1) (∑ i ∈ Finset.range u, (2 ^ v) ^ i) := by
  dsimp
  let u := t.minFac
  let v := t / u
  have hu : u.Prime := Nat.minFac_prime (by omega)
  have htu : u ∣ t := Nat.minFac_dvd t
  have htv : v ∣ t := Nat.div_dvd_of_dvd htu
  have htv' : u * v = t := Nat.mul_div_cancel' htu
  have hv : 1 < v := lt_of_lt_of_le hu.one_lt (Nat.minFac_le_div (by omega) hnp)
  have huo : Odd u := htodd.of_dvd_nat htu
  have hC : Nat.Coprime v (u - 1) := by
    apply Nat.coprime_of_lt_minFac (by have := hu.one_lt; omega)
    exact (Nat.sub_lt hu.pos (by decide)).trans_le
      (Nat.minFac_le_of_dvd (Nat.minFac_prime hv.ne').two_le ((Nat.minFac_dvd v).trans htv))
  have huX : ¬ u ∣ 2 ^ v - 1 := by
    intro h
    have hF : u ∣ 2 ^ (u - 1) - 1 :=
      Nat.dvd_iff_mod_eq_zero.mpr (Nat.pow_card_sub_one_sub_one_mod_card hu huo.coprime_two_left)
    have hg := Nat.dvd_gcd h hF
    rw [Nat.pow_sub_one_gcd_pow_sub_one, hC.gcd_eq_one, pow_one] at hg
    exact hu.not_dvd_one hg
  have hcop : Nat.Coprime (2 ^ v - 1) (∑ i ∈ Finset.range u, (2 ^ v) ^ i) := by
    by_contra h
    obtain ⟨p, hp, hpx, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hpow : ((2 ^ v : ℕ) : ZMod p) = 1 := by
      have hz := (ZMod.natCast_eq_zero_iff (2 ^ v - 1) p).mpr hpx
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one] at hz
      exact sub_eq_zero.mp hz
    have hqu : (((∑ i ∈ Finset.range u, (2 ^ v) ^ i) : ℕ) : ZMod p) = u := by
      simp only [Nat.cast_sum, Nat.cast_pow]
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hpow
      simp [hpow]
    have hpu : p ∣ u := (ZMod.natCast_eq_zero_iff u p).mp
      (hqu ▸ (ZMod.natCast_eq_zero_iff _ _).mpr hpq)
    have hpeq := (Nat.prime_dvd_prime_iff_eq hp hu).mp hpu
    exact huX (hpeq ▸ hpx)
  exact ⟨hu, hv, htv'.symm, hcop⟩

end Composite


namespace Cofactor

theorem three_factor (t : ℕ) (hto : Odd t) :
    3 * ((2 ^ t + 1) / 3) = 2 ^ t + 1 := by
  apply Nat.mul_div_cancel'
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [show (2 : ZMod 3) = -1 by decide, hto.neg_one_pow, neg_add_cancel]

theorem coprime_plus (t : ℕ) (ht : 5 ≤ t) (htp : t.Prime) (hto : Odd t) :
    Nat.Coprime 3 ((2 ^ t + 1) / 3) := by
  let q := (2 ^ t + 1) / 3
  have hq := three_factor t hto
  change 3 * q = 2 ^ t + 1 at hq
  have hq0 : q ≠ 0 := by intro h0; simp [h0] at hq
  have hthree : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨hthree⟩
  have ht3 : ¬ 3 ∣ t := by
    rw [Nat.prime_dvd_prime_iff_eq hthree htp]
    omega
  have h := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
    (by decide) (by decide) (by decide) hto
  rw [one_pow, show 2 + 1 = 3 by decide, padicValNat_self,
    padicValNat.eq_zero_of_not_dvd ht3, add_zero, ← hq,
    padicValNat.mul (by decide) hq0, padicValNat_self] at h
  rw [hthree.coprime_iff_not_dvd]
  intro hd
  change 3 ∣ q at hd
  have hp := (padicValNat_dvd_iff_le hq0).mp
    (show 3 ^ 1 ∣ q by simpa using hd)
  omega

end Cofactor
open ArithmeticFunction
open scoped ArithmeticFunction.sigma


private theorem neighbor_coprime (t : ℕ) (ht : 0 < t) :
    Nat.Coprime (2 ^ t - 1) (2 ^ t + 1) := by
  have hX : 1 ≤ (2 : ℕ) ^ t := Nat.one_le_two_pow
  have hsum : 2 ^ t + 1 = 2 + (2 ^ t - 1) := by omega
  rw [hsum, Nat.coprime_add_self_right, Nat.coprime_two_right]
  have he : Even ((2 : ℕ) ^ t) := even_two.pow_of_ne_zero ht.ne'
  obtain ⟨j, hj⟩ := he
  exact ⟨j - 1, by omega⟩

private theorem sigma_split {p q k n : ℕ} (h : p.Coprime q) :
    σ k ((p * q) ^ n) = σ k (p ^ n) * σ k (q ^ n) := by
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (h.pow n n)]

private theorem cutoff_le (t : ℕ) : (2 : ℕ) ^ (2 * t + 1) ∣ 2 ^ (3 * ((2 * t + 2) / 3) + 1) := by
  exact pow_dvd_pow 2 (by omega)

private theorem sigma_to_product (b t : ℕ) (hb : Odd b) (ht : t ≠ 0) :
    σ 1 (b ^ (2 * t)) ≡
    (∏ p ∈ b.primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range ((2 * t + 2) / 3), (b.factorization p * t).choose (j + 1) * (p ^ 2 - 1) ^ j)) [MOD 2 ^ (2 * t + 1)] :=
  (Truncation.sigma_mod b t ((2 * t + 2) / 3) hb ht).of_dvd (cutoff_le t)

private theorem geom_to_factor (p t : ℕ) (hp : Odd p) :
    (∑ i ∈ Finset.range (2 * t + 1), p ^ i) ≡
    (1 + (p + p ^ 2) * ∑ j ∈ Finset.range ((2 * t + 2) / 3), t.choose (j + 1) * (p ^ 2 - 1) ^ j) [MOD 2 ^ (2 * t + 1)] :=
  (Truncation.factor_mod p t ((2 * t + 2) / 3) hp).of_dvd (cutoff_le t)

private theorem mod_transfer {t x y : ℕ}
    (hxy : x ≡ y [MOD 2 ^ (2 * t + 1)]) (h : x % 2 ^ (2 * t + 1) = 1) :
    y % 2 ^ (2 * t + 1) = 1 :=
  (show x % _ = y % _ from hxy).symm.trans h

/-- Both the minus factor and the cofactor of 3 are prime. -/
def H1 : Prop :=
  ∀ t p q : ℕ, 5 ≤ t → Odd t → 3 * p = 2 ^ t + 1 → q + 1 = 2 ^ t →
    let geom (x : ℕ) := ∑ i ∈ Finset.range (2 * t + 1), x ^ i
    (geom 3 * geom p * geom q) % 2 ^ (2 * t + 1) ≠ 1

/-- A composite half-exponent gives two coprime factors of the minus factor. -/
def H2 : Prop :=
  ∀ t : ℕ, 5 ≤ t → Odd t → ¬ t.Prime →
    let u := t.minFac
    let v := t / u
    let A := 2 ^ v - 1
    let B := (∑ i ∈ Finset.range u, (2 ^ v) ^ i)
    let C := 2 ^ t + 1
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (product A r * product B r * product C r) % 2 ^ (2 * t + 1) ≠ 1

/-- The half-exponent is prime and the minus factor is composite. -/
def H3 : Prop :=
  ∀ t : ℕ, 5 ≤ t → Odd t → t.Prime → ¬ (2 ^ t - 1).Prime →
    let A := 2 ^ t - 1
    let B := (2 ^ t + 1) / 3
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (poly 3 t r * product A r * product B r) % 2 ^ (2 * t + 1) ≠ 1

/-- The minus factor is prime and the cofactor of 3 is composite. -/
def H4 : Prop :=
  ∀ t : ℕ, 5 ≤ t → Odd t → t.Prime → (2 ^ t - 1).Prime →
    ¬ ((2 ^ t + 1) / 3).Prime →
    let B := (2 ^ t + 1) / 3
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (poly 3 t r * poly (2 ^ t - 1) t r * product B r) % 2 ^ (2 * t + 1) ≠ 1

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 a ha ham hid
  let t := (a + 1) / 2
  have htk : 2 * t = a + 1 := by dsimp [t]; omega
  have hta : 2 * t + 1 = a + 2 := by omega
  have ht : 5 ≤ t := by omega
  have hto : Odd t := ⟨a / 4, by dsimp [t]; omega⟩
  rw [← hta, ← htk] at hid
  have hodd : Odd ((2 : ℕ) ^ (2 * t) - 1) := by
    have he : Even ((2 : ℕ) ^ (2 * t)) := even_two.pow_of_ne_zero (by omega)
    have hp : 1 ≤ (2 : ℕ) ^ (2 * t) := Nat.one_le_two_pow
    obtain ⟨j, hj⟩ := he
    exact ⟨j - 1, by omega⟩
  have hc := Truncation.filter _ t hodd (by omega) hid
  have ht0 : t ≠ 0 := by omega
  have hfactor : (2 ^ t - 1) * (2 ^ t + 1) = 2 ^ (2 * t) - 1 := by
    calc
      _ = (2 ^ t) ^ 2 - (1 : ℕ) ^ 2 := by
        simp only [Nat.pow_two_sub_pow_two, mul_comm]
      _ = _ := by rw [one_pow, ← pow_mul, Nat.mul_comm t 2]
  have hmo : Odd ((2 : ℕ) ^ t - 1) := hodd.of_dvd_nat ⟨_, hfactor.symm⟩
  have hpo : Odd ((2 : ℕ) ^ t + 1) :=
    hodd.of_dvd_nat ⟨_, hfactor.symm.trans (mul_comm _ _)⟩
  rw [← hfactor, sigma_split (neighbor_coprime t (by omega))] at hid
  by_cases htp : t.Prime
  · have hplus := Cofactor.three_factor t hto
    have hpco := Cofactor.coprime_plus t ht htp hto
    have hqo : Odd ((2 ^ t + 1) / 3) := hpo.of_dvd_nat ⟨3, hplus.symm.trans (mul_comm _ _)⟩
    rw [← hplus, sigma_split hpco, sigma_one_apply_prime_pow (by decide : Nat.Prime 3)] at hid
    by_cases hqm : (2 ^ t - 1).Prime
    · rw [sigma_one_apply_prime_pow hqm] at hid
      by_cases hpm : ((2 ^ t + 1) / 3).Prime
      · rw [sigma_one_apply_prime_pow hpm] at hid
        exact h1 t _ _ ht hto hplus (Nat.sub_add_cancel (Nat.one_le_two_pow (n := t))) (by
          simpa only [mul_comm, mul_left_comm, mul_assoc] using hid)
      · have hmod := ((geom_to_factor 3 t (by decide)).mul
          (geom_to_factor _ t hmo)).mul (sigma_to_product _ t hqo ht0)
        exact h4 t ht hto htp hqm hpm hc
          (mod_transfer hmod (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hid))
    · have hmod := ((geom_to_factor 3 t (by decide)).mul
        (sigma_to_product _ t hmo ht0)).mul (sigma_to_product _ t hqo ht0)
      exact h3 t ht hto htp hqm hc
        (mod_transfer hmod (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hid))
  · obtain ⟨_, _, huv, hco⟩ := Composite.least_factor t ht hto htp
    have hm := Composite.factor_minus t.minFac (t / t.minFac)
    rw [← huv] at hm
    rw [← hm, sigma_split hco] at hid
    have hao := hmo.of_dvd_nat ⟨_, hm.symm⟩
    have hbo := hmo.of_dvd_nat ⟨_, hm.symm.trans (mul_comm _ _)⟩
    have hmod := ((sigma_to_product _ t hao ht0).mul
      (sigma_to_product _ t hbo ht0)).mul (sigma_to_product _ t hpo ht0)
    exact h2 t ht hto htp hc (mod_transfer hmod hid)


end OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
