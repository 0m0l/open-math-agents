import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H2_R1_H1_R1
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Cyclotomic Lower Bound Exceeding Largest Prime Factor of Even Index

For `2 ≤ x`, `2 ≤ k`, `(x ≠ 2 ∨ k ≠ 3)`, `(2 * k).primeFactors.sup id ≤ k`, while
`|Φ_{2k}(x)| > k`:
- For `x ≥ 3`: `(x - 1)^φ(2k) < |Φ_{2k}(x)|` with `k ≤ φ(2k)^2 ≤ 2^φ(2k)`.
- For `x = 2`, `Even k`: `Φ_{2k}(2) = Φ_k(4) > 3^φ(k) ≥ k`.
- For `x = 2`, `Odd k ≥ 5`: `‖2 - ζ‖^2 = 5 - 4 Re(ζ) ≥ 3^(1 - Re(ζ))` by convexity
  of `exp`, and `∑_{ζ} Re(ζ) = μ(2k) ≤ 1`, giving `|Φ_{2k}(2)|^2 ≥ 3^(φ(2k) - 1) > k^2`.
-/

-- Credit: @longvvy

open Polynomial

private lemma primeFactors_sup_two_mul_le {k : ℕ} (hk : 2 ≤ k) :
    (2 * k).primeFactors.sup id ≤ k := by
  refine Finset.sup_le fun p hp => ?_
  have hmem := Nat.mem_primeFactors.mp hp
  rcases hmem.1.dvd_mul.mp hmem.2.1 with h2 | hk'
  · exact (Nat.le_of_dvd (by decide) h2).trans hk
  · exact Nat.le_of_dvd (by omega) hk'

private lemma le_sq_totient_of_odd : ∀ n : ℕ, Odd n → n ≤ (Nat.totient n) ^ 2
  | 0, h => absurd h (by decide)
  | 1, _ => by simp
  | n + 2, hn => by
    let m := n + 2
    have hm_odd : Odd m := hn
    have hm1 : 1 < m := by omega
    have hm0 : m ≠ 0 := by omega
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1.ne'
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hp3 : 3 ≤ p := by
      have hp2 : p ≠ 2 := by
        intro h
        rw [h] at hp_dvd
        exact absurd (Nat.even_iff.mpr (Nat.dvd_iff_mod_eq_zero.mp hp_dvd))
          (Nat.not_even_iff_odd.mpr hm_odd)
      have := hp.two_le
      omega
    let e := m.factorization p
    have he_pos : 0 < e := hp.factorization_pos_of_dvd hm0 hp_dvd
    let r := m / p ^ e
    have hr_mul : p ^ e * r = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h, mul_zero] at hr_mul
        omega
      · exact h
    have hr_lt : r < m := by
      have hpe : 1 < p ^ e := one_lt_pow₀ (by omega) he_pos.ne'
      calc r = 1 * r := (one_mul r).symm
        _ < p ^ e * r := mul_lt_mul_of_pos_right hpe hr_pos
        _ = m := hr_mul
    have hr_odd : Odd r := by
      rw [← hr_mul] at hm_odd
      exact (Nat.odd_mul.mp hm_odd).2
    have hcop : Nat.Coprime (p ^ e) r := by
      have hnot : ¬ p ∣ r := Nat.not_dvd_ordCompl hp hm0
      exact (hp.coprime_iff_not_dvd.mpr hnot).pow_left e
    have htot_m : Nat.totient m = Nat.totient (p ^ e) * Nat.totient r := by
      rw [← hr_mul]
      exact Nat.totient_mul hcop
    have hpe_le : p ^ e ≤ (Nat.totient (p ^ e)) ^ 2 := by
      rw [Nat.totient_prime_pow hp he_pos]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt he_pos) with h1 | h2
      · rw [← h1]
        simp only [Nat.sub_self, pow_zero, one_mul, pow_one]
        zify [show 1 ≤ p by omega]
        nlinarith [hp3]
      · have h2p : 2 ≤ p - 1 := by omega
        have hpe2 : 1 ≤ p ^ (e - 2) := Nat.one_le_pow _ _ hp.pos
        have hsq1 : 1 ≤ (p - 1) ^ 2 := by nlinarith
        have hexp : 2 * (e - 1) = e + (e - 2) := by omega
        calc p ^ e = p ^ e * 1 := (mul_one _).symm
          _ ≤ p ^ e * (p ^ (e - 2) * (p - 1) ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hpe2 hsq1)
          _ = (p ^ e * p ^ (e - 2)) * (p - 1) ^ 2 := by ring
          _ = p ^ (2 * (e - 1)) * (p - 1) ^ 2 := by rw [← pow_add, hexp]
          _ = (p ^ (e - 1) * (p - 1)) ^ 2 := by rw [mul_comm 2 (e - 1), pow_mul, ← mul_pow]
    have ihr : r ≤ (Nat.totient r) ^ 2 := le_sq_totient_of_odd r hr_odd
    calc m = p ^ e * r := hr_mul.symm
      _ ≤ (Nat.totient (p ^ e)) ^ 2 * (Nat.totient r) ^ 2 := Nat.mul_le_mul hpe_le ihr
      _ = (Nat.totient m) ^ 2 := by rw [htot_m, mul_pow]
termination_by n => n
decreasing_by
  change r < n + 2
  exact hr_lt

private lemma le_two_mul_sq_totient {n : ℕ} (hn : 0 < n) : n ≤ 2 * (Nat.totient n) ^ 2 := by
  let e := n.factorization 2
  let r := ordCompl[2] n
  have hr_mul : 2 ^ e * r = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hr_odd : Odd r := Nat.odd_iff.mpr (by
    by_contra h
    have h2 : 2 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
    exact Nat.not_dvd_ordCompl Nat.prime_two hn.ne' h2)
  have hcop : Nat.Coprime (2 ^ e) r := (Nat.coprime_ordCompl Nat.prime_two hn.ne').pow_left e
  have htot : Nat.totient n = Nat.totient (2 ^ e) * Nat.totient r := by
    rw [← hr_mul]
    exact Nat.totient_mul hcop
  have h2e : 2 ^ e ≤ 2 * (Nat.totient (2 ^ e)) ^ 2 := by
    rcases Nat.eq_zero_or_pos e with h0 | he
    · rw [h0]
      simp only [pow_zero, Nat.totient_one, one_pow, mul_one]
      omega
    · rw [Nat.totient_prime_pow Nat.prime_two he]
      norm_num
      have hpow : e ≤ 1 + 2 * (e - 1) := by omega
      calc 2 ^ e ≤ 2 ^ (1 + 2 * (e - 1)) := Nat.pow_le_pow_right (by decide) hpow
        _ = 2 * (2 ^ (e - 1)) ^ 2 := by rw [pow_add, pow_one, mul_comm 2 (e - 1), pow_mul]
  have hr_le : r ≤ (Nat.totient r) ^ 2 := le_sq_totient_of_odd r hr_odd
  calc n = 2 ^ e * r := hr_mul.symm
    _ ≤ (2 * (Nat.totient (2 ^ e)) ^ 2) * (Nat.totient r) ^ 2 := Nat.mul_le_mul h2e hr_le
    _ = 2 * (Nat.totient n) ^ 2 := by rw [htot, mul_pow, mul_assoc]

private lemma sq_le_two_pow {t : ℕ} (ht : 4 ≤ t) : t ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma two_mul_sq_le_three_pow {t : ℕ} (ht : 2 ≤ t) : 2 * t ^ 2 ≤ 3 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : 2 * (k + 1) ^ 2 ≤ 3 * (2 * k ^ 2) := by nlinarith
    calc 2 * (k + 1) ^ 2 ≤ 3 * (2 * k ^ 2) := hstep
      _ ≤ 3 * 3 ^ k := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (k + 1) := by rw [pow_succ']

private lemma pow_four_lt_three_pow_pred {t : ℕ} (ht : 10 ≤ t) : t ^ 4 < 3 ^ (t - 1) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hk2 : 10 * k ≤ k ^ 2 := by nlinarith
    have hk3 : 10 * k ^ 2 ≤ k ^ 3 := by nlinarith [show k ^ 3 = k * k ^ 2 by ring]
    have hk4 : 10 * k ^ 3 ≤ k ^ 4 := by nlinarith [show k ^ 4 = k * k ^ 3 by ring]
    have h4 : (k + 1) ^ 4 = k ^ 4 + 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 := by ring
    have hstep : (k + 1) ^ 4 ≤ 3 * k ^ 4 := by omega
    have h1 : k - 1 + 1 = k := by omega
    calc (k + 1) ^ 4 ≤ 3 * k ^ 4 := hstep
      _ < 3 * 3 ^ (k - 1) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 3 ^ (k + 1 - 1) := by rw [← pow_succ', h1, Nat.add_sub_cancel]

private lemma k_le_two_pow_totient_two_mul {k : ℕ} (hk : 2 ≤ k) : k ≤ 2 ^ Nat.totient (2 * k) := by
  have hk0 : 0 < k := by omega
  have h2k : 2 < 2 * k := by omega
  have heven : Even (Nat.totient (2 * k)) := Nat.totient_even h2k
  have hpos : 0 < Nat.totient (2 * k) := Nat.totient_pos.mpr (by omega)
  have hle_sq : k ≤ (Nat.totient (2 * k)) ^ 2 := by
    by_cases he : Even k
    · obtain ⟨m, hm⟩ := he
      have h2dvd : 2 ∣ k := ⟨m, by omega⟩
      have htot : Nat.totient (2 * k) = 2 * Nat.totient k :=
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2dvd
      have h1 := le_two_mul_sq_totient hk0
      rw [htot, mul_pow]
      nlinarith
    · have hodd : Odd k := Nat.not_even_iff_odd.mp he
      have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => he (even_iff_two_dvd.mpr h))
      have htot : Nat.totient (2 * k) = Nat.totient k := by
        rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
      rw [htot]
      exact le_sq_totient_of_odd k hodd
  rcases heven with ⟨t, ht⟩
  rcases Nat.lt_trichotomy t 1 with ht0 | ht1 | ht2
  · omega
  · have htot2 : Nat.totient (2 * k) = 2 := by omega
    rw [htot2] at hle_sq ⊢
    exact hle_sq
  · have h4 : 4 ≤ Nat.totient (2 * k) := by omega
    exact hle_sq.trans (sq_le_two_pow h4)

private lemma nextCoeff_cyclotomic_eq_neg_moebius (n : ℕ) (hn : 0 < n) :
    (cyclotomic n ℤ).nextCoeff = - (ArithmeticFunction.moebius n : ℤ) := by
  have hsum : ∀ m > 0, ∑ d ∈ m.divisors, (cyclotomic d ℤ).nextCoeff = if m = 1 then (-1 : ℤ) else 0 := by
    intro m hm
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h1 | hm2
    · have hm1 : m = 1 := h1.symm
      subst hm1
      simp only [Nat.divisors_one, Finset.sum_singleton, cyclotomic_one, ↓reduceIte]
      rw [← C_1]
      exact Polynomial.nextCoeff_X_sub_C 1
    · have hprod := prod_cyclotomic_eq_X_pow_sub_one hm ℤ
      have hnext := congrArg Polynomial.nextCoeff hprod
      rw [Monic.nextCoeff_prod _ _ (fun d _ => cyclotomic.monic d ℤ)] at hnext
      rw [hnext, if_neg (by omega : m ≠ 1)]
      have hdeg : (X ^ m - (1 : ℤ[X])).natDegree = m := by
        rw [← C_1, natDegree_X_pow_sub_C]
      rw [Polynomial.nextCoeff, if_neg (by rw [hdeg]; omega), hdeg]
      simp [coeff_X_pow, show m - 1 ≠ m by omega, coeff_one, show m - 1 ≠ 0 by omega]
  have h := ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq.mp hsum n hn
  rw [Finset.sum_eq_single (n, 1)] at h
  · simpa using h.symm
  · intro x hx hne
    obtain ⟨hx1, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    by_cases h1 : x.2 = 1
    · rw [h1, mul_one] at hx1
      exact absurd (Prod.ext hx1 h1) hne
    · simp [h1]
  · intro hnot
    exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, hn.ne'⟩) hnot

private lemma sum_primitiveRoots_re_le_one {n : ℕ} (hn : 0 < n) :
    ∑ ζ ∈ primitiveRoots n ℂ, ζ.re ≤ 1 := by
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  have hcyc := cyclotomic_eq_prod_X_sub_primitiveRoots hζ
  have hnext := congrArg Polynomial.nextCoeff hcyc
  rw [prod_X_sub_C_nextCoeff] at hnext
  have hmap : (cyclotomic n ℂ).nextCoeff = ((cyclotomic n ℤ).nextCoeff : ℂ) := by
    rw [← map_cyclotomic_int n ℂ]
    have hdeg : ((cyclotomic n ℤ).map (Int.castRingHom ℂ)).natDegree = (cyclotomic n ℤ).natDegree :=
      (cyclotomic.monic n ℤ).natDegree_map (Int.castRingHom ℂ)
    simp only [Polynomial.nextCoeff, hdeg]
    split_ifs with h0
    · simp
    · rw [Polynomial.coeff_map, Int.coe_castRingHom]
  rw [hmap, nextCoeff_cyclotomic_eq_neg_moebius n hn] at hnext
  have hsum : ∑ ζ ∈ primitiveRoots n ℂ, ζ = (ArithmeticFunction.moebius n : ℂ) := by
    push_cast at hnext
    exact (neg_inj.mp hnext).symm
  have hre := congrArg Complex.re hsum
  simp only [Complex.re_sum, Complex.intCast_re] at hre
  rw [hre]
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> rw [h] <;> norm_num

private lemma exp_bound_re {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    Real.exp (((1 - x) / 2) * Real.log 9) ≤ 5 - 4 * x := by
  have h0 : 0 ≤ (1 + x) / 2 := by linarith
  have h1 : 0 ≤ (1 - x) / 2 := by linarith
  have hsum : (1 + x) / 2 + (1 - x) / 2 = 1 := by ring
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 9)) h0 h1 hsum
  have hmul : ((1 + x) / 2) • (0 : ℝ) + ((1 - x) / 2) • Real.log 9 = ((1 - x) / 2) * Real.log 9 := by
    rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
  rw [hmul, Real.exp_zero, Real.exp_log (by norm_num)] at hconv
  simp only [smul_eq_mul] at hconv
  linarith

private lemma odd_k_bound {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) :
    k ^ 2 < 3 ^ (Nat.totient k - 1) := by
  have hk_sq : k ≤ (Nat.totient k) ^ 2 := le_sq_totient_of_odd k hodd
  by_cases h10 : 10 ≤ Nat.totient k
  · have hk2 : k ^ 2 ≤ (Nat.totient k) ^ 4 := by
      calc k ^ 2 ≤ ((Nat.totient k) ^ 2) ^ 2 := Nat.pow_le_pow_left hk_sq 2
        _ = (Nat.totient k) ^ 4 := by ring
    exact hk2.trans_lt (pow_four_lt_three_pow_pred h10)
  · have htot_lt : Nat.totient k < 10 := by omega
    have hpf : ∀ p : ℕ, p.Prime → p ∣ k → p = 3 ∨ p = 5 ∨ p = 7 := by
      intro p hprime hpdvd
      have hp_dvd_tot : Nat.totient p ∣ Nat.totient k := Nat.totient_dvd_of_dvd hpdvd
      have hp_pos : 0 < Nat.totient k := Nat.totient_pos.mpr (by omega)
      have hp_le : p - 1 ≤ Nat.totient k := by
        rw [← Nat.totient_prime hprime]
        exact Nat.le_of_dvd hp_pos hp_dvd_tot
      have hp2 : p ≠ 2 := fun h2 => by
        rw [h2] at hpdvd
        exact absurd (Nat.even_iff.mpr (Nat.dvd_iff_mod_eq_zero.mp hpdvd))
          (Nat.not_even_iff_odd.mpr hodd)
      have hp_ge2 := hprime.two_le
      have hle10 : p ≤ 10 := by omega
      interval_cases p
      all_goals first | (simp; done) | (exfalso; exact hp2 rfl) | (exfalso; revert hprime; decide)
    have hnot27 : ¬ 27 ∣ k := fun h => by
      have := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd h)
      have h27 : Nat.totient 27 = 18 := by decide
      omega
    have hnot25 : ¬ 25 ∣ k := fun h => by
      have := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd h)
      have h25 : Nat.totient 25 = 20 := by decide
      omega
    have hnot49 : ¬ 49 ∣ k := fun h => by
      have := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd h)
      have h49 : Nat.totient 49 = 42 := by decide
      omega
    have hnot21 : ¬ 21 ∣ k := fun h => by
      have := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd h)
      have h21 : Nat.totient 21 = 12 := by decide
      omega
    have hnot35 : ¬ 35 ∣ k := fun h => by
      have := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd h)
      have h35 : Nat.totient 35 = 24 := by decide
      omega
    have hnot45 : ¬ 45 ∣ k := fun h => by
      have := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd h)
      have h45 : Nat.totient 45 = 24 := by decide
      omega
    let a := k.factorization 7
    let m1 := ordCompl[7] k
    have hm1_mul : 7 ^ a * m1 = k := Nat.ordProj_mul_ordCompl_eq_self k 7
    have hm1_pos : 0 < m1 := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hm1_mul; omega)
    let b := m1.factorization 5
    let m2 := ordCompl[5] m1
    have hm2_mul : 5 ^ b * m2 = m1 := Nat.ordProj_mul_ordCompl_eq_self m1 5
    have hm2_pos : 0 < m2 := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hm2_mul; omega)
    let c := m2.factorization 3
    let m3 := ordCompl[3] m2
    have hm3_mul : 3 ^ c * m3 = m2 := Nat.ordProj_mul_ordCompl_eq_self m2 3
    have hm3_pos : 0 < m3 := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hm3_mul; omega)
    have hm3_dvd_m2 : m3 ∣ m2 := ⟨3 ^ c, by rw [mul_comm, hm3_mul]⟩
    have hm2_dvd_m1 : m2 ∣ m1 := ⟨5 ^ b, by rw [mul_comm, hm2_mul]⟩
    have hm1_dvd_k : m1 ∣ k := ⟨7 ^ a, by rw [mul_comm, hm1_mul]⟩
    have hm3_dvd_k : m3 ∣ k := hm3_dvd_m2.trans (hm2_dvd_m1.trans hm1_dvd_k)
    have hm3_eq : m3 = 1 := by
      by_contra hne1
      have hm3_gt1 : 1 < m3 := by omega
      let q := m3.minFac
      have hq : q.Prime := Nat.minFac_prime hm3_gt1.ne'
      have hq_dvd_m3 : q ∣ m3 := Nat.minFac_dvd m3
      have hq_cases := hpf q hq (hq_dvd_m3.trans hm3_dvd_k)
      rcases hq_cases with hq3 | hq5 | hq7
      · rw [hq3] at hq_dvd_m3
        exact Nat.not_dvd_ordCompl Nat.prime_three hm2_pos.ne' hq_dvd_m3
      · rw [hq5] at hq_dvd_m3
        exact Nat.not_dvd_ordCompl (by decide : Nat.Prime 5) hm1_pos.ne' (hq_dvd_m3.trans hm3_dvd_m2)
      · rw [hq7] at hq_dvd_m3
        exact Nat.not_dvd_ordCompl (by decide : Nat.Prime 7) (by omega)
          (hq_dvd_m3.trans (hm3_dvd_m2.trans hm2_dvd_m1))
    have hk_eq : k = 7 ^ a * (5 ^ b * 3 ^ c) := by
      rw [← hm1_mul, ← hm2_mul, ← hm3_mul, hm3_eq, mul_one]
    have ha_le : a ≤ 1 := by
      by_contra h
      have h49 : 7 ^ 2 ∣ k := (Nat.pow_dvd_pow 7 (by omega : 2 ≤ a)).trans ⟨m1, hm1_mul.symm⟩
      exact hnot49 h49
    have hb_le : b ≤ 1 := by
      by_contra h
      have h25 : 5 ^ 2 ∣ k :=
        ((Nat.pow_dvd_pow 5 (by omega : 2 ≤ b)).trans ⟨m2, hm2_mul.symm⟩).trans hm1_dvd_k
      exact hnot25 h25
    have hc_le : c ≤ 2 := by
      by_contra h
      have h27 : 3 ^ 3 ∣ k :=
        ((Nat.pow_dvd_pow 3 (by omega : 3 ≤ c)).trans ⟨m3, hm3_mul.symm⟩).trans
          (hm2_dvd_m1.trans hm1_dvd_k)
      exact hnot27 h27
    interval_cases a <;> interval_cases b <;> interval_cases c <;> rw [hk_eq] at hk hnot21 hnot35 hnot45 ⊢
    all_goals first
      | (norm_num at hk; done)
      | (norm_num at hnot21; done)
      | (norm_num at hnot35; done)
      | (norm_num at hnot45; done)
      | (norm_num; decide)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H2_R1_H1_R1.H1 := by
  intro x k hx hk hne
  refine (primeFactors_sup_two_mul_le hk).trans_lt ?_
  by_cases hx3 : 3 ≤ x
  · have h2k1 : 1 < 2 * k := by omega
    have hlt := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n := 2 * k) (q := x) h2k1 (by omega)
    have hpow : 2 ^ Nat.totient (2 * k) ≤ (x - 1) ^ Nat.totient (2 * k) :=
      Nat.pow_le_pow_left (by omega) _
    exact ((k_le_two_pow_totient_two_mul hk).trans hpow).trans_lt hlt
  · have hx2 : x = 2 := by omega
    subst hx2
    by_cases heven : Even k
    · have h2dvd : 2 ∣ k := even_iff_two_dvd.mp heven
      have hexp := cyclotomic_expand_eq_cyclotomic Nat.prime_two h2dvd ℤ
      have hev : (cyclotomic (2 * k) ℤ).eval (2 : ℤ) = (cyclotomic k ℤ).eval (4 : ℤ) := by
        rw [mul_comm 2 k, ← hexp, expand_eval]
        norm_num
      have hlt := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n := k) (q := 4) hk (by decide)
      norm_num at hlt
      rw [← hev] at hlt
      rcases eq_or_lt_of_le hk with rfl | hk3
      · refine lt_of_le_of_lt ?_ hlt
        norm_num [Nat.totient_two]
      · have htot2 : 2 ≤ Nat.totient k := by
          have := Nat.totient_even (by omega : 2 < k)
          have hpos := Nat.totient_pos.mpr (by omega : 0 < k)
          rcases this with ⟨t, ht⟩
          omega
        have hk_le : k ≤ 3 ^ Nat.totient k :=
          (le_two_mul_sq_totient (by omega : 0 < k)).trans (two_mul_sq_le_three_pow htot2)
        exact hk_le.trans_lt hlt
    · have hodd : Odd k := Nat.not_even_iff_odd.mp heven
      have hk3 : k ≠ 3 := hne.resolve_left (by decide)
      have hk2 : k ≠ 2 := fun h => heven (h ▸ by decide)
      have hk4 : k ≠ 4 := fun h => heven (h ▸ by decide)
      have hk5 : 5 ≤ k := by omega
      let n := 2 * k
      have hn : 0 < n := by omega
      have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
      have hcyc := cyclotomic_eq_prod_X_sub_primitiveRoots hζ
      have hev : (((cyclotomic n ℤ).eval (2 : ℤ) : ℤ) : ℂ) = ∏ ζ ∈ primitiveRoots n ℂ, ((2 : ℂ) - ζ) := by
        have h1 := congrArg (Polynomial.eval (2 : ℂ)) hcyc
        simp only [eval_prod, eval_sub, eval_X, eval_C] at h1
        have h2 := cyclotomic.eval_apply (2 : ℤ) n (Int.castRingHom ℂ)
        simp only [Int.coe_castRingHom, Int.cast_ofNat] at h2
        exact h2.symm.trans h1
      have hnorm : (((cyclotomic n ℤ).eval (2 : ℤ)).natAbs : ℝ) ^ 2 =
          ∏ ζ ∈ primitiveRoots n ℂ, (5 - 4 * ζ.re) := by
        have h2 : (((cyclotomic n ℤ).eval (2 : ℤ)).natAbs : ℝ) =
            ‖(((cyclotomic n ℤ).eval (2 : ℤ) : ℤ) : ℂ)‖ := by
          simp
        rw [h2, hev, norm_prod, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun ζ hζ => ?_
        rw [mem_primitiveRoots hn] at hζ
        have h1 : ‖ζ‖ ^ 2 = 1 := by simp [hζ.norm'_eq_one hn.ne']
        rw [Complex.sq_norm] at h1 ⊢
        simp [Complex.normSq_apply] at h1 ⊢
        nlinarith [h1]
      have hprod_le : ∏ ζ ∈ primitiveRoots n ℂ, Real.exp (((1 - ζ.re) / 2) * Real.log 9) ≤
          ∏ ζ ∈ primitiveRoots n ℂ, (5 - 4 * ζ.re) := by
        refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun ζ hζ => ?_
        rw [mem_primitiveRoots hn] at hζ
        have hnorm1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hn.ne'
        have habs : |ζ.re| ≤ 1 := by
          calc |ζ.re| ≤ ‖ζ‖ := Complex.abs_re_le_norm ζ
            _ = 1 := hnorm1
        rw [abs_le] at habs
        exact exp_bound_re habs.1 habs.2
      rw [← Real.exp_sum] at hprod_le
      have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => heven (even_iff_two_dvd.mpr h))
      have htot_n : Nat.totient n = Nat.totient k := by
        dsimp [n]
        rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
      have hcard : (primitiveRoots n ℂ).card = Nat.totient k := by
        rw [Complex.card_primitiveRoots, htot_n]
      have hsum_ge : ((Nat.totient k : ℝ) - 1) * Real.log 3 ≤
          ∑ ζ ∈ primitiveRoots n ℂ, ((1 - ζ.re) / 2) * Real.log 9 := by
        have hre := sum_primitiveRoots_re_le_one hn
        have hlog9 : Real.log 9 = 2 * Real.log 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
          ring
        have hsum_eq : ∑ ζ ∈ primitiveRoots n ℂ, ((1 - ζ.re) / 2) * Real.log 9 =
            (((Nat.totient k : ℝ) - ∑ ζ ∈ primitiveRoots n ℂ, ζ.re) / 2) * Real.log 9 := by
          simp only [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib,
            Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
        rw [hsum_eq, hlog9]
        have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        nlinarith [hre, hlog3]
      have hexp_ge : (3 : ℝ) ^ (Nat.totient k - 1) ≤
          Real.exp (∑ ζ ∈ primitiveRoots n ℂ, ((1 - ζ.re) / 2) * Real.log 9) := by
        have hpos_tot : 1 ≤ Nat.totient k := Nat.totient_pos.mpr (by omega)
        calc (3 : ℝ) ^ (Nat.totient k - 1)
            = Real.exp (((Nat.totient k - 1 : ℕ) : ℝ) * Real.log 3) := by
              rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 3), Real.exp_log (by positivity),
                Real.rpow_natCast]
          _ = Real.exp (((Nat.totient k : ℝ) - 1) * Real.log 3) := by
              rw [Nat.cast_sub hpos_tot, Nat.cast_one]
          _ ≤ Real.exp (∑ ζ ∈ primitiveRoots n ℂ, ((1 - ζ.re) / 2) * Real.log 9) :=
              Real.exp_le_exp.mpr hsum_ge
      have hodd_k := odd_k_bound hk5 hodd
      have hodd_kR : (k : ℝ) ^ 2 < (3 : ℝ) ^ (Nat.totient k - 1) := by exact_mod_cast hodd_k
      have hfinal : (k : ℝ) ^ 2 < (((cyclotomic n ℤ).eval (2 : ℤ)).natAbs : ℝ) ^ 2 :=
        hodd_kR.trans_le (hexp_ge.trans (hprod_le.trans_eq hnorm.symm))
      have hnat_lt : (k : ℝ) < (((cyclotomic n ℤ).eval (2 : ℤ)).natAbs : ℝ) := by
        nlinarith [hfinal]
      exact_mod_cast hnat_lt
