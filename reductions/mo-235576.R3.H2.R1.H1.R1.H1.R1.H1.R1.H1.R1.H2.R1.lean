import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Four-prime-factor cofactors (`25 ∣ b`, `49 ∣ b`, `¬ 11 ∣ b`, `13 ≤ p2 ≤ 67`): exact elimination and finite residual

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2`:
For odd `b` with `¬ 3 ∣ b`, `25 ∣ b`, `49 ∣ b`, `¬ 11 ∣ b`, `ω(b) = 4`, a prime factor `p ∈ [13, 67]`,
and `b ^ 2 - 1 = 2 * (σ(b ^ 2) - b ^ 2)`:
1. Proves `¬ q ∣ σ(b ^ 2)` for `q ∈ {19, 67, 307, 1723}` and universal square-factor rules.
2. Eliminates `p2 ∈ {13, 17, 19, 23, 29, 31}` completely via `2 ≤ e2` and `K = 31` (`1.506 > 1.5`).
3. Eliminates `p2 = 61` and `p2 = 67` completely (pinning `p3` windows and ruling out every prime).
4. Splits cleanly into:
   - `H1`: `37 ∣ b` (hence `1369 ∣ b`) and `∃ p3, p3.Prime ∧ p3 ∣ b ∧ 877 ≤ p3 ∧ p3 ≤ 1291`;
   - `H2`: the 11 remaining exact prime-factor sets `(5, 7, p2, p3)` with `p2 ∈ {41, 43, 47, 53, 59}`.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma prime_pow_sigma_lt {p e : ℕ} (hp : p.Prime) (_he : 1 ≤ e) :
    (p - 1) * sigma 1 (p ^ (2 * e)) < p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have hge : 1 ≤ p := hp.one_le
  have hsum : (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) = p ^ (2 * e + 1) - 1 := by
    induction (2 * e + 1) with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hge
      have hk2 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p hge
      zify [hge, hk1, hk2]
      rw [pow_succ]
      ring
  rw [hsum, pow_succ']
  have hpos : 0 < p * p ^ (2 * e) := Nat.mul_pos hp.pos (pow_pos hp.pos _)
  omega

private lemma prod_primeFactors_sigma_lt : ∀ n : ℕ, 1 < n →
    (∏ p ∈ n.primeFactors, (p - 1)) * sigma 1 (n ^ 2) <
      (∏ p ∈ n.primeFactors, p) * n ^ 2
  | n, hn => by
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn.ne'
    have hpd : p ∣ n := Nat.minFac_dvd n
    have hn0 : n ≠ 0 := by omega
    let a := n.factorization p
    have ha1 : 1 ≤ a := (hp.dvd_iff_one_le_factorization hn0).mp hpd
    let m := n / p ^ a
    have hdvd_pa : p ^ a ∣ n := Nat.ordProj_dvd n p
    have hn_eq : n = p ^ a * m := (Nat.mul_div_cancel' hdvd_pa).symm
    have hpnd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
    have hm0 : m ≠ 0 := by
      intro hm0
      rw [hm0, mul_zero] at hn_eq
      exact hn0 hn_eq
    by_cases hm1 : m = 1
    · have hnp : n = p ^ a := by rw [hn_eq, hm1, mul_one]
      have hpf : n.primeFactors = {p} := by
        rw [hnp]
        exact Nat.primeFactors_prime_pow (by omega) hp
      rw [hpf, Finset.prod_singleton, Finset.prod_singleton, hnp, ← pow_mul, mul_comm a 2]
      exact prime_pow_sigma_lt hp ha1
    · have hm_gt1 : 1 < m := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0, hm1⟩
      have hm_lt : m < n := by
        have hpa_gt1 : 1 < p ^ a := Nat.one_lt_pow (by omega) hp.one_lt
        rw [hn_eq]
        nlinarith
      have ih := prod_primeFactors_sigma_lt m hm_gt1
      have hcop_pm : Nat.Coprime (p ^ a) m :=
        Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hpnd_m)
      have hcop_sq : Nat.Coprime (p ^ (2 * a)) (m ^ 2) := by
        convert hcop_pm.pow 2 2 using 1
        ring
      have hp_not_m : p ∉ m.primeFactors := by
        intro hmem
        exact hpnd_m (Nat.dvd_of_mem_primeFactors hmem)
      have hpf : n.primeFactors = insert p m.primeFactors := by
        rw [hn_eq, Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hm0,
          Nat.primeFactors_prime_pow (by omega) hp]
        ext q
        simp
      have hnsq : n ^ 2 = p ^ (2 * a) * m ^ 2 := by rw [hn_eq]; ring
      have h1 := prime_pow_sigma_lt hp ha1
      have h2_pos : 0 < (∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2) := by
        refine Nat.mul_pos ?_ (lt_of_lt_of_le (pow_pos (Nat.pos_of_ne_zero hm0) 2)
          (self_le_sigma_one (pow_ne_zero 2 hm0)))
        exact Finset.prod_pos fun q hq => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hq).one_lt
      have hmul := Nat.mul_lt_mul_of_pos_right h1 h2_pos
      have hmul2 := Nat.mul_lt_mul_of_pos_left ih (Nat.mul_pos hp.pos (pow_pos hp.pos (2 * a)))
      rw [hpf, Finset.prod_insert hp_not_m, Finset.prod_insert hp_not_m, hnsq,
        isMultiplicative_sigma.map_mul_of_coprime hcop_sq]
      calc ((p - 1) * ∏ q ∈ m.primeFactors, (q - 1)) * (sigma 1 (p ^ (2 * a)) * sigma 1 (m ^ 2))
          = ((p - 1) * sigma 1 (p ^ (2 * a))) * ((∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2)) := by
            ring
        _ < (p * p ^ (2 * a)) * ((∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2)) := hmul
        _ < (p * p ^ (2 * a)) * ((∏ q ∈ m.primeFactors, q) * m ^ 2) := hmul2
        _ = (p * ∏ q ∈ m.primeFactors, q) * (p ^ (2 * a) * m ^ 2) := by ring

private lemma prime_pow_sigma_lower2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow hp]
  have h2e : 2 ≤ 2 * e := by omega
  have hsub : ({2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) ⊆ Finset.range (2 * e + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  have h1 : 2 * e - 2 ∉ ({2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h2 : 2 * e - 1 ∉ ({2 * e} : Finset ℕ) := by simp; omega
  have hsum : p ^ (2 * e - 2) + p ^ (2 * e - 1) + p ^ (2 * e) ≤
      ∑ i ∈ Finset.range (2 * e + 1), p ^ i := by
    calc p ^ (2 * e - 2) + p ^ (2 * e - 1) + p ^ (2 * e)
        = ∑ i ∈ ({2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ), p ^ i := by
          rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]; ring
      _ ≤ ∑ i ∈ Finset.range (2 * e + 1), p ^ i := Finset.sum_le_sum_of_subset hsub
  have hmul := Nat.mul_le_mul_left (p ^ 2) hsum
  have hpow1 : p ^ 2 * p ^ (2 * e - 2) = p ^ (2 * e) := by
    rw [← pow_add, show 2 + (2 * e - 2) = 2 * e by omega]
  have hpow2 : p ^ 2 * p ^ (2 * e - 1) = p * p ^ (2 * e) := by
    rw [← pow_add, ← pow_succ', show 2 + (2 * e - 1) = 2 * e + 1 by omega]
  calc (p ^ 2 + p + 1) * p ^ (2 * e)
      = p ^ 2 * p ^ (2 * e) + p * p ^ (2 * e) + p ^ (2 * e) := by ring
    _ = p ^ 2 * (p ^ (2 * e - 2) + p ^ (2 * e - 1) + p ^ (2 * e)) := by
        rw [mul_add, mul_add, hpow1, hpow2]; ring
    _ ≤ p ^ 2 * ∑ i ∈ Finset.range (2 * e + 1), p ^ i := hmul

private lemma prime_pow_sigma_lower4 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow hp]
  have h2e : 4 ≤ 2 * e := by omega
  have hsub : ({2 * e - 4, 2 * e - 3, 2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) ⊆
      Finset.range (2 * e + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  have h1 : 2 * e - 4 ∉ ({2 * e - 3, 2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h2 : 2 * e - 3 ∉ ({2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h3 : 2 * e - 2 ∉ ({2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h4 : 2 * e - 1 ∉ ({2 * e} : Finset ℕ) := by simp; omega
  have hsum : p ^ (2 * e - 4) + p ^ (2 * e - 3) + p ^ (2 * e - 2) +
      p ^ (2 * e - 1) + p ^ (2 * e) ≤ ∑ i ∈ Finset.range (2 * e + 1), p ^ i := by
    calc _ = ∑ i ∈ ({2 * e - 4, 2 * e - 3, 2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ), p ^ i := by
            rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
              Finset.sum_insert h4, Finset.sum_singleton]; ring
      _ ≤ ∑ i ∈ Finset.range (2 * e + 1), p ^ i := Finset.sum_le_sum_of_subset hsub
  have hmul := Nat.mul_le_mul_left (p ^ 4) hsum
  have hp4 : p ^ 4 * p ^ (2 * e - 4) = p ^ (2 * e) := by
    rw [← pow_add, show 4 + (2 * e - 4) = 2 * e by omega]
  have hp3 : p ^ 4 * p ^ (2 * e - 3) = p * p ^ (2 * e) := by
    rw [← pow_add, ← pow_succ', show 4 + (2 * e - 3) = 2 * e + 1 by omega]
  have hp2 : p ^ 4 * p ^ (2 * e - 2) = p ^ 2 * p ^ (2 * e) := by
    rw [← pow_add, ← pow_add, show 4 + (2 * e - 2) = 2 + 2 * e by omega]
  have hp1 : p ^ 4 * p ^ (2 * e - 1) = p ^ 3 * p ^ (2 * e) := by
    rw [← pow_add, ← pow_add, show 4 + (2 * e - 1) = 3 + 2 * e by omega]
  calc (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e)
      = p ^ 4 * (p ^ (2 * e - 4) + p ^ (2 * e - 3) + p ^ (2 * e - 2) +
          p ^ (2 * e - 1) + p ^ (2 * e)) := by
        rw [mul_add, mul_add, mul_add, mul_add, hp4, hp3, hp2, hp1]; ring
    _ ≤ p ^ 4 * ∑ i ∈ Finset.range (2 * e + 1), p ^ i := hmul

private lemma lower_e1_of_le (K : ℕ) {p e : ℕ} (hp : p.Prime) (hle : p ≤ K) (he : 1 ≤ e) :
    (K ^ 2 + K + 1) * p ^ (2 * e) ≤ K ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have h1 : K * p ^ 2 ≤ K ^ 2 * p := by
    calc K * p ^ 2 = (K * p) * p := by ring
      _ ≤ (K * p) * K := Nat.mul_le_mul_left _ hle
      _ = K ^ 2 * p := by ring
  have h2 : p ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hle 2
  have hmono : (K ^ 2 + K + 1) * p ^ 2 ≤ K ^ 2 * (p ^ 2 + p + 1) := by linarith only [h1, h2]
  have hmul : (K ^ 2 + K + 1) * p ^ (2 * e) * p ^ 2 ≤ (K ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by
    calc (K ^ 2 + K + 1) * p ^ (2 * e) * p ^ 2
        = ((K ^ 2 + K + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (K ^ 2 * (p ^ 2 + p + 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hmono
      _ = K ^ 2 * ((p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ K ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ (prime_pow_sigma_lower2 hp he)
      _ = (K ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma lower_e2_of_le (K : ℕ) {p e : ℕ} (hp : p.Prime) (hle : p ≤ K) (he : 2 ≤ e) :
    (K ^ 4 + K ^ 3 + K ^ 2 + K + 1) * p ^ (2 * e) ≤ K ^ 4 * sigma 1 (p ^ (2 * e)) := by
  have h3 : K ^ 3 * p ^ 4 ≤ K ^ 4 * p ^ 3 := by
    calc K ^ 3 * p ^ 4 = (K ^ 3 * p ^ 3) * p := by ring
      _ ≤ (K ^ 3 * p ^ 3) * K := Nat.mul_le_mul_left _ hle
      _ = K ^ 4 * p ^ 3 := by ring
  have h2 : K ^ 2 * p ^ 4 ≤ K ^ 4 * p ^ 2 := by
    have hpk := Nat.pow_le_pow_left hle 2
    calc K ^ 2 * p ^ 4 = (K ^ 2 * p ^ 2) * p ^ 2 := by ring
      _ ≤ (K ^ 2 * p ^ 2) * K ^ 2 := Nat.mul_le_mul_left _ hpk
      _ = K ^ 4 * p ^ 2 := by ring
  have h1 : K * p ^ 4 ≤ K ^ 4 * p := by
    have hpk := Nat.pow_le_pow_left hle 3
    calc K * p ^ 4 = (K * p) * p ^ 3 := by ring
      _ ≤ (K * p) * K ^ 3 := Nat.mul_le_mul_left _ hpk
      _ = K ^ 4 * p := by ring
  have h0 : p ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left hle 4
  have hmono : (K ^ 4 + K ^ 3 + K ^ 2 + K + 1) * p ^ 4 ≤
      K ^ 4 * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) := by linarith only [h3, h2, h1, h0]
  have hmul : (K ^ 4 + K ^ 3 + K ^ 2 + K + 1) * p ^ (2 * e) * p ^ 4 ≤
      (K ^ 4 * sigma 1 (p ^ (2 * e))) * p ^ 4 := by
    calc (K ^ 4 + K ^ 3 + K ^ 2 + K + 1) * p ^ (2 * e) * p ^ 4
        = ((K ^ 4 + K ^ 3 + K ^ 2 + K + 1) * p ^ 4) * p ^ (2 * e) := by ring
      _ ≤ (K ^ 4 * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hmono
      _ = K ^ 4 * ((p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ K ^ 4 * (p ^ 4 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ (prime_pow_sigma_lower4 hp he)
      _ = (K ^ 4 * sigma 1 (p ^ (2 * e))) * p ^ 4 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 4)

private def checkTree (q : ℕ) : ℕ → ℕ → Bool
  | 0, lo => lo ≥ q || (3 * lo ^ 2) % q != 1
  | d + 1, lo => checkTree q d lo && checkTree q d (lo + 2 ^ d)

private lemma checkTree_sound (q : ℕ) : ∀ d lo : ℕ, checkTree q d lo = true →
    ∀ r : ℕ, lo ≤ r → r < lo + 2 ^ d → r < q → (3 * r ^ 2) % q ≠ 1
  | 0, lo, h, r, h1, h2, hlt => by
    have hr : r = lo := by omega
    subst hr
    simp only [checkTree, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with hge | hne
    · omega
    · exact hne
  | d + 1, lo, h, r, h1, h2, hlt => by
    simp only [checkTree, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    by_cases hmid : r < lo + 2 ^ d
    · exact checkTree_sound q d lo h.1 r h1 hmid hlt
    · exact checkTree_sound q d (lo + 2 ^ d) h.2 r (by omega) (by omega) hlt

private lemma not_dvd_sigma_mod {b : ℕ} (q d : ℕ) (hb0 : b ≠ 0) (hq : 2 ≤ q) (hqd : q ≤ 2 ^ d)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hno : checkTree q d 0 = true) : ¬ q ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0)
    omega
  have h3b : 3 * b ^ 2 = 1 + q * (2 * k) := by
    rw [hk] at heq
    zify [h3b1] at heq ⊢
    linarith only [heq]
  have hmod1 : (3 * b ^ 2) % q = 1 := by
    rw [h3b, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < q)]
  have hdiv : 3 * b ^ 2 =
      3 * (b % q) ^ 2 + q * (3 * q * (b / q) ^ 2 + 6 * (b / q) * (b % q)) := by
    conv_lhs => rw [← Nat.div_add_mod b q]
    ring
  have hmod2 : (3 * b ^ 2) % q = (3 * (b % q) ^ 2) % q := by
    rw [hdiv, Nat.add_mul_mod_self_left]
  have hrm : b % q < q := Nat.mod_lt b (by omega)
  have hbad := checkTree_sound q d 0 hno (b % q) (Nat.zero_le _) (by omega) hrm
  exact hbad (hmod2.symm.trans hmod1)

private lemma dvd_sigma_of_factorization_one {b p q : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
    (hfa : b.factorization p = 1) (hq : q ∣ p ^ 2 + p + 1) : q ∣ sigma 1 (b ^ 2) := by
  let a := b.factorization p
  have ha1 : a = 1 := hfa
  let m := b / p ^ a
  have hbm : b = p ^ a * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd b p)).symm
  have hpnd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hb0
  have hcop : Nat.Coprime (p ^ a) m := Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hpnd)
  have hcop2 : Nat.Coprime (p ^ (2 * a)) (m ^ 2) := by convert hcop.pow 2 2 using 1; ring
  have hbsq : b ^ 2 = p ^ (2 * a) * m ^ 2 := by
    conv_lhs => rw [hbm]
    ring
  have hsig : sigma 1 (b ^ 2) = sigma 1 (p ^ (2 * a)) * sigma 1 (m ^ 2) := by
    rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  have hp2 : sigma 1 (p ^ (2 * a)) = p ^ 2 + p + 1 := by
    rw [ha1, mul_one, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [hsig, hp2]
  exact dvd_mul_of_dvd_left hq _

private lemma sq_dvd_of_prime_dvd {b p q : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
    (hpd : p ∣ b) (hns : ¬ q ∣ sigma 1 (b ^ 2)) (hq : q ∣ p ^ 2 + p + 1) : p ^ 2 ∣ b := by
  have he1 : 1 ≤ b.factorization p := (hp.dvd_iff_one_le_factorization hb0).mp hpd
  have he2 : 2 ≤ b.factorization p := by
    by_contra hlt
    exact hns (dvd_sigma_of_factorization_one hb0 hp (by omega) hq)
  exact dvd_trans (Nat.pow_dvd_pow p he2) (Nat.ordProj_dvd b p)

private lemma upper_prod_ratio {b : ℕ} (hb : 1 < b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p) := by
  set P := ∏ p ∈ b.primeFactors, p
  set Q := ∏ p ∈ b.primeFactors, (p - 1)
  have hlt_sig := prod_primeFactors_sigma_lt b hb
  have h1 : Q * (3 * b ^ 2 - 1) < 2 * P * b ^ 2 := by
    calc Q * (3 * b ^ 2 - 1) = Q * (2 * sigma 1 (b ^ 2)) := by rw [heq]
      _ = 2 * (Q * sigma 1 (b ^ 2)) := by ring
      _ < 2 * (P * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt_sig (by decide)
      _ = 2 * P * b ^ 2 := by ring
  have hb_pos : 0 < b := by omega
  have hP_le : P ≤ b := Nat.le_of_dvd hb_pos (Nat.prod_primeFactors_dvd b)
  have hQ_lt_P : Q < P := by
    have hp := Nat.minFac_prime hb.ne'
    have hmem : b.minFac ∈ b.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd b, hb_pos.ne'⟩
    have hrest_pos : 0 < ∏ q ∈ b.primeFactors.erase b.minFac, q :=
      Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos
    have hrest_le : ∏ q ∈ b.primeFactors.erase b.minFac, (q - 1) ≤
        ∏ q ∈ b.primeFactors.erase b.minFac, q :=
      Finset.prod_le_prod' fun q _ => Nat.sub_le q 1
    have hlt1 : b.minFac - 1 < b.minFac := Nat.sub_lt hp.pos Nat.one_pos
    calc Q = (b.minFac - 1) * ∏ q ∈ b.primeFactors.erase b.minFac, (q - 1) :=
          (Finset.mul_prod_erase b.primeFactors (fun q => q - 1) hmem).symm
      _ ≤ (b.minFac - 1) * ∏ q ∈ b.primeFactors.erase b.minFac, q :=
          Nat.mul_le_mul_left _ hrest_le
      _ < b.minFac * ∏ q ∈ b.primeFactors.erase b.minFac, q :=
          Nat.mul_lt_mul_of_pos_right hlt1 hrest_pos
      _ = P := Finset.mul_prod_erase b.primeFactors id hmem
  have hb_le_b2 : b ≤ b ^ 2 := by nlinarith only [hb_pos]
  have hQ_lt_b2 : Q < b ^ 2 := lt_of_lt_of_le hQ_lt_P (le_trans hP_le hb_le_b2)
  by_contra hbad
  have hge : 2 * P + 1 ≤ 3 * Q := Nat.succ_le_of_lt (Nat.lt_of_not_ge hbad)
  have hge_b : 2 * P * b ^ 2 + b ^ 2 ≤ 3 * Q * b ^ 2 := by
    have hmul := Nat.mul_le_mul_right (b ^ 2) hge
    linarith only [hmul]
  have hge_b2 : 1 ≤ 3 * b ^ 2 :=
    le_trans (by decide : 1 ≤ 3) (Nat.le_mul_of_pos_right 3 (pow_pos hb_pos 2))
  have hdiff : Q * (3 * b ^ 2 - 1) + Q = 3 * Q * b ^ 2 := by
    zify [hge_b2]
    ring
  linarith only [h1, hge_b, hdiff, hQ_lt_b2]

private lemma ratio_step {Q0 P0 Q P a p : ℕ} (ha : 1 ≤ a) (hp : 1 ≤ p) (hap : a ≤ p)
    (hprev : Q0 * P ≤ P0 * Q) :
    ((a - 1) * Q0) * (p * P) ≤ (a * P0) * ((p - 1) * Q) := by
  have h1 : (a - 1) * p ≤ a * (p - 1) := by zify [ha, hp]; nlinarith
  calc ((a - 1) * Q0) * (p * P)
      = ((a - 1) * p) * (Q0 * P) := by ring
    _ ≤ (a * (p - 1)) * (P0 * Q) := Nat.mul_le_mul h1 hprev
    _ = (a * P0) * ((p - 1) * Q) := by ring

private lemma elim_ratio {Q0 P0 Q P : ℕ} (hP : 0 < P)
    (hratio : Q0 * P ≤ P0 * Q) (hup : 3 * Q ≤ 2 * P) (hgt : 2 * P0 < 3 * Q0) : False := by
  have h1 : 3 * Q0 * P ≤ 3 * P0 * Q := by linarith only [hratio]
  have h2 : 3 * P0 * Q ≤ 2 * P0 * P := by
    have := Nat.mul_le_mul_left P0 hup
    linarith only [this]
  have h3 : 2 * P0 * P < 3 * Q0 * P := Nat.mul_lt_mul_of_pos_right hgt hP
  linarith only [h1, h2, h3]

private lemma elim_4pow_lower {b p0 p1 p2 p3 e0 e1 e2 e3 N0 D0 N1 D1 N2 D2 N3 D3 : ℕ}
    (hb0 : b ≠ 0)
    (hb_eq : b = p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3)
    (hsig_eq : sigma 1 (b ^ 2) =
      sigma 1 (p0 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) *
      sigma 1 (p2 ^ (2 * e2)) * sigma 1 (p3 ^ (2 * e3)))
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : N0 * p0 ^ (2 * e0) ≤ D0 * sigma 1 (p0 ^ (2 * e0)))
    (hl1 : N1 * p1 ^ (2 * e1) ≤ D1 * sigma 1 (p1 ^ (2 * e1)))
    (hl2 : N2 * p2 ^ (2 * e2) ≤ D2 * sigma 1 (p2 ^ (2 * e2)))
    (hl3 : N3 * p3 ^ (2 * e3) ≤ D3 * sigma 1 (p3 ^ (2 * e3)))
    (hDpos : 0 < D0 * D1 * D2 * D3)
    (hbig : 3 * (D0 * D1 * D2 * D3) ≤ 2 * (N0 * N1 * N2 * N3)) : False := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb2_pos : 0 < b ^ 2 := pow_pos hb_pos 2
  have hbsq : b ^ 2 = p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) := by
    rw [hb_eq]; ring
  have hcomb : (N0 * N1 * N2 * N3) * b ^ 2 ≤ (D0 * D1 * D2 * D3) * sigma 1 (b ^ 2) := by
    calc (N0 * N1 * N2 * N3) * b ^ 2
        = (N0 * p0 ^ (2 * e0)) * (N1 * p1 ^ (2 * e1)) *
            (N2 * p2 ^ (2 * e2)) * (N3 * p3 ^ (2 * e3)) := by rw [hbsq]; ring
      _ ≤ (D0 * sigma 1 (p0 ^ (2 * e0))) * (D1 * sigma 1 (p1 ^ (2 * e1))) *
            (D2 * sigma 1 (p2 ^ (2 * e2))) * (D3 * sigma 1 (p3 ^ (2 * e3))) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl0 hl1) hl2) hl3
      _ = (D0 * D1 * D2 * D3) * sigma 1 (b ^ 2) := by rw [hsig_eq]; ring
  have h1 : 2 * (N0 * N1 * N2 * N3) * b ^ 2 ≤ (D0 * D1 * D2 * D3) * (3 * b ^ 2 - 1) := by
    have hm := Nat.mul_le_mul_left 2 hcomb
    calc 2 * (N0 * N1 * N2 * N3) * b ^ 2 = 2 * ((N0 * N1 * N2 * N3) * b ^ 2) := by ring
      _ ≤ 2 * ((D0 * D1 * D2 * D3) * sigma 1 (b ^ 2)) := hm
      _ = (D0 * D1 * D2 * D3) * (2 * sigma 1 (b ^ 2)) := by ring
      _ = (D0 * D1 * D2 * D3) * (3 * b ^ 2 - 1) := by rw [heq]
  have h2 : (D0 * D1 * D2 * D3) * (3 * b ^ 2 - 1) < 3 * (D0 * D1 * D2 * D3) * b ^ 2 := by
    have hlt : 3 * b ^ 2 - 1 < 3 * b ^ 2 := by
      have : 1 ≤ b ^ 2 := hb2_pos
      omega
    calc (D0 * D1 * D2 * D3) * (3 * b ^ 2 - 1)
        < (D0 * D1 * D2 * D3) * (3 * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hDpos
      _ = 3 * (D0 * D1 * D2 * D3) * b ^ 2 := by ring
  have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
  exact h3.not_ge hbig

private lemma odd_ge_of_gt {a b : ℕ} (hab : a < b) (hao : a % 2 = 1) (hbo : b % 2 = 1) :
    a + 2 ≤ b := by omega

private lemma absurd_odd_between {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hao : a % 2 = 1) (hbo : b % 2 = 1) (hle : c ≤ a + 2) : False := by omega

private lemma elim_ratio4 (K0 K1 K2 K3 : ℕ) {p0 p1 p2 p3 : ℕ} {b : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hk0 : K0 ≤ p0) (hk1 : K1 ≤ p1) (hk2 : K2 ≤ p2) (hk3 : K3 ≤ p3)
    (h1k0 : 1 ≤ K0) (h1k1 : 1 ≤ K1) (h1k2 : 1 ≤ K2) (h1k3 : 1 ≤ K3)
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p3 * (p2 * (p1 * (p0 * 1))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) = (p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (hgt : 2 * (K0 * K1 * K2 * K3) < 3 * ((K0 - 1) * (K1 - 1) * (K2 - 1) * (K3 - 1))) : False := by
  have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
  have hr1 := ratio_step h1k0 hp0.one_lt.le hk0 hr0
  have hr2 := ratio_step h1k1 hp1.one_lt.le hk1 hr1
  have hr3 := ratio_step h1k2 hp2.one_lt.le hk2 hr2
  have hr4 := ratio_step h1k3 hp3.one_lt.le hk3 hr3
  have hrat : ((K0 - 1) * (K1 - 1) * (K2 - 1) * (K3 - 1)) * (∏ p ∈ b.primeFactors, p) ≤
      (K0 * K1 * K2 * K3) * (∏ p ∈ b.primeFactors, (p - 1)) := by
    rw [hP_eq, hQ_eq]
    calc ((K0 - 1) * (K1 - 1) * (K2 - 1) * (K3 - 1)) * (p3 * (p2 * (p1 * (p0 * 1))))
        = ((K3 - 1) * ((K2 - 1) * ((K1 - 1) * ((K0 - 1) * 1)))) * (p3 * (p2 * (p1 * (p0 * 1)))) := by
          ring
      _ ≤ (K3 * (K2 * (K1 * (K0 * 1)))) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))) := hr4
      _ = (K0 * K1 * K2 * K3) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))) := by ring
  exact elim_ratio hP_pos hrat hup hgt

private lemma prod_toFinset_of_nodup {L : List ℕ} (hnd : L.Nodup) (f : ℕ → ℕ) :
    ∏ x ∈ L.toFinset, f x = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ t.toFinset := by simp [hnd.1]
    rw [List.toFinset_cons, Finset.prod_insert ha, List.map_cons, List.prod_cons, ih hnd.2]

/-- `37 ∣ b` (`1369 ∣ b`) with a fourth prime factor in `[877, 1291]`. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → 25 ∣ b → 49 ∣ b → ¬ 11 ∣ b → b.primeFactors.card = 4 →
    37 ∣ b → 1369 ∣ b →
    (∃ p3 : ℕ, p3.Prime ∧ p3 ∣ b ∧ 877 ≤ p3 ∧ p3 ≤ 1291) →
    (∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b) →
    4 ∣ sigma 1 (b ^ 2) - b ^ 2 → 3 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) → ¬ 67 ∣ sigma 1 (b ^ 2) →
    ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

/-- The 11 surviving 4-prime-factor cases `{5, 7, p2, p3}` with `p2 ∈ {41, 43, 47, 53, 59}`. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → 25 ∣ b → 49 ∣ b → ¬ 11 ∣ b → b.primeFactors.card = 4 →
    ( (b.primeFactors = {5, 7, 41, 263} ∧ 1681 ∣ b) ∨
      (b.primeFactors = {5, 7, 41, 269} ∧ 1681 ∣ b) ∨
      (b.primeFactors = {5, 7, 41, 271} ∧ 1681 ∣ b) ∨
      (b.primeFactors = {5, 7, 41, 277} ∧ 1681 ∣ b) ∨
      (b.primeFactors = {5, 7, 41, 281} ∧ 1681 ∣ b) ∨
      (b.primeFactors = {5, 7, 41, 283} ∧ 1681 ∣ b) ∨
      (b.primeFactors = {5, 7, 43, 211} ∧ 1849 ∣ b) ∨
      b.primeFactors = {5, 7, 47, 149} ∨
      (b.primeFactors = {5, 7, 53, 107} ∧ 2809 ∣ b) ∨
      (b.primeFactors = {5, 7, 53, 109} ∧ 2809 ∣ b) ∨
      b.primeFactors = {5, 7, 59, 89} ) →
    (∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b) →
    4 ∣ sigma 1 (b ^ 2) - b ^ 2 → 3 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) → ¬ 67 ∣ sigma 1 (b ^ 2) →
    ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 b hodd hb3 h25 h49 hn11 hc4 hbound h4 h3dvd hs3 hs5 hs7 hs31 heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb5 : 5 ∣ b := dvd_trans (by decide) h25
  have hb7 : 7 ∣ b := dvd_trans (by decide) h49
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_of_dvd hb_pos hb5)
  have h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 := by
    have hge := self_le_sigma_one (pow_ne_zero 2 hb0)
    have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb_pos
    omega
  have hs19 := not_dvd_sigma_mod 19 5 hb0 (by decide) (by decide) h2sig (by decide)
  have hs67 := not_dvd_sigma_mod 67 7 hb0 (by decide) (by decide) h2sig (by decide)
  have hs307 := not_dvd_sigma_mod 307 9 hb0 (by decide) (by decide) h2sig (by decide)
  have hs1723 := not_dvd_sigma_mod 1723 11 hb0 (by decide) (by decide) h2sig (by decide)
  have hsq_uni : ∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b := by
    intro p hp hpd hmod
    rcases hmod with hm3 | hm7
    · exact sq_dvd_of_prime_dvd hb0 hp hpd hs3
        ((Nat.dvd_iff_mod_eq_zero).mpr (by rw [Nat.add_mod, Nat.add_mod (p ^ 2), Nat.pow_mod, hm3]))
    · exact sq_dvd_of_prime_dvd hb0 hp hpd hs7 <| (Nat.dvd_iff_mod_eq_zero).mpr <| by
        rcases hm7 with h2' | h4'
        · rw [Nat.add_mod, Nat.add_mod (p ^ 2), Nat.pow_mod, h2']
        · rw [Nat.add_mod, Nat.add_mod (p ^ 2), Nat.pow_mod, h4']
  have hup := upper_prod_ratio hb_gt1 h2sig
  set L := b.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 4 := by rw [Finset.length_sort, hc4]
  have hnd : L.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := b.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ 5 ≤ x ∧ x % 2 = 1 ∧ x ∣ b := fun x hx => by
    have hx' : x ∈ b.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp hx
    have hpx := Nat.prime_of_mem_primeFactors hx'
    have hdx := Nat.dvd_of_mem_primeFactors hx'
    have hxo : x % 2 = 1 := by
      rcases hpx.eq_two_or_odd with rfl | ho
      · exact absurd hdx (fun h2' => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2'))
      · exact ho
    have hx2 : 2 ≤ x := hpx.two_le
    have h5x : 5 ≤ x := by
      by_contra hlt5
      have hx3 : x = 3 := by omega
      rw [hx3] at hdx
      exact hb3 hdx
    exact ⟨hpx, h5x, hxo, hdx⟩
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  obtain ⟨hp0, h0_5, _, _⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, _⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, h2d⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3o, h3d⟩ := hmem p3 (by simp)
  have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h12 : p1 < p2 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have hpf_to : b.primeFactors = ([p0, p1, p2, p3] : List ℕ).toFinset := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    exact congrArg List.toFinset hL
  have hpf_set : b.primeFactors = {p0, p1, p2, p3} := by
    rw [hpf_to]
    ext x; simp
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ b.primeFactors, p) = p3 * (p2 * (p1 * (p0 * 1))) := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, id x = _
    rw [hL, prod_toFinset_of_nodup hnd id]
    simp; ring
  have hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))) := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, (x - 1) = _
    rw [hL, prod_toFinset_of_nodup hnd (fun q => q - 1)]
    simp; ring
  have h5_mem : 5 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb5, hb0⟩
  have hp0_eq : p0 = 5 := by
    rw [hpf_to] at h5_mem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h5_mem
    rcases h5_mem with rfl | rfl | rfl | rfl
    · rfl
    · exfalso; linarith only [h01, h0_5]
    · exfalso; linarith only [h01, h12, h0_5]
    · exfalso; linarith only [h01, h12, h23, h0_5]
  have h7_mem : 7 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb7, hb0⟩
  have hp1_eq : p1 = 7 := by
    rw [hpf_to] at h7_mem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h7_mem
    rcases h7_mem with h | rfl | rfl | rfl
    · exfalso; linarith only [h, hp0_eq]
    · rfl
    · exact False.elim (absurd_odd_between h01 h12 (by omega) h1o (by omega))
    · exact False.elim (absurd_odd_between h01 (lt_trans h12 h23) (by omega) h1o (by omega))
  set e0 := b.factorization p0
  set e1 := b.factorization p1
  set e2 := b.factorization p2
  set e3 := b.factorization p3
  have he0_2 : 2 ≤ e0 := by
    change 2 ≤ b.factorization p0
    rw [hp0_eq]
    exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h25
  have he1_2 : 2 ≤ e1 := by
    change 2 ≤ b.factorization p1
    rw [hp1_eq]
    exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h49
  have he2_1 : 1 ≤ e2 := (hp2.dvd_iff_one_le_factorization hb0).mp h2d
  have he3_1 : 1 ≤ e3 := (hp3.dvd_iff_one_le_factorization hb0).mp h3d
  have hb_eq : b = p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := by
    have hfac := Nat.prod_factorization_pow_eq_self hb0
    have hprod : b.factorization.prod (fun x k => x ^ k) = p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf_set,
        Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne]),
        Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne]),
        Finset.prod_insert (by simp [h23.ne]), Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  have hcop01 : Nat.Coprime (p0 ^ e0) (p1 ^ e1) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp1).mpr h01.ne)
  have hcop02 : Nat.Coprime (p0 ^ e0) (p2 ^ e2) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp2).mpr (h01.trans h12).ne)
  have hcop03 : Nat.Coprime (p0 ^ e0) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp3).mpr (h01.trans (h12.trans h23)).ne)
  have hcop12 : Nat.Coprime (p1 ^ e1) (p2 ^ e2) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp2).mpr h12.ne)
  have hcop13 : Nat.Coprime (p1 ^ e1) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp3).mpr (h12.trans h23).ne)
  have hcop23 : Nat.Coprime (p2 ^ e2) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp2 hp3).mpr h23.ne)
  have hcop01_2 : Nat.Coprime (p0 ^ (2 * e0)) (p1 ^ (2 * e1)) := by convert hcop01.pow 2 2 using 1 <;> ring
  have hcop012_2 : Nat.Coprime (p0 ^ (2 * e0) * p1 ^ (2 * e1)) (p2 ^ (2 * e2)) := by
    have h := (Nat.coprime_mul_iff_left.mpr ⟨hcop02, hcop12⟩).pow 2 2
    convert h using 1 <;> ring
  have hcop0123_2 : Nat.Coprime (p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2)) (p3 ^ (2 * e3)) := by
    have h := (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨hcop03, hcop13⟩, hcop23⟩).pow 2 2
    convert h using 1 <;> ring
  have hsig_eq : sigma 1 (b ^ 2) =
      sigma 1 (p0 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) *
      sigma 1 (p2 ^ (2 * e2)) * sigma 1 (p3 ^ (2 * e3)) := by
    have hbsq : b ^ 2 = p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) := by
      rw [hb_eq]; ring
    rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop0123_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop012_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop01_2]
  have hl0_625 : 781 * p0 ^ (2 * e0) ≤ 625 * sigma 1 (p0 ^ (2 * e0)) := by
    have h := prime_pow_sigma_lower4 hp0 he0_2
    rw [hp0_eq] at h ⊢; norm_num at h ⊢; exact h
  have hl1_2401 : 2801 * p1 ^ (2 * e1) ≤ 2401 * sigma 1 (p1 ^ (2 * e1)) := by
    have h := prime_pow_sigma_lower4 hp1 he1_2
    rw [hp1_eq] at h ⊢; norm_num at h ⊢; exact h
  have hl3_triv : 1 * p3 ^ (2 * e3) ≤ 1 * sigma 1 (p3 ^ (2 * e3)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero (2 * e3) hp3.ne_zero)
  have hp2_ne11 : p2 ≠ 11 := by rintro rfl; exact hn11 h2d
  have hp2_13 : 13 ≤ p2 := by
    have : 7 < p2 := hp1_eq ▸ h12
    by_contra hlt
    have heq9 : p2 = 9 := by omega
    rw [heq9] at hp2; norm_num at hp2
  have hp2_67 : p2 ≤ 67 := by
    obtain ⟨p, _, hpd, hp13, hp67⟩ := hbound
    have hpm : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨‹_›, hpd, hb0⟩
    rw [hpf_to] at hpm
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl <;> omega
  have hp2_37 : 37 ≤ p2 := by
    by_contra hlt37
    have hp2_le31 : p2 ≤ 31 := by
      by_contra hlt31
      have heq : p2 = 33 ∨ p2 = 35 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp2
    have he2_2 : 2 ≤ e2 := by
      by_contra hlt2
      have hfa1 : b.factorization p2 = 1 := by omega
      have hp2_cases : p2 = 13 ∨ p2 = 17 ∨ p2 = 19 ∨ p2 = 23 ∨ p2 = 29 ∨ p2 = 31 := by
        by_contra hbad
        have : p2 = 15 ∨ p2 = 21 ∨ p2 = 25 ∨ p2 = 27 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> norm_num at hp2
      rcases hp2_cases with hval | hval | hval | hval | hval | hval <;>
        rw [hval] at hfa1 hp2
      · exact hs3 (dvd_sigma_of_factorization_one hb0 hp2 hfa1 ⟨61, by decide⟩)
      · exact hs307 (dvd_sigma_of_factorization_one hb0 hp2 hfa1 ⟨1, by decide⟩)
      · exact hs3 (dvd_sigma_of_factorization_one hb0 hp2 hfa1 ⟨127, by decide⟩)
      · exact hs7 (dvd_sigma_of_factorization_one hb0 hp2 hfa1 ⟨79, by decide⟩)
      · exact hs67 (dvd_sigma_of_factorization_one hb0 hp2 hfa1 ⟨13, by decide⟩)
      · exact hs3 (dvd_sigma_of_factorization_one hb0 hp2 hfa1 ⟨331, by decide⟩)
    exact elim_4pow_lower hb0 hb_eq hsig_eq h2sig hl0_625 hl1_2401
      (lower_e2_of_le 31 hp2 hp2_le31 he2_2) hl3_triv (by decide) (by norm_num)
  have hp2_ne67 : p2 ≠ 67 := by
    rintro h67
    have he2_2 : 2 ≤ e2 := (Nat.Prime.pow_dvd_iff_le_factorization hp2 hb0).mp <| by
      rw [h67]; exact hsq_uni 67 (h67 ▸ hp2) (h67 ▸ h2d) (Or.inl (by decide))
    by_cases h3_73 : p3 ≤ 73
    · exact elim_4pow_lower hb0 hb_eq hsig_eq h2sig hl0_625 hl1_2401
        (lower_e2_of_le 67 hp2 (by omega) he2_2) (lower_e1_of_le 73 hp3 h3_73 he3_1)
        (by decide) (by norm_num)
    · have h3_79 : 79 ≤ p3 := by
        have h3_69 := odd_ge_of_gt (h67 ▸ h23) (by decide) h3o
        by_contra hlt
        have heq : p3 = 75 ∨ p3 = 77 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp3
      exact elim_ratio4 5 7 67 79 hp0 hp1 hp2 hp3 (by omega) (by omega) (by omega) h3_79
        (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
  have hp2_ne61 : p2 ≠ 61 := by
    rintro h61
    have he2_2 : 2 ≤ e2 := (Nat.Prime.pow_dvd_iff_le_factorization hp2 hb0).mp <| by
      rw [h61]; exact hsq_uni 61 (h61 ▸ hp2) (h61 ▸ h2d) (Or.inl (by decide))
    by_cases h3_79 : p3 ≤ 79
    · exact elim_4pow_lower hb0 hb_eq hsig_eq h2sig hl0_625 hl1_2401
        (lower_e2_of_le 61 hp2 (by omega) he2_2) (lower_e1_of_le 79 hp3 h3_79 he3_1)
        (by decide) (by norm_num)
    · by_cases h3_83 : p3 = 83
      · have he3_2 : 2 ≤ e3 := by
          by_contra hlt2
          have hfa1 : b.factorization p3 = 1 := by omega
          rw [h3_83] at hfa1 hp3
          exact hs19 (dvd_sigma_of_factorization_one hb0 hp3 hfa1 ⟨367, by decide⟩)
        exact elim_4pow_lower hb0 hb_eq hsig_eq h2sig hl0_625 hl1_2401
          (lower_e2_of_le 61 hp2 (by omega) he2_2) (lower_e2_of_le 83 hp3 (by omega) he3_2)
          (by decide) (by norm_num)
      · have h3_89 : 89 ≤ p3 := by
          have h3_63 := odd_ge_of_gt (h61 ▸ h23) (by decide) h3o
          by_contra hlt
          have heq : p3 = 81 ∨ p3 = 85 ∨ p3 = 87 := by omega
          rcases heq with rfl | rfl | rfl <;> norm_num at hp3
        exact elim_ratio4 5 7 61 89 hp0 hp1 hp2 hp3 (by omega) (by omega) (by omega) h3_89
          (by decide) (by decide) (by decide) (by decide)
          hP_eq hQ_eq hP_pos hup (by norm_num)
  by_cases h37 : p2 = 37
  · have h37_dvd : 37 ∣ b := h37 ▸ h2d
    have h1369 : 1369 ∣ b := by
      have hsq := hsq_uni 37 (by decide) h37_dvd (Or.inl (by decide))
      norm_num at hsq; exact hsq
    have he2_2 : 2 ≤ e2 := (Nat.Prime.pow_dvd_iff_le_factorization hp2 hb0).mp <| by
      rw [h37]; exact h1369
    have h877 : 877 ≤ p3 := by
      by_contra hlt877
      by_cases h863 : p3 ≤ 863
      · exact elim_4pow_lower hb0 hb_eq hsig_eq h2sig hl0_625 hl1_2401
          (lower_e2_of_le 37 hp2 (by omega) he2_2) (lower_e1_of_le 863 hp3 h863 he3_1)
          (by decide) (by norm_num)
      · have heq : p3 = 865 ∨ p3 = 867 ∨ p3 = 869 ∨ p3 = 871 ∨ p3 = 873 ∨ p3 = 875 := by omega
        rcases heq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp3
    have h1291 : p3 ≤ 1291 := by
      by_contra hgt
      by_cases h1297 : 1297 ≤ p3
      · exact elim_ratio4 5 7 37 1297 hp0 hp1 hp2 hp3 (by omega) (by omega) (by omega) h1297
          (by decide) (by decide) (by decide) (by decide)
          hP_eq hQ_eq hP_pos hup (by norm_num)
      · have heq : p3 = 1293 ∨ p3 = 1295 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp3
    exact h1 b hodd hb3 h25 h49 hn11 hc4 h37_dvd h1369 ⟨p3, hp3, h3d, h877, h1291⟩ hsq_uni
      h4 h3dvd hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq
  · have hp2_cases : p2 = 41 ∨ p2 = 43 ∨ p2 = 47 ∨ p2 = 53 ∨ p2 = 59 := by
      by_contra hbad
      have : p2 = 39 ∨ p2 = 45 ∨ p2 = 49 ∨ p2 = 51 ∨ p2 = 55 ∨ p2 = 57 ∨ p2 = 63 ∨ p2 = 65 := by
        omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp2
    rcases hp2_cases with h41 | h43 | h47 | h53 | h59
    · have h41d : 41 ∣ b := h41 ▸ h2d
      have h1681 : 1681 ∣ b := by
        have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 41) h41d hs1723 ⟨1, by decide⟩
        norm_num at this; exact this
      have he2_2 : 2 ≤ e2 := (Nat.Prime.pow_dvd_iff_le_factorization hp2 hb0).mp <| by
        rw [h41]; exact h1681
      have hlo : 263 ≤ p3 := by
        by_contra hlt
        by_cases h257 : p3 ≤ 257
        · exact elim_4pow_lower hb0 hb_eq hsig_eq h2sig hl0_625 hl1_2401
            (lower_e2_of_le 41 hp2 (by omega) he2_2) (lower_e1_of_le 257 hp3 h257 he3_1)
            (by decide) (by norm_num)
        · have heq : p3 = 259 ∨ p3 = 261 := by omega
          rcases heq with rfl | rfl <;> norm_num at hp3
      have hhi : p3 ≤ 283 := by
        by_contra hgt
        by_cases h289 : 289 ≤ p3
        · exact elim_ratio4 5 7 41 289 hp0 hp1 hp2 hp3 (by omega) (by omega) (by omega) h289
            (by decide) (by decide) (by decide) (by decide)
            hP_eq hQ_eq hP_pos hup (by norm_num)
        · have heq : p3 = 285 ∨ p3 = 287 := by omega
          rcases heq with rfl | rfl <;> norm_num at hp3
      have hp3_set : p3 = 263 ∨ p3 = 269 ∨ p3 = 271 ∨ p3 = 277 ∨ p3 = 281 ∨ p3 = 283 := by
        by_contra hbad
        have : p3 = 265 ∨ p3 = 267 ∨ p3 = 273 ∨ p3 = 275 ∨ p3 = 279 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp3
      rw [hp0_eq, hp1_eq, h41] at hpf_set
      rcases hp3_set with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h2 b hodd hb3 h25 h49 hn11 hc4 (Or.inl ⟨hpf_set, h1681⟩) hsq_uni
          h4 h3dvd hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq
      · exact h2 b hodd hb3 h25 h49 hn11 hc4 (Or.inr (Or.inl ⟨hpf_set, h1681⟩)) hsq_uni
          h4 h3dvd hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq
      · exact h2 b hodd hb3 h25 h49 hn11 hc4 (Or.inr (Or.inr (Or.inl ⟨hpf_set, h1681⟩))) hsq_uni
          h4 h3dvd hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq
      · exact h2 b hodd hb3 h25 h49 hn11 hc4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpf_set, h1681⟩)))) hsq_uni
          h4 h3dvd hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq
      · exact h2 b hodd hb3 h25 h49 hn11 hc4
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpf_set, h1681⟩))))) hsq_uni
          h4 h3dvd hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq
      · exact h2 b hodd hb3 h25 h49 hn11 hc4
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpf_set, h1681⟩)))))) hsq_uni
          h4 h3dvd hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq
    · have h43d : 43 ∣ b := h43 ▸ h2d
      have h1849 : 1849 ∣ b := by
        have := hsq_uni 43 (by decide) h43d (Or.inl (by decide))
        norm_num at this; exact this
      have he2_2 : 2 ≤ e2 := (Nat.Prime.pow_dvd_iff_le_factorization hp2 hb0).mp <| by
        rw [h43]; exact h1849
      have hp3_ne199 : p3 ≠ 199 := by
        rintro h199
        have he3_2 : 2 ≤ e3 := (Nat.Prime.pow_dvd_iff_le_factorization hp3 hb0).mp <| by
          rw [h199]; exact hsq_uni 199 (h199 ▸ hp3) (h199 ▸ h3d) (Or.inl (by decide))
        exact elim_4pow_lower hb0 hb_eq hsig_eq h2sig hl0_625 hl1_2401
          (lower_e2_of_le 43 hp2 (by omega) he2_2) (lower_e2_of_le 199 hp3 (by omega) he3_2)
          (by decide) (by norm_num)
      have hlo : 201 ≤ p3 := by
        by_contra hlt
        by_cases h197 : p3 ≤ 197
        · exact elim_4pow_lower hb0 hb_eq hsig_eq h2sig hl0_625 hl1_2401
            (lower_e2_of_le 43 hp2 (by omega) he2_2) (lower_e1_of_le 197 hp3 h197 he3_1)
            (by decide) (by norm_num)
        · omega
      have hhi : p3 ≤ 215 := by
        by_contra hgt
        exact elim_ratio4 5 7 43 217 hp0 hp1 hp2 hp3 (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide)
          hP_eq hQ_eq hP_pos hup (by norm_num)
      have hp3_211 : p3 = 211 := by
        by_contra hne
        have : p3 = 201 ∨ p3 = 203 ∨ p3 = 205 ∨ p3 = 207 ∨ p3 = 209 ∨ p3 = 213 ∨ p3 = 215 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp3
      rw [hp0_eq, hp1_eq, h43, hp3_211] at hpf_set
      exact h2 b hodd hb3 h25 h49 hn11 hc4
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpf_set, h1849⟩))))))) hsq_uni
        h4 h3dvd hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq
    · have hlo : 141 ≤ p3 := by
        by_contra hlt
        have h139 : p3 ≤ 139 := by omega
        exact elim_4pow_lower hb0 hb_eq hsig_eq h2sig hl0_625 hl1_2401
          (lower_e1_of_le 47 hp2 (by omega) he2_1) (lower_e1_of_le 139 hp3 h139 he3_1)
          (by decide) (by norm_num)
      have hhi : p3 ≤ 149 := by
        by_contra hgt
        exact elim_ratio4 5 7 47 151 hp0 hp1 hp2 hp3 (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide)
          hP_eq hQ_eq hP_pos hup (by norm_num)
      have hp3_149 : p3 = 149 := by
        by_contra hne
        have : p3 = 141 ∨ p3 = 143 ∨ p3 = 145 ∨ p3 = 147 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> norm_num at hp3
      rw [hp0_eq, hp1_eq, h47, hp3_149] at hpf_set
      exact h2 b hodd hb3 h25 h49 hn11 hc4
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpf_set)))))))) hsq_uni
        h4 h3dvd hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq
    · have h53d : 53 ∣ b := h53 ▸ h2d
      have h2809 : 2809 ∣ b := by
        have := hsq_uni 53 (by decide) h53d (Or.inr (Or.inr (by decide)))
        norm_num at this; exact this
      have he2_2 : 2 ≤ e2 := (Nat.Prime.pow_dvd_iff_le_factorization hp2 hb0).mp <| by
        rw [h53]; exact h2809
      have hlo : 105 ≤ p3 := by
        by_contra hlt
        have h103 : p3 ≤ 103 := by omega
        exact elim_4pow_lower hb0 hb_eq hsig_eq h2sig hl0_625 hl1_2401
          (lower_e2_of_le 53 hp2 (by omega) he2_2) (lower_e1_of_le 103 hp3 h103 he3_1)
          (by decide) (by norm_num)
      have hhi : p3 ≤ 109 := by
        by_contra hgt
        exact elim_ratio4 5 7 53 111 hp0 hp1 hp2 hp3 (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide)
          hP_eq hQ_eq hP_pos hup (by norm_num)
      have hp3_set : p3 = 107 ∨ p3 = 109 := by
        by_contra hbad
        have : p3 = 105 := by omega
        rw [this] at hp3; norm_num at hp3
      rw [hp0_eq, hp1_eq, h53] at hpf_set
      rcases hp3_set with rfl | rfl
      · exact h2 b hodd hb3 h25 h49 hn11 hc4
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpf_set, h2809⟩)))))))))
          hsq_uni h4 h3dvd hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq
      · exact h2 b hodd hb3 h25 h49 hn11 hc4
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpf_set, h2809⟩))))))))))
          hsq_uni h4 h3dvd hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq
    · have hlo : 85 ≤ p3 := by
        by_contra hlt
        have h83 : p3 ≤ 83 := by omega
        exact elim_4pow_lower hb0 hb_eq hsig_eq h2sig hl0_625 hl1_2401
          (lower_e1_of_le 59 hp2 (by omega) he2_1) (lower_e1_of_le 83 hp3 h83 he3_1)
          (by decide) (by norm_num)
      have hhi : p3 ≤ 89 := by
        by_contra hgt
        exact elim_ratio4 5 7 59 91 hp0 hp1 hp2 hp3 (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide)
          hP_eq hQ_eq hP_pos hup (by norm_num)
      have hp3_89 : p3 = 89 := by
        by_contra hne
        have : p3 = 85 ∨ p3 = 87 := by omega
        rcases this with rfl | rfl <;> norm_num at hp3
      rw [hp0_eq, hp1_eq, h59, hp3_89] at hpf_set
      exact h2 b hodd hb3 h25 h49 hn11 hc4
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpf_set))))))))))
        hsq_uni h4 h3dvd hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
