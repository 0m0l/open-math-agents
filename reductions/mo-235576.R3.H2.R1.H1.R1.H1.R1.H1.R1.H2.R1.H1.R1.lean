import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Five-prime-factor cofactors with `25 ∣ b`, `¬ 3 ∣ b`: elimination of `7 ∣ b ∧ 11 ∣ b` and sharp small-prime classification

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1`:
For odd `b` with `¬ 3 ∣ b`, `25 ∣ b`, `ω(b) = 5`, and `b ^ 2 - 1 = 2 * (σ(b ^ 2) - b ^ 2)`:
1. Proves `¬ q ∣ σ(b ^ 2)` for `q ∈ {19, 67, 307, 1723}` and universal square-factor rules.
2. Eliminates `7 ∣ b ∧ 11 ∣ b` completely via `2 * (781 * 2801 * 16105) > 3 * (625 * 2401 * 14641)`.
3. For `¬ 7 ∣ b ∧ ¬ 11 ∣ b` (`H1`), proves `b.primeFactors = {5, 17, 19, 29, 31}` or
   `13 ∣ b ∧ 169 ∣ b ∧ ((17 ∣ b ∧ 289 ∣ b) ∨ (19 ∣ b ∧ 361 ∣ b))` (eliminating `p1 ≥ 19` and `p2 ≥ 23`).
4. For `¬ 7 ∣ b ∧ 11 ∣ b` (`H2`), proves `125 ∣ b`, `121 ∣ b`, and `13 ∣ b ∨ 17 ∣ b ∨ 19 ∣ b ∨ 23 ∣ b ∨ 29 ∣ b`.
5. For `7 ∣ b ∧ ¬ 11 ∣ b` (`H3`), eliminates `p2 ≤ 31` via `2 ≤ e2` and `K = 31`, forcing `∃ p ∈ [37, 103], p ∣ b`.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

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

private lemma lower_e1_of_le (K : ℕ) {p e : ℕ} (hp : p.Prime) (hle : p ≤ K) (he : 1 ≤ e) :
    (K ^ 2 + K + 1) * p ^ (2 * e) ≤ K ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have h1 : K * p ^ 2 ≤ K ^ 2 * p := by
    calc K * p ^ 2 = (K * p) * p := by ring
      _ ≤ (K * p) * K := Nat.mul_le_mul_left _ hle
      _ = K ^ 2 * p := by ring
  have h0 : p ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hle 2
  have hmono : (K ^ 2 + K + 1) * p ^ 2 ≤ K ^ 2 * (p ^ 2 + p + 1) := by linarith only [h1, h0]
  have hmul : (K ^ 2 + K + 1) * p ^ (2 * e) * p ^ 2 ≤ (K ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by
    calc (K ^ 2 + K + 1) * p ^ (2 * e) * p ^ 2
        = ((K ^ 2 + K + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (K ^ 2 * (p ^ 2 + p + 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hmono
      _ = K ^ 2 * ((p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ K ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ (prime_pow_sigma_lower2 hp he)
      _ = (K ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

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

private lemma elim_ratio5 (K0 K1 K2 K3 K4 : ℕ) {p0 p1 p2 p3 p4 : ℕ} {b : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hk0 : K0 ≤ p0) (hk1 : K1 ≤ p1) (hk2 : K2 ≤ p2) (hk3 : K3 ≤ p3) (hk4 : K4 ≤ p4)
    (h1k0 : 1 ≤ K0) (h1k1 : 1 ≤ K1) (h1k2 : 1 ≤ K2) (h1k3 : 1 ≤ K3) (h1k4 : 1 ≤ K4)
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p4 * (p3 * (p2 * (p1 * (p0 * 1)))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (hgt : 2 * (K0 * K1 * K2 * K3 * K4) <
      3 * ((K0 - 1) * (K1 - 1) * (K2 - 1) * (K3 - 1) * (K4 - 1))) : False := by
  have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
  have hr1 := ratio_step h1k0 hp0.one_lt.le hk0 hr0
  have hr2 := ratio_step h1k1 hp1.one_lt.le hk1 hr1
  have hr3 := ratio_step h1k2 hp2.one_lt.le hk2 hr2
  have hr4 := ratio_step h1k3 hp3.one_lt.le hk3 hr3
  have hr5 := ratio_step h1k4 hp4.one_lt.le hk4 hr4
  have hrat : ((K0 - 1) * (K1 - 1) * (K2 - 1) * (K3 - 1) * (K4 - 1)) * (∏ p ∈ b.primeFactors, p) ≤
      (K0 * K1 * K2 * K3 * K4) * (∏ p ∈ b.primeFactors, (p - 1)) := by
    rw [hP_eq, hQ_eq]
    calc ((K0 - 1) * (K1 - 1) * (K2 - 1) * (K3 - 1) * (K4 - 1)) *
          (p4 * (p3 * (p2 * (p1 * (p0 * 1)))))
        = ((K4 - 1) * ((K3 - 1) * ((K2 - 1) * ((K1 - 1) * ((K0 - 1) * 1))))) *
            (p4 * (p3 * (p2 * (p1 * (p0 * 1))))) := by ring
      _ ≤ (K4 * (K3 * (K2 * (K1 * (K0 * 1))))) *
            ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))) := hr5
      _ = (K0 * K1 * K2 * K3 * K4) *
            ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))) := by ring
  exact elim_ratio hP_pos hrat hup hgt

private lemma elim_5pow_lower {b p0 p1 p2 p3 p4 e0 e1 e2 e3 e4 N0 D0 N1 D1 N2 D2 N3 D3 N4 D4 : ℕ}
    (hb0 : b ≠ 0)
    (hb_eq : b = p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4)
    (hsig_eq : sigma 1 (b ^ 2) =
      sigma 1 (p0 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) *
      sigma 1 (p2 ^ (2 * e2)) * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : N0 * p0 ^ (2 * e0) ≤ D0 * sigma 1 (p0 ^ (2 * e0)))
    (hl1 : N1 * p1 ^ (2 * e1) ≤ D1 * sigma 1 (p1 ^ (2 * e1)))
    (hl2 : N2 * p2 ^ (2 * e2) ≤ D2 * sigma 1 (p2 ^ (2 * e2)))
    (hl3 : N3 * p3 ^ (2 * e3) ≤ D3 * sigma 1 (p3 ^ (2 * e3)))
    (hl4 : N4 * p4 ^ (2 * e4) ≤ D4 * sigma 1 (p4 ^ (2 * e4)))
    (hDpos : 0 < D0 * D1 * D2 * D3 * D4)
    (hbig : 3 * (D0 * D1 * D2 * D3 * D4) ≤ 2 * (N0 * N1 * N2 * N3 * N4)) : False := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb2_pos : 0 < b ^ 2 := pow_pos hb_pos 2
  have hbsq : b ^ 2 = p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) *
      p3 ^ (2 * e3) * p4 ^ (2 * e4) := by rw [hb_eq]; ring
  have hcomb : (N0 * N1 * N2 * N3 * N4) * b ^ 2 ≤ (D0 * D1 * D2 * D3 * D4) * sigma 1 (b ^ 2) := by
    calc (N0 * N1 * N2 * N3 * N4) * b ^ 2
        = (N0 * p0 ^ (2 * e0)) * (N1 * p1 ^ (2 * e1)) * (N2 * p2 ^ (2 * e2)) *
            (N3 * p3 ^ (2 * e3)) * (N4 * p4 ^ (2 * e4)) := by rw [hbsq]; ring
      _ ≤ (D0 * sigma 1 (p0 ^ (2 * e0))) * (D1 * sigma 1 (p1 ^ (2 * e1))) *
            (D2 * sigma 1 (p2 ^ (2 * e2))) * (D3 * sigma 1 (p3 ^ (2 * e3))) *
            (D4 * sigma 1 (p4 ^ (2 * e4))) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl0 hl1) hl2) hl3) hl4
      _ = (D0 * D1 * D2 * D3 * D4) * sigma 1 (b ^ 2) := by rw [hsig_eq]; ring
  have h1 : 2 * (N0 * N1 * N2 * N3 * N4) * b ^ 2 ≤ (D0 * D1 * D2 * D3 * D4) * (3 * b ^ 2 - 1) := by
    have hm := Nat.mul_le_mul_left 2 hcomb
    calc 2 * (N0 * N1 * N2 * N3 * N4) * b ^ 2 = 2 * ((N0 * N1 * N2 * N3 * N4) * b ^ 2) := by ring
      _ ≤ 2 * ((D0 * D1 * D2 * D3 * D4) * sigma 1 (b ^ 2)) := hm
      _ = (D0 * D1 * D2 * D3 * D4) * (2 * sigma 1 (b ^ 2)) := by ring
      _ = (D0 * D1 * D2 * D3 * D4) * (3 * b ^ 2 - 1) := by rw [heq]
  have h2 : (D0 * D1 * D2 * D3 * D4) * (3 * b ^ 2 - 1) < 3 * (D0 * D1 * D2 * D3 * D4) * b ^ 2 := by
    have hlt : 3 * b ^ 2 - 1 < 3 * b ^ 2 := by
      have : 1 ≤ b ^ 2 := hb2_pos
      omega
    calc (D0 * D1 * D2 * D3 * D4) * (3 * b ^ 2 - 1)
        < (D0 * D1 * D2 * D3 * D4) * (3 * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hDpos
      _ = 3 * (D0 * D1 * D2 * D3 * D4) * b ^ 2 := by ring
  have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
  exact h3.not_ge hbig

private lemma odd_ge_of_gt {a b : ℕ} (hab : a < b) (hao : a % 2 = 1) (hbo : b % 2 = 1) :
    a + 2 ≤ b := by omega

private lemma prod_toFinset_of_nodup {L : List ℕ} (hnd : L.Nodup) (f : ℕ → ℕ) :
    ∏ x ∈ L.toFinset, f x = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ t.toFinset := by simp [hnd.1]
    rw [List.toFinset_cons, Finset.prod_insert ha, List.map_cons, List.prod_cons, ih hnd.2]

private lemma check19_val : checkTree 19 5 0 = true := by decide
private lemma check67_val : checkTree 67 7 0 = true := by decide
private lemma check307_val : checkTree 307 9 0 = true := by decide
private lemma check1723_val : checkTree 1723 11 0 = true := by decide

private lemma elim_5pow_fac {b p0 p1 p2 p3 p4 N0 D0 N1 D1 N2 D2 N3 D3 N4 D4 : ℕ}
    (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : b.primeFactors = {p0, p1, p2, p3, p4})
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0 : N0 * p0 ^ (2 * b.factorization p0) ≤ D0 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : N1 * p1 ^ (2 * b.factorization p1) ≤ D1 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl2 : N2 * p2 ^ (2 * b.factorization p2) ≤ D2 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (hl3 : N3 * p3 ^ (2 * b.factorization p3) ≤ D3 * sigma 1 (p3 ^ (2 * b.factorization p3)))
    (hl4 : N4 * p4 ^ (2 * b.factorization p4) ≤ D4 * sigma 1 (p4 ^ (2 * b.factorization p4)))
    (hDpos : 0 < D0 * D1 * D2 * D3 * D4)
    (hbig : 3 * (D0 * D1 * D2 * D3 * D4) ≤ 2 * (N0 * N1 * N2 * N3 * N4)) : False := by
  set e0 := b.factorization p0
  set e1 := b.factorization p1
  set e2 := b.factorization p2
  set e3 := b.factorization p3
  set e4 := b.factorization p4
  have hb_eq : b = p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
    have hfac := Nat.prod_factorization_pow_eq_self hb0
    have hprod : b.factorization.prod (fun x k => x ^ k) =
        p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
          (h01.trans (h12.trans (h23.trans h34))).ne]),
        Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]),
        Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne]),
        Finset.prod_insert (by simp [h34.ne]), Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  have hcop01 : Nat.Coprime (p0 ^ e0) (p1 ^ e1) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp1).mpr h01.ne)
  have hcop02 : Nat.Coprime (p0 ^ e0) (p2 ^ e2) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp2).mpr (h01.trans h12).ne)
  have hcop03 : Nat.Coprime (p0 ^ e0) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp3).mpr (h01.trans (h12.trans h23)).ne)
  have hcop04 : Nat.Coprime (p0 ^ e0) (p4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp4).mpr (h01.trans (h12.trans (h23.trans h34))).ne)
  have hcop12 : Nat.Coprime (p1 ^ e1) (p2 ^ e2) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp2).mpr h12.ne)
  have hcop13 : Nat.Coprime (p1 ^ e1) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp3).mpr (h12.trans h23).ne)
  have hcop14 : Nat.Coprime (p1 ^ e1) (p4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp4).mpr (h12.trans (h23.trans h34)).ne)
  have hcop23 : Nat.Coprime (p2 ^ e2) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp2 hp3).mpr h23.ne)
  have hcop24 : Nat.Coprime (p2 ^ e2) (p4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp2 hp4).mpr (h23.trans h34).ne)
  have hcop34 : Nat.Coprime (p3 ^ e3) (p4 ^ e4) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp3 hp4).mpr h34.ne)
  have hcop01_2 : Nat.Coprime (p0 ^ (2 * e0)) (p1 ^ (2 * e1)) := by convert hcop01.pow 2 2 using 1 <;> ring
  have hcop012_2 : Nat.Coprime (p0 ^ (2 * e0) * p1 ^ (2 * e1)) (p2 ^ (2 * e2)) := by
    have h := (Nat.coprime_mul_iff_left.mpr ⟨hcop02, hcop12⟩).pow 2 2
    convert h using 1 <;> ring
  have hcop0123_2 : Nat.Coprime (p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2)) (p3 ^ (2 * e3)) := by
    have h := (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨hcop03, hcop13⟩, hcop23⟩).pow 2 2
    convert h using 1 <;> ring
  have hcop01234_2 : Nat.Coprime (p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3)) (p4 ^ (2 * e4)) := by
    have h := (Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨hcop04, hcop14⟩, hcop24⟩, hcop34⟩).pow 2 2
    convert h using 1 <;> ring
  have hsig_eq : sigma 1 (b ^ 2) =
      sigma 1 (p0 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) *
      sigma 1 (p2 ^ (2 * e2)) * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)) := by
    have hbsq : b ^ 2 = p0 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) *
        p3 ^ (2 * e3) * p4 ^ (2 * e4) := by rw [hb_eq]; ring
    rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop01234_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop0123_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop012_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop01_2]
  exact elim_5pow_lower hb0 hb_eq hsig_eq heq hl0 hl1 hl2 hl3 hl4 hDpos hbig

private lemma branch_no7_no11 {b p0 p1 p2 p3 p4 : ℕ}
    (hb0 : b ≠ 0) (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h1o : p1 % 2 = 1) (h2o : p2 % 2 = 1) (h3o : p3 % 2 = 1) (h4o : p4 % 2 = 1)
    (h1d : p1 ∣ b) (h2d : p2 ∣ b) (h3d : p3 ∣ b) (h4d : p4 ∣ b)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hp0_eq : p0 = 5) (hpf_set : b.primeFactors = {p0, p1, p2, p3, p4})
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p4 * (p3 * (p2 * (p1 * (p0 * 1)))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (hl0_625 : 781 * p0 ^ (2 * b.factorization p0) ≤ 625 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl4_triv : 1 * p4 ^ (2 * b.factorization p4) ≤ 1 * sigma 1 (p4 ^ (2 * b.factorization p4)))
    (h7 : ¬ 7 ∣ b) (h11 : ¬ 11 ∣ b)
    (hsq_uni : ∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b)
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (hs67 : ¬ 67 ∣ sigma 1 (b ^ 2))
    (hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2))
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    b.primeFactors = {5, 17, 19, 29, 31} ∨
      (13 ∣ b ∧ 169 ∣ b ∧ ((17 ∣ b ∧ 289 ∣ b) ∨ (19 ∣ b ∧ 361 ∣ b))) := by
  have he1_1 : 1 ≤ b.factorization p1 := (hp1.dvd_iff_one_le_factorization hb0).mp h1d
  have he2_1 : 1 ≤ b.factorization p2 := (hp2.dvd_iff_one_le_factorization hb0).mp h2d
  have he3_1 : 1 ≤ b.factorization p3 := (hp3.dvd_iff_one_le_factorization hb0).mp h3d
  have he4_1 : 1 ≤ b.factorization p4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have hp1_ne7 : p1 ≠ 7 := by rintro rfl; exact h7 h1d
  have hp1_ne11 : p1 ≠ 11 := by rintro rfl; exact h11 h1d
  have hp1_13 : 13 ≤ p1 := by
    have : 5 < p1 := hp0_eq ▸ h01
    by_contra hlt
    have heq9 : p1 = 9 := by omega
    rw [heq9] at hp1; norm_num at hp1
  have hp1_cases : p1 = 13 ∨ p1 = 17 := by
    by_contra hneither
    have h1_19 : 19 ≤ p1 := by
      by_contra hlt
      have heq15 : p1 = 15 := by omega
      rw [heq15] at hp1; norm_num at hp1
    have h2_23 : 23 ≤ p2 := by
      have := odd_ge_of_gt (lt_of_le_of_lt h1_19 h12) (by decide) h2o
      by_contra hlt
      have heq21 : p2 = 21 := by omega
      rw [heq21] at hp2; norm_num at hp2
    have h3_29 : 29 ≤ p3 := by
      have := odd_ge_of_gt (lt_of_le_of_lt h2_23 h23) (by decide) h3o
      by_contra hlt
      have heq : p3 = 25 ∨ p3 = 27 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp3
    have h4_31 : 31 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_29 h34) (by decide) h4o
    exact elim_ratio5 5 19 23 29 31 hp0 hp1 hp2 hp3 hp4
      (by omega) h1_19 h2_23 h3_29 h4_31 (by decide) (by decide) (by decide) (by decide)
      (by decide) hP_eq hQ_eq hP_pos hup (by norm_num)
  rcases hp1_cases with h13 | h17
  · have h13d : 13 ∣ b := h13 ▸ h1d
    have h169 : 169 ∣ b := by
      have := hsq_uni 13 (by decide) h13d (Or.inl (by decide))
      norm_num at this; exact this
    have he1_2 : 2 ≤ b.factorization p1 := (Nat.Prime.pow_dvd_iff_le_factorization hp1 hb0).mp <| by
      rw [h13]; exact h169
    have hp2_cases : p2 = 17 ∨ p2 = 19 := by
      by_contra hneither
      have h2_23 : 23 ≤ p2 := by
        have : 13 < p2 := h13 ▸ h12
        by_contra hlt
        have heq : p2 = 15 ∨ p2 = 21 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp2
      by_cases hp2_23 : p2 = 23
      · have h23d : 23 ∣ b := hp2_23 ▸ h2d
        have h529 : 529 ∣ b := by
          have := hsq_uni 23 (by decide) h23d (Or.inr (Or.inl (by decide)))
          norm_num at this; exact this
        have he2_2 : 2 ≤ b.factorization p2 := (Nat.Prime.pow_dvd_iff_le_factorization hp2 hb0).mp <| by
          rw [hp2_23]; exact h529
        have hp3_cases : p3 = 29 ∨ p3 = 31 := by
          by_contra hbad3
          have h3_37 : 37 ≤ p3 := by
            have : 23 < p3 := hp2_23 ▸ h23
            by_contra hlt
            have heq : p3 = 25 ∨ p3 = 27 ∨ p3 = 33 ∨ p3 = 35 := by omega
            rcases heq with rfl | rfl | rfl | rfl <;> norm_num at hp3
          have h4_41 : 41 ≤ p4 := by
            have := odd_ge_of_gt (lt_of_le_of_lt h3_37 h34) (by decide) h4o
            by_contra hlt
            have heq39 : p4 = 39 := by omega
            rw [heq39] at hp4; norm_num at hp4
          exact elim_ratio5 5 13 23 37 41 hp0 hp1 hp2 hp3 hp4
            (by omega) (by omega) (by omega) h3_37 h4_41 (by decide) (by decide) (by decide)
            (by decide) (by decide) hP_eq hQ_eq hP_pos hup (by norm_num)
        rcases hp3_cases with h29 | h31
        · have he3_2 : 2 ≤ b.factorization p3 := (Nat.Prime.pow_dvd_iff_le_factorization hp3 hb0).mp <| by
            rw [h29]
            have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 29) (h29 ▸ h3d) hs67 ⟨13, by decide⟩
            norm_num at this; exact this
          by_cases h43 : p4 ≤ 43
          · have he4_2 : 2 ≤ b.factorization p4 := by
              by_contra hlt4
              have hfa1 : b.factorization p4 = 1 := by omega
              have hp4_set : p4 = 31 ∨ p4 = 37 ∨ p4 = 41 ∨ p4 = 43 := by
                have : 29 < p4 := h29 ▸ h34
                by_contra hbad4
                have : p4 = 33 ∨ p4 = 35 ∨ p4 = 39 := by omega
                rcases this with rfl | rfl | rfl <;> norm_num at hp4
              rcases hp4_set with hval | hval | hval | hval <;> rw [hval] at hfa1 hp4
              · exact hs3 (dvd_sigma_of_factorization_one hb0 hp4 hfa1 ⟨331, by decide⟩)
              · exact hs3 (dvd_sigma_of_factorization_one hb0 hp4 hfa1 ⟨469, by decide⟩)
              · exact hs1723 (dvd_sigma_of_factorization_one hb0 hp4 hfa1 ⟨1, by decide⟩)
              · exact hs3 (dvd_sigma_of_factorization_one hb0 hp4 hfa1 ⟨631, by decide⟩)
            exact elim_5pow_fac hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set h2sig hl0_625
              (lower_e2_of_le 13 hp1 (by omega) he1_2)
              (lower_e2_of_le 23 hp2 (by omega) he2_2)
              (lower_e2_of_le 29 hp3 (by omega) he3_2)
              (lower_e2_of_le 43 hp4 h43 he4_2) (by decide) (by norm_num)
          · have h4_47 : 47 ≤ p4 := by
              by_contra hlt
              have heq45 : p4 = 45 := by omega
              rw [heq45] at hp4; norm_num at hp4
            exact elim_ratio5 5 13 23 29 47 hp0 hp1 hp2 hp3 hp4
              (by omega) (by omega) (by omega) (by omega) h4_47
              (by decide) (by decide) (by decide) (by decide) (by decide)
              hP_eq hQ_eq hP_pos hup (by norm_num)
        · have he3_2 : 2 ≤ b.factorization p3 := (Nat.Prime.pow_dvd_iff_le_factorization hp3 hb0).mp <| by
            rw [h31]
            have := hsq_uni 31 (by decide) (h31 ▸ h3d) (Or.inl (by decide))
            norm_num at this; exact this
          by_cases h37 : p4 = 37
          · have he4_2 : 2 ≤ b.factorization p4 := (Nat.Prime.pow_dvd_iff_le_factorization hp4 hb0).mp <| by
              rw [h37]
              have := hsq_uni 37 (by decide) (h37 ▸ h4d) (Or.inl (by decide))
              norm_num at this; exact this
            exact elim_5pow_fac hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set h2sig hl0_625
              (lower_e2_of_le 13 hp1 (by omega) he1_2)
              (lower_e2_of_le 23 hp2 (by omega) he2_2)
              (lower_e2_of_le 31 hp3 (by omega) he3_2)
              (lower_e2_of_le 37 hp4 (by omega) he4_2) (by decide) (by norm_num)
          · have h4_41 : 41 ≤ p4 := by
              have : 31 < p4 := h31 ▸ h34
              by_contra hlt
              have heq : p4 = 33 ∨ p4 = 35 ∨ p4 = 39 := by omega
              rcases heq with rfl | rfl | rfl <;> norm_num at hp4
            exact elim_ratio5 5 13 23 31 41 hp0 hp1 hp2 hp3 hp4
              (by omega) (by omega) (by omega) (by omega) h4_41
              (by decide) (by decide) (by decide) (by decide) (by decide)
              hP_eq hQ_eq hP_pos hup (by norm_num)
      · have h2_29 : 29 ≤ p2 := by
          by_contra hlt
          have heq : p2 = 25 ∨ p2 = 27 := by omega
          rcases heq with rfl | rfl <;> norm_num at hp2
        have h3_31 : 31 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_29 h23) (by decide) h3o
        have h4_37 : 37 ≤ p4 := by
          have := odd_ge_of_gt (lt_of_le_of_lt h3_31 h34) (by decide) h4o
          by_contra hlt
          have heq : p4 = 33 ∨ p4 = 35 := by omega
          rcases heq with rfl | rfl <;> norm_num at hp4
        exact elim_ratio5 5 13 29 31 37 hp0 hp1 hp2 hp3 hp4
          (by omega) (by omega) h2_29 h3_31 h4_37 (by decide) (by decide) (by decide) (by decide)
          (by decide) hP_eq hQ_eq hP_pos hup (by norm_num)
    have hp2_disj : (17 ∣ b ∧ 289 ∣ b) ∨ (19 ∣ b ∧ 361 ∣ b) := by
      rcases hp2_cases with h17' | h19'
      · have hd := h17' ▸ h2d
        have hsq : 289 ∣ b := by
          have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 17) hd hs307 ⟨1, by decide⟩
          norm_num at this; exact this
        exact Or.inl ⟨hd, hsq⟩
      · have hd := h19' ▸ h2d
        have hsq : 361 ∣ b := by
          have := hsq_uni 19 (by decide) hd (Or.inl (by decide))
          norm_num at this; exact this
        exact Or.inr ⟨hd, hsq⟩
    exact Or.inr ⟨h13d, h169, hp2_disj⟩
  · have hp2_eq : p2 = 19 := by
      have h2_19 : 19 ≤ p2 := odd_ge_of_gt (h17 ▸ h12) (by decide) h2o
      by_contra hne19
      have h2_23 : 23 ≤ p2 := by
        by_contra hlt
        have heq21 : p2 = 21 := by omega
        rw [heq21] at hp2; norm_num at hp2
      have h3_29 : 29 ≤ p3 := by
        have := odd_ge_of_gt (lt_of_le_of_lt h2_23 h23) (by decide) h3o
        by_contra hlt
        have heq : p3 = 25 ∨ p3 = 27 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp3
      have h4_31 : 31 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_29 h34) (by decide) h4o
      exact elim_ratio5 5 17 23 29 31 hp0 hp1 hp2 hp3 hp4
        (by omega) (by omega) h2_23 h3_29 h4_31 (by decide) (by decide) (by decide) (by decide)
        (by decide) hP_eq hQ_eq hP_pos hup (by norm_num)
    have he1_2 : 2 ≤ b.factorization p1 := (Nat.Prime.pow_dvd_iff_le_factorization hp1 hb0).mp <| by
      rw [h17]
      have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 17) (h17 ▸ h1d) hs307 ⟨1, by decide⟩
      norm_num at this; exact this
    have he2_2 : 2 ≤ b.factorization p2 := (Nat.Prime.pow_dvd_iff_le_factorization hp2 hb0).mp <| by
      rw [hp2_eq]
      have := hsq_uni 19 (by decide) (hp2_eq ▸ h2d) (Or.inl (by decide))
      norm_num at this; exact this
    have hp3_ne23 : p3 ≠ 23 := by
      rintro hp3_23
      have he3_2 : 2 ≤ b.factorization p3 := (Nat.Prime.pow_dvd_iff_le_factorization hp3 hb0).mp <| by
        rw [hp3_23]
        have := hsq_uni 23 (by decide) (hp3_23 ▸ h3d) (Or.inr (Or.inl (by decide)))
        norm_num at this; exact this
      by_cases h47 : 47 ≤ p4
      · exact elim_ratio5 5 17 19 23 47 hp0 hp1 hp2 hp3 hp4
          (by omega) (by omega) (by omega) (by omega) h47
          (by decide) (by decide) (by decide) (by decide) (by decide)
          hP_eq hQ_eq hP_pos hup (by norm_num)
      · have hp4_le43 : p4 ≤ 43 := by
          by_contra hgt
          have heq45 : p4 = 45 := by omega
          rw [heq45] at hp4; norm_num at hp4
        exact elim_5pow_fac hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set h2sig hl0_625
          (lower_e2_of_le 17 hp1 (by omega) he1_2)
          (lower_e2_of_le 19 hp2 (by omega) he2_2)
          (lower_e2_of_le 23 hp3 (by omega) he3_2)
          (lower_e1_of_le 43 hp4 hp4_le43 he4_1)
          (by decide) (by norm_num)
    have hp3_eq : p3 = 29 := by
      have h3_29 : 29 ≤ p3 := by
        have : 19 < p3 := hp2_eq ▸ h23
        by_contra hlt
        have heq : p3 = 21 ∨ p3 = 25 ∨ p3 = 27 := by omega
        rcases heq with rfl | rfl | rfl <;> norm_num at hp3
      by_contra hne29
      have h3_31 : 31 ≤ p3 := by omega
      have h4_37 : 37 ≤ p4 := by
        have := odd_ge_of_gt (lt_of_le_of_lt h3_31 h34) (by decide) h4o
        by_contra hlt
        have heq : p4 = 33 ∨ p4 = 35 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp4
      exact elim_ratio5 5 17 19 31 37 hp0 hp1 hp2 hp3 hp4
        (by omega) (by omega) (by omega) h3_31 h4_37 (by decide) (by decide) (by decide)
        (by decide) (by decide) hP_eq hQ_eq hP_pos hup (by norm_num)
    have hp4_eq : p4 = 31 := by
      have h4_31 : 31 ≤ p4 := odd_ge_of_gt (hp3_eq ▸ h34) (by decide) h4o
      by_contra hne31
      have h4_37 : 37 ≤ p4 := by
        by_contra hlt
        have heq : p4 = 33 ∨ p4 = 35 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp4
      exact elim_ratio5 5 17 19 29 37 hp0 hp1 hp2 hp3 hp4
        (by omega) (by omega) (by omega) (by omega) h4_37
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hP_eq hQ_eq hP_pos hup (by norm_num)
    rw [hp0_eq, h17, hp2_eq, hp3_eq, hp4_eq] at hpf_set
    exact Or.inl hpf_set

private lemma find_7_eq_p1 {p0 p1 p2 p3 p4 : ℕ} (h01 : p0 < p1) (h12 : p1 < p2)
    (h23 : p2 < p3) (h34 : p3 < p4) (hp0_eq : p0 = 5) (h1o : p1 % 2 = 1)
    (hmem : 7 ∈ ([p0, p1, p2, p3, p4] : List ℕ).toFinset) : p1 = 7 := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h
  · exfalso; omega
  · exact h.symm
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

private lemma find_11_eq_p2 {p0 p1 p2 p3 p4 : ℕ} (hp2 : p2.Prime) (_h01 : p0 < p1)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (hp0_eq : p0 = 5) (hp1_eq : p1 = 7)
    (h2o : p2 % 2 = 1) (hmem : 11 ∈ ([p0, p1, p2, p3, p4] : List ℕ).toFinset) : p2 = 11 := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exact h.symm
  · exfalso; have : p2 = 9 := by omega
    rw [this] at hp2; norm_num at hp2
  · exfalso; have : p2 = 9 := by omega
    rw [this] at hp2; norm_num at hp2

private lemma find_11_eq_p1 {p0 p1 p2 p3 p4 : ℕ} (hp1 : p1.Prime) (h01 : p0 < p1)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (hp0_eq : p0 = 5)
    (hp1_ne7 : p1 ≠ 7) (h1o : p1 % 2 = 1)
    (hmem : 11 ∈ ([p0, p1, p2, p3, p4] : List ℕ).toFinset) : p1 = 11 := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h
  · exfalso; omega
  · exact h.symm
  · exfalso; have : p1 = 9 := by omega
    rw [this] at hp1; norm_num at hp1
  · exfalso; have : p1 = 9 := by omega
    rw [this] at hp1; norm_num at hp1
  · exfalso; have : p1 = 9 := by omega
    rw [this] at hp1; norm_num at hp1

private lemma branch_7_no11_bd {b p0 p1 p2 p3 p4 p_bd : ℕ} (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h2d : p2 ∣ b) (hpf_to : b.primeFactors = ([p0, p1, p2, p3, p4] : List ℕ).toFinset)
    (hpf_set : b.primeFactors = {p0, p1, p2, p3, p4})
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hl0_625 : 781 * p0 ^ (2 * b.factorization p0) ≤ 625 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1_2401 : 2801 * p1 ^ (2 * b.factorization p1) ≤ 2401 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl3_triv : 1 * p3 ^ (2 * b.factorization p3) ≤ 1 * sigma 1 (p3 ^ (2 * b.factorization p3)))
    (hl4_triv : 1 * p4 ^ (2 * b.factorization p4) ≤ 1 * sigma 1 (p4 ^ (2 * b.factorization p4)))
    (hp1_eq : p1 = 7) (h11 : ¬ 11 ∣ b)
    (hp_bd : p_bd.Prime) (hpd_bd : p_bd ∣ b) (hp_11 : 11 ≤ p_bd) (hp_103 : p_bd ≤ 103)
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (hs7 : ¬ 7 ∣ sigma 1 (b ^ 2))
    (hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 37 ≤ p ∧ p ≤ 103 := by
  have hp2_ne11 : p2 ≠ 11 := by rintro rfl; exact h11 h2d
  have hp2_13 : 13 ≤ p2 := by
    have : 7 < p2 := hp1_eq ▸ h12
    have h2o := Nat.Prime.eq_two_or_odd hp2
    rcases h2o with h2_eq | h2o
    · exfalso; linarith only [h2_eq, this]
    · by_contra hlt
      have heq9 : p2 = 9 := by omega
      rw [heq9] at hp2; norm_num at hp2
  have hp2_103 : p2 ≤ 103 := by
    have hm := Nat.mem_primeFactors.mpr ⟨hp_bd, hpd_bd, hb0⟩
    rw [hpf_to] at hm
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
  have hp2_37 : 37 ≤ p2 := by
    by_contra hlt37
    have hp2_le31 : p2 ≤ 31 := by
      have h2o := Nat.Prime.eq_two_or_odd hp2
      rcases h2o with h2_eq | h2o
      · exfalso; omega
      · by_contra hlt31
        have heq : p2 = 33 ∨ p2 = 35 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp2
    have he2_1 : 1 ≤ b.factorization p2 := (hp2.dvd_iff_one_le_factorization hb0).mp h2d
    have he2_2 : 2 ≤ b.factorization p2 := by
      by_contra hlt2
      have hfa1 : b.factorization p2 = 1 := by omega
      have h2o := Nat.Prime.eq_two_or_odd hp2
      have hp2_cases : p2 = 13 ∨ p2 = 17 ∨ p2 = 19 ∨ p2 = 23 ∨ p2 = 29 ∨ p2 = 31 := by
        rcases h2o with h2_eq | h2o
        · exfalso; omega
        · by_contra hbad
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
    exact elim_5pow_fac hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set h2sig hl0_625 hl1_2401
      (lower_e2_of_le 31 hp2 hp2_le31 he2_2) hl3_triv hl4_triv (by decide) (by norm_num)
  exact ⟨p2, hp2, h2d, hp2_37, hp2_103⟩

private lemma branch_no7_11_disj {b p0 p1 p2 p3 p4 : ℕ} (hb0 : b ≠ 0)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h1o : p1 % 2 = 1) (h2o : p2 % 2 = 1) (h3o : p3 % 2 = 1) (h4o : p4 % 2 = 1)
    (h2d : p2 ∣ b) (_h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hp0_eq : p0 = 5) (hp1_eq : p1 = 11)
    (hP_eq : (∏ p ∈ b.primeFactors, p) = p4 * (p3 * (p2 * (p1 * (p0 * 1)))))
    (hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))))
    (hP_pos : 0 < ∏ p ∈ b.primeFactors, p)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (hsq_uni : ∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b)
    (hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) :
    (13 ∣ b ∧ 169 ∣ b) ∨ (17 ∣ b ∧ 289 ∣ b) ∨ (19 ∣ b ∧ 361 ∣ b) ∨
      (23 ∣ b ∧ 529 ∣ b) ∨ (29 ∣ b ∧ 841 ∣ b) := by
  have hp2_le29 : p2 ≤ 29 := by
    by_contra hgt29
    have h2_31 : 31 ≤ p2 := by omega
    have h3_37 : 37 ≤ p3 := by
      have := odd_ge_of_gt (lt_of_le_of_lt h2_31 h23) (by decide) h3o
      by_contra hlt
      have heq : p3 = 33 ∨ p3 = 35 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp3
    have h4_41 : 41 ≤ p4 := by
      have := odd_ge_of_gt (lt_of_le_of_lt h3_37 h34) (by decide) h4o
      by_contra hlt
      have heq39 : p4 = 39 := by omega
      rw [heq39] at hp4; norm_num at hp4
    exact elim_ratio5 5 11 31 37 41 hp0 hp1 hp2 hp3 hp4
      (by omega) (by omega) h2_31 h3_37 h4_41 (by decide) (by decide) (by decide) (by decide)
      (by decide) hP_eq hQ_eq hP_pos hup (by norm_num)
  have hp2_cases : p2 = 13 ∨ p2 = 17 ∨ p2 = 19 ∨ p2 = 23 ∨ p2 = 29 := by
    have h2_13 : 13 ≤ p2 := by
      have : 11 < p2 := hp1_eq ▸ h12
      omega
    by_contra hbad
    have : p2 = 15 ∨ p2 = 21 ∨ p2 = 25 ∨ p2 = 27 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num at hp2
  rcases hp2_cases with hval | hval | hval | hval | hval
  · have hd := hval ▸ h2d
    have hsq : 169 ∣ b := by
      have := hsq_uni 13 (by decide) hd (Or.inl (by decide))
      norm_num at this; exact this
    exact Or.inl ⟨hd, hsq⟩
  · have hd := hval ▸ h2d
    have hsq : 289 ∣ b := by
      have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 17) hd hs307 ⟨1, by decide⟩
      norm_num at this; exact this
    exact Or.inr (Or.inl ⟨hd, hsq⟩)
  · have hd := hval ▸ h2d
    have hsq : 361 ∣ b := by
      have := hsq_uni 19 (by decide) hd (Or.inl (by decide))
      norm_num at this; exact this
    exact Or.inr (Or.inr (Or.inl ⟨hd, hsq⟩))
  · have hd := hval ▸ h2d
    have hsq : 529 ∣ b := by
      have := hsq_uni 23 (by decide) hd (Or.inr (Or.inl (by decide)))
      norm_num at this; exact this
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, hsq⟩)))
  · have hd := hval ▸ h2d
    have hsq : 841 ∣ b := by
      have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 29) hd hs67 ⟨13, by decide⟩
      norm_num at this; exact this
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hd, hsq⟩)))

/-- `¬ 7 ∣ b ∧ ¬ 11 ∣ b`: `b.primeFactors = {5, 17, 19, 29, 31}` or `13 ∣ b` with `17 ∣ b ∨ 19 ∣ b`. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → 25 ∣ b → ¬ 7 ∣ b → ¬ 11 ∣ b → b.primeFactors.card = 5 →
    (b.primeFactors = {5, 17, 19, 29, 31} ∨
      (13 ∣ b ∧ 169 ∣ b ∧ ((17 ∣ b ∧ 289 ∣ b) ∨ (19 ∣ b ∧ 361 ∣ b)))) →
    (∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b) →
    4 ∣ sigma 1 (b ^ 2) - b ^ 2 → 3 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) → ¬ 67 ∣ sigma 1 (b ^ 2) →
    ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

/-- `¬ 7 ∣ b ∧ 11 ∣ b`: forces `125 ∣ b`, `121 ∣ b`, and `p2 ∈ {13, 17, 19, 23, 29}`. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → 125 ∣ b → ¬ 7 ∣ b → 121 ∣ b → b.primeFactors.card = 5 →
    ((13 ∣ b ∧ 169 ∣ b) ∨ (17 ∣ b ∧ 289 ∣ b) ∨ (19 ∣ b ∧ 361 ∣ b) ∨
      (23 ∣ b ∧ 529 ∣ b) ∨ (29 ∣ b ∧ 841 ∣ b)) →
    (∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b) →
    4 ∣ sigma 1 (b ^ 2) - b ^ 2 → 3 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) → ¬ 67 ∣ sigma 1 (b ^ 2) →
    ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

/-- `7 ∣ b ∧ ¬ 11 ∣ b`: forces `49 ∣ b` and a prime factor `p ∈ [37, 103]`. -/
def H3 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → 25 ∣ b → 49 ∣ b → ¬ 11 ∣ b → b.primeFactors.card = 5 →
    (∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 37 ≤ p ∧ p ≤ 103) →
    (∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b) →
    4 ∣ sigma 1 (b ^ 2) - b ^ 2 → 3 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) → ¬ 67 ∣ sigma 1 (b ^ 2) →
    ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 b hodd hb3 h25 hc5 hor h7imp h11imp h4 h3dvd hs3 hs5 hs7 hs31 heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb5 : 5 ∣ b := dvd_trans (by decide) h25
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_of_dvd hb_pos hb5)
  have h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 := by
    have hge := self_le_sigma_one (pow_ne_zero 2 hb0)
    have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb_pos
    omega
  have hs19 := not_dvd_sigma_mod 19 5 hb0 (by decide) (by decide) h2sig check19_val
  have hs67 := not_dvd_sigma_mod 67 7 hb0 (by decide) (by decide) h2sig check67_val
  have hs307 := not_dvd_sigma_mod 307 9 hb0 (by decide) (by decide) h2sig check307_val
  have hs1723 := not_dvd_sigma_mod 1723 11 hb0 (by decide) (by decide) h2sig check1723_val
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
  have hlen : L.length = 5 := by rw [Finset.length_sort, hc5]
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
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  obtain ⟨hp0, h0_5, _, _⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, h1d⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, h2d⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3o, h3d⟩ := hmem p3 (by simp)
  obtain ⟨hp4, _, h4o, h4d⟩ := hmem p4 (by simp)
  have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h12 : p1 < p2 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp hsorted).2).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp hnd).2).2).2).1 (by simp [h]))
  have hpf_to : b.primeFactors = ([p0, p1, p2, p3, p4] : List ℕ).toFinset := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    exact congrArg List.toFinset hL
  have hpf_set : b.primeFactors = {p0, p1, p2, p3, p4} := by
    rw [hpf_to]
    ext x; simp
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ b.primeFactors, p) = p4 * (p3 * (p2 * (p1 * (p0 * 1)))) := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, id x = _
    rw [hL, prod_toFinset_of_nodup hnd id]
    simp; ring
  have hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))) := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, (x - 1) = _
    rw [hL, prod_toFinset_of_nodup hnd (fun q => q - 1)]
    simp; ring
  have h5_mem : 5 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb5, hb0⟩
  have hp0_eq : p0 = 5 := by
    rw [hpf_to] at h5_mem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h5_mem
    rcases h5_mem with h | h | h | h | h
    · exact h.symm
    · exfalso; linarith only [h01, h0_5, h]
    · exfalso; linarith only [h01, h12, h0_5, h]
    · exfalso; linarith only [h01, h12, h23, h0_5, h]
    · exfalso; linarith only [h01, h12, h23, h34, h0_5, h]
  have he0_2 : 2 ≤ b.factorization p0 := by
    rw [hp0_eq]
    exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h25
  have hl0_625 : 781 * p0 ^ (2 * b.factorization p0) ≤
      625 * sigma 1 (p0 ^ (2 * b.factorization p0)) := by
    have h := prime_pow_sigma_lower4 hp0 he0_2
    rw [hp0_eq] at h ⊢; norm_num at h ⊢; exact h
  have hl3_triv : 1 * p3 ^ (2 * b.factorization p3) ≤
      1 * sigma 1 (p3 ^ (2 * b.factorization p3)) := by
    simpa only [one_mul] using
      self_le_sigma_one (pow_ne_zero (2 * b.factorization p3) hp3.ne_zero)
  have hl4_triv : 1 * p4 ^ (2 * b.factorization p4) ≤
      1 * sigma 1 (p4 ^ (2 * b.factorization p4)) := by
    simpa only [one_mul] using
      self_le_sigma_one (pow_ne_zero (2 * b.factorization p4) hp4.ne_zero)
  by_cases h7 : 7 ∣ b
  · obtain ⟨h49, ⟨p_bd, hp_bd, hpd_bd, hp_11, hp_103⟩⟩ := h7imp h7
    have h7_mem : 7 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hb0⟩
    have hp1_eq : p1 = 7 := by
      rw [hpf_to] at h7_mem
      exact find_7_eq_p1 h01 h12 h23 h34 hp0_eq h1o h7_mem
    have he1_2 : 2 ≤ b.factorization p1 := by
      rw [hp1_eq]
      exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h49
    have hl1_2401 : 2801 * p1 ^ (2 * b.factorization p1) ≤
        2401 * sigma 1 (p1 ^ (2 * b.factorization p1)) := by
      have h := prime_pow_sigma_lower4 hp1 he1_2
      rw [hp1_eq] at h ⊢; norm_num at h ⊢; exact h
    by_cases h11 : 11 ∣ b
    · obtain ⟨_, h121⟩ := h11imp h11
      have h11_mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hb0⟩
      have hp2_eq : p2 = 11 := by
        rw [hpf_to] at h11_mem
        exact find_11_eq_p2 hp2 h01 h12 h23 h34 hp0_eq hp1_eq h2o h11_mem
      have he2_2 : 2 ≤ b.factorization p2 := by
        rw [hp2_eq]
        exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h121
      have hl2_14641 : 16105 * p2 ^ (2 * b.factorization p2) ≤
          14641 * sigma 1 (p2 ^ (2 * b.factorization p2)) := by
        have h := prime_pow_sigma_lower4 hp2 he2_2
        rw [hp2_eq] at h ⊢; norm_num at h ⊢; exact h
      exact False.elim (elim_5pow_fac hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 hpf_set h2sig
        hl0_625 hl1_2401 hl2_14641 hl3_triv hl4_triv (by decide) (by norm_num))
    · have hex := branch_7_no11_bd hb0 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 h2d hpf_to hpf_set
        h2sig hl0_625 hl1_2401 hl3_triv hl4_triv hp1_eq h11 hp_bd hpd_bd hp_11 hp_103
        hs3 hs7 hs67 hs307
      exact h3 b hodd hb3 h25 h49 h11 hc5 hex hsq_uni
        h4 h3dvd hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq
  · by_cases h11 : 11 ∣ b
    · obtain ⟨h125, h121⟩ := h11imp h11
      have h11_mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hb0⟩
      have hp1_ne7 : p1 ≠ 7 := by rintro rfl; exact h7 h1d
      have hp1_eq : p1 = 11 := by
        rw [hpf_to] at h11_mem
        exact find_11_eq_p1 hp1 h01 h12 h23 h34 hp0_eq hp1_ne7 h1o h11_mem
      have hdisj := branch_no7_11_disj hb0 hp0 hp1 hp2 hp3 hp4 h1o h2o h3o h4o h2d
        h01 h12 h23 h34 hp0_eq hp1_eq hP_eq hQ_eq hP_pos hup hsq_uni hs67 hs307
      exact h2 b hodd hb3 h125 h7 h121 hc5 hdisj hsq_uni
        h4 h3dvd hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq
    · have hres := branch_no7_no11 hb0 hp0 hp1 hp2 hp3 hp4 h1o h2o h3o h4o
        h1d h2d h3d h4d h01 h12 h23 h34 hp0_eq hpf_set hP_eq hQ_eq hP_pos hup hl0_625 hl4_triv
        h7 h11 hsq_uni hs3 hs67 hs307 hs1723 h2sig
      exact h1 b hodd hb3 h25 h7 h11 hc5 hres hsq_uni
        h4 h3dvd hs3 hs5 hs7 hs19 hs31 hs67 hs307 hs1723 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
