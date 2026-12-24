import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Elimination of `¬ 7 ∣ b` and square-factor forcing (`25 ∣ b`, `49 ∣ b`) for `5 ∣ b`, `ω(b) = 4`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1.H1`:
For odd `b` with `¬ 3 ∣ b`, `5 ∣ b`, `b.primeFactors.card = 4`, `(7 ∣ b ∨ 11 ∣ b ∨ 13 ∣ b)`,
and `b ^ 2 - 1 = 2 * (σ(b ^ 2) - b ^ 2)`:
1. Establishes the modular obstructions on `σ(b ^ 2)`:
   `¬ q ∣ σ(b ^ 2)` for `q ∈ {3, 5, 7, 31, 67, 307}` (since `3 * r ^ 2 % q ≠ 1` for all `r`),
   `¬ p ∣ σ(b ^ 2)` for any `p ∣ b`, and `σ(b ^ 2) % 4 = 1`.
2. Forces `2 ≤ b.factorization 5` (`25 ∣ b`, since `σ(5^2) = 31`), `2 ≤ b.factorization 7`
   when `7 ∣ b` (`49 ∣ b`, since `3 ∣ σ(7^2) = 57`), and `3 ≤ b.factorization 5` when `11 ∣ b`
   (since `11 ∣ σ(5^4) = 781`).
3. Completely eliminates `¬ 7 ∣ b`:
   - If `¬ 11 ∣ b`, then `13 ∣ b`, leaving only `{5, 13, 17, 19}` and `{5, 13, 17, 23}`, both
     excluded by `e_p ≥ 2` lower bounds (`> 3 / 2`);
   - Hence `11 ∣ b`; if `¬ 13 ∣ b`, only `{5, 11, 17, p3}` (`p3 ∈ {19, 23, 29, 31, 37}`) and
     `{5, 11, 19, p3}` (`p3 ∈ {23, 29}`) survive upper ratio bounds, all excluded by `e_p ≥ 2`;
   - Hence `13 ∣ b`, forcing `b.primeFactors = {5, 11, 13, p3}` with `e_5 ≥ 3`, `e_11 ≥ 2`, `e_13 ≥ 2`,
     where `149 ≤ p3` fails the upper ratio bound and `17 ≤ p3 ≤ 139` fails the lower bound.
4. Splits `7 ∣ b` (`25 ∣ b`, `49 ∣ b`, `ω(b) = 4`, modular obstructions on `σ(b ^ 2)`) into:
   - `H1`: `11 ∣ b` (`b.primeFactors` contains `{5, 7, 11}`);
   - `H2`: `¬ 11 ∣ b`, proving `∃ p, p.Prime ∧ p ∣ b ∧ 13 ≤ p ∧ p ≤ 67`
     (since `(5/4)(7/6)(71/70)(73/72) = 5183 / 3456 < 3 / 2`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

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
      _ ≤ ∑ i ∈ Finset.range (2 * e + 1), p ^ i :=
          Finset.sum_le_sum_of_subset hsub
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

private lemma prime_pow_5_sigma_lower6 {e : ℕ} (he : 3 ≤ e) :
    19531 * 5 ^ (2 * e) ≤ 5 ^ 6 * sigma 1 (5 ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  have h2e : 6 ≤ 2 * e := by omega
  have hsub : ({2 * e - 6, 2 * e - 5, 2 * e - 4, 2 * e - 3, 2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) ⊆
      Finset.range (2 * e + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  have h1 : 2 * e - 6 ∉ ({2 * e - 5, 2 * e - 4, 2 * e - 3, 2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h2 : 2 * e - 5 ∉ ({2 * e - 4, 2 * e - 3, 2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h3 : 2 * e - 4 ∉ ({2 * e - 3, 2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h4 : 2 * e - 3 ∉ ({2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h5 : 2 * e - 2 ∉ ({2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h6 : 2 * e - 1 ∉ ({2 * e} : Finset ℕ) := by simp; omega
  have hsum : 5 ^ (2 * e - 6) + 5 ^ (2 * e - 5) + 5 ^ (2 * e - 4) + 5 ^ (2 * e - 3) +
      5 ^ (2 * e - 2) + 5 ^ (2 * e - 1) + 5 ^ (2 * e) ≤
      ∑ i ∈ Finset.range (2 * e + 1), 5 ^ i := by
    calc _ = ∑ i ∈ ({2 * e - 6, 2 * e - 5, 2 * e - 4, 2 * e - 3, 2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ), 5 ^ i := by
            rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
              Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_insert h6, Finset.sum_singleton]; ring
      _ ≤ ∑ i ∈ Finset.range (2 * e + 1), 5 ^ i := Finset.sum_le_sum_of_subset hsub
  have hmul := Nat.mul_le_mul_left (5 ^ 6) hsum
  have hp6 : 5 ^ 6 * 5 ^ (2 * e - 6) = 5 ^ (2 * e) := by rw [← pow_add, show 6 + (2 * e - 6) = 2 * e by omega]
  have hp5 : 5 ^ 6 * 5 ^ (2 * e - 5) = 5 * 5 ^ (2 * e) := by rw [← pow_add, ← pow_succ', show 6 + (2 * e - 5) = 2 * e + 1 by omega]
  have hp4 : 5 ^ 6 * 5 ^ (2 * e - 4) = 5 ^ 2 * 5 ^ (2 * e) := by rw [← pow_add, ← pow_add, show 6 + (2 * e - 4) = 2 + 2 * e by omega]
  have hp3 : 5 ^ 6 * 5 ^ (2 * e - 3) = 5 ^ 3 * 5 ^ (2 * e) := by rw [← pow_add, ← pow_add, show 6 + (2 * e - 3) = 3 + 2 * e by omega]
  have hp2 : 5 ^ 6 * 5 ^ (2 * e - 2) = 5 ^ 4 * 5 ^ (2 * e) := by rw [← pow_add, ← pow_add, show 6 + (2 * e - 2) = 4 + 2 * e by omega]
  have hp1 : 5 ^ 6 * 5 ^ (2 * e - 1) = 5 ^ 5 * 5 ^ (2 * e) := by rw [← pow_add, ← pow_add, show 6 + (2 * e - 1) = 5 + 2 * e by omega]
  calc 19531 * 5 ^ (2 * e)
      = (5 ^ 6 + 5 ^ 5 + 5 ^ 4 + 5 ^ 3 + 5 ^ 2 + 5 + 1) * 5 ^ (2 * e) := by norm_num
    _ = 5 ^ 6 * (5 ^ (2 * e - 6) + 5 ^ (2 * e - 5) + 5 ^ (2 * e - 4) + 5 ^ (2 * e - 3) +
          5 ^ (2 * e - 2) + 5 ^ (2 * e - 1) + 5 ^ (2 * e)) := by
        rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, hp6, hp5, hp4, hp3, hp2, hp1]; ring
    _ ≤ 5 ^ 6 * ∑ i ∈ Finset.range (2 * e + 1), 5 ^ i := hmul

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

private lemma not_dvd_sigma_of_dvd_b {b p : ℕ} (hb0 : b ≠ 0) (hp : 2 ≤ p)
    (hpd : p ∣ b) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) : ¬ p ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0)
  have hpb2 : p ∣ 3 * b ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpd (by decide)) 3
  obtain ⟨m, hm⟩ := hpb2
  have hpm1 : 1 ≤ p * m := by rw [← hm]; omega
  rw [hk, hm] at heq
  have hmul : p * (m - 2 * k) = 1 := by
    zify [hpm1] at heq
    have : (p : ℤ) * (↑m - 2 * ↑k) = 1 := by linarith only [heq]
    have hge : 1 ≤ (m : ℤ) - 2 * k := by nlinarith
    zify [show 2 * k ≤ m by omega]
    exact this
  have hle : p ≤ 1 := Nat.le_of_dvd Nat.one_pos ⟨m - 2 * k, hmul.symm⟩
  omega

private lemma dvd_sigma_of_factorization_one {b p q : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
    (hfa : b.factorization p = 1) (hq : q ∣ p ^ 2 + p + 1) : q ∣ sigma 1 (b ^ 2) := by
  let a := b.factorization p
  have ha1 : a = 1 := hfa
  let m := b / p ^ a
  have hbm : b = p ^ a * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd b p)).symm
  have hpnd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hb0
  have hcop : Nat.Coprime (p ^ a) m := Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hpnd)
  have hcop2 : Nat.Coprime (p ^ (2 * a)) (m ^ 2) := by convert hcop.pow 2 2 using 1; ring
  have hbsq : b ^ 2 = p ^ (2 * a) * m ^ 2 := by rw [hbm]; ring
  have hsig : sigma 1 (b ^ 2) = sigma 1 (p ^ (2 * a)) * sigma 1 (m ^ 2) := by
    rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  have hp2 : sigma 1 (p ^ (2 * a)) = p ^ 2 + p + 1 := by
    rw [ha1, mul_one, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [hsig, hp2]
  exact dvd_mul_of_dvd_left hq _

private lemma factor_five_two_dvd_sigma {b : ℕ} (hb0 : b ≠ 0) (hf5 : b.factorization 5 = 2) :
    11 ∣ sigma 1 (b ^ 2) := by
  have hp5 : Nat.Prime 5 := by decide
  let m := b / 5 ^ (b.factorization 5)
  have hbm : b = 5 ^ (b.factorization 5) * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd b 5)).symm
  have h5nd : ¬ 5 ∣ m := Nat.not_dvd_ordCompl hp5 hb0
  have hcop : Nat.Coprime (5 ^ (b.factorization 5)) m :=
    Nat.Coprime.pow_left _ (hp5.coprime_iff_not_dvd.mpr h5nd)
  have hcop2 : Nat.Coprime (5 ^ (2 * b.factorization 5)) (m ^ 2) := by
    convert hcop.pow 2 2 using 1; ring
  have hbsq : b ^ 2 = 5 ^ (2 * b.factorization 5) * m ^ 2 := by
    conv_lhs => rw [hbm]
    ring
  have hsig : sigma 1 (b ^ 2) = sigma 1 (5 ^ (2 * b.factorization 5)) * sigma 1 (m ^ 2) := by
    rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  have hs5 : sigma 1 (5 ^ (2 * b.factorization 5)) = 781 := by
    rw [hf5, sigma_one_apply_prime_pow hp5]
    norm_num [Finset.sum_range_succ]
  rw [hsig, hs5]
  exact dvd_mul_of_dvd_left ⟨71, by decide⟩ _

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
    (hratio : Q0 * P ≤ P0 * Q)
    (hup : 3 * Q ≤ 2 * P)
    (hlt : 2 * P0 < 3 * Q0) : False := by
  have h1 : 3 * Q0 * P ≤ 3 * (P0 * Q) := by
    calc 3 * Q0 * P = 3 * (Q0 * P) := by ring
      _ ≤ 3 * (P0 * Q) := Nat.mul_le_mul_left 3 hratio
  have h2 : 3 * (P0 * Q) ≤ 2 * P0 * P := by
    calc 3 * (P0 * Q) = P0 * (3 * Q) := by ring
      _ ≤ P0 * (2 * P) := Nat.mul_le_mul_left P0 hup
      _ = 2 * P0 * P := by ring
  have h3 : 2 * P0 * P < 3 * Q0 * P := Nat.mul_lt_mul_of_pos_right hlt hP
  omega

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

private lemma odd_ge_of_ge_ne {a b : ℕ} (hab : a ≤ b) (hne : b ≠ a) (hao : a % 2 = 1)
    (hbo : b % 2 = 1) : a + 2 ≤ b := by omega

private lemma eq_one_of_le_not_two {e : ℕ} (h1 : 1 ≤ e) (h2 : ¬ 2 ≤ e) : e = 1 := by omega

private lemma absurd_odd_between {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hao : a % 2 = 1) (hbo : b % 2 = 1) (hle : c ≤ a + 2) : False := by omega

private lemma absurd_13_p2 {p1 p2 : ℕ} (h1 : 11 ≤ p1) (hne : p1 ≠ 11) (h12 : p1 < p2)
    (h1o : p1 % 2 = 1) (h : 13 = p2) : False := by omega

private lemma absurd_13_p3 {p1 p2 p3 : ℕ} (h1 : 11 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3)
    (h2o : p2 % 2 = 1) (h : 13 = p3) : False := by omega

private lemma elim_no7_card4 {b : ℕ} (hb0 : b ≠ 0) (hodd : Odd b) (hb3 : ¬ 3 ∣ b) (hb5 : 5 ∣ b)
    (hc4 : b.primeFactors.card = 4) (hor : 7 ∣ b ∨ 11 ∣ b ∨ 13 ∣ b) (hn7 : ¬ 7 ∣ b)
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (hs7 : ¬ 7 ∣ sigma 1 (b ^ 2))
    (hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (hs67 : ¬ 67 ∣ sigma 1 (b ^ 2))
    (hs307 : ¬ 307 ∣ sigma 1 (b ^ 2))
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) : False := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_of_dvd hb_pos hb5)
  have hup := upper_prod_ratio hb_gt1 heq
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
      · exact absurd hdx (fun h2 => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2))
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
  obtain ⟨hp0, h0_5, h0o, h0d⟩ := hmem p0 (by simp)
  obtain ⟨hp1, h1_5, h1o, h1d⟩ := hmem p1 (by simp)
  obtain ⟨hp2, h2_5, h2o, h2d⟩ := hmem p2 (by simp)
  obtain ⟨hp3, h3_5, h3o, h3d⟩ := hmem p3 (by simp)
  have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have hpf : b.primeFactors = {p0, p1, p2, p3} := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]; change L.toFinset = _; rw [hL]; ext x; simp
  have h5_mem : 5 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb5, hb0⟩
  have hp0_eq : p0 = 5 := by
    rw [hpf] at h5_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_mem
    rcases h5_mem with rfl | rfl | rfl | rfl
    · rfl
    · exfalso; linarith only [h01, h0_5]
    · exfalso; linarith only [h01, h12, h0_5]
    · exfalso; linarith only [h01, h12, h23, h0_5]
  subst hp0_eq
  have hp1_ne7 : p1 ≠ 7 := by rintro rfl; exact hn7 h1d
  have hp2_ne7 : p2 ≠ 7 := by rintro rfl; exact hn7 h2d
  have hp3_ne7 : p3 ≠ 7 := by rintro rfl; exact hn7 h3d
  have h1_11 : 11 ≤ p1 := by
    by_contra hlt11
    have heq9 : p1 = 9 := by omega
    rw [heq9] at hp1; norm_num at hp1
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ b.primeFactors, p) = 5 * p1 * p2 * p3 := by
    rw [hpf, Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne]),
      Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne]),
      Finset.prod_insert (by simp [h23.ne]), Finset.prod_singleton]; ring
  have hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) = 4 * (p1 - 1) * (p2 - 1) * (p3 - 1) := by
    rw [hpf, Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne]),
      Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne]),
      Finset.prod_insert (by simp [h23.ne]), Finset.prod_singleton]; ring
  set e0 := b.factorization 5
  set e1 := b.factorization p1
  set e2 := b.factorization p2
  set e3 := b.factorization p3
  have he0_1 : 1 ≤ e0 := (hp0.dvd_iff_one_le_factorization hb0).mp h0d
  have he1_1 : 1 ≤ e1 := (hp1.dvd_iff_one_le_factorization hb0).mp h1d
  have he2_1 : 1 ≤ e2 := (hp2.dvd_iff_one_le_factorization hb0).mp h2d
  have he3_1 : 1 ≤ e3 := (hp3.dvd_iff_one_le_factorization hb0).mp h3d
  have hb_eq : b = 5 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := by
    have hfac := Nat.prod_factorization_pow_eq_self hb0
    have hprod : b.factorization.prod (fun x k => x ^ k) = 5 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne]),
        Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne]),
        Finset.prod_insert (by simp [h23.ne]), Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  have hcop01 : Nat.Coprime (5 ^ e0) (p1 ^ e1) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp1).mpr h01.ne)
  have hcop02 : Nat.Coprime (5 ^ e0) (p2 ^ e2) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp2).mpr (h01.trans h12).ne)
  have hcop03 : Nat.Coprime (5 ^ e0) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp0 hp3).mpr (h01.trans (h12.trans h23)).ne)
  have hcop12 : Nat.Coprime (p1 ^ e1) (p2 ^ e2) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp2).mpr h12.ne)
  have hcop13 : Nat.Coprime (p1 ^ e1) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1 hp3).mpr (h12.trans h23).ne)
  have hcop23 : Nat.Coprime (p2 ^ e2) (p3 ^ e3) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp2 hp3).mpr h23.ne)
  have hcop01_2 : Nat.Coprime (5 ^ (2 * e0)) (p1 ^ (2 * e1)) := by convert hcop01.pow 2 2 using 1 <;> ring
  have hcop012_2 : Nat.Coprime (5 ^ (2 * e0) * p1 ^ (2 * e1)) (p2 ^ (2 * e2)) := by
    have h := (Nat.coprime_mul_iff_left.mpr ⟨hcop02, hcop12⟩).pow 2 2
    convert h using 1 <;> ring
  have hcop0123_2 : Nat.Coprime (5 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2)) (p3 ^ (2 * e3)) := by
    have h := (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨hcop03, hcop13⟩, hcop23⟩).pow 2 2
    convert h using 1 <;> ring
  have hsig_eq : sigma 1 (b ^ 2) =
      sigma 1 (5 ^ (2 * e0)) * sigma 1 (p1 ^ (2 * e1)) *
      sigma 1 (p2 ^ (2 * e2)) * sigma 1 (p3 ^ (2 * e3)) := by
    have hbsq : b ^ 2 = 5 ^ (2 * e0) * p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) := by
      rw [hb_eq]; ring
    rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop0123_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop012_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop01_2]
  have he0_2 : 2 ≤ e0 := by
    by_contra hlt2
    exact hs31 (dvd_sigma_of_factorization_one hb0 hp0 (eq_one_of_le_not_two he0_1 hlt2) ⟨1, by decide⟩)
  have h11 : 11 ∣ b := by
    by_contra hn11
    have h13 : 13 ∣ b := by rcases hor with h7 | h11' | h13; exact absurd h7 hn7; exact absurd h11' hn11; exact h13
    have h13_mem : 13 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hb0⟩
    have hp1_ne11 : p1 ≠ 11 := by rintro rfl; exact hn11 h1d
    have hp1_eq : p1 = 13 := by
      rw [hpf] at h13_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at h13_mem
      rcases h13_mem with h | h | h | h
      · exact absurd h (by decide)
      · exact h.symm
      · exact absurd h12 (fun _ => absurd_13_p2 h1_11 hp1_ne11 h12 h1o h)
      · exact absurd h23 (fun _ => absurd_13_p3 h1_11 h12 h23 h2o h)
    subst hp1_eq
    have h2_17 : 17 ≤ p2 := by
      by_contra hlt
      have heq15 : p2 = 15 := by omega
      rw [heq15] at hp2; norm_num at hp2
    have hp2_eq : p2 = 17 := by
      by_contra hne17
      have h2_19 : 19 ≤ p2 := odd_ge_of_ge_ne h2_17 hne17 (by decide) h2o
      have h3_23 : 23 ≤ p3 := by
        by_contra hlt
        have heq21 : p3 = 21 := by omega
        rw [heq21] at hp3; norm_num at hp3
      have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
      have hr1 := ratio_step (by decide : 1 ≤ 5) hp0.one_lt.le (by decide) hr0
      have hr2 := ratio_step (by decide : 1 ≤ 13) hp1.one_lt.le (by decide) hr1
      have hr3 := ratio_step (by decide : 1 ≤ 19) hp2.one_lt.le h2_19 hr2
      have hr4 := ratio_step (by decide : 1 ≤ 23) hp3.one_lt.le h3_23 hr3
      have hrat : (4 * 12 * 18 * 22) * (∏ p ∈ b.primeFactors, p) ≤
          (5 * 13 * 19 * 23) * (∏ p ∈ b.primeFactors, (p - 1)) := by
        rw [hP_eq, hQ_eq]; linarith only [hr4]
      exact elim_ratio hP_pos hrat hup (by norm_num)
    subst hp2_eq
    have h3_19 : 19 ≤ p3 := odd_ge_of_gt h23 (by decide) h3o
    have hp3_cases : p3 = 19 ∨ p3 = 23 := by
      by_contra hneither
      have h3_29 : 29 ≤ p3 := by
        by_contra hlt
        have heq : p3 = 21 ∨ p3 = 25 ∨ p3 = 27 := by omega
        rcases heq with rfl | rfl | rfl <;> norm_num at hp3
      have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
      have hr1 := ratio_step (by decide : 1 ≤ 5) hp0.one_lt.le (by decide) hr0
      have hr2 := ratio_step (by decide : 1 ≤ 13) hp1.one_lt.le (by decide) hr1
      have hr3 := ratio_step (by decide : 1 ≤ 17) hp2.one_lt.le (by decide) hr2
      have hr4 := ratio_step (by decide : 1 ≤ 29) hp3.one_lt.le h3_29 hr3
      have hrat : (4 * 12 * 16 * 28) * (∏ p ∈ b.primeFactors, p) ≤
          (5 * 13 * 17 * 29) * (∏ p ∈ b.primeFactors, (p - 1)) := by
        rw [hP_eq, hQ_eq]; linarith only [hr4]
      exact elim_ratio hP_pos hrat hup (by norm_num)
    have he1_2 : 2 ≤ e1 := by
      by_contra hlt; exact hs3 (dvd_sigma_of_factorization_one hb0 hp1 (eq_one_of_le_not_two he1_1 hlt) ⟨61, by decide⟩)
    have he2_2 : 2 ≤ e2 := by
      by_contra hlt; exact hs307 (dvd_sigma_of_factorization_one hb0 hp2 (eq_one_of_le_not_two he2_1 hlt) ⟨1, by decide⟩)
    rcases hp3_cases with rfl | rfl
    · have he3_2 : 2 ≤ e3 := by
        by_contra hlt; exact hs3 (dvd_sigma_of_factorization_one hb0 hp3 (eq_one_of_le_not_two he3_1 hlt) ⟨127, by decide⟩)
      exact elim_4pow_lower hb0 hb_eq hsig_eq heq
        (prime_pow_sigma_lower4 hp0 he0_2) (prime_pow_sigma_lower4 hp1 he1_2)
        (prime_pow_sigma_lower4 hp2 he2_2) (prime_pow_sigma_lower4 hp3 he3_2)
        (by decide) (by norm_num)
    · have he3_2 : 2 ≤ e3 := by
        by_contra hlt; exact hs7 (dvd_sigma_of_factorization_one hb0 hp3 (eq_one_of_le_not_two he3_1 hlt) ⟨79, by decide⟩)
      exact elim_4pow_lower hb0 hb_eq hsig_eq heq
        (prime_pow_sigma_lower4 hp0 he0_2) (prime_pow_sigma_lower4 hp1 he1_2)
        (prime_pow_sigma_lower4 hp2 he2_2) (prime_pow_sigma_lower4 hp3 he3_2)
        (by decide) (by norm_num)
  have h11_mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hb0⟩
  have hp1_eq : p1 = 11 := by
    rw [hpf] at h11_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h11_mem
    rcases h11_mem with h | h | h | h
    · exact absurd h (by decide)
    · exact h.symm
    · have heq9 : p1 = 9 := by omega
      rw [heq9] at hp1; norm_num at hp1
    · have heq9 : p1 = 9 := by omega
      rw [heq9] at hp1; norm_num at hp1
  subst hp1_eq
  have he1_2 : 2 ≤ e1 := by
    by_contra hlt; exact hs7 (dvd_sigma_of_factorization_one hb0 hp1 (eq_one_of_le_not_two he1_1 hlt) ⟨19, by decide⟩)
  have h13 : 13 ∣ b := by
    by_contra hn13
    have hp2_ne13 : p2 ≠ 13 := by rintro rfl; exact hn13 h2d
    have h2_17 : 17 ≤ p2 := by
      by_contra hlt
      have heq15 : p2 = 15 := by omega
      rw [heq15] at hp2; norm_num at hp2
    have hp2_cases : p2 = 17 ∨ p2 = 19 := by
      by_contra hneither
      have h2_23 : 23 ≤ p2 := by
        by_contra hlt
        have heq21 : p2 = 21 := by omega
        rw [heq21] at hp2; norm_num at hp2
      have h3_29 : 29 ≤ p3 := by
        by_contra hlt
        have heq : p3 = 25 ∨ p3 = 27 := by omega
        rcases heq with rfl | rfl <;> norm_num at hp3
      have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
      have hr1 := ratio_step (by decide : 1 ≤ 5) hp0.one_lt.le (by decide) hr0
      have hr2 := ratio_step (by decide : 1 ≤ 11) hp1.one_lt.le (by decide) hr1
      have hr3 := ratio_step (by decide : 1 ≤ 23) hp2.one_lt.le h2_23 hr2
      have hr4 := ratio_step (by decide : 1 ≤ 29) hp3.one_lt.le h3_29 hr3
      have hrat : (4 * 10 * 22 * 28) * (∏ p ∈ b.primeFactors, p) ≤
          (5 * 11 * 23 * 29) * (∏ p ∈ b.primeFactors, (p - 1)) := by
        rw [hP_eq, hQ_eq]; linarith only [hr4]
      exact elim_ratio hP_pos hrat hup (by norm_num)
    rcases hp2_cases with rfl | rfl
    · have he2_2 : 2 ≤ e2 := by
        by_contra hlt; exact hs307 (dvd_sigma_of_factorization_one hb0 hp2 (eq_one_of_le_not_two he2_1 hlt) ⟨1, by decide⟩)
      have h3_19 : 19 ≤ p3 := odd_ge_of_gt h23 (by decide) h3o
      have hp3_cases : p3 = 19 ∨ p3 = 23 ∨ p3 = 29 ∨ p3 = 31 ∨ p3 = 37 := by
        by_contra hnone
        have h3_41 : 41 ≤ p3 := by
          by_contra hlt
          have hopt : p3 = 19 ∨ p3 = 23 ∨ p3 = 29 ∨ p3 = 31 ∨ p3 = 37 ∨
              (p3 = 21 ∨ p3 = 25 ∨ p3 = 27 ∨ p3 = 33 ∨ p3 = 35 ∨ p3 = 39) := by omega
          rcases hopt with rfl | rfl | rfl | rfl | rfl | hc
          · exact hnone (Or.inl rfl)
          · exact hnone (Or.inr (Or.inl rfl))
          · exact hnone (Or.inr (Or.inr (Or.inl rfl)))
          · exact hnone (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact hnone (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp3
        have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
        have hr1 := ratio_step (by decide : 1 ≤ 5) hp0.one_lt.le (by decide) hr0
        have hr2 := ratio_step (by decide : 1 ≤ 11) hp1.one_lt.le (by decide) hr1
        have hr3 := ratio_step (by decide : 1 ≤ 17) hp2.one_lt.le (by decide) hr2
        have hr4 := ratio_step (by decide : 1 ≤ 41) hp3.one_lt.le h3_41 hr3
        have hrat : (4 * 10 * 16 * 40) * (∏ p ∈ b.primeFactors, p) ≤
            (5 * 11 * 17 * 41) * (∏ p ∈ b.primeFactors, (p - 1)) := by
          rw [hP_eq, hQ_eq]; linarith only [hr4]
        exact elim_ratio hP_pos hrat hup (by norm_num)
      rcases hp3_cases with rfl | rfl | rfl | rfl | rfl
      · have he3_2 : 2 ≤ e3 := by
          by_contra hlt; exact hs3 (dvd_sigma_of_factorization_one hb0 hp3 (eq_one_of_le_not_two he3_1 hlt) ⟨127, by decide⟩)
        exact elim_4pow_lower hb0 hb_eq hsig_eq heq (prime_pow_sigma_lower4 hp0 he0_2)
          (prime_pow_sigma_lower4 hp1 he1_2) (prime_pow_sigma_lower4 hp2 he2_2)
          (prime_pow_sigma_lower4 hp3 he3_2) (by decide) (by norm_num)
      · have he3_2 : 2 ≤ e3 := by
          by_contra hlt; exact hs7 (dvd_sigma_of_factorization_one hb0 hp3 (eq_one_of_le_not_two he3_1 hlt) ⟨79, by decide⟩)
        exact elim_4pow_lower hb0 hb_eq hsig_eq heq (prime_pow_sigma_lower4 hp0 he0_2)
          (prime_pow_sigma_lower4 hp1 he1_2) (prime_pow_sigma_lower4 hp2 he2_2)
          (prime_pow_sigma_lower4 hp3 he3_2) (by decide) (by norm_num)
      · have he3_2 : 2 ≤ e3 := by
          by_contra hlt; exact hs67 (dvd_sigma_of_factorization_one hb0 hp3 (eq_one_of_le_not_two he3_1 hlt) ⟨13, by decide⟩)
        exact elim_4pow_lower hb0 hb_eq hsig_eq heq (prime_pow_sigma_lower4 hp0 he0_2)
          (prime_pow_sigma_lower4 hp1 he1_2) (prime_pow_sigma_lower4 hp2 he2_2)
          (prime_pow_sigma_lower4 hp3 he3_2) (by decide) (by norm_num)
      · have he3_2 : 2 ≤ e3 := by
          by_contra hlt; exact hs3 (dvd_sigma_of_factorization_one hb0 hp3 (eq_one_of_le_not_two he3_1 hlt) ⟨331, by decide⟩)
        exact elim_4pow_lower hb0 hb_eq hsig_eq heq (prime_pow_sigma_lower4 hp0 he0_2)
          (prime_pow_sigma_lower4 hp1 he1_2) (prime_pow_sigma_lower4 hp2 he2_2)
          (prime_pow_sigma_lower4 hp3 he3_2) (by decide) (by norm_num)
      · have he3_2 : 2 ≤ e3 := by
          by_contra hlt; exact hs3 (dvd_sigma_of_factorization_one hb0 hp3 (eq_one_of_le_not_two he3_1 hlt) ⟨469, by decide⟩)
        exact elim_4pow_lower hb0 hb_eq hsig_eq heq (prime_pow_sigma_lower4 hp0 he0_2)
          (prime_pow_sigma_lower4 hp1 he1_2) (prime_pow_sigma_lower4 hp2 he2_2)
          (prime_pow_sigma_lower4 hp3 he3_2) (by decide) (by norm_num)
    · have he2_2 : 2 ≤ e2 := by
        by_contra hlt; exact hs3 (dvd_sigma_of_factorization_one hb0 hp2 (eq_one_of_le_not_two he2_1 hlt) ⟨127, by decide⟩)
      have h3_23 : 23 ≤ p3 := by
        by_contra hlt
        have heq21 : p3 = 21 := by omega
        rw [heq21] at hp3; norm_num at hp3
      have hp3_cases : p3 = 23 ∨ p3 = 29 := by
        by_contra hneither
        have h3_31 : 31 ≤ p3 := by
          by_contra hlt
          have heq : p3 = 25 ∨ p3 = 27 := by omega
          rcases heq with rfl | rfl <;> norm_num at hp3
        have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
        have hr1 := ratio_step (by decide : 1 ≤ 5) hp0.one_lt.le (by decide) hr0
        have hr2 := ratio_step (by decide : 1 ≤ 11) hp1.one_lt.le (by decide) hr1
        have hr3 := ratio_step (by decide : 1 ≤ 19) hp2.one_lt.le (by decide) hr2
        have hr4 := ratio_step (by decide : 1 ≤ 31) hp3.one_lt.le h3_31 hr3
        have hrat : (4 * 10 * 18 * 30) * (∏ p ∈ b.primeFactors, p) ≤
            (5 * 11 * 19 * 31) * (∏ p ∈ b.primeFactors, (p - 1)) := by
          rw [hP_eq, hQ_eq]; linarith only [hr4]
        exact elim_ratio hP_pos hrat hup (by norm_num)
      rcases hp3_cases with rfl | rfl
      · have he3_2 : 2 ≤ e3 := by
          by_contra hlt; exact hs7 (dvd_sigma_of_factorization_one hb0 hp3 (eq_one_of_le_not_two he3_1 hlt) ⟨79, by decide⟩)
        exact elim_4pow_lower hb0 hb_eq hsig_eq heq (prime_pow_sigma_lower4 hp0 he0_2)
          (prime_pow_sigma_lower4 hp1 he1_2) (prime_pow_sigma_lower4 hp2 he2_2)
          (prime_pow_sigma_lower4 hp3 he3_2) (by decide) (by norm_num)
      · have he3_2 : 2 ≤ e3 := by
          by_contra hlt; exact hs67 (dvd_sigma_of_factorization_one hb0 hp3 (eq_one_of_le_not_two he3_1 hlt) ⟨13, by decide⟩)
        exact elim_4pow_lower hb0 hb_eq hsig_eq heq (prime_pow_sigma_lower4 hp0 he0_2)
          (prime_pow_sigma_lower4 hp1 he1_2) (prime_pow_sigma_lower4 hp2 he2_2)
          (prime_pow_sigma_lower4 hp3 he3_2) (by decide) (by norm_num)
  have h13_mem : 13 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hb0⟩
  have hp2_eq : p2 = 13 := by
    rw [hpf] at h13_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h13_mem
    rcases h13_mem with h | h | h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact h.symm
    · exact False.elim (absurd_odd_between h12 (h ▸ h23) (by decide) h2o (by decide))
  subst hp2_eq
  have he2_2 : 2 ≤ e2 := by
    by_contra hlt; exact hs3 (dvd_sigma_of_factorization_one hb0 hp2 (eq_one_of_le_not_two he2_1 hlt) ⟨61, by decide⟩)
  have h11_not_sig : ¬ 11 ∣ sigma 1 (b ^ 2) := not_dvd_sigma_of_dvd_b hb0 (by decide) h11 heq
  have he0_3 : 3 ≤ e0 := by
    by_contra hlt
    have he0_eq2 : e0 = 2 := by omega
    exact h11_not_sig (factor_five_two_dvd_sigma hb0 he0_eq2)
  have hp3_ge17 : 17 ≤ p3 := by
    by_contra hlt
    have heq15 : p3 = 15 := by omega
    rw [heq15] at hp3; norm_num at hp3
  have hp3_le139 : p3 ≤ 139 := by
    by_contra hlt
    have h3_149 : 149 ≤ p3 := by
      by_contra hlt149
      have heq : p3 = 141 ∨ p3 = 143 ∨ p3 = 145 ∨ p3 = 147 := by omega
      rcases heq with rfl | rfl | rfl | rfl <;> norm_num at hp3
    have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
    have hr1 := ratio_step (by decide : 1 ≤ 5) hp0.one_lt.le (by decide) hr0
    have hr2 := ratio_step (by decide : 1 ≤ 11) hp1.one_lt.le (by decide) hr1
    have hr3 := ratio_step (by decide : 1 ≤ 13) hp2.one_lt.le (by decide) hr2
    have hr4 := ratio_step (by decide : 1 ≤ 149) hp3.one_lt.le h3_149 hr3
    have hrat : (4 * 10 * 12 * 148) * (∏ p ∈ b.primeFactors, p) ≤
        (5 * 11 * 13 * 149) * (∏ p ∈ b.primeFactors, (p - 1)) := by
      rw [hP_eq, hQ_eq]; linarith only [hr4]
    exact elim_ratio hP_pos hrat hup (by norm_num)
  have hl3_139 : (139 ^ 2 + 139 + 1) * p3 ^ (2 * e3) ≤ 139 ^ 2 * sigma 1 (p3 ^ (2 * e3)) := by
    have hmono : (139 ^ 2 + 139 + 1) * p3 ^ 2 ≤ 139 ^ 2 * (p3 ^ 2 + p3 + 1) := by
      have hA : 139 * p3 ^ 2 ≤ 139 ^ 2 * p3 := by
        calc 139 * p3 ^ 2 = (139 * p3) * p3 := by ring
          _ ≤ (139 * p3) * 139 := Nat.mul_le_mul_left _ hp3_le139
          _ = 139 ^ 2 * p3 := by ring
      have hB : p3 ^ 2 ≤ 139 ^ 2 := Nat.pow_le_pow_left hp3_le139 2
      linarith only [hA, hB]
    have hmul : (139 ^ 2 + 139 + 1) * p3 ^ (2 * e3) * p3 ^ 2 ≤
        (139 ^ 2 * sigma 1 (p3 ^ (2 * e3))) * p3 ^ 2 := by
      calc (139 ^ 2 + 139 + 1) * p3 ^ (2 * e3) * p3 ^ 2
          = ((139 ^ 2 + 139 + 1) * p3 ^ 2) * p3 ^ (2 * e3) := by ring
        _ ≤ (139 ^ 2 * (p3 ^ 2 + p3 + 1)) * p3 ^ (2 * e3) := Nat.mul_le_mul_right _ hmono
        _ = 139 ^ 2 * ((p3 ^ 2 + p3 + 1) * p3 ^ (2 * e3)) := by ring
        _ ≤ 139 ^ 2 * (p3 ^ 2 * sigma 1 (p3 ^ (2 * e3))) :=
            Nat.mul_le_mul_left _ (prime_pow_sigma_lower2 hp3 he3_1)
        _ = (139 ^ 2 * sigma 1 (p3 ^ (2 * e3))) * p3 ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp3.pos 2)
  exact elim_4pow_lower hb0 hb_eq hsig_eq heq
    (prime_pow_5_sigma_lower6 he0_3) (prime_pow_sigma_lower4 hp1 he1_2)
    (prime_pow_sigma_lower4 hp2 he2_2) hl3_139 (by decide) (by norm_num)

private lemma no11_small_prime_bound {b : ℕ} (hb0 : b ≠ 0) (hodd : Odd b) (hb3 : ¬ 3 ∣ b)
    (hb5 : 5 ∣ b) (hb7 : 7 ∣ b) (hn11 : ¬ 11 ∣ b) (hc4 : b.primeFactors.card = 4)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 13 ≤ p ∧ p ≤ 67 := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_of_dvd hb_pos hb5)
  have hup := upper_prod_ratio hb_gt1 heq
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
      · exact absurd hdx (fun h2 => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2))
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
  obtain ⟨hp0, h0_5, h0o, _⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, _⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, h2d⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3o, _⟩ := hmem p3 (by simp)
  have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have hpf : b.primeFactors = {p0, p1, p2, p3} := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]; change L.toFinset = _; rw [hL]; ext x; simp
  have h5_mem : 5 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb5, hb0⟩
  have hp0_eq : p0 = 5 := by
    rw [hpf] at h5_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_mem
    rcases h5_mem with rfl | rfl | rfl | rfl
    · rfl
    · exfalso; linarith only [h01, h0_5]
    · exfalso; linarith only [h01, h12, h0_5]
    · exfalso; linarith only [h01, h12, h23, h0_5]
  subst hp0_eq
  have h7_mem : 7 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb7, hb0⟩
  have hp1_eq : p1 = 7 := by
    rw [hpf] at h7_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h7_mem
    rcases h7_mem with h | h | h | h
    · exact absurd h (by decide)
    · exact h.symm
    · exact False.elim (absurd_odd_between h01 (h ▸ h12) (by decide) h1o (by decide))
    · exact False.elim (absurd_odd_between h01 (lt_trans h12 (h ▸ h23)) (by decide) h1o (by decide))
  subst hp1_eq
  have hp2_ne11 : p2 ≠ 11 := by rintro rfl; exact hn11 h2d
  have h2_13 : 13 ≤ p2 := by
    by_contra hlt13
    have heq9 : p2 = 9 := by omega
    rw [heq9] at hp2; norm_num at hp2
  by_cases hp2_67 : p2 ≤ 67
  · exact ⟨p2, hp2, h2d, h2_13, hp2_67⟩
  have h2_71 : 71 ≤ p2 := by
    by_contra hlt71
    have heq69 : p2 = 69 := by omega
    rw [heq69] at hp2; norm_num at hp2
  have h3_73 : 73 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_71 h23) (by decide) h3o
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ b.primeFactors, p) = 5 * 7 * p2 * p3 := by
    rw [hpf, Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne]),
      Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne]),
      Finset.prod_insert (by simp [h23.ne]), Finset.prod_singleton]; ring
  have hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) = 4 * 6 * (p2 - 1) * (p3 - 1) := by
    rw [hpf, Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne]),
      Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne]),
      Finset.prod_insert (by simp [h23.ne]), Finset.prod_singleton]; ring
  have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
  have hr1 := ratio_step (by decide : 1 ≤ 5) hp0.one_lt.le (by decide) hr0
  have hr2 := ratio_step (by decide : 1 ≤ 7) hp1.one_lt.le (by decide) hr1
  have hr3 := ratio_step (by decide : 1 ≤ 71) hp2.one_lt.le h2_71 hr2
  have hr4 := ratio_step (by decide : 1 ≤ 73) hp3.one_lt.le h3_73 hr3
  have hrat : (4 * 6 * 70 * 72) * (∏ p ∈ b.primeFactors, p) ≤
      (5 * 7 * 71 * 73) * (∏ p ∈ b.primeFactors, (p - 1)) := by
    rw [hP_eq, hQ_eq]; linarith only [hr4]
  exact False.elim (elim_ratio hP_pos hrat hup (by norm_num))

/-- Four-prime-factor cofactors with `25 ∣ b`, `49 ∣ b`, `11 ∣ b`, and `¬ 3 ∣ b`. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → 25 ∣ b → 49 ∣ b → 11 ∣ b → b.primeFactors.card = 4 →
    4 ∣ sigma 1 (b ^ 2) - b ^ 2 → 3 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 31 ∣ sigma 1 (b ^ 2) →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

/-- Four-prime-factor cofactors with `25 ∣ b`, `49 ∣ b`, `¬ 11 ∣ b`, and a prime factor
in `[13, 67]`. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → 25 ∣ b → 49 ∣ b → ¬ 11 ∣ b → b.primeFactors.card = 4 →
    (∃ p : ℕ, p.Prime ∧ p ∣ b ∧ 13 ≤ p ∧ p ≤ 67) →
    4 ∣ sigma 1 (b ^ 2) - b ^ 2 → 3 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 31 ∣ sigma 1 (b ^ 2) →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 b hodd h3 h5 hc4 hor h4 h3dvd heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 := by
    have hge := self_le_sigma_one (pow_ne_zero 2 hb0)
    have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb_pos
    omega
  have hs3 := not_dvd_sigma_mod 3 2 hb0 (by decide) (by decide) h2sig (by decide)
  have hs5 := not_dvd_sigma_mod 5 3 hb0 (by decide) (by decide) h2sig (by decide)
  have hs7 := not_dvd_sigma_mod 7 3 hb0 (by decide) (by decide) h2sig (by decide)
  have hs31 := not_dvd_sigma_mod 31 5 hb0 (by decide) (by decide) h2sig (by decide)
  have hs67 := not_dvd_sigma_mod 67 7 hb0 (by decide) (by decide) h2sig (by decide)
  have hs307 := not_dvd_sigma_mod 307 9 hb0 (by decide) (by decide) h2sig (by decide)
  have h7 : 7 ∣ b := by
    by_contra hn7
    exact elim_no7_card4 hb0 hodd h3 h5 hc4 hor hn7 hs3 hs7 hs31 hs67 hs307 h2sig
  have hp5 : Nat.Prime 5 := by decide
  have he5_1 : 1 ≤ b.factorization 5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5
  have he5_2 : 2 ≤ b.factorization 5 := by
    by_contra hlt
    exact hs31 (dvd_sigma_of_factorization_one hb0 hp5 (by omega) ⟨1, by decide⟩)
  have h25 : 25 ∣ b := dvd_trans (Nat.pow_dvd_pow 5 he5_2) (Nat.ordProj_dvd b 5)
  have hp7 : Nat.Prime 7 := by decide
  have he7_1 : 1 ≤ b.factorization 7 := (hp7.dvd_iff_one_le_factorization hb0).mp h7
  have he7_2 : 2 ≤ b.factorization 7 := by
    by_contra hlt
    exact hs3 (dvd_sigma_of_factorization_one hb0 hp7 (by omega) ⟨19, by decide⟩)
  have h49 : 49 ∣ b := dvd_trans (Nat.pow_dvd_pow 7 he7_2) (Nat.ordProj_dvd b 7)
  by_cases h11 : 11 ∣ b
  · exact h1 b hodd h3 h25 h49 h11 hc4 h4 h3dvd hs3 hs5 hs7 hs31 heq
  · have hbound := no11_small_prime_bound hb0 hodd h3 h5 h7 h11 hc4 h2sig
    exact h2 b hodd h3 h25 h49 h11 hc4 hbound h4 h3dvd hs3 hs5 hs7 hs31 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
