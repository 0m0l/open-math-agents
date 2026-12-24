import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Complete elimination of 3-prime-factor cofactors (`5 ∣ b`, `¬ 3 ∣ b`) and small-prime bounds for `card = 4`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1.H1`:
For odd `b` with `¬ 3 ∣ b`, `5 ∣ b`, `3 ≤ b.primeFactors.card`, and `b ^ 2 - 1 = 2 * (σ(b ^ 2) - b ^ 2)`:
1. Proves `4 ∣ σ(b ^ 2) - b ^ 2` (from `8 ∣ b ^ 2 - 1`) and `3 ∣ σ(b ^ 2) - b ^ 2` (from `3 ∣ b ^ 2 - 1`).
2. Completely eliminates `b.primeFactors.card = 3`:
   - If `7 ∤ b`, then the other two primes are `≥ 11` and `≥ 13`, giving `3 * 4 * 10 * 12 = 1440 > 1430 = 2 * 5 * 11 * 13`, impossible.
   - Hence `7 ∣ b`, leaving the third prime `r ≥ 11`.
   - If `37 ≤ r`, then `3 * 4 * 6 * 36 = 2592 > 2590 = 2 * 5 * 7 * 37`, impossible.
   - For `r ∈ {11, 13, 17, 19, 23}`, the 3-term lower bound at each prime already gives `2 * σ(b ^ 2) > 3 * b ^ 2`.
   - For `r ∈ {29, 31}`, `e := b.factorization 5 ≥ 2` violates the lower bound (`781/625 * 57/49 * (r^2+r+1)/r^2 > 3/2`), while `e = 1` violates the upper bound (`31/25 * 7/6 * r/(r-1) < 3/2` with `b ≥ 1015`).
3. For `b.primeFactors.card = 4`, rules out all remaining primes `≥ 17` (`3 * 4 * 16 * 18 * 22 = 38016 > 37145 = 2 * 5 * 17 * 19 * 23`), forcing `7 ∣ b ∨ 11 ∣ b ∨ 13 ∣ b`.
4. Splits `4 ≤ b.primeFactors.card` into:
   - `H1`: `b.primeFactors.card = 4` (with `7 ∣ b ∨ 11 ∣ b ∨ 13 ∣ b`, `4 ∣ σ(b^2) - b^2`, `3 ∣ σ(b^2) - b^2`);
   - `H2`: `5 ≤ b.primeFactors.card` (with `4 ∣ σ(b^2) - b^2`, `3 ∣ σ(b^2) - b^2`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma prime_pow_sigma_lt {p e : ℕ} (hp : p.Prime) :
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

private lemma prime_pow_sigma_lower {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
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

private lemma prime_pow_5_sigma_lower4 {e : ℕ} (he : 2 ≤ e) :
    781 * 5 ^ (2 * e) ≤ 625 * sigma 1 (5 ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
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
  have hsum : 5 ^ (2 * e - 4) + 5 ^ (2 * e - 3) + 5 ^ (2 * e - 2) +
      5 ^ (2 * e - 1) + 5 ^ (2 * e) ≤ ∑ i ∈ Finset.range (2 * e + 1), 5 ^ i := by
    calc _ = ∑ i ∈ ({2 * e - 4, 2 * e - 3, 2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ), 5 ^ i := by
            rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
              Finset.sum_insert h4, Finset.sum_singleton]; ring
      _ ≤ ∑ i ∈ Finset.range (2 * e + 1), 5 ^ i := Finset.sum_le_sum_of_subset hsub
  have hmul := Nat.mul_le_mul_left (5 ^ 4) hsum
  have hp4 : 5 ^ 4 * 5 ^ (2 * e - 4) = 5 ^ (2 * e) := by
    rw [← pow_add, show 4 + (2 * e - 4) = 2 * e by omega]
  have hp3 : 5 ^ 4 * 5 ^ (2 * e - 3) = 5 * 5 ^ (2 * e) := by
    rw [← pow_add, ← pow_succ', show 4 + (2 * e - 3) = 2 * e + 1 by omega]
  have hp2 : 5 ^ 4 * 5 ^ (2 * e - 2) = 5 ^ 2 * 5 ^ (2 * e) := by
    rw [← pow_add, ← pow_add, show 4 + (2 * e - 2) = 2 + 2 * e by omega]
  have hp1 : 5 ^ 4 * 5 ^ (2 * e - 1) = 5 ^ 3 * 5 ^ (2 * e) := by
    rw [← pow_add, ← pow_add, show 4 + (2 * e - 1) = 3 + 2 * e by omega]
  calc 781 * 5 ^ (2 * e)
      = (5 ^ 4 + 5 ^ 3 + 5 ^ 2 + 5 + 1) * 5 ^ (2 * e) := by norm_num
    _ = 5 ^ 4 * (5 ^ (2 * e - 4) + 5 ^ (2 * e - 3) + 5 ^ (2 * e - 2) +
          5 ^ (2 * e - 1) + 5 ^ (2 * e)) := by
        rw [mul_add, mul_add, mul_add, mul_add, hp4, hp3, hp2, hp1]; ring
    _ = 625 * (5 ^ (2 * e - 4) + 5 ^ (2 * e - 3) + 5 ^ (2 * e - 2) +
          5 ^ (2 * e - 1) + 5 ^ (2 * e)) := by norm_num
    _ ≤ 625 * ∑ i ∈ Finset.range (2 * e + 1), 5 ^ i := by
        have h625 : (625 : ℕ) = 5 ^ 4 := by norm_num
        rw [h625]; exact hmul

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
      intro e; rw [e, mul_zero] at hn_eq; exact hn0 hn_eq
    have hpf_eq : n.primeFactors = insert p m.primeFactors := by
      have hp_pf : (p ^ a).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
      conv_lhs => rw [hn_eq]
      rw [Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hm0, hp_pf, Finset.singleton_union]
    have hlt_m : m < n := by
      rw [hn_eq]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) (one_lt_pow₀ hp.one_lt (by omega))
    have hp_not_m : p ∉ m.primeFactors := by
      intro hmem
      exact hpnd_m (Nat.dvd_of_mem_primeFactors hmem)
    have hp_lt := prime_pow_sigma_lt (e := a) hp
    by_cases hm1 : m = 1
    · have hpf_sing : n.primeFactors = {p} := by rw [hpf_eq, hm1]; simp
      have hn_pa : n = p ^ a := by rw [hn_eq, hm1, mul_one]
      rw [hpf_sing, Finset.prod_singleton, Finset.prod_singleton, hn_pa, ← pow_mul, mul_comm a 2]
      exact hp_lt
    · have hm_gt1 : 1 < m := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hm0) (fun h => hm1 h.symm)
      have ih := prod_primeFactors_sigma_lt m hm_gt1
      have hcop : Nat.Coprime (p ^ (2 * a)) (m ^ 2) :=
        Nat.Coprime.pow (2 * a) 2 (hp.coprime_iff_not_dvd.mpr hpnd_m)
      have hnsq : n ^ 2 = p ^ (2 * a) * m ^ 2 := by rw [hn_eq]; ring
      have hsig : sigma 1 (n ^ 2) = sigma 1 (p ^ (2 * a)) * sigma 1 (m ^ 2) := by
        rw [hnsq, isMultiplicative_sigma.map_mul_of_coprime hcop]
      rw [hpf_eq, Finset.prod_insert hp_not_m, Finset.prod_insert hp_not_m, hsig, hnsq]
      have hprod_pos : 0 < (∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2) := by
        refine Nat.mul_pos (Finset.prod_pos ?_) ?_
        · intro q hq
          exact Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hq).one_lt
        · exact lt_of_lt_of_le (pow_pos (Nat.pos_of_ne_zero hm0) 2)
            (self_le_sigma_one (pow_ne_zero 2 hm0))
      calc ((p - 1) * ∏ q ∈ m.primeFactors, (q - 1)) * (sigma 1 (p ^ (2 * a)) * sigma 1 (m ^ 2))
          = ((p - 1) * sigma 1 (p ^ (2 * a))) * ((∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2)) := by
            ring
        _ < (p * p ^ (2 * a)) * ((∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2)) :=
            Nat.mul_lt_mul_of_pos_right hp_lt hprod_pos
        _ ≤ (p * p ^ (2 * a)) * ((∏ q ∈ m.primeFactors, q) * m ^ 2) :=
            Nat.mul_le_mul_left _ ih.le
        _ = (p * ∏ q ∈ m.primeFactors, q) * (p ^ (2 * a) * m ^ 2) := by ring
termination_by n => n
decreasing_by exact hlt_m

private lemma prod_primeFactors_dvd : ∀ n : ℕ, n ≠ 0 →
    (∏ p ∈ n.primeFactors, p) ∣ n
  | 0, hn => absurd rfl hn
  | 1, _ => by simp
  | n + 2, _ => by
    let p := (n + 2).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ n + 2 := Nat.minFac_dvd (n + 2)
    have hne : n + 2 ≠ 0 := by omega
    let a := (n + 2).factorization p
    have ha1 : 1 ≤ a := (hp.dvd_iff_one_le_factorization hne).mp hpd
    let m := (n + 2) / p ^ a
    have hdvd_pa : p ^ a ∣ n + 2 := Nat.ordProj_dvd (n + 2) p
    have hn_eq : n + 2 = p ^ a * m := (Nat.mul_div_cancel' hdvd_pa).symm
    have hpnd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hne
    have hm0 : m ≠ 0 := by intro e; rw [e, mul_zero] at hn_eq; exact hne hn_eq
    have hlt_m : m < n + 2 := by
      rw [hn_eq]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) (one_lt_pow₀ hp.one_lt (by omega))
    have hpf_eq : (n + 2).primeFactors = insert p m.primeFactors := by
      have hp_pf : (p ^ a).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
      conv_lhs => rw [hn_eq]
      rw [Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hm0, hp_pf, Finset.singleton_union]
    have hp_not_m : p ∉ m.primeFactors := by
      intro hmem; exact hpnd_m (Nat.dvd_of_mem_primeFactors hmem)
    rw [hpf_eq, Finset.prod_insert hp_not_m, hn_eq]
    exact mul_dvd_mul (dvd_pow_self p (by omega)) (prod_primeFactors_dvd m hm0)
termination_by n => n
decreasing_by exact hlt_m

private lemma upper_ratio_contra {b P Q : ℕ} (hb : 1 < b)
    (h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hsig_lt : P * sigma 1 (b ^ 2) < Q * b ^ 2)
    (hPm : P < b ^ 2)
    (hPQ : 2 * Q < 3 * P) : False := by
  have h1 : P * (3 * b ^ 2 - 1) < 2 * Q * b ^ 2 := by
    calc P * (3 * b ^ 2 - 1)
        = P * (2 * sigma 1 (b ^ 2)) := by rw [h2sig]
      _ = 2 * (P * sigma 1 (b ^ 2)) := by ring
      _ < 2 * (Q * b ^ 2) := Nat.mul_lt_mul_of_pos_left hsig_lt (by decide)
      _ = 2 * Q * b ^ 2 := by ring
  have hb2 : 1 ≤ 3 * b ^ 2 := by nlinarith only [hb]
  zify [hb2] at h1
  nlinarith only [h1, hPm, hPQ]

private lemma ratio_step {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a - 1) * b ≤ a * (b - 1) := by
  zify [ha, show 1 ≤ b by omega]
  nlinarith only [hab]

/-- Case `b.primeFactors.card = 4`: forces a second prime factor in `{7, 11, 13}`, with `4 ∣ σ(b^2) - b^2` and `3 ∣ σ(b^2) - b^2`. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → 5 ∣ b → b.primeFactors.card = 4 →
    (7 ∣ b ∨ 11 ∣ b ∨ 13 ∣ b) →
    4 ∣ sigma 1 (b ^ 2) - b ^ 2 → 3 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

/-- Case `5 ≤ b.primeFactors.card`, with `4 ∣ σ(b^2) - b^2` and `3 ∣ σ(b^2) - b^2`. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → 5 ∣ b → 5 ≤ b.primeFactors.card →
    4 ∣ sigma 1 (b ^ 2) - b ^ 2 → 3 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 b hodd h3 h5 hcard heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb2_ge1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb_pos
  have hsig_ge : b ^ 2 ≤ sigma 1 (b ^ 2) := self_le_sigma_one (pow_ne_zero 2 hb0)
  have h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 := by omega
  have h4 : 4 ∣ sigma 1 (b ^ 2) - b ^ 2 := by
    obtain ⟨k, hk⟩ := hodd
    have hk2 : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (2 * t + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
    obtain ⟨t, ht⟩ := hk2
    have hm2 : b ^ 2 = 4 * (2 * t) + 1 := by
      calc b ^ 2 = (2 * k + 1) ^ 2 := by rw [hk]
        _ = 4 * (k * (k + 1)) + 1 := by ring
        _ = 4 * (2 * t) + 1 := by rw [ht]
    have h8 : b ^ 2 - 1 = 8 * t := by omega
    exact ⟨t, by omega⟩
  have h3dvd : 3 ∣ sigma 1 (b ^ 2) - b ^ 2 := by
    have hbmod : b % 3 = 1 ∨ b % 3 = 2 := by omega
    have hb2_3 : (b ^ 2 - 1) % 3 = 0 := by
      rcases hbmod with hm1 | hm2
      · have : b ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hm1]
        omega
      · have : b ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hm2]
        omega
    exact Nat.dvd_of_mod_eq_zero (by omega : (sigma 1 (b ^ 2) - b ^ 2) % 3 = 0)
  have h5_mem : 5 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hb0⟩
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_of_dvd hb_pos h5)
  by_cases hc3 : b.primeFactors.card = 3
  · let rest := b.primeFactors.erase 5
    have hrest_card : rest.card = 2 := by
      rw [Finset.card_erase_of_mem h5_mem, hc3]
    obtain ⟨q0, r0, hqr0, hrest0⟩ := Finset.card_eq_two.mp hrest_card
    obtain ⟨q, r, hrest, hqr⟩ : ∃ q r : ℕ, rest = {q, r} ∧ q < r := by
      rcases lt_trichotomy q0 r0 with h | rfl | h
      · exact ⟨q0, r0, hrest0, h⟩
      · exact absurd rfl hqr0
      · exact ⟨r0, q0, by rw [hrest0, Finset.pair_comm], h⟩
    have h5_not_rest : 5 ∉ rest := fun hh => (Finset.mem_erase.mp hh).1 rfl
    have h5q : 5 ≠ q := by intro h; subst h; exact h5_not_rest (hrest ▸ by simp)
    have h5r : 5 ≠ r := by intro h; subst h; exact h5_not_rest (hrest ▸ by simp)
    have hpf : b.primeFactors = {5, q, r} := by
      rw [← Finset.insert_erase h5_mem, ← hrest]
    have hq_mem : q ∈ b.primeFactors := by rw [hpf]; simp
    have hr_mem : r ∈ b.primeFactors := by rw [hpf]; simp
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hqd : q ∣ b := Nat.dvd_of_mem_primeFactors hq_mem
    have hrd : r ∣ b := Nat.dvd_of_mem_primeFactors hr_mem
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      exact absurd hqd (by intro hd; obtain ⟨k, rfl⟩ := hodd; omega)
    have hq_ne3 : q ≠ 3 := by rintro rfl; exact h3 hqd
    have hq_ge7 : 7 ≤ q := by
      have := hq.two_le
      have h4q : q ≠ 4 := by rintro rfl; norm_num at hq
      have h6q : q ≠ 6 := by rintro rfl; norm_num at hq
      omega
    have h5_not_qr : 5 ∉ ({q, r} : Finset ℕ) := by simp [h5q, h5r]
    have hq_not_r : q ∉ ({r} : Finset ℕ) := by simp [hqr.ne]
    have hP_eq : (∏ t ∈ b.primeFactors, (t - 1)) = 4 * (q - 1) * (r - 1) := by
      rw [hpf, Finset.prod_insert h5_not_qr, Finset.prod_insert hq_not_r, Finset.prod_singleton]
      ring
    have hQ_eq : (∏ t ∈ b.primeFactors, t) = 5 * q * r := by
      rw [hpf, Finset.prod_insert h5_not_qr, Finset.prod_insert hq_not_r, Finset.prod_singleton]
      ring
    have hupper_all := prod_primeFactors_sigma_lt b hb_gt1
    rw [hP_eq, hQ_eq] at hupper_all
    have hdvd_5qr : 5 * q * r ∣ b := by
      rw [← hQ_eq]
      exact prod_primeFactors_dvd b hb0
    have h5qr_le : 5 * q * r ≤ b := Nat.le_of_dvd hb_pos hdvd_5qr
    have hPm : 4 * (q - 1) * (r - 1) < b ^ 2 := by
      have h1lt : 4 * (q - 1) * (r - 1) < 5 * q * r := by
        have hqpos := hq.pos; have hrpos := hr.pos
        zify [hq.one_le, hr.one_le]; nlinarith only [hqpos, hrpos]
      have hble : b ≤ b ^ 2 := by nlinarith only [hb_pos]
      omega
    by_cases hq_eq7 : q = 7
    · subst hq_eq7
      have hr_odd : r % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hodd hrd)
      have hr_ge11 : 11 ≤ r := by
        have hr8 : r ≠ 8 := by rintro rfl; norm_num at hr
        have hr9 : r ≠ 9 := by rintro rfl; norm_num at hr
        have hr10 : r ≠ 10 := by rintro rfl; norm_num at hr
        omega
      by_cases hr_ge37 : 37 ≤ r
      · have hrat : 2 * (5 * 7 * r) < 3 * (4 * (7 - 1) * (r - 1)) := by
          omega
        exact upper_ratio_contra hb_gt1 h2sig hupper_all hPm hrat
      · have hr_lt37 : r ≤ 36 := by omega
        have hr_cases : r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 ∨ r = 31 := by
          interval_cases r <;> first
            | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
            | exact Or.inr (Or.inr (Or.inl rfl))
            | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
            | (exfalso; norm_num at hr)
        let e := b.factorization 5
        let f := b.factorization 7
        let g := b.factorization r
        have he1 : 1 ≤ e := (Nat.Prime.dvd_iff_one_le_factorization (by decide) hb0).mp h5
        have hf1 : 1 ≤ f := (Nat.Prime.dvd_iff_one_le_factorization hq hb0).mp hqd
        have hg1 : 1 ≤ g := (Nat.Prime.dvd_iff_one_le_factorization hr hb0).mp hrd
        have hb_eq : b = 5 ^ e * 7 ^ f * r ^ g := by
          have hprod := Nat.prod_factorization_pow_eq_self hb0
          rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_insert h5_not_qr,
            Finset.prod_insert hq_not_r, Finset.prod_singleton] at hprod
          exact hprod.symm.trans (by ring)
        have hcop1 : Nat.Coprime (5 ^ (2 * e)) (7 ^ (2 * f) * r ^ (2 * g)) := by
          refine Nat.Coprime.mul_right ?_ ?_
          · exact ((Nat.coprime_primes (by decide) hq).mpr h5q).pow _ _
          · exact ((Nat.coprime_primes (by decide) hr).mpr h5r).pow _ _
        have hcop2 : Nat.Coprime (7 ^ (2 * f)) (r ^ (2 * g)) :=
          ((Nat.coprime_primes hq hr).mpr hqr.ne).pow _ _
        have hbsq : b ^ 2 = 5 ^ (2 * e) * (7 ^ (2 * f) * r ^ (2 * g)) := by
          rw [hb_eq]; ring
        have hsig_split : sigma 1 (b ^ 2) =
            sigma 1 (5 ^ (2 * e)) * sigma 1 (7 ^ (2 * f)) * sigma 1 (r ^ (2 * g)) := by
          rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop1,
            isMultiplicative_sigma.map_mul_of_coprime hcop2]
          ring
        have h7_lo := prime_pow_sigma_lower hq hf1
        have hr_lo := prime_pow_sigma_lower hr hg1
        have h7_c : 57 * 7 ^ (2 * f) ≤ 49 * sigma 1 (7 ^ (2 * f)) := by
          norm_num at h7_lo; exact h7_lo
        have hr_c : (r ^ 2 + r + 1) * r ^ (2 * g) ≤ r ^ 2 * sigma 1 (r ^ (2 * g)) := hr_lo
        by_cases he2 : 2 ≤ e
        · have h5_4 := prime_pow_5_sigma_lower4 he2
          have hlo : 781 * 57 * (r ^ 2 + r + 1) * b ^ 2 ≤ 625 * 49 * r ^ 2 * sigma 1 (b ^ 2) := by
            calc 781 * 57 * (r ^ 2 + r + 1) * b ^ 2
                = (781 * 5 ^ (2 * e)) * (57 * 7 ^ (2 * f)) * ((r ^ 2 + r + 1) * r ^ (2 * g)) := by
                  rw [hbsq]; ring
              _ ≤ (625 * sigma 1 (5 ^ (2 * e))) * (49 * sigma 1 (7 ^ (2 * f))) * (r ^ 2 * sigma 1 (r ^ (2 * g))) :=
                  Nat.mul_le_mul (Nat.mul_le_mul h5_4 h7_c) hr_c
              _ = 625 * 49 * r ^ 2 * sigma 1 (b ^ 2) := by rw [hsig_split]; ring
          have hmul2 := Nat.mul_le_mul_left 2 hlo
          have hrhs : 2 * (625 * 49 * r ^ 2 * sigma 1 (b ^ 2)) =
              625 * 49 * r ^ 2 * (3 * b ^ 2 - 1) := by rw [← h2sig]; ring
          have hb2_pos : 0 < b ^ 2 := by positivity
          have hlt1 : 2 * (781 * 57 * (r ^ 2 + r + 1)) * b ^ 2 < 3 * (625 * 49 * r ^ 2) * b ^ 2 := by
            have hr2_pos : 0 < 625 * 49 * r ^ 2 := by positivity
            have hstep : 625 * 49 * r ^ 2 * (3 * b ^ 2 - 1) < 3 * (625 * 49 * r ^ 2) * b ^ 2 := by
              have hlt' : 3 * b ^ 2 - 1 < 3 * b ^ 2 := by omega
              calc 625 * 49 * r ^ 2 * (3 * b ^ 2 - 1)
                  < 625 * 49 * r ^ 2 * (3 * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt' hr2_pos
                _ = 3 * (625 * 49 * r ^ 2) * b ^ 2 := by ring
            calc 2 * (781 * 57 * (r ^ 2 + r + 1)) * b ^ 2
                = 2 * (781 * 57 * (r ^ 2 + r + 1) * b ^ 2) := by ring
              _ ≤ 2 * (625 * 49 * r ^ 2 * sigma 1 (b ^ 2)) := hmul2
              _ = 625 * 49 * r ^ 2 * (3 * b ^ 2 - 1) := hrhs
              _ < 3 * (625 * 49 * r ^ 2) * b ^ 2 := hstep
          have hlt2 := Nat.lt_of_mul_lt_mul_right hlt1
          rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        · have he_eq1 : e = 1 := by omega
          by_cases hr23 : r ≤ 23
          · have h5_31 := prime_pow_sigma_lower (by decide : Nat.Prime 5) he1
            have h5_c : 31 * 5 ^ (2 * e) ≤ 25 * sigma 1 (5 ^ (2 * e)) := by
              norm_num at h5_31; exact h5_31
            have hlo : 31 * 57 * (r ^ 2 + r + 1) * b ^ 2 ≤ 25 * 49 * r ^ 2 * sigma 1 (b ^ 2) := by
              calc 31 * 57 * (r ^ 2 + r + 1) * b ^ 2
                  = (31 * 5 ^ (2 * e)) * (57 * 7 ^ (2 * f)) * ((r ^ 2 + r + 1) * r ^ (2 * g)) := by
                    rw [hbsq]; ring
                _ ≤ (25 * sigma 1 (5 ^ (2 * e))) * (49 * sigma 1 (7 ^ (2 * f))) * (r ^ 2 * sigma 1 (r ^ (2 * g))) :=
                    Nat.mul_le_mul (Nat.mul_le_mul h5_c h7_c) hr_c
                _ = 25 * 49 * r ^ 2 * sigma 1 (b ^ 2) := by rw [hsig_split]; ring
            have hmul2 := Nat.mul_le_mul_left 2 hlo
            have hrhs : 2 * (25 * 49 * r ^ 2 * sigma 1 (b ^ 2)) =
                25 * 49 * r ^ 2 * (3 * b ^ 2 - 1) := by rw [← h2sig]; ring
            have hlt1 : 2 * (31 * 57 * (r ^ 2 + r + 1)) * b ^ 2 < 3 * (25 * 49 * r ^ 2) * b ^ 2 := by
              have hr2_pos : 0 < 25 * 49 * r ^ 2 := by positivity
              have hstep : 25 * 49 * r ^ 2 * (3 * b ^ 2 - 1) < 3 * (25 * 49 * r ^ 2) * b ^ 2 := by
                have hlt' : 3 * b ^ 2 - 1 < 3 * b ^ 2 := by omega
                calc 25 * 49 * r ^ 2 * (3 * b ^ 2 - 1)
                    < 25 * 49 * r ^ 2 * (3 * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt' hr2_pos
                  _ = 3 * (25 * 49 * r ^ 2) * b ^ 2 := by ring
              calc 2 * (31 * 57 * (r ^ 2 + r + 1)) * b ^ 2
                  = 2 * (31 * 57 * (r ^ 2 + r + 1) * b ^ 2) := by ring
                _ ≤ 2 * (25 * 49 * r ^ 2 * sigma 1 (b ^ 2)) := hmul2
                _ = 25 * 49 * r ^ 2 * (3 * b ^ 2 - 1) := hrhs
                _ < 3 * (25 * 49 * r ^ 2) * b ^ 2 := hstep
            have hlt2 := Nat.lt_of_mul_lt_mul_right hlt1
            rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          · have hr29_31 : r = 29 ∨ r = 31 := by
              rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            have h5_exact : sigma 1 (5 ^ (2 * e)) = 31 := by
              rw [he_eq1, mul_one, sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
              norm_num [Finset.sum_range_succ]
            have h7_lt : 6 * sigma 1 (7 ^ (2 * f)) < 7 * 7 ^ (2 * f) := prime_pow_sigma_lt hq
            have hr_lt : (r - 1) * sigma 1 (r ^ (2 * g)) < r * r ^ (2 * g) := prime_pow_sigma_lt hr
            have hprod_lt : 6 * (r - 1) * (sigma 1 (7 ^ (2 * f)) * sigma 1 (r ^ (2 * g))) <
                7 * r * (7 ^ (2 * f) * r ^ (2 * g)) := by
              calc 6 * (r - 1) * (sigma 1 (7 ^ (2 * f)) * sigma 1 (r ^ (2 * g)))
                  = (6 * sigma 1 (7 ^ (2 * f))) * ((r - 1) * sigma 1 (r ^ (2 * g))) := by ring
                _ < (7 * 7 ^ (2 * f)) * (r * r ^ (2 * g)) := Nat.mul_lt_mul'' h7_lt hr_lt
                _ = 7 * r * (7 ^ (2 * f) * r ^ (2 * g)) := by ring
            have hupp : 25 * 6 * (r - 1) * (3 * b ^ 2 - 1) < 2 * 31 * 7 * r * b ^ 2 := by
              have hlhs : 25 * 6 * (r - 1) * (3 * b ^ 2 - 1) =
                  2 * 25 * 31 * (6 * (r - 1) * (sigma 1 (7 ^ (2 * f)) * sigma 1 (r ^ (2 * g)))) := by
                have h2sig' : 3 * b ^ 2 - 1 = 2 * 31 * (sigma 1 (7 ^ (2 * f)) * sigma 1 (r ^ (2 * g))) := by
                  rw [← h2sig, hsig_split, h5_exact]; ring
                rw [h2sig']; ring
              have hrhs : 2 * 31 * 7 * r * b ^ 2 =
                  2 * 25 * 31 * (7 * r * (7 ^ (2 * f) * r ^ (2 * g))) := by
                have hbsq1 : b ^ 2 = 25 * (7 ^ (2 * f) * r ^ (2 * g)) := by
                  rw [hbsq, he_eq1]; ring
                rw [hbsq1]; ring
              rw [hlhs, hrhs]
              exact Nat.mul_lt_mul_of_pos_left hprod_lt (by decide)
            have hgap : 2 * 31 * 7 * r + 14 ≤ 3 * 25 * 6 * (r - 1) := by
              rcases hr29_31 with rfl | rfl <;> norm_num
            have hb_ge1015 : 1015 ≤ b := by
              calc 1015 = 5 * 7 * 29 := by decide
                _ ≤ 5 * 7 * r := by omega
                _ ≤ b := h5qr_le
            have hb2_ge : 1030225 ≤ b ^ 2 := by nlinarith only [hb_ge1015]
            zify [hb2_ge, show 1 ≤ 3 * b ^ 2 by omega, show 1 ≤ r by omega] at hupp hgap
            nlinarith only [hupp, hgap, hb2_ge, hr23]
    · have hq_ge11 : 11 ≤ q := by
        have hq8 : q ≠ 8 := by rintro rfl; norm_num at hq
        have hq9 : q ≠ 9 := by rintro rfl; norm_num at hq
        have hq10 : q ≠ 10 := by rintro rfl; norm_num at hq
        omega
      have hr_ge13 : 13 ≤ r := by
        have hr_odd : r % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hodd hrd)
        omega
      have h1 : 10 * q ≤ 11 * (q - 1) := ratio_step (by decide) hq_ge11
      have h2' : 12 * r ≤ 13 * (r - 1) := ratio_step (by decide) hr_ge13
      have hrat : 2 * (5 * q * r) < 3 * (4 * (q - 1) * (r - 1)) := by
        have h12 : 120 * (q * r) ≤ 143 * ((q - 1) * (r - 1)) := by
          calc 120 * (q * r) = (10 * q) * (12 * r) := by ring
            _ ≤ (11 * (q - 1)) * (13 * (r - 1)) := Nat.mul_le_mul h1 h2'
            _ = 143 * ((q - 1) * (r - 1)) := by ring
        nlinarith only [h12, hq_ge11, hr_ge13]
      exact upper_ratio_contra hb_gt1 h2sig hupper_all hPm hrat
  · by_cases hc4 : b.primeFactors.card = 4
    · by_cases hsmall : 7 ∣ b ∨ 11 ∣ b ∨ 13 ∣ b
      · exact h1 b hodd h3 h5 hc4 hsmall h4 h3dvd heq
      · push Not at hsmall
        obtain ⟨hn7, hn11, hn13⟩ := hsmall
        let rest := b.primeFactors.erase 5
        have hrest_card : rest.card = 3 := by
          rw [Finset.card_erase_of_mem h5_mem, hc4]
        obtain ⟨a0, b0, c0, hab, hac, hbc, hrest0⟩ := Finset.card_eq_three.mp hrest_card
        have hord : ∃ q r s : ℕ, rest = {q, r, s} ∧ q < r ∧ r < s := by
          rcases lt_or_gt_of_ne hab with h1' | h1' <;>
          rcases lt_or_gt_of_ne hac with h2' | h2' <;>
          rcases lt_or_gt_of_ne hbc with h3' | h3'
          · exact ⟨a0, b0, c0, hrest0, h1', h3'⟩
          · exact ⟨a0, c0, b0, by rw [hrest0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h2', h3'⟩
          · omega
          · exact ⟨c0, a0, b0, by rw [hrest0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h2', h1'⟩
          · exact ⟨b0, a0, c0, by rw [hrest0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h1', h2'⟩
          · omega
          · exact ⟨b0, c0, a0, by rw [hrest0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h3', h2'⟩
          · exact ⟨c0, b0, a0, by rw [hrest0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h3', h1'⟩
        obtain ⟨q, r, s, hrest, hqr, hrs⟩ := hord
        have hqs : q < s := hqr.trans hrs
        have h5_not_rest : 5 ∉ rest := fun hh => (Finset.mem_erase.mp hh).1 rfl
        have h5q : 5 ≠ q := by intro h; subst h; exact h5_not_rest (hrest ▸ by simp)
        have h5r : 5 ≠ r := by intro h; subst h; exact h5_not_rest (hrest ▸ by simp)
        have h5s : 5 ≠ s := by intro h; subst h; exact h5_not_rest (hrest ▸ by simp)
        have hpf : b.primeFactors = {5, q, r, s} := by
          rw [← Finset.insert_erase h5_mem, ← hrest]
        have hq_mem : q ∈ b.primeFactors := by rw [hpf]; simp
        have hr_mem : r ∈ b.primeFactors := by rw [hpf]; simp
        have hs_mem : s ∈ b.primeFactors := by rw [hpf]; simp
        have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
        have hs : s.Prime := Nat.prime_of_mem_primeFactors hs_mem
        have hqd : q ∣ b := Nat.dvd_of_mem_primeFactors hq_mem
        have hrd : r ∣ b := Nat.dvd_of_mem_primeFactors hr_mem
        have hsd : s ∣ b := Nat.dvd_of_mem_primeFactors hs_mem
        have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hodd hqd)
        have hr_odd : r % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hodd hrd)
        have hs_odd : s % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hodd hsd)
        have hq_ne3 : q ≠ 3 := by rintro rfl; exact h3 hqd
        have hq_ne7 : q ≠ 7 := by rintro rfl; exact hn7 hqd
        have hq_ne11 : q ≠ 11 := by rintro rfl; exact hn11 hqd
        have hq_ne13 : q ≠ 13 := by rintro rfl; exact hn13 hqd
        have hq_ge17 : 17 ≤ q := by
          have := hq.two_le
          have h9 : q ≠ 9 := by rintro rfl; norm_num at hq
          have h15 : q ≠ 15 := by rintro rfl; norm_num at hq
          omega
        have hr_ge19 : 19 ≤ r := by omega
        have hs_ge23 : 23 ≤ s := by
          have h21 : s ≠ 21 := by rintro rfl; norm_num at hs
          omega
        have h5_not : 5 ∉ ({q, r, s} : Finset ℕ) := by simp [h5q, h5r, h5s]
        have hq_not : q ∉ ({r, s} : Finset ℕ) := by simp [hqr.ne, hqs.ne]
        have hr_not : r ∉ ({s} : Finset ℕ) := by simp [hrs.ne]
        have hP_eq : (∏ t ∈ b.primeFactors, (t - 1)) = 4 * (q - 1) * (r - 1) * (s - 1) := by
          rw [hpf, Finset.prod_insert h5_not, Finset.prod_insert hq_not,
            Finset.prod_insert hr_not, Finset.prod_singleton]
          ring
        have hQ_eq : (∏ t ∈ b.primeFactors, t) = 5 * q * r * s := by
          rw [hpf, Finset.prod_insert h5_not, Finset.prod_insert hq_not,
            Finset.prod_insert hr_not, Finset.prod_singleton]
          ring
        have hupper_all := prod_primeFactors_sigma_lt b hb_gt1
        rw [hP_eq, hQ_eq] at hupper_all
        have hdvd_5qrs : 5 * q * r * s ∣ b := by
          rw [← hQ_eq]
          exact prod_primeFactors_dvd b hb0
        have h5qrs_le : 5 * q * r * s ≤ b := Nat.le_of_dvd hb_pos hdvd_5qrs
        have hPm : 4 * (q - 1) * (r - 1) * (s - 1) < b ^ 2 := by
          have h1lt : 4 * (q - 1) * (r - 1) * (s - 1) < 5 * q * r * s := by
            have hqpos := hq.pos; have hrpos := hr.pos; have hspos := hs.pos
            have h123' : (q - 1) * (r - 1) * (s - 1) < q * r * s := by
              zify [hq.one_le, hr.one_le, hs.one_le]
              nlinarith only [hqpos, hrpos, hspos]
            calc 4 * (q - 1) * (r - 1) * (s - 1)
                = 4 * ((q - 1) * (r - 1) * (s - 1)) := by ring
              _ < 4 * (q * r * s) := Nat.mul_lt_mul_of_pos_left h123' (by decide)
              _ ≤ 5 * (q * r * s) := Nat.mul_le_mul_right _ (by decide)
              _ = 5 * q * r * s := by ring
          have hble : b ≤ b ^ 2 := by nlinarith only [hb_pos]
          omega
        have h1' : 16 * q ≤ 17 * (q - 1) := ratio_step (by decide) hq_ge17
        have h2' : 18 * r ≤ 19 * (r - 1) := ratio_step (by decide) hr_ge19
        have h3' : 22 * s ≤ 23 * (s - 1) := ratio_step (by decide) hs_ge23
        have h123 : (16 * 18 * 22) * (q * r * s) ≤
            (17 * 19 * 23) * ((q - 1) * (r - 1) * (s - 1)) := by
          calc (16 * 18 * 22) * (q * r * s)
              = (16 * q) * (18 * r) * (22 * s) := by ring
            _ ≤ (17 * (q - 1)) * (19 * (r - 1)) * (23 * (s - 1)) :=
                Nat.mul_le_mul (Nat.mul_le_mul h1' h2') h3'
            _ = (17 * 19 * 23) * ((q - 1) * (r - 1) * (s - 1)) := by ring
        have hrat : 2 * (5 * q * r * s) < 3 * (4 * (q - 1) * (r - 1) * (s - 1)) := by
          have hcmp : 2 * 5 * (17 * 19 * 23) < 3 * 4 * (16 * 18 * 22) := by norm_num
          have hpos_qrs : 0 < q * r * s := Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hs.pos
          nlinarith only [h123, hcmp, hpos_qrs]
        exact upper_ratio_contra hb_gt1 h2sig hupper_all hPm hrat
    · exact h2 b hodd h3 h5 (by omega) h4 h3dvd heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1
