import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Cofactors in `3 || b` with `4 ≤ ω(m)`: modular obstructions, square-factor forcing, and prime upper bounds

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1.H2`:
For odd `m` with `4 ≤ m.primeFactors.card`, all prime factors `≥ 29`, and `26 * (σ(m^2) - m^2) = m^2 - 1`:
1. Proves `¬ q ∣ σ(m^2)` for `q ∈ {3, 5, 7, 17, 19, 29, 31, 41, 43, 53, 67}`.
2. Forces square divisors for primes dividing `m`:
   - `p % 3 = 1 → p ^ 2 ∣ m` (covers `31, 37, 43, 61, 67, 73, 79, 97, 103, 109, ...`),
   - `(p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m` (covers `53, 107, ...`),
   - `29 ∣ m → 841 ∣ m` and `83 ∣ m → 6889 ∣ m`.
3. Forces finite smallest-prime bounds:
   - for `ω(m) = 4`, `∃ p, p.Prime ∧ p ∣ m ∧ p ≤ 101`
     (`26 * (103 * 107 * 109 * 113) < 27 * (102 * 106 * 108 * 112)`),
   - for `ω(m) = 5`, `∃ p, p.Prime ∧ p ∣ m ∧ p ≤ 113`
     (`26 * (127 * 131 * 137 * 139 * 149) < 27 * (126 * 130 * 136 * 138 * 148)`).
4. Splits into `H1` (`ω(m) = 4`), `H2` (`ω(m) = 5`), and `H3` (`6 ≤ ω(m)`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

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

private def checkTree27 (q : ℕ) : ℕ → ℕ → Bool
  | 0, lo => lo ≥ q || (27 * lo ^ 2) % q != 1
  | d + 1, lo => checkTree27 q d lo && checkTree27 q d (lo + 2 ^ d)

private lemma checkTree27_sound (q : ℕ) : ∀ d lo : ℕ, checkTree27 q d lo = true →
    ∀ r : ℕ, lo ≤ r → r < lo + 2 ^ d → r < q → (27 * r ^ 2) % q ≠ 1
  | 0, lo, h, r, h1, h2, hlt => by
    have hr : r = lo := by omega
    subst hr
    simp only [checkTree27, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with hge | hne
    · omega
    · exact hne
  | d + 1, lo, h, r, h1, h2, hlt => by
    simp only [checkTree27, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    by_cases hmid : r < lo + 2 ^ d
    · exact checkTree27_sound q d lo h.1 r h1 hmid hlt
    · exact checkTree27_sound q d (lo + 2 ^ d) h.2 r (by omega) (by omega) hlt

private lemma not_dvd_sigma_mod27 {m : ℕ} (q d : ℕ) (hm0 : m ≠ 0) (hq : 2 ≤ q) (hqd : q ≤ 2 ^ d)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hno : checkTree27 q d 0 = true) : ¬ q ∣ sigma 1 (m ^ 2) := by
  intro ⟨k, hk⟩
  have h27m1 : 1 ≤ 27 * m ^ 2 := by
    have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
    omega
  have h27m : 27 * m ^ 2 = 1 + q * (26 * k) := by
    rw [hk] at heq
    zify [h27m1] at heq ⊢
    linarith only [heq]
  have hmod1 : (27 * m ^ 2) % q = 1 := by
    rw [h27m, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < q)]
  have hdiv : 27 * m ^ 2 =
      27 * (m % q) ^ 2 + q * (27 * q * (m / q) ^ 2 + 54 * (m / q) * (m % q)) := by
    conv_lhs => rw [← Nat.div_add_mod m q]
    ring
  have hmod2 : (27 * m ^ 2) % q = (27 * (m % q) ^ 2) % q := by
    rw [hdiv, Nat.add_mul_mod_self_left]
  have hrm : m % q < q := Nat.mod_lt m (by omega)
  have hbad := checkTree27_sound q d 0 hno (m % q) (Nat.zero_le _) (by omega) hrm
  exact hbad (hmod2.symm.trans hmod1)

private lemma not_dvd_sigma_three {m : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) : ¬ 3 ∣ sigma 1 (m ^ 2) := by
  intro ⟨k, hk⟩
  have h27m1 : 1 ≤ 27 * m ^ 2 := by
    have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
    omega
  rw [hk] at heq
  have hmul : 3 * (9 * m ^ 2 - 26 * k) = 1 := by
    zify [h27m1] at heq
    have hZ : 3 * (9 * (m : ℤ) ^ 2 - 26 * k) = 1 := by linarith only [heq]
    have hle : 26 * k ≤ 9 * m ^ 2 := by
      by_contra hlt
      have : (9 : ℤ) * m ^ 2 - 26 * k ≤ -1 := by omega
      nlinarith only [hZ, this]
    zify [hle]
    exact hZ
  have hle : 3 ≤ 1 := Nat.le_of_dvd Nat.one_pos ⟨9 * m ^ 2 - 26 * k, hmul.symm⟩
  omega

private lemma dvd_sigma_of_factorization_one {m p q : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hfa : m.factorization p = 1) (hq : q ∣ p ^ 2 + p + 1) : q ∣ sigma 1 (m ^ 2) := by
  let a := m.factorization p
  have ha1 : a = 1 := hfa
  let r := m / p ^ a
  have hmr : m = p ^ a * r := (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
  have hpnd : ¬ p ∣ r := Nat.not_dvd_ordCompl hp hm0
  have hcop : Nat.Coprime (p ^ a) r := Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hpnd)
  have hcop2 : Nat.Coprime (p ^ (2 * a)) (r ^ 2) := by convert hcop.pow 2 2 using 1; ring
  have hmsq : m ^ 2 = p ^ (2 * a) * r ^ 2 := by
    conv_lhs => rw [hmr]
    ring
  have hsig : sigma 1 (m ^ 2) = sigma 1 (p ^ (2 * a)) * sigma 1 (r ^ 2) := by
    rw [hmsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  have hp2 : sigma 1 (p ^ (2 * a)) = p ^ 2 + p + 1 := by
    rw [ha1, mul_one, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [hsig, hp2]
  exact dvd_mul_of_dvd_left hq _

private lemma sq_dvd_of_prime_dvd {m p q : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hpd : p ∣ m) (hns : ¬ q ∣ sigma 1 (m ^ 2)) (hq : q ∣ p ^ 2 + p + 1) : p ^ 2 ∣ m := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hpd
  have he2 : 2 ≤ m.factorization p := by
    by_contra hlt
    exact hns (dvd_sigma_of_factorization_one hm0 hp (by omega) hq)
  exact dvd_trans (Nat.pow_dvd_pow p he2) (Nat.ordProj_dvd m p)

private lemma upper_prod_ratio27 {m : ℕ} (hm : 1 < m)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) :
    27 * (∏ p ∈ m.primeFactors, (p - 1)) ≤ 26 * (∏ p ∈ m.primeFactors, p) := by
  set P := ∏ p ∈ m.primeFactors, p
  set Q := ∏ p ∈ m.primeFactors, (p - 1)
  have hlt_sig := prod_primeFactors_sigma_lt m hm
  have h1 : Q * (27 * m ^ 2 - 1) < 26 * P * m ^ 2 := by
    calc Q * (27 * m ^ 2 - 1) = Q * (26 * sigma 1 (m ^ 2)) := by rw [heq]
      _ = 26 * (Q * sigma 1 (m ^ 2)) := by ring
      _ < 26 * (P * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt_sig (by decide)
      _ = 26 * P * m ^ 2 := by ring
  have hm_pos : 0 < m := by omega
  have hP_le : P ≤ m := Nat.le_of_dvd hm_pos (Nat.prod_primeFactors_dvd m)
  have hQ_lt_P : Q < P := by
    have hp := Nat.minFac_prime hm.ne'
    have hmem : m.minFac ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, hm_pos.ne'⟩
    have hrest_pos : 0 < ∏ q ∈ m.primeFactors.erase m.minFac, q :=
      Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos
    have hrest_le : ∏ q ∈ m.primeFactors.erase m.minFac, (q - 1) ≤
        ∏ q ∈ m.primeFactors.erase m.minFac, q :=
      Finset.prod_le_prod' fun q _ => Nat.sub_le q 1
    have hlt1 : m.minFac - 1 < m.minFac := Nat.sub_lt hp.pos Nat.one_pos
    calc Q = (m.minFac - 1) * ∏ q ∈ m.primeFactors.erase m.minFac, (q - 1) :=
          (Finset.mul_prod_erase m.primeFactors (fun q => q - 1) hmem).symm
      _ ≤ (m.minFac - 1) * ∏ q ∈ m.primeFactors.erase m.minFac, q :=
          Nat.mul_le_mul_left _ hrest_le
      _ < m.minFac * ∏ q ∈ m.primeFactors.erase m.minFac, q :=
          Nat.mul_lt_mul_of_pos_right hlt1 hrest_pos
      _ = P := Finset.mul_prod_erase m.primeFactors id hmem
  have hm_le_m2 : m ≤ m ^ 2 := by nlinarith only [hm_pos]
  have hQ_lt_m2 : Q < m ^ 2 := lt_of_lt_of_le hQ_lt_P (le_trans hP_le hm_le_m2)
  by_contra hbad
  have hge : 26 * P + 1 ≤ 27 * Q := Nat.succ_le_of_lt (Nat.lt_of_not_ge hbad)
  have hge_m : 26 * P * m ^ 2 + m ^ 2 ≤ 27 * Q * m ^ 2 := by
    have hmul := Nat.mul_le_mul_right (m ^ 2) hge
    linarith only [hmul]
  have hge_m2 : 1 ≤ 27 * m ^ 2 :=
    le_trans (by decide : 1 ≤ 27) (Nat.le_mul_of_pos_right 27 (pow_pos hm_pos 2))
  have hdiff : Q * (27 * m ^ 2 - 1) + Q = 27 * Q * m ^ 2 := by
    zify [hge_m2]
    ring
  linarith only [h1, hge_m, hdiff, hQ_lt_m2]

private lemma ratio_step {Q0 P0 Q P a p : ℕ} (ha : 1 ≤ a) (hp : 1 ≤ p) (hap : a ≤ p)
    (hprev : Q0 * P ≤ P0 * Q) :
    ((a - 1) * Q0) * (p * P) ≤ (a * P0) * ((p - 1) * Q) := by
  have h1 : (a - 1) * p ≤ a * (p - 1) := by zify [ha, hp]; nlinarith
  calc ((a - 1) * Q0) * (p * P)
      = ((a - 1) * p) * (Q0 * P) := by ring
    _ ≤ (a * (p - 1)) * (P0 * Q) := Nat.mul_le_mul h1 hprev
    _ = (a * P0) * ((p - 1) * Q) := by ring

private lemma elim_ratio27 {Q0 P0 Q P : ℕ} (hP : 0 < P)
    (hratio : Q0 * P ≤ P0 * Q) (hup : 27 * Q ≤ 26 * P) (hgt : 26 * P0 < 27 * Q0) : False := by
  have h1 : 27 * Q0 * P ≤ 27 * P0 * Q := by linarith only [hratio]
  have h2 : 27 * P0 * Q ≤ 26 * P0 * P := by
    have := Nat.mul_le_mul_left P0 hup
    linarith only [this]
  have h3 : 26 * P0 * P < 27 * Q0 * P := Nat.mul_lt_mul_of_pos_right hgt hP
  linarith only [h1, h2, h3]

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

private lemma sorted_mem_props29 {m : ℕ} (hodd : Odd m) (hge29 : ∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) :
    ∀ x ∈ m.primeFactors.sort (· ≤ ·), x.Prime ∧ 29 ≤ x ∧ x % 2 = 1 ∧ x ∣ m := fun x hx => by
  have hx' : x ∈ m.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp hx
  have hpx := Nat.prime_of_mem_primeFactors hx'
  have hdx := Nat.dvd_of_mem_primeFactors hx'
  have hxo : x % 2 = 1 := by
    rcases hpx.eq_two_or_odd with rfl | ho
    · exact absurd hdx (fun h2 => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2))
    · exact ho
  exact ⟨hpx, hge29 x hpx hdx, hxo, hdx⟩

private lemma omega4_small_prime {m : ℕ} (hm_gt1 : 1 < m) (hodd : Odd m)
    (hge29 : ∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) (hc4 : m.primeFactors.card = 4)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 101 := by
  by_contra hnone
  push Not at hnone
  have hup := upper_prod_ratio27 hm_gt1 heq
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 4 := by rw [Finset.length_sort, hc4]
  have hnd : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ 29 ≤ x ∧ x % 2 = 1 ∧ x ∣ m := sorted_mem_props29 hodd hge29
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  obtain ⟨hp0, _, h0o, h0d⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, _⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, _⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3o, _⟩ := hmem p3 (by simp)
  have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h12 : p1 < p2 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have h0_103 : 103 ≤ p0 := by
    have hgt := hnone p0 hp0 h0d
    omega
  have h1_107 : 107 ≤ p1 := by
    have h105 := odd_ge_of_gt (lt_of_le_of_lt h0_103 h01) (by decide) h1o
    by_contra hlt
    have heq105 : p1 = 105 := by omega
    rw [heq105] at hp1; norm_num at hp1
  have h2_109 : 109 ≤ p2 := odd_ge_of_gt (lt_of_le_of_lt h1_107 h12) (by decide) h2o
  have h3_113 : 113 ≤ p3 := by
    have h111 := odd_ge_of_gt (lt_of_le_of_lt h2_109 h23) (by decide) h3o
    by_contra hlt
    have heq111 : p3 = 111 := by omega
    rw [heq111] at hp3; norm_num at hp3
  have hP_pos : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ m.primeFactors, p) = p3 * (p2 * (p1 * (p0 * 1))) := by
    rw [← m.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, id x = _
    rw [hL, prod_toFinset_of_nodup hnd id]
    simp
    ring
  have hQ_eq : (∏ p ∈ m.primeFactors, (p - 1)) =
      (p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))) := by
    rw [← m.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, (x - 1) = _
    rw [hL, prod_toFinset_of_nodup hnd (fun q => q - 1)]
    simp
    ring
  have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
  have hr1 := ratio_step (by decide : 1 ≤ 103) hp0.one_lt.le h0_103 hr0
  have hr2 := ratio_step (by decide : 1 ≤ 107) hp1.one_lt.le h1_107 hr1
  have hr3 := ratio_step (by decide : 1 ≤ 109) hp2.one_lt.le h2_109 hr2
  have hr4 := ratio_step (by decide : 1 ≤ 113) hp3.one_lt.le h3_113 hr3
  have hrat : (102 * 106 * 108 * 112) * (∏ p ∈ m.primeFactors, p) ≤
      (103 * 107 * 109 * 113) * (∏ p ∈ m.primeFactors, (p - 1)) := by
    rw [hP_eq, hQ_eq]
    linarith only [hr4]
  exact elim_ratio27 hP_pos hrat hup (by norm_num)

private lemma omega5_small_prime {m : ℕ} (hm_gt1 : 1 < m) (hodd : Odd m)
    (hge29 : ∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) (hc5 : m.primeFactors.card = 5)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 113 := by
  by_contra hnone
  push Not at hnone
  have hup := upper_prod_ratio27 hm_gt1 heq
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 5 := by rw [Finset.length_sort, hc5]
  have hnd : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ 29 ≤ x ∧ x % 2 = 1 ∧ x ∣ m := sorted_mem_props29 hodd hge29
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  obtain ⟨hp0, _, h0o, h0d⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, _⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, _⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3o, _⟩ := hmem p3 (by simp)
  obtain ⟨hp4, _, h4o, _⟩ := hmem p4 (by simp)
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
  have h0_127 : 127 ≤ p0 := by
    have hgt := hnone p0 hp0 h0d
    by_contra hlt
    have heq : p0 = 115 ∨ p0 = 117 ∨ p0 = 119 ∨ p0 = 121 ∨ p0 = 123 ∨ p0 = 125 := by omega
    rcases heq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp0
  have h1_131 : 131 ≤ p1 := by
    have h129 := odd_ge_of_gt (lt_of_le_of_lt h0_127 h01) (by decide) h1o
    by_contra hlt
    have heq129 : p1 = 129 := by omega
    rw [heq129] at hp1; norm_num at hp1
  have h2_137 : 137 ≤ p2 := by
    have h133 := odd_ge_of_gt (lt_of_le_of_lt h1_131 h12) (by decide) h2o
    by_contra hlt
    have heq : p2 = 133 ∨ p2 = 135 := by omega
    rcases heq with rfl | rfl <;> norm_num at hp2
  have h3_139 : 139 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_137 h23) (by decide) h3o
  have h4_149 : 149 ≤ p4 := by
    have h141 := odd_ge_of_gt (lt_of_le_of_lt h3_139 h34) (by decide) h4o
    by_contra hlt
    have heq : p4 = 141 ∨ p4 = 143 ∨ p4 = 145 ∨ p4 = 147 := by omega
    rcases heq with rfl | rfl | rfl | rfl <;> norm_num at hp4
  have hP_pos : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ m.primeFactors, p) = p4 * (p3 * (p2 * (p1 * (p0 * 1)))) := by
    rw [← m.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, id x = _
    rw [hL, prod_toFinset_of_nodup hnd id]
    simp
    ring
  have hQ_eq : (∏ p ∈ m.primeFactors, (p - 1)) =
      (p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))) := by
    rw [← m.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, (x - 1) = _
    rw [hL, prod_toFinset_of_nodup hnd (fun q => q - 1)]
    simp
    ring
  have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
  have hr1 := ratio_step (by decide : 1 ≤ 127) hp0.one_lt.le h0_127 hr0
  have hr2 := ratio_step (by decide : 1 ≤ 131) hp1.one_lt.le h1_131 hr1
  have hr3 := ratio_step (by decide : 1 ≤ 137) hp2.one_lt.le h2_137 hr2
  have hr4 := ratio_step (by decide : 1 ≤ 139) hp3.one_lt.le h3_139 hr3
  have hr5 := ratio_step (by decide : 1 ≤ 149) hp4.one_lt.le h4_149 hr4
  have hrat : (126 * 130 * 136 * 138 * 148) * (∏ p ∈ m.primeFactors, p) ≤
      (127 * 131 * 137 * 139 * 149) * (∏ p ∈ m.primeFactors, (p - 1)) := by
    rw [hP_eq, hQ_eq]
    linarith only [hr5]
  exact elim_ratio27 hP_pos hrat hup (by norm_num)

/-- Four-prime-factor cofactors in `3 || b`: forces a prime factor `p ≤ 101`,
universal square-factor rules, and modular obstructions on `σ(m^2)`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    (∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 101) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Five-prime-factor cofactors in `3 || b`: forces a prime factor `p ≤ 113`,
universal square-factor rules, and modular obstructions on `σ(m^2)`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    (∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 113) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Cofactors in `3 || b` with at least six distinct prime factors. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → 6 ≤ m.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 m hodd hc4 hge29 h13 h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm_gt1 : 1 < m := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < m.primeFactors.card)
    exact lt_of_lt_of_le (Nat.prime_of_mem_primeFactors hp).one_lt
      (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hp))
  have h26sig : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    have hge := self_le_sigma_one (pow_ne_zero 2 hm0)
    have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
    omega
  have hs3 := not_dvd_sigma_three hm0 h26sig
  have hs5 := not_dvd_sigma_mod27 5 3 hm0 (by decide) (by decide) h26sig (by decide)
  have hs7 := not_dvd_sigma_mod27 7 3 hm0 (by decide) (by decide) h26sig (by decide)
  have hs17 := not_dvd_sigma_mod27 17 5 hm0 (by decide) (by decide) h26sig (by decide)
  have hs19 := not_dvd_sigma_mod27 19 5 hm0 (by decide) (by decide) h26sig (by decide)
  have hs29 := not_dvd_sigma_mod27 29 5 hm0 (by decide) (by decide) h26sig (by decide)
  have hs31 := not_dvd_sigma_mod27 31 5 hm0 (by decide) (by decide) h26sig (by decide)
  have hs41 := not_dvd_sigma_mod27 41 6 hm0 (by decide) (by decide) h26sig (by decide)
  have hs43 := not_dvd_sigma_mod27 43 6 hm0 (by decide) (by decide) h26sig (by decide)
  have hs53 := not_dvd_sigma_mod27 53 6 hm0 (by decide) (by decide) h26sig (by decide)
  have hs67 := not_dvd_sigma_mod27 67 7 hm0 (by decide) (by decide) h26sig (by decide)
  have hsq3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m := fun p hp hpd hmod =>
    sq_dvd_of_prime_dvd hm0 hp hpd hs3
      ((Nat.dvd_iff_mod_eq_zero).mpr (by rw [Nat.add_mod, Nat.add_mod (p ^ 2), Nat.pow_mod, hmod]))
  have hsq7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m := fun p hp hpd hmod =>
    sq_dvd_of_prime_dvd hm0 hp hpd hs7 <| (Nat.dvd_iff_mod_eq_zero).mpr <| by
      rcases hmod with hmod2 | hmod4
      · rw [Nat.add_mod, Nat.add_mod (p ^ 2), Nat.pow_mod, hmod2]
      · rw [Nat.add_mod, Nat.add_mod (p ^ 2), Nat.pow_mod, hmod4]
  have h29_sq : 29 ∣ m → 841 ∣ m := fun h => by
    have := sq_dvd_of_prime_dvd hm0 (by decide : Nat.Prime 29) h hs67 ⟨13, by decide⟩
    norm_num at this; exact this
  have h83_sq : 83 ∣ m → 6889 ∣ m := fun h => by
    have := sq_dvd_of_prime_dvd hm0 (by decide : Nat.Prime 83) h hs19 ⟨367, by decide⟩
    norm_num at this; exact this
  by_cases h4eq : m.primeFactors.card = 4
  · exact h1 m hodd h4eq hge29 (omega4_small_prime hm_gt1 hodd hge29 h4eq h26sig)
      hsq3 hsq7 h29_sq h83_sq hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  · by_cases h5eq : m.primeFactors.card = 5
    · exact h2 m hodd h5eq hge29 (omega5_small_prime hm_gt1 hodd hge29 h5eq h26sig)
        hsq3 hsq7 h29_sq h83_sq hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
    · exact h3 m hodd (by omega) hge29 hsq3 hsq7 h29_sq h83_sq
        hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
