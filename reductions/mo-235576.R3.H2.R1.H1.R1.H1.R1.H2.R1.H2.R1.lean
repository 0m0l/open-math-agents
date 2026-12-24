import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Six- and seven-prime-factor cofactors (`¬ 3 ∣ b`, `¬ 5 ∣ b`, `7 ∣ b`): square-factor forcing and small-prime structure

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1.H2`:
For odd `b` with `¬ 3 ∣ b`, `¬ 5 ∣ b`, `7 ∣ b`, `(ω(b) = 6 ∨ ω(b) = 7)`, and `2 * σ(b^2) = 3 * b^2 - 1`:
1. Proves modular obstructions `¬ q ∣ σ(b^2)` for `q ∈ {3, 5, 7, 17, 19, 31, 67, 307}`.
2. Forces square divisors when small primes divide `b`:
   `49 ∣ b`, and `(p ∈ {11, 13, 17, 19, 23, 29, 31}) → p ∣ b → p ^ 2 ∣ b`.
3. For `ω(b) = 6`, forces `11 ∣ b ∨ (13 ∣ b ∧ 17 ∣ b)` and
   `11 ∣ b → 13 ∣ b ∨ 17 ∣ b ∨ (19 ∣ b ∧ 23 ∣ b)`.
4. For `ω(b) = 7`, forces `11 ∣ b ∨ 13 ∣ b ∨ (17 ∣ b ∧ 19 ∣ b)`.
5. Splits into `H1` (`ω(b) = 6`) and `H2` (`ω(b) = 7`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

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

private lemma sorted_mem_props {b : ℕ} (hodd : Odd b) (hb3 : ¬ 3 ∣ b) (hb5 : ¬ 5 ∣ b) :
    ∀ x ∈ b.primeFactors.sort (· ≤ ·), x.Prime ∧ 7 ≤ x ∧ x % 2 = 1 ∧ x ∣ b := fun x hx => by
  have hx' : x ∈ b.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp hx
  have hpx := Nat.prime_of_mem_primeFactors hx'
  have hdx := Nat.dvd_of_mem_primeFactors hx'
  have hxo : x % 2 = 1 := by
    rcases hpx.eq_two_or_odd with rfl | ho
    · exact absurd hdx (fun h2 => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2))
    · exact ho
  have hx2 : 2 ≤ x := hpx.two_le
  have h7x : 7 ≤ x := by
    by_contra hlt7
    have hx35 : x = 3 ∨ x = 5 := by omega
    rcases hx35 with rfl | rfl
    · exact hb3 hdx
    · exact hb5 hdx
  exact ⟨hpx, h7x, hxo, hdx⟩

private lemma omega6_small_primes {b : ℕ} (hb0 : b ≠ 0) (hodd : Odd b) (hb3 : ¬ 3 ∣ b)
    (hb5 : ¬ 5 ∣ b) (hb7 : 7 ∣ b) (hc6 : b.primeFactors.card = 6)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    11 ∣ b ∨ (13 ∣ b ∧ 17 ∣ b) := by
  by_contra hnone
  have hn11 : ¬ 11 ∣ b := fun h => hnone (Or.inl h)
  have hn13_17 : ¬ (13 ∣ b ∧ 17 ∣ b) := fun h => hnone (Or.inr h)
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by decide : 1 < 7) (Nat.le_of_dvd hb_pos hb7)
  have hup := upper_prod_ratio hb_gt1 heq
  set L := b.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hc6]
  have hnd : L.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := b.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ 7 ≤ x ∧ x % 2 = 1 ∧ x ∣ b :=
    sorted_mem_props hodd hb3 hb5
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  obtain ⟨hp0, h0_7, _, _⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, h1d⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, h2d⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3o, _⟩ := hmem p3 (by simp)
  obtain ⟨hp4, _, h4o, _⟩ := hmem p4 (by simp)
  obtain ⟨hp5, _, h5o, _⟩ := hmem p5 (by simp)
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
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2).2).1 (by simp [h]))
  have hpf_to : b.primeFactors = ([p0, p1, p2, p3, p4, p5] : List ℕ).toFinset := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    exact congrArg List.toFinset hL
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ b.primeFactors, p) = p0 * (p1 * (p2 * (p3 * (p4 * p5)))) := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, id x = _
    rw [hL, prod_toFinset_of_nodup hnd id]
    simp [mul_assoc]
  have hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p0 - 1) * ((p1 - 1) * ((p2 - 1) * ((p3 - 1) * ((p4 - 1) * (p5 - 1))))) := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, (x - 1) = _
    rw [hL, prod_toFinset_of_nodup hnd (fun q => q - 1)]
    simp [mul_assoc]
  have h7_mem : 7 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb7, hb0⟩
  have hp0_eq : p0 = 7 := by
    rw [hpf_to] at h7_mem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h7_mem
    rcases h7_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; linarith only [h01, h0_7]
    · exfalso; linarith only [h01, h12, h0_7]
    · exfalso; linarith only [h01, h12, h23, h0_7]
    · exfalso; linarith only [h01, h12, h23, h34, h0_7]
    · exfalso; linarith only [h01, h12, h23, h34, h45, h0_7]
  have hp1_ne11 : p1 ≠ 11 := by rintro rfl; exact hn11 h1d
  have h1_13 : 13 ≤ p1 := by
    by_contra hlt
    have heq9 : p1 = 9 := by omega
    rw [heq9] at hp1; norm_num at hp1
  by_cases h13 : 13 ∣ b
  · have h13_mem : 13 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hb0⟩
    have hp1_eq : p1 = 13 := by
      rw [hpf_to] at h13_mem
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h13_mem
      rcases h13_mem with h | rfl | rfl | rfl | rfl | rfl
      · exfalso; linarith only [h, hp0_eq]
      · rfl
      · exfalso; linarith only [h1_13, h12]
      · exfalso; linarith only [h1_13, h12, h23]
      · exfalso; linarith only [h1_13, h12, h23, h34]
      · exfalso; linarith only [h1_13, h12, h23, h34, h45]
    have hn17 : ¬ 17 ∣ b := fun h17 => hn13_17 ⟨h13, h17⟩
    have hp2_ne17 : p2 ≠ 17 := by rintro rfl; exact hn17 h2d
    have h2_19 : 19 ≤ p2 := by
      by_contra hlt
      have heq15 : p2 = 15 := by omega
      rw [heq15] at hp2; norm_num at hp2
    have h3_23 : 23 ≤ p3 := by
      by_contra hlt
      have heq21 : p3 = 21 := by omega
      rw [heq21] at hp3; norm_num at hp3
    have h4_29 : 29 ≤ p4 := by
      by_contra hlt
      have heq : p4 = 25 ∨ p4 = 27 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp4
    have h5_31 : 31 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_29 h45) (by decide) h5o
    have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
    have hr1 := ratio_step (by decide : 1 ≤ 7) hp0.one_lt.le (by omega) hr0
    have hr2 := ratio_step (by decide : 1 ≤ 13) hp1.one_lt.le (by omega) hr1
    have hr3 := ratio_step (by decide : 1 ≤ 19) hp2.one_lt.le h2_19 hr2
    have hr4 := ratio_step (by decide : 1 ≤ 23) hp3.one_lt.le h3_23 hr3
    have hr5 := ratio_step (by decide : 1 ≤ 29) hp4.one_lt.le h4_29 hr4
    have hr6 := ratio_step (by decide : 1 ≤ 31) hp5.one_lt.le h5_31 hr5
    have hrat : (6 * 12 * 18 * 22 * 28 * 30) * (∏ p ∈ b.primeFactors, p) ≤
        (7 * 13 * 19 * 23 * 29 * 31) * (∏ p ∈ b.primeFactors, (p - 1)) := by
      have hP_rev : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))) := by
        rw [hP_eq]; ring
      have hQ_rev : (∏ p ∈ b.primeFactors, (p - 1)) =
          (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))) := by
        rw [hQ_eq]; ring
      rw [hP_rev, hQ_rev]
      linarith only [hr6]
    exact elim_ratio hP_pos hrat hup (by norm_num)
  · have hp1_ne13 : p1 ≠ 13 := by rintro rfl; exact h13 h1d
    have h1_17 : 17 ≤ p1 := by
      by_contra hlt
      have heq15 : p1 = 15 := by omega
      rw [heq15] at hp1; norm_num at hp1
    have h2_19 : 19 ≤ p2 := odd_ge_of_gt (lt_of_le_of_lt h1_17 h12) (by decide) h2o
    have h3_23 : 23 ≤ p3 := by
      by_contra hlt
      have heq21 : p3 = 21 := by omega
      rw [heq21] at hp3; norm_num at hp3
    have h4_29 : 29 ≤ p4 := by
      by_contra hlt
      have heq : p4 = 25 ∨ p4 = 27 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp4
    have h5_31 : 31 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_29 h45) (by decide) h5o
    have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
    have hr1 := ratio_step (by decide : 1 ≤ 7) hp0.one_lt.le (by omega) hr0
    have hr2 := ratio_step (by decide : 1 ≤ 17) hp1.one_lt.le h1_17 hr1
    have hr3 := ratio_step (by decide : 1 ≤ 19) hp2.one_lt.le h2_19 hr2
    have hr4 := ratio_step (by decide : 1 ≤ 23) hp3.one_lt.le h3_23 hr3
    have hr5 := ratio_step (by decide : 1 ≤ 29) hp4.one_lt.le h4_29 hr4
    have hr6 := ratio_step (by decide : 1 ≤ 31) hp5.one_lt.le h5_31 hr5
    have hrat : (6 * 16 * 18 * 22 * 28 * 30) * (∏ p ∈ b.primeFactors, p) ≤
        (7 * 17 * 19 * 23 * 29 * 31) * (∏ p ∈ b.primeFactors, (p - 1)) := by
      have hP_rev : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))) := by
        rw [hP_eq]; ring
      have hQ_rev : (∏ p ∈ b.primeFactors, (p - 1)) =
          (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))) := by
        rw [hQ_eq]; ring
      rw [hP_rev, hQ_rev]
      linarith only [hr6]
    exact elim_ratio hP_pos hrat hup (by norm_num)

private lemma omega6_eleven_small_primes {b : ℕ} (hb0 : b ≠ 0) (hodd : Odd b) (hb3 : ¬ 3 ∣ b)
    (hb5 : ¬ 5 ∣ b) (hb7 : 7 ∣ b) (hb11 : 11 ∣ b) (hc6 : b.primeFactors.card = 6)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    13 ∣ b ∨ 17 ∣ b ∨ (19 ∣ b ∧ 23 ∣ b) := by
  by_contra hnone
  have hn13 : ¬ 13 ∣ b := fun h => hnone (Or.inl h)
  have hn17 : ¬ 17 ∣ b := fun h => hnone (Or.inr (Or.inl h))
  have hn19_23 : ¬ (19 ∣ b ∧ 23 ∣ b) := fun h => hnone (Or.inr (Or.inr h))
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by decide : 1 < 7) (Nat.le_of_dvd hb_pos hb7)
  have hup := upper_prod_ratio hb_gt1 heq
  set L := b.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hc6]
  have hnd : L.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := b.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ 7 ≤ x ∧ x % 2 = 1 ∧ x ∣ b :=
    sorted_mem_props hodd hb3 hb5
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  obtain ⟨hp0, h0_7, _, _⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, _⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, h2d⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3o, h3d⟩ := hmem p3 (by simp)
  obtain ⟨hp4, _, h4o, _⟩ := hmem p4 (by simp)
  obtain ⟨hp5, _, h5o, _⟩ := hmem p5 (by simp)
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
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2).2).1 (by simp [h]))
  have hpf_to : b.primeFactors = ([p0, p1, p2, p3, p4, p5] : List ℕ).toFinset := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    exact congrArg List.toFinset hL
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ b.primeFactors, p) = p0 * (p1 * (p2 * (p3 * (p4 * p5)))) := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, id x = _
    rw [hL, prod_toFinset_of_nodup hnd id]
    simp [mul_assoc]
  have hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p0 - 1) * ((p1 - 1) * ((p2 - 1) * ((p3 - 1) * ((p4 - 1) * (p5 - 1))))) := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, (x - 1) = _
    rw [hL, prod_toFinset_of_nodup hnd (fun q => q - 1)]
    simp [mul_assoc]
  have h7_mem : 7 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb7, hb0⟩
  have hp0_eq : p0 = 7 := by
    rw [hpf_to] at h7_mem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h7_mem
    rcases h7_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; linarith only [h01, h0_7]
    · exfalso; linarith only [h01, h12, h0_7]
    · exfalso; linarith only [h01, h12, h23, h0_7]
    · exfalso; linarith only [h01, h12, h23, h34, h0_7]
    · exfalso; linarith only [h01, h12, h23, h34, h45, h0_7]
  have h1_11 : 11 ≤ p1 := by
    have : p0 < p1 := h01
    rw [hp0_eq] at this
    by_contra hlt
    have heq9 : p1 = 9 := by omega
    rw [heq9] at hp1; norm_num at hp1
  have h11_mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb11, hb0⟩
  have hp1_eq : p1 = 11 := by
    rw [hpf_to] at h11_mem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h11_mem
    rcases h11_mem with h | rfl | rfl | rfl | rfl | rfl
    · exfalso; linarith only [h, hp0_eq]
    · rfl
    · exfalso; linarith only [h1_11, h12]
    · exfalso; linarith only [h1_11, h12, h23]
    · exfalso; linarith only [h1_11, h12, h23, h34]
    · exfalso; linarith only [h1_11, h12, h23, h34, h45]
  have hp2_ne13 : p2 ≠ 13 := by rintro rfl; exact hn13 h2d
  have hp2_ne17 : p2 ≠ 17 := by rintro rfl; exact hn17 h2d
  have h2_19 : 19 ≤ p2 := by
    have : 11 < p2 := by rw [← hp1_eq]; exact h12
    by_contra hlt
    have heq15 : p2 = 15 := by omega
    rw [heq15] at hp2; norm_num at hp2
  by_cases h19 : 19 ∣ b
  · have h19_mem : 19 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h19, hb0⟩
    have hp2_eq : p2 = 19 := by
      rw [hpf_to] at h19_mem
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h19_mem
      rcases h19_mem with h | h | rfl | rfl | rfl | rfl
      · exfalso; linarith only [h, hp0_eq]
      · exfalso; linarith only [h, hp1_eq]
      · rfl
      · exfalso; linarith only [h2_19, h23]
      · exfalso; linarith only [h2_19, h23, h34]
      · exfalso; linarith only [h2_19, h23, h34, h45]
    have hn23 : ¬ 23 ∣ b := fun h23 => hn19_23 ⟨h19, h23⟩
    have hp3_ne23 : p3 ≠ 23 := by rintro rfl; exact hn23 h3d
    have h3_29 : 29 ≤ p3 := by
      have : 19 < p3 := by rw [← hp2_eq]; exact h23
      by_contra hlt
      have heq : p3 = 21 ∨ p3 = 25 ∨ p3 = 27 := by omega
      rcases heq with rfl | rfl | rfl <;> norm_num at hp3
    have h4_31 : 31 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_29 h34) (by decide) h4o
    have h5_37 : 37 ≤ p5 := by
      have h5_33 := odd_ge_of_gt (lt_of_le_of_lt h4_31 h45) (by decide) h5o
      by_contra hlt
      have heq : p5 = 33 ∨ p5 = 35 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp5
    have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
    have hr1 := ratio_step (by decide : 1 ≤ 7) hp0.one_lt.le (by omega) hr0
    have hr2 := ratio_step (by decide : 1 ≤ 11) hp1.one_lt.le (by omega) hr1
    have hr3 := ratio_step (by decide : 1 ≤ 19) hp2.one_lt.le (by omega) hr2
    have hr4 := ratio_step (by decide : 1 ≤ 29) hp3.one_lt.le h3_29 hr3
    have hr5 := ratio_step (by decide : 1 ≤ 31) hp4.one_lt.le h4_31 hr4
    have hr6 := ratio_step (by decide : 1 ≤ 37) hp5.one_lt.le h5_37 hr5
    have hrat : (6 * 10 * 18 * 28 * 30 * 36) * (∏ p ∈ b.primeFactors, p) ≤
        (7 * 11 * 19 * 29 * 31 * 37) * (∏ p ∈ b.primeFactors, (p - 1)) := by
      have hP_rev : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))) := by
        rw [hP_eq]; ring
      have hQ_rev : (∏ p ∈ b.primeFactors, (p - 1)) =
          (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))) := by
        rw [hQ_eq]; ring
      rw [hP_rev, hQ_rev]
      linarith only [hr6]
    exact elim_ratio hP_pos hrat hup (by norm_num)
  · have hp2_ne19 : p2 ≠ 19 := by rintro rfl; exact h19 h2d
    have h2_23 : 23 ≤ p2 := by
      by_contra hlt
      have heq21 : p2 = 21 := by omega
      rw [heq21] at hp2; norm_num at hp2
    have h3_29 : 29 ≤ p3 := by
      by_contra hlt
      have heq : p3 = 25 ∨ p3 = 27 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp3
    have h4_31 : 31 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_29 h34) (by decide) h4o
    have h5_37 : 37 ≤ p5 := by
      have h5_33 := odd_ge_of_gt (lt_of_le_of_lt h4_31 h45) (by decide) h5o
      by_contra hlt
      have heq : p5 = 33 ∨ p5 = 35 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp5
    have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
    have hr1 := ratio_step (by decide : 1 ≤ 7) hp0.one_lt.le (by omega) hr0
    have hr2 := ratio_step (by decide : 1 ≤ 11) hp1.one_lt.le (by omega) hr1
    have hr3 := ratio_step (by decide : 1 ≤ 23) hp2.one_lt.le h2_23 hr2
    have hr4 := ratio_step (by decide : 1 ≤ 29) hp3.one_lt.le h3_29 hr3
    have hr5 := ratio_step (by decide : 1 ≤ 31) hp4.one_lt.le h4_31 hr4
    have hr6 := ratio_step (by decide : 1 ≤ 37) hp5.one_lt.le h5_37 hr5
    have hrat : (6 * 10 * 22 * 28 * 30 * 36) * (∏ p ∈ b.primeFactors, p) ≤
        (7 * 11 * 23 * 29 * 31 * 37) * (∏ p ∈ b.primeFactors, (p - 1)) := by
      have hP_rev : (∏ p ∈ b.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))) := by
        rw [hP_eq]; ring
      have hQ_rev : (∏ p ∈ b.primeFactors, (p - 1)) =
          (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))) := by
        rw [hQ_eq]; ring
      rw [hP_rev, hQ_rev]
      linarith only [hr6]
    exact elim_ratio hP_pos hrat hup (by norm_num)

private lemma omega7_small_primes {b : ℕ} (hb0 : b ≠ 0) (hodd : Odd b) (hb3 : ¬ 3 ∣ b)
    (hb5 : ¬ 5 ∣ b) (hb7 : 7 ∣ b) (hc7 : b.primeFactors.card = 7)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    11 ∣ b ∨ 13 ∣ b ∨ (17 ∣ b ∧ 19 ∣ b) := by
  by_contra hnone
  have hn11 : ¬ 11 ∣ b := fun h => hnone (Or.inl h)
  have hn13 : ¬ 13 ∣ b := fun h => hnone (Or.inr (Or.inl h))
  have hn17_19 : ¬ (17 ∣ b ∧ 19 ∣ b) := fun h => hnone (Or.inr (Or.inr h))
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by decide : 1 < 7) (Nat.le_of_dvd hb_pos hb7)
  have hup := upper_prod_ratio hb_gt1 heq
  set L := b.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 7 := by rw [Finset.length_sort, hc7]
  have hnd : L.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := b.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ 7 ≤ x ∧ x % 2 = 1 ∧ x ∣ b :=
    sorted_mem_props hodd hb3 hb5
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  obtain ⟨hp0, h0_7, _, _⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, h1d⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, h2d⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3o, _⟩ := hmem p3 (by simp)
  obtain ⟨hp4, _, h4o, _⟩ := hmem p4 (by simp)
  obtain ⟨hp5, _, h5o, _⟩ := hmem p5 (by simp)
  obtain ⟨hp6, _, h6o, _⟩ := hmem p6 (by simp)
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
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2).2).2).1 (by simp [h]))
  have hpf_to : b.primeFactors = ([p0, p1, p2, p3, p4, p5, p6] : List ℕ).toFinset := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    exact congrArg List.toFinset hL
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ b.primeFactors, p) = p0 * (p1 * (p2 * (p3 * (p4 * (p5 * p6))))) := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, id x = _
    rw [hL, prod_toFinset_of_nodup hnd id]
    simp
  have hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
      (p0 - 1) * ((p1 - 1) * ((p2 - 1) * ((p3 - 1) * ((p4 - 1) * ((p5 - 1) * (p6 - 1)))))) := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, (x - 1) = _
    rw [hL, prod_toFinset_of_nodup hnd (fun q => q - 1)]
    simp
  have h7_mem : 7 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb7, hb0⟩
  have hp0_eq : p0 = 7 := by
    rw [hpf_to] at h7_mem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h7_mem
    rcases h7_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; linarith only [h01, h0_7]
    · exfalso; linarith only [h01, h12, h0_7]
    · exfalso; linarith only [h01, h12, h23, h0_7]
    · exfalso; linarith only [h01, h12, h23, h34, h0_7]
    · exfalso; linarith only [h01, h12, h23, h34, h45, h0_7]
    · exfalso; linarith only [h01, h12, h23, h34, h45, h56, h0_7]
  have hp1_ne11 : p1 ≠ 11 := by rintro rfl; exact hn11 h1d
  have hp1_ne13 : p1 ≠ 13 := by rintro rfl; exact hn13 h1d
  have h1_17 : 17 ≤ p1 := by
    by_contra hlt
    have heq : p1 = 9 ∨ p1 = 15 := by omega
    rcases heq with rfl | rfl <;> norm_num at hp1
  by_cases h17 : 17 ∣ b
  · have h17_mem : 17 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17, hb0⟩
    have hp1_eq : p1 = 17 := by
      rw [hpf_to] at h17_mem
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h17_mem
      rcases h17_mem with h | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; linarith only [h, hp0_eq]
      · rfl
      · exfalso; linarith only [h1_17, h12]
      · exfalso; linarith only [h1_17, h12, h23]
      · exfalso; linarith only [h1_17, h12, h23, h34]
      · exfalso; linarith only [h1_17, h12, h23, h34, h45]
      · exfalso; linarith only [h1_17, h12, h23, h34, h45, h56]
    have hn19 : ¬ 19 ∣ b := fun h19 => hn17_19 ⟨h17, h19⟩
    have hp2_ne19 : p2 ≠ 19 := by rintro rfl; exact hn19 h2d
    have h2_23 : 23 ≤ p2 := by
      have : 17 < p2 := by rw [← hp1_eq]; exact h12
      by_contra hlt
      have heq21 : p2 = 21 := by omega
      rw [heq21] at hp2; norm_num at hp2
    have h3_29 : 29 ≤ p3 := by
      by_contra hlt
      have heq : p3 = 25 ∨ p3 = 27 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp3
    have h4_31 : 31 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_29 h34) (by decide) h4o
    have h5_37 : 37 ≤ p5 := by
      have h5_33 := odd_ge_of_gt (lt_of_le_of_lt h4_31 h45) (by decide) h5o
      by_contra hlt
      have heq : p5 = 33 ∨ p5 = 35 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp5
    have h6_41 : 41 ≤ p6 := by
      have h6_39 := odd_ge_of_gt (lt_of_le_of_lt h5_37 h56) (by decide) h6o
      by_contra hlt
      have heq39 : p6 = 39 := by omega
      rw [heq39] at hp6; norm_num at hp6
    have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
    have hr1 := ratio_step (by decide : 1 ≤ 7) hp0.one_lt.le (by omega) hr0
    have hr2 := ratio_step (by decide : 1 ≤ 17) hp1.one_lt.le (by omega) hr1
    have hr3 := ratio_step (by decide : 1 ≤ 23) hp2.one_lt.le h2_23 hr2
    have hr4 := ratio_step (by decide : 1 ≤ 29) hp3.one_lt.le h3_29 hr3
    have hr5 := ratio_step (by decide : 1 ≤ 31) hp4.one_lt.le h4_31 hr4
    have hr6 := ratio_step (by decide : 1 ≤ 37) hp5.one_lt.le h5_37 hr5
    have hr7 := ratio_step (by decide : 1 ≤ 41) hp6.one_lt.le h6_41 hr6
    have hrat : (6 * 16 * 22 * 28 * 30 * 36 * 40) * (∏ p ∈ b.primeFactors, p) ≤
        (7 * 17 * 23 * 29 * 31 * 37 * 41) * (∏ p ∈ b.primeFactors, (p - 1)) := by
      have hP_rev : (∏ p ∈ b.primeFactors, p) = p6 * (p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1)))))) := by
        rw [hP_eq]; ring
      have hQ_rev : (∏ p ∈ b.primeFactors, (p - 1)) =
          (p6 - 1) * ((p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))))) := by
        rw [hQ_eq]; ring
      rw [hP_rev, hQ_rev]
      linarith only [hr7]
    exact elim_ratio hP_pos hrat hup (by norm_num)
  · have hp1_ne17 : p1 ≠ 17 := by rintro rfl; exact h17 h1d
    have h1_19 : 19 ≤ p1 := by omega
    have h2_23 : 23 ≤ p2 := by
      by_contra hlt
      have heq21 : p2 = 21 := by omega
      rw [heq21] at hp2; norm_num at hp2
    have h3_29 : 29 ≤ p3 := by
      by_contra hlt
      have heq : p3 = 25 ∨ p3 = 27 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp3
    have h4_31 : 31 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_29 h34) (by decide) h4o
    have h5_37 : 37 ≤ p5 := by
      have h5_33 := odd_ge_of_gt (lt_of_le_of_lt h4_31 h45) (by decide) h5o
      by_contra hlt
      have heq : p5 = 33 ∨ p5 = 35 := by omega
      rcases heq with rfl | rfl <;> norm_num at hp5
    have h6_41 : 41 ≤ p6 := by
      have h6_39 := odd_ge_of_gt (lt_of_le_of_lt h5_37 h56) (by decide) h6o
      by_contra hlt
      have heq39 : p6 = 39 := by omega
      rw [heq39] at hp6; norm_num at hp6
    have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
    have hr1 := ratio_step (by decide : 1 ≤ 7) hp0.one_lt.le (by omega) hr0
    have hr2 := ratio_step (by decide : 1 ≤ 19) hp1.one_lt.le h1_19 hr1
    have hr3 := ratio_step (by decide : 1 ≤ 23) hp2.one_lt.le h2_23 hr2
    have hr4 := ratio_step (by decide : 1 ≤ 29) hp3.one_lt.le h3_29 hr3
    have hr5 := ratio_step (by decide : 1 ≤ 31) hp4.one_lt.le h4_31 hr4
    have hr6 := ratio_step (by decide : 1 ≤ 37) hp5.one_lt.le h5_37 hr5
    have hr7 := ratio_step (by decide : 1 ≤ 41) hp6.one_lt.le h6_41 hr6
    have hrat : (6 * 18 * 22 * 28 * 30 * 36 * 40) * (∏ p ∈ b.primeFactors, p) ≤
        (7 * 19 * 23 * 29 * 31 * 37 * 41) * (∏ p ∈ b.primeFactors, (p - 1)) := by
      have hP_rev : (∏ p ∈ b.primeFactors, p) = p6 * (p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1)))))) := by
        rw [hP_eq]; ring
      have hQ_rev : (∏ p ∈ b.primeFactors, (p - 1)) =
          (p6 - 1) * ((p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))))) := by
        rw [hQ_eq]; ring
      rw [hP_rev, hQ_rev]
      linarith only [hr7]
    exact elim_ratio hP_pos hrat hup (by norm_num)

/-- Six-prime-factor cofactors in `¬ 3 ∣ b`, `¬ 5 ∣ b`, `7 ∣ b`: forces `49 ∣ b`, small-prime
membership, square factors for `p ∈ {11, 13, 17, 19, 23, 29, 31}`, and congruence obstructions. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 6 → 49 ∣ b →
    (11 ∣ b ∨ (13 ∣ b ∧ 17 ∣ b)) →
    (11 ∣ b → 13 ∣ b ∨ 17 ∣ b ∨ (19 ∣ b ∧ 23 ∣ b)) →
    (11 ∣ b → 121 ∣ b) → (13 ∣ b → 169 ∣ b) → (17 ∣ b → 289 ∣ b) →
    (19 ∣ b → 361 ∣ b) → (23 ∣ b → 529 ∣ b) → (29 ∣ b → 841 ∣ b) → (31 ∣ b → 961 ∣ b) →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 17 ∣ sigma 1 (b ^ 2) → ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) →
    ¬ 67 ∣ sigma 1 (b ^ 2) → ¬ 307 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

/-- Seven-prime-factor cofactors in `¬ 3 ∣ b`, `¬ 5 ∣ b`, `7 ∣ b`: forces `49 ∣ b`,
`11 ∣ b ∨ 13 ∣ b ∨ (17 ∣ b ∧ 19 ∣ b)`, square factors, and congruence obstructions. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 7 → 49 ∣ b →
    (11 ∣ b ∨ 13 ∣ b ∨ (17 ∣ b ∧ 19 ∣ b)) →
    (11 ∣ b → 121 ∣ b) → (13 ∣ b → 169 ∣ b) → (17 ∣ b → 289 ∣ b) →
    (19 ∣ b → 361 ∣ b) → (23 ∣ b → 529 ∣ b) → (29 ∣ b → 841 ∣ b) → (31 ∣ b → 961 ∣ b) →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 17 ∣ sigma 1 (b ^ 2) → ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) →
    ¬ 67 ∣ sigma 1 (b ^ 2) → ¬ 307 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 b hodd hb3 hb5 hcard h7 hs3 hs5 hs7 hs4 heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hs17 := not_dvd_sigma_mod 17 5 hb0 (by decide) (by decide) heq (by decide)
  have hs19 := not_dvd_sigma_mod 19 5 hb0 (by decide) (by decide) heq (by decide)
  have hs31 := not_dvd_sigma_mod 31 5 hb0 (by decide) (by decide) heq (by decide)
  have hs67 := not_dvd_sigma_mod 67 7 hb0 (by decide) (by decide) heq (by decide)
  have hs307 := not_dvd_sigma_mod 307 9 hb0 (by decide) (by decide) heq (by decide)
  have h49 : 49 ∣ b := by
    have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 7) h7 hs3 ⟨19, by decide⟩
    norm_num at this; exact this
  have h11_sq : 11 ∣ b → 121 ∣ b := fun h => by
    have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 11) h hs7 ⟨19, by decide⟩
    norm_num at this; exact this
  have h13_sq : 13 ∣ b → 169 ∣ b := fun h => by
    have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 13) h hs3 ⟨61, by decide⟩
    norm_num at this; exact this
  have h17_sq : 17 ∣ b → 289 ∣ b := fun h => by
    have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 17) h hs307 ⟨1, by decide⟩
    norm_num at this; exact this
  have h19_sq : 19 ∣ b → 361 ∣ b := fun h => by
    have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 19) h hs3 ⟨127, by decide⟩
    norm_num at this; exact this
  have h23_sq : 23 ∣ b → 529 ∣ b := fun h => by
    have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 23) h hs7 ⟨79, by decide⟩
    norm_num at this; exact this
  have h29_sq : 29 ∣ b → 841 ∣ b := fun h => by
    have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 29) h hs67 ⟨13, by decide⟩
    norm_num at this; exact this
  have h31_sq : 31 ∣ b → 961 ∣ b := fun h => by
    have := sq_dvd_of_prime_dvd hb0 (by decide : Nat.Prime 31) h hs3 ⟨331, by decide⟩
    norm_num at this; exact this
  rcases hcard with hc6 | hc7
  · have h6a := omega6_small_primes hb0 hodd hb3 hb5 h7 hc6 heq
    have h6b : 11 ∣ b → 13 ∣ b ∨ 17 ∣ b ∨ (19 ∣ b ∧ 23 ∣ b) := fun h11 =>
      omega6_eleven_small_primes hb0 hodd hb3 hb5 h7 h11 hc6 heq
    exact h1 b hodd hb3 hb5 hc6 h49 h6a h6b h11_sq h13_sq h17_sq h19_sq h23_sq h29_sq h31_sq
      hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs4 heq
  · have h7a := omega7_small_primes hb0 hodd hb3 hb5 h7 hc7 heq
    exact h2 b hodd hb3 hb5 hc7 h49 h7a h11_sq h13_sq h17_sq h19_sq h23_sq h29_sq h31_sq
      hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs4 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
