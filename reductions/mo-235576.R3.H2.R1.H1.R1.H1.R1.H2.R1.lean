import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Congruence obstructions and small-prime forcing for `¬ 3 ∣ b`, `¬ 5 ∣ b`, `5 ≤ ω(b)`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1.H2`:
For `Odd b` with `¬ 3 ∣ b`, `¬ 5 ∣ b`, `5 ≤ b.primeFactors.card`, and `b ^ 2 - 1 = 2 * (σ(b ^ 2) - b ^ 2)`:
1. Proves the modular obstructions on `σ(b ^ 2)`:
   `¬ 3 ∣ σ(b ^ 2)`, `¬ 5 ∣ σ(b ^ 2)`, `¬ 7 ∣ σ(b ^ 2)`, and `σ(b ^ 2) % 4 = 1`.
2. Deduces the strict product bound `3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p)`.
3. For `b.primeFactors.card ∈ {5, 6, 7}`, forces `7 ∣ b`
   (since `(11/10)(13/12)(17/16)(19/18)(23/22)(29/28)(31/30) = 1363459 / 911680 < 3 / 2`).
4. For `b.primeFactors.card = 5`, forces `7 ∣ b`, `11 ∣ b`, and either `13 ∣ b` or
   `b.primeFactors = {7, 11, 17, 19, 23}`.
5. Splits into three subproblems carrying the modular invariants:
   - `H1`: `b.primeFactors.card = 5`, `7 ∣ b`, `11 ∣ b`, and `13 ∣ b ∨ b.primeFactors = {7, 11, 17, 19, 23}`;
   - `H2`: `(b.primeFactors.card = 6 ∨ b.primeFactors.card = 7)` and `7 ∣ b`;
   - `H3`: `8 ≤ b.primeFactors.card`.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩
  simpa using Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hmem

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
  have h1_b2 : 1 ≤ 3 * b ^ 2 :=
    le_trans (by decide : 1 ≤ 3) (Nat.le_mul_of_pos_right 3 (pow_pos hb_pos 2))
  have hdiff : Q * (3 * b ^ 2 - 1) + Q = 3 * Q * b ^ 2 := by
    zify [h1_b2]
    ring
  linarith only [h1, hge_b, hdiff, hQ_lt_b2]

private lemma not_dvd_sigma_three {b : ℕ} (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    ¬ 3 ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  rw [hk] at heq
  have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0)
  omega

private lemma not_dvd_sigma_five {b : ℕ} (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    ¬ 5 ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0)
    omega
  have h3b : 3 * b ^ 2 = 1 + 5 * (2 * k) := by
    rw [hk] at heq; zify [h3b1] at heq ⊢; linarith only [heq]
  have hmod1 : (3 * b ^ 2) % 5 = 1 := by
    rw [h3b, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide : 1 < 5)]
  have hdiv : 3 * b ^ 2 =
      3 * (b % 5) ^ 2 + 5 * (3 * 5 * (b / 5) ^ 2 + 6 * (b / 5) * (b % 5)) := by
    conv_lhs => rw [← Nat.div_add_mod b 5]
    ring
  have hmod2 : (3 * b ^ 2) % 5 = (3 * (b % 5) ^ 2) % 5 := by rw [hdiv, Nat.add_mul_mod_self_left]
  have hno : ∀ r ∈ Finset.range 5, (3 * r ^ 2) % 5 ≠ 1 := by decide
  exact hno (b % 5) (Finset.mem_range.mpr (Nat.mod_lt b (by decide))) (hmod2.symm.trans hmod1)

private lemma not_dvd_sigma_seven {b : ℕ} (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    ¬ 7 ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0)
    omega
  have h3b : 3 * b ^ 2 = 1 + 7 * (2 * k) := by
    rw [hk] at heq; zify [h3b1] at heq ⊢; linarith only [heq]
  have hmod1 : (3 * b ^ 2) % 7 = 1 := by
    rw [h3b, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide : 1 < 7)]
  have hdiv : 3 * b ^ 2 =
      3 * (b % 7) ^ 2 + 7 * (3 * 7 * (b / 7) ^ 2 + 6 * (b / 7) * (b % 7)) := by
    conv_lhs => rw [← Nat.div_add_mod b 7]
    ring
  have hmod2 : (3 * b ^ 2) % 7 = (3 * (b % 7) ^ 2) % 7 := by rw [hdiv, Nat.add_mul_mod_self_left]
  have hno : ∀ r ∈ Finset.range 7, (3 * r ^ 2) % 7 ≠ 1 := by decide
  exact hno (b % 7) (Finset.mem_range.mpr (Nat.mod_lt b (by decide))) (hmod2.symm.trans hmod1)

private lemma sigma_mod_four {b : ℕ} (hodd : Odd b) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    sigma 1 (b ^ 2) % 4 = 1 := by
  obtain ⟨k, rfl⟩ := hodd
  have heven : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (t + t + 1), by ring⟩
    · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
  obtain ⟨t, ht⟩ := heven
  have hsq : (2 * k + 1) ^ 2 = 8 * t + 1 := by
    calc (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      _ = 4 * (2 * t) + 1 := by rw [ht]
      _ = 8 * t + 1 := by ring
  rw [hsq] at heq ⊢
  have h24 : 3 * (8 * t + 1) - 1 = 24 * t + 2 := by omega
  rw [h24] at heq
  omega

private lemma elim_no7_card567 {b : ℕ} (_hb : 1 < b) (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (hodd : ∀ p ∈ b.primeFactors, p % 2 = 1) (hge11 : ∀ p ∈ b.primeFactors, 11 ≤ p)
    (hc : b.primeFactors.card = 5 ∨ b.primeFactors.card = 6 ∨ b.primeFactors.card = 7) : False := by
  set L := b.primeFactors.sort (· ≤ ·)
  have hnd : L.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := b.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ x % 2 = 1 ∧ 11 ≤ x := fun x hx => by
    have hx' : x ∈ b.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp hx
    exact ⟨Nat.prime_of_mem_primeFactors hx', hodd x hx', hge11 x hx'⟩
  have hlen : L.length = b.primeFactors.card := Finset.length_sort _
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  rcases hc with hc5 | hc6 | hc7
  · rw [hc5] at hlen
    rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;>
      rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;> try omega
    obtain ⟨hp0, h0o, h0_11⟩ := hmem p0 (by simp)
    obtain ⟨hp1, h1o, _⟩ := hmem p1 (by simp)
    obtain ⟨hp2, h2o, _⟩ := hmem p2 (by simp)
    obtain ⟨hp3, h3o, _⟩ := hmem p3 (by simp)
    obtain ⟨hp4, h4o, _⟩ := hmem p4 (by simp)
    have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
      (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
    have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
    have h23 : p2 < p3 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
    have h34 : p3 < p4 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
        (List.pairwise_cons.mp hsorted).2).2).2).1 p4 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
        (List.nodup_cons.mp hnd).2).2).2).1 (by simp [h]))
    have h1_13 : 13 ≤ p1 := by
      have h12' : 12 ≤ p1 := by omega
      by_contra hlt; have heq : p1 = 12 := by omega
      rw [heq] at hp1; norm_num at hp1
    have h2_17 : 17 ≤ p2 := by
      by_contra hlt
      have : p2 = 14 ∨ p2 = 15 ∨ p2 = 16 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hp2
    have h3_19 : 19 ≤ p3 := by
      by_contra hlt
      have heq : p3 = 18 := by omega
      rw [heq] at hp3; norm_num at hp3
    have h4_23 : 23 ≤ p4 := by
      by_contra hlt
      have : p4 = 20 ∨ p4 = 21 ∨ p4 = 22 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hp4
    have hpf : b.primeFactors = {p0, p1, p2, p3, p4} := by
      rw [← b.primeFactors.sort_toFinset (· ≤ ·)]; change L.toFinset = _; rw [hL]; ext x; simp
    have hP_eq : (∏ p ∈ b.primeFactors, p) = p0 * p1 * p2 * p3 * p4 := by
      rw [hpf, Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
        (h01.trans (h12.trans (h23.trans h34))).ne]),
        Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]),
        Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne]),
        Finset.prod_insert (by simp [h34.ne]), Finset.prod_singleton]; ring
    have hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) = (p0 - 1) * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) := by
      rw [hpf, Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
        (h01.trans (h12.trans (h23.trans h34))).ne]),
        Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]),
        Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne]),
        Finset.prod_insert (by simp [h34.ne]), Finset.prod_singleton]; ring
    have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
    have hr1 := ratio_step (by decide : 1 ≤ 11) hp0.one_lt.le h0_11 hr0
    have hr2 := ratio_step (by decide : 1 ≤ 13) hp1.one_lt.le h1_13 hr1
    have hr3 := ratio_step (by decide : 1 ≤ 17) hp2.one_lt.le h2_17 hr2
    have hr4 := ratio_step (by decide : 1 ≤ 19) hp3.one_lt.le h3_19 hr3
    have hr5 := ratio_step (by decide : 1 ≤ 23) hp4.one_lt.le h4_23 hr4
    have hrat : (10 * 12 * 16 * 18 * 22) * (∏ p ∈ b.primeFactors, p) ≤
        (11 * 13 * 17 * 19 * 23) * (∏ p ∈ b.primeFactors, (p - 1)) := by
      rw [hP_eq, hQ_eq]; linarith only [hr5]
    exact elim_ratio hP_pos hrat hup (by norm_num)
  · rw [hc6] at hlen
    rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | _⟩⟩⟩⟩⟩⟩ <;>
      rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;> try omega
    obtain ⟨hp0, _, h0_11⟩ := hmem p0 (by simp)
    obtain ⟨hp1, _, _⟩ := hmem p1 (by simp)
    obtain ⟨hp2, _, _⟩ := hmem p2 (by simp)
    obtain ⟨hp3, _, _⟩ := hmem p3 (by simp)
    obtain ⟨hp4, _, _⟩ := hmem p4 (by simp)
    obtain ⟨hp5, _, _⟩ := hmem p5 (by simp)
    have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
      (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
    have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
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
    have h1_13 : 13 ≤ p1 := by
      by_contra hlt; have heq : p1 = 12 := by omega
      rw [heq] at hp1; norm_num at hp1
    have h2_17 : 17 ≤ p2 := by
      by_contra hlt
      have : p2 = 14 ∨ p2 = 15 ∨ p2 = 16 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hp2
    have h3_19 : 19 ≤ p3 := by
      by_contra hlt; have heq : p3 = 18 := by omega
      rw [heq] at hp3; norm_num at hp3
    have h4_23 : 23 ≤ p4 := by
      by_contra hlt
      have : p4 = 20 ∨ p4 = 21 ∨ p4 = 22 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hp4
    have h5_29 : 29 ≤ p5 := by
      by_contra hlt
      have : p5 = 24 ∨ p5 = 25 ∨ p5 = 26 ∨ p5 = 27 ∨ p5 = 28 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp5
    have hpf : b.primeFactors = {p0, p1, p2, p3, p4, p5} := by
      rw [← b.primeFactors.sort_toFinset (· ≤ ·)]; change L.toFinset = _; rw [hL]; ext x; simp
    have hP_eq : (∏ p ∈ b.primeFactors, p) = p0 * p1 * p2 * p3 * p4 * p5 := by
      rw [hpf, Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
        (h01.trans (h12.trans (h23.trans h34))).ne, (h01.trans (h12.trans (h23.trans (h34.trans h45)))).ne]),
        Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne,
          (h12.trans (h23.trans (h34.trans h45))).ne]),
        Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne, (h23.trans (h34.trans h45)).ne]),
        Finset.prod_insert (by simp [h34.ne, (h34.trans h45).ne]),
        Finset.prod_insert (by simp [h45.ne]), Finset.prod_singleton]; ring
    have hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
        (p0 - 1) * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) := by
      rw [hpf, Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
        (h01.trans (h12.trans (h23.trans h34))).ne, (h01.trans (h12.trans (h23.trans (h34.trans h45)))).ne]),
        Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne,
          (h12.trans (h23.trans (h34.trans h45))).ne]),
        Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne, (h23.trans (h34.trans h45)).ne]),
        Finset.prod_insert (by simp [h34.ne, (h34.trans h45).ne]),
        Finset.prod_insert (by simp [h45.ne]), Finset.prod_singleton]; ring
    have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
    have hr1 := ratio_step (by decide : 1 ≤ 11) hp0.one_lt.le h0_11 hr0
    have hr2 := ratio_step (by decide : 1 ≤ 13) hp1.one_lt.le h1_13 hr1
    have hr3 := ratio_step (by decide : 1 ≤ 17) hp2.one_lt.le h2_17 hr2
    have hr4 := ratio_step (by decide : 1 ≤ 19) hp3.one_lt.le h3_19 hr3
    have hr5 := ratio_step (by decide : 1 ≤ 23) hp4.one_lt.le h4_23 hr4
    have hr6 := ratio_step (by decide : 1 ≤ 29) hp5.one_lt.le h5_29 hr5
    have hrat : (10 * 12 * 16 * 18 * 22 * 28) * (∏ p ∈ b.primeFactors, p) ≤
        (11 * 13 * 17 * 19 * 23 * 29) * (∏ p ∈ b.primeFactors, (p - 1)) := by
      rw [hP_eq, hQ_eq]; linarith only [hr6]
    exact elim_ratio hP_pos hrat hup (by norm_num)
  · rw [hc7] at hlen
    rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;> try omega
    obtain ⟨hp0, _, h0_11⟩ := hmem p0 (by simp)
    obtain ⟨hp1, _, _⟩ := hmem p1 (by simp)
    obtain ⟨hp2, _, _⟩ := hmem p2 (by simp)
    obtain ⟨hp3, _, _⟩ := hmem p3 (by simp)
    obtain ⟨hp4, _, _⟩ := hmem p4 (by simp)
    obtain ⟨hp5, _, _⟩ := hmem p5 (by simp)
    obtain ⟨hp6, _, _⟩ := hmem p6 (by simp)
    have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
      (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
    have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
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
    have h1_13 : 13 ≤ p1 := by
      by_contra hlt; have heq : p1 = 12 := by omega
      rw [heq] at hp1; norm_num at hp1
    have h2_17 : 17 ≤ p2 := by
      by_contra hlt
      have : p2 = 14 ∨ p2 = 15 ∨ p2 = 16 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hp2
    have h3_19 : 19 ≤ p3 := by
      by_contra hlt; have heq : p3 = 18 := by omega
      rw [heq] at hp3; norm_num at hp3
    have h4_23 : 23 ≤ p4 := by
      by_contra hlt
      have : p4 = 20 ∨ p4 = 21 ∨ p4 = 22 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hp4
    have h5_29 : 29 ≤ p5 := by
      by_contra hlt
      have : p5 = 24 ∨ p5 = 25 ∨ p5 = 26 ∨ p5 = 27 ∨ p5 = 28 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp5
    have h6_31 : 31 ≤ p6 := by
      by_contra hlt; have heq : p6 = 30 := by omega
      rw [heq] at hp6; norm_num at hp6
    have hpf : b.primeFactors = {p0, p1, p2, p3, p4, p5, p6} := by
      rw [← b.primeFactors.sort_toFinset (· ≤ ·)]; change L.toFinset = _; rw [hL]; ext x; simp
    have hP_eq : (∏ p ∈ b.primeFactors, p) = p0 * p1 * p2 * p3 * p4 * p5 * p6 := by
      rw [hpf, Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
        (h01.trans (h12.trans (h23.trans h34))).ne, (h01.trans (h12.trans (h23.trans (h34.trans h45)))).ne,
        (h01.trans (h12.trans (h23.trans (h34.trans (h45.trans h56))))).ne]),
        Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne,
          (h12.trans (h23.trans (h34.trans h45))).ne, (h12.trans (h23.trans (h34.trans (h45.trans h56)))).ne]),
        Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne, (h23.trans (h34.trans h45)).ne,
          (h23.trans (h34.trans (h45.trans h56))).ne]),
        Finset.prod_insert (by simp [h34.ne, (h34.trans h45).ne, (h34.trans (h45.trans h56)).ne]),
        Finset.prod_insert (by simp [h45.ne, (h45.trans h56).ne]),
        Finset.prod_insert (by simp [h56.ne]), Finset.prod_singleton]; ring
    have hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) =
        (p0 - 1) * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) := by
      rw [hpf, Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
        (h01.trans (h12.trans (h23.trans h34))).ne, (h01.trans (h12.trans (h23.trans (h34.trans h45)))).ne,
        (h01.trans (h12.trans (h23.trans (h34.trans (h45.trans h56))))).ne]),
        Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne,
          (h12.trans (h23.trans (h34.trans h45))).ne, (h12.trans (h23.trans (h34.trans (h45.trans h56)))).ne]),
        Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne, (h23.trans (h34.trans h45)).ne,
          (h23.trans (h34.trans (h45.trans h56))).ne]),
        Finset.prod_insert (by simp [h34.ne, (h34.trans h45).ne, (h34.trans (h45.trans h56)).ne]),
        Finset.prod_insert (by simp [h45.ne, (h45.trans h56).ne]),
        Finset.prod_insert (by simp [h56.ne]), Finset.prod_singleton]; ring
    have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
    have hr1 := ratio_step (by decide : 1 ≤ 11) hp0.one_lt.le h0_11 hr0
    have hr2 := ratio_step (by decide : 1 ≤ 13) hp1.one_lt.le h1_13 hr1
    have hr3 := ratio_step (by decide : 1 ≤ 17) hp2.one_lt.le h2_17 hr2
    have hr4 := ratio_step (by decide : 1 ≤ 19) hp3.one_lt.le h3_19 hr3
    have hr5 := ratio_step (by decide : 1 ≤ 23) hp4.one_lt.le h4_23 hr4
    have hr6 := ratio_step (by decide : 1 ≤ 29) hp5.one_lt.le h5_29 hr5
    have hr7 := ratio_step (by decide : 1 ≤ 31) hp6.one_lt.le h6_31 hr6
    have hrat : (10 * 12 * 16 * 18 * 22 * 28 * 30) * (∏ p ∈ b.primeFactors, p) ≤
        (11 * 13 * 17 * 19 * 23 * 29 * 31) * (∏ p ∈ b.primeFactors, (p - 1)) := by
      rw [hP_eq, hQ_eq]; linarith only [hr7]
    exact elim_ratio hP_pos hrat hup (by norm_num)

private lemma card5_structure {b : ℕ} (hb0 : b ≠ 0) (hc5 : b.primeFactors.card = 5)
    (hup : 3 * (∏ p ∈ b.primeFactors, (p - 1)) ≤ 2 * (∏ p ∈ b.primeFactors, p))
    (hge7 : ∀ p ∈ b.primeFactors, 7 ≤ p) (h7 : 7 ∣ b) :
    11 ∣ b ∧ (13 ∣ b ∨ b.primeFactors = {7, 11, 17, 19, 23}) := by
  set L := b.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 5 := by rw [Finset.length_sort, hc5]
  have hnd : L.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := b.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ 7 ≤ x ∧ x ∣ b := fun x hx => by
    have hx' : x ∈ b.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp hx
    exact ⟨Nat.prime_of_mem_primeFactors hx', hge7 x hx', Nat.dvd_of_mem_primeFactors hx'⟩
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;> try omega
  obtain ⟨hp0, h0_7, h0d⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1d⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2d⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3d⟩ := hmem p3 (by simp)
  obtain ⟨hp4, _, h4d⟩ := hmem p4 (by simp)
  have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp hsorted).2).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp hnd).2).2).2).1 (by simp [h]))
  have hpf : b.primeFactors = {p0, p1, p2, p3, p4} := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]; change L.toFinset = _; rw [hL]; ext x; simp
  have h7_mem : 7 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hb0⟩
  have hp0_eq : p0 = 7 := by
    rw [hpf] at h7_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h7_mem
    rcases h7_mem with rfl | rfl | rfl | rfl | rfl <;> omega
  subst hp0_eq
  have hP_pos : 0 < ∏ p ∈ b.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ b.primeFactors, p) = 7 * p1 * p2 * p3 * p4 := by
    rw [hpf, Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
      (h01.trans (h12.trans (h23.trans h34))).ne]),
      Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]),
      Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne]),
      Finset.prod_insert (by simp [h34.ne]), Finset.prod_singleton]; ring
  have hQ_eq : (∏ p ∈ b.primeFactors, (p - 1)) = (7 - 1) * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) := by
    rw [hpf, Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
      (h01.trans (h12.trans (h23.trans h34))).ne]),
      Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]),
      Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne]),
      Finset.prod_insert (by simp [h34.ne]), Finset.prod_singleton]; ring
  have h11 : 11 ∣ b := by
    by_contra hnot11
    have hp1_ne11 : p1 ≠ 11 := by rintro rfl; exact hnot11 h1d
    have h1_13 : 13 ≤ p1 := by
      by_contra hlt
      have : p1 = 8 ∨ p1 = 9 ∨ p1 = 10 ∨ p1 = 12 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> norm_num at hp1
    have h2_17 : 17 ≤ p2 := by
      by_contra hlt
      have : p2 = 14 ∨ p2 = 15 ∨ p2 = 16 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hp2
    have h3_19 : 19 ≤ p3 := by
      by_contra hlt; have heq : p3 = 18 := by omega
      rw [heq] at hp3; norm_num at hp3
    have h4_23 : 23 ≤ p4 := by
      by_contra hlt
      have : p4 = 20 ∨ p4 = 21 ∨ p4 = 22 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hp4
    have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
    have hr1 := ratio_step (by decide : 1 ≤ 7) hp0.one_lt.le (by decide) hr0
    have hr2 := ratio_step (by decide : 1 ≤ 13) hp1.one_lt.le h1_13 hr1
    have hr3 := ratio_step (by decide : 1 ≤ 17) hp2.one_lt.le h2_17 hr2
    have hr4 := ratio_step (by decide : 1 ≤ 19) hp3.one_lt.le h3_19 hr3
    have hr5 := ratio_step (by decide : 1 ≤ 23) hp4.one_lt.le h4_23 hr4
    have hrat : (6 * 12 * 16 * 18 * 22) * (∏ p ∈ b.primeFactors, p) ≤
        (7 * 13 * 17 * 19 * 23) * (∏ p ∈ b.primeFactors, (p - 1)) := by
      rw [hP_eq, hQ_eq]; linarith only [hr5]
    exact elim_ratio hP_pos hrat hup (by norm_num)
  refine ⟨h11, ?_⟩
  by_cases h13 : 13 ∣ b
  · exact Or.inl h13
  right
  have h11_mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hb0⟩
  have hp1_eq : p1 = 11 := by
    rw [hpf] at h11_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h11_mem
    rcases h11_mem with h | h | h | h | h
    · omega
    · exact h.symm
    · have : p1 = 8 ∨ p1 = 9 ∨ p1 = 10 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hp1
    · have : p1 = 8 ∨ p1 = 9 ∨ p1 = 10 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hp1
    · have : p1 = 8 ∨ p1 = 9 ∨ p1 = 10 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hp1
  subst hp1_eq
  have hp2_ne13 : p2 ≠ 13 := by rintro rfl; exact h13 h2d
  have h2_17 : 17 ≤ p2 := by
    by_contra hlt
    have : p2 = 12 ∨ p2 = 14 ∨ p2 = 15 ∨ p2 = 16 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num at hp2
  have hp2_eq : p2 = 17 := by
    by_contra hne17
    have h2_19 : 19 ≤ p2 := by
      by_contra hlt; have heq : p2 = 18 := by omega
      rw [heq] at hp2; norm_num at hp2
    have h3_23 : 23 ≤ p3 := by
      by_contra hlt
      have : p3 = 20 ∨ p3 = 21 ∨ p3 = 22 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hp3
    have h4_29 : 29 ≤ p4 := by
      by_contra hlt
      have : p4 = 24 ∨ p4 = 25 ∨ p4 = 26 ∨ p4 = 27 ∨ p4 = 28 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp4
    have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
    have hr1 := ratio_step (by decide : 1 ≤ 7) hp0.one_lt.le (by decide) hr0
    have hr2 := ratio_step (by decide : 1 ≤ 11) hp1.one_lt.le (by decide) hr1
    have hr3 := ratio_step (by decide : 1 ≤ 19) hp2.one_lt.le h2_19 hr2
    have hr4 := ratio_step (by decide : 1 ≤ 23) hp3.one_lt.le h3_23 hr3
    have hr5 := ratio_step (by decide : 1 ≤ 29) hp4.one_lt.le h4_29 hr4
    have hrat : (6 * 10 * 18 * 22 * 28) * (∏ p ∈ b.primeFactors, p) ≤
        (7 * 11 * 19 * 23 * 29) * (∏ p ∈ b.primeFactors, (p - 1)) := by
      rw [hP_eq, hQ_eq]; linarith only [hr5]
    exact elim_ratio hP_pos hrat hup (by norm_num)
  subst hp2_eq
  have h3_19 : 19 ≤ p3 := by
    by_contra hlt; have heq : p3 = 18 := by omega
    rw [heq] at hp3; norm_num at hp3
  have hp3_eq : p3 = 19 := by
    by_contra hne19
    have h3_23 : 23 ≤ p3 := by
      by_contra hlt
      have : p3 = 20 ∨ p3 = 21 ∨ p3 = 22 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hp3
    have h4_29 : 29 ≤ p4 := by
      by_contra hlt
      have : p4 = 24 ∨ p4 = 25 ∨ p4 = 26 ∨ p4 = 27 ∨ p4 = 28 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp4
    have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
    have hr1 := ratio_step (by decide : 1 ≤ 7) hp0.one_lt.le (by decide) hr0
    have hr2 := ratio_step (by decide : 1 ≤ 11) hp1.one_lt.le (by decide) hr1
    have hr3 := ratio_step (by decide : 1 ≤ 17) hp2.one_lt.le (by decide) hr2
    have hr4 := ratio_step (by decide : 1 ≤ 23) hp3.one_lt.le h3_23 hr3
    have hr5 := ratio_step (by decide : 1 ≤ 29) hp4.one_lt.le h4_29 hr4
    have hrat : (6 * 10 * 16 * 22 * 28) * (∏ p ∈ b.primeFactors, p) ≤
        (7 * 11 * 17 * 23 * 29) * (∏ p ∈ b.primeFactors, (p - 1)) := by
      rw [hP_eq, hQ_eq]; linarith only [hr5]
    exact elim_ratio hP_pos hrat hup (by norm_num)
  subst hp3_eq
  have h4_23 : 23 ≤ p4 := by
    by_contra hlt
    have : p4 = 20 ∨ p4 = 21 ∨ p4 = 22 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num at hp4
  have hp4_eq : p4 = 23 := by
    by_contra hne23
    have h4_29 : 29 ≤ p4 := by
      by_contra hlt
      have : p4 = 24 ∨ p4 = 25 ∨ p4 = 26 ∨ p4 = 27 ∨ p4 = 28 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp4
    have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
    have hr1 := ratio_step (by decide : 1 ≤ 7) hp0.one_lt.le (by decide) hr0
    have hr2 := ratio_step (by decide : 1 ≤ 11) hp1.one_lt.le (by decide) hr1
    have hr3 := ratio_step (by decide : 1 ≤ 17) hp2.one_lt.le (by decide) hr2
    have hr4 := ratio_step (by decide : 1 ≤ 19) hp3.one_lt.le (by decide) hr3
    have hr5 := ratio_step (by decide : 1 ≤ 29) hp4.one_lt.le h4_29 hr4
    have hrat : (6 * 10 * 16 * 18 * 28) * (∏ p ∈ b.primeFactors, p) ≤
        (7 * 11 * 17 * 19 * 29) * (∏ p ∈ b.primeFactors, (p - 1)) := by
      rw [hP_eq, hQ_eq]; linarith only [hr5]
    exact elim_ratio hP_pos hrat hup (by norm_num)
  subst hp4_eq
  exact hpf

/-- Five-prime-factor cofactors in `¬ 3 ∣ b`, `¬ 5 ∣ b`: forces `7 ∣ b`, `11 ∣ b`,
and `13 ∣ b ∨ b.primeFactors = {7, 11, 17, 19, 23}`, with congruence obstructions on `σ(b^2)`. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 5 →
    7 ∣ b → 11 ∣ b → (13 ∣ b ∨ b.primeFactors = {7, 11, 17, 19, 23}) →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

/-- Six- and seven-prime-factor cofactors in `¬ 3 ∣ b`, `¬ 5 ∣ b`: forces `7 ∣ b`
and congruence obstructions on `σ(b^2)`. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b →
    (b.primeFactors.card = 6 ∨ b.primeFactors.card = 7) → 7 ∣ b →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

/-- Cofactors in `¬ 3 ∣ b`, `¬ 5 ∣ b` with at least eight distinct prime factors. -/
def H3 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → 8 ≤ b.primeFactors.card →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 b hb_odd hb3 hb5 hcard heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb_odd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb_gt1 : 1 < b := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < b.primeFactors.card)
    exact lt_of_lt_of_le (Nat.prime_of_mem_primeFactors hp).one_lt
      (Nat.le_of_dvd hb_pos (Nat.dvd_of_mem_primeFactors hp))
  have h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 := by
    have hge := self_le_sigma_one (pow_ne_zero 2 hb0)
    have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb_pos
    omega
  have hs3 := not_dvd_sigma_three hb0 h2sig
  have hs5 := not_dvd_sigma_five hb0 h2sig
  have hs7 := not_dvd_sigma_seven hb0 h2sig
  have hs4 := sigma_mod_four hb_odd h2sig
  by_cases hc8 : 8 ≤ b.primeFactors.card
  · exact h3 b hb_odd hb3 hb5 hc8 hs3 hs5 hs7 hs4 h2sig
  have hup := upper_prod_ratio hb_gt1 h2sig
  have hodd_p : ∀ p ∈ b.primeFactors, p % 2 = 1 := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    rcases hpr.eq_two_or_odd with rfl | hpo
    · exact absurd (Nat.dvd_of_mem_primeFactors hp) (by
        intro h2d
        exact Nat.not_even_iff_odd.mpr hb_odd (even_iff_two_dvd.mpr h2d))
    · exact hpo
  have hge7 : ∀ p ∈ b.primeFactors, 7 ≤ p := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have h2p : 2 ≤ p := hpr.two_le
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have ho := hodd_p p hp
    by_contra hlt7
    have : p = 3 ∨ p = 5 := by omega
    rcases this with rfl | rfl
    · exact hb3 hpd
    · exact hb5 hpd
  have h7 : 7 ∣ b := by
    by_contra hnot7
    have hge11 : ∀ p ∈ b.primeFactors, 11 ≤ p := fun p hp => by
      have h7p := hge7 p hp
      have ho := hodd_p p hp
      have hp_ne7 : p ≠ 7 := by rintro rfl; exact hnot7 (Nat.dvd_of_mem_primeFactors hp)
      by_contra hlt11
      have heq9 : p = 9 := by omega
      have hpr := Nat.prime_of_mem_primeFactors hp
      rw [heq9] at hpr
      norm_num at hpr
    exact elim_no7_card567 hb_gt1 hup hodd_p hge11 (by omega)
  rcases (by omega : b.primeFactors.card = 5 ∨ (b.primeFactors.card = 6 ∨ b.primeFactors.card = 7)) with
    hc5 | hc67
  · obtain ⟨h11, h13_or⟩ := card5_structure hb0 hc5 hup hge7 h7
    exact h1 b hb_odd hb3 hb5 hc5 h7 h11 h13_or hs3 hs5 hs7 hs4 h2sig
  · exact h2 b hb_odd hb3 hb5 hc67 h7 hs3 hs5 hs7 hs4 h2sig

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1
