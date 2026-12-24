import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1
import Mathlib

/-!
# Prime-factor multiplicity bounds for `¬ 3 ∣ b`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1.H1`:
For `Odd b` with `¬ 3 ∣ b` and `b ^ 2 - 1 = 2 * (σ(b ^ 2) - b ^ 2)`:
1. Proves the multiplicative strict bound
   `(∏ p ∈ b.primeFactors, (p - 1)) * σ(b ^ 2) < (∏ p ∈ b.primeFactors, p) * b ^ 2`
   by strong induction on `b`.
2. Excludes all `2`-prime-factor numbers (`b.primeFactors.card = 2`) when `5 ∣ b`
   (since `(5 / 4) * (7 / 6) = 35 / 24 < 3 / 2`).
3. Excludes all `b` with `b.primeFactors.card ≤ 4` when `¬ 5 ∣ b`
   (since every prime factor is at least `7`, forcing at least four distinct primes
   `7, 11, 13, 17`, whose product ratio `(7/6)(11/10)(13/12)(17/16) = 17017 / 11520 < 3 / 2`).
4. Splits the remaining cases into:
   - `H1`: `5 ∣ b` and `3 ≤ b.primeFactors.card`;
   - `H2`: `¬ 5 ∣ b` and `5 ≤ b.primeFactors.card`.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1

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
      have hlt : ((p - 1) * sigma 1 (p ^ (2 * a))) * ((∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2)) <
          (p * p ^ (2 * a)) * ((∏ q ∈ m.primeFactors, q) * m ^ 2) :=
        lt_trans hmul hmul2
      rw [hpf, Finset.prod_insert hp_not_m, Finset.prod_insert hp_not_m, hnsq,
        isMultiplicative_sigma.map_mul_of_coprime hcop_sq]
      linarith

private lemma list_ratio_mul : ∀ (L B : List ℕ),
    (∀ x ∈ B, 1 ≤ x) →
    (∀ i : ℕ, (hi : i < L.length) → B[i]?.getD 0 ≤ L[i]) →
    L.length ≤ B.length →
    (B.map (· - 1)).prod * L.prod ≤ B.prod * (L.map (· - 1)).prod
  | [], [], _, _, _ => by simp
  | [], q :: qs, hB, _, _ => by
    simp only [List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one]
    have hq1 : 1 ≤ q := hB q List.mem_cons_self
    have hrest : (qs.map (· - 1)).prod ≤ qs.prod := by
      have h := list_ratio_mul [] qs (fun x hx => hB x (List.mem_cons_of_mem _ hx))
        (fun _ hi => by simp at hi) (by simp)
      simpa using h
    exact Nat.mul_le_mul (by omega) hrest
  | p :: ps, [], _, _, hlen => by
    simp at hlen
  | p :: ps, q :: qs, hB, hbound, hlen => by
    have hqp : q ≤ p := by
      have h0 := hbound 0 (by simp)
      simpa using h0
    have hq1 : 1 ≤ q := hB q List.mem_cons_self
    have hp1 : 1 ≤ p := le_trans hq1 hqp
    have hstep : (q - 1) * p ≤ q * (p - 1) := by
      zify [hq1, hp1]
      nlinarith
    have hrest := list_ratio_mul ps qs (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      (fun i hi => by
        have h := hbound (i + 1) (by simpa using Nat.succ_lt_succ hi)
        simpa using h)
      (by simpa using hlen)
    simp only [List.map_cons, List.prod_cons]
    calc ((q - 1) * (qs.map (· - 1)).prod) * (p * ps.prod)
        = ((q - 1) * p) * ((qs.map (· - 1)).prod * ps.prod) := by ring
      _ ≤ (q * (p - 1)) * (qs.prod * (ps.map (· - 1)).prod) :=
          Nat.mul_le_mul hstep hrest
      _ = (q * qs.prod) * ((p - 1) * (ps.map (· - 1)).prod) := by ring

private lemma sorted_primeFactors_ge_seven {b : ℕ} (hodd : Odd b) (h3 : ¬ 3 ∣ b) (h5 : ¬ 5 ∣ b)
    (hcard : b.primeFactors.card ≤ 4) :
    let L := b.primeFactors.sort (· ≤ ·)
    ∀ i : ℕ, (hi : i < L.length) → ([7, 11, 13, 17] : List ℕ)[i]?.getD 0 ≤ L[i] := by
  intro L i hi
  have hsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort b.primeFactors (· ≤ ·)
  have hnodup : L.Nodup := Finset.sort_nodup b.primeFactors (· ≤ ·)
  have hall : ∀ p ∈ L, p.Prime ∧ 7 ≤ p := by
    intro p hp
    have hmem : p ∈ b.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hmem
    have hpd : p ∣ b := Nat.dvd_of_mem_primeFactors hmem
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hpd)
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpd
    have hp5 : p ≠ 5 := by rintro rfl; exact h5 hpd
    have hp4 : p ≠ 4 := by rintro rfl; norm_num at hpr
    have hp6 : p ≠ 6 := by rintro rfl; norm_num at hpr
    have hge2 := hpr.two_le
    exact ⟨hpr, by omega⟩
  have hlen : L.length ≤ 4 := by
    simpa [L, Finset.length_sort] using hcard
  rcases L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | rest⟩⟩⟩⟩
  · simp at hi
  · have h0 := (hall p0 (by simp)).2
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simpa using h0
  · obtain ⟨_, h0ge⟩ := hall p0 (by simp)
    obtain ⟨h1p, _⟩ := hall p1 (by simp)
    have h01_le : p0 ≤ p1 := (List.pairwise_cons.mp hsorted).1 p1 (by simp)
    have h01_ne : p0 ≠ p1 := fun heq => (List.nodup_cons.mp hnodup).1 (by simp [heq])
    have h1ge11 : 11 ≤ p1 := by
      have hp8 : p1 ≠ 8 := by rintro rfl; norm_num at h1p
      have hp9 : p1 ≠ 9 := by rintro rfl; norm_num at h1p
      have hp10 : p1 ≠ 10 := by rintro rfl; norm_num at h1p
      omega
    rcases i with _ | i
    · simpa using h0ge
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa using h1ge11
  · obtain ⟨_, h0ge⟩ := hall p0 (by simp)
    obtain ⟨h1p, _⟩ := hall p1 (by simp)
    obtain ⟨h2p, _⟩ := hall p2 (by simp)
    have h01_le : p0 ≤ p1 := (List.pairwise_cons.mp hsorted).1 p1 (by simp)
    have h12_le : p1 ≤ p2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp)
    have h01_ne : p0 ≠ p1 := fun heq => (List.nodup_cons.mp hnodup).1 (by simp [heq])
    have h12_ne : p1 ≠ p2 := fun heq =>
      (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (by simp [heq])
    have h1ge11 : 11 ≤ p1 := by
      have : p1 ≠ 8 ∧ p1 ≠ 9 ∧ p1 ≠ 10 := by
        refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> norm_num at h1p
      omega
    have h2ge13 : 13 ≤ p2 := by
      have : p2 ≠ 12 := by rintro rfl; norm_num at h2p
      omega
    rcases i with _ | _ | i
    · simpa using h0ge
    · simpa using h1ge11
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa using h2ge13
  · obtain ⟨_, h0ge⟩ := hall p0 (by simp)
    obtain ⟨h1p, _⟩ := hall p1 (by simp)
    obtain ⟨h2p, _⟩ := hall p2 (by simp)
    obtain ⟨h3p, _⟩ := hall p3 (by simp)
    have h01_le : p0 ≤ p1 := (List.pairwise_cons.mp hsorted).1 p1 (by simp)
    have h12_le : p1 ≤ p2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp)
    have h23_le : p2 ≤ p3 :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp)
    have h01_ne : p0 ≠ p1 := fun heq => (List.nodup_cons.mp hnodup).1 (by simp [heq])
    have h12_ne : p1 ≠ p2 := fun heq =>
      (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (by simp [heq])
    have h23_ne : p2 ≠ p3 := fun heq =>
      (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).2).1 (by simp [heq])
    have h1ge11 : 11 ≤ p1 := by
      have : p1 ≠ 8 ∧ p1 ≠ 9 ∧ p1 ≠ 10 := by
        refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> norm_num at h1p
      omega
    have h2ge13 : 13 ≤ p2 := by
      have : p2 ≠ 12 := by rintro rfl; norm_num at h2p
      omega
    have h3ge17 : 17 ≤ p3 := by
      have : p3 ≠ 14 ∧ p3 ≠ 15 ∧ p3 ≠ 16 := by
        refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> norm_num at h3p
      omega
    rcases i with _ | _ | _ | i
    · simpa using h0ge
    · simpa using h1ge11
    · simpa using h2ge13
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa using h3ge17
  · exfalso; simp only [List.length_cons] at hlen; omega

/-- Remaining `¬ 3 ∣ b` cases divisible by `5` (having at least three distinct prime factors). -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → 5 ∣ b → 3 ≤ b.primeFactors.card →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

/-- Remaining `¬ 3 ∣ b` cases coprime to `15` (having at least five distinct prime factors). -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → 5 ≤ b.primeFactors.card →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 b hodd hnt h3 heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hgt1 : 1 < b := by
    obtain ⟨p, hp_mem, _⟩ := hnt
    exact lt_of_lt_of_le (Nat.prime_of_mem_primeFactors hp_mem).one_lt
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) (Nat.dvd_of_mem_primeFactors hp_mem))
  have h3b_eq : 3 * b ^ 2 - 1 = 2 * sigma 1 (b ^ 2) := by
    have hge := self_le_sigma_one (pow_ne_zero 2 hb0)
    have hb2_pos : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0)
    omega
  have hsig := prod_primeFactors_sigma_lt b hgt1
  have hcomb : (∏ p ∈ b.primeFactors, (p - 1)) * (3 * b ^ 2 - 1) <
      2 * (∏ p ∈ b.primeFactors, p) * b ^ 2 := by
    have hmul := Nat.mul_lt_mul_of_pos_left hsig (by decide : 0 < 2)
    have hrhs : 2 * ((∏ p ∈ b.primeFactors, p) * b ^ 2) = 2 * (∏ p ∈ b.primeFactors, p) * b ^ 2 := by ring
    have hlhs : 2 * ((∏ p ∈ b.primeFactors, (p - 1)) * sigma 1 (b ^ 2)) =
        (∏ p ∈ b.primeFactors, (p - 1)) * (2 * sigma 1 (b ^ 2)) := by ring
    rw [hlhs, hrhs, ← h3b_eq] at hmul
    exact hmul
  by_cases h5 : 5 ∣ b
  · by_cases hcard : 3 ≤ b.primeFactors.card
    · exact h1 b hodd h3 h5 hcard heq
    · have hcard2 : b.primeFactors.card = 2 := by
        have h2 := Finset.one_lt_card.mpr hnt
        omega
      obtain ⟨p, q, hpq, hpf⟩ := Finset.card_eq_two.mp hcard2
      have hmin_ge5 : ∀ x ∈ b.primeFactors, x.Prime ∧ 5 ≤ x := by
        intro x hx
        have hxp := Nat.prime_of_mem_primeFactors hx
        have hxd := Nat.dvd_of_mem_primeFactors hx
        have hx2 : x ≠ 2 := by
          rintro rfl
          exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hxd)
        have hx3 : x ≠ 3 := by rintro rfl; exact h3 hxd
        have hx4 : x ≠ 4 := by rintro rfl; norm_num at hxp
        have hx2le := hxp.two_le
        exact ⟨hxp, by omega⟩
      wlog hlt_pq : p < q generalizing p q
      · exact this q p hpq.symm (by rw [hpf, Finset.pair_comm]) (lt_of_le_of_ne (not_lt.mp hlt_pq) hpq.symm)
      have hp5 := (hmin_ge5 p (by rw [hpf]; simp)).2
      have hqp := (hmin_ge5 q (by rw [hpf]; simp)).1
      have hq7 : 7 ≤ q := by
        have : q ≠ 6 := by rintro rfl; norm_num at hqp
        omega
      have hp_prod : ∏ x ∈ b.primeFactors, x = p * q := by
        rw [hpf, Finset.prod_pair hpq]
      have hpm1_prod : ∏ x ∈ b.primeFactors, (x - 1) = (p - 1) * (q - 1) := by
        rw [hpf, Finset.prod_pair hpq]
      rw [hp_prod, hpm1_prod] at hcomb
      have h24 : 24 * (p * q) ≤ 35 * ((p - 1) * (q - 1)) := by
        have h1p : 1 ≤ p := by omega
        have h1q : 1 ≤ q := by omega
        zify [h1p, h1q]
        nlinarith
      have hb_ge5 : 5 ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) h5
      have hlt_35 : 12 * ((p - 1) * (q - 1)) * (3 * b ^ 2 - 1) <
          35 * ((p - 1) * (q - 1)) * b ^ 2 := by
        have := Nat.mul_lt_mul_of_pos_left hcomb (by decide : 0 < 12)
        have hstep : 12 * (2 * (p * q) * b ^ 2) ≤ 35 * ((p - 1) * (q - 1)) * b ^ 2 := by
          calc 12 * (2 * (p * q) * b ^ 2) = (24 * (p * q)) * b ^ 2 := by ring
            _ ≤ (35 * ((p - 1) * (q - 1))) * b ^ 2 := Nat.mul_le_mul_right _ h24
            _ = 35 * ((p - 1) * (q - 1)) * b ^ 2 := by ring
        nlinarith
      have hden_pos : 0 < (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
      have hlt_b : 12 * (3 * b ^ 2 - 1) < 35 * b ^ 2 := by
        by_contra hge
        have : 35 * ((p - 1) * (q - 1)) * b ^ 2 ≤ 12 * ((p - 1) * (q - 1)) * (3 * b ^ 2 - 1) := by
          calc 35 * ((p - 1) * (q - 1)) * b ^ 2 = ((p - 1) * (q - 1)) * (35 * b ^ 2) := by ring
            _ ≤ ((p - 1) * (q - 1)) * (12 * (3 * b ^ 2 - 1)) := Nat.mul_le_mul_left _ (by omega)
            _ = 12 * ((p - 1) * (q - 1)) * (3 * b ^ 2 - 1) := by ring
        omega
      have hb2_le : b ^ 2 ≥ 25 := by nlinarith
      omega
  · by_cases hcard : 5 ≤ b.primeFactors.card
    · exact h2 b hodd h3 h5 hcard heq
    · have hcard4 : b.primeFactors.card ≤ 4 := by omega
      let L := b.primeFactors.sort (· ≤ ·)
      let B : List ℕ := [7, 11, 13, 17]
      have hlen : L.length ≤ B.length := by
        simpa [L, B, Finset.length_sort] using hcard4
      have hrat := list_ratio_mul L B (by intro x hx; simp [B] at hx; omega)
        (sorted_primeFactors_ge_seven hodd h3 h5 hcard4) hlen
      have hnodup : L.Nodup := Finset.sort_nodup b.primeFactors (· ≤ ·)
      have htofin : L.toFinset = b.primeFactors := Finset.sort_toFinset b.primeFactors (· ≤ ·)
      have hprodL : L.prod = ∏ p ∈ b.primeFactors, p := by
        have h1 := List.prod_toFinset id hnodup
        rw [htofin, List.map_id] at h1
        exact h1.symm
      have hprodLm1 : (L.map (· - 1)).prod = ∏ p ∈ b.primeFactors, (p - 1) := by
        have h1 := List.prod_toFinset (fun x : ℕ => x - 1) hnodup
        rw [htofin] at h1
        exact h1.symm
      have hBprod : B.prod = 17017 := by decide
      have hBm1prod : (B.map (· - 1)).prod = 11520 := by decide
      rw [hprodL, hprodLm1, hBprod, hBm1prod] at hrat
      have hlt_b_prod : 5760 * (∏ p ∈ b.primeFactors, (p - 1)) * (3 * b ^ 2 - 1) <
          17017 * (∏ p ∈ b.primeFactors, (p - 1)) * b ^ 2 := by
        have h5760 := Nat.mul_lt_mul_of_pos_left hcomb (by decide : 0 < 5760)
        have hstep : 5760 * (2 * (∏ p ∈ b.primeFactors, p) * b ^ 2) ≤
            17017 * (∏ p ∈ b.primeFactors, (p - 1)) * b ^ 2 := by
          calc 5760 * (2 * (∏ p ∈ b.primeFactors, p) * b ^ 2)
              = (11520 * (∏ p ∈ b.primeFactors, p)) * b ^ 2 := by ring
            _ ≤ (17017 * (∏ p ∈ b.primeFactors, (p - 1))) * b ^ 2 := Nat.mul_le_mul_right _ hrat
            _ = 17017 * (∏ p ∈ b.primeFactors, (p - 1)) * b ^ 2 := by ring
        nlinarith
      have hden_pos : 0 < ∏ p ∈ b.primeFactors, (p - 1) :=
        Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
      have hlt_b : 5760 * (3 * b ^ 2 - 1) < 17017 * b ^ 2 := by
        by_contra hge
        have : 17017 * (∏ p ∈ b.primeFactors, (p - 1)) * b ^ 2 ≤
            5760 * (∏ p ∈ b.primeFactors, (p - 1)) * (3 * b ^ 2 - 1) := by
          calc 17017 * (∏ p ∈ b.primeFactors, (p - 1)) * b ^ 2
              = (∏ p ∈ b.primeFactors, (p - 1)) * (17017 * b ^ 2) := by ring
            _ ≤ (∏ p ∈ b.primeFactors, (p - 1)) * (5760 * (3 * b ^ 2 - 1)) :=
                Nat.mul_le_mul_left _ (by omega)
            _ = 5760 * (∏ p ∈ b.primeFactors, (p - 1)) * (3 * b ^ 2 - 1) := by ring
        omega
      have hb_ge7 : 7 ≤ b := by
        obtain ⟨p, hp_mem, _⟩ := hnt
        have hpr := Nat.prime_of_mem_primeFactors hp_mem
        have hpd := Nat.dvd_of_mem_primeFactors hp_mem
        have hp2 : p ≠ 2 := by
          rintro rfl
          exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hpd)
        have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpd
        have hp5 : p ≠ 5 := by rintro rfl; exact h5 hpd
        have hp4 : p ≠ 4 := by rintro rfl; norm_num at hpr
        have hp6 : p ≠ 6 := by rintro rfl; norm_num at hpr
        have hp7 : 7 ≤ p := by have := hpr.two_le; omega
        exact le_trans hp7 (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hpd)
      have hb2_le : 49 ≤ b ^ 2 := by nlinarith
      omega

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1
