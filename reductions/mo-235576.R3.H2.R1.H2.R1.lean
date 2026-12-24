import OMAReductions.R_mo_235576_R3_H2_R1
import Mathlib

/-!
# Prime-factor lower bound `q < p` and 8-adic / multiplicity constraints for odd `q`

Reduction of `OMA.R_mo_235576_R3_H2_R1.H2`:
For odd composite `b` and odd prime `q` satisfying `b ^ 2 - 1 = q * (σ(b ^ 2) - b ^ 2)`:
1. Proves unconditionally that every prime factor `p ∣ b` satisfies `q < p`
   (if `p ≤ q`, then separating the `p`-part `b = p ^ a * m` gives
   `q * σ(b ^ 2) ≥ q * (p ^ (2a) + p ^ (2a - 1) + 1) * m ^ 2 ≥ (q + 1) * b ^ 2 + q * m ^ 2`,
   contradicting `q * σ(b ^ 2) = (q + 1) * b ^ 2 - 1`).
2. Proves `8 ∣ σ(b ^ 2) - b ^ 2` from `Odd b` and `Odd q`.
3. Eliminates `2`-prime-factor numbers when `q = 3` and `¬ 5 ∣ b` (`(7/6)(11/10) = 77/60 < 4/3`)
   and when `q = 5` and `¬ 7 ∣ b` (`(11/10)(13/12) = 143/120 < 6/5`).
4. Splits into `H1` (`q = 3`) and `H2` (`5 ≤ q`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H2_R1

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

private lemma prime_gt_q_of_dvd {b q p : ℕ} (hb0 : b ≠ 0) (hq : q.Prime)
    (heq : (q + 1) * b ^ 2 - 1 = q * sigma 1 (b ^ 2)) (hp : p.Prime) (hpd : p ∣ b) : q < p := by
  by_contra hle
  push Not at hle
  let a := b.factorization p
  have ha1 : 1 ≤ a := (hp.dvd_iff_one_le_factorization hb0).mp hpd
  let m := b / p ^ a
  have hdvd_pa : p ^ a ∣ b := Nat.ordProj_dvd b p
  have hb_eq : b = p ^ a * m := (Nat.mul_div_cancel' hdvd_pa).symm
  have hpnd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hb0
  have hm0 : m ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero] at hb_eq
    exact hb0 hb_eq
  have hcop : Nat.Coprime (p ^ (2 * a)) (m ^ 2) := by
    have hc := Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hpnd)
    convert hc.pow 2 2 using 1
    ring
  have hsig_ge : p ^ (2 * a) + p ^ (2 * a - 1) + 1 ≤ sigma 1 (p ^ (2 * a)) := by
    rw [sigma_one_apply_prime_pow hp]
    have h0 : 0 ∈ Finset.range (2 * a + 1) := Finset.mem_range.mpr (by omega)
    have h1 : 2 * a - 1 ∈ Finset.range (2 * a + 1) := Finset.mem_range.mpr (by omega)
    have h2 : 2 * a ∈ Finset.range (2 * a + 1) := Finset.mem_range.mpr (by omega)
    have hne01 : (0 : ℕ) ≠ 2 * a - 1 := by omega
    have hne02 : (0 : ℕ) ≠ 2 * a := by omega
    have hne12 : 2 * a - 1 ≠ 2 * a := by omega
    have hsub : ({0, 2 * a - 1, 2 * a} : Finset ℕ) ⊆ Finset.range (2 * a + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hsum := Finset.sum_le_sum_of_subset (f := fun i => p ^ i) hsub
    rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
      Finset.sum_singleton, pow_zero] at hsum
    omega
  have hmsig : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have hbsq : b ^ 2 = p ^ (2 * a) * m ^ 2 := by rw [hb_eq]; ring
  have hsig_mul : sigma 1 (b ^ 2) = sigma 1 (p ^ (2 * a)) * sigma 1 (m ^ 2) := by
    rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hp_pow : p * p ^ (2 * a - 1) = p ^ (2 * a) := by
    conv_rhs => rw [show 2 * a = (2 * a - 1) + 1 by omega, pow_succ']
  have hq_pow : p ^ (2 * a) ≤ q * p ^ (2 * a - 1) := by
    rw [← hp_pow]
    exact Nat.mul_le_mul_right _ hle
  have hmul_ge : (q + 1) * b ^ 2 + q * m ^ 2 ≤ q * sigma 1 (b ^ 2) := by
    rw [hsig_mul, hbsq]
    calc (q + 1) * (p ^ (2 * a) * m ^ 2) + q * m ^ 2
        = q * p ^ (2 * a) * m ^ 2 + p ^ (2 * a) * m ^ 2 + q * m ^ 2 := by ring
      _ ≤ q * p ^ (2 * a) * m ^ 2 + (q * p ^ (2 * a - 1)) * m ^ 2 + q * m ^ 2 := by
          gcongr
      _ = q * ((p ^ (2 * a) + p ^ (2 * a - 1) + 1) * m ^ 2) := by ring
      _ ≤ q * (sigma 1 (p ^ (2 * a)) * sigma 1 (m ^ 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hsig_ge hmsig)
  have hqm : 1 ≤ q * m ^ 2 := Nat.mul_pos hq.pos (pow_pos (Nat.pos_of_ne_zero hm0) 2)
  omega

private lemma eight_dvd_sub_of_odd {b q : ℕ} (hodd : Odd b) (hodd_q : Odd q)
    (heq : b ^ 2 - 1 = q * (sigma 1 (b ^ 2) - b ^ 2)) : 8 ∣ sigma 1 (b ^ 2) - b ^ 2 := by
  obtain ⟨k, rfl⟩ := hodd
  have h8b : 8 ∣ (2 * k + 1) ^ 2 - 1 := by
    have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [hsq, Nat.add_sub_cancel]
    obtain ⟨t, ht⟩ : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m + 1), by ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    rw [ht]
    exact ⟨t, by ring⟩
  have h8mul : 8 ∣ q * (sigma 1 ((2 * k + 1) ^ 2) - (2 * k + 1) ^ 2) := heq ▸ h8b
  have hcop : Nat.Coprime 8 q := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact (Nat.coprime_two_left.mpr hodd_q).pow_left 3
  exact hcop.dvd_of_dvd_mul_left h8mul

/-- Quotient `q = 3` case: primes `≥ 5`, `8 ∣ σ(b ^ 2) - b ^ 2`, and `3 ≤ card` when `¬ 5 ∣ b`. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → b.primeFactors.Nontrivial →
    (∀ p : ℕ, p.Prime → p ∣ b → 5 ≤ p) →
    (¬ 5 ∣ b → 3 ≤ b.primeFactors.card) →
    8 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    3 * (sigma 1 (b ^ 2) - b ^ 2) ≠ b ^ 2 - 1

/-- Quotient `5 ≤ q` case: `q.Prime`, primes `> q`, `8 ∣ σ(b ^ 2) - b ^ 2`,
and `3 ≤ card` when `q = 5 ∧ ¬ 7 ∣ b`. -/
def H2 : Prop :=
  ∀ b q : ℕ, Odd b → b.primeFactors.Nontrivial → q.Prime → 5 ≤ q →
    (∀ p : ℕ, p.Prime → p ∣ b → q < p) →
    (q = 5 → ¬ 7 ∣ b → 3 ≤ b.primeFactors.card) →
    8 ∣ sigma 1 (b ^ 2) - b ^ 2 →
    q * (sigma 1 (b ^ 2) - b ^ 2) ≠ b ^ 2 - 1

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1.H2 := by
  intro h1 h2 b q hodd hnt hq hqodd heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hgt1 : 1 < b := by
    obtain ⟨p, hp_mem, _⟩ := hnt
    exact lt_of_lt_of_le (Nat.prime_of_mem_primeFactors hp_mem).one_lt
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) (Nat.dvd_of_mem_primeFactors hp_mem))
  have hqb : (q + 1) * b ^ 2 - 1 = q * sigma 1 (b ^ 2) := by
    have hge := self_le_sigma_one (pow_ne_zero 2 hb0)
    have hb2_pos : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0)
    have hqb1 : 1 ≤ (q + 1) * b ^ 2 := Nat.mul_pos (by omega) hb2_pos
    zify [hb2_pos, hge, hqb1] at heq ⊢
    nlinarith
  have hgtq : ∀ p : ℕ, p.Prime → p ∣ b → q < p :=
    fun p hp hpd => prime_gt_q_of_dvd hb0 hq hqb hp hpd
  have h8 := eight_dvd_sub_of_odd hodd hqodd heq
  have hsig := prod_primeFactors_sigma_lt b hgt1
  rcases hq.two_le.lt_or_eq with _ | rfl
  · by_cases hq3 : q = 3
    · subst hq3
      have h5 : ∀ p : ℕ, p.Prime → p ∣ b → 5 ≤ p := by
        intro p hp hpd
        have h3lt := hgtq p hp hpd
        have hp4 : p ≠ 4 := by rintro rfl; norm_num at hp
        omega
      have hno5_card : ¬ 5 ∣ b → 3 ≤ b.primeFactors.card := by
        intro h5nd
        by_contra hlt3
        have hcard2 : b.primeFactors.card = 2 := by
          have h2 := Finset.one_lt_card.mpr hnt
          omega
        obtain ⟨p, r, hpr, hpf⟩ := Finset.card_eq_two.mp hcard2
        wlog hlt_pr : p < r generalizing p r
        · exact this r p hpr.symm (by rw [hpf, Finset.pair_comm]) (lt_of_le_of_ne (not_lt.mp hlt_pr) hpr.symm)
        have hp7 : 7 ≤ p := by
          have hmem : p ∈ b.primeFactors := by rw [hpf]; simp
          have hpp := Nat.prime_of_mem_primeFactors hmem
          have hpd := Nat.dvd_of_mem_primeFactors hmem
          have h5le := h5 p hpp hpd
          have hp5 : p ≠ 5 := by rintro rfl; exact h5nd hpd
          have hp6 : p ≠ 6 := by rintro rfl; norm_num at hpp
          omega
        have hrp : r.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
        have hr11 : 11 ≤ r := by
          have : r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 := by
            refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> norm_num at hrp
          omega
        have hcomb : (p - 1) * (r - 1) * (4 * b ^ 2 - 1) < 3 * (p * r) * b ^ 2 := by
          have hp_prod : ∏ x ∈ b.primeFactors, x = p * r := by rw [hpf, Finset.prod_pair hpr]
          have hpm1_prod : ∏ x ∈ b.primeFactors, (x - 1) = (p - 1) * (r - 1) := by
            rw [hpf, Finset.prod_pair hpr]
          have hmul := Nat.mul_lt_mul_of_pos_left hsig (by decide : 0 < 3)
          rw [hp_prod, hpm1_prod] at hmul
          have hrhs : 3 * (p * r * b ^ 2) = 3 * (p * r) * b ^ 2 := by ring
          have hlhs : 3 * ((p - 1) * (r - 1) * sigma 1 (b ^ 2)) =
              (p - 1) * (r - 1) * (3 * sigma 1 (b ^ 2)) := by ring
          rw [hlhs, hrhs, ← hqb] at hmul
          exact hmul
        have h60 : 60 * (p * r) ≤ 77 * ((p - 1) * (r - 1)) := by
          have h1p : 1 ≤ p := by omega
          have h1r : 1 ≤ r := by omega
          zify [h1p, h1r]
          nlinarith
        have h20 : 20 * (4 * b ^ 2 - 1) < 77 * b ^ 2 := by
          have hlt77 : 20 * ((p - 1) * (r - 1)) * (4 * b ^ 2 - 1) <
              77 * ((p - 1) * (r - 1)) * b ^ 2 := by
            have := Nat.mul_lt_mul_of_pos_left hcomb (by decide : 0 < 20)
            have hstep : 20 * (3 * (p * r) * b ^ 2) ≤ 77 * ((p - 1) * (r - 1)) * b ^ 2 := by
              calc 20 * (3 * (p * r) * b ^ 2) = (60 * (p * r)) * b ^ 2 := by ring
                _ ≤ (77 * ((p - 1) * (r - 1))) * b ^ 2 := Nat.mul_le_mul_right _ h60
                _ = 77 * ((p - 1) * (r - 1)) * b ^ 2 := by ring
            nlinarith
          by_contra hge
          have : 77 * ((p - 1) * (r - 1)) * b ^ 2 ≤ 20 * ((p - 1) * (r - 1)) * (4 * b ^ 2 - 1) := by
            calc 77 * ((p - 1) * (r - 1)) * b ^ 2 = ((p - 1) * (r - 1)) * (77 * b ^ 2) := by ring
              _ ≤ ((p - 1) * (r - 1)) * (20 * (4 * b ^ 2 - 1)) := Nat.mul_le_mul_left _ (by omega)
              _ = 20 * ((p - 1) * (r - 1)) * (4 * b ^ 2 - 1) := by ring
          omega
        have hb7 : 7 ≤ b := by
          have hmem : p ∈ b.primeFactors := by rw [hpf]; simp
          exact le_trans hp7 (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) (Nat.dvd_of_mem_primeFactors hmem))
        have hb2 : 49 ≤ b ^ 2 := by nlinarith
        omega
      exact h1 b hodd hnt h5 hno5_card h8 heq.symm
    · have hq5 : 5 ≤ q := by
        have hq2le := hq.two_le
        have hq4 : q ≠ 4 := by rintro rfl; norm_num at hq
        omega
      have hno7_card : q = 5 → ¬ 7 ∣ b → 3 ≤ b.primeFactors.card := by
        rintro rfl h7nd
        by_contra hlt3
        have hcard2 : b.primeFactors.card = 2 := by
          have h2 := Finset.one_lt_card.mpr hnt
          omega
        obtain ⟨p, r, hpr, hpf⟩ := Finset.card_eq_two.mp hcard2
        wlog hlt_pr : p < r generalizing p r
        · exact this r p hpr.symm (by rw [hpf, Finset.pair_comm]) (lt_of_le_of_ne (not_lt.mp hlt_pr) hpr.symm)
        have hp11 : 11 ≤ p := by
          have hmem : p ∈ b.primeFactors := by rw [hpf]; simp
          have hpp := Nat.prime_of_mem_primeFactors hmem
          have hpd := Nat.dvd_of_mem_primeFactors hmem
          have h5lt := hgtq p hpp hpd
          have hp7 : p ≠ 7 := by rintro rfl; exact h7nd hpd
          have : p ≠ 6 ∧ p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 := by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> norm_num at hpp
          omega
        have hrp : r.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
        have hr13 : 13 ≤ r := by
          have : r ≠ 12 := by rintro rfl; norm_num at hrp
          omega
        have hcomb : (p - 1) * (r - 1) * (6 * b ^ 2 - 1) < 5 * (p * r) * b ^ 2 := by
          have hp_prod : ∏ x ∈ b.primeFactors, x = p * r := by rw [hpf, Finset.prod_pair hpr]
          have hpm1_prod : ∏ x ∈ b.primeFactors, (x - 1) = (p - 1) * (r - 1) := by
            rw [hpf, Finset.prod_pair hpr]
          have hmul := Nat.mul_lt_mul_of_pos_left hsig (by decide : 0 < 5)
          rw [hp_prod, hpm1_prod] at hmul
          have hrhs : 5 * (p * r * b ^ 2) = 5 * (p * r) * b ^ 2 := by ring
          have hlhs : 5 * ((p - 1) * (r - 1) * sigma 1 (b ^ 2)) =
              (p - 1) * (r - 1) * (5 * sigma 1 (b ^ 2)) := by ring
          rw [hlhs, hrhs, ← hqb] at hmul
          exact hmul
        have h120 : 120 * (p * r) ≤ 143 * ((p - 1) * (r - 1)) := by
          have h1p : 1 ≤ p := by omega
          have h1r : 1 ≤ r := by omega
          zify [h1p, h1r]
          nlinarith
        have h24 : 24 * (6 * b ^ 2 - 1) < 143 * b ^ 2 := by
          have hlt143 : 24 * ((p - 1) * (r - 1)) * (6 * b ^ 2 - 1) <
              143 * ((p - 1) * (r - 1)) * b ^ 2 := by
            have := Nat.mul_lt_mul_of_pos_left hcomb (by decide : 0 < 24)
            have hstep : 24 * (5 * (p * r) * b ^ 2) ≤ 143 * ((p - 1) * (r - 1)) * b ^ 2 := by
              calc 24 * (5 * (p * r) * b ^ 2) = (120 * (p * r)) * b ^ 2 := by ring
                _ ≤ (143 * ((p - 1) * (r - 1))) * b ^ 2 := Nat.mul_le_mul_right _ h120
                _ = 143 * ((p - 1) * (r - 1)) * b ^ 2 := by ring
            nlinarith
          by_contra hge
          have : 143 * ((p - 1) * (r - 1)) * b ^ 2 ≤ 24 * ((p - 1) * (r - 1)) * (6 * b ^ 2 - 1) := by
            calc 143 * ((p - 1) * (r - 1)) * b ^ 2 = ((p - 1) * (r - 1)) * (143 * b ^ 2) := by ring
              _ ≤ ((p - 1) * (r - 1)) * (24 * (6 * b ^ 2 - 1)) := Nat.mul_le_mul_left _ (by omega)
              _ = 24 * ((p - 1) * (r - 1)) * (6 * b ^ 2 - 1) := by ring
          omega
        have hb11 : 11 ≤ b := by
          have hmem : p ∈ b.primeFactors := by rw [hpf]; simp
          exact le_trans hp11 (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) (Nat.dvd_of_mem_primeFactors hmem))
        have hb2 : 121 ≤ b ^ 2 := by nlinarith
        omega
      exact h2 b q hodd hnt hq hq5 hgtq hno7_card h8 heq.symm
  · exact absurd hqodd (by decide)

end OMA.R_mo_235576_R3_H2_R1_H2_R1
