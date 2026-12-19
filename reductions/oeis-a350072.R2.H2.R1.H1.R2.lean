import OMAReductions.R_oeis_a350072_R2_H2_R1

/-!
# Reduction oeis-a350072.R2.H2.R1.H1.R2

Reduces `OMA.R_oeis_a350072_R2_H2_R1.H1` (small-base singleton residual) cleanly to the
two parts of C07 at the Trudgian 2016 threshold `2898242`:
- `H1`: finite verification for `p < 2898242`
- `H2`: asymptotic Laurent-Trudgian tail for `2898242 <= p`
-/

namespace OMA.R_oeis_a350072_R2_H2_R1_H1_R2

open Finset OMA.S_oeis_a350072

private lemma local_geom_sum_pos {p k : ℕ} (hk : 0 < k) :
    0 < ∑ j ∈ range k, p ^ j := by
  have h0 : 0 ∈ range k := mem_range.mpr hk
  have hle : 1 ≤ ∑ j ∈ range k, p ^ j := by
    simpa using single_le_sum (f := fun j : ℕ => p ^ j) (fun _ _ => Nat.zero_le _) h0
  omega

private lemma pow_two_mul_lt_geom_sum {p e : ℕ} (he : 1 ≤ e) :
    p ^ (2 * e) < ∑ j ∈ range (2 * e + 1), p ^ j := by
  rw [sum_range_succ]
  have hpos : 0 < ∑ j ∈ range (2 * e), p ^ j := local_geom_sum_pos (by omega)
  omega

private lemma geom_sum_lt_add_two_pow {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ∑ j ∈ range (n + 1), p ^ j < (p + 2) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
      simp only [show (1 : ℕ) + 1 = 2 by norm_num, sum_range_succ, sum_range_zero,
        pow_zero, pow_one]
      omega
  | succ n _ ih =>
      rw [sum_range_succ]
      have hpow_le : p ^ (n + 1) ≤ p * (p + 2) ^ n := by
        calc p ^ (n + 1) = p * p ^ n := by rw [pow_succ']
          _ ≤ p * (p + 2) ^ n :=
              Nat.mul_le_mul_left p (Nat.pow_le_pow_left (by omega) n)
      have hlt := Nat.add_lt_add_of_lt_of_le ih hpow_le
      have hpos : 0 < (p + 2) ^ n := pow_pos (by omega) n
      have heq : (p + 2) ^ (n + 1) = (p + 2) ^ n + p * (p + 2) ^ n + (p + 2) ^ n := by
        rw [pow_succ]
        ring
      omega

private lemma nextPrime_spec_local (p : ℕ) : p + 1 ≤ nextPrime p ∧ (nextPrime p).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (p + 1))

private lemma nextPrime_gt_local (p : ℕ) : p < nextPrime p :=
  (nextPrime_spec_local p).1

private lemma nextPrime_prime_local (p : ℕ) : (nextPrime p).Prime :=
  (nextPrime_spec_local p).2

private lemma nextPrime_le_two_mul_local {p : ℕ} (hp : p ≠ 0) : nextPrime p ≤ 2 * p := by
  obtain ⟨q, hq, hpq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp
  exact le_trans (Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨hpq, hq⟩) hq2

private theorem r2_h2_r1_h1_of_C07_combined
    (hC07 : ∀ (p r b : ℕ), p.Prime → r.Prime → 5 ≤ r → r - 1 < 2 * b →
      2 * b < 2 * (r - 1) → r ∣ nextPrime p - 1 →
      (nextPrime p) ^ 3 ∣ p ^ (nextPrime p - 1) - 1 →
      (∑ j ∈ range r, p ^ j) ≠ (nextPrime p) ^ b) :
    OMA.R_oeis_a350072_R2_H2_R1.H1 := by
  intro p e hp he _ hord
  have hr_gt_one : 1 < 2 * e + 1 := by omega
  obtain ⟨-, hord_r_eq, hr_dvd⟩ := hord (2 * e + 1) hr_gt_one dvd_rfl
  have hr_prime : (2 * e + 1).Prime := by
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun d hd_lt hd_dvd => ?_⟩
    by_contra hd_ne_one
    have hd_pos : 0 < d := by
      rcases d with _ | d
      · simp at hd_dvd
      · omega
    have hd_gt_one : 1 < d := by omega
    obtain ⟨-, hord_d_eq, -⟩ := hord d hd_gt_one hd_dvd
    have hd_eq : d = 2 * e + 1 := hord_d_eq.symm.trans hord_r_eq
    omega
  have hq_prime : (nextPrime p).Prime := nextPrime_prime_local p
  have hq_gt : p < nextPrime p := nextPrime_gt_local p
  have hp_two_le : 2 ≤ p := hp.two_le
  have hq_odd : Odd (nextPrime p) := hq_prime.odd_of_ne_two (by omega)
  have htwo_dvd : 2 ∣ nextPrime p - 1 := by
    obtain ⟨a, ha⟩ := hq_odd
    exact ⟨a, by omega⟩
  have hcop : Nat.Coprime 2 (2 * e + 1) :=
    (Nat.coprime_primes Nat.prime_two hr_prime).mpr (by omega)
  have h2r_dvd : 2 * (2 * e + 1) ∣ nextPrime p - 1 :=
    hcop.mul_dvd_of_dvd_of_dvd htwo_dvd hr_dvd
  have hq_ge : 2 * (2 * e + 1) ≤ nextPrime p - 1 :=
    Nat.le_of_dvd (by omega) h2r_dvd
  have hnp_le_two_mul : nextPrime p ≤ 2 * p :=
    nextPrime_le_two_mul_local hp.ne_zero
  have hq_ge_eleven : 11 ≤ nextPrime p := by omega
  have hp_ge_six : 6 ≤ p := by omega
  have hp_ne_six : p ≠ 6 := by
    rintro rfl
    exact absurd hp (by decide)
  have hp_ge_seven : 7 ≤ p := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_ge_p_add_two : p + 2 ≤ nextPrime p := by
    obtain ⟨a, ha⟩ := hp_odd
    obtain ⟨c, hc⟩ := hq_odd
    omega
  have hq_lt_two_mul : nextPrime p < 2 * p := by
    have hne : nextPrime p ≠ 2 * p := by
      obtain ⟨c, hc⟩ := hq_odd
      omega
    exact lt_of_le_of_ne (nextPrime_le_two_mul_local hp.ne_zero) hne
  by_contra hno
  push Not at hno
  have hG_pos : 0 < ∑ j ∈ range (2 * e + 1), p ^ j := local_geom_sum_pos (by omega)
  have hG_dvd : (∑ j ∈ range (2 * e + 1), p ^ j) ∣ nextPrime p ^ (2 * e) :=
    (Nat.factorization_le_iff_dvd hG_pos.ne'
      (pow_ne_zero _ hq_prime.ne_zero)).mp (Finsupp.le_def.mpr fun q' => by
        by_cases hqp : q'.Prime
        · exact hno q' hqp
        · simp [Nat.factorization_eq_zero_of_not_prime _ hqp])
  obtain ⟨b, hb_le, hb_eq⟩ := (Nat.dvd_prime_pow hq_prime).mp hG_dvd
  have hG_lt_qpow : (∑ j ∈ range (2 * e + 1), p ^ j) < nextPrime p ^ (2 * e) := by
    have h1 := geom_sum_lt_add_two_pow hp_two_le (show 1 ≤ 2 * e by omega)
    have h2 : (p + 2) ^ (2 * e) ≤ nextPrime p ^ (2 * e) :=
      Nat.pow_le_pow_left hq_ge_p_add_two _
    omega
  have hb_lt : b < 2 * e := by
    by_contra hge
    have hb_eq_exp : b = 2 * e := by omega
    rw [hb_eq_exp] at hb_eq
    omega
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · subst hb0
      simp at hb_eq
      have hgt := pow_two_mul_lt_geom_sum (p := p) (e := e) (by omega)
      have hpos : 0 < p ^ (2 * e) := pow_pos hp.pos _
      omega
    · exact hb0
  have hG_gt : p ^ (2 * e) < ∑ j ∈ range (2 * e + 1), p ^ j :=
    pow_two_mul_lt_geom_sum (by omega)
  have hsq_lt : (2 * p) ^ 2 < p ^ 3 := by
    calc (2 * p) ^ 2 = 4 * p ^ 2 := by ring
      _ < p * p ^ 2 :=
          mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos 2)
      _ = p ^ 3 := by ring
  have hchain : p ^ (2 * (2 * e)) < p ^ (3 * b) := by
    calc p ^ (2 * (2 * e)) = (p ^ (2 * e)) ^ 2 := by
          rw [show 2 * (2 * e) = (2 * e) * 2 from by ring, ← pow_mul]
      _ < (∑ j ∈ range (2 * e + 1), p ^ j) ^ 2 :=
          pow_lt_pow_left₀ hG_gt (Nat.zero_le _) (by norm_num)
      _ = nextPrime p ^ (2 * b) := by rw [hb_eq, ← pow_mul, mul_comm b 2]
      _ < (2 * p) ^ (2 * b) :=
          pow_lt_pow_left₀ hq_lt_two_mul (Nat.zero_le _) (by omega)
      _ = ((2 * p) ^ 2) ^ b := by rw [pow_mul]
      _ < (p ^ 3) ^ b := pow_lt_pow_left₀ hsq_lt (Nat.zero_le _) (by omega)
      _ = p ^ (3 * b) := by rw [pow_mul]
  have hExp : 2 * (2 * e) < 3 * b := by
    by_contra hge
    have hle : p ^ (3 * b) ≤ p ^ (2 * (2 * e)) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have hlt_one : (2 * e + 1) - 1 < 2 * b := by omega
  have hlt_two : 2 * b < 2 * ((2 * e + 1) - 1) := by omega
  have hb_ge_three : 3 ≤ b := by omega
  have hq3_dvd_G : nextPrime p ^ 3 ∣ ∑ j ∈ range (2 * e + 1), p ^ j := by
    rw [hb_eq]
    exact pow_dvd_pow _ hb_ge_three
  have hG_dvd_pow_sub : (∑ j ∈ range (2 * e + 1), p ^ j) ∣ p ^ (2 * e + 1) - 1 := by
    have hgeom := geom_sum_mul_add (p - 1) (2 * e + 1)
    rw [Nat.sub_add_cancel (show 1 ≤ p by omega)] at hgeom
    refine ⟨p - 1, ?_⟩
    omega
  have hpow_dvd : p ^ (2 * e + 1) - 1 ∣ p ^ (nextPrime p - 1) - 1 := by
    obtain ⟨k, hk⟩ := hr_dvd
    have hpr_pos : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ hp.pos
    have hgeom := geom_sum_mul_add (p ^ (2 * e + 1) - 1) k
    rw [Nat.sub_add_cancel hpr_pos, ← pow_mul, ← hk] at hgeom
    refine ⟨∑ j ∈ range k, (p ^ (2 * e + 1)) ^ j, ?_⟩
    rw [mul_comm]
    omega
  have hdiv3 : nextPrime p ^ 3 ∣ p ^ (nextPrime p - 1) - 1 :=
    dvd_trans hq3_dvd_G (dvd_trans hG_dvd_pow_sub hpow_dvd)
  exact hC07 p (2 * e + 1) b hp hr_prime (by omega) hlt_one hlt_two hr_dvd
    hdiv3 hb_eq

/-- Finite C07 range below the Trudgian 2016 threshold `2898242`. -/
def H1 : Prop :=
  ∀ p r b : ℕ, p.Prime → p < 2898242 → r.Prime → 5 ≤ r → r - 1 < 2 * b →
    2 * b < 2 * (r - 1) → r ∣ OMA.S_oeis_a350072.nextPrime p - 1 →
    OMA.S_oeis_a350072.nextPrime p ^ 3 ∣ p ^ (OMA.S_oeis_a350072.nextPrime p - 1) - 1 →
    (∑ j ∈ Finset.range r, p ^ j) ≠ OMA.S_oeis_a350072.nextPrime p ^ b

/-- Asymptotic C07 range at and above `2898242`. -/
def H2 : Prop :=
  ∀ p r b : ℕ, p.Prime → 2898242 ≤ p → r.Prime → 5 ≤ r → r - 1 < 2 * b →
    2 * b < 2 * (r - 1) → r ∣ OMA.S_oeis_a350072.nextPrime p - 1 →
    OMA.S_oeis_a350072.nextPrime p ^ 3 ∣ p ^ (OMA.S_oeis_a350072.nextPrime p - 1) - 1 →
    (∑ j ∈ Finset.range r, p ^ j) ≠ OMA.S_oeis_a350072.nextPrime p ^ b

theorem main : H1 → H2 → OMA.R_oeis_a350072_R2_H2_R1.H1 := by
  intro h1 h2
  refine r2_h2_r1_h1_of_C07_combined fun p r b hp hr hr5 hb1 hb2 hrd hdiv3 => ?_
  by_cases hlt : p < 2898242
  · exact h1 p r b hp hlt hr hr5 hb1 hb2 hrd hdiv3
  · exact h2 p r b hp (Nat.le_of_not_lt hlt) hr hr5 hb1 hb2 hrd hdiv3

end OMA.R_oeis_a350072_R2_H2_R1_H1_R2
