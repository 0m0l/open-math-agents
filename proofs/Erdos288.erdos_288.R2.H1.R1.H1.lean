import OMAReductions.R_Erdos288_erdos_288_R2_H1_R1

/-
# Cancellation case of Erdős 288 (`d/2 + 1 < c`, `d < 3(d - c + 1)`, prime `p > d - c + 1` in both blocks)

We prove `OMA.R_Erdos288_erdos_288_R2_H1_R1.H1`.
Given separated blocks `[a, b]` and `[c, d]` with `b - a ≤ d - c < p` and `d < 3 * (d - c + 1) < 3 * p`,
each block contains a unique multiple of `p`: necessarily `y = p ∈ [a, b]` and `x = 2 * p ∈ [c, d]`.
- If `p = 2`: `a = b = 2` and `c = d = 4`, giving `1/2 + 1/4 = 3/4 ≠ n`.
- If `p = 3`: `b - a ≤ d - c ≤ 1`, `3 ∈ [a, b]`, `6 ∈ [c, d]`, leaving only 7 finite configurations,
  none of which has an integer reciprocal sum.
- If `p ≥ 5`: multiplying the identity `3 / (2 * p) + ∑_{z ∈ S} 1/z = n` (where `S = ([a, b] ∪ [c, d]) \ {p, 2p}`
  contains no multiples of `p`) by `2 * p * ∏_{z ∈ S} z` yields `p ∣ 3 * ∏_{z ∈ S} z`, contradicting
  primality of `p ≥ 5`.
-/

namespace OMA.Erdos288Cancel

open Finset

private lemma mul_prod_inv_eq_nat (S : Finset ℕ) (hpos : ∀ z ∈ S, 0 < z) :
    ∃ K : ℕ, ((∏ z ∈ S, z : ℕ) : ℚ) * (∑ z ∈ S, (z : ℚ)⁻¹) = (K : ℚ) := by
  refine ⟨∑ z ∈ S, (∏ w ∈ S.erase z, w), ?_⟩
  rw [Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz0 : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos z hz).ne'
  rw [← Finset.mul_prod_erase S (fun w => w) hz, Nat.cast_mul, mul_comm (z : ℚ),
    mul_assoc, mul_inv_cancel₀ hz0, mul_one]

private lemma case_p3 {a b c d n : ℕ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 3) (hb1 : 3 ≤ b) (hb2 : b ≤ 4)
    (hc1 : 5 ≤ c) (hc2 : c ≤ 6) (hd1 : 6 ≤ d) (hd2 : d ≤ 7)
    (hlen : b - a ≤ d - c) (hbc : b < c) (hhalf : d / 2 + 1 < c)
    (hsum : (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹) +
      (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹) = (n : ℚ)) : False := by
  have hden : ∀ q : ℚ, q = (n : ℚ) → q.den = 1 := by
    intro q hq; rw [hq, Rat.den_natCast]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d
  all_goals first
    | omega
    | (norm_num [Finset.sum_Icc_succ_top] at hsum
       have h1 := hden _ hsum
       norm_num at h1)

theorem main_proof : OMA.R_Erdos288_erdos_288_R2_H1_R1.H1 := by
  intro a b c d n p ha hab hbc hcd hlen hhalf h3k hp hpk ⟨x, hx, hpx⟩ ⟨y, hy, hpy⟩ hsum
  have hx_le : c ≤ x ∧ x ≤ d := Finset.mem_Icc.mp hx
  have hy_le : a ≤ y ∧ y ≤ b := Finset.mem_Icc.mp hy
  rcases hpx with ⟨q1, hq1⟩
  rcases hpy with ⟨q2, hq2⟩
  have hlt3p : d < 3 * p := by omega
  have hq2_pos : 0 < q2 := by
    by_contra h0
    have : q2 = 0 := by omega
    rw [this, mul_zero] at hq2
    omega
  have hq2_lt_q1 : q2 < q1 := by
    have : p * q2 < p * q1 := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hq1_lt3 : q1 < 3 := by
    by_contra hge
    have h3p : p * 3 ≤ p * q1 := Nat.mul_le_mul_left p (by omega)
    omega
  have hq2_eq : q2 = 1 := by omega
  have hq1_eq : q1 = 2 := by omega
  have hy_eq : y = p := by rw [hq2, hq2_eq, mul_one]
  have hx_eq : x = 2 * p := by rw [hq1, hq1_eq]; ring
  rw [hy_eq] at hy hy_le
  rw [hx_eq] at hx hx_le
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hpeq2 : p = 2
  · subst hpeq2
    have ha2 : a = 2 := by omega
    have hb2 : b = 2 := by omega
    have hc4 : c = 4 := by omega
    have hd4 : d = 4 := by omega
    subst ha2; subst hb2; subst hc4; subst hd4
    norm_num at hsum
    have h4 : (4 * n : ℚ) = 3 := by linarith
    have h4N : 4 * n = 3 := by exact_mod_cast h4
    omega
  by_cases hpeq3 : p = 3
  · subst hpeq3
    exact case_p3 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hlen hbc hhalf hsum
  have hp5 : 5 ≤ p := by
    have : p ≠ 4 := by intro h4; rw [h4] at hp; exact absurd hp (by decide)
    omega
  let U : Finset ℕ := Finset.Icc a b ∪ Finset.Icc c d
  let S : Finset ℕ := (U.erase p).erase (2 * p)
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc c d) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_Icc] at hz1 hz2
    omega
  have hsumU : ∑ z ∈ U, (z : ℚ)⁻¹ = (n : ℚ) := by
    rw [Finset.sum_union hdisj]
    exact hsum
  have hp_mem_U : p ∈ U := Finset.mem_union_left _ hy
  have h2p_mem_U : 2 * p ∈ U := Finset.mem_union_right _ hx
  have h2p_ne_p : 2 * p ≠ p := by omega
  have h2p_mem_er : 2 * p ∈ U.erase p := Finset.mem_erase.mpr ⟨h2p_ne_p, h2p_mem_U⟩
  have hsplit : ∑ z ∈ U, (z : ℚ)⁻¹ = (p : ℚ)⁻¹ + ((2 * p : ℕ) : ℚ)⁻¹ + ∑ z ∈ S, (z : ℚ)⁻¹ := by
    have h1 := (Finset.add_sum_erase U (fun z => (z : ℚ)⁻¹) hp_mem_U).symm
    have h2 := (Finset.add_sum_erase (U.erase p) (fun z => (z : ℚ)⁻¹) h2p_mem_er).symm
    rw [h1, h2]
    ring
  have hS_not_dvd : ∀ z ∈ S, ¬ p ∣ z := by
    intro z hz hdvd
    have hz1 := Finset.mem_erase.mp hz
    have hz2 := Finset.mem_erase.mp hz1.2
    have hzU := Finset.mem_union.mp hz2.2
    rcases hdvd with ⟨q, rfl⟩
    rcases hzU with hz_ab | hz_cd
    · rw [Finset.mem_Icc] at hz_ab
      have : q = 1 := by
        by_contra hq1
        rcases lt_or_gt_of_ne hq1 with hq0 | hqge2
        · have : q = 0 := by omega
          rw [this, mul_zero] at hz_ab; omega
        · have h2p : p * 2 ≤ p * q := Nat.mul_le_mul_left p (by omega)
          omega
      rw [this, mul_one] at hz2
      exact hz2.1 rfl
    · rw [Finset.mem_Icc] at hz_cd
      have : q = 2 := by
        by_contra hq2'
        rcases lt_or_gt_of_ne hq2' with hqle1 | hqge3
        · have hp1 : p * q ≤ p * 1 := Nat.mul_le_mul_left p (by omega)
          omega
        · have h3p : p * 3 ≤ p * q := Nat.mul_le_mul_left p (by omega)
          omega
      rw [this, mul_comm] at hz1
      exact hz1.1 rfl
  have hS_pos : ∀ z ∈ S, 0 < z := by
    intro z hz
    have hzU := Finset.mem_union.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    rcases hzU with h | h <;> rw [Finset.mem_Icc] at h <;> omega
  obtain ⟨K, hK⟩ := mul_prod_inv_eq_nat S hS_pos
  set P : ℕ := ∏ z ∈ S, z with hP_def
  have hEqQ : ((2 * p * P * n : ℕ) : ℚ) = ((3 * P + 2 * p * K : ℕ) : ℚ) := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (2 * p * P : ℚ) * (n : ℚ) =
        (2 * p * P : ℚ) * ((p : ℚ)⁻¹ + ((2 * p : ℕ) : ℚ)⁻¹ + ∑ z ∈ S, (z : ℚ)⁻¹) := by
      rw [← hsplit, hsumU]
    have hLHS : ((2 * p * P * n : ℕ) : ℚ) = (2 * p * P : ℚ) * (n : ℚ) := by push_cast; ring
    rw [hLHS, hmul]
    have h1 : (2 * p * P : ℚ) * ((p : ℚ)⁻¹ + ((2 * p : ℕ) : ℚ)⁻¹) = (3 * P : ℚ) := by
      push_cast; field_simp [hp0]; ring
    have h2 : (2 * p * P : ℚ) * (∑ z ∈ S, (z : ℚ)⁻¹) = (2 * p * K : ℚ) := by
      calc (2 * p * P : ℚ) * (∑ z ∈ S, (z : ℚ)⁻¹)
          = (2 * p : ℚ) * ((P : ℚ) * (∑ z ∈ S, (z : ℚ)⁻¹)) := by ring
        _ = (2 * p : ℚ) * (K : ℚ) := by rw [hK]
        _ = (2 * p * K : ℚ) := by ring
    calc (2 * p * P : ℚ) * ((p : ℚ)⁻¹ + ((2 * p : ℕ) : ℚ)⁻¹ + ∑ z ∈ S, (z : ℚ)⁻¹)
        = (2 * p * P : ℚ) * ((p : ℚ)⁻¹ + ((2 * p : ℕ) : ℚ)⁻¹) +
          (2 * p * P : ℚ) * (∑ z ∈ S, (z : ℚ)⁻¹) := by ring
      _ = (3 * P : ℚ) + (2 * p * K : ℚ) := by rw [h1, h2]
      _ = ((3 * P + 2 * p * K : ℕ) : ℚ) := by push_cast; ring
  have hEqN : 2 * p * P * n = 3 * P + 2 * p * K := by exact_mod_cast hEqQ
  have hp_dvd_3P : p ∣ 3 * P := by
    have h1 : p ∣ 3 * P + 2 * p * K := ⟨2 * P * n, by linarith⟩
    have h2 : p ∣ 2 * p * K := ⟨2 * K, by ring⟩
    exact (Nat.dvd_add_left h2).mp h1
  rcases hp.dvd_mul.mp hp_dvd_3P with hp3 | hpP
  · have := Nat.le_of_dvd (by decide : 0 < 3) hp3
    omega
  · rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨z, hz, hpz⟩
    exact hS_not_dvd z hz hpz

end OMA.Erdos288Cancel

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R2_H1_R1.H1 :=
  OMA.Erdos288Cancel.main_proof
