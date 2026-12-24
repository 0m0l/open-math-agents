import OMAReductions.R_mse_2615963_R2_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_2615963_R2_H1_R1_H3_R1_H2

lemma exp_nat_eq_pow (m : ℕ) : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, Real.exp_add, ih, pow_succ]

lemma exp_gt_pow_27_10 (m : ℕ) (hm : 0 < m) : (27 / 10 : ℝ) ^ m < Real.exp (m : ℝ) := by
  have hbase : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (27 / 10 : ℝ) ^ m
      < (Real.exp 1) ^ m := pow_lt_pow_left₀ hbase (by positivity) hm.ne'
    _ = Real.exp (m : ℝ) := (exp_nat_eq_pow m).symm

lemma inv_le_log_diff {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    1 / (a + d) ≤ (1 / d) * (Real.log (a + d) - Real.log a) := by
  have had : 0 < a + d := by linarith
  have hdiv_pos : 0 < a / (a + d) := div_pos ha had
  have hlog := Real.log_le_sub_one_of_pos hdiv_pos
  rw [Real.log_div ha.ne' had.ne'] at hlog
  have hsub : a / (a + d) - 1 = -d / (a + d) := by
    field_simp [had.ne']
    ring
  rw [hsub, neg_div] at hlog
  have hmul : d / (a + d) ≤ Real.log (a + d) - Real.log a := by linarith
  have hstep := mul_le_mul_of_nonneg_left hmul (le_of_lt (one_div_pos.mpr hd))
  have hlhs : 1 / d * (d / (a + d)) = 1 / (a + d) := by
    field_simp [hd.ne', had.ne']
  rwa [hlhs] at hstep

lemma sum_inv_ap_le_log (a d m : ℕ) (ha : 0 < a) (hd : 0 < d) :
    ∑ i ∈ Finset.range (m + 1), (1 / ((a + d * i : ℕ) : ℝ)) ≤
      1 / (a : ℝ) + (1 / (d : ℝ)) * (Real.log ((a + d * m : ℕ) : ℝ) - Real.log (a : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have ham : (0 : ℝ) < ((a + d * m : ℕ) : ℝ) := by positivity
    have hdR : (0 : ℝ) < (d : ℝ) := by positivity
    have hstep := inv_le_log_diff ham hdR
    have hcast : ((a + d * m : ℕ) : ℝ) + (d : ℝ) = ((a + d * (m + 1) : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast] at hstep
    linarith

lemma sum_inv_finset_ap_le (s : Finset ℕ) (a d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hs : ∀ x ∈ s, a ≤ x ∧ x % d = a % d) (hne : 0 < s.card) :
    ∑ x ∈ s, (1 / (x : ℝ)) ≤
      1 / (a : ℝ) + (1 / (d : ℝ)) * (Real.log ((a + d * (s.card - 1) : ℕ) : ℝ) - Real.log (a : ℝ)) := by
  let e : Fin s.card ↪o ℕ := s.orderEmbOfFin rfl
  have himg : Finset.univ.image e = s := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem s rfl i
    · rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  have hsum_e : ∑ x ∈ s, (1 / (x : ℝ)) = ∑ i : Fin s.card, (1 / (e i : ℝ)) := by
    conv_lhs => rw [← himg]
    rw [Finset.sum_image (fun i _ j _ h => e.injective h)]
  have hbound : ∀ i : ℕ, (hi : i < s.card) → a + d * i ≤ e ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi
      simpa using (hs (e ⟨0, hi⟩) (Finset.orderEmbOfFin_mem s rfl ⟨0, hi⟩)).1
    | succ i ih =>
      intro hi
      have hi' : i < s.card := by omega
      have hprev := ih hi'
      have hlt : e ⟨i, hi'⟩ < e ⟨i + 1, hi⟩ := e.strictMono (Nat.lt_succ_self i)
      have hmod1 := (hs (e ⟨i, hi'⟩) (Finset.orderEmbOfFin_mem s rfl ⟨i, hi'⟩)).2
      have hmod2 := (hs (e ⟨i + 1, hi⟩) (Finset.orderEmbOfFin_mem s rfl ⟨i + 1, hi⟩)).2
      have hmod_eq : e ⟨i, hi'⟩ % d = e ⟨i + 1, hi⟩ % d := hmod1.trans hmod2.symm
      have hdiv1 := (Nat.div_add_mod (e ⟨i, hi'⟩) d).symm
      have hdiv2 := (Nat.div_add_mod (e ⟨i + 1, hi⟩) d).symm
      have hq_lt : e ⟨i, hi'⟩ / d < e ⟨i + 1, hi⟩ / d := by
        by_contra hle
        have hq_le : e ⟨i + 1, hi⟩ / d ≤ e ⟨i, hi'⟩ / d := Nat.le_of_not_lt hle
        have hmul_le : d * (e ⟨i + 1, hi⟩ / d) ≤ d * (e ⟨i, hi'⟩ / d) :=
          Nat.mul_le_mul_left d hq_le
        omega
      have hmul_step : d * (e ⟨i, hi'⟩ / d) + d ≤ d * (e ⟨i + 1, hi⟩ / d) := by
        have h1 : e ⟨i, hi'⟩ / d + 1 ≤ e ⟨i + 1, hi⟩ / d := hq_lt
        have h2 := Nat.mul_le_mul_left d h1
        linarith
      have hdiff : e ⟨i, hi'⟩ + d ≤ e ⟨i + 1, hi⟩ := by omega
      have hmul_succ : a + d * (i + 1) = a + d * i + d := by ring
      omega
  have hle_sum : ∑ i : Fin s.card, (1 / (e i : ℝ)) ≤
      ∑ i ∈ Finset.range s.card, (1 / ((a + d * i : ℕ) : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (1 / ((a + d * i : ℕ) : ℝ))) s.card]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpos : (0 : ℝ) < ((a + d * i.val : ℕ) : ℝ) := by positivity
    have hleR : ((a + d * i.val : ℕ) : ℝ) ≤ (e i : ℝ) := by
      exact_mod_cast hbound i.val i.isLt
    exact one_div_le_one_div_of_le hpos hleR
  have hcard : s.card = (s.card - 1) + 1 := by omega
  calc ∑ x ∈ s, (1 / (x : ℝ))
      = ∑ i : Fin s.card, (1 / (e i : ℝ)) := hsum_e
    _ ≤ ∑ i ∈ Finset.range s.card, (1 / ((a + d * i : ℕ) : ℝ)) := hle_sum
    _ = ∑ i ∈ Finset.range ((s.card - 1) + 1), (1 / ((a + d * i : ℕ) : ℝ)) := by rw [← hcard]
    _ ≤ 1 / (a : ℝ) + (1 / (d : ℝ)) *
          (Real.log ((a + d * (s.card - 1) : ℕ) : ℝ) - Real.log (a : ℝ)) :=
        sum_inv_ap_le_log a d (s.card - 1) ha hd

lemma sum_inv_finset_ap_le_add (s : Finset ℕ) (a d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hs : ∀ x ∈ s, a ≤ x ∧ x % d = a % d) :
    ∑ x ∈ s, (1 / (x : ℝ)) ≤
      1 / (a : ℝ) + (1 / (d : ℝ)) * (Real.log (((a + d * s.card : ℕ) : ℝ) / (a : ℝ))) := by
  have haR : (0 : ℝ) < (a : ℝ) := by positivity
  have hpos_card : (0 : ℝ) < ((a + d * s.card : ℕ) : ℝ) := by positivity
  rw [Real.log_div hpos_card.ne' haR.ne']
  by_cases hne : 0 < s.card
  · have h1 := sum_inv_finset_ap_le s a d ha hd hs hne
    have hpos_sub : (0 : ℝ) < ((a + d * (s.card - 1) : ℕ) : ℝ) := by positivity
    have hle_arg : ((a + d * (s.card - 1) : ℕ) : ℝ) ≤ ((a + d * s.card : ℕ) : ℝ) := by
      exact_mod_cast (show a + d * (s.card - 1) ≤ a + d * s.card by
        have := Nat.mul_le_mul_left d (Nat.sub_le s.card 1)
        omega)
    have hlog := Real.log_le_log hpos_sub hle_arg
    have hmul : (1 / (d : ℝ)) * (Real.log ((a + d * (s.card - 1) : ℕ) : ℝ) - Real.log (a : ℝ)) ≤
        (1 / (d : ℝ)) * (Real.log ((a + d * s.card : ℕ) : ℝ) - Real.log (a : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · have hcard0 : s.card = 0 := by omega
    have hemp : s = ∅ := Finset.card_eq_zero.mp hcard0
    subst hemp
    simp

lemma sum_inv_gt_of_cofactor_gt {n k : ℕ} (hn : 0 < n)
    (hgt : k * n < ∑ p ∈ n.primeFactors, n / p) :
    (k : ℝ) < ∑ p ∈ n.primeFactors, (1 / (p : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcast : ((k * n : ℕ) : ℝ) < ((∑ p ∈ n.primeFactors, n / p : ℕ) : ℝ) := by
    exact_mod_cast hgt
  have hterms : ((∑ p ∈ n.primeFactors, n / p : ℕ) : ℝ) =
      (n : ℝ) * ∑ p ∈ n.primeFactors, (1 / (p : ℝ)) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hmul : ((n / p : ℕ) : ℝ) * (p : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hp_dvd
    rw [← hmul]
    field_simp [hp0]
  rw [hterms, Nat.cast_mul, mul_comm (k : ℝ) (n : ℝ)] at hcast
  exact lt_of_mul_lt_mul_left hcast hnR.le

lemma mul4_le_pow_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : 4 * (c * d) ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have h12 : 16 * (a * b * c * d) ≤ ((a + b) * (c + d)) ^ 2 := by
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [show (4 * (a * b)) * (4 * (c * d)) = 16 * (a * b * c * d) by ring,
      show (a + b) ^ 2 * (c + d) ^ 2 = ((a + b) * (c + d)) ^ 2 by ring]
  have h3 : 4 * ((a + b) * (c + d)) ≤ (a + b + c + d) ^ 2 := by
    nlinarith [sq_nonneg (a + b - c - d)]
  have h3sq : (4 * ((a + b) * (c + d))) ^ 2 ≤ ((a + b + c + d) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  have hre1 : (4 * ((a + b) * (c + d))) ^ 2 = 16 * ((a + b) * (c + d)) ^ 2 := by ring
  have hre2 : ((a + b + c + d) ^ 2) ^ 2 = (a + b + c + d) ^ 4 := by ring
  rw [hre1, hre2] at h3sq
  linarith

lemma mul_blocks_le_pow_eight {P1 P2 X Y : ℝ}
    (hP2 : 0 ≤ P2) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hX : 256 * P1 ≤ X ^ 4) (hY : 256 * P2 ≤ Y ^ 4) :
    16777216 * (P1 * P2) ≤ (X + Y) ^ 8 := by
  have hmul := mul_le_mul hX hY (mul_nonneg (by norm_num) hP2) (pow_nonneg hX0 4)
  have hXY : 65536 * (P1 * P2) ≤ (X * Y) ^ 4 := by
    have hreL : (256 * P1) * (256 * P2) = 65536 * (P1 * P2) := by ring
    have hreR : X ^ 4 * Y ^ 4 = (X * Y) ^ 4 := by ring
    rw [hreL, hreR] at hmul
    exact hmul
  have h2XY : 4 * (X * Y) ≤ (X + Y) ^ 2 := by
    have hsq : 0 ≤ (X - Y) ^ 2 := sq_nonneg (X - Y)
    linarith [show (X + Y) ^ 2 - 4 * (X * Y) = (X - Y) ^ 2 by ring]
  have h2pow : (4 * (X * Y)) ^ 4 ≤ ((X + Y) ^ 2) ^ 4 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (mul_nonneg hX0 hY0)) h2XY 4
  have hre1 : (4 * (X * Y)) ^ 4 = 256 * (X * Y) ^ 4 := by ring
  have hre2 : ((X + Y) ^ 2) ^ 4 = (X + Y) ^ 8 := by ring
  rw [hre1, hre2] at h2pow
  linarith only [hXY, h2pow]

lemma mul8_le_pow_eight {a1 a2 a3 a4 a5 a6 a7 a8 : ℝ}
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4)
    (h5 : 0 ≤ a5) (h6 : 0 ≤ a6) (h7 : 0 ≤ a7) (h8 : 0 ≤ a8) :
    16777216 * (a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8) ≤
      (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) ^ 8 := by
  have hL := mul4_le_pow_four h1 h2 h3 h4
  have hR := mul4_le_pow_four h5 h6 h7 h8
  have hP2 : 0 ≤ a5 * a6 * a7 * a8 := mul_nonneg (mul_nonneg (mul_nonneg h5 h6) h7) h8
  have hX0 : 0 ≤ a1 + a2 + a3 + a4 := by linarith only [h1, h2, h3, h4]
  have hY0 : 0 ≤ a5 + a6 + a7 + a8 := by linarith only [h5, h6, h7, h8]
  have hcomb := mul_blocks_le_pow_eight hP2 hX0 hY0 hL hR
  have hmul_eq : (a1 * a2 * a3 * a4) * (a5 * a6 * a7 * a8) =
      a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 := by ring
  have hadd_eq : (a1 + a2 + a3 + a4) + (a5 + a6 + a7 + a8) =
      a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 := by ring
  rwa [hmul_eq, hadd_eq] at hcomb

lemma bound_four_classes_mod60 (S : Finset ℕ) (N e : ℕ) (he : 0 < e)
    (hcard : S.card ≤ N)
    (hres : ∀ p ∈ S, p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59)
    (hstep : (140 + 60 * (N : ℝ)) / 115 ≤ (27 / 10 : ℝ) ^ e) :
    ∑ p ∈ S, (1 / (p : ℝ)) <
      (1 / 11 + 1 / 23 + 1 / 47 + 1 / 59 : ℝ) + (1 / 60 : ℝ) * (4 * (e : ℝ)) := by
  set S11 := S.filter (fun p => p % 60 = 11)
  set S23 := S.filter (fun p => p % 60 = 23)
  set S47 := S.filter (fun p => p % 60 = 47)
  set S59 := S.filter (fun p => p % 60 = 59)
  have hdisj34 : Disjoint S47 S59 := Finset.disjoint_filter.mpr (fun _ _ a b => by omega)
  have hdisj2 : Disjoint S23 (S47 ∪ S59) := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    have a := (Finset.mem_filter.mp hp1).2
    rcases Finset.mem_union.mp hp2 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
  have hdisj1 : Disjoint S11 (S23 ∪ (S47 ∪ S59)) := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    have a := (Finset.mem_filter.mp hp1).2
    rcases Finset.mem_union.mp hp2 with h | h23
    · have := (Finset.mem_filter.mp h).2; omega
    · rcases Finset.mem_union.mp h23 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
  have hunion : S11 ∪ (S23 ∪ (S47 ∪ S59)) = S := by
    ext p
    simp only [S11, S23, S47, S59, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases hres p hp with h | h | h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hp, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hp, h⟩))
  have hcard_sum : S11.card + S23.card + S47.card + S59.card = S.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj34]
    omega
  have hsum_part : ∑ p ∈ S, (1 / (p : ℝ)) =
      ∑ p ∈ S11, (1 / (p : ℝ)) + ∑ p ∈ S23, (1 / (p : ℝ)) +
        ∑ p ∈ S47, (1 / (p : ℝ)) + ∑ p ∈ S59, (1 / (p : ℝ)) := by
    rw [← hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_union hdisj34]
    ring
  have hb11 := sum_inv_finset_ap_le_add S11 11 60 (by omega) (by omega) (fun p hp => by
    have h := (Finset.mem_filter.mp hp).2; exact ⟨by omega, by omega⟩)
  have hb23 := sum_inv_finset_ap_le_add S23 23 60 (by omega) (by omega) (fun p hp => by
    have h := (Finset.mem_filter.mp hp).2; exact ⟨by omega, by omega⟩)
  have hb47 := sum_inv_finset_ap_le_add S47 47 60 (by omega) (by omega) (fun p hp => by
    have h := (Finset.mem_filter.mp hp).2; exact ⟨by omega, by omega⟩)
  have hb59 := sum_inv_finset_ap_le_add S59 59 60 (by omega) (by omega) (fun p hp => by
    have h := (Finset.mem_filter.mp hp).2; exact ⟨by omega, by omega⟩)
  set A1 : ℝ := ((11 + 60 * S11.card : ℕ) : ℝ)
  set A2 : ℝ := ((23 + 60 * S23.card : ℕ) : ℝ)
  set A3 : ℝ := ((47 + 60 * S47.card : ℕ) : ℝ)
  set A4 : ℝ := ((59 + 60 * S59.card : ℕ) : ℝ)
  have hA1 : 0 < A1 := Nat.cast_pos.mpr (by omega)
  have hA2 : 0 < A2 := Nat.cast_pos.mpr (by omega)
  have hA3 : 0 < A3 := Nat.cast_pos.mpr (by omega)
  have hA4 : 0 < A4 := Nat.cast_pos.mpr (by omega)
  have hP4_pos : 0 < A1 * A2 * A3 * A4 := mul_pos (mul_pos (mul_pos hA1 hA2) hA3) hA4
  have hlog_add : Real.log (A1 / 11) + Real.log (A2 / 23) + Real.log (A3 / 47) + Real.log (A4 / 59) =
      Real.log ((A1 * A2 * A3 * A4) / (11 * 23 * 47 * 59)) := by
    have hq1 : 0 < A1 / 11 := div_pos hA1 (by norm_num)
    have hq2 : 0 < A2 / 23 := div_pos hA2 (by norm_num)
    have hq3 : 0 < A3 / 47 := div_pos hA3 (by norm_num)
    have hq4 : 0 < A4 / 59 := div_pos hA4 (by norm_num)
    rw [← Real.log_mul hq1.ne' hq2.ne',
      ← Real.log_mul (mul_pos hq1 hq2).ne' hq3.ne',
      ← Real.log_mul (mul_pos (mul_pos hq1 hq2) hq3).ne' hq4.ne']
    congr 1
    ring
  have hsumA : A1 + A2 + A3 + A4 ≤ 140 + 60 * (N : ℝ) := by
    have hNat : (11 + 60 * S11.card) + (23 + 60 * S23.card) + (47 + 60 * S47.card) +
        (59 + 60 * S59.card) ≤ 140 + 60 * N := by omega
    have hR : A1 + A2 + A3 + A4 ≤ ((140 + 60 * N : ℕ) : ℝ) := by
      dsimp only [A1, A2, A3, A4]
      exact_mod_cast hNat
    have hcast : ((140 + 60 * N : ℕ) : ℝ) = 140 + 60 * (N : ℝ) := by push_cast; ring
    exact hcast ▸ hR
  have hsumA_nn : 0 ≤ A1 + A2 + A3 + A4 := by linarith only [hA1, hA2, hA3, hA4]
  have hprod_le : 256 * (A1 * A2 * A3 * A4) ≤ (140 + 60 * (N : ℝ)) ^ 4 :=
    (mul4_le_pow_four hA1.le hA2.le hA3.le hA4.le).trans
      (pow_le_pow_left₀ hsumA_nn hsumA 4)
  have hlog_lt : Real.log ((A1 * A2 * A3 * A4) / (11 * 23 * 47 * 59)) < ((4 * e : ℕ) : ℝ) := by
    have hD4_pos : (0 : ℝ) < 11 * 23 * 47 * 59 := by norm_num
    rw [Real.log_lt_iff_lt_exp (div_pos hP4_pos hD4_pos)]
    have hexp := exp_gt_pow_27_10 (4 * e) (by omega)
    have hdenom : (115 : ℝ) ^ 4 ≤ 256 * (11 * 23 * 47 * 59 : ℝ) := by norm_num
    have hstep1 : (A1 * A2 * A3 * A4) / (11 * 23 * 47 * 59) ≤
        ((140 + 60 * (N : ℝ)) / 115) ^ 4 := by
      rw [div_pow, div_le_div_iff₀ hD4_pos (by norm_num)]
      have h1 : (A1 * A2 * A3 * A4) * (115 : ℝ) ^ 4 ≤
          (A1 * A2 * A3 * A4) * (256 * (11 * 23 * 47 * 59 : ℝ)) :=
        mul_le_mul_of_nonneg_left hdenom hP4_pos.le
      have h2 : (A1 * A2 * A3 * A4) * (256 * (11 * 23 * 47 * 59 : ℝ)) =
          (256 * (A1 * A2 * A3 * A4)) * (11 * 23 * 47 * 59 : ℝ) := by ring
      have h3 : (256 * (A1 * A2 * A3 * A4)) * (11 * 23 * 47 * 59 : ℝ) ≤
          (140 + 60 * (N : ℝ)) ^ 4 * (11 * 23 * 47 * 59 : ℝ) :=
        mul_le_mul_of_nonneg_right hprod_le hD4_pos.le
      exact h1.trans (h2.le.trans h3)
    have hN_nn : (0 : ℝ) ≤ (140 + 60 * (N : ℝ)) / 115 := by positivity
    have hstep2 : ((140 + 60 * (N : ℝ)) / 115) ^ 4 ≤ (27 / 10 : ℝ) ^ (4 * e) := by
      calc ((140 + 60 * (N : ℝ)) / 115) ^ 4
          ≤ ((27 / 10 : ℝ) ^ e) ^ 4 := pow_le_pow_left₀ hN_nn hstep 4
        _ = (27 / 10 : ℝ) ^ (4 * e) := by rw [← pow_mul, mul_comm]
    exact lt_of_le_of_lt (hstep1.trans hstep2) hexp
  have hcomb : ∑ p ∈ S, (1 / (p : ℝ)) ≤
      (1 / 11 + 1 / 23 + 1 / 47 + 1 / 59 : ℝ) +
        (1 / 60 : ℝ) *
          (Real.log (A1 / 11) + Real.log (A2 / 23) + Real.log (A3 / 47) + Real.log (A4 / 59)) := by
    rw [hsum_part]
    simp only [Nat.cast_ofNat] at hb11 hb23 hb47 hb59
    linarith only [hb11, hb23, hb47, hb59]
  rw [hlog_add] at hcomb
  have hcast4e : ((4 * e : ℕ) : ℝ) = 4 * (e : ℝ) := by push_cast; ring
  rw [hcast4e] at hlog_lt
  linarith only [hcomb, hlog_lt]

lemma bound_eight_classes_mod60 (S : Finset ℕ) (N e : ℕ) (he : 0 < e)
    (hcard : S.card ≤ N)
    (hres : ∀ p ∈ S,
      p % 60 = 7 ∨ p % 60 = 11 ∨ p % 60 = 19 ∨ p % 60 = 23 ∨
        p % 60 = 31 ∨ p % 60 = 43 ∨ p % 60 = 47 ∨ p % 60 = 59)
    (hstep : (240 + 60 * (N : ℝ)) / 194 ≤ (27 / 10 : ℝ) ^ e) :
    ∑ p ∈ S, (1 / (p : ℝ)) <
      (1 / 7 + 1 / 11 + 1 / 19 + 1 / 23 + 1 / 31 + 1 / 43 + 1 / 47 + 1 / 59 : ℝ) +
        (1 / 60 : ℝ) * (8 * (e : ℝ)) := by
  set S7 := S.filter (fun p => p % 60 = 7)
  set S11 := S.filter (fun p => p % 60 = 11)
  set S19 := S.filter (fun p => p % 60 = 19)
  set S23 := S.filter (fun p => p % 60 = 23)
  set S31 := S.filter (fun p => p % 60 = 31)
  set S43 := S.filter (fun p => p % 60 = 43)
  set S47 := S.filter (fun p => p % 60 = 47)
  set S59 := S.filter (fun p => p % 60 = 59)
  let SL := S7 ∪ (S11 ∪ (S19 ∪ S23))
  let SR := S31 ∪ (S43 ∪ (S47 ∪ S59))
  have hd_34 : Disjoint S19 S23 := Finset.disjoint_filter.mpr (fun _ _ a b => by omega)
  have hd_234 : Disjoint S11 (S19 ∪ S23) := Finset.disjoint_left.mpr fun p h1 h2 => by
    have a := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
  have hd_1234 : Disjoint S7 (S11 ∪ (S19 ∪ S23)) := Finset.disjoint_left.mpr fun p h1 h2 => by
    have a := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h | h'
    · have := (Finset.mem_filter.mp h).2; omega
    · rcases Finset.mem_union.mp h' with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
  have hd_78 : Disjoint S47 S59 := Finset.disjoint_filter.mpr (fun _ _ a b => by omega)
  have hd_678 : Disjoint S43 (S47 ∪ S59) := Finset.disjoint_left.mpr fun p h1 h2 => by
    have a := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
  have hd_5678 : Disjoint S31 (S43 ∪ (S47 ∪ S59)) := Finset.disjoint_left.mpr fun p h1 h2 => by
    have a := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h | h'
    · have := (Finset.mem_filter.mp h).2; omega
    · rcases Finset.mem_union.mp h' with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
  have hSL_lt : ∀ p ∈ SL, p % 60 < 30 := by
    intro p hp
    simp only [SL, S7, S11, S19, S23, Finset.mem_union, Finset.mem_filter] at hp
    rcases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hSR_gt : ∀ p ∈ SR, 30 < p % 60 := by
    intro p hp
    simp only [SR, S31, S43, S47, S59, Finset.mem_union, Finset.mem_filter] at hp
    rcases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hd_LR : Disjoint SL SR := Finset.disjoint_left.mpr fun p hL hR => by
    have := hSL_lt p hL; have := hSR_gt p hR; omega
  have hunion : SL ∪ SR = S := by
    ext p
    simp only [SL, SR, S7, S11, S19, S23, S31, S43, S47, S59, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) | (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩)) <;>
        exact hp
    · intro hp
      rcases hres p hp with h | h | h | h | h | h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨hp, h⟩))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hp, h⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hp, h⟩)))
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hp, h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, h⟩)))
  have hcard_sum : S7.card + S11.card + S19.card + S23.card +
      S31.card + S43.card + S47.card + S59.card = S.card := by
    rw [← hunion, Finset.card_union_of_disjoint hd_LR]
    dsimp [SL, SR]
    rw [Finset.card_union_of_disjoint hd_1234, Finset.card_union_of_disjoint hd_234,
      Finset.card_union_of_disjoint hd_34, Finset.card_union_of_disjoint hd_5678,
      Finset.card_union_of_disjoint hd_678, Finset.card_union_of_disjoint hd_78]
    omega
  have hsum_part : ∑ p ∈ S, (1 / (p : ℝ)) =
      ∑ p ∈ S7, (1 / (p : ℝ)) + ∑ p ∈ S11, (1 / (p : ℝ)) +
        ∑ p ∈ S19, (1 / (p : ℝ)) + ∑ p ∈ S23, (1 / (p : ℝ)) +
        ∑ p ∈ S31, (1 / (p : ℝ)) + ∑ p ∈ S43, (1 / (p : ℝ)) +
        ∑ p ∈ S47, (1 / (p : ℝ)) + ∑ p ∈ S59, (1 / (p : ℝ)) := by
    rw [← hunion, Finset.sum_union hd_LR]
    dsimp [SL, SR]
    rw [Finset.sum_union hd_1234, Finset.sum_union hd_234, Finset.sum_union hd_34,
      Finset.sum_union hd_5678, Finset.sum_union hd_678, Finset.sum_union hd_78]
    ring
  have hb7 := sum_inv_finset_ap_le_add S7 7 60 (by omega) (by omega) (fun p hp => by
    have h := (Finset.mem_filter.mp hp).2; exact ⟨by omega, by omega⟩)
  have hb11 := sum_inv_finset_ap_le_add S11 11 60 (by omega) (by omega) (fun p hp => by
    have h := (Finset.mem_filter.mp hp).2; exact ⟨by omega, by omega⟩)
  have hb19 := sum_inv_finset_ap_le_add S19 19 60 (by omega) (by omega) (fun p hp => by
    have h := (Finset.mem_filter.mp hp).2; exact ⟨by omega, by omega⟩)
  have hb23 := sum_inv_finset_ap_le_add S23 23 60 (by omega) (by omega) (fun p hp => by
    have h := (Finset.mem_filter.mp hp).2; exact ⟨by omega, by omega⟩)
  have hb31 := sum_inv_finset_ap_le_add S31 31 60 (by omega) (by omega) (fun p hp => by
    have h := (Finset.mem_filter.mp hp).2; exact ⟨by omega, by omega⟩)
  have hb43 := sum_inv_finset_ap_le_add S43 43 60 (by omega) (by omega) (fun p hp => by
    have h := (Finset.mem_filter.mp hp).2; exact ⟨by omega, by omega⟩)
  have hb47 := sum_inv_finset_ap_le_add S47 47 60 (by omega) (by omega) (fun p hp => by
    have h := (Finset.mem_filter.mp hp).2; exact ⟨by omega, by omega⟩)
  have hb59 := sum_inv_finset_ap_le_add S59 59 60 (by omega) (by omega) (fun p hp => by
    have h := (Finset.mem_filter.mp hp).2; exact ⟨by omega, by omega⟩)
  set A1 : ℝ := ((7 + 60 * S7.card : ℕ) : ℝ)
  set A2 : ℝ := ((11 + 60 * S11.card : ℕ) : ℝ)
  set A3 : ℝ := ((19 + 60 * S19.card : ℕ) : ℝ)
  set A4 : ℝ := ((23 + 60 * S23.card : ℕ) : ℝ)
  set A5 : ℝ := ((31 + 60 * S31.card : ℕ) : ℝ)
  set A6 : ℝ := ((43 + 60 * S43.card : ℕ) : ℝ)
  set A7 : ℝ := ((47 + 60 * S47.card : ℕ) : ℝ)
  set A8 : ℝ := ((59 + 60 * S59.card : ℕ) : ℝ)
  have hA1 : 0 < A1 := Nat.cast_pos.mpr (by omega)
  have hA2 : 0 < A2 := Nat.cast_pos.mpr (by omega)
  have hA3 : 0 < A3 := Nat.cast_pos.mpr (by omega)
  have hA4 : 0 < A4 := Nat.cast_pos.mpr (by omega)
  have hA5 : 0 < A5 := Nat.cast_pos.mpr (by omega)
  have hA6 : 0 < A6 := Nat.cast_pos.mpr (by omega)
  have hA7 : 0 < A7 := Nat.cast_pos.mpr (by omega)
  have hA8 : 0 < A8 := Nat.cast_pos.mpr (by omega)
  have hP8_pos : 0 < A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hA1 hA2) hA3) hA4) hA5) hA6) hA7) hA8
  have hlog_add : Real.log (A1 / 7) + Real.log (A2 / 11) + Real.log (A3 / 19) + Real.log (A4 / 23) +
      Real.log (A5 / 31) + Real.log (A6 / 43) + Real.log (A7 / 47) + Real.log (A8 / 59) =
      Real.log ((A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8) /
        (7 * 11 * 19 * 23 * 31 * 43 * 47 * 59)) := by
    have hq1 : 0 < A1 / 7 := div_pos hA1 (by norm_num)
    have hq2 : 0 < A2 / 11 := div_pos hA2 (by norm_num)
    have hq3 : 0 < A3 / 19 := div_pos hA3 (by norm_num)
    have hq4 : 0 < A4 / 23 := div_pos hA4 (by norm_num)
    have hq5 : 0 < A5 / 31 := div_pos hA5 (by norm_num)
    have hq6 : 0 < A6 / 43 := div_pos hA6 (by norm_num)
    have hq7 : 0 < A7 / 47 := div_pos hA7 (by norm_num)
    have hq8 : 0 < A8 / 59 := div_pos hA8 (by norm_num)
    have hm12 := mul_pos hq1 hq2
    have hm3 := mul_pos hm12 hq3
    have hm4 := mul_pos hm3 hq4
    have hm5 := mul_pos hm4 hq5
    have hm6 := mul_pos hm5 hq6
    have hm7 := mul_pos hm6 hq7
    rw [← Real.log_mul hq1.ne' hq2.ne',
      ← Real.log_mul hm12.ne' hq3.ne',
      ← Real.log_mul hm3.ne' hq4.ne',
      ← Real.log_mul hm4.ne' hq5.ne',
      ← Real.log_mul hm5.ne' hq6.ne',
      ← Real.log_mul hm6.ne' hq7.ne',
      ← Real.log_mul hm7.ne' hq8.ne']
    congr 1
    ring
  have hsumA : A1 + A2 + A3 + A4 + A5 + A6 + A7 + A8 ≤ 240 + 60 * (N : ℝ) := by
    have hNat : (7 + 60 * S7.card) + (11 + 60 * S11.card) + (19 + 60 * S19.card) +
        (23 + 60 * S23.card) + (31 + 60 * S31.card) + (43 + 60 * S43.card) +
        (47 + 60 * S47.card) + (59 + 60 * S59.card) ≤ 240 + 60 * N := by omega
    have hR : A1 + A2 + A3 + A4 + A5 + A6 + A7 + A8 ≤ ((240 + 60 * N : ℕ) : ℝ) := by
      dsimp only [A1, A2, A3, A4, A5, A6, A7, A8]
      exact_mod_cast hNat
    have hcast : ((240 + 60 * N : ℕ) : ℝ) = 240 + 60 * (N : ℝ) := by push_cast; ring
    exact hcast ▸ hR
  have hsumA_nn : 0 ≤ A1 + A2 + A3 + A4 + A5 + A6 + A7 + A8 := by
    linarith only [hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8]
  have hprod_le : 16777216 * (A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8) ≤
      (240 + 60 * (N : ℝ)) ^ 8 :=
    (mul8_le_pow_eight hA1.le hA2.le hA3.le hA4.le hA5.le hA6.le hA7.le hA8.le).trans
      (pow_le_pow_left₀ hsumA_nn hsumA 8)
  have hlog_lt : Real.log ((A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8) /
      (7 * 11 * 19 * 23 * 31 * 43 * 47 * 59)) < ((8 * e : ℕ) : ℝ) := by
    have hD8_pos : (0 : ℝ) < 7 * 11 * 19 * 23 * 31 * 43 * 47 * 59 := by norm_num
    rw [Real.log_lt_iff_lt_exp (div_pos hP8_pos hD8_pos)]
    have hexp := exp_gt_pow_27_10 (8 * e) (by omega)
    have hdenom : (194 : ℝ) ^ 8 ≤ 16777216 * (7 * 11 * 19 * 23 * 31 * 43 * 47 * 59 : ℝ) := by
      norm_num
    have hstep1 : (A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8) /
        (7 * 11 * 19 * 23 * 31 * 43 * 47 * 59) ≤
        ((240 + 60 * (N : ℝ)) / 194) ^ 8 := by
      rw [div_pow, div_le_div_iff₀ hD8_pos (by norm_num)]
      have h1 : (A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8) * (194 : ℝ) ^ 8 ≤
          (A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8) *
            (16777216 * (7 * 11 * 19 * 23 * 31 * 43 * 47 * 59 : ℝ)) :=
        mul_le_mul_of_nonneg_left hdenom hP8_pos.le
      have h2 : (A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8) *
            (16777216 * (7 * 11 * 19 * 23 * 31 * 43 * 47 * 59 : ℝ)) =
          (16777216 * (A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8)) *
            (7 * 11 * 19 * 23 * 31 * 43 * 47 * 59 : ℝ) := by ring
      have h3 : (16777216 * (A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8)) *
            (7 * 11 * 19 * 23 * 31 * 43 * 47 * 59 : ℝ) ≤
          (240 + 60 * (N : ℝ)) ^ 8 * (7 * 11 * 19 * 23 * 31 * 43 * 47 * 59 : ℝ) :=
        mul_le_mul_of_nonneg_right hprod_le hD8_pos.le
      exact h1.trans (h2.le.trans h3)
    have hN_nn : (0 : ℝ) ≤ (240 + 60 * (N : ℝ)) / 194 := by positivity
    have hstep2 : ((240 + 60 * (N : ℝ)) / 194) ^ 8 ≤ (27 / 10 : ℝ) ^ (8 * e) := by
      calc ((240 + 60 * (N : ℝ)) / 194) ^ 8
          ≤ ((27 / 10 : ℝ) ^ e) ^ 8 := pow_le_pow_left₀ hN_nn hstep 8
        _ = (27 / 10 : ℝ) ^ (8 * e) := by rw [← pow_mul, mul_comm]
    exact lt_of_le_of_lt (hstep1.trans hstep2) hexp
  have hcomb : ∑ p ∈ S, (1 / (p : ℝ)) ≤
      (1 / 7 + 1 / 11 + 1 / 19 + 1 / 23 + 1 / 31 + 1 / 43 + 1 / 47 + 1 / 59 : ℝ) +
        (1 / 60 : ℝ) *
          (Real.log (A1 / 7) + Real.log (A2 / 11) + Real.log (A3 / 19) + Real.log (A4 / 23) +
            Real.log (A5 / 31) + Real.log (A6 / 43) + Real.log (A7 / 47) + Real.log (A8 / 59)) := by
    rw [hsum_part]
    simp only [Nat.cast_ofNat] at hb7 hb11 hb19 hb23 hb31 hb43 hb47 hb59
    linarith only [hb7, hb11, hb19, hb23, hb31, hb43, hb47, hb59]
  rw [hlog_add] at hcomb
  have hcast8e : ((8 * e : ℕ) : ℝ) = 8 * (e : ℝ) := by push_cast; ring
  rw [hcast8e] at hlog_lt
  linarith only [hcomb, hlog_lt]

lemma erase_three_sum_le (s : Finset ℕ) :
    ∑ p ∈ s, (1 / (p : ℝ)) ≤ 1 / (3 : ℝ) + ∑ p ∈ s.erase 3, (1 / (p : ℝ)) := by
  by_cases h3 : 3 ∈ s
  · have h := (Finset.add_sum_erase s (fun p => (1 / (p : ℝ))) h3).symm
    simp only [Nat.cast_ofNat] at h
    linarith
  · rw [Finset.erase_eq_of_notMem h3]
    linarith

end OMA.P_mse_2615963_R2_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mse_2615963_R2_H1_R1_H3_R1.H2 := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · intro hres
    set S := n.primeFactors.erase 3
    have hS_res : ∀ p ∈ S, p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59 := by
      intro p hp
      rcases Finset.mem_erase.mp hp with ⟨hne3, hpm⟩
      exact (hres p hpm).resolve_left hne3
    have hS_card_le : S.card ≤ n.primeFactors.card := Finset.card_erase_le
    have hsplit := OMA.P_mse_2615963_R2_H1_R1_H3_R1_H2.erase_three_sum_le n.primeFactors
    constructor
    · intro hgt4
      by_contra hlt
      have hgtR := OMA.P_mse_2615963_R2_H1_R1_H3_R1_H2.sum_inv_gt_of_cofactor_gt (k := 4) hn hgt4
      have hb := OMA.P_mse_2615963_R2_H1_R1_H3_R1_H2.bound_four_classes_mod60
        S (10 ^ 22) 51 (by decide) (hS_card_le.trans (le_of_not_ge hlt)) hS_res (by norm_num)
      have hnum : (1 / 3 + (1 / 11 + 1 / 23 + 1 / 47 + 1 / 59) + (1 / 60) * (4 * 51) : ℝ) ≤ 4 := by
        norm_num
      simp only [Nat.cast_ofNat] at hgtR hb
      linarith only [hsplit, hgtR, hb, hnum]
    · intro hgt8
      by_contra hlt
      have hgtR := OMA.P_mse_2615963_R2_H1_R1_H3_R1_H2.sum_inv_gt_of_cofactor_gt (k := 8) hn hgt8
      have hb := OMA.P_mse_2615963_R2_H1_R1_H3_R1_H2.bound_four_classes_mod60
        S (10 ^ 48) 111 (by decide) (hS_card_le.trans (le_of_not_ge hlt)) hS_res (by norm_num)
      have hnum : (1 / 3 + (1 / 11 + 1 / 23 + 1 / 47 + 1 / 59) + (1 / 60) * (4 * 111) : ℝ) ≤ 8 := by
        norm_num
      simp only [Nat.cast_ofNat] at hgtR hb
      linarith only [hsplit, hgtR, hb, hnum]
  · intro hres hgt4
    by_contra hlt
    have hgtR := OMA.P_mse_2615963_R2_H1_R1_H3_R1_H2.sum_inv_gt_of_cofactor_gt (k := 4) hn hgt4
    have hb := OMA.P_mse_2615963_R2_H1_R1_H3_R1_H2.bound_four_classes_mod60
      n.primeFactors (10 ^ 24) 55 (by decide) (le_of_not_ge hlt) hres (by norm_num)
    have hnum : ((1 / 11 + 1 / 23 + 1 / 47 + 1 / 59) + (1 / 60) * (4 * 55) : ℝ) ≤ 4 := by
      norm_num
    simp only [Nat.cast_ofNat] at hgtR hb
    linarith only [hgtR, hb, hnum]
  · intro hres
    constructor
    · intro hgt4
      by_contra hlt
      have hgtR := OMA.P_mse_2615963_R2_H1_R1_H3_R1_H2.sum_inv_gt_of_cofactor_gt (k := 4) hn hgt4
      have hb := OMA.P_mse_2615963_R2_H1_R1_H3_R1_H2.bound_eight_classes_mod60
        n.primeFactors (10 ^ 11) 25 (by decide) (le_of_not_ge hlt) hres (by norm_num)
      have hnum : ((1 / 7 + 1 / 11 + 1 / 19 + 1 / 23 + 1 / 31 + 1 / 43 + 1 / 47 + 1 / 59) +
          (1 / 60) * (8 * 25) : ℝ) ≤ 4 := by
        norm_num
      simp only [Nat.cast_ofNat] at hgtR hb
      linarith only [hgtR, hb, hnum]
    · intro hgt8
      by_contra hlt
      have hgtR := OMA.P_mse_2615963_R2_H1_R1_H3_R1_H2.sum_inv_gt_of_cofactor_gt (k := 8) hn hgt8
      have hb := OMA.P_mse_2615963_R2_H1_R1_H3_R1_H2.bound_eight_classes_mod60
        n.primeFactors (10 ^ 24) 55 (by decide) (le_of_not_ge hlt) hres (by norm_num)
      have hnum : ((1 / 7 + 1 / 11 + 1 / 19 + 1 / 23 + 1 / 31 + 1 / 43 + 1 / 47 + 1 / 59) +
          (1 / 60) * (8 * 55) : ℝ) ≤ 8 := by
        norm_num
      simp only [Nat.cast_ofNat] at hgtR hb
      linarith only [hgtR, hb, hnum]
