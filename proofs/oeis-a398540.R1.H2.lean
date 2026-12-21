import OMAReductions.R_oeis_a398540_R1

open Filter Topology MeasureTheory Metric Set Finset
open scoped Interval

private lemma log_add_two_pos (n : ℕ) : 0 < Real.log ((n : ℝ) + 2) := by
  apply Real.log_pos
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma log_le_rpow_const (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
      (1 + Real.log (2 * u)) ^ p ≤ C * u ^ (1 / 2 : ℝ) := by
  let a : ℝ := 1 / (2 * (p : ℝ))
  have ha_pos : 0 < a := by positivity
  have hbound : ∀ t : ℝ, 1 ≤ t → Real.log t ≤ t ^ a / a := by
    intro t ht
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < t ^ a)
    have h2 : Real.log (t ^ a) = a * Real.log t := Real.log_rpow (by positivity) a
    rw [h2] at h1
    rw [le_div_iff₀ ha_pos]
    linarith
  let C1 : ℝ := 1 + Real.log 2 + 2 ^ a / a
  have hC1_pos : 0 < C1 := by
    have : 0 < Real.log 2 := by linarith [half_lt_log_two]
    positivity
  refine ⟨C1 ^ p, pow_pos hC1_pos p, fun u hu => ?_⟩
  have h2u : 1 ≤ 2 * u := by linarith
  have hlog2u : 0 ≤ 1 + Real.log (2 * u) := by
    have := Real.log_nonneg h2u
    linarith
  have hlog_eq : Real.log (2 * u) = Real.log 2 + Real.log u :=
    Real.log_mul (by norm_num) (by linarith)
  have hu_le : 1 ≤ u ^ a := Real.one_le_rpow hu ha_pos.le
  have h12 : 1 ≤ (2 : ℝ) ^ a := Real.one_le_rpow (by norm_num) ha_pos.le
  have hlog2_nn : 0 ≤ 1 + Real.log 2 := by linarith [half_lt_log_two]
  have hstep : 1 + Real.log (2 * u) ≤ C1 * u ^ a := by
    calc 1 + Real.log (2 * u)
        = 1 + Real.log 2 + Real.log u := by rw [hlog_eq]; ring
      _ ≤ 1 + Real.log 2 + u ^ a / a := by gcongr; exact hbound u hu
      _ ≤ (1 + Real.log 2) * u ^ a + (u ^ a / a) * 2 ^ a := by
          have m1 : 1 + Real.log 2 ≤ (1 + Real.log 2) * u ^ a := by
            simpa using mul_le_mul_of_nonneg_left hu_le hlog2_nn
          have m2 : u ^ a / a ≤ (u ^ a / a) * 2 ^ a := by
            simpa using mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ u ^ a / a)
          linarith
      _ = C1 * u ^ a := by dsimp [C1]; ring
  have hap : a * (p : ℝ) = 1 / 2 := by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    dsimp [a]
    rw [one_div, inv_mul_eq_div, mul_comm (2 : ℝ) (p : ℝ), div_mul_eq_div_div, div_self hp0]
  calc (1 + Real.log (2 * u)) ^ p
      ≤ (C1 * u ^ a) ^ p := pow_le_pow_left₀ hlog2u hstep p
    _ = C1 ^ p * (u ^ a) ^ p := mul_pow _ _ _
    _ = C1 ^ p * u ^ (1 / 2 : ℝ) := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), hap]

private lemma inv_rpow_three_halves_le_telescope (k : ℕ) (hk : 1 ≤ k) :
    ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤ 2 * ((k : ℝ) ^ (-(1 / 2 : ℝ)) - ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsk1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk1_pos
  have hrk : (k : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (k : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hk_pos.le]
  have hrk1 : ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hk1_pos.le]
  have hrk3 : ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) = (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk1_pos.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0),
      ← Real.rpow_neg hk1_pos.le]
    norm_num
  rw [hrk, hrk1, hrk3]
  have hdiff : (Real.sqrt (k : ℝ))⁻¹ - (Real.sqrt ((k : ℝ) + 1))⁻¹ =
      1 / (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1) * (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) + 1))) := by
    have hsq : Real.sqrt ((k : ℝ) + 1) ^ 2 - Real.sqrt (k : ℝ) ^ 2 = 1 := by
      rw [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt hk_pos.le]; ring
    field_simp [hsk.ne', hsk1.ne']
    nlinarith
  rw [hdiff]
  have hsk_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hdenom_pos : 0 < Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1) *
      (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) + 1)) := by positivity
  have hdenom_le : Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1) *
      (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) + 1)) ≤ 2 * (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by
    calc Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1) * (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) + 1))
        ≤ Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt ((k : ℝ) + 1)) := by
          gcongr
      _ = 2 * (Real.sqrt ((k : ℝ) + 1) ^ 2 * Real.sqrt ((k : ℝ) + 1)) := by ring
      _ = 2 * (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by rw [Real.sq_sqrt hk1_pos.le]
  rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) hdenom_pos, one_mul, mul_comm 2 _]
  simpa [mul_comm] using hdenom_le

private lemma sum_tail_rpow_three_halves (n : ℕ) :
    Summable (fun k : ℕ => ((k + n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      ∑' k : ℕ, ((k + n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  have hbound : ∀ k : ℕ, ((k + n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      2 * ((((k + n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) - (((k + n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) := by
    intro k
    have h := inv_rpow_three_halves_le_telescope (k + n + 1) (by omega)
    have hcast : ((k + n + 1 : ℕ) : ℝ) + 1 = ((k + n + 2 : ℕ) : ℝ) := by push_cast; ring
    rwa [hcast] at h
  have hnn : ∀ k : ℕ, 0 ≤ ((k + n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := fun k => by positivity
  have hle_part : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      2 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
    intro N
    calc ∑ k ∈ Finset.range N, ((k + n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ ∑ k ∈ Finset.range N,
            2 * ((((k + n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) - (((k + n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) :=
          Finset.sum_le_sum fun k _ => hbound k
      _ = 2 * (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) - ((N + n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [← Finset.mul_sum]
          congr 1
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            have hc1 : ((N + n + 1 : ℕ) : ℝ) = (N : ℝ) + (n : ℝ) + 1 := by push_cast; ring
            have hc2 : ((N + 1 + n + 1 : ℕ) : ℝ) = (N : ℝ) + (n : ℝ) + 2 := by push_cast; ring
            have hc3 : ((N + n + 2 : ℕ) : ℝ) = (N : ℝ) + (n : ℝ) + 2 := by push_cast; ring
            rw [hc1, hc2, hc3]; ring
      _ ≤ 2 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
          have : 0 ≤ ((N + n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
          linarith
  have hsum : Summable (fun k : ℕ => ((k + n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    summable_of_sum_range_le hnn hle_part
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hle_part⟩

private lemma log_pow_tail_sum (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      Summable (fun k : ℕ => (Real.log ((k + n + 3 : ℕ) : ℝ)) ^ p / ((k + n + 2 : ℕ) : ℝ) ^ 2) ∧
      ∑' k : ℕ, (Real.log ((k + n + 3 : ℕ) : ℝ)) ^ p / ((k + n + 2 : ℕ) : ℝ) ^ 2 ≤
        C * (Real.log ((n : ℝ) + 2)) ^ p / ((n : ℝ) + 1) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := log_le_rpow_const p hp
  refine ⟨2 ^ (p + 1) * C0, by positivity, fun n => ?_⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlogn_pos : 0 < Real.log ((n : ℝ) + 2) := log_add_two_pos n
  have hlogn_half : (1 / 2 : ℝ) < Real.log ((n : ℝ) + 2) := by
    calc (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
      _ ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith [show (0 : ℝ) ≤ n by positivity])
  have hterm : ∀ k : ℕ,
      (Real.log ((k + n + 3 : ℕ) : ℝ)) ^ p / ((k + n + 2 : ℕ) : ℝ) ^ 2 ≤
        (2 ^ p * C0 * (Real.log ((n : ℝ) + 2)) ^ p / ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) *
          ((k + n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro k
    let m : ℕ := k + n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let u : ℝ := ((m : ℝ) + 1) / ((n : ℝ) + 1)
    have hu_ge : 1 ≤ u := by
      dsimp [u, m]
      rw [one_le_div hn1_pos]
      push_cast; linarith
    have hm2_le : ((k + n + 3 : ℕ) : ℝ) ≤ ((n : ℝ) + 2) * (2 * u) := by
      have h1 : ((k + n + 3 : ℕ) : ℝ) = (m : ℝ) + 2 := by dsimp [m]; push_cast; ring
      have h2 : (m : ℝ) + 2 ≤ 2 * ((m : ℝ) + 1) := by linarith
      have h3 : ((m : ℝ) + 1) = u * ((n : ℝ) + 1) := by dsimp [u]; field_simp [hn1_pos.ne']
      have h4 : u * ((n : ℝ) + 1) ≤ u * ((n : ℝ) + 2) := by gcongr; linarith
      linarith
    have hlog_step : Real.log ((k + n + 3 : ℕ) : ℝ) ≤
        2 * Real.log ((n : ℝ) + 2) * (1 + Real.log (2 * u)) := by
      have h3pos : (0 : ℝ) < ((k + n + 3 : ℕ) : ℝ) := by positivity
      calc Real.log ((k + n + 3 : ℕ) : ℝ)
          ≤ Real.log (((n : ℝ) + 2) * (2 * u)) := Real.log_le_log h3pos hm2_le
        _ = Real.log ((n : ℝ) + 2) + Real.log (2 * u) :=
            Real.log_mul hn2_pos.ne' (by linarith)
        _ ≤ Real.log ((n : ℝ) + 2) * (2 * 1) + Real.log (2 * u) * (2 * Real.log ((n : ℝ) + 2)) := by
            have hnn_log2u : 0 ≤ Real.log (2 * u) := Real.log_nonneg (by linarith)
            nlinarith [hlogn_pos, hlogn_half]
        _ = 2 * Real.log ((n : ℝ) + 2) * (1 + Real.log (2 * u)) := by ring
    have hlog_pow : (Real.log ((k + n + 3 : ℕ) : ℝ)) ^ p ≤
        2 ^ p * (Real.log ((n : ℝ) + 2)) ^ p * (C0 * u ^ (1 / 2 : ℝ)) := by
      have hlog3_nn : 0 ≤ Real.log ((k + n + 3 : ℕ) : ℝ) := by
        apply Real.log_nonneg; norm_cast; omega
      calc (Real.log ((k + n + 3 : ℕ) : ℝ)) ^ p
          ≤ (2 * Real.log ((n : ℝ) + 2) * (1 + Real.log (2 * u))) ^ p :=
            pow_le_pow_left₀ hlog3_nn hlog_step p
        _ = 2 ^ p * (Real.log ((n : ℝ) + 2)) ^ p * (1 + Real.log (2 * u)) ^ p := by
            rw [mul_pow, mul_pow]
        _ ≤ 2 ^ p * (Real.log ((n : ℝ) + 2)) ^ p * (C0 * u ^ (1 / 2 : ℝ)) := by
            gcongr; exact hC0 u hu_ge
    have hpow_eq : u ^ (1 / 2 : ℝ) / ((k + n + 2 : ℕ) : ℝ) ^ 2 =
        ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((k + n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hk2_eq : ((k + n + 2 : ℕ) : ℝ) = (m : ℝ) + 1 := by dsimp [m]; push_cast; ring
      rw [hk2_eq]
      dsimp [u]
      rw [Real.div_rpow hm_pos.le hn1_pos.le, Real.rpow_neg hn1_pos.le,
        Real.rpow_neg hm_pos.le]
      have hmul : ((m : ℝ) + 1) ^ (1 / 2 : ℝ) * ((m : ℝ) + 1) ^ (3 / 2 : ℝ) = ((m : ℝ) + 1) ^ 2 := by
        rw [← Real.rpow_add hm_pos]; norm_num
      have hp1 : ((m : ℝ) + 1) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      have hp2 : ((m : ℝ) + 1) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      have hp3 : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn1_pos _).ne'
      rw [← hmul]
      field_simp [hp1, hp2, hp3]
    calc (Real.log ((k + n + 3 : ℕ) : ℝ)) ^ p / ((k + n + 2 : ℕ) : ℝ) ^ 2
        ≤ (2 ^ p * (Real.log ((n : ℝ) + 2)) ^ p * (C0 * u ^ (1 / 2 : ℝ))) / ((k + n + 2 : ℕ) : ℝ) ^ 2 := by
          gcongr
      _ = (2 ^ p * C0 * (Real.log ((n : ℝ) + 2)) ^ p) * (u ^ (1 / 2 : ℝ) / ((k + n + 2 : ℕ) : ℝ) ^ 2) := by
          ring
      _ = (2 ^ p * C0 * (Real.log ((n : ℝ) + 2)) ^ p) *
            (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((k + n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
          rw [hpow_eq]
      _ = (2 ^ p * C0 * (Real.log ((n : ℝ) + 2)) ^ p / ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) *
            ((k + n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg hn1_pos.le]; ring
  obtain ⟨hs_tail, hle_tail⟩ := sum_tail_rpow_three_halves n
  have hs_rhs : Summable (fun k : ℕ =>
      (2 ^ p * C0 * (Real.log ((n : ℝ) + 2)) ^ p / ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) *
        ((k + n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := hs_tail.mul_left _
  have hs_lhs : Summable (fun k : ℕ => (Real.log ((k + n + 3 : ℕ) : ℝ)) ^ p / ((k + n + 2 : ℕ) : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hterm hs_rhs
  refine ⟨hs_lhs, ?_⟩
  have hmul_inv : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((n : ℝ) + 1) ^ (1 / 2 : ℝ) = ((n : ℝ) + 1)⁻¹ := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hn1_pos.le, ← Real.rpow_add hn1_pos,
      show (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  calc ∑' k : ℕ, (Real.log ((k + n + 3 : ℕ) : ℝ)) ^ p / ((k + n + 2 : ℕ) : ℝ) ^ 2
      ≤ ∑' k : ℕ, (2 ^ p * C0 * (Real.log ((n : ℝ) + 2)) ^ p / ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) *
          ((k + n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := hs_lhs.tsum_le_tsum hterm hs_rhs
    _ = (2 ^ p * C0 * (Real.log ((n : ℝ) + 2)) ^ p / ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) *
          ∑' k : ℕ, ((k + n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
    _ ≤ (2 ^ p * C0 * (Real.log ((n : ℝ) + 2)) ^ p / ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) *
          (2 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = (2 ^ (p + 1) * C0) * (Real.log ((n : ℝ) + 2)) ^ p *
          (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) := by
          rw [pow_succ]; ring
    _ = (2 ^ (p + 1) * C0) * (Real.log ((n : ℝ) + 2)) ^ p / ((n : ℝ) + 1) := by
          rw [hmul_inv, div_eq_mul_inv]

private lemma integral_div_self_tendsto_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ico 0 1))
    (hf_nonneg : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ f t)
    (hf_mono : ∀ ⦃s t : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 → s ≤ t → f s ≤ f t)
    (hf_top : Tendsto f (𝓝[<] 1) atTop) :
    Tendsto (fun r : ℝ => (∫ t in (0 : ℝ)..r, f t) / (r * f r)) (𝓝[<] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r0 : ℝ := max (1 / 2) (1 - ε / 4)
  have hr0_ge : 1 / 2 ≤ r0 := le_max_left _ _
  have hr0_lt : r0 < 1 := max_lt (by norm_num) (by linarith)
  let M0 : ℝ := ∫ t in (0 : ℝ)..r0, f t
  have hM0_nn : 0 ≤ M0 := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    exact hf_nonneg t ⟨ht.1, ht.2.trans_lt hr0_lt⟩
  have hbig : ∀ᶠ r in 𝓝[<] (1 : ℝ), (4 * (M0 + 1)) / ε < f r :=
    (tendsto_atTop.mp hf_top) ((4 * (M0 + 1)) / ε + 1) |>.mono fun r hr => by linarith
  have hgt : ∀ᶠ r in 𝓝[<] (1 : ℝ), r0 < r :=
    eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds hr0_lt) fun r hr _ => hr)
  filter_upwards [hbig, hgt, self_mem_nhdsWithin] with r hr_big hr_gt hr_lt
  have hr_pos : 0 < r := by linarith
  have hfr_pos : 0 < f r := by
    have : 0 < (4 * (M0 + 1)) / ε := by positivity
    linarith
  have hsplit : ∫ t in (0 : ℝ)..r, f t = M0 + ∫ t in r0..r, f t := by
    have h1 : IntervalIntegrable f volume 0 r0 :=
      (hf_cont.mono (Icc_subset_Ico_right hr0_lt)).intervalIntegrable_of_Icc (by linarith)
    have h2 : IntervalIntegrable f volume r0 r :=
      (hf_cont.mono (fun t ht => ⟨by linarith [ht.1], ht.2.trans_lt hr_lt⟩)).intervalIntegrable_of_Icc hr_gt.le
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have htail : ∫ t in r0..r, f t ≤ (r - r0) * f r := by
    have hle : ∫ t in r0..r, f t ≤ ∫ _ in r0..r, f r := by
      apply intervalIntegral.integral_mono_on hr_gt.le
        ((hf_cont.mono (fun t ht => ⟨by linarith [ht.1], ht.2.trans_lt hr_lt⟩)).intervalIntegrable_of_Icc hr_gt.le)
        (continuous_const.intervalIntegrable _ _)
      intro t ht
      exact hf_mono ⟨by linarith [ht.1], ht.2.trans_lt hr_lt⟩ ⟨hr_pos.le, hr_lt⟩ ht.2
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
  have hnum_nn : 0 ≤ ∫ t in (0 : ℝ)..r, f t := by
    apply intervalIntegral.integral_nonneg hr_pos.le
    intro t ht
    exact hf_nonneg t ⟨ht.1, ht.2.trans_lt hr_lt⟩
  have hden_pos : 0 < r * f r := mul_pos hr_pos hfr_pos
  have hterm1 : M0 / (r * f r) ≤ ε / 2 := by
    rw [div_le_iff₀ hden_pos]
    rw [div_lt_iff₀ hε] at hr_big
    nlinarith [hr_big, hM0_nn, hr0_ge, hr_gt]
  have hterm2 : (r - r0) / r < ε / 2 := by
    have h1 : r - r0 < 1 - r0 := by linarith [mem_Iio.mp hr_lt]
    have h2 : 1 - r0 ≤ ε / 4 := by dsimp [r0]; linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 4)]
    rw [div_lt_iff₀ hr_pos]
    have h3 : (1 / 2 : ℝ) < r := by linarith
    nlinarith [h1, h2, h3, hε]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
  calc (∫ t in (0 : ℝ)..r, f t) / (r * f r)
      = M0 / (r * f r) + (∫ t in r0..r, f t) / (r * f r) := by rw [hsplit, add_div]
    _ ≤ M0 / (r * f r) + ((r - r0) * f r) / (r * f r) := by gcongr
    _ = M0 / (r * f r) + (r - r0) / r := by
        congr 1; field_simp [hr_pos.ne', hfr_pos.ne']
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

private lemma summable_nat_mul_rpow_of_lt {r₁ r : ℝ} (hr : 0 ≤ r) (hr1 : r < r₁) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * (r / r₁) ^ n) := by
  have hr1_pos : 0 < r₁ := by linarith
  have hnorm : ‖r / r₁‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hr1_pos.le), div_lt_one hr1_pos]
    exact hr1
  have h1 := summable_geometric_of_lt_one (div_nonneg hr hr1_pos.le) ((div_lt_one hr1_pos).mpr hr1)
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  simpa [add_mul, one_mul] using h2.add h1

private lemma power_series_deriv_summable {c : ℕ → ℂ}
    (hc : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ => ‖c n‖ * r ^ n))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖c (n + 1)‖ * r ^ n) := by
  let r₁ : ℝ := (r + 1) / 2
  have hr_lt : r < r₁ := by dsimp [r₁]; linarith
  have hr1_mem : r₁ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [r₁]; linarith, by dsimp [r₁]; linarith⟩
  have hr1_pos : 0 < r₁ := hr1_mem.1
  have hsum_c := hc r₁ hr1_mem
  have hq : Summable (fun n : ℕ => ((n : ℝ) + 1) * (r / r₁) ^ n) := summable_nat_mul_rpow_of_lt hr0 hr_lt
  obtain ⟨M, hM⟩ := hq.tendsto_atTop_zero.bddAbove_range
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ ((hsum_c.comp_injective Nat.succ_injective).mul_left (max M 0 / r₁))
  intro n
  have hle : ((n : ℝ) + 1) * (r / r₁) ^ n ≤ max M 0 :=
    (hM ⟨n, rfl⟩).trans (le_max_left M 0)
  have hpow : r ^ n = (r / r₁) ^ n * r₁ ^ n := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr1_pos.ne')]
  calc ((n : ℝ) + 1) * ‖c (n + 1)‖ * r ^ n
      = ‖c (n + 1)‖ * r₁ ^ (n + 1) * (((n : ℝ) + 1) * (r / r₁) ^ n / r₁) := by
          rw [hpow, pow_succ]; field_simp [hr1_pos.ne']
    _ ≤ ‖c (n + 1)‖ * r₁ ^ (n + 1) * (max M 0 / r₁) := by gcongr
    _ = max M 0 / r₁ * (‖c (n + 1)‖ * r₁ ^ (n + 1)) := by ring

private lemma power_series_hasDerivAt_complex {c : ℕ → ℂ}
    (hc : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ => ‖c n‖ * r ^ n))
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ => ∑' n : ℕ, c n * w ^ n)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * c (n + 1) * z ^ n) z := by
  let r₀ : ℝ := (‖z‖ + 1) / 2
  have hz_lt : ‖z‖ < r₀ := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith [norm_nonneg z]
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have hc_sum : Summable (fun n : ℕ => ‖c n‖ * r₀ ^ n) := hc r₀ ⟨hr₀_pos, hr₀_lt⟩
  have hderiv_sum : Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖c (n + 1)‖ * r₀ ^ n) :=
    power_series_deriv_summable hc hr₀_pos.le hr₀_lt
  have htu_f' : TendstoUniformlyOn
      (fun N w => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) * c (n + 1) * w ^ n)
      (fun w => ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * c (n + 1) * w ^ n) atTop (ball (0 : ℂ) r₀) := by
    exact tendstoUniformlyOn_tsum_nat
      (f := fun n (w : ℂ) => ((n + 1 : ℕ) : ℂ) * c (n + 1) * w ^ n) hderiv_sum
      (s := ball (0 : ℂ) r₀) (fun n w hw => by
        rw [mem_ball_zero_iff] at hw
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw.le n) (by positivity))
  refine hasDerivAt_of_tendstoUniformlyOn (f := fun N w => ∑ n ∈ Finset.range (N + 1), c n * w ^ n)
      isOpen_ball htu_f' ?_ ?_ (mem_ball_zero_iff.mpr hz_lt)
  · refine Eventually.of_forall fun N w _ => ?_
    have hterm : ∀ n : ℕ, HasDerivAt (fun x : ℂ => c n * x ^ n)
        (if n = 0 then 0 else ((n : ℕ) : ℂ) * c n * w ^ (n - 1)) w := by
      intro n
      cases n with
      | zero => simpa using hasDerivAt_const w (c 0)
      | succ m =>
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_pow (m + 1) w).const_mul (c (m + 1)))
    have hsum_d := HasDerivAt.fun_sum (u := Finset.range (N + 1)) fun n _ => hterm n
    have hsum_eq : (∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℂ) else ((n : ℕ) : ℂ) * c n * w ^ (n - 1)) =
        ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) * c (n + 1) * w ^ n := by
      rw [Finset.sum_range_succ']
      simp
    rwa [hsum_eq] at hsum_d
  · intro w hw
    rw [mem_ball_zero_iff] at hw
    have hs : Summable (fun n : ℕ => c n * w ^ n) := by
      refine Summable.of_norm_bounded hc_sum fun n => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw.le n) (norm_nonneg _)
    exact (hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

private lemma power_series_hasDerivAt_real {c : ℕ → ℝ}
    (hc : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ => |c n| * r ^ n))
    {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ => ∑' n : ℕ, c n * t ^ n)
      (∑' n : ℕ, ((n : ℝ) + 1) * c (n + 1) * x ^ n) x := by
  have hc' : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ => ‖(c n : ℂ)‖ * r ^ n) := by
    intro r hr; simpa [Complex.norm_real, Real.norm_eq_abs] using hc r hr
  have hx_ball : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨hx0, hx1⟩
  have hC := (power_series_hasDerivAt_complex hc' hx_ball).comp_ofReal
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hC
  have htsum_eq : ∀ u : ℕ → ℝ, (∑' n : ℕ, ((u n : ℂ))).re = ∑' n : ℕ, u n := by
    intro u
    by_cases hu : Summable u
    · have hm : Complex.ofRealCLM (∑' n : ℕ, u n) = ∑' n : ℕ, (u n : ℂ) :=
        Complex.ofRealCLM.map_tsum hu
      rw [← hm]; simp
    · have huC : ¬ Summable (fun n : ℕ => (u n : ℂ)) := by
        intro hC'; exact hu (by simpa using Complex.reCLM.summable hC')
      rw [tsum_eq_zero_of_not_summable hu, tsum_eq_zero_of_not_summable huC, Complex.zero_re]
  have hf_eq : (fun t : ℝ => (∑' n : ℕ, (c n : ℂ) * (t : ℂ) ^ n).re) =
      fun t : ℝ => ∑' n : ℕ, c n * t ^ n := by
    ext t
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_mul] using htsum_eq (fun n => c n * t ^ n)
  have hd_eq : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * (c (n + 1) : ℂ) * (x : ℂ) ^ n).re =
      ∑' n : ℕ, ((n : ℝ) + 1) * c (n + 1) * x ^ n := by
    have hcongr : (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * (c (n + 1) : ℂ) * (x : ℂ) ^ n) =
        fun n : ℕ => (((((n : ℝ) + 1) * c (n + 1) * x ^ n : ℝ) : ℂ)) := by
      ext n; push_cast; ring
    rw [hcongr]
    exact htsum_eq (fun n => ((n : ℝ) + 1) * c (n + 1) * x ^ n)
  have hre' : HasDerivAt (fun t : ℝ => (∑' n : ℕ, (c n : ℂ) * (t : ℂ) ^ n).re)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * (c (n + 1) : ℂ) * (x : ℂ) ^ n).re x := by
    simpa [Function.comp_def] using hre
  rwa [hf_eq, hd_eq] at hre'

private lemma differentiableOn_ball_hasSum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ => (iteratedDeriv n f 0 / (n.factorial : ℂ)) * z ^ n) (f z) := by
  let r : ℝ := (‖z‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
  have hr_lt : r < 1 := by dsimp [r]; rw [mem_ball_zero_iff] at hz; linarith
  have hz_lt : ‖z‖ < r := by dsimp [r]; rw [mem_ball_zero_iff] at hz; linarith
  let rnn : NNReal := ⟨r, hr_pos.le⟩
  have hsub : closedBall (0 : ℂ) rnn ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball (by simpa [rnn])
  have hp := (hf.mono hsub).hasFPowerSeriesOnBall (by exact_mod_cast hr_pos : (0 : NNReal) < rnn)
  have hana : AnalyticAt ℂ f 0 := hf.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have heq := hana.hasFPowerSeriesAt.eq_formalMultilinearSeries hp.hasFPowerSeriesAt
  have hsum := hp.hasSum (y := z) (by rw [mem_eball_zero_iff, enorm_lt_coe]; exact hz_lt)
  rw [zero_add, ← heq] at hsum
  simpa [FormalMultilinearSeries.ofScalars, smul_eq_mul, mul_comm] using hsum

private lemma tendsto_intervalIntegral_of_tendstoUniformlyOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℕ → ℝ → E} {g : ℝ → E} {a b : ℝ}
    (htu : TendstoUniformlyOn F g atTop (Set.uIcc a b))
    (hF : ∀ N, IntervalIntegrable (F N) volume a b)
    (hg : IntervalIntegrable g volume a b) :
    Tendsto (fun N => ∫ x in a..b, F N x) atTop (𝓝 (∫ x in a..b, g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let L : ℝ := |b - a| + 1
  have hL : 0 < L := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp htu (ε / L) (div_pos hε hL))
  refine eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hF N) hg]
  have hle : ‖∫ x in a..b, (F N x - g x)‖ ≤ (ε / L) * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ Set.uIcc a b := Set.Ioc_subset_Icc_self hx
    have hd := hN₀ N hN x hx'
    rw [dist_comm, dist_eq_norm] at hd
    exact hd.le
  calc ‖∫ x in a..b, (F N x - g x)‖
      ≤ (ε / L) * |b - a| := hle
    _ < (ε / L) * L := by gcongr; dsimp [L]; linarith
    _ = ε := div_mul_cancel₀ ε hL.ne'

private lemma exp_I_mul_sub_integral (k n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((k : ℂ) - (n : ℂ)) * (θ : ℂ)) =
      if k = n then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hkn
  · subst hkn
    simp [intervalIntegral.integral_const]
  · have hm : Complex.I * ((k : ℂ) - (n : ℂ)) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero ?_
      intro h; apply hkn
      have h' : (k : ℂ) = (n : ℂ) := sub_eq_zero.mp h
      exact_mod_cast h'
    let F : ℝ → ℂ := fun θ =>
      Complex.exp (Complex.I * ((k : ℂ) - (n : ℂ)) * (θ : ℂ)) / (Complex.I * ((k : ℂ) - (n : ℂ)))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * ((k : ℂ) - (n : ℂ)) * (θ : ℂ))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ => Complex.I * ((k : ℂ) - (n : ℂ)) * (t : ℂ))
          (Complex.I * ((k : ℂ) - (n : ℂ))) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt).const_mul (Complex.I * ((k : ℂ) - (n : ℂ)))
      have hd := hlin.cexp.div_const (Complex.I * ((k : ℂ) - (n : ℂ)))
      change HasDerivAt F _ θ at hd
      rwa [mul_div_cancel_right₀ _ hm] at hd
    have hcont : Continuous (fun θ : ℝ => Complex.exp (Complex.I * ((k : ℂ) - (n : ℂ)) * (θ : ℂ))) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have h2pi : Complex.exp (Complex.I * ((k : ℂ) - (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨(k : ℤ) - (n : ℤ), ?_⟩
      push_cast; ring
    dsimp [F]
    simp only [mul_zero, Complex.exp_zero]
    rw [show Complex.I * ((k : ℂ) - (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) =
      Complex.I * ((k : ℂ) - (n : ℂ)) * (2 * Real.pi : ℂ) by push_cast; ring] at h2pi
    push_cast
    rw [h2pi, sub_self]

private lemma circle_fourier_coeff {c : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hc : Summable (fun k : ℕ => ‖c k‖ * r ^ k)) (n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑' k : ℕ, c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
      (2 * Real.pi : ℂ) * (c n * (r : ℂ) ^ n) := by
  have htu0 : TendstoUniformlyOn
      (fun N (θ : ℝ) => ∑ k ∈ Finset.range N, c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      (fun (θ : ℝ) => ∑' k : ℕ, c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      atTop (Set.uIcc (0 : ℝ) (2 * Real.pi)) :=
    tendstoUniformlyOn_tsum_nat
      (f := fun k (θ : ℝ) => c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      hc (s := Set.uIcc (0 : ℝ) (2 * Real.pi)) (fun k θ _ => by
        rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
          show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I,
          mul_one,
          show -Complex.I * (n : ℂ) * (θ : ℂ) = ((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
  have htu : TendstoUniformlyOn
      (fun N (θ : ℝ) => (∑ k ∈ Finset.range N, c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      (fun (θ : ℝ) => (∑' k : ℕ, c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      atTop (Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
    simpa only [Finset.sum_mul, ← tsum_mul_right] using htu0
  have hcont_lim : Continuous (fun θ : ℝ =>
      (∑' k : ℕ, c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) := by
    have hs := continuous_tsum (f := fun k (θ : ℝ) => c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k)
      (fun k => by fun_prop) hc (fun k θ => by
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
          show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one])
    exact hs.mul (by fun_prop)
  have hlim := tendsto_intervalIntegral_of_tendstoUniformlyOn htu
    (fun N => Continuous.intervalIntegrable
      ((continuous_finsetSum _ fun k _ =>
        continuous_const.mul ((continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).cexp)).pow k)).mul
        ((continuous_const.mul Complex.continuous_ofReal).cexp)) _ _)
    (hcont_lim.intervalIntegrable _ _)
  have hpart : ∀ N : ℕ, n < N →
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ k ∈ Finset.range N, c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) *
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
        (2 * Real.pi : ℂ) * (c n * (r : ℂ) ^ n) := by
    intro N hnN
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    have hterm : ∀ k : ℕ,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k *
            Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
          if k = n then (2 * Real.pi : ℂ) * (c n * (r : ℂ) ^ n) else 0 := by
      intro k
      have heq : (fun θ : ℝ => c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k *
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) =
          fun θ : ℝ => (c k * (r : ℂ) ^ k) * Complex.exp (Complex.I * ((k : ℂ) - (n : ℂ)) * (θ : ℂ)) := by
        ext θ
        rw [mul_pow, ← Complex.exp_nat_mul]
        calc c k * ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ)))) *
              Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))
            = c k * (r : ℂ) ^ k * (Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) *
                Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) := by ring
          _ = c k * (r : ℂ) ^ k * Complex.exp (Complex.I * ((k : ℂ) - (n : ℂ)) * (θ : ℂ)) := by
              rw [← Complex.exp_add]; congr 2; ring
      rw [heq, intervalIntegral.integral_const_mul, exp_I_mul_sub_integral]
      split_ifs with hkn
      · subst hkn; ring
      · simp
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_range.mpr hnN]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨n + 1, fun N hN => (hpart N hN).symm⟩))

private lemma circle_parseval_sq {c : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hc : Summable (fun k : ℕ => ‖c k‖ * r ^ k)) :
    (∀ N : ℕ, ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 * r ^ (2 * k) ≤
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑' k : ℕ, c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k‖ ^ 2) ∧
    (Summable (fun k : ℕ => ‖c k‖ ^ 2 * r ^ (2 * k)) →
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑' k : ℕ, c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k‖ ^ 2 ≤
      ∑' k : ℕ, ‖c k‖ ^ 2 * r ^ (2 * k)) := by
  let f : ℝ → ℂ := fun θ => ∑' k : ℕ, c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k
  let S : ℕ → ℝ → ℂ := fun M θ => ∑ k ∈ Finset.range M, c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k
  have htu : TendstoUniformlyOn S f atTop (Set.uIcc 0 (2 * Real.pi)) :=
    tendstoUniformlyOn_tsum_nat hc (s := Set.uIcc 0 (2 * Real.pi)) fun k θ _ => by
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
        show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hf_bdd : ∃ B : ℝ, ∀ θ : ℝ, ‖f θ‖ ≤ B := by
    refine ⟨∑' k : ℕ, ‖c k‖ * r ^ k, fun θ => ?_⟩
    have hsm : Summable (fun k : ℕ => c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) := by
      refine Summable.of_norm_bounded hc fun k => ?_
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
        show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    calc ‖f θ‖ ≤ ∑' k : ℕ, ‖c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k‖ := norm_tsum_le_tsum_norm hsm.norm
      _ = ∑' k : ℕ, ‖c k‖ * r ^ k := by
          congr 1; ext k
          rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
            show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  obtain ⟨B, hB⟩ := hf_bdd
  have hS_bdd : ∀ M θ, ‖S M θ‖ ≤ ∑' k : ℕ, ‖c k‖ * r ^ k := by
    intro M θ
    calc ‖S M θ‖ ≤ ∑ k ∈ Finset.range M, ‖c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range M, ‖c k‖ * r ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
            show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      _ ≤ ∑' k : ℕ, ‖c k‖ * r ^ k := hc.sum_le_tsum _ (fun k _ => by positivity)
  have htu_sq : TendstoUniformlyOn (fun M θ => ‖S M θ‖ ^ 2) (fun θ => ‖f θ‖ ^ 2)
      atTop (Set.uIcc 0 (2 * Real.pi)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let M0 : ℝ := B + (∑' k : ℕ, ‖c k‖ * r ^ k) + 1
    have hM0_pos : 0 < M0 := by
      have : 0 ≤ B := (norm_nonneg (f 0)).trans (hB 0)
      have : 0 ≤ ∑' k : ℕ, ‖c k‖ * r ^ k := tsum_nonneg fun k => by positivity
      positivity
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp htu (ε / M0) (div_pos hε hM0_pos))
    refine eventually_atTop.mpr ⟨N0, fun M hM θ hθ => ?_⟩
    have hd := hN0 M hM θ hθ
    rw [dist_comm, dist_eq_norm] at hd
    rw [Real.dist_eq, show ‖f θ‖ ^ 2 - ‖S M θ‖ ^ 2 = (‖f θ‖ - ‖S M θ‖) * (‖f θ‖ + ‖S M θ‖) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖f θ‖ + ‖S M θ‖)]
    have h1 : |‖f θ‖ - ‖S M θ‖| ≤ ‖S M θ - f θ‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le (S M θ) (f θ)
    have h2 : ‖f θ‖ + ‖S M θ‖ < M0 := by linarith [hB θ, hS_bdd M θ]
    calc |‖f θ‖ - ‖S M θ‖| * (‖f θ‖ + ‖S M θ‖)
        ≤ ‖S M θ - f θ‖ * (‖f θ‖ + ‖S M θ‖) := by gcongr
      _ < (ε / M0) * M0 := mul_lt_mul' hd.le h2 (by positivity) (div_pos hε hM0_pos)
      _ = ε := div_mul_cancel₀ ε hM0_pos.ne'
  have hcont_f : Continuous f :=
    continuous_tsum (f := fun k (θ : ℝ) => c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k)
      (fun k => by fun_prop) hc (fun k θ => by
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
          show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hS_cont : ∀ M : ℕ, Continuous (S M) := fun M =>
    continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).cexp)).pow k)
  have hlim_int : Tendsto (fun M => ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S M θ‖ ^ 2)
      atTop (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ ^ 2)) :=
    tendsto_intervalIntegral_of_tendstoUniformlyOn htu_sq
      (fun M => (((hS_cont M).norm).pow 2).intervalIntegrable _ _)
      (((hcont_f.norm).pow 2).intervalIntegrable _ _)
  have hpart_eq : ∀ M : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S M θ‖ ^ 2 =
        2 * Real.pi * ∑ k ∈ Finset.range M, ‖c k‖ ^ 2 * r ^ (2 * k) := by
    intro M
    let g : ℝ → ℂ := fun θ => ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
      (c j * starRingEnd ℂ (c k) * (r : ℂ) ^ (j + k)) *
        Complex.exp (Complex.I * ((j : ℂ) - (k : ℂ)) * (θ : ℂ))
    have hg_cont : Continuous g :=
      continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).cexp)
    have hnorm_eq : ∀ θ : ℝ, ‖S M θ‖ ^ 2 = (g θ).re := by
      intro θ
      have h1 : (‖S M θ‖ ^ 2 : ℂ) = S M θ * starRingEnd ℂ (S M θ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have h2 : S M θ * starRingEnd ℂ (S M θ) = g θ := by
        dsimp [S, g]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_pow, map_mul, Complex.conj_ofReal,
          show starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) by
            rw [← Complex.exp_conj]; congr 1; simp,
          mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        have he : Complex.exp ((j : ℂ) * (Complex.I * (θ : ℂ))) *
            Complex.exp ((k : ℂ) * (-Complex.I * (θ : ℂ))) =
            Complex.exp (Complex.I * ((j : ℂ) - (k : ℂ)) * (θ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        calc c j * ((r : ℂ) ^ j * Complex.exp ((j : ℂ) * (Complex.I * (θ : ℂ)))) *
              (starRingEnd ℂ (c k) * ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * (-Complex.I * (θ : ℂ)))))
            = (c j * starRingEnd ℂ (c k) * ((r : ℂ) ^ j * (r : ℂ) ^ k)) *
                (Complex.exp ((j : ℂ) * (Complex.I * (θ : ℂ))) *
                  Complex.exp ((k : ℂ) * (-Complex.I * (θ : ℂ)))) := by ring
          _ = _ := by rw [← pow_add, he]
      have h3 : ‖S M θ‖ ^ 2 = (g θ).re := by
        have h' := congrArg Complex.re (h1.trans h2)
        have hre : ((‖S M θ‖ ^ 2 : ℝ) : ℂ).re = ‖S M θ‖ ^ 2 := Complex.ofReal_re _
        simpa only [← Complex.ofReal_pow, hre] using h'
      exact h3
    simp_rw [hnorm_eq]
    have hre_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ).re =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ).re := by
      simpa [Complex.reCLM_apply] using
        Complex.reCLM.intervalIntegral_comp_comm (hg_cont.intervalIntegrable _ _)
    rw [hre_int]
    have hg_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
        (2 * Real.pi : ℂ) * ∑ k ∈ Finset.range M, c k * starRingEnd ℂ (c k) * (r : ℂ) ^ (2 * k) := by
      dsimp [g]
      have hterm_cont : ∀ j k : ℕ, Continuous (fun θ : ℝ =>
          (c j * starRingEnd ℂ (c k) * (r : ℂ) ^ (j + k)) *
            Complex.exp (Complex.I * ((j : ℂ) - (k : ℂ)) * (θ : ℂ))) := fun j k =>
        continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).cexp)
      rw [intervalIntegral.integral_finsetSum fun j _ =>
        (continuous_finsetSum _ fun k _ => hterm_cont j k).intervalIntegrable _ _]
      have hinner : ∀ j ∈ Finset.range M,
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k ∈ Finset.range M,
            (c j * starRingEnd ℂ (c k) * (r : ℂ) ^ (j + k)) *
              Complex.exp (Complex.I * ((j : ℂ) - (k : ℂ)) * (θ : ℂ)) =
          (2 * Real.pi : ℂ) * (c j * starRingEnd ℂ (c j) * (r : ℂ) ^ (2 * j)) := by
        intro j hj
        rw [intervalIntegral.integral_finsetSum fun k _ => (hterm_cont j k).intervalIntegrable _ _]
        have hterm : ∀ k : ℕ,
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (c j * starRingEnd ℂ (c k) * (r : ℂ) ^ (j + k)) *
                Complex.exp (Complex.I * ((j : ℂ) - (k : ℂ)) * (θ : ℂ)) =
              if j = k then (2 * Real.pi : ℂ) * (c j * starRingEnd ℂ (c j) * (r : ℂ) ^ (2 * j)) else 0 := by
          intro k
          rw [intervalIntegral.integral_const_mul, exp_I_mul_sub_integral]
          split_ifs with hjk
          · subst hjk; rw [two_mul]; ring
          · simp
        simp_rw [hterm]
        rw [Finset.sum_ite_eq]
        simp [hj]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    rw [hg_int]
    have hre_sum : ((2 * Real.pi : ℂ) * ∑ k ∈ Finset.range M, c k * starRingEnd ℂ (c k) * (r : ℂ) ^ (2 * k)).re =
        2 * Real.pi * ∑ k ∈ Finset.range M, ‖c k‖ ^ 2 * r ^ (2 * k) := by
      have hterm_re : ∀ k : ℕ, (c k * starRingEnd ℂ (c k) * (r : ℂ) ^ (2 * k)).re = ‖c k‖ ^ 2 * r ^ (2 * k) := by
        intro k
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => hterm_re k
    exact hre_sum
  constructor
  · intro N
    have hle : ∀ M : ℕ, N ≤ M →
        ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 * r ^ (2 * k) ≤
          (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S M θ‖ ^ 2 := by
      intro M hNM
      rw [hpart_eq M]
      have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
      rw [one_div, inv_mul_cancel_left₀ h2pi]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) fun _ _ _ => by positivity
    have hlim' := hlim_int.const_mul (1 / (2 * Real.pi))
    exact ge_of_tendsto hlim' (eventually_atTop.mpr ⟨N, hle⟩)
  · intro hsum2
    have hle : ∀ M : ℕ,
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S M θ‖ ^ 2 ≤
          ∑' k : ℕ, ‖c k‖ ^ 2 * r ^ (2 * k) := by
      intro M
      rw [hpart_eq M]
      have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
      rw [one_div, inv_mul_cancel_left₀ h2pi]
      exact hsum2.sum_le_tsum _ fun k _ => by positivity
    have hlim' := hlim_int.const_mul (1 / (2 * Real.pi))
    exact le_of_tendsto hlim' (Eventually.of_forall hle)

private lemma primitive_hasDerivAt_on_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun u => ∫ t in a..u, f t) (Icc a b) ∧
      ∀ u ∈ Ioo a b, HasDerivAt (fun u => ∫ t in a..u, f t) (f u) u := by
  have hint : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hintOn : IntegrableOn f (Set.uIcc a b) volume := by
    rw [Set.uIcc_of_le hab]; exact hf.integrableOn_Icc
  have hcont : ContinuousOn (fun u => ∫ t in a..u, f t) (Icc a b) := by
    simpa only [Set.uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hintOn
  refine ⟨hcont, fun u hu => ?_⟩
  have hcont_u : ContinuousAt f u := hf.continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hmeas_u : StronglyMeasurableAtFilter f (𝓝 u) volume :=
    ⟨Icc a b, Icc_mem_nhds hu.1 hu.2, hf.aestronglyMeasurable measurableSet_Icc⟩
  have hint_u : IntervalIntegrable f volume a u :=
    hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hu.1.le, hu.2.le⟩)))
  exact intervalIntegral.integral_hasDerivAt_right hint_u hmeas_u hcont_u

/-! ## Section 2: Normalization, A(r) ~ 1/(1-r), and E(r) = O(L(r)/(1-r)) -/

private structure RecData where
  v : ℕ → ℝ
  K : ℕ → ℕ → ℝ
  c : ℝ
  hc : 0 < c
  hv0 : 0 < v 0
  hK : ∀ i j, c ≤ K i j ∧ K i j ≤ 1 ∧ 1 - K i j ≤ 2 / ((i : ℝ) + 1) + 2 / ((j : ℝ) + 1)
  hrec : ∀ m : ℕ, ((m : ℝ) + 1) * v (m + 1) =
    ∑ i ∈ Finset.range (m + 1), K i (m - i) * v i * v (m - i)

private lemma v_bounds (d : RecData) (n : ℕ) :
    d.c ^ n * d.v 0 ^ (n + 1) ≤ d.v n ∧ d.v n ≤ d.v 0 ^ (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hrec := d.hrec m
      have hterm : ∀ i ∈ Finset.range (m + 1),
          d.c ^ (m + 1) * d.v 0 ^ (m + 2) ≤ d.K i (m - i) * d.v i * d.v (m - i) ∧
          d.K i (m - i) * d.v i * d.v (m - i) ≤ d.v 0 ^ (m + 2) := by
        intro i hi
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := ih i (by omega)
        have h2 := ih (m - i) (by omega)
        have hK := d.hK i (m - i)
        have hvi_nn : 0 ≤ d.v i := le_trans (mul_nonneg (pow_nonneg d.hc.le _) (pow_nonneg d.hv0.le _)) h1.1
        have hvmi_nn : 0 ≤ d.v (m - i) := le_trans (mul_nonneg (pow_nonneg d.hc.le _) (pow_nonneg d.hv0.le _)) h2.1
        have hpow_c : d.c * d.c ^ i * d.c ^ (m - i) = d.c ^ (m + 1) := by
          rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
        have hpow_v : d.v 0 ^ (i + 1) * d.v 0 ^ (m - i + 1) = d.v 0 ^ (m + 2) := by
          rw [← pow_add]; congr 1; omega
        constructor
        · calc d.c ^ (m + 1) * d.v 0 ^ (m + 2)
              = d.c * (d.c ^ i * d.v 0 ^ (i + 1)) * (d.c ^ (m - i) * d.v 0 ^ (m - i + 1)) := by
                  rw [← hpow_c, ← hpow_v]; ring
            _ ≤ d.K i (m - i) * d.v i * d.v (m - i) := by
                have hA : d.c * (d.c ^ i * d.v 0 ^ (i + 1)) ≤ d.K i (m - i) * d.v i :=
                  mul_le_mul hK.1 h1.1 (mul_nonneg (pow_nonneg d.hc.le _) (pow_nonneg d.hv0.le _)) (le_trans d.hc.le hK.1)
                exact mul_le_mul hA h2.1 (mul_nonneg (pow_nonneg d.hc.le _) (pow_nonneg d.hv0.le _))
                  (mul_nonneg (le_trans d.hc.le hK.1) hvi_nn)
        · calc d.K i (m - i) * d.v i * d.v (m - i)
              ≤ 1 * d.v 0 ^ (i + 1) * d.v 0 ^ (m - i + 1) := by
                have hA : d.K i (m - i) * d.v i ≤ 1 * d.v 0 ^ (i + 1) :=
                  mul_le_mul hK.2.1 h1.2 hvi_nn zero_le_one
                have hv0 := d.hv0
                exact mul_le_mul hA h2.2 hvmi_nn (by positivity)
            _ = d.v 0 ^ (m + 2) := by rw [one_mul, hpow_v]
      constructor
      · have hsum_lo : ((m : ℝ) + 1) * (d.c ^ (m + 1) * d.v 0 ^ (m + 2)) ≤
            ∑ i ∈ Finset.range (m + 1), d.K i (m - i) * d.v i * d.v (m - i) := by
          calc ((m : ℝ) + 1) * (d.c ^ (m + 1) * d.v 0 ^ (m + 2))
              = ∑ _ ∈ Finset.range (m + 1), d.c ^ (m + 1) * d.v 0 ^ (m + 2) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ i ∈ Finset.range (m + 1), d.K i (m - i) * d.v i * d.v (m - i) :=
                  Finset.sum_le_sum fun i hi => (hterm i hi).1
        rw [← hrec] at hsum_lo
        exact le_of_mul_le_mul_left hsum_lo hm_pos
      · have hsum_hi : ∑ i ∈ Finset.range (m + 1), d.K i (m - i) * d.v i * d.v (m - i) ≤
            ((m : ℝ) + 1) * d.v 0 ^ (m + 2) := by
          calc ∑ i ∈ Finset.range (m + 1), d.K i (m - i) * d.v i * d.v (m - i)
              ≤ ∑ _ ∈ Finset.range (m + 1), d.v 0 ^ (m + 2) :=
                  Finset.sum_le_sum fun i hi => (hterm i hi).2
            _ = ((m : ℝ) + 1) * d.v 0 ^ (m + 2) := by simp [Finset.sum_const, nsmul_eq_mul]
        rw [← hrec] at hsum_hi
        exact le_of_mul_le_mul_left hsum_hi hm_pos

private lemma v_pos (d : RecData) (n : ℕ) : 0 < d.v n :=
  lt_of_lt_of_le (mul_pos (pow_pos d.hc n) (pow_pos d.hv0 (n + 1))) (v_bounds d n).1

private noncomputable def R_set (d : RecData) : Set ℝ :=
  { r : ℝ | 0 ≤ r ∧ BddAbove (Set.range (fun n => d.v n * r ^ n)) }

private noncomputable def R_rad (d : RecData) : ℝ := sSup (R_set d)

private lemma R_set_bdd (d : RecData) :
    (1 / (2 * d.v 0)) ∈ R_set d ∧ ∀ r ∈ R_set d, r ≤ 1 / (d.c * d.v 0) := by
  have hc := d.hc
  have hv0 := d.hv0
  constructor
  · refine ⟨by positivity, ⟨d.v 0, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    have hfac : d.v 0 * (1 / (2 * d.v 0)) = 1 / 2 := by field_simp [hv0.ne']
    calc d.v n * (1 / (2 * d.v 0)) ^ n
        ≤ d.v 0 ^ (n + 1) * (1 / (2 * d.v 0)) ^ n := by gcongr; exact (v_bounds d n).2
      _ = d.v 0 * (1 / 2 : ℝ) ^ n := by rw [pow_succ', mul_assoc, ← mul_pow, hfac]
      _ ≤ d.v 0 * 1 := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = d.v 0 := mul_one _
  · intro r hr
    by_contra! hgt
    have hq : 1 < d.c * d.v 0 * r := by
      have hpos : 0 < d.c * d.v 0 := mul_pos d.hc d.hv0
      rw [div_lt_iff₀ hpos] at hgt
      linarith
    obtain ⟨M, hM⟩ := hr.2
    have hpow : Tendsto (fun n : ℕ => d.v 0 * (d.c * d.v 0 * r) ^ n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hq).const_mul_atTop d.hv0
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp hpow (M + 1)).exists
    have hle := hM ⟨n, rfl⟩
    have hge : d.v 0 * (d.c * d.v 0 * r) ^ n ≤ d.v n * r ^ n := by
      calc d.v 0 * (d.c * d.v 0 * r) ^ n
          = (d.c ^ n * d.v 0 ^ (n + 1)) * r ^ n := by
              rw [mul_pow, mul_pow, pow_succ]; ring
        _ ≤ d.v n * r ^ n := mul_le_mul_of_nonneg_right (v_bounds d n).1 (pow_nonneg hr.1 n)
    linarith

private lemma R_rad_pos (d : RecData) : 0 < R_rad d := by
  have ⟨hmem, hle⟩ := R_set_bdd d
  have hbdd : BddAbove (R_set d) := ⟨1 / (d.c * d.v 0), fun r hr => hle r hr⟩
  have h1 : 1 / (2 * d.v 0) ≤ R_rad d := le_csSup hbdd hmem
  have hv0 := d.hv0
  have : 0 < 1 / (2 * d.v 0) := by positivity
  linarith

private noncomputable def a_seq (d : RecData) (n : ℕ) : ℝ := R_rad d ^ (n + 1) * d.v n

private lemma a_pos (d : RecData) (n : ℕ) : 0 < a_seq d n :=
  mul_pos (pow_pos (R_rad_pos d) (n + 1)) (v_pos d n)

private lemma a_rec (d : RecData) (m : ℕ) :
    ((m : ℝ) + 1) * a_seq d (m + 1) =
      ∑ i ∈ Finset.range (m + 1), d.K i (m - i) * a_seq d i * a_seq d (m - i) := by
  dsimp [a_seq]
  rw [mul_left_comm, d.hrec m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : R_rad d ^ (m + 1 + 1) = R_rad d ^ (i + 1) * R_rad d ^ (m - i + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]; ring

private lemma a_summable_real (d : RecData) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => a_seq d n * r ^ n) := by
  have hR := R_rad_pos d
  have hrR : r * R_rad d < R_rad d := by nlinarith
  have hne : (R_set d).Nonempty := ⟨_, (R_set_bdd d).1⟩
  obtain ⟨r', hr'mem, hr'lt⟩ := exists_lt_of_lt_csSup hne hrR
  have hr'_pos : 0 < r' := by
    have : 0 ≤ r * R_rad d := mul_nonneg hr0 hR.le
    linarith
  obtain ⟨M, hM⟩ := hr'mem.2
  have hM_nn : 0 ≤ M := le_trans (mul_nonneg (v_pos d 0).le (pow_nonneg hr'mem.1 0)) (hM ⟨0, rfl⟩)
  let q : ℝ := (r * R_rad d) / r'
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hr0 hR.le) hr'_pos.le
  have hq1 : q < 1 := (div_lt_one hr'_pos).mpr hr'lt
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (a_pos d n).le (pow_nonneg hr0 n)) (fun n => ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (R_rad d * M))
  have hpow : a_seq d n * r ^ n = R_rad d * (d.v n * r' ^ n) * q ^ n := by
    dsimp [a_seq, q]
    rw [div_pow, mul_pow, pow_succ']
    field_simp [hr'_pos.ne']
  rw [hpow]
  have hv_le : d.v n * r' ^ n ≤ M := hM ⟨n, rfl⟩
  calc R_rad d * (d.v n * r' ^ n) * q ^ n
      ≤ R_rad d * M * q ^ n := by gcongr
    _ = R_rad d * M * q ^ n := rfl

private lemma a_summable_complex (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => (a_seq d n : ℂ) * z ^ n) := by
  refine Summable.of_norm_bounded (a_summable_real d (norm_nonneg z) hz) fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (a_pos d n).le]

private lemma a_not_bdd (d : RecData) {s : ℝ} (hs : 1 < s) :
    ¬ BddAbove (Set.range (fun n : ℕ => a_seq d n * s ^ n)) := by
  have hR := R_rad_pos d
  intro hbdd
  obtain ⟨M, hM⟩ := hbdd
  have hmem : s * R_rad d ∈ R_set d := by
    refine ⟨mul_nonneg (by linarith) hR.le, ⟨M / R_rad d, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    have hle : a_seq d n * s ^ n ≤ M := hM ⟨n, rfl⟩
    rw [le_div_iff₀ hR]
    calc d.v n * (s * R_rad d) ^ n * R_rad d
        = (R_rad d ^ (n + 1) * d.v n) * s ^ n := by rw [mul_pow, pow_succ']; ring
      _ ≤ M := hle
  have hbdd_R : BddAbove (R_set d) := ⟨1 / (d.c * d.v 0), fun r hr => (R_set_bdd d).2 r hr⟩
  have hle_R : s * R_rad d ≤ R_rad d := le_csSup hbdd_R hmem
  nlinarith

private noncomputable def e_seq (d : RecData) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (1 - d.K i (n - i)) * a_seq d i * a_seq d (n - i)

private lemma e_nonneg (d : RecData) (n : ℕ) : 0 ≤ e_seq d n := by
  refine Finset.sum_nonneg fun i _ => ?_
  have hK := (d.hK i (n - i)).2.1
  have hai := (a_pos d i).le
  have haj := (a_pos d (n - i)).le
  positivity

private lemma a_sq_eq_rec_add_e (d : RecData) (n : ℕ) :
    ((n : ℝ) + 1) * a_seq d (n + 1) + e_seq d n =
      ∑ i ∈ Finset.range (n + 1), a_seq d i * a_seq d (n - i) := by
  rw [a_rec, e_seq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma e_le_a_conv (d : RecData) (n : ℕ) :
    e_seq d n ≤ ∑ i ∈ Finset.range (n + 1), a_seq d i * a_seq d (n - i) := by
  have ha1 := (a_pos d (n + 1)).le
  have h1 : 0 ≤ ((n : ℝ) + 1) * a_seq d (n + 1) := by positivity
  linarith [a_sq_eq_rec_add_e d n]

private lemma e_summable_real (d : RecData) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => e_seq d n * r ^ n) := by
  have ha := a_summable_real d hr0 hr1
  have ha_nn : ∀ n, 0 ≤ a_seq d n := fun n => (a_pos d n).le
  have hprod : Summable (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (a_seq d i * r ^ i) * (a_seq d (n - i) * r ^ (n - i))) := by
    refine summable_of_sum_range_le (c := (∑' i : ℕ, a_seq d i * r ^ i) ^ 2)
      (fun n => Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (ha_nn _) (pow_nonneg hr0 _))
        (mul_nonneg (ha_nn _) (pow_nonneg hr0 _))) fun N => ?_
    calc ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), (a_seq d i * r ^ i) * (a_seq d (n - i) * r ^ (n - i))
        ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (a_seq d i * r ^ i) * (a_seq d j * r ^ j) := by
          have hsub : (((Finset.range N).sigma (fun n => Finset.range (n + 1))).image
              (fun p : Σ _ : ℕ, ℕ => (p.2, p.1 - p.2))) ⊆ Finset.range N ×ˢ Finset.range N := by
            intro x hx
            rw [Finset.mem_image] at hx
            rcases hx with ⟨⟨n, i⟩, hp, rfl⟩
            rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
            omega
          have hinj : Set.InjOn (fun p : Σ _ : ℕ, ℕ => (p.2, p.1 - p.2))
              ((Finset.range N).sigma (fun n => Finset.range (n + 1))) := by
            rintro ⟨n1, i1⟩ h1 ⟨n2, i2⟩ h2 heq
            rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at h1 h2
            dsimp only at h1 h2 heq
            have hi : i1 = i2 := congrArg Prod.fst heq
            have hsub_eq : n1 - i1 = n2 - i2 := congrArg Prod.snd heq
            have hn : n1 = n2 := by omega
            subst hn; subst hi; rfl
          have hsig : ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1),
              (a_seq d i * r ^ i) * (a_seq d (n - i) * r ^ (n - i)) =
              ∑ p ∈ (Finset.range N).sigma (fun n => Finset.range (n + 1)),
                (a_seq d p.2 * r ^ p.2) * (a_seq d (p.1 - p.2) * r ^ (p.1 - p.2)) :=
            Finset.sum_sigma' (Finset.range N) (fun n => Finset.range (n + 1))
              (fun n i => (a_seq d i * r ^ i) * (a_seq d (n - i) * r ^ (n - i)))
          have hprod' : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              (a_seq d i * r ^ i) * (a_seq d j * r ^ j) =
              ∑ q ∈ Finset.range N ×ˢ Finset.range N,
                (a_seq d q.1 * r ^ q.1) * (a_seq d q.2 * r ^ q.2) :=
            (Finset.sum_product' (Finset.range N) (Finset.range N)
              (fun i j => (a_seq d i * r ^ i) * (a_seq d j * r ^ j))).symm
          rw [hsig, hprod']
          calc ∑ p ∈ (Finset.range N).sigma (fun n => Finset.range (n + 1)),
                (a_seq d p.2 * r ^ p.2) * (a_seq d (p.1 - p.2) * r ^ (p.1 - p.2))
              = ∑ q ∈ ((Finset.range N).sigma (fun n => Finset.range (n + 1))).image
                  (fun p : Σ _ : ℕ, ℕ => (p.2, p.1 - p.2)),
                  (a_seq d q.1 * r ^ q.1) * (a_seq d q.2 * r ^ q.2) := by
                rw [Finset.sum_image (fun p1 hp1 p2 hp2 => hinj hp1 hp2)]
            _ ≤ ∑ q ∈ Finset.range N ×ˢ Finset.range N,
                  (a_seq d q.1 * r ^ q.1) * (a_seq d q.2 * r ^ q.2) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg hsub
                intro q _ _; exact mul_nonneg (mul_nonneg (ha_nn _) (pow_nonneg hr0 _))
                  (mul_nonneg (ha_nn _) (pow_nonneg hr0 _))
      _ = (∑ i ∈ Finset.range N, a_seq d i * r ^ i) * (∑ j ∈ Finset.range N, a_seq d j * r ^ j) := by
          rw [Finset.sum_mul_sum]
      _ ≤ (∑' i : ℕ, a_seq d i * r ^ i) ^ 2 := by
          rw [sq]
          have hle1 : ∑ i ∈ Finset.range N, a_seq d i * r ^ i ≤ ∑' i : ℕ, a_seq d i * r ^ i :=
            ha.sum_le_tsum _ fun i _ => mul_nonneg (ha_nn _) (pow_nonneg hr0 _)
          have hnn1 : 0 ≤ ∑ i ∈ Finset.range N, a_seq d i * r ^ i :=
            Finset.sum_nonneg fun i _ => mul_nonneg (ha_nn _) (pow_nonneg hr0 _)
          exact mul_le_mul hle1 hle1 hnn1 (tsum_nonneg fun i => mul_nonneg (ha_nn _) (pow_nonneg hr0 _))
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (e_nonneg d n) (pow_nonneg hr0 n)) (fun n => ?_) hprod
  calc e_seq d n * r ^ n
      ≤ (∑ i ∈ Finset.range (n + 1), a_seq d i * a_seq d (n - i)) * r ^ n := by
        gcongr; exact e_le_a_conv d n
    _ = ∑ i ∈ Finset.range (n + 1), (a_seq d i * r ^ i) * (a_seq d (n - i) * r ^ (n - i)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hp : r ^ i * r ^ (n - i) = r ^ n := by rw [← pow_add]; congr 1; omega
        calc a_seq d i * a_seq d (n - i) * r ^ n
            = a_seq d i * a_seq d (n - i) * (r ^ i * r ^ (n - i)) := by rw [hp]
          _ = _ := by ring

private lemma e_summable_complex (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => (e_seq d n : ℂ) * z ^ n) := by
  refine Summable.of_norm_bounded (e_summable_real d (norm_nonneg z) hz) fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (e_nonneg d n)]

private noncomputable def A_fn (d : RecData) (z : ℂ) : ℂ := ∑' n : ℕ, (a_seq d n : ℂ) * z ^ n
private noncomputable def A_real (d : RecData) (r : ℝ) : ℝ := ∑' n : ℕ, a_seq d n * r ^ n
private noncomputable def E_fn (d : RecData) (z : ℂ) : ℂ := ∑' n : ℕ, (e_seq d n : ℂ) * z ^ n
private noncomputable def E_real (d : RecData) (r : ℝ) : ℝ := ∑' n : ℕ, e_seq d n * r ^ n
private noncomputable def U_real (d : RecData) (r : ℝ) : ℝ := ∑' n : ℕ, (a_seq d n / ((n : ℝ) + 1)) * r ^ n
private noncomputable def L_fn (r : ℝ) : ℝ := 1 + Real.log (1 / (1 - r))

private lemma A_fn_ofReal (d : RecData) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    A_fn d (r : ℂ) = (A_real d r : ℂ) := by
  dsimp [A_fn, A_real]
  have h := Complex.ofRealCLM.map_tsum (a_summable_real d hr0 hr1)
  simpa [Complex.ofRealCLM_apply] using h.symm

private lemma E_fn_ofReal (d : RecData) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    E_fn d (r : ℂ) = (E_real d r : ℂ) := by
  dsimp [E_fn, E_real]
  have h := Complex.ofRealCLM.map_tsum (e_summable_real d hr0 hr1)
  simpa [Complex.ofRealCLM_apply] using h.symm

private lemma L_fn_ge_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 1 ≤ L_fn r := by
  dsimp [L_fn]
  have h1 : 1 ≤ 1 / (1 - r) := by rw [one_le_div (by linarith)]; linarith
  linarith [Real.log_nonneg h1]

private lemma L_fn_mono {r s : ℝ} (hs1 : s < 1) (hrs : r ≤ s) : L_fn r ≤ L_fn s := by
  dsimp [L_fn]
  have : 1 / (1 - r) ≤ 1 / (1 - s) := by
    apply one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith [Real.log_le_log (by rw [one_div_pos]; linarith) this]

private lemma A_fn_hasDerivAt (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (A_fn d) (A_fn d z ^ 2 - E_fn d z) z := by
  have hc : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ => ‖(a_seq d n : ℂ)‖ * r ^ n) := by
    intro r hr
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (a_pos d _)] using
      a_summable_real d hr.1.le hr.2
  have hd := power_series_hasDerivAt_complex hc hz
  have hsum_a := a_summable_complex d hz
  have hsum_e := e_summable_complex d hz
  have hsq : A_fn d z ^ 2 =
      ∑' n : ℕ, (∑ i ∈ Finset.range (n + 1), (a_seq d i : ℂ) * (a_seq d (n - i) : ℂ)) * z ^ n := by
    rw [sq, A_fn]
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_a.norm hsum_a.norm]
    congr 1; ext n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp : z ^ i * z ^ (n - i) = z ^ n := by rw [← pow_add]; congr 1; omega
    calc ((a_seq d i : ℂ) * z ^ i) * ((a_seq d (n - i) : ℂ) * z ^ (n - i))
        = ((a_seq d i : ℂ) * (a_seq d (n - i) : ℂ)) * (z ^ i * z ^ (n - i)) := by ring
      _ = _ := by rw [hp]
  have hsum_sq : Summable (fun n : ℕ =>
      (∑ i ∈ Finset.range (n + 1), (a_seq d i : ℂ) * (a_seq d (n - i) : ℂ)) * z ^ n) := by
    have hmul := (summable_norm_sum_mul_range_of_summable_norm hsum_a.norm hsum_a.norm).of_norm
    refine hmul.congr fun n => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp : z ^ i * z ^ (n - i) = z ^ n := by rw [← pow_add]; congr 1; omega
    calc ((a_seq d i : ℂ) * z ^ i) * ((a_seq d (n - i) : ℂ) * z ^ (n - i))
        = ((a_seq d i : ℂ) * (a_seq d (n - i) : ℂ)) * (z ^ i * z ^ (n - i)) := by ring
      _ = _ := by rw [hp]
  have heq_deriv : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * (a_seq d (n + 1) : ℂ) * z ^ n) = A_fn d z ^ 2 - E_fn d z := by
    rw [hsq, E_fn, ← hsum_sq.tsum_sub hsum_e]
    congr 1; ext n
    have hcoeff := congrArg (fun x : ℝ => (x : ℂ)) (a_sq_eq_rec_add_e d n)
    push_cast at hcoeff ⊢
    linear_combination z ^ n * hcoeff
  dsimp [A_fn] at heq_deriv ⊢
  rw [heq_deriv] at hd
  exact hd

private lemma A_real_hasDerivAt (d : RecData) {r : ℝ} (hr0 : -1 < r) (hr1 : r < 1) :
    HasDerivAt (A_real d) (A_real d r ^ 2 - E_real d r) r := by
  have hc : ∀ x ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ => |a_seq d n| * x ^ n) := by
    intro x hx; simpa [abs_of_pos (a_pos d _)] using a_summable_real d hx.1.le hx.2
  have hd := power_series_hasDerivAt_real hc hr0 hr1
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨hr0, hr1⟩
  have hsum_a : Summable (fun n : ℕ => a_seq d n * r ^ n) := by
    refine Summable.of_norm_bounded (a_summable_real d (abs_nonneg r) hr_abs) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (a_pos d n)]
  have hsum_e : Summable (fun n : ℕ => e_seq d n * r ^ n) := by
    refine Summable.of_norm_bounded (e_summable_real d (abs_nonneg r) hr_abs) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (e_nonneg d n)]
  have hsq : A_real d r ^ 2 =
      ∑' n : ℕ, (∑ i ∈ Finset.range (n + 1), a_seq d i * a_seq d (n - i)) * r ^ n := by
    rw [sq, A_real, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_a.norm hsum_a.norm]
    congr 1; ext n; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp : r ^ i * r ^ (n - i) = r ^ n := by rw [← pow_add]; congr 1; omega
    calc (a_seq d i * r ^ i) * (a_seq d (n - i) * r ^ (n - i))
        = a_seq d i * a_seq d (n - i) * (r ^ i * r ^ (n - i)) := by ring
      _ = _ := by rw [hp]
  have hsum_sq : Summable (fun n : ℕ =>
      (∑ i ∈ Finset.range (n + 1), a_seq d i * a_seq d (n - i)) * r ^ n) := by
    have hmul := (summable_norm_sum_mul_range_of_summable_norm hsum_a.norm hsum_a.norm).of_norm
    refine hmul.congr fun n => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp : r ^ i * r ^ (n - i) = r ^ n := by rw [← pow_add]; congr 1; omega
    calc (a_seq d i * r ^ i) * (a_seq d (n - i) * r ^ (n - i))
        = a_seq d i * a_seq d (n - i) * (r ^ i * r ^ (n - i)) := by ring
      _ = _ := by rw [hp]
  have heq : (∑' n : ℕ, ((n : ℝ) + 1) * a_seq d (n + 1) * r ^ n) = A_real d r ^ 2 - E_real d r := by
    rw [hsq, E_real, ← hsum_sq.tsum_sub hsum_e]
    congr 1; ext n
    linear_combination r ^ n * a_sq_eq_rec_add_e d n
  rw [heq] at hd
  exact hd

private lemma A_real_continuousOn (d : RecData) : ContinuousOn (A_real d) (Ico 0 1) := by
  intro r hr
  exact (A_real_hasDerivAt d (by linarith [hr.1]) hr.2).continuousAt.continuousWithinAt

private lemma A_real_nonneg (d : RecData) {r : ℝ} (hr0 : 0 ≤ r) : 0 ≤ A_real d r :=
  tsum_nonneg fun n => mul_nonneg (a_pos d n).le (pow_nonneg hr0 n)

private lemma A_real_pos (d : RecData) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 < A_real d r := by
  have ha := a_summable_real d hr0 hr1
  have h0 : a_seq d 0 ≤ A_real d r := by
    dsimp [A_real]
    simpa using ha.le_tsum 0 (fun n _ => mul_nonneg (a_pos d n).le (pow_nonneg hr0 n))
  linarith [a_pos d 0]

private lemma A_real_mono (d : RecData) {r s : ℝ} (hr0 : 0 ≤ r) (hs1 : s < 1) (hrs : r ≤ s) :
    A_real d r ≤ A_real d s :=
  (a_summable_real d hr0 (hrs.trans_lt hs1)).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrs n) (a_pos d n).le)
    (a_summable_real d (hr0.trans hrs) hs1)

private lemma U_real_summable (d : RecData) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (a_seq d n / ((n : ℝ) + 1)) * r ^ n) := by
  have ha_nn : ∀ n, 0 ≤ a_seq d n := fun n => (a_pos d n).le
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (div_nonneg (ha_nn n) (by positivity)) (pow_nonneg hr0 n))
    (fun n => ?_) (a_summable_real d hr0 hr1)
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n by positivity]
  exact mul_le_mul_of_nonneg_right (div_le_self (ha_nn n) h1) (pow_nonneg hr0 n)

private lemma r_mul_U_eq_integral (d : RecData) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    r * U_real d r = ∫ t in (0 : ℝ)..r, A_real d t := by
  have ha_nn : ∀ n, 0 ≤ a_seq d n := fun n => (a_pos d n).le
  let c : ℕ → ℝ := fun n => if n = 0 then 0 else a_seq d (n - 1) / (n : ℝ)
  have hc : ∀ x ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ => |c n| * x ^ n) := by
    intro x hx
    rw [← summable_nat_add_iff 1]
    have hsub : (fun n : ℕ => |c (n + 1)| * x ^ (n + 1)) =
        fun n : ℕ => (a_seq d n / ((n : ℝ) + 1) * x ^ n) * x := by
      ext n
      dsimp [c]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [abs_of_nonneg (div_nonneg (ha_nn n) (by positivity)), pow_succ]; ring
    rw [hsub]
    exact (U_real_summable d hx.1.le hx.2).mul_right x
  let G : ℝ → ℝ := fun t => ∑' n : ℕ, c n * t ^ n
  have hG0 : G 0 = 0 := by
    dsimp [G]
    rw [tsum_eq_single 0]
    · simp [c]
    · intro n hn; simp [hn]
  have hGr : G r = r * U_real d r := by
    dsimp [G, U_real]
    have hsumG : Summable (fun n : ℕ => c n * r ^ n) := by
      rw [← summable_nat_add_iff 1]
      have hsub : (fun n : ℕ => c (n + 1) * r ^ (n + 1)) =
          fun n : ℕ => (a_seq d n / ((n : ℝ) + 1) * r ^ n) * r := by
        ext n; simp [c, pow_succ]; ring
      rw [hsub]
      exact (U_real_summable d hr0 hr1).mul_right r
    rw [hsumG.tsum_eq_zero_add]
    simp only [c, ↓reduceIte, zero_mul, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    have hsub : (fun n : ℕ => a_seq d n / ((n : ℝ) + 1) * r ^ (n + 1)) =
        fun n : ℕ => r * (a_seq d n / ((n : ℝ) + 1) * r ^ n) := by
      ext n; rw [pow_succ]; ring
    rw [hsub, tsum_mul_left]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r, HasDerivAt G (A_real d t) t := by
    intro t ht
    rw [Set.uIcc_of_le hr0] at ht
    have ht0 : -1 < t := by linarith [ht.1]
    have ht1 : t < 1 := ht.2.trans_lt hr1
    have hd := power_series_hasDerivAt_real hc ht0 ht1
    have hcongr : (fun n : ℕ => ((n : ℝ) + 1) * c (n + 1) * t ^ n) =
        fun n : ℕ => a_seq d n * t ^ n := by
      ext n
      simp only [c, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]
    rw [hcongr] at hd
    exact hd
  have hcont : ContinuousOn (A_real d) (Icc 0 r) :=
    (A_real_continuousOn d).mono (Icc_subset_Ico_right hr1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hr0)
  rw [hGr, hG0, sub_zero] at hftc
  exact hftc.symm

private lemma E_real_le_four_A_U (d : RecData) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    E_real d r ≤ 4 * A_real d r * U_real d r := by
  have ha := a_summable_real d hr0 hr1
  have hu := U_real_summable d hr0 hr1
  have hprod1 : Summable (fun n : ℕ => ∑ i ∈ Finset.range (n + 1),
      (a_seq d i / ((i : ℝ) + 1) * r ^ i) * (a_seq d (n - i) * r ^ (n - i))) :=
    (summable_norm_sum_mul_range_of_summable_norm hu.norm ha.norm).of_norm
  have hsum1 : ∑' n : ℕ, ∑ i ∈ Finset.range (n + 1),
      (a_seq d i / ((i : ℝ) + 1) * r ^ i) * (a_seq d (n - i) * r ^ (n - i)) =
      U_real d r * A_real d r := by
    exact (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hu.norm ha.norm).symm
  have hterm : ∀ n : ℕ, e_seq d n * r ^ n ≤
      4 * ∑ i ∈ Finset.range (n + 1),
        (a_seq d i / ((i : ℝ) + 1) * r ^ i) * (a_seq d (n - i) * r ^ (n - i)) := by
    intro n
    dsimp [e_seq]
    rw [Finset.sum_mul]
    have hsplit : ∑ i ∈ Finset.range (n + 1), (1 - d.K i (n - i)) * a_seq d i * a_seq d (n - i) * r ^ n ≤
        2 * ∑ i ∈ Finset.range (n + 1), (a_seq d i / ((i : ℝ) + 1) * r ^ i) * (a_seq d (n - i) * r ^ (n - i)) +
        2 * ∑ i ∈ Finset.range (n + 1), (a_seq d i * r ^ i) * (a_seq d (n - i) / ((n - i : ℕ) + 1 : ℝ) * r ^ (n - i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hp : r ^ i * r ^ (n - i) = r ^ n := by rw [← pow_add]; congr 1; omega
      have hK := (d.hK i (n - i)).2.2
      have hai := (a_pos d i).le
      have haj := (a_pos d (n - i)).le
      have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
      have hcast : ((n - i : ℕ) : ℝ) + 1 = ((n - i : ℕ) : ℝ) + 1 := rfl
      calc (1 - d.K i (n - i)) * a_seq d i * a_seq d (n - i) * r ^ n
          ≤ (2 / ((i : ℝ) + 1) + 2 / (((n - i : ℕ) : ℝ) + 1)) * (a_seq d i * a_seq d (n - i) * r ^ n) := by
            rw [mul_assoc (1 - d.K i (n - i)), mul_assoc (1 - d.K i (n - i))]
            exact mul_le_mul_of_nonneg_right hK (by positivity)
        _ = 2 * ((a_seq d i / ((i : ℝ) + 1) * r ^ i) * (a_seq d (n - i) * r ^ (n - i))) +
            2 * ((a_seq d i * r ^ i) * (a_seq d (n - i) / (((n - i : ℕ) : ℝ) + 1) * r ^ (n - i))) := by
            rw [← hp]; ring
    have hsym : ∑ i ∈ Finset.range (n + 1),
        (a_seq d i * r ^ i) * (a_seq d (n - i) / (((n - i : ℕ) : ℝ) + 1) * r ^ (n - i)) =
        ∑ i ∈ Finset.range (n + 1),
          (a_seq d i / ((i : ℝ) + 1) * r ^ i) * (a_seq d (n - i) * r ^ (n - i)) := by
      rw [← Finset.sum_range_reflect (fun i =>
        (a_seq d i / ((i : ℝ) + 1) * r ^ i) * (a_seq d (n - i) * r ^ (n - i))) (n + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : n + 1 - 1 - i = n - i := by omega
      have hsub2 : n - (n - i) = i := by omega
      rw [hsub, hsub2]
      ring
    linarith
  calc E_real d r
      = ∑' n : ℕ, e_seq d n * r ^ n := rfl
    _ ≤ ∑' n : ℕ, 4 * ∑ i ∈ Finset.range (n + 1),
          (a_seq d i / ((i : ℝ) + 1) * r ^ i) * (a_seq d (n - i) * r ^ (n - i)) :=
        (e_summable_real d hr0 hr1).tsum_le_tsum hterm (hprod1.mul_left 4)
    _ = 4 * (U_real d r * A_real d r) := by rw [tsum_mul_left, hsum1]
    _ = 4 * A_real d r * U_real d r := by ring

private noncomputable def A_coeff (d : RecData) (k : ℕ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + k).choose k : ℝ) * a_seq d (n + k) * r ^ n

private lemma A_coeff_summable (d : RecData) (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n + k).choose k : ℝ) * a_seq d (n + k) * r ^ n) := by
  let r₁ : ℝ := (r + 1) / 2
  have hr_lt : r < r₁ := by dsimp [r₁]; linarith
  have hr1_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr1_lt : r₁ < 1 := by dsimp [r₁]; linarith
  have hsum_a := a_summable_real d hr1_pos.le hr1_lt
  have hq0 : 0 ≤ r / r₁ := div_nonneg hr0 hr1_pos.le
  have hq1 : r / r₁ < 1 := (div_lt_one hr1_pos).mpr hr_lt
  have hpoly_q : Summable (fun n : ℕ => ((n : ℝ) + k) ^ k * (r / r₁) ^ n) := by
    have hnorm : ‖r / r₁‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
    -- bound (n+k)^k <= 2^k * n^k + 2^k * k^k, or just use tendsto_pow_mul_geometric_atTop_zero
    have hpow_le : ∀ n : ℕ, ((n : ℝ) + k) ^ k * (r / r₁) ^ n ≤
        (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (k : ℝ) ^ (k - j) * (n : ℝ) ^ j) * (r / r₁) ^ n := by
      intro n
      have hbin : ((n : ℝ) + k) ^ k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (k : ℝ) ^ (k - j) * (n : ℝ) ^ j := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hbin]
    have hsum_fin : Summable (fun n : ℕ =>
        (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (k : ℝ) ^ (k - j) * (n : ℝ) ^ j) * (r / r₁) ^ n) := by
      simp_rw [Finset.sum_mul, mul_assoc]
      exact summable_sum fun j _ =>
        ((summable_pow_mul_geometric_of_norm_lt_one j hnorm).mul_left _).mul_left _
    exact Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg (by positivity) k) (pow_nonneg hq0 n))
      hpow_le hsum_fin
  obtain ⟨M, hM⟩ := hpoly_q.tendsto_atTop_zero.bddAbove_range
  have ha_nn : ∀ m, 0 ≤ a_seq d m := fun m => (a_pos d m).le
  have hshift_sum : Summable (fun n : ℕ => a_seq d (n + k) * r₁ ^ (n + k)) :=
    hsum_a.comp_injective (fun x y h => Nat.add_right_cancel h)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha_nn _)) (pow_nonneg hr0 n))
    (fun n => ?_) (hshift_sum.mul_left (max M 0 / r₁ ^ k))
  have hch_le : ((n + k).choose k : ℝ) ≤ ((n : ℝ) + k) ^ k := by
    have h1 : (n + k).choose k ≤ (n + k) ^ k := Nat.choose_le_pow (n + k) k
    exact_mod_cast h1
  have hleM : ((n : ℝ) + k) ^ k * (r / r₁) ^ n ≤ max M 0 := (hM ⟨n, rfl⟩).trans (le_max_left M 0)
  have hpow : r ^ n = (r / r₁) ^ n * r₁ ^ n := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr1_pos.ne')]
  calc ((n + k).choose k : ℝ) * a_seq d (n + k) * r ^ n
      ≤ ((n : ℝ) + k) ^ k * a_seq d (n + k) * ((r / r₁) ^ n * r₁ ^ n) := by
        rw [← hpow]; gcongr; exact ha_nn _
    _ = (a_seq d (n + k) * r₁ ^ (n + k)) * (((n : ℝ) + k) ^ k * (r / r₁) ^ n / r₁ ^ k) := by
        rw [pow_add]; field_simp [pow_ne_zero k hr1_pos.ne']
    _ ≤ (a_seq d (n + k) * r₁ ^ (n + k)) * (max M 0 / r₁ ^ k) := by
        gcongr
        exact mul_nonneg (ha_nn _) (pow_nonneg hr1_pos.le _)
    _ = max M 0 / r₁ ^ k * (a_seq d (n + k) * r₁ ^ (n + k)) := by ring

private lemma A_coeff_le_pow (d : RecData) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    A_coeff d k r ≤ A_real d r ^ (k + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      simp [A_coeff, A_real]
    | succ k =>
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hterm : ∀ n : ℕ, ((k : ℝ) + 1) * (((n + (k + 1)).choose (k + 1) : ℝ) * a_seq d (n + (k + 1)) * r ^ n) ≤
          ((n + k).choose k : ℝ) * (∑ i ∈ Finset.range (n + k + 1), a_seq d i * a_seq d (n + k - i)) * r ^ n := by
        intro n
        have hbin : (n + k + 1) * (n + k).choose k = (n + (k + 1)).choose (k + 1) * (k + 1) := by
          simpa [Nat.add_assoc] using Nat.add_one_mul_choose_eq (n + k) k
        have hbin_r : ((k : ℝ) + 1) * ((n + (k + 1)).choose (k + 1) : ℝ) =
            ((n + k : ℕ) + 1 : ℝ) * ((n + k).choose k : ℝ) := by
          have hbin' : (k + 1) * (n + (k + 1)).choose (k + 1) = (n + k + 1) * (n + k).choose k := by
            linarith
          exact_mod_cast hbin'
        have hrec_le : ((n + k : ℕ) + 1 : ℝ) * a_seq d (n + (k + 1)) ≤
            ∑ i ∈ Finset.range (n + k + 1), a_seq d i * a_seq d (n + k - i) := by
          have h1 := a_sq_eq_rec_add_e d (n + k)
          have h2 : n + k + 1 = n + (k + 1) := by omega
          rw [h2] at h1 ⊢
          linarith [e_nonneg d (n + k)]
        calc ((k : ℝ) + 1) * (((n + (k + 1)).choose (k + 1) : ℝ) * a_seq d (n + (k + 1)) * r ^ n)
            = ((n + k).choose k : ℝ) * (((n + k : ℕ) + 1 : ℝ) * a_seq d (n + (k + 1))) * r ^ n := by
                have := congrArg (fun x : ℝ => x * a_seq d (n + (k + 1)) * r ^ n) hbin_r
                linarith
          _ ≤ ((n + k).choose k : ℝ) * (∑ i ∈ Finset.range (n + k + 1), a_seq d i * a_seq d (n + k - i)) * r ^ n := by
              gcongr
      have hconv_sum : ∀ p : ℕ,
          Summable (fun n : ℕ => ∑ m ∈ Finset.range (n + 1),
            (((m + p).choose p : ℝ) * a_seq d (m + p) * r ^ m) *
            ((((n - m) + (k - p)).choose (k - p) : ℝ) * a_seq d ((n - m) + (k - p)) * r ^ (n - m))) := by
        intro p
        exact (summable_norm_sum_mul_range_of_summable_norm
          (A_coeff_summable d p hr0 hr1).norm (A_coeff_summable d (k - p) hr0 hr1).norm).of_norm
      have hconv_eq : ∀ p ∈ Finset.range (k + 1),
          A_coeff d p r * A_coeff d (k - p) r =
          ∑' n : ℕ, (∑ m ∈ Finset.range (n + 1),
            ((m + p).choose p : ℝ) * (((n - m) + (k - p)).choose (k - p) : ℝ) *
            a_seq d (m + p) * a_seq d ((n - m) + (k - p))) * r ^ n := by
        intro p _
        dsimp [A_coeff]
        rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
          (A_coeff_summable d p hr0 hr1).norm (A_coeff_summable d (k - p) hr0 hr1).norm]
        congr 1; ext n; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hp : r ^ m * r ^ (n - m) = r ^ n := by rw [← pow_add]; congr 1; omega
        calc (((m + p).choose p : ℝ) * a_seq d (m + p) * r ^ m) *
              ((((n - m) + (k - p)).choose (k - p) : ℝ) * a_seq d ((n - m) + (k - p)) * r ^ (n - m))
            = (((m + p).choose p : ℝ) * (((n - m) + (k - p)).choose (k - p) : ℝ) *
                a_seq d (m + p) * a_seq d ((n - m) + (k - p))) * (r ^ m * r ^ (n - m)) := by ring
          _ = _ := by rw [hp]
      have hsumm_p : ∀ p ∈ Finset.range (k + 1),
          Summable (fun n : ℕ => (∑ m ∈ Finset.range (n + 1),
            ((m + p).choose p : ℝ) * (((n - m) + (k - p)).choose (k - p) : ℝ) *
            a_seq d (m + p) * a_seq d ((n - m) + (k - p))) * r ^ n) := by
        intro p _
        refine (hconv_sum p).congr fun n => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hp : r ^ m * r ^ (n - m) = r ^ n := by rw [← pow_add]; congr 1; omega
        calc (((m + p).choose p : ℝ) * a_seq d (m + p) * r ^ m) *
              ((((n - m) + (k - p)).choose (k - p) : ℝ) * a_seq d ((n - m) + (k - p)) * r ^ (n - m))
            = (((m + p).choose p : ℝ) * (((n - m) + (k - p)).choose (k - p) : ℝ) *
                a_seq d (m + p) * a_seq d ((n - m) + (k - p))) * (r ^ m * r ^ (n - m)) := by ring
          _ = _ := by rw [hp]
      have hvand_le : ∀ n : ℕ,
          ((n + k).choose k : ℝ) * (∑ i ∈ Finset.range (n + k + 1), a_seq d i * a_seq d (n + k - i)) ≤
          ∑ p ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (n + 1),
            ((m + p).choose p : ℝ) * (((n - m) + (k - p)).choose (k - p) : ℝ) *
            a_seq d (m + p) * a_seq d ((n - m) + (k - p)) := by
        intro n
        rw [Finset.mul_sum]
        -- For each i in range (n + k + 1), Vandermonde gives (n+k).choose k = sum_{p+q=k} i.choose p * (n+k-i).choose q
        -- And terms with p <= i and k-p <= n+k-i correspond to m = i - p <= n!
        have hv : ∀ i ∈ Finset.range (n + k + 1),
            ((n + k).choose k : ℝ) * (a_seq d i * a_seq d (n + k - i)) =
            ∑ p ∈ Finset.range (k + 1),
              (i.choose p : ℝ) * ((n + k - i).choose (k - p) : ℝ) * a_seq d i * a_seq d (n + k - i) := by
          intro i hi
          have hik : i + (n + k - i) = n + k := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega
          have hch : (n + k).choose k = ∑ p ∈ Finset.range (k + 1), i.choose p * (n + k - i).choose (k - p) := by
            have hadd := Nat.add_choose_eq i (n + k - i) k
            rw [hik] at hadd
            rw [hadd, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => i.choose x * (n + k - i).choose y)]
          have hch_r : ((n + k).choose k : ℝ) =
              ∑ p ∈ Finset.range (k + 1), (i.choose p : ℝ) * ((n + k - i).choose (k - p) : ℝ) := by
            exact_mod_cast hch
          rw [hch_r, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [Finset.sum_congr rfl hv, Finset.sum_comm]
        refine Finset.sum_le_sum fun p hp => ?_
        have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have hzero : ∀ i ∈ Finset.range (n + k + 1), i ∉ Finset.Icc p (p + n) →
            (i.choose p : ℝ) * ((n + k - i).choose (k - p) : ℝ) * a_seq d i * a_seq d (n + k - i) = 0 := by
          intro i hi hni
          rw [Finset.mem_range] at hi
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hni
          rcases hni with hlt | hgt
          · rw [Nat.choose_eq_zero_of_lt hlt]; simp
          · have hlt2 : n + k - i < k - p := by omega
            rw [Nat.choose_eq_zero_of_lt hlt2]; simp
        rw [← Finset.sum_subset (Finset.Icc_subset_Ico_right (by omega : p + n + 1 ≤ n + k + 1) |>.trans
          (by intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega))
          (fun i hi hni => hzero i hi hni)]
        rw [← Finset.Ico_add_one_right_eq_Icc, ← Nat.Ico_zero_eq_range]
        have hshift := Finset.sum_Ico_add' (fun i =>
          (i.choose p : ℝ) * ((n + k - i).choose (k - p) : ℝ) * a_seq d i * a_seq d (n + k - i)) 0 (n + 1) p
        rw [zero_add, show n + 1 + p = p + n + 1 by omega] at hshift
        rw [← hshift]
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_lt : m < n + 1 := (Finset.mem_Ico.mp hm).2
        have hmp : n + k - (m + p) = (n - m) + (k - p) := by omega
        rw [hmp]
      have htot : ((k : ℝ) + 1) * A_coeff d (k + 1) r ≤
          ∑ p ∈ Finset.range (k + 1), A_coeff d p r * A_coeff d (k - p) r := by
        have hswap_n : ∀ n : ℕ,
            (∑ p ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (n + 1),
              ((m + p).choose p : ℝ) * (((n - m) + (k - p)).choose (k - p) : ℝ) *
              a_seq d (m + p) * a_seq d ((n - m) + (k - p))) * r ^ n =
            ∑ p ∈ Finset.range (k + 1), (∑ m ∈ Finset.range (n + 1),
              ((m + p).choose p : ℝ) * (((n - m) + (k - p)).choose (k - p) : ℝ) *
              a_seq d (m + p) * a_seq d ((n - m) + (k - p))) * r ^ n := fun n =>
          Finset.sum_mul _ _ _
        calc ((k : ℝ) + 1) * A_coeff d (k + 1) r
            = ∑' n : ℕ, ((k : ℝ) + 1) * (((n + (k + 1)).choose (k + 1) : ℝ) * a_seq d (n + (k + 1)) * r ^ n) := by
              dsimp [A_coeff]; rw [tsum_mul_left]
          _ ≤ ∑' n : ℕ, ∑ p ∈ Finset.range (k + 1), (∑ m ∈ Finset.range (n + 1),
                ((m + p).choose p : ℝ) * (((n - m) + (k - p)).choose (k - p) : ℝ) *
                a_seq d (m + p) * a_seq d ((n - m) + (k - p))) * r ^ n := by
              refine ((A_coeff_summable d (k + 1) hr0 hr1).mul_left _).tsum_le_tsum (fun n => ?_) ?_
              · calc ((k : ℝ) + 1) * (((n + (k + 1)).choose (k + 1) : ℝ) * a_seq d (n + (k + 1)) * r ^ n)
                    ≤ ((n + k).choose k : ℝ) * (∑ i ∈ Finset.range (n + k + 1), a_seq d i * a_seq d (n + k - i)) * r ^ n := hterm n
                  _ ≤ (∑ p ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (n + 1),
                        ((m + p).choose p : ℝ) * (((n - m) + (k - p)).choose (k - p) : ℝ) *
                        a_seq d (m + p) * a_seq d ((n - m) + (k - p))) * r ^ n :=
                      mul_le_mul_of_nonneg_right (hvand_le n) (pow_nonneg hr0 n)
                  _ = _ := hswap_n n
              · exact summable_sum fun p hp => hsumm_p p hp
          _ = ∑ p ∈ Finset.range (k + 1), ∑' n : ℕ, (∑ m ∈ Finset.range (n + 1),
                ((m + p).choose p : ℝ) * (((n - m) + (k - p)).choose (k - p) : ℝ) *
                a_seq d (m + p) * a_seq d ((n - m) + (k - p))) * r ^ n := by
              exact Summable.tsum_finsetSum fun p hp => hsumm_p p hp
          _ = ∑ p ∈ Finset.range (k + 1), A_coeff d p r * A_coeff d (k - p) r := by
              refine Finset.sum_congr rfl fun p hp => (hconv_eq p hp).symm
      have hrhs : ∑ p ∈ Finset.range (k + 1), A_coeff d p r * A_coeff d (k - p) r ≤
          ((k : ℝ) + 1) * A_real d r ^ (k + 2) := by
        have ha_nn : ∀ m, 0 ≤ a_seq d m := fun m => (a_pos d m).le
        calc ∑ p ∈ Finset.range (k + 1), A_coeff d p r * A_coeff d (k - p) r
            ≤ ∑ p ∈ Finset.range (k + 1), A_real d r ^ (p + 1) * A_real d r ^ (k - p + 1) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
              have hnn1 : 0 ≤ A_coeff d p r := tsum_nonneg fun _ =>
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha_nn _)) (pow_nonneg hr0 _)
              have hnn2 : 0 ≤ A_coeff d (k - p) r := tsum_nonneg fun _ =>
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha_nn _)) (pow_nonneg hr0 _)
              exact mul_le_mul (ih p (by omega)) (ih (k - p) (by omega)) hnn2
                (pow_nonneg (A_real_nonneg d hr0) _)
          _ = ∑ _ ∈ Finset.range (k + 1), A_real d r ^ (k + 2) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
              rw [← pow_add]; congr 1; omega
          _ = ((k : ℝ) + 1) * A_real d r ^ (k + 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      exact le_of_mul_le_mul_left (htot.trans hrhs) hk_pos

private lemma A_real_ge_inv_one_sub (d : RecData) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 / (1 - r) ≤ A_real d r := by
  have hAr_pos : 0 < A_real d r := A_real_pos d hr0 hr1
  rw [div_le_iff₀ (by linarith)]
  by_contra! hlt
  have hstep : 1 < r + 1 / A_real d r := by
    have h1 : 1 - r < 1 / A_real d r := (lt_div_iff₀ hAr_pos).mpr (by linarith)
    linarith
  let s : ℝ := (1 + (r + 1 / A_real d r)) / 2
  have hs_gt : 1 < s := by dsimp [s]; linarith
  have hs_lt : s < r + 1 / A_real d r := by dsimp [s]; linarith
  have hsr_pos : 0 < s - r := by linarith
  have hq0 : 0 ≤ A_real d r * (s - r) := by positivity
  have hq1 : A_real d r * (s - r) < 1 := by
    have h1 : s - r < 1 / A_real d r := by linarith
    calc A_real d r * (s - r)
        < A_real d r * (1 / A_real d r) := mul_lt_mul_of_pos_left h1 hAr_pos
      _ = 1 := mul_one_div_cancel hAr_pos.ne'
  let M : ℝ := A_real d r / (1 - A_real d r * (s - r))
  have hbdd : BddAbove (Set.range (fun n : ℕ => a_seq d n * s ^ n)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨N, rfl⟩
    have hsum_le : a_seq d N * s ^ N ≤ ∑ n ∈ Finset.range (N + 1), a_seq d n * s ^ n :=
      Finset.single_le_sum (f := fun n => a_seq d n * s ^ n)
        (fun n _ => mul_nonneg (a_pos d n).le (pow_nonneg (by linarith) n))
        (Finset.mem_range.mpr (Nat.lt_succ_self N))
    have hbin_eq : ∑ n ∈ Finset.range (N + 1), a_seq d n * s ^ n =
        ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1),
          a_seq d n * ((n.choose k : ℝ) * r ^ (n - k) * (s - r) ^ k) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show s = (s - r) + r by ring, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hswap : (∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1),
          a_seq d n * ((n.choose k : ℝ) * r ^ (n - k) * (s - r) ^ k)) =
        ∑ k ∈ Finset.range (N + 1), (s - r) ^ k *
          ∑ m ∈ Finset.range (N + 1 - k), ((m + k).choose k : ℝ) * a_seq d (m + k) * r ^ m := by
      have hl : (∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1),
            a_seq d n * ((n.choose k : ℝ) * r ^ (n - k) * (s - r) ^ k)) =
          ∑ k ∈ Finset.range (N + 1), ∑ n ∈ Finset.Ico k (N + 1),
            a_seq d n * ((n.choose k : ℝ) * r ^ (n - k) * (s - r) ^ k) := by
        have h1 : (∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1),
              a_seq d n * ((n.choose k : ℝ) * r ^ (n - k) * (s - r) ^ k)) =
            ∑ p ∈ (Finset.range (N + 1)).sigma (fun n => Finset.range (n + 1)),
              a_seq d p.1 * ((p.1.choose p.2 : ℝ) * r ^ (p.1 - p.2) * (s - r) ^ p.2) :=
          Finset.sum_sigma' (Finset.range (N + 1)) (fun n => Finset.range (n + 1))
            (fun n k => a_seq d n * ((n.choose k : ℝ) * r ^ (n - k) * (s - r) ^ k))
        have h2 : (∑ k ∈ Finset.range (N + 1), ∑ n ∈ Finset.Ico k (N + 1),
              a_seq d n * ((n.choose k : ℝ) * r ^ (n - k) * (s - r) ^ k)) =
            ∑ p ∈ (Finset.range (N + 1)).sigma (fun k => Finset.Ico k (N + 1)),
              a_seq d p.2 * ((p.2.choose p.1 : ℝ) * r ^ (p.2 - p.1) * (s - r) ^ p.1) :=
          Finset.sum_sigma' (Finset.range (N + 1)) (fun k => Finset.Ico k (N + 1))
            (fun k n => a_seq d n * ((n.choose k : ℝ) * r ^ (n - k) * (s - r) ^ k))
        rw [h1, h2]
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · rintro ⟨n, k⟩ hp
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
          dsimp only at hp ⊢
          omega
        · rintro ⟨n1, k1⟩ _ ⟨n2, k2⟩ _ h
          have hk : k1 = k2 := congrArg Sigma.fst h
          have hn : n1 = n2 := congrArg Sigma.snd h
          subst hk; subst hn; rfl
        · rintro ⟨k, n⟩ hp
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp
          exact ⟨⟨n, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hp.2.2,
            Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2.1)⟩, rfl⟩
        · rintro ⟨n, k⟩ _; rfl
      rw [hl]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ N + 1 := Nat.le_of_lt (Finset.mem_range.mp hk)
      have hsh := Finset.sum_Ico_add' (fun n =>
        a_seq d n * ((n.choose k : ℝ) * r ^ (n - k) * (s - r) ^ k)) 0 (N + 1 - k) k
      rw [zero_add, Nat.sub_add_cancel hk_le] at hsh
      rw [← hsh, Nat.Ico_zero_eq_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.add_sub_cancel]; ring
    have hle_coeff : ∑ k ∈ Finset.range (N + 1), (s - r) ^ k *
          ∑ m ∈ Finset.range (N + 1 - k), ((m + k).choose k : ℝ) * a_seq d (m + k) * r ^ m ≤
        ∑ k ∈ Finset.range (N + 1), (s - r) ^ k * A_coeff d k r := by
      have ha_nn : ∀ m, 0 ≤ a_seq d m := fun m => (a_pos d m).le
      refine Finset.sum_le_sum fun k _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hsr_pos.le k)
      exact (A_coeff_summable d k hr0 hr1).sum_le_tsum _ fun m _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha_nn _)) (pow_nonneg hr0 _)
    have hle_pow : ∑ k ∈ Finset.range (N + 1), (s - r) ^ k * A_coeff d k r ≤
        ∑ k ∈ Finset.range (N + 1), A_real d r * (A_real d r * (s - r)) ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      calc (s - r) ^ k * A_coeff d k r
          ≤ (s - r) ^ k * A_real d r ^ (k + 1) :=
            mul_le_mul_of_nonneg_left (A_coeff_le_pow d hr0 hr1 k) (pow_nonneg hsr_pos.le k)
        _ = A_real d r * (A_real d r * (s - r)) ^ k := by rw [pow_succ', mul_pow]; ring
    have hle_geom : ∑ k ∈ Finset.range (N + 1), A_real d r * (A_real d r * (s - r)) ^ k ≤ M := by
      rw [← Finset.mul_sum]
      have hgs := (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum (Finset.range (N + 1)) fun k _ => by positivity
      rw [tsum_geometric_of_lt_one hq0 hq1] at hgs
      calc A_real d r * ∑ k ∈ Finset.range (N + 1), (A_real d r * (s - r)) ^ k
          ≤ A_real d r * (1 - A_real d r * (s - r))⁻¹ :=
            mul_le_mul_of_nonneg_left hgs hAr_pos.le
        _ = M := by dsimp [M]; rw [div_eq_mul_inv]
    exact hsum_le.trans (le_of_eq (hbin_eq.trans hswap) |>.trans (hle_coeff.trans (hle_pow.trans hle_geom)))
  exact a_not_bdd d hs_gt hbdd

private lemma A_real_tendsto_atTop (d : RecData) :
    Tendsto (A_real d) (𝓝[<] 1) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let r0 : ℝ := max (1 / 2) (1 - 1 / (max B 1))
  have hr0_lt : r0 < 1 := max_lt (by norm_num) (by
    have : 0 < 1 / (max B 1) := by positivity
    linarith)
  filter_upwards [eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds hr0_lt) fun r hr _ => hr),
    self_mem_nhdsWithin] with r hr_gt hr_lt
  have hr0 : 0 ≤ r := by
    have h1 : (1 / 2 : ℝ) ≤ r0 := le_max_left _ _
    have h2 : r0 < r := mem_Ioi.mp hr_gt
    linarith
  have h1 : 1 - 1 / (max B 1) ≤ r := (le_max_right _ _).trans hr_gt.le
  have h2 : 1 - r ≤ 1 / (max B 1) := by linarith
  have hB_le : B ≤ 1 / (1 - r) := by
    have hmb : 0 < max B 1 := by positivity
    have h1mr : 0 < 1 - r := by linarith [mem_Iio.mp hr_lt]
    calc B ≤ max B 1 := le_max_left _ _
      _ = 1 / (1 / (max B 1)) := by rw [one_div_one_div]
      _ ≤ 1 / (1 - r) := one_div_le_one_div_of_le h1mr h2
  exact hB_le.trans (A_real_ge_inv_one_sub d hr0 hr_lt)

private lemma U_div_A_tendsto_zero (d : RecData) :
    Tendsto (fun r : ℝ => U_real d r / A_real d r) (𝓝[<] 1) (𝓝 0) := by
  have h0 := integral_div_self_tendsto_zero (A_real_continuousOn d)
    (fun t ht => A_real_nonneg d ht.1)
    (fun s t hs ht hst => A_real_mono d hs.1 ht.2 hst)
    (A_real_tendsto_atTop d)
  refine h0.congr' ?_
  filter_upwards [eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    fun r hr _ => hr), self_mem_nhdsWithin] with r hr_pos hr_lt
  have hr_ne : r ≠ 0 := hr_pos.ne'
  rw [← r_mul_U_eq_integral d hr_pos.le hr_lt]
  field_simp [hr_ne]

private lemma A_real_tendsto_inv_one_sub (d : RecData) :
    Tendsto (fun r : ℝ => A_real d r * (1 - r)) (𝓝[<] 1) (𝓝 1) := by
  have hEU : Tendsto (fun r : ℝ => E_real d r / A_real d r ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have h4 : Tendsto (fun r : ℝ => 4 * (U_real d r / A_real d r)) (𝓝[<] 1) (𝓝 0) := by
      simpa using (U_div_A_tendsto_zero d).const_mul 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
    · filter_upwards [eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
        fun r hr _ => hr), self_mem_nhdsWithin] with r hr0 hr1
      exact div_nonneg (tsum_nonneg fun n => mul_nonneg (e_nonneg d n) (pow_nonneg hr0.le n)) (sq_nonneg _)
    · filter_upwards [eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
        fun r hr _ => hr), self_mem_nhdsWithin] with r hr0 hr1
      have hAr : 0 < A_real d r := A_real_pos d hr0.le hr1
      have hE := E_real_le_four_A_U d hr0.le hr1
      rw [div_le_iff₀ (sq_pos_of_pos hAr)]
      calc E_real d r ≤ 4 * A_real d r * U_real d r := hE
        _ = 4 * (U_real d r / A_real d r) * A_real d r ^ 2 := by field_simp [hAr.ne']
  let g : ℝ → ℝ := fun r => 1 / A_real d r
  have hg_deriv : ∀ r ∈ Ico (0 : ℝ) 1, HasDerivAt g (-(1 - E_real d r / A_real d r ^ 2)) r := by
    intro r hr
    have hAr : A_real d r ≠ 0 := (A_real_pos d hr.1 hr.2).ne'
    have hA := A_real_hasDerivAt d (by linarith [hr.1]) hr.2
    have hd := hA.inv hAr
    rw [show (A_real d)⁻¹ = g from funext fun x => (one_div (A_real d x)).symm] at hd
    refine hd.congr_deriv ?_
    field_simp [hAr]
  have hg_one_sub : ∀ r ∈ Ico (0 : ℝ) 1, g r ≤ 1 - r := by
    intro r hr
    have h1 := A_real_ge_inv_one_sub d hr.1 hr.2
    have hAr : 0 < A_real d r := A_real_pos d hr.1 hr.2
    have h1r : 0 < 1 - r := by linarith [hr.2]
    dsimp [g]
    rw [one_div, inv_eq_one_div, div_le_iff₀ hAr]
    rw [div_le_iff₀ h1r] at h1
    linarith
  have hg_zero : Tendsto g (𝓝[<] 1) (𝓝 0) := by
    have h1sub : Tendsto (fun r : ℝ => (1 : ℝ) - r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hsub : Tendsto (fun r : ℝ => (1 : ℝ) - r) (𝓝[<] (1 : ℝ)) (𝓝 (1 - 1)) :=
        (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      simpa using hsub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1sub ?_ ?_
    · filter_upwards [eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
        fun r hr _ => hr), self_mem_nhdsWithin] with r hr0 hr1
      exact (div_pos one_pos (A_real_pos d hr0.le hr1)).le
    · filter_upwards [eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
        fun r hr _ => hr), self_mem_nhdsWithin] with r hr0 hr1
      exact hg_one_sub r ⟨hr0.le, hr1⟩
  have hg_ratio : Tendsto (fun r : ℝ => g r / (1 - r)) (𝓝[<] 1) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hEU_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), E_real d r / A_real d r ^ 2 < δ := by
      have := (Metric.tendsto_nhds.mp hEU) δ hδ_pos
      refine this.mono fun r hr => ?_
      rw [Real.dist_eq, sub_zero] at hr
      exact (le_abs_self _).trans_lt hr
    obtain ⟨δ0, hδ0_pos, hδ0_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hEU_ev)
    let r0 : ℝ := 1 - δ0 / 2
    have hr0_lt : r0 < 1 := by dsimp [r0]; linarith
    have hr0_prop : ∀ r ∈ Ico r0 1, E_real d r / A_real d r ^ 2 < δ := by
      intro r hr
      refine hδ0_prop ?_ hr.2
      rw [Real.dist_eq, abs_lt]
      have : r0 ≤ r := hr.1
      have : r < 1 := hr.2
      dsimp [r0] at *
      constructor <;> linarith
    let r1 : ℝ := max r0 (1 / 2)
    have hr1_ge : 1 / 2 ≤ r1 := le_max_right _ _
    have hr1_lt : r1 < 1 := max_lt hr0_lt (by norm_num)
    filter_upwards [eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds hr1_lt) fun r hr _ => hr),
      self_mem_nhdsWithin] with r hr_gt hr_lt
    have hr_gt' : r1 < r := mem_Ioi.mp hr_gt
    have hr_lt' : r < 1 := mem_Iio.mp hr_lt
    have hr_mem : r ∈ Ico (0 : ℝ) 1 := ⟨by linarith, hr_lt'⟩
    have hupper : g r / (1 - r) ≤ 1 :=
      (div_le_one (by linarith)).mpr (hg_one_sub r hr_mem)
    have hlower : 1 - δ ≤ g r / (1 - r) := by
      rw [le_div_iff₀ (by linarith)]
      have hmvt : ∀ s ∈ Ioo r 1, (1 - δ) * (s - r) ≤ g r := by
        intro s hs
        have hcont : ContinuousOn g (Icc r s) := fun t ht =>
          (hg_deriv t ⟨by linarith [ht.1], ht.2.trans_lt hs.2⟩).continuousAt.continuousWithinAt
        have hdiff : ∀ t ∈ Ioo r s, HasDerivAt g (-(1 - E_real d t / A_real d t ^ 2)) t := fun t ht =>
          hg_deriv t ⟨by linarith [ht.1], ht.2.trans hs.2⟩
        obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g (fun t => -(1 - E_real d t / A_real d t ^ 2))
          hs.1 hcont hdiff
        have hc_mem : c ∈ Ico r0 1 := ⟨by linarith [hc.1, le_max_left r0 (1 / 2 : ℝ)], hc.2.trans hs.2⟩
        have hEU_c : E_real d c / A_real d c ^ 2 < δ := hr0_prop c hc_mem
        have hgs_pos : 0 < g s := div_pos one_pos (A_real_pos d (by linarith [hs.1]) hs.2)
        have hslope : (g s - g r) / (s - r) ≤ -1 + δ := by
          rw [← hceq]; linarith
        have hsr_pos : 0 < s - r := sub_pos.mpr hs.1
        rw [div_le_iff₀ hsr_pos] at hslope
        linarith
      have hlim_lhs : Tendsto (fun s : ℝ => (1 - δ) * (s - r)) (𝓝[<] 1) (𝓝 ((1 - δ) * (1 - r))) := by
        have hid : Tendsto (fun s : ℝ => s) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        exact ((hid.sub_const r).const_mul (1 - δ))
      have hfreq : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo r 1 :=
        (eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds hr_lt') fun s hs _ => hs)).and
          self_mem_nhdsWithin
      exact le_of_tendsto hlim_lhs (hfreq.mono fun s hs => hmvt s hs)
    rw [Real.dist_eq, abs_lt]
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    constructor <;> linarith
  have hinv := hg_ratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    fun r hr _ => hr), self_mem_nhdsWithin] with r hr0 hr1
  have hAr : A_real d r ≠ 0 := (A_real_pos d hr0.le hr1).ne'
  have h1r : 1 - r ≠ 0 := by linarith [mem_Iio.mp hr1]
  dsimp [g]
  field_simp [hAr, h1r]

private lemma A_real_le_const_div (d : RecData) :
    ∃ C_A : ℝ, 0 < C_A ∧ ∀ r ∈ Ico (0 : ℝ) 1, A_real d r ≤ C_A / (1 - r) := by
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), A_real d r * (1 - r) < 2 := by
    have := (Metric.tendsto_nhds.mp (A_real_tendsto_inv_one_sub d)) 1 zero_lt_one
    refine this.mono fun r hr => ?_
    rw [Real.dist_eq] at hr
    linarith [(abs_lt.mp hr).2]
  obtain ⟨δ1, hδ1_pos, hδ1_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  let r1 : ℝ := 1 - δ1 / 2
  have hr1_lt : r1 < 1 := by dsimp [r1]; linarith
  have hr1_prop : ∀ r ∈ Ico r1 1, A_real d r * (1 - r) < 2 := by
    intro r hr
    refine hδ1_prop ?_ hr.2
    rw [Real.dist_eq, abs_lt]
    have : r1 ≤ r := hr.1
    have : r < 1 := hr.2
    dsimp [r1] at *
    constructor <;> linarith
  let r0 : ℝ := max r1 0
  have hr0_nn : 0 ≤ r0 := le_max_right _ _
  have hr0_lt : r0 < 1 := max_lt hr1_lt zero_lt_one
  let C_A : ℝ := max 2 (A_real d r0)
  have hCA_pos : 0 < C_A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C_A, hCA_pos, fun r hr => ?_⟩
  have h1r_pos : 0 < 1 - r := by linarith [hr.2]
  rw [le_div_iff₀ h1r_pos]
  by_cases hle : r ≤ r0
  · have hA_le : A_real d r ≤ A_real d r0 := A_real_mono d hr.1 hr0_lt hle
    have hCA_ge : A_real d r0 ≤ C_A := le_max_right _ _
    have h1r_le : 1 - r ≤ 1 := by linarith [hr.1]
    nlinarith [A_real_nonneg d hr.1]
  · push Not at hle
    have hr_mem : r ∈ Ico r1 1 := ⟨by linarith [le_max_left r1 (0 : ℝ)], hr.2⟩
    have hlt2 := hr1_prop r hr_mem
    have h2_le : 2 ≤ C_A := le_max_left _ _
    linarith

private lemma U_real_le_const_mul_L (d : RecData) :
    ∃ C_U : ℝ, 0 < C_U ∧ ∀ r ∈ Ico (0 : ℝ) 1, U_real d r ≤ C_U * L_fn r := by
  obtain ⟨C_A, hCA_pos, hCA⟩ := A_real_le_const_div d
  let C_U : ℝ := max (A_real d (1 / 2)) (2 * C_A)
  have hCU_pos : 0 < C_U := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C_U, hCU_pos, fun r hr => ?_⟩
  have hL_ge : 1 ≤ L_fn r := L_fn_ge_one hr.1 hr.2
  by_cases hr_half : r ≤ 1 / 2
  · have hU_le_A : U_real d r ≤ A_real d r := by
      refine (U_real_summable d hr.1 hr.2).tsum_le_tsum (fun n => ?_) (a_summable_real d hr.1 hr.2)
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n by positivity]
      exact mul_le_mul_of_nonneg_right (div_le_self (a_pos d n).le h1) (pow_nonneg hr.1 n)
    have hA_le : A_real d r ≤ A_real d (1 / 2) := A_real_mono d hr.1 (by norm_num) hr_half
    have hA_nn : 0 ≤ A_real d (1 / 2) := A_real_nonneg d (by norm_num)
    calc U_real d r ≤ A_real d (1 / 2) := hU_le_A.trans hA_le
      _ ≤ C_U := le_max_left _ _
      _ ≤ C_U * L_fn r := le_mul_of_one_le_right hCU_pos.le hL_ge
  · push Not at hr_half
    have hr_pos : 0 < r := by linarith
    have hint_log : ∫ t in (0 : ℝ)..r, 1 / (1 - t) = Real.log (1 / (1 - r)) := by
      let F : ℝ → ℝ := fun t => -Real.log (1 - t)
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r, HasDerivAt F (1 / (1 - t)) t := by
        intro t ht
        rw [Set.uIcc_of_le hr.1] at ht
        have h1t : 1 - t ≠ 0 := by linarith [ht.2, hr.2]
        have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
        have hlog := (Real.hasDerivAt_log h1t).comp t hlin
        have hneg := hlog.neg
        refine hneg.congr_deriv ?_
        ring
      have hcont : ContinuousOn (fun t : ℝ => 1 / (1 - t)) (Icc 0 r) :=
        continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht => by
          dsimp; linarith [ht.2, hr.2]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hr.1)
      have hF0 : F 0 = 0 := by simp [F]
      have hFr : F r = Real.log (1 / (1 - r)) := by
        dsimp [F]
        rw [one_div, Real.log_inv]
      linarith
    have hint_le : ∫ t in (0 : ℝ)..r, A_real d t ≤ C_A * L_fn r := by
      have hle : ∫ t in (0 : ℝ)..r, A_real d t ≤ ∫ t in (0 : ℝ)..r, C_A / (1 - t) := by
        apply intervalIntegral.integral_mono_on hr.1
          ((A_real_continuousOn d).mono (Icc_subset_Ico_right hr.2) |>.intervalIntegrable_of_Icc hr.1)
        · have hcont : ContinuousOn (fun t : ℝ => C_A / (1 - t)) (Icc 0 r) :=
            continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht => by
              dsimp; linarith [ht.2, hr.2]
          exact hcont.intervalIntegrable_of_Icc hr.1
        · intro t ht
          exact hCA t ⟨ht.1, ht.2.trans_lt hr.2⟩
      have hmul_eq : (fun t : ℝ => C_A / (1 - t)) = fun t : ℝ => C_A * (1 / (1 - t)) := by
        ext t; rw [div_eq_mul_one_div]
      have hmul : ∫ t in (0 : ℝ)..r, C_A / (1 - t) = C_A * Real.log (1 / (1 - r)) := by
        rw [hmul_eq, intervalIntegral.integral_const_mul, hint_log]
      have hlog_le : Real.log (1 / (1 - r)) ≤ L_fn r := by dsimp [L_fn]; linarith
      calc ∫ t in (0 : ℝ)..r, A_real d t
          ≤ C_A * Real.log (1 / (1 - r)) := hle.trans_eq hmul
        _ ≤ C_A * L_fn r := mul_le_mul_of_nonneg_left hlog_le hCA_pos.le
    have hU_eq : U_real d r = (∫ t in (0 : ℝ)..r, A_real d t) / r := by
      rw [← r_mul_U_eq_integral d hr.1 hr.2, mul_div_cancel_left₀ _ hr_pos.ne']
    rw [hU_eq, div_le_iff₀ hr_pos]
    have h2CA : 2 * C_A ≤ C_U := le_max_right _ _
    have hL_nn : 0 ≤ L_fn r := by linarith
    calc ∫ t in (0 : ℝ)..r, A_real d t
        ≤ C_A * L_fn r := hint_le
      _ ≤ (2 * C_A * r) * L_fn r := by
          have : C_A ≤ 2 * C_A * r := by nlinarith
          exact mul_le_mul_of_nonneg_right this hL_nn
      _ ≤ (C_U * r) * L_fn r := by gcongr
      _ = C_U * L_fn r * r := by ring

private lemma E_real_le_const_L_div (d : RecData) :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ r ∈ Ico (0 : ℝ) 1, E_real d r ≤ C_E * L_fn r / (1 - r) := by
  obtain ⟨C_A, hCA_pos, hCA⟩ := A_real_le_const_div d
  obtain ⟨C_U, hCU_pos, hCU⟩ := U_real_le_const_mul_L d
  refine ⟨4 * C_A * C_U, by positivity, fun r hr => ?_⟩
  have hE := E_real_le_four_A_U d hr.1 hr.2
  have hAr := hCA r hr
  have hUr := hCU r hr
  have hAr_nn : 0 ≤ A_real d r := A_real_nonneg d hr.1
  have hUr_nn : 0 ≤ U_real d r := tsum_nonneg fun n => by
    exact mul_nonneg (div_nonneg (a_pos d n).le (by positivity)) (pow_nonneg hr.1 n)
  have h1r_pos : 0 < 1 - r := by linarith [hr.2]
  calc E_real d r ≤ 4 * A_real d r * U_real d r := hE
    _ ≤ 4 * (C_A / (1 - r)) * (C_U * L_fn r) := by gcongr
    _ = (4 * C_A * C_U) * L_fn r / (1 - r) := by ring

/-! ## Section 3: Exponential solution Y, Gronwall bound, Holder regularity, and boundary zeros -/

private noncomputable def I_A (d : RecData) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((a_seq d n : ℂ) / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)

private lemma I_A_zero (d : RecData) : I_A d 0 = 0 := by
  dsimp [I_A]
  simp

private lemma I_A_summable_complex (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ((a_seq d n : ℂ) / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)) := by
  refine Summable.of_norm_bounded ((a_summable_real d (norm_nonneg z) hz).mul_right ‖z‖) fun n => ?_
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg (a_pos d n).le,
    norm_pow, pow_succ]
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n by positivity]
  have hle : a_seq d n / ((n : ℝ) + 1) ≤ a_seq d n := div_le_self (a_pos d n).le h1
  push_cast
  calc a_seq d n / ((n : ℝ) + 1) * (‖z‖ ^ n * ‖z‖)
      ≤ a_seq d n * (‖z‖ ^ n * ‖z‖) := by gcongr
    _ = a_seq d n * ‖z‖ ^ n * ‖z‖ := by ring

private lemma I_A_hasDerivAt (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (I_A d) (A_fn d z) z := by
  let c : ℕ → ℂ := fun n => if n = 0 then 0 else (a_seq d (n - 1) : ℂ) / (n : ℂ)
  have hc : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ => ‖c n‖ * r ^ n) := by
    intro r hr
    rw [← summable_nat_add_iff 1]
    have hsub : (fun n : ℕ => ‖c (n + 1)‖ * r ^ (n + 1)) =
        fun n : ℕ => (a_seq d n / ((n : ℝ) + 1) * r ^ n) * r := by
      ext n; dsimp [c]
      simp only [norm_div, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg (a_pos d n).le, pow_succ]
      push_cast; ring
    rw [hsub]
    exact (U_real_summable d hr.1.le hr.2).mul_right r
  have hd := power_series_hasDerivAt_complex hc hz
  have hf_eq : ∀ w ∈ ball (0 : ℂ) 1, (∑' n : ℕ, c n * w ^ n) = I_A d w := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have hsum : Summable (fun n : ℕ => c n * w ^ n) := by
      rw [← summable_nat_add_iff 1]
      have hsub : (fun n : ℕ => c (n + 1) * w ^ (n + 1)) =
          fun n : ℕ => ((a_seq d n : ℂ) / ((n + 1 : ℕ) : ℂ)) * w ^ (n + 1) := by
        ext n; simp [c]
      rw [hsub]
      exact I_A_summable_complex d hw
    rw [hsum.tsum_eq_zero_add]
    simp only [c, ↓reduceIte, zero_mul, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel]
    rfl
  have hev : (fun w : ℂ => ∑' n : ℕ, c n * w ^ n) =ᶠ[𝓝 z] I_A d :=
    Eventually.mono (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)) hf_eq
  have hd' := hd.congr_of_eventuallyEq hev.symm
  have hcongr : (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * c (n + 1) * z ^ n) =
      fun n : ℕ => (a_seq d n : ℂ) * z ^ n := by
    ext n; simp only [c, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpos : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hpos]
  rwa [hcongr] at hd'

private noncomputable def Y_fn (d : RecData) (z : ℂ) : ℂ := Complex.exp (-I_A d z)

private lemma Y_fn_zero (d : RecData) : Y_fn d 0 = 1 := by
  simp [Y_fn, I_A_zero]

private lemma Y_fn_ne_zero (d : RecData) (z : ℂ) : Y_fn d z ≠ 0 :=
  Complex.exp_ne_zero _

private lemma Y_fn_hasDerivAt (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (Y_fn d) (-A_fn d z * Y_fn d z) z := by
  have hd := (I_A_hasDerivAt d hz).neg.cexp
  refine hd.congr_deriv ?_
  dsimp [Y_fn]
  ring

private lemma Y_fn_differentiableOn (d : RecData) : DifferentiableOn ℂ (Y_fn d) (ball 0 1) :=
  fun _ hz => (Y_fn_hasDerivAt d (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt

private lemma Y_fn_deriv_eq (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (Y_fn d) z = -A_fn d z * Y_fn d z :=
  (Y_fn_hasDerivAt d hz).deriv

private lemma Y_fn_deriv_hasDerivAt (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (deriv (Y_fn d)) (E_fn d z * Y_fn d z) z := by
  have hev : deriv (Y_fn d) =ᶠ[𝓝 z] fun w => -A_fn d w * Y_fn d w :=
    Eventually.mono (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)) fun w hw =>
      Y_fn_deriv_eq d (mem_ball_zero_iff.mp hw)
  have hprod := ((A_fn_hasDerivAt d hz).neg).mul (Y_fn_hasDerivAt d hz)
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp; ring

private lemma Y_fn_deriv_differentiableOn (d : RecData) :
    DifferentiableOn ℂ (deriv (Y_fn d)) (ball 0 1) :=
  fun _ hz => (Y_fn_deriv_hasDerivAt d (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt

private lemma Y_fn_deriv2_differentiableOn (d : RecData) :
    DifferentiableOn ℂ (deriv (deriv (Y_fn d))) (ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hev : deriv (deriv (Y_fn d)) =ᶠ[𝓝 z] fun w => E_fn d w * Y_fn d w :=
    Eventually.mono (isOpen_ball.mem_nhds hz) fun w hw =>
      (Y_fn_deriv_hasDerivAt d (mem_ball_zero_iff.mp hw)).deriv
  have hE_diff : DifferentiableAt ℂ (E_fn d) z := by
    have hc : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ => ‖(e_seq d n : ℂ)‖ * r ^ n) := by
      intro r hr
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (e_nonneg d _)] using
        e_summable_real d hr.1.le hr.2
    exact (power_series_hasDerivAt_complex hc hz').differentiableAt
  exact (hE_diff.mul (Y_fn_hasDerivAt d hz').differentiableAt).congr_of_eventuallyEq hev
    |>.differentiableWithinAt

private noncomputable def y_seq (d : RecData) (n : ℕ) : ℂ :=
  iteratedDeriv n (Y_fn d) 0 / (n.factorial : ℂ)

private lemma y_seq_zero (d : RecData) : y_seq d 0 = 1 := by
  simp [y_seq, Y_fn_zero]

private lemma y_seq_one (d : RecData) : y_seq d 1 = -(a_seq d 0 : ℂ) := by
  have h0 : A_fn d 0 = (a_seq d 0 : ℂ) := by
    dsimp [A_fn]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [hn]
  simp [y_seq, iteratedDeriv_one, Y_fn_deriv_eq d (by norm_num : ‖(0 : ℂ)‖ < 1), h0, Y_fn_zero]

private lemma Y_fn_hasSum (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => y_seq d n * z ^ n) (Y_fn d z) :=
  differentiableOn_ball_hasSum (Y_fn_differentiableOn d) (mem_ball_zero_iff.mpr hz)

private lemma Y_fn_deriv_hasSum (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * y_seq d (n + 1) * z ^ n) (deriv (Y_fn d) z) := by
  have h := differentiableOn_ball_hasSum (Y_fn_deriv_differentiableOn d) (mem_ball_zero_iff.mpr hz)
  refine h.congr_fun fun n => ?_
  rw [← iteratedDeriv_succ' (f := Y_fn d)]
  dsimp [y_seq]
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hfac]

private lemma y_seq_summable_of_lt (d : RecData) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ‖y_seq d n‖ * r ^ n) := by
  let r₁ : ℝ := (r + 1) / 2
  have hr_lt : r < r₁ := by dsimp [r₁]; linarith
  have hr1_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr1_lt : r₁ < 1 := by dsimp [r₁]; linarith
  have hsum := (Y_fn_hasSum d (z := (r₁ : ℂ)) (by simpa [abs_of_pos hr1_pos] using hr1_lt)).summable
  obtain ⟨M, hM⟩ := hsum.tendsto_atTop_zero.norm.bddAbove_range
  have hq0 : 0 ≤ r / r₁ := div_nonneg hr0 hr1_pos.le
  have hq1 : r / r₁ < 1 := (div_lt_one hr1_pos).mpr hr_lt
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (max M 0))
  have hle : ‖y_seq d n * (r₁ : ℂ) ^ n‖ ≤ max M 0 := (hM ⟨n, rfl⟩).trans (le_max_left M 0)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr1_pos.le] at hle
  have hpow : r ^ n = (r / r₁) ^ n * r₁ ^ n := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr1_pos.ne')]
  calc ‖y_seq d n‖ * r ^ n
      = (‖y_seq d n‖ * r₁ ^ n) * (r / r₁) ^ n := by rw [hpow]; ring
    _ ≤ max M 0 * (r / r₁) ^ n := by gcongr

private lemma y_seq_rec (d : RecData) (n : ℕ) :
    ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * y_seq d (n + 2) =
      ∑ i ∈ Finset.range (n + 1), (e_seq d i : ℂ) * y_seq d (n - i) := by
  let c1 : ℕ → ℂ := fun k => ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * y_seq d (k + 2)
  let c2 : ℕ → ℂ := fun k => ∑ i ∈ Finset.range (k + 1), (e_seq d i : ℂ) * y_seq d (k - i)
  have hc1 : Summable (fun k : ℕ => ‖c1 k‖ * (1 / 2 : ℝ) ^ k) := by
    have hy34 := y_seq_summable_of_lt d (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
    have hq : Summable (fun k : ℕ => ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((2 / 3 : ℝ)) ^ k) := by
      have hnorm : ‖(2 / 3 : ℝ)‖ < 1 := by norm_num
      have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ 2) * (2 / 3 : ℝ) ^ k) :=
        summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
      have h2 : Summable (fun k : ℕ => ((k : ℝ) ^ 1) * (2 / 3 : ℝ) ^ k) :=
        summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
      have h3 : Summable (fun k : ℕ => (2 / 3 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have htot := (h1.add (h2.mul_left 3)).add (h3.mul_left 2)
      refine htot.congr fun k => by rw [pow_one]; ring
    obtain ⟨M, hM⟩ := hq.tendsto_atTop_zero.bddAbove_range
    have hy34_shift : Summable (fun k : ℕ => ‖y_seq d (k + 2)‖ * (3 / 4 : ℝ) ^ (k + 2)) :=
      hy34.comp_injective (fun x y h => Nat.add_right_cancel h)
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (by positivity)) (fun k => ?_)
      (hy34_shift.mul_left (max M 0 * (16 / 9)))
    have hle : ((k : ℝ) + 2) * ((k : ℝ) + 1) * (2 / 3 : ℝ) ^ k ≤ max M 0 :=
      (hM ⟨k, rfl⟩).trans (le_max_left M 0)
    have hnorm : ‖c1 k‖ = ((k : ℝ) + 2) * ((k : ℝ) + 1) * ‖y_seq d (k + 2)‖ := by
      dsimp [c1]
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]; push_cast; rfl
    rw [hnorm]
    have hpow : (1 / 2 : ℝ) ^ k = (2 / 3 : ℝ) ^ k * (3 / 4 : ℝ) ^ (k + 2) * (16 / 9 : ℝ) := by
      rw [pow_add, ← mul_assoc, ← mul_pow]
      norm_num
      ring
    calc ((k : ℝ) + 2) * ((k : ℝ) + 1) * ‖y_seq d (k + 2)‖ * (1 / 2 : ℝ) ^ k
        = (‖y_seq d (k + 2)‖ * (3 / 4 : ℝ) ^ (k + 2)) *
            (((k : ℝ) + 2) * ((k : ℝ) + 1) * (2 / 3 : ℝ) ^ k) * (16 / 9 : ℝ) := by rw [hpow]; ring
      _ ≤ (‖y_seq d (k + 2)‖ * (3 / 4 : ℝ) ^ (k + 2)) * max M 0 * (16 / 9 : ℝ) := by gcongr
      _ = max M 0 * (16 / 9) * (‖y_seq d (k + 2)‖ * (3 / 4 : ℝ) ^ (k + 2)) := by ring
  have hc2 : Summable (fun k : ℕ => ‖c2 k‖ * (1 / 2 : ℝ) ^ k) := by
    have he12 : Summable (fun k : ℕ => ‖(e_seq d k : ℂ)‖ * (1 / 2 : ℝ) ^ k) := by
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (e_nonneg d _)] using
        e_summable_real d (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hy12 := y_seq_summable_of_lt d (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmul := summable_norm_sum_mul_range_of_summable_norm he12.norm hy12.norm
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hmul
    dsimp [c2]
    calc ‖∑ i ∈ Finset.range (k + 1), (e_seq d i : ℂ) * y_seq d (k - i)‖ * (1 / 2 : ℝ) ^ k
        ≤ (∑ i ∈ Finset.range (k + 1), ‖(e_seq d i : ℂ) * y_seq d (k - i)‖) * (1 / 2 : ℝ) ^ k := by
          gcongr; exact norm_sum_le _ _
      _ = ∑ i ∈ Finset.range (k + 1), ‖(e_seq d i : ℂ)‖ * (1 / 2 : ℝ) ^ i *
            (‖y_seq d (k - i)‖ * (1 / 2 : ℝ) ^ (k - i)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hp : (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (k - i) = (1 / 2 : ℝ) ^ k := by
            rw [← pow_add]; congr 1; omega
          rw [norm_mul, ← hp]; ring
      _ = ‖∑ i ∈ Finset.range (k + 1), (‖(e_seq d i : ℂ)‖ * (1 / 2 : ℝ) ^ i) *
            (‖y_seq d (k - i)‖ * (1 / 2 : ℝ) ^ (k - i))‖ := by
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)]
      _ ≤ _ := by
          simp only [Real.norm_eq_abs]
          exact le_rfl
  have heq_fn : ∀ θ : ℝ,
      (∑' k : ℕ, c1 k * ((1 / 2 : ℝ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) =
      (∑' k : ℕ, c2 k * ((1 / 2 : ℝ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) := by
    intro θ
    let z : ℂ := ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hz : ‖z‖ < 1 := by
      dsimp [z]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
        show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      norm_num
    have h1 : (∑' k : ℕ, c1 k * z ^ k) = deriv (deriv (Y_fn d)) z := by
      have hs := differentiableOn_ball_hasSum (Y_fn_deriv2_differentiableOn d) (mem_ball_zero_iff.mpr hz)
      have hs' : HasSum (fun k : ℕ => c1 k * z ^ k) (deriv (deriv (Y_fn d)) z) := by
        refine hs.congr_fun fun k => ?_
        rw [← iteratedDeriv_succ' (f := deriv (Y_fn d)), ← iteratedDeriv_succ' (f := Y_fn d)]
        dsimp [c1, y_seq]
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
        have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hk2, hfac]
      exact hs'.tsum_eq
    have h2 : (∑' k : ℕ, c2 k * z ^ k) = E_fn d z * Y_fn d z := by
      have hez : Summable (fun k : ℕ => ‖(e_seq d k : ℂ) * z ^ k‖) := (e_summable_complex d hz).norm
      have hyz : Summable (fun k : ℕ => ‖y_seq d k * z ^ k‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
          (y_seq_summable_of_lt d (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
        rw [norm_mul, norm_pow]
        have hz_le : ‖z‖ ≤ 1 / 2 := by
          dsimp [z]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
            show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
        gcongr
      rw [E_fn, ← (Y_fn_hasSum d hz).tsum_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hez hyz]
      congr 1; ext k; dsimp [c2]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hp : z ^ i * z ^ (k - i) = z ^ k := by rw [← pow_add]; congr 1; omega
      rw [← hp]; ring
    have h3 : deriv (deriv (Y_fn d)) z = E_fn d z * Y_fn d z :=
      (Y_fn_deriv_hasDerivAt d hz).deriv
    exact h1.trans (h3.trans h2.symm)
  have hf1 := circle_fourier_coeff (by norm_num : (0 : ℝ) ≤ 1 / 2) hc1 n
  have hf2 := circle_fourier_coeff (by norm_num : (0 : ℝ) ≤ 1 / 2) hc2 n
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑' k : ℕ, c1 k * ((1 / 2 : ℝ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) *
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑' k : ℕ, c2 k * ((1 / 2 : ℝ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) *
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [heq_fn θ]
  rw [hf1, hf2] at hint_eq
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow : ((1 / 2 : ℝ) : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have heq_c := mul_left_cancel₀ h2pi hint_eq
  exact mul_right_cancel₀ hpow heq_c

private noncomputable def y_maj (d : RecData) : ℕ → ℝ
  | 0 => 1
  | 1 => a_seq d 0
  | n + 2 => (∑ i ∈ Finset.range (n + 1), e_seq d i * y_maj d (n - i)) / (((n : ℝ) + 2) * ((n : ℝ) + 1))

private lemma y_maj_nonneg (d : RecData) (n : ℕ) : 0 ≤ y_maj d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [y_maj]
    · simp [y_maj, (a_pos d 0).le]
    · simp only [y_maj]
      refine div_nonneg (Finset.sum_nonneg fun i hi => ?_) (by positivity)
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_nonneg (e_nonneg d i) (ih (n - i) (by omega))

private lemma norm_y_seq_le_maj (d : RecData) (n : ℕ) : ‖y_seq d n‖ ≤ y_maj d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [y_seq_zero, y_maj]
    · simp [y_seq_one, y_maj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (a_pos d 0)]
    · have hrec := y_seq_rec d n
      have hden : 0 < ((n : ℝ) + 2) * ((n : ℝ) + 1) := by positivity
      have hnorm : ((n : ℝ) + 2) * ((n : ℝ) + 1) * ‖y_seq d (n + 2)‖ =
          ‖∑ i ∈ Finset.range (n + 1), (e_seq d i : ℂ) * y_seq d (n - i)‖ := by
        rw [← hrec, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]; push_cast; rfl
      have hle : ‖∑ i ∈ Finset.range (n + 1), (e_seq d i : ℂ) * y_seq d (n - i)‖ ≤
          ∑ i ∈ Finset.range (n + 1), e_seq d i * y_maj d (n - i) := by
        calc ‖∑ i ∈ Finset.range (n + 1), (e_seq d i : ℂ) * y_seq d (n - i)‖
            ≤ ∑ i ∈ Finset.range (n + 1), ‖(e_seq d i : ℂ) * y_seq d (n - i)‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range (n + 1), e_seq d i * y_maj d (n - i) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (e_nonneg d i)]
              exact mul_le_mul_of_nonneg_left (ih (n - i) (by omega)) (e_nonneg d i)
      simp only [y_maj]
      rw [le_div_iff₀ hden, mul_comm]
      linarith

private lemma y_seq_summable (d : RecData) : Summable (fun n : ℕ => ‖y_seq d n‖) := by
  obtain ⟨C_E, hCE_pos, hCE⟩ := E_real_le_const_L_div d
  have hE_int : ∀ r ∈ Ico (0 : ℝ) 1, ∫ t in (0 : ℝ)..r, (1 - t) * E_real d t ≤ 2 * C_E := by
    intro r hr
    have hint_L : ∫ t in (0 : ℝ)..r, L_fn t ≤ 2 := by
      have hlog_int : ∫ t in (0 : ℝ)..r, Real.log (1 / (1 - t)) ≤ 1 := by
        let F : ℝ → ℝ := fun t => (1 - t) * Real.log (1 - t) + t
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r, HasDerivAt F (Real.log (1 / (1 - t))) t := by
          intro t ht
          rw [Set.uIcc_of_le hr.1] at ht
          have h1t : 1 - t ≠ 0 := by linarith [ht.2, hr.2]
          have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
          have hlog := (Real.hasDerivAt_log h1t).comp t hlin
          have hprod := (hlin.mul hlog).add (hasDerivAt_id t)
          refine hprod.congr_deriv ?_
          dsimp
          rw [one_div, Real.log_inv]
          field_simp [h1t]
          ring
        have hcont : ContinuousOn (fun t : ℝ => Real.log (1 / (1 - t))) (Icc 0 r) := by
          intro t ht
          have h1t : 1 - t ≠ 0 := by linarith [ht.2, hr.2]
          exact ((continuousAt_const.div (Continuous.sub continuous_const continuous_id).continuousAt
            (by dsimp; exact h1t)).log (one_div_ne_zero h1t)).continuousWithinAt
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hr.1)
        have hF0 : F 0 = 0 := by simp [F]
        have hFr : F r ≤ 1 := by
          dsimp [F]
          have h1r : 0 < 1 - r := by linarith [hr.2]
          have h1r_le : 1 - r ≤ 1 := by linarith [hr.1]
          have hlog_le : Real.log (1 - r) ≤ 0 := Real.log_nonpos h1r.le h1r_le
          have hmul_le : (1 - r) * Real.log (1 - r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1r.le hlog_le
          linarith [hr.2]
        linarith
      have hsum_L : ∫ t in (0 : ℝ)..r, L_fn t = (∫ _ in (0 : ℝ)..r, (1 : ℝ)) +
          ∫ t in (0 : ℝ)..r, Real.log (1 / (1 - t)) := by
        apply intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        have hcont : ContinuousOn (fun t : ℝ => Real.log (1 / (1 - t))) (Icc 0 r) := by
          intro t ht
          have h1t : 1 - t ≠ 0 := by linarith [ht.2, hr.2]
          exact ((continuousAt_const.div (Continuous.sub continuous_const continuous_id).continuousAt
            (by dsimp; exact h1t)).log (one_div_ne_zero h1t)).continuousWithinAt
        exact hcont.intervalIntegrable_of_Icc hr.1
      rw [hsum_L, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
      linarith [hr.2]
    have hE_cont : ContinuousOn (E_real d) (Ico 0 1) := by
      intro t ht
      have hc : ∀ x ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ => |e_seq d n| * x ^ n) := by
        intro x hx; simpa [abs_of_nonneg (e_nonneg d _)] using e_summable_real d hx.1.le hx.2
      exact (power_series_hasDerivAt_real hc (by linarith [ht.1]) ht.2).continuousAt.continuousWithinAt
    have hle : ∫ t in (0 : ℝ)..r, (1 - t) * E_real d t ≤ ∫ t in (0 : ℝ)..r, C_E * L_fn t := by
      apply intervalIntegral.integral_mono_on hr.1
      · exact ((Continuous.sub continuous_const continuous_id).continuousOn.mul
          (hE_cont.mono (Icc_subset_Ico_right hr.2))).intervalIntegrable_of_Icc hr.1
      · refine (continuousOn_const.mul ?_).intervalIntegrable_of_Icc hr.1
        intro t ht
        have h1t : 1 - t ≠ 0 := by linarith [ht.2, hr.2]
        exact (continuousAt_const.add ((continuousAt_const.div
          (Continuous.sub continuous_const continuous_id).continuousAt (by dsimp; exact h1t)).log
          (one_div_ne_zero h1t))).continuousWithinAt
      · intro t ht
        have ht_mem : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hr.2⟩
        have h1t : 0 < 1 - t := by linarith [ht.2, hr.2]
        have hEt := hCE t ht_mem
        rw [le_div_iff₀ h1t] at hEt
        linarith
    rw [intervalIntegral.integral_const_mul] at hle
    simpa [mul_comm] using hle.trans (mul_le_mul_of_nonneg_left hint_L hCE_pos.le)
  let B_Y : ℝ := (1 + a_seq d 0) * Real.exp (2 * C_E)
  have hpart_le : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 2), y_maj d n ≤ B_Y := by
    intro N
    let P : ℝ → ℝ := fun s => ∑ n ∈ Finset.range (N + 2), y_maj d n * s ^ n
    let P' : ℝ → ℝ := fun s => ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 1) * y_maj d (n + 1) * s ^ n
    let P'' : ℝ → ℝ := fun s => ∑ n ∈ Finset.range N, ((n : ℝ) + 2) * ((n : ℝ) + 1) * y_maj d (n + 2) * s ^ n
    have hP_deriv : ∀ s : ℝ, HasDerivAt P (P' s) s := by
      intro s
      have hterm : ∀ n : ℕ, HasDerivAt (fun x : ℝ => y_maj d n * x ^ n)
          (if n = 0 then 0 else (n : ℝ) * y_maj d n * s ^ (n - 1)) s := by
        intro n; cases n with
        | zero => simpa using hasDerivAt_const s (y_maj d 0)
        | succ m => simpa [mul_assoc, mul_comm, mul_left_comm] using
            ((hasDerivAt_pow (m + 1) s).const_mul (y_maj d (m + 1)))
      have hs := HasDerivAt.fun_sum (u := Finset.range (N + 2)) fun n _ => hterm n
      have hsum_eq : (∑ n ∈ Finset.range (N + 2), if n = 0 then (0 : ℝ) else (n : ℝ) * y_maj d n * s ^ (n - 1)) = P' s := by
        rw [Finset.sum_range_succ']; simp [P']
      rwa [hsum_eq] at hs
    have hP'_deriv : ∀ s : ℝ, HasDerivAt P' (P'' s) s := by
      intro s
      have hterm : ∀ n : ℕ, HasDerivAt (fun x : ℝ => ((n : ℝ) + 1) * y_maj d (n + 1) * x ^ n)
          (if n = 0 then 0 else ((n : ℝ) + 1) * (n : ℝ) * y_maj d (n + 1) * s ^ (n - 1)) s := by
        intro n; cases n with
        | zero => simpa using hasDerivAt_const s _
        | succ m =>
          have hd0 := (hasDerivAt_pow (m + 1) s).const_mul ((((m + 1 : ℕ) : ℝ) + 1) * y_maj d (m + 1 + 1))
          refine hd0.congr_deriv ?_
          push_cast; ring
      have hs := HasDerivAt.fun_sum (u := Finset.range (N + 1)) fun n _ => hterm n
      have hsum_eq : (∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℝ) else
          ((n : ℝ) + 1) * (n : ℝ) * y_maj d (n + 1) * s ^ (n - 1)) = P'' s := by
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero, Nat.add_sub_cancel]
        dsimp [P'']
        refine Finset.sum_congr rfl fun n _ => ?_
        push_cast; ring
      rwa [hsum_eq] at hs
    have hP0 : P 0 = 1 := by
      dsimp [P]; rw [Finset.sum_range_succ']; simp [y_maj]
    have hP'0 : P' 0 = a_seq d 0 := by
      dsimp [P']; rw [Finset.sum_range_succ']; simp [y_maj]
    have hP_pos : ∀ s ∈ Ico (0 : ℝ) 1, 1 ≤ P s := by
      intro s hs
      dsimp [P]
      have h0 : y_maj d 0 * s ^ 0 ≤ ∑ n ∈ Finset.range (N + 2), y_maj d n * s ^ n :=
        Finset.single_le_sum (fun n _ => mul_nonneg (y_maj_nonneg d n) (pow_nonneg hs.1 n))
          (Finset.mem_range.mpr (by omega))
      simpa [y_maj] using h0
    have hP''_le : ∀ s ∈ Ico (0 : ℝ) 1, P'' s ≤ E_real d s * P s := by
      intro s hs
      have hsub : P'' s = ∑ n ∈ Finset.range N, (∑ i ∈ Finset.range (n + 1), e_seq d i * y_maj d (n - i)) * s ^ n := by
        dsimp [P'']
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [y_maj]
        have hden : ((n : ℝ) + 2) * ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hden]
      rw [hsub]
      -- Each term (i, n - i) with n < N has i < N + 2 and n - i < N + 2
      have hprod_le : ∑ n ∈ Finset.range N, (∑ i ∈ Finset.range (n + 1), e_seq d i * y_maj d (n - i)) * s ^ n ≤
          (∑ i ∈ Finset.range (N + 2), e_seq d i * s ^ i) * (∑ j ∈ Finset.range (N + 2), y_maj d j * s ^ j) := by
        have hsig : ∑ n ∈ Finset.range N, (∑ i ∈ Finset.range (n + 1), e_seq d i * y_maj d (n - i)) * s ^ n =
            ∑ p ∈ (Finset.range N).sigma (fun n => Finset.range (n + 1)),
              (e_seq d p.2 * s ^ p.2) * (y_maj d (p.1 - p.2) * s ^ (p.1 - p.2)) := by
          have h1 : ∀ n ∈ Finset.range N, (∑ i ∈ Finset.range (n + 1), e_seq d i * y_maj d (n - i)) * s ^ n =
              ∑ i ∈ Finset.range (n + 1), (e_seq d i * s ^ i) * (y_maj d (n - i) * s ^ (n - i)) := by
            intro n _
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hp : s ^ i * s ^ (n - i) = s ^ n := by rw [← pow_add]; congr 1; omega
            calc e_seq d i * y_maj d (n - i) * s ^ n = e_seq d i * y_maj d (n - i) * (s ^ i * s ^ (n - i)) := by rw [hp]
              _ = _ := by ring
          rw [Finset.sum_congr rfl h1]
          exact Finset.sum_sigma' (Finset.range N) (fun n => Finset.range (n + 1))
            (fun n i => (e_seq d i * s ^ i) * (y_maj d (n - i) * s ^ (n - i)))
        have hprod' : (∑ i ∈ Finset.range (N + 2), e_seq d i * s ^ i) * (∑ j ∈ Finset.range (N + 2), y_maj d j * s ^ j) =
            ∑ q ∈ Finset.range (N + 2) ×ˢ Finset.range (N + 2),
              (e_seq d q.1 * s ^ q.1) * (y_maj d q.2 * s ^ q.2) := by
          rw [Finset.sum_mul_sum]
          exact (Finset.sum_product' (Finset.range (N + 2)) (Finset.range (N + 2))
            (fun i j => (e_seq d i * s ^ i) * (y_maj d j * s ^ j))).symm
        rw [hsig, hprod']
        have hsub_set : ((Finset.range N).sigma (fun n => Finset.range (n + 1))).image
            (fun p : Σ _ : ℕ, ℕ => (p.2, p.1 - p.2)) ⊆ Finset.range (N + 2) ×ˢ Finset.range (N + 2) := by
          intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨⟨n, i⟩, hp, rfl⟩
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
        have hinj : Set.InjOn (fun p : Σ _ : ℕ, ℕ => (p.2, p.1 - p.2))
            ((Finset.range N).sigma (fun n => Finset.range (n + 1))) := by
          rintro ⟨n1, i1⟩ h1 ⟨n2, i2⟩ h2 heq
          rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at h1 h2
          dsimp only at h1 h2 heq
          have hi : i1 = i2 := congrArg Prod.fst heq
          have hsub_eq : n1 - i1 = n2 - i2 := congrArg Prod.snd heq
          have hn : n1 = n2 := by omega
          subst hn; subst hi; rfl
        rw [← Finset.sum_image (f := fun q : ℕ × ℕ => (e_seq d q.1 * s ^ q.1) * (y_maj d q.2 * s ^ q.2))
          (fun p1 hp1 p2 hp2 => hinj hp1 hp2)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun q _ _ =>
          mul_nonneg (mul_nonneg (e_nonneg d _) (pow_nonneg hs.1 _))
            (mul_nonneg (y_maj_nonneg d _) (pow_nonneg hs.1 _))
      have hE_sum_le : ∑ i ∈ Finset.range (N + 2), e_seq d i * s ^ i ≤ E_real d s :=
        (e_summable_real d hs.1 hs.2).sum_le_tsum _ fun i _ => mul_nonneg (e_nonneg d i) (pow_nonneg hs.1 i)
      have hP_nn : 0 ≤ P s := le_trans zero_le_one (hP_pos s hs)
      calc ∑ n ∈ Finset.range N, (∑ i ∈ Finset.range (n + 1), e_seq d i * y_maj d (n - i)) * s ^ n
          ≤ (∑ i ∈ Finset.range (N + 2), e_seq d i * s ^ i) * P s := hprod_le
        _ ≤ E_real d s * P s := mul_le_mul_of_nonneg_right hE_sum_le hP_nn
    have hr_bound : ∀ r ∈ Ico (0 : ℝ) 1, P r ≤ B_Y := by
      intro r hr
      have hE_cont : ContinuousOn (E_real d) (Icc 0 r) := by
        intro t ht
        have hc : ∀ x ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ => |e_seq d n| * x ^ n) := by
          intro x hx; simpa [abs_of_nonneg (e_nonneg d _)] using e_summable_real d hx.1.le hx.2
        exact (power_series_hasDerivAt_real hc (by linarith [ht.1]) (ht.2.trans_lt hr.2)).continuousAt.continuousWithinAt
      have hEP_cont : ContinuousOn (fun t : ℝ => E_real d t * P t) (Icc 0 r) :=
        hE_cont.mul (continuous_finsetSum _ fun n _ =>
          continuous_const.mul (continuous_pow n)).continuousOn
      have hG_bound : ∀ s ∈ Icc (0 : ℝ) r,
          P s ≤ (1 + a_seq d 0) + ∫ t in (0 : ℝ)..s, (1 - t) * (E_real d t * P t) := by
        let I1 : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, E_real d t * P t
        let I2 : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, t * (E_real d t * P t)
        have hI1 := primitive_hasDerivAt_on_Ioo hr.1 hEP_cont
        have hEP_t_cont : ContinuousOn (fun t : ℝ => t * (E_real d t * P t)) (Icc 0 r) :=
          continuousOn_id.mul hEP_cont
        have hI2 := primitive_hasDerivAt_on_Ioo hr.1 hEP_t_cont
        let F : ℝ → ℝ := fun u => (1 + a_seq d 0 * u + u * I1 u - I2 u) - P u
        have hF_cont : ContinuousOn F (Icc 0 r) := by
          have hP_cont : Continuous P := continuous_finsetSum _ fun n _ =>
            continuous_const.mul (continuous_pow n)
          exact (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
            (continuousOn_id.mul hI1.1)).sub hI2.1).sub hP_cont.continuousOn
        have hF_deriv : ∀ u ∈ Ioo (0 : ℝ) r,
            HasDerivAt F (a_seq d 0 + I1 u - P' u) u := by
          intro u hu
          have h1 : HasDerivAt (fun x : ℝ => 1 + a_seq d 0 * x) (a_seq d 0) u := by
            simpa using ((hasDerivAt_id u).const_mul (a_seq d 0)).const_add 1
          have h2 : HasDerivAt (fun x : ℝ => x * I1 x) (1 * I1 u + u * (E_real d u * P u)) u :=
            (hasDerivAt_id u).mul (hI1.2 u hu)
          have h3 := ((h1.add h2).sub (hI2.2 u hu)).sub (hP_deriv u)
          refine h3.congr_deriv ?_
          ring
        have hF_deriv_nn : ∀ u ∈ Ioo (0 : ℝ) r, 0 ≤ a_seq d 0 + I1 u - P' u := by
          intro u hu
          have hP'_cont : Continuous P' := continuous_finsetSum _ fun n _ =>
            continuous_const.mul (continuous_pow n)
          have hP''_cont : Continuous P'' := continuous_finsetSum _ fun n _ =>
            continuous_const.mul (continuous_pow n)
          have hP'_int : P' u - a_seq d 0 = ∫ t in (0 : ℝ)..u, P'' t := by
            have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := u)
              (fun t _ => hP'_deriv t) (hP''_cont.intervalIntegrable 0 u)
            linarith [hP'0]
          have hle_int : ∫ t in (0 : ℝ)..u, P'' t ≤ I1 u := by
            apply intervalIntegral.integral_mono_on hu.1.le (hP''_cont.intervalIntegrable _ _)
              ((hEP_cont.mono (Icc_subset_Icc_right hu.2.le)).intervalIntegrable_of_Icc hu.1.le)
            intro t ht
            exact hP''_le t ⟨ht.1, ht.2.trans_lt (hu.2.trans hr.2)⟩
          linarith
        have hF_nn : ∀ s ∈ Icc (0 : ℝ) r, 0 ≤ F s := by
          intro s hs
          by_cases hs0 : s = 0
          · subst hs0; simp [F, I1, I2, hP0]
          · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
            obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope F (fun u => a_seq d 0 + I1 u - P' u)
              hs_pos (hF_cont.mono (Icc_subset_Icc_right hs.2))
              (fun u hu => hF_deriv u ⟨hu.1, hu.2.trans_le hs.2⟩)
            have hc_nn : 0 ≤ a_seq d 0 + I1 c - P' c := hF_deriv_nn c ⟨hc.1, hc.2.trans_le hs.2⟩
            rw [hceq] at hc_nn
            have hF0 : F 0 = 0 := by simp [F, I1, I2, hP0]
            have hnum : 0 ≤ F s - F 0 := (div_nonneg_iff.mp hc_nn).elim
              (fun h => h.1) (fun h => by linarith)
            linarith
        intro s hs
        have hFs := hF_nn s hs
        have hsplit : ∫ t in (0 : ℝ)..s, (s - t) * (E_real d t * P t) = s * I1 s - I2 s := by
          have h1 : IntervalIntegrable (fun t => s * (E_real d t * P t)) volume 0 s :=
            ((hEP_cont.mono (Icc_subset_Icc_right hs.2)).const_mul s).intervalIntegrable_of_Icc hs.1
          have h2 : IntervalIntegrable (fun t => t * (E_real d t * P t)) volume 0 s :=
            (hEP_t_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
          have heq : (fun t : ℝ => (s - t) * (E_real d t * P t)) =
              fun t => s * (E_real d t * P t) - t * (E_real d t * P t) := by
            ext t; ring
          rw [heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
        have hle_int2 : ∫ t in (0 : ℝ)..s, (s - t) * (E_real d t * P t) ≤
            ∫ t in (0 : ℝ)..s, (1 - t) * (E_real d t * P t) := by
          apply intervalIntegral.integral_mono_on hs.1
          · exact (((continuousOn_const.sub continuousOn_id).mul
              (hEP_cont.mono (Icc_subset_Icc_right hs.2)))).intervalIntegrable_of_Icc hs.1
          · exact (((continuousOn_const.sub continuousOn_id).mul
              (hEP_cont.mono (Icc_subset_Icc_right hs.2)))).intervalIntegrable_of_Icc hs.1
          · intro t ht
            have hEP_nn : 0 ≤ E_real d t * P t := by
              have ht_mem : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt (hs.2.trans_lt hr.2)⟩
              exact mul_nonneg (tsum_nonneg fun n => mul_nonneg (e_nonneg d n) (pow_nonneg ht_mem.1 n))
                (le_trans zero_le_one (hP_pos t ht_mem))
            exact mul_le_mul_of_nonneg_right (by linarith [hs.2, hr.2]) hEP_nn
        have hs1 : a_seq d 0 * s ≤ a_seq d 0 := mul_le_of_le_one_right (a_pos d 0).le (hs.2.trans hr.2.le)
        dsimp [F] at hFs
        linarith
      let G : ℝ → ℝ := fun s => (1 + a_seq d 0) + ∫ t in (0 : ℝ)..s, (1 - t) * (E_real d t * P t)
      have hG_pos : ∀ s ∈ Icc (0 : ℝ) r, 1 ≤ G s := by
        intro s hs
        have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..s, (1 - t) * (E_real d t * P t) := by
          apply intervalIntegral.integral_nonneg hs.1
          intro t ht
          have ht_mem : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt (hs.2.trans_lt hr.2)⟩
          exact mul_nonneg (by linarith [ht_mem.2])
            (mul_nonneg (tsum_nonneg fun n => mul_nonneg (e_nonneg d n) (pow_nonneg ht_mem.1 n))
              (le_trans zero_le_one (hP_pos t ht_mem)))
        linarith [(a_pos d 0).le]
      have h1EP_cont : ContinuousOn (fun t : ℝ => (1 - t) * (E_real d t * P t)) (Icc 0 r) :=
        (continuousOn_const.sub continuousOn_id).mul hEP_cont
      have hG_deriv := primitive_hasDerivAt_on_Ioo hr.1 h1EP_cont
      have hlogG_cont : ContinuousOn (fun s => Real.log (G s)) (Icc 0 r) := fun s hs =>
        ContinuousWithinAt.log
          ((continuousOn_const (c := 1 + a_seq d 0)).add hG_deriv.1 s hs)
          (by dsimp [G]; linarith [hG_pos s hs])
      have hlogG_deriv : ∀ s ∈ Ioo (0 : ℝ) r,
          HasDerivAt (fun u => Real.log (G u)) (((1 - s) * (E_real d s * P s)) / G s) s := by
        intro s hs
        have hGs_ne : G s ≠ 0 := by linarith [hG_pos s ⟨hs.1.le, hs.2.le⟩]
        have hGs := (hasDerivAt_const s (1 + a_seq d 0)).add (hG_deriv.2 s hs)
        have hlog := (Real.hasDerivAt_log hGs_ne).comp s hGs
        refine hlog.congr_deriv ?_
        dsimp [G]
        ring
      have hr_le_G : P r ≤ G r := hG_bound r ⟨hr.1, le_rfl⟩
      have hlog_bound : Real.log (G r) - Real.log (G 0) ≤ 2 * C_E := by
        have hcont_deriv : ContinuousOn (fun s => ((1 - s) * (E_real d s * P s)) / G s) (Icc 0 r) :=
          (h1EP_cont.div (continuousOn_const.add hG_deriv.1) fun s hs => by linarith [hG_pos s hs])
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 hlogG_cont hlogG_deriv
          (hcont_deriv.intervalIntegrable_of_Icc hr.1)
        have hle_int : ∫ s in (0 : ℝ)..r, ((1 - s) * (E_real d s * P s)) / G s ≤
            ∫ s in (0 : ℝ)..r, (1 - s) * E_real d s := by
          apply intervalIntegral.integral_mono_on hr.1 (hcont_deriv.intervalIntegrable_of_Icc hr.1)
          · exact ((continuousOn_const.sub continuousOn_id).mul hE_cont).intervalIntegrable_of_Icc hr.1
          · intro s hs
            have hs_mem : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_lt hr.2⟩
            have hP_le_G : P s ≤ G s := hG_bound s hs
            have hG_pos_s : 0 < G s := by linarith [hG_pos s hs]
            have h1s_E : 0 ≤ (1 - s) * E_real d s :=
              mul_nonneg (by linarith [hs_mem.2])
                (tsum_nonneg fun n => mul_nonneg (e_nonneg d n) (pow_nonneg hs_mem.1 n))
            calc ((1 - s) * (E_real d s * P s)) / G s
                = ((1 - s) * E_real d s) * (P s / G s) := by ring
              _ ≤ ((1 - s) * E_real d s) * 1 := by
                  gcongr; exact (div_le_one hG_pos_s).mpr hP_le_G
              _ = (1 - s) * E_real d s := mul_one _
        rw [← hftc]
        exact hle_int.trans (hE_int r hr)
      have hG0 : G 0 = 1 + a_seq d 0 := by simp [G]
      have hG_le : G r ≤ B_Y := by
        have h1 : Real.log (G r) ≤ Real.log (1 + a_seq d 0) + 2 * C_E := by
          rw [hG0] at hlog_bound; linarith
        have hG_r_pos : 0 < G r := by linarith [hG_pos r ⟨hr.1, le_rfl⟩]
        have ha1_pos : 0 < 1 + a_seq d 0 := by linarith [a_pos d 0]
        calc G r = Real.exp (Real.log (G r)) := (Real.exp_log hG_r_pos).symm
          _ ≤ Real.exp (Real.log (1 + a_seq d 0) + 2 * C_E) := Real.exp_le_exp.mpr h1
          _ = (1 + a_seq d 0) * Real.exp (2 * C_E) := by rw [Real.exp_add, Real.exp_log ha1_pos]
          _ = B_Y := rfl
      exact hr_le_G.trans hG_le
    have hP_cont : Continuous P := continuous_finsetSum _ fun n _ =>
      continuous_const.mul (continuous_pow n)
    have hlim : Tendsto P (𝓝[<] 1) (𝓝 (∑ n ∈ Finset.range (N + 2), y_maj d n)) := by
      have hP1 : P 1 = ∑ n ∈ Finset.range (N + 2), y_maj d n := by simp [P]
      rw [← hP1]
      exact hP_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hfreq : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ico (0 : ℝ) 1 :=
      (eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
        fun r hr _ => hr.le)).and self_mem_nhdsWithin
    exact le_of_tendsto hlim (hfreq.mono fun r hr => hr_bound r hr)
  have hsum_maj : Summable (y_maj d) := by
    have hle : ∀ N : ℕ, ∑ n ∈ Finset.range N, y_maj d n ≤ B_Y := fun N =>
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : N ≤ N + 2))
        fun n _ _ => y_maj_nonneg d n).trans (hpart_le N)
    exact summable_of_sum_range_le (y_maj_nonneg d) hle
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_y_seq_le_maj d) hsum_maj

private noncomputable def Y_cl (d : RecData) (z : ℂ) : ℂ := ∑' n : ℕ, y_seq d n * z ^ n

private lemma Y_cl_eq_Y_fn (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) : Y_cl d z = Y_fn d z :=
  (Y_fn_hasSum d hz).tsum_eq

private lemma Y_cl_continuousOn (d : RecData) : ContinuousOn (Y_cl d) (closedBall 0 1) := by
  refine continuousOn_tsum (fun n => by fun_prop) (y_seq_summable d) fun n z hz => ?_
  rw [mem_closedBall_zero_iff] at hz
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

private lemma Y_cl_bdd (d : RecData) :
    ∃ M_Y : ℝ, 0 < M_Y ∧ ∀ z ∈ closedBall (0 : ℂ) 1, ‖Y_cl d z‖ ≤ M_Y := by
  let M_Y : ℝ := ∑' n : ℕ, ‖y_seq d n‖
  have hM_pos : 0 < M_Y := by
    have h0 : ‖y_seq d 0‖ ≤ M_Y := (y_seq_summable d).le_tsum 0 (fun n _ => norm_nonneg _)
    rw [y_seq_zero, norm_one] at h0
    linarith
  refine ⟨M_Y, hM_pos, fun z hz => ?_⟩
  rw [mem_closedBall_zero_iff] at hz
  have hs : Summable (fun n : ℕ => y_seq d n * z ^ n) := by
    refine Summable.of_norm_bounded (y_seq_summable d) fun n => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  calc ‖Y_cl d z‖ ≤ ∑' n : ℕ, ‖y_seq d n * z ^ n‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ M_Y := hs.norm.tsum_le_tsum (fun n => by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)) (y_seq_summable d)

private lemma E_fn_norm_le_E_real (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖E_fn d z‖ ≤ E_real d ‖z‖ := by
  dsimp [E_fn, E_real]
  calc ‖∑' n : ℕ, (e_seq d n : ℂ) * z ^ n‖
      ≤ ∑' n : ℕ, ‖(e_seq d n : ℂ) * z ^ n‖ := norm_tsum_le_tsum_norm (e_summable_complex d hz).norm
    _ = ∑' n : ℕ, e_seq d n * ‖z‖ ^ n := by
        congr 1; ext n
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (e_nonneg d n)]

private lemma L_fn_le_rpow {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ico (0 : ℝ) 1, L_fn r ≤ C * (1 - r) ^ (-p) := by
  refine ⟨1 + 1 / p, by positivity, fun r hr => ?_⟩
  have h1r_pos : 0 < 1 - r := by linarith [hr.2]
  have h1r_le : 1 - r ≤ 1 := by linarith [hr.1]
  let u : ℝ := 1 / (1 - r)
  have hu_ge : 1 ≤ u := (one_le_div h1r_pos).mpr h1r_le
  have hup_pos : 0 < u ^ p := Real.rpow_pos_of_pos (by positivity) p
  have hu_rpow : 1 ≤ u ^ p := Real.one_le_rpow hu_ge hp.le
  have hlog_le : Real.log u ≤ u ^ p / p := by
    have h1 := Real.log_le_sub_one_of_pos hup_pos
    rw [Real.log_rpow (by positivity)] at h1
    rw [le_div_iff₀ hp]; linarith
  have hpow_eq : u ^ p = (1 - r) ^ (-p) := by
    dsimp [u]
    rw [one_div, Real.inv_rpow h1r_pos.le, Real.rpow_neg h1r_pos.le]
  dsimp [L_fn]
  calc 1 + Real.log (1 / (1 - r))
      ≤ u ^ p + u ^ p / p := by linarith [hlog_le]
    _ = (1 + 1 / p) * u ^ p := by ring
    _ = (1 + 1 / p) * (1 - r) ^ (-p) := by rw [hpow_eq]

private lemma Y_fn_deriv_bound (d : RecData) :
    ∃ C_1 : ℝ, 0 < C_1 ∧ ∀ z : ℂ, ‖z‖ < 1 → ‖deriv (Y_fn d) z‖ ≤ C_1 * L_fn ‖z‖ ^ 2 := by
  obtain ⟨M_Y, hM_pos, hM⟩ := Y_cl_bdd d
  obtain ⟨C_E, hCE_pos, hCE⟩ := E_real_le_const_L_div d
  let C_1 : ℝ := a_seq d 0 + M_Y * C_E
  have hC1_pos : 0 < C_1 := by linarith [a_pos d 0, mul_pos hM_pos hCE_pos]
  refine ⟨C_1, hC1_pos, fun z hz => ?_⟩
  have hL_ge : 1 ≤ L_fn ‖z‖ := L_fn_ge_one (norm_nonneg z) hz
  by_cases hz0 : z = 0
  · subst hz0
    have hd0 : deriv (Y_fn d) 0 = -(a_seq d 0 : ℂ) := by
      have h0 : A_fn d 0 = (a_seq d 0 : ℂ) := by
        dsimp [A_fn]
        rw [tsum_eq_single 0]
        · simp
        · intro n hn; simp [zero_pow hn]
      rw [Y_fn_deriv_eq d (by norm_num : ‖(0 : ℂ)‖ < 1), h0, Y_fn_zero]; ring
    rw [hd0, norm_neg, Complex.norm_real, Real.norm_of_nonneg (a_pos d 0).le, norm_zero]
    have hL2 : 1 ≤ L_fn 0 ^ 2 := one_le_pow₀ (L_fn_ge_one le_rfl zero_lt_one)
    calc a_seq d 0 ≤ C_1 := by dsimp [C_1]; linarith [mul_pos hM_pos hCE_pos]
      _ ≤ C_1 * L_fn 0 ^ 2 := le_mul_of_one_le_right hC1_pos.le hL2
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let F : ℝ → ℂ := fun t => deriv (Y_fn d) ((t : ℂ) * z)
    let F' : ℝ → ℂ := fun t => z * (E_fn d ((t : ℂ) * z) * Y_fn d ((t : ℂ) * z))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (F' t) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have htz_lt : ‖(t : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
          _ < 1 := by linarith
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt).mul_const z
      have hd := (Y_fn_deriv_hasDerivAt d htz_lt).comp t hlin
      refine hd.congr_deriv ?_
      dsimp [F']; ring
    have hcont : ContinuousOn F' (Icc 0 1) := by
      intro t ht
      have htz_lt : ‖(t : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
          _ < 1 := by linarith
      have hE_diff : DifferentiableAt ℂ (E_fn d) ((t : ℂ) * z) := by
        have hc : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ => ‖(e_seq d n : ℂ)‖ * r ^ n) := by
          intro r hr; simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (e_nonneg d _)] using
            e_summable_real d hr.1.le hr.2
        exact (power_series_hasDerivAt_complex hc htz_lt).differentiableAt
      have hY_diff : DifferentiableAt ℂ (Y_fn d) ((t : ℂ) * z) :=
        (Y_fn_hasDerivAt d htz_lt).differentiableAt
      have hlin_c : ContinuousAt (fun s : ℝ => (s : ℂ) * z) t :=
        (Complex.continuous_ofReal.mul_const z).continuousAt
      exact (ContinuousAt.mul continuousAt_const
        ((ContinuousAt.comp (g := E_fn d) (f := fun s : ℝ => (s : ℂ) * z)
            hE_diff.continuousAt hlin_c).mul
          (ContinuousAt.comp (g := Y_fn d) (f := fun s : ℝ => (s : ℂ) * z)
            hY_diff.continuousAt hlin_c))).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc zero_le_one)
    have hF0 : F 0 = -(a_seq d 0 : ℂ) := by
      have h0 : A_fn d 0 = (a_seq d 0 : ℂ) := by
        dsimp [A_fn]
        rw [tsum_eq_single 0]
        · simp
        · intro n hn; simp [zero_pow hn]
      dsimp [F]
      rw [show (0 : ℂ) * z = 0 by simp]
      rw [Y_fn_deriv_eq d (by norm_num : ‖(0 : ℂ)‖ < 1), h0, Y_fn_zero]; ring
    have hF1 : F 1 = deriv (Y_fn d) z := by dsimp [F]; simp
    have hdiff_eq : deriv (Y_fn d) z = -(a_seq d 0 : ℂ) + ∫ t in (0 : ℝ)..1, F' t := by
      rw [← hF1, ← hF0]; linear_combination -hftc
    have hint_norm : ‖∫ t in (0 : ℝ)..1, F' t‖ ≤
        ∫ t in (0 : ℝ)..1, M_Y * C_E * L_fn ‖z‖ * (‖z‖ / (1 - t * ‖z‖)) := by
      have hcont_rhs : ContinuousOn (fun t : ℝ => M_Y * C_E * L_fn ‖z‖ * (‖z‖ / (1 - t * ‖z‖))) (Icc 0 1) :=
        continuousOn_const.mul (continuousOn_const.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
          fun t ht => by dsimp; nlinarith [ht.1, ht.2, hz])
      have hle_pt : ∀ t ∈ Ioc (0 : ℝ) 1, ‖F' t‖ ≤ M_Y * C_E * L_fn ‖z‖ * (‖z‖ / (1 - t * ‖z‖)) := by
        intro t ht
        have htz_nn : 0 ≤ t * ‖z‖ := mul_nonneg ht.1.le (norm_nonneg z)
        have htz_lt : t * ‖z‖ < 1 := by
          calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
            _ < 1 := by linarith
        have htz_norm : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        have hE_le : ‖E_fn d ((t : ℂ) * z)‖ ≤ C_E * L_fn (t * ‖z‖) / (1 - t * ‖z‖) := by
          calc ‖E_fn d ((t : ℂ) * z)‖ ≤ E_real d ‖(t : ℂ) * z‖ := E_fn_norm_le_E_real d (by rw [htz_norm]; exact htz_lt)
            _ = E_real d (t * ‖z‖) := by rw [htz_norm]
            _ ≤ C_E * L_fn (t * ‖z‖) / (1 - t * ‖z‖) := hCE (t * ‖z‖) ⟨htz_nn, htz_lt⟩
        have hY_le : ‖Y_fn d ((t : ℂ) * z)‖ ≤ M_Y := by
          rw [← Y_cl_eq_Y_fn d (by rw [htz_norm]; exact htz_lt)]
          exact hM _ (mem_closedBall_zero_iff.mpr (by rw [htz_norm]; exact htz_lt.le))
        have hL_le : L_fn (t * ‖z‖) ≤ L_fn ‖z‖ := L_fn_mono hz (mul_le_of_le_one_left (norm_nonneg z) ht.2)
        have hL_nn : 0 ≤ L_fn (t * ‖z‖) := by linarith [L_fn_ge_one htz_nn htz_lt]
        have h1tz_pos : 0 < 1 - t * ‖z‖ := by linarith
        dsimp [F']
        rw [norm_mul, norm_mul]
        calc ‖z‖ * (‖E_fn d ((t : ℂ) * z)‖ * ‖Y_fn d ((t : ℂ) * z)‖)
            ≤ ‖z‖ * ((C_E * L_fn (t * ‖z‖) / (1 - t * ‖z‖)) * M_Y) := by gcongr
          _ ≤ ‖z‖ * ((C_E * L_fn ‖z‖ / (1 - t * ‖z‖)) * M_Y) := by gcongr
          _ = M_Y * C_E * L_fn ‖z‖ * (‖z‖ / (1 - t * ‖z‖)) := by ring
      exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall hle_pt)
        (hcont_rhs.intervalIntegrable_of_Icc zero_le_one)
    have hint_log : ∫ t in (0 : ℝ)..1, ‖z‖ / (1 - t * ‖z‖) = Real.log (1 / (1 - ‖z‖)) := by
      let G : ℝ → ℝ := fun t => -Real.log (1 - t * ‖z‖)
      have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (‖z‖ / (1 - t * ‖z‖)) t := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have h1tz : 1 - t * ‖z‖ ≠ 0 := by nlinarith [ht.1, ht.2, hz]
        have hlin : HasDerivAt (fun x : ℝ => 1 - x * ‖z‖) (-‖z‖) t := by
          simpa using ((hasDerivAt_id t).mul_const ‖z‖).const_sub 1
        have hlog := (Real.hasDerivAt_log h1tz).comp t hlin
        refine hlog.neg.congr_deriv ?_
        ring
      have hG_cont : ContinuousOn (fun t : ℝ => ‖z‖ / (1 - t * ‖z‖)) (Icc 0 1) :=
        continuousOn_const.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
          fun t ht => by dsimp; nlinarith [ht.1, ht.2, hz]
      have hG_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hG_cont.intervalIntegrable_of_Icc zero_le_one)
      have hG0 : G 0 = 0 := by simp [G]
      have hG1 : G 1 = Real.log (1 / (1 - ‖z‖)) := by dsimp [G]; rw [one_mul, one_div, Real.log_inv]
      linarith
    have hint_val : ∫ t in (0 : ℝ)..1, M_Y * C_E * L_fn ‖z‖ * (‖z‖ / (1 - t * ‖z‖)) =
        M_Y * C_E * L_fn ‖z‖ * Real.log (1 / (1 - ‖z‖)) := by
      rw [intervalIntegral.integral_const_mul, hint_log]
    have hlog_le : Real.log (1 / (1 - ‖z‖)) ≤ L_fn ‖z‖ := by dsimp [L_fn]; linarith
    have hL2 : 1 ≤ L_fn ‖z‖ ^ 2 := one_le_pow₀ hL_ge
    calc ‖deriv (Y_fn d) z‖
        ≤ ‖-(a_seq d 0 : ℂ)‖ + ‖∫ t in (0 : ℝ)..1, F' t‖ := by rw [hdiff_eq]; exact norm_add_le _ _
      _ ≤ a_seq d 0 + M_Y * C_E * L_fn ‖z‖ * Real.log (1 / (1 - ‖z‖)) := by
          rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (a_pos d 0).le]
          linarith [hint_norm, hint_val]
      _ ≤ a_seq d 0 * L_fn ‖z‖ ^ 2 + M_Y * C_E * L_fn ‖z‖ * L_fn ‖z‖ := by
          gcongr
          exact le_mul_of_one_le_right (a_pos d 0).le hL2
      _ = C_1 * L_fn ‖z‖ ^ 2 := by dsimp [C_1]; ring

private lemma Y_cl_holder_half (d : RecData) :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ z₁ ∈ closedBall (0 : ℂ) 1, ∀ z₂ ∈ closedBall (0 : ℂ) 1,
      ‖Y_cl d z₁ - Y_cl d z₂‖ ≤ C_H * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨M_Y, hM_pos, hM⟩ := Y_cl_bdd d
  obtain ⟨C_1, hC1_pos, hC1⟩ := Y_fn_deriv_bound d
  obtain ⟨C_L, hCL_pos, hCL⟩ := L_fn_le_rpow (by norm_num : (0 : ℝ) < 1 / 4)
  let C_d : ℝ := C_1 * C_L ^ 2
  have hCd_pos : 0 < C_d := by positivity
  have hderiv_rpow : ∀ w : ℂ, ‖w‖ < 1 → ‖deriv (Y_fn d) w‖ ≤ C_d * (1 - ‖w‖) ^ (-(1 / 2 : ℝ)) := by
    intro w hw
    have hLw := hCL ‖w‖ ⟨norm_nonneg w, hw⟩
    have hL_nn : 0 ≤ L_fn ‖w‖ := by linarith [L_fn_ge_one (norm_nonneg w) hw]
    have h1w : 0 < 1 - ‖w‖ := by linarith
    have hsq : ((1 - ‖w‖) ^ (-(1 / 4 : ℝ))) ^ 2 = (1 - ‖w‖) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1w.le]; norm_num
    calc ‖deriv (Y_fn d) w‖ ≤ C_1 * L_fn ‖w‖ ^ 2 := hC1 w hw
      _ ≤ C_1 * (C_L * (1 - ‖w‖) ^ (-(1 / 4 : ℝ))) ^ 2 := by gcongr
      _ = C_d * ((1 - ‖w‖) ^ (-(1 / 4 : ℝ))) ^ 2 := by dsimp [C_d]; ring
      _ = C_d * (1 - ‖w‖) ^ (-(1 / 2 : ℝ)) := by rw [hsq]
  have hrad : ∀ (z : ℂ) (hz : ‖z‖ < 1) (δ : ℝ), 0 < δ → δ < 1 / 2 →
      ‖Y_fn d z - Y_fn d (((1 - δ : ℝ) : ℂ) * z)‖ ≤ 2 * C_d * δ ^ (1 / 2 : ℝ) := by
    intro z hz δ hδ0 hδ1
    let F : ℝ → ℂ := fun t => Y_fn d ((t : ℂ) * z)
    let F' : ℝ → ℂ := fun t => z * deriv (Y_fn d) ((t : ℂ) * z)
    have hderiv : ∀ t ∈ Set.uIcc (1 - δ) 1, HasDerivAt F (F' t) t := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      have htz_lt : ‖(t : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
        calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
          _ < 1 := by linarith
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt).mul_const z
      have hd := (Y_fn_hasDerivAt d htz_lt).comp t hlin
      refine hd.congr_deriv ?_
      dsimp [F']
      rw [Y_fn_deriv_eq d htz_lt]
      ring
    have hcont : ContinuousOn F' (Icc (1 - δ) 1) := by
      intro t ht
      have htz_lt : ‖(t : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
        calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
          _ < 1 := by linarith
      have hlin_c : ContinuousAt (fun s : ℝ => (s : ℂ) * z) t :=
        (Complex.continuous_ofReal.mul_const z).continuousAt
      have hdy : ContinuousAt (fun s : ℝ => deriv (Y_fn d) ((s : ℂ) * z)) t :=
        ContinuousAt.comp (g := deriv (Y_fn d)) (f := fun s : ℝ => (s : ℂ) * z)
          (Y_fn_deriv_hasDerivAt d htz_lt).continuousAt hlin_c
      exact (ContinuousAt.mul continuousAt_const hdy).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc (by linarith))
    have hF1 : F 1 = Y_fn d z := by dsimp [F]; simp
    have hF0 : F (1 - δ) = Y_fn d (((1 - δ : ℝ) : ℂ) * z) := rfl
    rw [← hF1, ← hF0, ← hftc]
    -- Bound F' on [1 - δ, 1 - η] for 0 < η < δ, then take η → 0+
    have hη_bound : ∀ η ∈ Ioo (0 : ℝ) δ,
        ‖∫ t in (1 - δ)..(1 - η), F' t‖ ≤ 2 * C_d * δ ^ (1 / 2 : ℝ) := by
      intro η hη
      have hle_pt : ∀ t ∈ Ioc (1 - δ) (1 - η), ‖F' t‖ ≤ C_d * (1 - t) ^ (-(1 / 2 : ℝ)) := by
        intro t ht
        have ht_nn : 0 ≤ t := by linarith [ht.1, hδ1]
        have htz_lt : ‖(t : ℂ) * z‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn]
          calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith [ht.2, hη.1]) (norm_nonneg z)
            _ < 1 := by linarith
        have htz_le : ‖(t : ℂ) * z‖ ≤ t := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn]
          exact mul_le_of_le_one_right ht_nn hz.le
        have h1t_pos : 0 < 1 - t := by linarith [ht.2, hη.1]
        have hpow_le : (1 - ‖(t : ℂ) * z‖) ^ (-(1 / 2 : ℝ)) ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_neg h1t_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos h1t_pos _) (Real.rpow_le_rpow h1t_pos.le (by linarith) (by norm_num))
        dsimp [F']
        rw [norm_mul]
        calc ‖z‖ * ‖deriv (Y_fn d) ((t : ℂ) * z)‖
            ≤ 1 * (C_d * (1 - ‖(t : ℂ) * z‖) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul hz.le (hderiv_rpow _ htz_lt) (norm_nonneg _) zero_le_one
          _ ≤ C_d * (1 - t) ^ (-(1 / 2 : ℝ)) := by rw [one_mul]; gcongr
      have hcont_rhs : ContinuousOn (fun t : ℝ => C_d * (1 - t) ^ (-(1 / 2 : ℝ))) (Icc (1 - δ) (1 - η)) := by
        intro t ht
        have h1t : 0 < 1 - t := by linarith [ht.2, hη.1]
        exact (continuousAt_const.mul ((Continuous.sub continuous_const continuous_id).continuousAt.rpow
          continuousAt_const (Or.inl h1t.ne'))).continuousWithinAt
      have hnorm_int : ‖∫ t in (1 - δ)..(1 - η), F' t‖ ≤
          ∫ t in (1 - δ)..(1 - η), C_d * (1 - t) ^ (-(1 / 2 : ℝ)) := by
        apply intervalIntegral.norm_integral_le_of_norm_le (by linarith [hη.2])
        · exact Eventually.of_forall hle_pt
        · exact hcont_rhs.intervalIntegrable_of_Icc (by linarith [hη.2])
      have hint_rpow : ∫ t in (1 - δ)..(1 - η), (1 - t) ^ (-(1 / 2 : ℝ)) =
          2 * (δ ^ (1 / 2 : ℝ) - η ^ (1 / 2 : ℝ)) := by
        let G : ℝ → ℝ := fun t => -2 * (1 - t) ^ (1 / 2 : ℝ)
        have hG_deriv : ∀ t ∈ Set.uIcc (1 - δ) (1 - η), HasDerivAt G ((1 - t) ^ (-(1 / 2 : ℝ))) t := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith [hη.2])] at ht
          have h1t : 0 < 1 - t := by linarith [ht.2, hη.1]
          have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
          have hrp := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (x := 1 - t) (Or.inl h1t.ne')).comp t hlin
          have hmul := hrp.const_mul (-2 : ℝ)
          refine hmul.congr_deriv ?_
          have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
          rw [hexp]
          ring
        have hG_cont : ContinuousOn (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) (Icc (1 - δ) (1 - η)) := by
          intro t ht
          have h1t : 0 < 1 - t := by linarith [ht.2, hη.1]
          exact ((Continuous.sub continuous_const continuous_id).continuousAt.rpow
            continuousAt_const (Or.inl h1t.ne')).continuousWithinAt
        have hG_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hG_cont.intervalIntegrable_of_Icc (by linarith [hη.2]))
        dsimp [G] at hG_ftc
        have h1 : 1 - (1 - η) = η := by ring
        have h2 : 1 - (1 - δ) = δ := by ring
        rw [h1, h2] at hG_ftc
        linarith
      calc ‖∫ t in (1 - δ)..(1 - η), F' t‖
          ≤ ∫ t in (1 - δ)..(1 - η), C_d * (1 - t) ^ (-(1 / 2 : ℝ)) := hnorm_int
        _ = C_d * (2 * (δ ^ (1 / 2 : ℝ) - η ^ (1 / 2 : ℝ))) := by
            rw [intervalIntegral.integral_const_mul, hint_rpow]
        _ ≤ 2 * C_d * δ ^ (1 / 2 : ℝ) := by
            have : 0 ≤ η ^ (1 / 2 : ℝ) := Real.rpow_nonneg hη.1.le _
            nlinarith
    have hlim_int : Tendsto (fun η : ℝ => ‖∫ t in (1 - δ)..(1 - η), F' t‖) (𝓝[>] 0)
        (𝓝 ‖∫ t in (1 - δ)..1, F' t‖) := by
      have hintOn : IntegrableOn F' (Set.uIcc (1 - δ) 1) volume := by
        rw [Set.uIcc_of_le (by linarith)]
        exact hcont.integrableOn_Icc
      have hint_prim := intervalIntegral.continuousOn_primitive_interval (a := 1 - δ) (b := 1) hintOn
      rw [Set.uIcc_of_le (by linarith)] at hint_prim
      have hcomp : Tendsto (fun η : ℝ => ∫ t in (1 - δ)..(1 - η), F' t) (𝓝[>] 0)
          (𝓝 (∫ t in (1 - δ)..1, F' t)) := by
        have h1 : Tendsto (fun η : ℝ => 1 - η) (𝓝[>] (0 : ℝ)) (𝓝[Icc (1 - δ) 1] 1) := by
          rw [tendsto_nhdsWithin_iff]
          have h10 : Tendsto (fun η : ℝ => 1 - η) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
            simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left nhdsWithin_le_nhds
          refine ⟨h10, ?_⟩
          have hf1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < δ :=
            eventually_nhdsWithin_iff.mpr (eventually_of_mem (Iio_mem_nhds hδ0) fun η hη _ => hη)
          have hf2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (0 : ℝ) < η := self_mem_nhdsWithin
          filter_upwards [hf1, hf2] with η hη_lt hη_pos
          exact ⟨by linarith, by linarith⟩
        exact (hint_prim 1 ⟨by linarith, le_rfl⟩).tendsto.comp h1
      exact hcomp.norm
    have hf_lt : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < δ :=
      eventually_nhdsWithin_iff.mpr (eventually_of_mem (Iio_mem_nhds hδ0) fun η hη _ => hη)
    have hf_pos : ∀ᶠ η in 𝓝[>] (0 : ℝ), (0 : ℝ) < η := self_mem_nhdsWithin
    have hfreq : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) δ := hf_pos.and hf_lt
    exact le_of_tendsto hlim_int (hfreq.mono fun η hη => hη_bound η hη)
  have hball_small : ∀ z₁ ∈ ball (0 : ℂ) 1, ∀ z₂ ∈ ball (0 : ℂ) 1, ‖z₁ - z₂‖ < 1 / 2 →
      ‖Y_fn d z₁ - Y_fn d z₂‖ ≤ 5 * C_d * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) := by
    intro z₁ hz₁ z₂ hz₂ hδ_lt
    rw [mem_ball_zero_iff] at hz₁ hz₂
    by_cases heq : z₁ = z₂
    · subst heq
      simp only [sub_self, norm_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero, le_refl]
    · let δ : ℝ := ‖z₁ - z₂‖
      have hδ0 : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      have hr1 := hrad z₁ hz₁ δ hδ0 hδ_lt
      have hr2 := hrad z₂ hz₂ δ hδ0 hδ_lt
      -- Chord from (1-δ)*z₁ to (1-δ)*z₂
      let w₁ : ℂ := ((1 - δ : ℝ) : ℂ) * z₁
      let w₂ : ℂ := ((1 - δ : ℝ) : ℂ) * z₂
      let G : ℝ → ℂ := fun t => Y_fn d (w₁ + (t : ℂ) * (w₂ - w₁))
      let G' : ℝ → ℂ := fun t => (w₂ - w₁) * deriv (Y_fn d) (w₁ + (t : ℂ) * (w₂ - w₁))
      have hw_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖w₁ + (t : ℂ) * (w₂ - w₁)‖ ≤ 1 - δ := by
        intro t ht
        have heq_w : w₁ + (t : ℂ) * (w₂ - w₁) = ((1 - δ : ℝ) : ℂ) * (((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂) := by
          dsimp [w₁, w₂]; push_cast; ring
        rw [heq_w, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have hconv : ‖((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂‖ ≤ 1 := by
          calc ‖((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂‖
              ≤ ‖((1 - t : ℝ) : ℂ) * z₁‖ + ‖(t : ℂ) * z₂‖ := norm_add_le _ _
            _ = (1 - t) * ‖z₁‖ + t * ‖z₂‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
            _ ≤ (1 - t) * 1 + t * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left hz₁.le (by linarith [ht.2]))
                  (mul_le_mul_of_nonneg_left hz₂.le ht.1)
            _ = 1 := by ring
        exact mul_le_of_le_one_right (by linarith) hconv
      have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (G' t) t := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hwn : ‖w₁ + (t : ℂ) * (w₂ - w₁)‖ < 1 := (hw_norm t ht).trans_lt (by linarith)
        have hlin : HasDerivAt (fun s : ℝ => w₁ + (s : ℂ) * (w₂ - w₁)) (w₂ - w₁) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const (w₂ - w₁)).const_add w₁
        have hd := (Y_fn_hasDerivAt d hwn).comp t hlin
        refine hd.congr_deriv ?_
        dsimp [G']
        rw [Y_fn_deriv_eq d hwn]
        ring
      have hG_cont : ContinuousOn G' (Icc 0 1) := by
        intro t ht
        have hwn : ‖w₁ + (t : ℂ) * (w₂ - w₁)‖ < 1 := (hw_norm t ht).trans_lt (by linarith)
        have hlin_c : ContinuousAt (fun s : ℝ => w₁ + (s : ℂ) * (w₂ - w₁)) t :=
          ((Complex.continuous_ofReal.mul_const (w₂ - w₁)).const_add w₁).continuousAt
        exact (ContinuousAt.mul continuousAt_const
          (ContinuousAt.comp (g := deriv (Y_fn d)) (f := fun s : ℝ => w₁ + (s : ℂ) * (w₂ - w₁))
            (Y_fn_deriv_hasDerivAt d hwn).continuousAt hlin_c)).continuousWithinAt
      have hG_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hG_cont.intervalIntegrable_of_Icc zero_le_one)
      have hG0 : G 0 = Y_fn d w₁ := by dsimp [G]; simp
      have hG1 : G 1 = Y_fn d w₂ := by dsimp [G]; simp
      have hw_diff : ‖w₂ - w₁‖ ≤ δ := by
        have heq_d : w₂ - w₁ = ((1 - δ : ℝ) : ℂ) * (z₂ - z₁) := by dsimp [w₁, w₂]; ring
        rw [heq_d, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_sub_rev]
        exact mul_le_of_le_one_left hδ0.le (by linarith)
      have hchord_bound : ‖Y_fn d w₁ - Y_fn d w₂‖ ≤ C_d * δ ^ (1 / 2 : ℝ) := by
        rw [← hG0, ← hG1, norm_sub_rev, ← hG_ftc]
        have hle_pt : ∀ t ∈ Ioc (0 : ℝ) 1, ‖G' t‖ ≤ C_d * δ ^ (1 / 2 : ℝ) := by
          intro t ht
          have hwn_le := hw_norm t ⟨ht.1.le, ht.2⟩
          have hwn : ‖w₁ + (t : ℂ) * (w₂ - w₁)‖ < 1 := hwn_le.trans_lt (by linarith)
          have hpow_le : (1 - ‖w₁ + (t : ℂ) * (w₂ - w₁)‖) ^ (-(1 / 2 : ℝ)) ≤ δ ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg hδ0.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hδ0 _) (Real.rpow_le_rpow hδ0.le (by linarith) (by norm_num))
          dsimp [G']
          rw [norm_mul]
          calc ‖w₂ - w₁‖ * ‖deriv (Y_fn d) (w₁ + (t : ℂ) * (w₂ - w₁))‖
              ≤ δ * (C_d * (1 - ‖w₁ + (t : ℂ) * (w₂ - w₁)‖) ^ (-(1 / 2 : ℝ))) :=
                mul_le_mul hw_diff (hderiv_rpow _ hwn) (norm_nonneg _) hδ0.le
            _ ≤ δ * (C_d * δ ^ (-(1 / 2 : ℝ))) := by gcongr
            _ = C_d * (δ * δ ^ (-(1 / 2 : ℝ))) := by ring
            _ = C_d * δ ^ (1 / 2 : ℝ) := by
                congr 1
                nth_rw 1 [← Real.rpow_one δ]
                rw [← Real.rpow_add hδ0]; norm_num
        have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := C_d * δ ^ (1 / 2 : ℝ)) fun t ht => by
            rw [Set.uIoc_of_le zero_le_one] at ht; exact hle_pt t ht
        simpa using hnorm_int
      calc ‖Y_fn d z₁ - Y_fn d z₂‖
          ≤ ‖Y_fn d z₁ - Y_fn d w₁‖ + ‖Y_fn d w₁ - Y_fn d w₂‖ + ‖Y_fn d w₂ - Y_fn d z₂‖ := by
            have heq : Y_fn d z₁ - Y_fn d z₂ =
                (Y_fn d z₁ - Y_fn d w₁) + (Y_fn d w₁ - Y_fn d w₂) + (Y_fn d w₂ - Y_fn d z₂) := by ring
            rw [heq]
            exact (norm_add_le _ _).trans (add_le_add
              (norm_add_le (Y_fn d z₁ - Y_fn d w₁) (Y_fn d w₁ - Y_fn d w₂))
              le_rfl)
        _ ≤ 2 * C_d * δ ^ (1 / 2 : ℝ) + C_d * δ ^ (1 / 2 : ℝ) + 2 * C_d * δ ^ (1 / 2 : ℝ) := by
            gcongr; rw [norm_sub_rev]; exact hr2
        _ = 5 * C_d * δ ^ (1 / 2 : ℝ) := by ring
  let C_H : ℝ := max (5 * C_d) (2 * M_Y * 2)
  refine ⟨C_H, by positivity, fun z₁ hz₁ z₂ hz₂ => ?_⟩
  rw [mem_closedBall_zero_iff] at hz₁ hz₂
  by_cases hδ : ‖z₁ - z₂‖ < 1 / 2
  · have htend_pt : ∀ z ∈ closedBall (0 : ℂ) 1,
        Tendsto (fun s : ℝ => Y_cl d ((s : ℂ) * z)) (𝓝[<] 1) (𝓝 (Y_cl d z)) := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      have h1 : Tendsto (fun s : ℝ => (s : ℂ) * z) (𝓝[<] (1 : ℝ)) (𝓝[closedBall (0 : ℂ) 1] z) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using ((Complex.continuous_ofReal.mul_const z).tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
        have h1pos : ∀ᶠ s in 𝓝[<] (1 : ℝ), (0 : ℝ) < s :=
          eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
            fun s hs _ => hs)
        have h1lt : ∀ᶠ s in 𝓝[<] (1 : ℝ), s < 1 := self_mem_nhdsWithin
        filter_upwards [h1pos, h1lt] with s hs0 hs1
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        exact mul_le_one₀ hs1.le (norm_nonneg _) hz
      exact (Y_cl_continuousOn d z (mem_closedBall_zero_iff.mpr hz)).tendsto.comp h1
    have hlim_lhs : Tendsto (fun s : ℝ => ‖Y_cl d ((s : ℂ) * z₁) - Y_cl d ((s : ℂ) * z₂)‖)
        (𝓝[<] (1 : ℝ)) (𝓝 ‖Y_cl d z₁ - Y_cl d z₂‖) :=
      ((htend_pt z₁ (mem_closedBall_zero_iff.mpr hz₁)).sub
        (htend_pt z₂ (mem_closedBall_zero_iff.mpr hz₂))).norm
    have hfreq : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ),
        ‖Y_cl d ((s : ℂ) * z₁) - Y_cl d ((s : ℂ) * z₂)‖ ≤ 5 * C_d * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) := by
      have h1pos : ∀ᶠ s in 𝓝[<] (1 : ℝ), (0 : ℝ) < s :=
        eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
          fun s hs _ => hs)
      have h1lt : ∀ᶠ s in 𝓝[<] (1 : ℝ), s < 1 := self_mem_nhdsWithin
      filter_upwards [h1pos, h1lt] with s hs0 hs1
      have hs1_ball : (s : ℂ) * z₁ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        calc s * ‖z₁‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hz₁ hs0.le
          _ < 1 := by linarith [hs1]
      have hs2_ball : (s : ℂ) * z₂ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        calc s * ‖z₂‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hz₂ hs0.le
          _ < 1 := by linarith [hs1]
      have hdiff_le : ‖(s : ℂ) * z₁ - (s : ℂ) * z₂‖ ≤ ‖z₁ - z₂‖ := by
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        exact mul_le_of_le_one_left (norm_nonneg _) hs1.le
      rw [Y_cl_eq_Y_fn d (mem_ball_zero_iff.mp hs1_ball), Y_cl_eq_Y_fn d (mem_ball_zero_iff.mp hs2_ball)]
      calc ‖Y_fn d ((s : ℂ) * z₁) - Y_fn d ((s : ℂ) * z₂)‖
          ≤ 5 * C_d * ‖(s : ℂ) * z₁ - (s : ℂ) * z₂‖ ^ (1 / 2 : ℝ) :=
            hball_small _ hs1_ball _ hs2_ball (hdiff_le.trans_lt hδ)
        _ ≤ 5 * C_d * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) := by gcongr
    exact (le_of_tendsto hlim_lhs hfreq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · push Not at hδ
    have hsq2 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≥ 1 / 2 := by
      have : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) := by norm_num
      have h1 : 1 / 2 ≤ ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [← Real.sqrt_eq_rpow]
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      exact h1
    have hrpow : 1 / 2 ≤ ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) :=
      hsq2.trans (Real.rpow_le_rpow (by norm_num) hδ (by norm_num))
    calc ‖Y_cl d z₁ - Y_cl d z₂‖
        ≤ ‖Y_cl d z₁‖ + ‖Y_cl d z₂‖ := norm_sub_le _ _
      _ ≤ M_Y + M_Y := add_le_add (hM z₁ (mem_closedBall_zero_iff.mpr hz₁))
          (hM z₂ (mem_closedBall_zero_iff.mpr hz₂))
      _ = 2 * M_Y := by ring
      _ ≤ 2 * M_Y * (2 * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ)) := by
          have : 1 ≤ 2 * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) := by linarith
          exact le_mul_of_one_le_right (by positivity) this
      _ = (2 * M_Y * 2) * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) := by ring
      _ ≤ C_H * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) := by gcongr; exact le_max_right _ _

private lemma integral_one_sub_rpow {a b p : ℝ} (hab : a ≤ b) (hb : b < 1) (hp : p ≠ -1) :
    ∫ t in a..b, (1 - t) ^ p = ((1 - a) ^ (p + 1) - (1 - b) ^ (p + 1)) / (p + 1) := by
  let G : ℝ → ℝ := fun t => -((1 - t) ^ (p + 1)) / (p + 1)
  have hp1 : p + 1 ≠ 0 := by intro h; apply hp; linarith
  have hG_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt G ((1 - t) ^ p) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have h1t : 0 < 1 - t := by linarith [ht.2, hb]
    have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
    have hrp := (Real.hasDerivAt_rpow_const (p := p + 1) (x := 1 - t) (Or.inl h1t.ne')).comp t hlin
    refine (hrp.neg.div_const (p + 1)).congr_deriv ?_
    have hexp : p + 1 - 1 = p := by ring
    rw [hexp]
    field_simp [hp1]
  have hG_cont : ContinuousOn (fun t : ℝ => (1 - t) ^ p) (Icc a b) := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2, hb]
    exact ((Continuous.sub continuous_const continuous_id).continuousAt.rpow
      continuousAt_const (Or.inl h1t.ne')).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hG_cont.intervalIntegrable_of_Icc hab)
  rw [hftc]
  dsimp [G]
  ring

private lemma Y_fn_deriv2_seg_continuousOn (d : RecData) (w v : ℂ) {a b : ℝ}
    (hseg : ∀ t ∈ Icc a b, ‖w + (t : ℂ) * v‖ < 1) :
    ContinuousOn (fun t : ℝ => v * (E_fn d (w + (t : ℂ) * v) * Y_fn d (w + (t : ℂ) * v))) (Icc a b) := by
  intro t ht
  have htn := hseg t ht
  have hE_diff : DifferentiableAt ℂ (E_fn d) (w + (t : ℂ) * v) := by
    have hc : ∀ r ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ => ‖(e_seq d n : ℂ)‖ * r ^ n) := by
      intro r hr; simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (e_nonneg d _)] using
        e_summable_real d hr.1.le hr.2
    exact (power_series_hasDerivAt_complex hc htn).differentiableAt
  have hY_diff : DifferentiableAt ℂ (Y_fn d) (w + (t : ℂ) * v) :=
    (Y_fn_hasDerivAt d htn).differentiableAt
  have hlin_c : ContinuousAt (fun s : ℝ => w + (s : ℂ) * v) t :=
    ((Complex.continuous_ofReal.mul_const v).const_add w).continuousAt
  exact (ContinuousAt.mul continuousAt_const
    ((ContinuousAt.comp (g := E_fn d) (f := fun s : ℝ => w + (s : ℂ) * v)
        hE_diff.continuousAt hlin_c).mul
      (ContinuousAt.comp (g := Y_fn d) (f := fun s : ℝ => w + (s : ℂ) * v)
        hY_diff.continuousAt hlin_c))).continuousWithinAt

private lemma Y_fn_deriv_seg_continuousOn (d : RecData) (w v : ℂ) {a b : ℝ}
    (hseg : ∀ t ∈ Icc a b, ‖w + (t : ℂ) * v‖ < 1) :
    ContinuousOn (fun t : ℝ => v * deriv (Y_fn d) (w + (t : ℂ) * v)) (Icc a b) := by
  intro t ht
  have htn := hseg t ht
  have hlin_c : ContinuousAt (fun s : ℝ => w + (s : ℂ) * v) t :=
    ((Complex.continuous_ofReal.mul_const v).const_add w).continuousAt
  have hdy : ContinuousAt (fun s : ℝ => deriv (Y_fn d) (w + (s : ℂ) * v)) t :=
    ContinuousAt.comp (g := deriv (Y_fn d)) (f := fun s : ℝ => w + (s : ℂ) * v)
      (Y_fn_deriv_hasDerivAt d htn).continuousAt hlin_c
  exact (ContinuousAt.mul continuousAt_const hdy).continuousWithinAt

private lemma radial_deriv_diff_bound (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hYζ : Y_cl d ζ = 0) :
    ∃ C_E C_L C_H : ℝ, 0 < C_E ∧ 0 < C_L ∧ 0 < C_H ∧
      (∀ w : ℂ, ‖w‖ < 1 → ‖E_fn d w‖ ≤ C_E * C_L * (1 - ‖w‖) ^ (-(5 / 4 : ℝ))) ∧
      (∀ w : ℂ, ‖w‖ < 1 →
        ‖E_fn d w * Y_fn d w‖ ≤ (C_E * C_L * C_H) * (1 - ‖w‖) ^ (-(5 / 4 : ℝ)) * ‖w - ζ‖ ^ (1 / 2 : ℝ)) ∧
      (∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ < 1 →
        ‖deriv (Y_fn d) ((r₂ : ℂ) * ζ) - deriv (Y_fn d) ((r₁ : ℂ) * ζ)‖ ≤
          4 * (C_E * C_L * C_H) * ((1 - r₁) ^ (1 / 4 : ℝ) - (1 - r₂) ^ (1 / 4 : ℝ))) := by
  obtain ⟨C_H, hCH_pos, hCH⟩ := Y_cl_holder_half d
  obtain ⟨C_E, hCE_pos, hCE⟩ := E_real_le_const_L_div d
  obtain ⟨C_L, hCL_pos, hCL⟩ := L_fn_le_rpow (by norm_num : (0 : ℝ) < 1 / 4)
  let C_2 : ℝ := C_E * C_L * C_H
  have hC2_pos : 0 < C_2 := by positivity
  have hE_rpow : ∀ w : ℂ, ‖w‖ < 1 → ‖E_fn d w‖ ≤ C_E * C_L * (1 - ‖w‖) ^ (-(5 / 4 : ℝ)) := by
    intro w hw
    have h1w : 0 < 1 - ‖w‖ := by linarith
    have hEw : ‖E_fn d w‖ ≤ C_E * L_fn ‖w‖ / (1 - ‖w‖) :=
      (E_fn_norm_le_E_real d hw).trans (hCE ‖w‖ ⟨norm_nonneg w, hw⟩)
    have hLw : L_fn ‖w‖ ≤ C_L * (1 - ‖w‖) ^ (-(1 / 4 : ℝ)) := hCL ‖w‖ ⟨norm_nonneg w, hw⟩
    have hexp : (1 - ‖w‖) ^ (-(1 / 4 : ℝ)) / (1 - ‖w‖) = (1 - ‖w‖) ^ (-(5 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add h1w]; norm_num
    calc ‖E_fn d w‖ ≤ C_E * L_fn ‖w‖ / (1 - ‖w‖) := hEw
      _ ≤ C_E * (C_L * (1 - ‖w‖) ^ (-(1 / 4 : ℝ))) / (1 - ‖w‖) := by gcongr
      _ = C_E * C_L * ((1 - ‖w‖) ^ (-(1 / 4 : ℝ)) / (1 - ‖w‖)) := by ring
      _ = C_E * C_L * (1 - ‖w‖) ^ (-(5 / 4 : ℝ)) := by rw [hexp]
  have hYpp_bound : ∀ w : ℂ, ‖w‖ < 1 →
      ‖E_fn d w * Y_fn d w‖ ≤ C_2 * (1 - ‖w‖) ^ (-(5 / 4 : ℝ)) * ‖w - ζ‖ ^ (1 / 2 : ℝ) := by
    intro w hw
    have hYw : ‖Y_fn d w‖ ≤ C_H * ‖w - ζ‖ ^ (1 / 2 : ℝ) := by
      rw [← Y_cl_eq_Y_fn d hw, ← sub_zero (Y_cl d w), ← hYζ]
      exact hCH w (mem_closedBall_zero_iff.mpr hw.le) ζ (mem_closedBall_zero_iff.mpr hζ.le)
    rw [norm_mul]
    calc ‖E_fn d w‖ * ‖Y_fn d w‖
        ≤ (C_E * C_L * (1 - ‖w‖) ^ (-(5 / 4 : ℝ))) * (C_H * ‖w - ζ‖ ^ (1 / 2 : ℝ)) :=
          mul_le_mul (hE_rpow w hw) hYw (norm_nonneg _) (by positivity)
      _ = C_2 * (1 - ‖w‖) ^ (-(5 / 4 : ℝ)) * ‖w - ζ‖ ^ (1 / 2 : ℝ) := by dsimp [C_2]; ring
  refine ⟨C_E, C_L, C_H, hCE_pos, hCL_pos, hCH_pos, hE_rpow, hYpp_bound, ?_⟩
  intro r₁ r₂ hr₁ hr₁₂ hr₂
  let F : ℝ → ℂ := fun t => deriv (Y_fn d) ((t : ℂ) * ζ)
  let F' : ℝ → ℂ := fun t => ζ * (E_fn d ((t : ℂ) * ζ) * Y_fn d ((t : ℂ) * ζ))
  have hseg : ∀ t ∈ Icc r₁ r₂, ‖(0 : ℂ) + (t : ℂ) * ζ‖ < 1 := by
    intro t ht
    rw [zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr₁.trans ht.1), hζ, mul_one]
    exact ht.2.trans_lt hr₂
  have hderiv : ∀ t ∈ Set.uIcc r₁ r₂, HasDerivAt F (F' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hr₁₂] at ht
    have htn : ‖(t : ℂ) * ζ‖ < 1 := by simpa using hseg t ht
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ) ζ t := by
      simpa using (Complex.ofRealCLM.hasDerivAt).mul_const ζ
    refine ((Y_fn_deriv_hasDerivAt d htn).comp t hlin).congr_deriv ?_
    dsimp [F']; ring
  have hcont : ContinuousOn F' (Icc r₁ r₂) := by
    simpa [F'] using Y_fn_deriv2_seg_continuousOn d 0 ζ hseg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hr₁₂)
  have hF1 : F r₁ = deriv (Y_fn d) ((r₁ : ℂ) * ζ) := rfl
  have hF2 : F r₂ = deriv (Y_fn d) ((r₂ : ℂ) * ζ) := rfl
  rw [← hF1, ← hF2, ← hftc]
  have hle_pt : ∀ t ∈ Ioc r₁ r₂, ‖F' t‖ ≤ C_2 * (1 - t) ^ (-(3 / 4 : ℝ)) := by
    intro t ht
    have ht_nn : 0 ≤ t := hr₁.trans ht.1.le
    have h1t : 0 < 1 - t := by linarith [ht.2, hr₂]
    have htn_eq : ‖(t : ℂ) * ζ‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn, hζ, mul_one]
    have ht_lt : ‖(t : ℂ) * ζ‖ < 1 := by rw [htn_eq]; exact ht.2.trans_lt hr₂
    have hdist : ‖(t : ℂ) * ζ - ζ‖ = 1 - t := by
      have heq : (t : ℂ) * ζ - ζ = -((1 - t : ℝ) : ℂ) * ζ := by push_cast; ring
      rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h1t.le, hζ, mul_one]
    have hexp : (1 - t) ^ (-(5 / 4 : ℝ)) * (1 - t) ^ (1 / 2 : ℝ) = (1 - t) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add h1t]; norm_num
    dsimp [F']
    rw [norm_mul, hζ, one_mul]
    calc ‖E_fn d ((t : ℂ) * ζ) * Y_fn d ((t : ℂ) * ζ)‖
        ≤ C_2 * (1 - ‖(t : ℂ) * ζ‖) ^ (-(5 / 4 : ℝ)) * ‖(t : ℂ) * ζ - ζ‖ ^ (1 / 2 : ℝ) :=
          hYpp_bound _ ht_lt
      _ = C_2 * ((1 - t) ^ (-(5 / 4 : ℝ)) * (1 - t) ^ (1 / 2 : ℝ)) := by
          rw [htn_eq, hdist]; ring
      _ = C_2 * (1 - t) ^ (-(3 / 4 : ℝ)) := by rw [hexp]
  have hcont_rhs : ContinuousOn (fun t : ℝ => C_2 * (1 - t) ^ (-(3 / 4 : ℝ))) (Icc r₁ r₂) := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2, hr₂]
    exact (continuousAt_const.mul ((Continuous.sub continuous_const continuous_id).continuousAt.rpow
      continuousAt_const (Or.inl h1t.ne'))).continuousWithinAt
  have hnorm_int : ‖∫ t in r₁..r₂, F' t‖ ≤ ∫ t in r₁..r₂, C_2 * (1 - t) ^ (-(3 / 4 : ℝ)) :=
    intervalIntegral.norm_integral_le_of_norm_le hr₁₂
      (Eventually.of_forall hle_pt) (hcont_rhs.intervalIntegrable_of_Icc hr₁₂)
  have hint_rpow := integral_one_sub_rpow (p := -(3 / 4 : ℝ)) hr₁₂ hr₂ (by norm_num)
  have hint_rpow' : ∫ t in r₁..r₂, (1 - t) ^ (-(3 / 4 : ℝ)) =
      4 * ((1 - r₁) ^ (1 / 4 : ℝ) - (1 - r₂) ^ (1 / 4 : ℝ)) := by
    rw [hint_rpow]; norm_num; ring
  calc ‖∫ t in r₁..r₂, F' t‖
      ≤ ∫ t in r₁..r₂, C_2 * (1 - t) ^ (-(3 / 4 : ℝ)) := hnorm_int
    _ = 4 * C_2 * ((1 - r₁) ^ (1 / 4 : ℝ) - (1 - r₂) ^ (1 / 4 : ℝ)) := by
        rw [intervalIntegral.integral_const_mul, hint_rpow']; ring

private lemma radial_deriv_limit_exists (d : RecData) (ζ : ℂ) {C_2 : ℝ} (hC2_pos : 0 < C_2)
    (hrad_diff : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ < 1 →
      ‖deriv (Y_fn d) ((r₂ : ℂ) * ζ) - deriv (Y_fn d) ((r₁ : ℂ) * ζ)‖ ≤
        4 * C_2 * ((1 - r₁) ^ (1 / 4 : ℝ) - (1 - r₂) ^ (1 / 4 : ℝ))) :
    ∃ d_lim : ℂ, ∀ r ∈ Ico (0 : ℝ) 1,
      ‖deriv (Y_fn d) ((r : ℂ) * ζ) - d_lim‖ ≤ 4 * C_2 * (1 - r) ^ (1 / 4 : ℝ) := by
  let rseq : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  let u : ℕ → ℂ := fun k => deriv (Y_fn d) ((rseq k : ℂ) * ζ)
  have hrseq_mem : ∀ k : ℕ, rseq k ∈ Ico (0 : ℝ) 1 := by
    intro k
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
    refine ⟨?_, ?_⟩
    · dsimp [rseq]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
    · dsimp [rseq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  have hrseq_mono : Monotone rseq := by
    intro i j hij
    dsimp [rseq]
    have h1 : (i : ℝ) + 2 ≤ (j : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hij 2
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 2) h1]
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((4 * C_2 / ε) ^ 4)
    refine ⟨N, fun i hi j hj => ?_⟩
    wlog hij : i ≤ j generalizing i j
    · rw [dist_comm]
      exact this j hj i hi (le_of_not_ge hij)
    have hle := hrad_diff (hrseq_mem i).1 (hrseq_mono hij) (hrseq_mem j).2
    have h1rj : 0 ≤ (1 - rseq j) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith [(hrseq_mem j).2]) _
    have h1ri : 1 - rseq i = 1 / ((i : ℝ) + 2) := by dsimp [rseq]; ring
    have hdist_le : dist (u i) (u j) ≤ 4 * C_2 * (1 / ((N : ℝ) + 2)) ^ (1 / 4 : ℝ) := by
      rw [dist_comm, Complex.dist_eq]
      calc ‖u j - u i‖ ≤ 4 * C_2 * ((1 - rseq i) ^ (1 / 4 : ℝ) - (1 - rseq j) ^ (1 / 4 : ℝ)) := hle
        _ ≤ 4 * C_2 * (1 - rseq i) ^ (1 / 4 : ℝ) := by nlinarith
        _ = 4 * C_2 * (1 / ((i : ℝ) + 2)) ^ (1 / 4 : ℝ) := by rw [h1ri]
        _ ≤ 4 * C_2 * (1 / ((N : ℝ) + 2)) ^ (1 / 4 : ℝ) := by gcongr
    have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hlt_pow : (4 * C_2 / ε) ^ 4 < (N : ℝ) + 2 := hN.trans (by linarith)
    have h4C_lt : 4 * C_2 < ε * ((N : ℝ) + 2) ^ (1 / 4 : ℝ) := by
      have hpow_r : (4 * C_2 / ε) ^ (4 : ℝ) < (N : ℝ) + 2 := by simpa using hlt_pow
      have h14 := Real.rpow_lt_rpow (by positivity) hpow_r (by norm_num : (0 : ℝ) < 1 / 4)
      have hlhs : ((4 * C_2 / ε) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = 4 * C_2 / ε := by
        rw [← Real.rpow_mul (by positivity)]; norm_num
      rw [hlhs] at h14
      linarith [(div_lt_iff₀ hε).mp h14]
    calc dist (u i) (u j)
        ≤ 4 * C_2 * (1 / ((N : ℝ) + 2)) ^ (1 / 4 : ℝ) := hdist_le
      _ = 4 * C_2 / ((N : ℝ) + 2) ^ (1 / 4 : ℝ) := by
          rw [Real.div_rpow (by norm_num) hN2_pos.le, Real.one_rpow, mul_one_div]
      _ < ε := (div_lt_iff₀ (Real.rpow_pos_of_pos hN2_pos _)).mpr h4C_lt
  obtain ⟨d_lim, hd_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  refine ⟨d_lim, fun r hr => ?_⟩
  have hr1_pos : 0 < 1 - r := by linarith [hr.2]
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (1 - r))
  have hfreq : ∀ᶠ k : ℕ in atTop, ‖u k - deriv (Y_fn d) ((r : ℂ) * ζ)‖ ≤ 4 * C_2 * (1 - r) ^ (1 / 4 : ℝ) := by
    rw [eventually_atTop]
    refine ⟨K, fun k hk => ?_⟩
    have hk1 : 1 / (1 - r) < (k : ℝ) + 2 := by
      have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hr_le : r ≤ rseq k := by
      dsimp [rseq]
      have : 1 / ((k : ℝ) + 2) < 1 - r :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr
          (by linarith [(div_lt_iff₀ hr1_pos).mp hk1])
      linarith
    have hle := hrad_diff hr.1 hr_le (hrseq_mem k).2
    have h1rk : 0 ≤ (1 - rseq k) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith [(hrseq_mem k).2]) _
    calc ‖u k - deriv (Y_fn d) ((r : ℂ) * ζ)‖
        ≤ 4 * C_2 * ((1 - r) ^ (1 / 4 : ℝ) - (1 - rseq k) ^ (1 / 4 : ℝ)) := hle
      _ ≤ 4 * C_2 * (1 - r) ^ (1 / 4 : ℝ) := by nlinarith
  have hnorm_lim : Tendsto (fun k : ℕ => ‖u k - deriv (Y_fn d) ((r : ℂ) * ζ)‖) atTop
      (𝓝 ‖d_lim - deriv (Y_fn d) ((r : ℂ) * ζ)‖) :=
    (hd_lim.sub tendsto_const_nhds).norm
  rw [norm_sub_rev]
  exact le_of_tendsto hnorm_lim hfreq

private lemma radial_deriv_limit_ne_zero (d : RecData) {ζ d_lim : ℂ} (hζ : ‖ζ‖ = 1) (hYζ : Y_cl d ζ = 0)
    {C_E C_L C_2 : ℝ} (hCE_pos : 0 < C_E) (hCL_pos : 0 < C_L) (hC2_pos : 0 < C_2)
    (hE_rpow : ∀ w : ℂ, ‖w‖ < 1 → ‖E_fn d w‖ ≤ C_E * C_L * (1 - ‖w‖) ^ (-(5 / 4 : ℝ)))
    (hderiv_lim : ∀ r ∈ Ico (0 : ℝ) 1,
      ‖deriv (Y_fn d) ((r : ℂ) * ζ) - d_lim‖ ≤ 4 * C_2 * (1 - r) ^ (1 / 4 : ℝ)) :
    d_lim ≠ 0 := by
  intro hd0
  have hrad_deriv1 : ∀ r ∈ Ico (0 : ℝ) 1,
      ‖deriv (Y_fn d) ((r : ℂ) * ζ)‖ ≤ 4 * C_2 * (1 - r) ^ (1 / 4 : ℝ) := by
    intro r hr; simpa [hd0] using hderiv_lim r hr
  have hint_Y_from_deriv : ∀ (r₀ M_d p : ℝ), 0 ≤ r₀ → r₀ < 1 → 0 ≤ M_d → 0 ≤ p →
      (∀ t ∈ Ico r₀ 1, ‖deriv (Y_fn d) ((t : ℂ) * ζ)‖ ≤ M_d * (1 - t) ^ p) →
      ∀ r ∈ Ico r₀ 1, ‖Y_fn d ((r : ℂ) * ζ)‖ ≤ (M_d / (p + 1)) * (1 - r) ^ (p + 1) := by
    intro r₀ M_d p hr₀0 hr₀1 hMd0 hp0 hbd r hr
    let F : ℝ → ℂ := fun t => Y_fn d ((t : ℂ) * ζ)
    let F' : ℝ → ℂ := fun t => ζ * deriv (Y_fn d) ((t : ℂ) * ζ)
    have hη_le : ∀ η ∈ Ioo (0 : ℝ) (1 - r),
        ‖Y_fn d ((r : ℂ) * ζ)‖ ≤
          ‖Y_fn d (((1 - η : ℝ) : ℂ) * ζ)‖ + (M_d / (p + 1)) * (1 - r) ^ (p + 1) := by
      intro η hη
      have hrη : r ≤ 1 - η := by linarith [hη.2]
      have hseg : ∀ t ∈ Icc r (1 - η), ‖(0 : ℂ) + (t : ℂ) * ζ‖ < 1 := by
        intro t ht
        rw [zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr₀0.trans (hr.1.trans ht.1)), hζ, mul_one]
        linarith [ht.2, hη.1]
      have hderiv : ∀ t ∈ Set.uIcc r (1 - η), HasDerivAt F (F' t) t := by
        intro t ht
        rw [Set.uIcc_of_le hrη] at ht
        have htn : ‖(t : ℂ) * ζ‖ < 1 := by simpa using hseg t ht
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ) ζ t := by
          simpa using (Complex.ofRealCLM.hasDerivAt).mul_const ζ
        refine ((Y_fn_hasDerivAt d htn).comp t hlin).congr_deriv ?_
        dsimp [F']; rw [Y_fn_deriv_eq d htn]; ring
      have hcont : ContinuousOn F' (Icc r (1 - η)) := by
        simpa [F'] using Y_fn_deriv_seg_continuousOn d 0 ζ hseg
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hrη)
      have hsub : Y_fn d ((r : ℂ) * ζ) =
          Y_fn d (((1 - η : ℝ) : ℂ) * ζ) - ∫ t in r..(1 - η), F' t := by
        have h1 : F r = Y_fn d ((r : ℂ) * ζ) := rfl
        have h2 : F (1 - η) = Y_fn d (((1 - η : ℝ) : ℂ) * ζ) := rfl
        rw [← h1, ← h2, hftc]; ring
      have hle_pt : ∀ t ∈ Ioc r (1 - η), ‖F' t‖ ≤ M_d * (1 - t) ^ p := by
        intro t ht
        dsimp [F']; rw [norm_mul, hζ, one_mul]
        exact hbd t ⟨hr.1.trans ht.1.le, by linarith [ht.2, hη.1]⟩
      have hcont_rhs : ContinuousOn (fun t : ℝ => M_d * (1 - t) ^ p) (Icc r (1 - η)) := by
        intro t ht
        have h1t : 0 < 1 - t := by linarith [ht.2, hη.1]
        exact (continuousAt_const.mul ((Continuous.sub continuous_const continuous_id).continuousAt.rpow
          continuousAt_const (Or.inl h1t.ne'))).continuousWithinAt
      have hnorm_int : ‖∫ t in r..(1 - η), F' t‖ ≤ ∫ t in r..(1 - η), M_d * (1 - t) ^ p :=
        intervalIntegral.norm_integral_le_of_norm_le hrη
          (Eventually.of_forall hle_pt) (hcont_rhs.intervalIntegrable_of_Icc hrη)
      have hint_rpow := integral_one_sub_rpow (p := p) hrη (by linarith [hη.1]) (by linarith)
      have h1η : 1 - (1 - η) = η := by ring
      rw [h1η] at hint_rpow
      have hη_pow : 0 ≤ η ^ (p + 1) := Real.rpow_nonneg hη.1.le _
      have hint_le : ‖∫ t in r..(1 - η), F' t‖ ≤ (M_d / (p + 1)) * (1 - r) ^ (p + 1) := by
        calc ‖∫ t in r..(1 - η), F' t‖
            ≤ ∫ t in r..(1 - η), M_d * (1 - t) ^ p := hnorm_int
          _ = (M_d / (p + 1)) * ((1 - r) ^ (p + 1) - η ^ (p + 1)) := by
              rw [intervalIntegral.integral_const_mul, hint_rpow]; ring
          _ ≤ (M_d / (p + 1)) * (1 - r) ^ (p + 1) :=
              mul_le_mul_of_nonneg_left (sub_le_self _ hη_pow) (div_nonneg hMd0 (by linarith))
      rw [hsub]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl hint_le)
    have hlim_rhs : Tendsto (fun η : ℝ => ‖Y_fn d (((1 - η : ℝ) : ℂ) * ζ)‖ + (M_d / (p + 1)) * (1 - r) ^ (p + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 + (M_d / (p + 1)) * (1 - r) ^ (p + 1))) := by
      have h1 : Tendsto (fun η : ℝ => ((1 - η : ℝ) : ℂ) * ζ) (𝓝[>] (0 : ℝ)) (𝓝[closedBall (0 : ℂ) 1] ζ) := by
        rw [tendsto_nhdsWithin_iff]
        have h10 : Tendsto (fun η : ℝ => ((1 - η : ℝ) : ℂ) * ζ) (𝓝[>] (0 : ℝ)) (𝓝 ζ) := by
          have hc : Continuous (fun η : ℝ => ((1 - η : ℝ) : ℂ) * ζ) :=
            (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul_const ζ
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        refine ⟨h10, ?_⟩
        have hf1 : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), η < 1 - r :=
          eventually_nhdsWithin_iff.mpr (eventually_of_mem (Iio_mem_nhds (by linarith [hr.2] : (0 : ℝ) < 1 - r))
            fun η hη _ => hη)
        have hf2 : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), (0 : ℝ) < η := self_mem_nhdsWithin
        filter_upwards [hf1, hf2] with η hη1 hη0
        have h1η : 0 ≤ 1 - η := by linarith [hr₀0, hr.1]
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1η, hζ, mul_one]
        linarith
      have hY_t : Tendsto (fun η : ℝ => Y_cl d (((1 - η : ℝ) : ℂ) * ζ)) (𝓝[>] (0 : ℝ)) (𝓝 (Y_cl d ζ)) :=
        (Y_cl_continuousOn d ζ (mem_closedBall_zero_iff.mpr hζ.le)).tendsto.comp h1
      have hY_eq : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), Y_fn d (((1 - η : ℝ) : ℂ) * ζ) = Y_cl d (((1 - η : ℝ) : ℂ) * ζ) := by
        have hf1 : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), η < 1 - r :=
          eventually_nhdsWithin_iff.mpr (eventually_of_mem (Iio_mem_nhds (by linarith [hr.2] : (0 : ℝ) < 1 - r))
            fun η hη _ => hη)
        have hf2 : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), (0 : ℝ) < η := self_mem_nhdsWithin
        filter_upwards [hf1, hf2] with η hη1 hη0
        have htn : ‖((1 - η : ℝ) : ℂ) * ζ‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr₀0, hr.1]), hζ, mul_one]; linarith
        exact (Y_cl_eq_Y_fn d htn).symm
      have hY_t0 : Tendsto (fun η : ℝ => Y_fn d (((1 - η : ℝ) : ℂ) * ζ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        rw [← hYζ]; exact hY_t.congr' (hY_eq.mono fun _ h => h.symm)
      simpa using hY_t0.norm.add (tendsto_const_nhds (x := (M_d / (p + 1)) * (1 - r) ^ (p + 1)))
    have hf_pos : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), (0 : ℝ) < η := self_mem_nhdsWithin
    have hf_lt : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), η < 1 - r :=
      eventually_nhdsWithin_iff.mpr
        (eventually_of_mem (Iio_mem_nhds (by linarith [hr.2] : (0 : ℝ) < 1 - r)) fun η hη _ => hη)
    have hfreq : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) (1 - r) := hf_pos.and hf_lt
    have hres := ge_of_tendsto hlim_rhs (hfreq.mono fun η hη => hη_le η hη)
    linarith
  have hint_deriv_from_Ypp : ∀ (r₀ M_2 : ℝ), 0 ≤ r₀ → r₀ < 1 → 0 ≤ M_2 →
      (∀ t ∈ Ico r₀ 1, ‖E_fn d ((t : ℂ) * ζ) * Y_fn d ((t : ℂ) * ζ)‖ ≤ M_2) →
      ∀ r ∈ Ico r₀ 1, ‖deriv (Y_fn d) ((r : ℂ) * ζ)‖ ≤ M_2 * (1 - r) := by
    intro r₀ M_2 hr₀0 hr₀1 hM20 hbd r hr
    let F : ℝ → ℂ := fun t => deriv (Y_fn d) ((t : ℂ) * ζ)
    let F' : ℝ → ℂ := fun t => ζ * (E_fn d ((t : ℂ) * ζ) * Y_fn d ((t : ℂ) * ζ))
    have hη_le : ∀ η ∈ Ioo (0 : ℝ) (1 - r),
        ‖deriv (Y_fn d) ((r : ℂ) * ζ)‖ ≤
          ‖deriv (Y_fn d) (((1 - η : ℝ) : ℂ) * ζ)‖ + M_2 * (1 - r) := by
      intro η hη
      have hrη : r ≤ 1 - η := by linarith [hη.2]
      have hseg : ∀ t ∈ Icc r (1 - η), ‖(0 : ℂ) + (t : ℂ) * ζ‖ < 1 := by
        intro t ht
        rw [zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr₀0.trans (hr.1.trans ht.1)), hζ, mul_one]
        linarith [ht.2, hη.1]
      have hderiv : ∀ t ∈ Set.uIcc r (1 - η), HasDerivAt F (F' t) t := by
        intro t ht
        rw [Set.uIcc_of_le hrη] at ht
        have htn : ‖(t : ℂ) * ζ‖ < 1 := by simpa using hseg t ht
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ) ζ t := by
          simpa using (Complex.ofRealCLM.hasDerivAt).mul_const ζ
        refine ((Y_fn_deriv_hasDerivAt d htn).comp t hlin).congr_deriv ?_
        dsimp [F']; ring
      have hcont : ContinuousOn F' (Icc r (1 - η)) := by
        simpa [F'] using Y_fn_deriv2_seg_continuousOn d 0 ζ hseg
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hrη)
      have hsub : deriv (Y_fn d) ((r : ℂ) * ζ) =
          deriv (Y_fn d) (((1 - η : ℝ) : ℂ) * ζ) - ∫ t in r..(1 - η), F' t := by
        have h1 : F r = deriv (Y_fn d) ((r : ℂ) * ζ) := rfl
        have h2 : F (1 - η) = deriv (Y_fn d) (((1 - η : ℝ) : ℂ) * ζ) := rfl
        rw [← h1, ← h2, hftc]; ring
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := 1 - η) (C := M_2)
        fun t ht => by
          rw [Set.uIoc_of_le hrη] at ht
          change ‖ζ * (E_fn d ((t : ℂ) * ζ) * Y_fn d ((t : ℂ) * ζ))‖ ≤ M_2
          rw [norm_mul, hζ, one_mul]
          exact hbd t ⟨hr.1.trans ht.1.le, by linarith [ht.2, hη.1]⟩
      have hint_le : ‖∫ t in r..(1 - η), F' t‖ ≤ M_2 * (1 - r) := by
        calc ‖∫ t in r..(1 - η), F' t‖
            ≤ M_2 * |(1 - η) - r| := hnorm_int
          _ = M_2 * (1 - η - r) := by rw [abs_of_nonneg (by linarith)]
          _ ≤ M_2 * (1 - r) := mul_le_mul_of_nonneg_left (by linarith [hη.1]) hM20
      rw [hsub]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl hint_le)
    have hlim_rhs : Tendsto (fun η : ℝ => ‖deriv (Y_fn d) (((1 - η : ℝ) : ℂ) * ζ)‖ + M_2 * (1 - r))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 + M_2 * (1 - r))) := by
      have hbd_η : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ),
          ‖deriv (Y_fn d) (((1 - η : ℝ) : ℂ) * ζ)‖ ≤ 4 * C_2 * η ^ (1 / 4 : ℝ) := by
        have hf1 : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), η < 1 - r :=
          eventually_nhdsWithin_iff.mpr (eventually_of_mem (Iio_mem_nhds (by linarith [hr.2] : (0 : ℝ) < 1 - r))
            fun η hη _ => hη)
        have hf2 : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), (0 : ℝ) < η := self_mem_nhdsWithin
        filter_upwards [hf1, hf2] with η hη1 hη0
        have hmem : 1 - η ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hr₀0, hr.1], by linarith⟩
        simpa [sub_sub_cancel] using hrad_deriv1 (1 - η) hmem
      have hlim_pow : Tendsto (fun η : ℝ => 4 * C_2 * η ^ (1 / 4 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hrp : Tendsto (fun η : ℝ => η ^ (1 / 4 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          have := (Real.continuousAt_rpow_const (0 : ℝ) (1 / 4 : ℝ) (Or.inr (by norm_num))).tendsto
          rw [Real.zero_rpow (by norm_num)] at this
          exact this.mono_left nhdsWithin_le_nhds
        simpa using hrp.const_mul (4 * C_2)
      have hderiv_t0 : Tendsto (fun η : ℝ => ‖deriv (Y_fn d) (((1 - η : ℝ) : ℂ) * ζ)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_pow
          (Eventually.of_forall fun η => norm_nonneg _) hbd_η
      exact hderiv_t0.add (tendsto_const_nhds (x := M_2 * (1 - r)))
    have hf_pos : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), (0 : ℝ) < η := self_mem_nhdsWithin
    have hf_lt : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), η < 1 - r :=
      eventually_nhdsWithin_iff.mpr
        (eventually_of_mem (Iio_mem_nhds (by linarith [hr.2] : (0 : ℝ) < 1 - r)) fun η hη _ => hη)
    have hfreq : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) (1 - r) := hf_pos.and hf_lt
    have hres := ge_of_tendsto hlim_rhs (hfreq.mono fun η hη => hη_le η hη)
    linarith
  have hY1 : ∀ r ∈ Ico (0 : ℝ) 1, ‖Y_fn d ((r : ℂ) * ζ)‖ ≤ (16 / 5) * C_2 * (1 - r) ^ (5 / 4 : ℝ) := by
    intro r hr
    have h := hint_Y_from_deriv 0 (4 * C_2) (1 / 4) le_rfl zero_lt_one (by positivity) (by norm_num) hrad_deriv1 r hr
    have hc : (4 * C_2) / ((1 / 4 : ℝ) + 1) = (16 / 5 : ℝ) * C_2 := by ring
    have he : (1 / 4 : ℝ) + 1 = 5 / 4 := by norm_num
    rw [hc, he] at h
    exact h
  let K_1 : ℝ := C_E * C_L * ((16 / 5) * C_2)
  have hK1_pos : 0 ≤ K_1 := by positivity
  have hYpp1 : ∀ t ∈ Ico (0 : ℝ) 1, ‖E_fn d ((t : ℂ) * ζ) * Y_fn d ((t : ℂ) * ζ)‖ ≤ K_1 := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have htn_eq : ‖(t : ℂ) * ζ‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hζ, mul_one]
    have htn : ‖(t : ℂ) * ζ‖ < 1 := by rw [htn_eq]; exact ht.2
    have hcancel : (1 - t) ^ (-(5 / 4 : ℝ)) * (1 - t) ^ (5 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add h1t]; norm_num
    rw [norm_mul]
    calc ‖E_fn d ((t : ℂ) * ζ)‖ * ‖Y_fn d ((t : ℂ) * ζ)‖
        ≤ (C_E * C_L * (1 - t) ^ (-(5 / 4 : ℝ))) * ((16 / 5) * C_2 * (1 - t) ^ (5 / 4 : ℝ)) := by
          apply mul_le_mul _ (hY1 t ht) (norm_nonneg _) (by positivity)
          have hE_t := hE_rpow _ htn; rw [htn_eq] at hE_t; exact hE_t
      _ = K_1 * ((1 - t) ^ (-(5 / 4 : ℝ)) * (1 - t) ^ (5 / 4 : ℝ)) := by dsimp [K_1]; ring
      _ = K_1 := by rw [hcancel, mul_one]
  have hd1 : ∀ r ∈ Ico (0 : ℝ) 1, ‖deriv (Y_fn d) ((r : ℂ) * ζ)‖ ≤ K_1 * (1 - r) ^ (1 : ℝ) := by
    intro r hr; simpa using hint_deriv_from_Ypp 0 K_1 le_rfl zero_lt_one hK1_pos hYpp1 r hr
  have hY2 : ∀ r ∈ Ico (0 : ℝ) 1, ‖Y_fn d ((r : ℂ) * ζ)‖ ≤ (K_1 / 2) * (1 - r) ^ (2 : ℝ) := by
    intro r hr
    have h := hint_Y_from_deriv 0 K_1 1 le_rfl zero_lt_one hK1_pos zero_le_one hd1 r hr
    norm_num at h ⊢; exact h
  let ε₀ : ℝ := min (1 / 2) ((1 / (2 * (C_E * C_L + 1))) ^ (4 / 3 : ℝ))
  have hε0_pos : 0 < ε₀ := by positivity
  have hε0_le : ε₀ ≤ 1 / 2 := min_le_left _ _
  let r₀ : ℝ := 1 - ε₀
  have hr₀_mem : r₀ ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hcontr : C_E * C_L * (1 - r₀) ^ (3 / 4 : ℝ) ≤ 1 / 2 := by
    have h1r0 : 1 - r₀ = ε₀ := by dsimp [r₀]; ring
    rw [h1r0]
    have hle_pow : ε₀ ^ (3 / 4 : ℝ) ≤ ((1 / (2 * (C_E * C_L + 1))) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow hε0_pos.le (min_le_right _ _) (by norm_num)
    have hpow_eq : ((1 / (2 * (C_E * C_L + 1))) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) = 1 / (2 * (C_E * C_L + 1)) := by
      rw [← Real.rpow_mul (by positivity)]; norm_num
    rw [hpow_eq] at hle_pow
    calc C_E * C_L * ε₀ ^ (3 / 4 : ℝ)
        ≤ C_E * C_L * (1 / (2 * (C_E * C_L + 1))) := by gcongr
      _ ≤ (C_E * C_L + 1) * (1 / (2 * (C_E * C_L + 1))) := by gcongr; linarith
      _ = 1 / 2 := by field_simp [show C_E * C_L + 1 ≠ 0 by positivity]
  have hind : ∀ n : ℕ, ∀ r ∈ Ico r₀ 1,
      ‖Y_fn d ((r : ℂ) * ζ)‖ ≤ (K_1 / 2) * (1 / 2 : ℝ) ^ n * (1 - r) ^ (2 : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro r hr
      simpa using hY2 r ⟨hr₀_mem.1.trans hr.1, hr.2⟩
    | succ n ih =>
      let M : ℝ := (K_1 / 2) * (1 / 2 : ℝ) ^ n
      have hM0 : 0 ≤ M := by positivity
      have hYpp_step : ∀ t ∈ Ico r₀ 1, ‖E_fn d ((t : ℂ) * ζ) * Y_fn d ((t : ℂ) * ζ)‖ ≤ (1 / 2) * M := by
        intro t ht
        have h1t : 0 < 1 - t := by linarith [ht.2]
        have htn_eq : ‖(t : ℂ) * ζ‖ = t := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr₀_mem.1.trans ht.1), hζ, mul_one]
        have htn : ‖(t : ℂ) * ζ‖ < 1 := by rw [htn_eq]; exact ht.2
        have hpow : (1 - t) ^ (-(5 / 4 : ℝ)) * (1 - t) ^ (2 : ℝ) = (1 - t) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add h1t]; norm_num
        have hpow_le : (1 - t) ^ (3 / 4 : ℝ) ≤ (1 - r₀) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow h1t.le (by linarith [ht.1]) (by norm_num)
        rw [norm_mul]
        calc ‖E_fn d ((t : ℂ) * ζ)‖ * ‖Y_fn d ((t : ℂ) * ζ)‖
            ≤ (C_E * C_L * (1 - t) ^ (-(5 / 4 : ℝ))) * (M * (1 - t) ^ (2 : ℝ)) := by
              apply mul_le_mul _ (ih t ht) (norm_nonneg _) (by positivity)
              have hE_t := hE_rpow _ htn; rw [htn_eq] at hE_t; exact hE_t
          _ = C_E * C_L * M * ((1 - t) ^ (-(5 / 4 : ℝ)) * (1 - t) ^ (2 : ℝ)) := by ring
          _ = C_E * C_L * (1 - t) ^ (3 / 4 : ℝ) * M := by rw [hpow]; ring
          _ ≤ C_E * C_L * (1 - r₀) ^ (3 / 4 : ℝ) * M := by gcongr
          _ ≤ (1 / 2) * M := by gcongr
      have hd_step : ∀ r ∈ Ico r₀ 1, ‖deriv (Y_fn d) ((r : ℂ) * ζ)‖ ≤ ((1 / 2) * M) * (1 - r) ^ (1 : ℝ) := by
        intro r hr
        simpa using hint_deriv_from_Ypp r₀ ((1 / 2) * M) hr₀_mem.1 hr₀_mem.2 (by positivity) hYpp_step r hr
      intro r hr
      have h := hint_Y_from_deriv r₀ ((1 / 2) * M) 1 hr₀_mem.1 hr₀_mem.2 (by positivity) zero_le_one hd_step r hr
      have h1r_sq : 0 ≤ (1 - r) ^ (2 : ℝ) := Real.rpow_nonneg (by linarith [hr.2]) _
      calc ‖Y_fn d ((r : ℂ) * ζ)‖
          ≤ ((1 / 2) * M) / ((1 : ℝ) + 1) * (1 - r) ^ ((1 : ℝ) + 1) := h
        _ = ((1 / 4) * M) * (1 - r) ^ (2 : ℝ) := by
            have h11 : (1 : ℝ) + 1 = 2 := by norm_num
            rw [h11]; ring
        _ ≤ ((1 / 2) * M) * (1 - r) ^ (2 : ℝ) := by
            exact mul_le_mul_of_nonneg_right (by linarith [hM0]) h1r_sq
        _ = (K_1 / 2) * (1 / 2 : ℝ) ^ (n + 1) * (1 - r) ^ (2 : ℝ) := by dsimp [M]; ring
  have hzero : Y_fn d ((r₀ : ℂ) * ζ) = 0 := by
    have hlim : Tendsto (fun n : ℕ => (K_1 / 2) * (1 / 2 : ℝ) ^ n * (1 - r₀) ^ (2 : ℝ)) atTop (𝓝 0) := by
      have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (hp.const_mul (K_1 / 2)).mul_const ((1 - r₀) ^ (2 : ℝ))
    have hle0 : ‖Y_fn d ((r₀ : ℂ) * ζ)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => hind n r₀ ⟨le_rfl, hr₀_mem.2⟩
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  exact Y_fn_ne_zero d ((r₀ : ℂ) * ζ) hzero

private lemma boundary_zero_expansion_ball (d : RecData) {ζ d_lim : ℂ} (hζ : ‖ζ‖ = 1) (hYζ : Y_cl d ζ = 0)
    {C_2 : ℝ} (hC2_pos : 0 < C_2)
    (hYpp_bound : ∀ w : ℂ, ‖w‖ < 1 →
      ‖E_fn d w * Y_fn d w‖ ≤ C_2 * (1 - ‖w‖) ^ (-(5 / 4 : ℝ)) * ‖w - ζ‖ ^ (1 / 2 : ℝ))
    (hderiv_lim : ∀ r ∈ Ico (0 : ℝ) 1,
      ‖deriv (Y_fn d) ((r : ℂ) * ζ) - d_lim‖ ≤ 4 * C_2 * (1 - r) ^ (1 / 4 : ℝ)) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖z - ζ‖ < 1 / 2 →
      ‖Y_fn d z - d_lim * (z - ζ)‖ ≤ 34 * C_2 * ‖z - ζ‖ ^ (5 / 4 : ℝ) := by
  intro z hz hδ_lt
  rw [mem_ball_zero_iff] at hz
  by_cases heq : z = ζ
  · exfalso; rw [heq, hζ] at hz; linarith
  let δ : ℝ := ‖z - ζ‖
  have hδ0 : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  let r : ℝ := 1 - δ
  have hr_mem : r ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let wζ : ℂ := (r : ℂ) * ζ
  let wz : ℂ := (r : ℂ) * z
  have hwζ_norm : ‖wζ‖ = r := by
    dsimp [wζ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_mem.1, hζ, mul_one]
  have hwζ_dist : ‖wζ - ζ‖ = δ := by
    have heq' : wζ - ζ = -((δ : ℝ) : ℂ) * ζ := by dsimp [wζ, r]; push_cast; ring
    rw [heq', norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ0.le, hζ, mul_one]
  have hwz_norm : ‖wz‖ ≤ r := by
    dsimp [wz]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_mem.1]
    exact mul_le_of_le_one_right hr_mem.1 hz.le
  have hwz_wζ : ‖wz - wζ‖ ≤ δ := by
    have heq' : wz - wζ = ((r : ℂ)) * (z - ζ) := by dsimp [wz, wζ]; ring
    rw [heq', norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_mem.1]
    exact mul_le_of_le_one_left hδ0.le hr_mem.2.le
  have hwz_dist : ‖wz - ζ‖ ≤ 2 * δ := by
    calc ‖wz - ζ‖ ≤ ‖wz - wζ‖ + ‖wζ - ζ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ + δ := add_le_add hwz_wζ hwζ_dist.le
      _ = 2 * δ := by ring
  have h2rpow : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  -- Piece 1: radial along ζ from r to 1
  have hpiece1 : ‖Y_fn d wζ - d_lim * (wζ - ζ)‖ ≤ (16 / 5) * C_2 * δ ^ (5 / 4 : ℝ) := by
    let F : ℝ → ℂ := fun t => Y_fn d ((t : ℂ) * ζ) - d_lim * ((t : ℂ) * ζ - ζ)
    let F' : ℝ → ℂ := fun t => ζ * (deriv (Y_fn d) ((t : ℂ) * ζ) - d_lim)
    have hη_le : ∀ η ∈ Ioo (0 : ℝ) δ,
        ‖F r‖ ≤ ‖F (1 - η)‖ + (16 / 5) * C_2 * δ ^ (5 / 4 : ℝ) := by
      intro η hη
      have hrη : r ≤ 1 - η := by dsimp [r]; linarith [hη.2]
      have hseg : ∀ t ∈ Icc r (1 - η), ‖(0 : ℂ) + (t : ℂ) * ζ‖ < 1 := by
        intro t ht
        rw [zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_mem.1.trans ht.1), hζ, mul_one]
        linarith [ht.2, hη.1]
      have hderiv : ∀ t ∈ Set.uIcc r (1 - η), HasDerivAt F (F' t) t := by
        intro t ht
        rw [Set.uIcc_of_le hrη] at ht
        have htn : ‖(t : ℂ) * ζ‖ < 1 := by simpa using hseg t ht
        have hlin1 : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ) ζ t := by
          simpa using (Complex.ofRealCLM.hasDerivAt).mul_const ζ
        have hlin2 : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ - ζ) ζ t := by
          simpa using hlin1.sub_const ζ
        refine (((Y_fn_hasDerivAt d htn).comp t hlin1).sub (hlin2.const_mul d_lim)).congr_deriv ?_
        dsimp [F']; rw [Y_fn_deriv_eq d htn]; ring
      have hcont : ContinuousOn F' (Icc r (1 - η)) := by
        have h1 := (Y_fn_deriv_seg_continuousOn d 0 ζ hseg).sub
          (continuousOn_const : ContinuousOn (fun _ : ℝ => ζ * d_lim) (Icc r (1 - η)))
        refine h1.congr fun t _ => ?_
        dsimp [F']; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hrη)
      have hsub : F r = F (1 - η) - ∫ t in r..(1 - η), F' t := by rw [hftc]; ring
      have hle_pt : ∀ t ∈ Ioc r (1 - η), ‖F' t‖ ≤ 4 * C_2 * (1 - t) ^ (1 / 4 : ℝ) := by
        intro t ht
        dsimp [F']; rw [norm_mul, hζ, one_mul]
        exact hderiv_lim t ⟨hr_mem.1.trans ht.1.le, by linarith [ht.2, hη.1]⟩
      have hcont_rhs : ContinuousOn (fun t : ℝ => 4 * C_2 * (1 - t) ^ (1 / 4 : ℝ)) (Icc r (1 - η)) := by
        intro t ht
        have h1t : 0 < 1 - t := by linarith [ht.2, hη.1]
        exact (continuousAt_const.mul ((Continuous.sub continuous_const continuous_id).continuousAt.rpow
          continuousAt_const (Or.inl h1t.ne'))).continuousWithinAt
      have hnorm_int : ‖∫ t in r..(1 - η), F' t‖ ≤ ∫ t in r..(1 - η), 4 * C_2 * (1 - t) ^ (1 / 4 : ℝ) :=
        intervalIntegral.norm_integral_le_of_norm_le hrη
          (Eventually.of_forall hle_pt) (hcont_rhs.intervalIntegrable_of_Icc hrη)
      have hint_rpow := integral_one_sub_rpow (p := (1 / 4 : ℝ)) hrη (by linarith [hη.1]) (by norm_num)
      have h1η : 1 - (1 - η) = η := by ring
      have h1r : 1 - r = δ := by dsimp [r]; ring
      rw [h1η, h1r] at hint_rpow
      have hη_pow : 0 ≤ η ^ (5 / 4 : ℝ) := Real.rpow_nonneg hη.1.le _
      have hint_le : ‖∫ t in r..(1 - η), F' t‖ ≤ (16 / 5) * C_2 * δ ^ (5 / 4 : ℝ) := by
        calc ‖∫ t in r..(1 - η), F' t‖
            ≤ ∫ t in r..(1 - η), 4 * C_2 * (1 - t) ^ (1 / 4 : ℝ) := hnorm_int
          _ = (16 / 5) * C_2 * (δ ^ (5 / 4 : ℝ) - η ^ (5 / 4 : ℝ)) := by
              rw [intervalIntegral.integral_const_mul, hint_rpow]; norm_num; ring
          _ ≤ (16 / 5) * C_2 * δ ^ (5 / 4 : ℝ) := by nlinarith [hη_pow, hC2_pos]
      rw [hsub]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl hint_le)
    have hlim_rhs : Tendsto (fun η : ℝ => ‖F (1 - η)‖ + (16 / 5) * C_2 * δ ^ (5 / 4 : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 + (16 / 5) * C_2 * δ ^ (5 / 4 : ℝ))) := by
      have h1 : Tendsto (fun η : ℝ => ((1 - η : ℝ) : ℂ) * ζ) (𝓝[>] (0 : ℝ)) (𝓝[closedBall (0 : ℂ) 1] ζ) := by
        rw [tendsto_nhdsWithin_iff]
        have h10 : Tendsto (fun η : ℝ => ((1 - η : ℝ) : ℂ) * ζ) (𝓝[>] (0 : ℝ)) (𝓝 ζ) := by
          have hc : Continuous (fun η : ℝ => ((1 - η : ℝ) : ℂ) * ζ) :=
            (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul_const ζ
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        refine ⟨h10, ?_⟩
        have hf1 : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), η < δ :=
          eventually_nhdsWithin_iff.mpr (eventually_of_mem (Iio_mem_nhds hδ0) fun η hη _ => hη)
        have hf2 : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), (0 : ℝ) < η := self_mem_nhdsWithin
        filter_upwards [hf1, hf2] with η hη1 hη0
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hδ_lt]), hζ, mul_one]
        linarith
      have hY_t : Tendsto (fun η : ℝ => Y_cl d (((1 - η : ℝ) : ℂ) * ζ)) (𝓝[>] (0 : ℝ)) (𝓝 (Y_cl d ζ)) :=
        (Y_cl_continuousOn d ζ (mem_closedBall_zero_iff.mpr hζ.le)).tendsto.comp h1
      have hY_eq : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), Y_fn d (((1 - η : ℝ) : ℂ) * ζ) = Y_cl d (((1 - η : ℝ) : ℂ) * ζ) := by
        have hf1 : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), η < δ :=
          eventually_nhdsWithin_iff.mpr (eventually_of_mem (Iio_mem_nhds hδ0) fun η hη _ => hη)
        have hf2 : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), (0 : ℝ) < η := self_mem_nhdsWithin
        filter_upwards [hf1, hf2] with η hη1 hη0
        have htn : ‖((1 - η : ℝ) : ℂ) * ζ‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hδ_lt]), hζ, mul_one]; linarith
        exact (Y_cl_eq_Y_fn d htn).symm
      have hY_t0 : Tendsto (fun η : ℝ => Y_fn d (((1 - η : ℝ) : ℂ) * ζ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        rw [← hYζ]; exact hY_t.congr' (hY_eq.mono fun _ h => h.symm)
      have hlin_t0 : Tendsto (fun η : ℝ => d_lim * (((1 - η : ℝ) : ℂ) * ζ - ζ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun η : ℝ => d_lim * (((1 - η : ℝ) : ℂ) * ζ - ζ)) :=
          continuous_const.mul (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul_const ζ).sub continuous_const)
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hF_t0 : Tendsto (fun η : ℝ => F (1 - η)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [F] using hY_t0.sub hlin_t0
      simpa using hF_t0.norm.add (tendsto_const_nhds (x := (16 / 5) * C_2 * δ ^ (5 / 4 : ℝ)))
    have hf_pos : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), (0 : ℝ) < η := self_mem_nhdsWithin
    have hf_lt : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), η < δ :=
      eventually_nhdsWithin_iff.mpr (eventually_of_mem (Iio_mem_nhds hδ0) fun η hη _ => hη)
    have hfreq : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) δ := hf_pos.and hf_lt
    have hres := ge_of_tendsto hlim_rhs (hfreq.mono fun η hη => hη_le η hη)
    simpa [F] using hres
  -- Chord derivative bound: for any w with ‖w‖ ≤ r and ‖w - ζ‖ ≤ 2 * δ
  have hchord_deriv : ∀ w : ℂ, ‖w‖ ≤ r → ‖w - ζ‖ ≤ 2 * δ →
      ‖deriv (Y_fn d) w - d_lim‖ ≤ 10 * C_2 * δ ^ (1 / 4 : ℝ) := by
    intro w hw_norm hw_dist
    let G : ℝ → ℂ := fun t => deriv (Y_fn d) (wζ + (t : ℂ) * (w - wζ))
    let G' : ℝ → ℂ := fun t => (w - wζ) * (E_fn d (wζ + (t : ℂ) * (w - wζ)) * Y_fn d (wζ + (t : ℂ) * (w - wζ)))
    have hseg_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖wζ + (t : ℂ) * (w - wζ)‖ ≤ r := by
      intro t ht
      have heq' : wζ + (t : ℂ) * (w - wζ) = ((1 - t : ℝ) : ℂ) * wζ + (t : ℂ) * w := by push_cast; ring
      rw [heq']
      have hn1 : ‖((1 - t : ℝ) : ℂ) * wζ‖ = (1 - t) * ‖wζ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
      have hn2 : ‖(t : ℂ) * w‖ = t * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc ‖((1 - t : ℝ) : ℂ) * wζ + (t : ℂ) * w‖
          ≤ ‖((1 - t : ℝ) : ℂ) * wζ‖ + ‖(t : ℂ) * w‖ := norm_add_le _ _
        _ = (1 - t) * ‖wζ‖ + t * ‖w‖ := by rw [hn1, hn2]
        _ ≤ (1 - t) * r + t * r := add_le_add (mul_le_mul_of_nonneg_left hwζ_norm.le (by linarith [ht.2]))
            (mul_le_mul_of_nonneg_left hw_norm ht.1)
        _ = r := by ring
    have hseg_dist : ∀ t ∈ Icc (0 : ℝ) 1, ‖wζ + (t : ℂ) * (w - wζ) - ζ‖ ≤ 2 * δ := by
      intro t ht
      have heq' : wζ + (t : ℂ) * (w - wζ) - ζ = ((1 - t : ℝ) : ℂ) * (wζ - ζ) + (t : ℂ) * (w - ζ) := by
        push_cast; ring
      rw [heq']
      have hn1 : ‖((1 - t : ℝ) : ℂ) * (wζ - ζ)‖ = (1 - t) * ‖wζ - ζ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
      have hn2 : ‖(t : ℂ) * (w - ζ)‖ = t * ‖w - ζ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc ‖((1 - t : ℝ) : ℂ) * (wζ - ζ) + (t : ℂ) * (w - ζ)‖
          ≤ ‖((1 - t : ℝ) : ℂ) * (wζ - ζ)‖ + ‖(t : ℂ) * (w - ζ)‖ := norm_add_le _ _
        _ = (1 - t) * ‖wζ - ζ‖ + t * ‖w - ζ‖ := by rw [hn1, hn2]
        _ ≤ (1 - t) * (2 * δ) + t * (2 * δ) :=
            add_le_add (mul_le_mul_of_nonneg_left (by linarith [hwζ_dist, hδ0]) (by linarith [ht.2]))
              (mul_le_mul_of_nonneg_left hw_dist ht.1)
        _ = 2 * δ := by ring
    have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (G' t) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hwn : ‖wζ + (t : ℂ) * (w - wζ)‖ < 1 := (hseg_norm t ht).trans_lt hr_mem.2
      have hlin : HasDerivAt (fun s : ℝ => wζ + (s : ℂ) * (w - wζ)) (w - wζ) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const (w - wζ)).const_add wζ
      refine ((Y_fn_deriv_hasDerivAt d hwn).comp t hlin).congr_deriv ?_
      dsimp [G']; ring
    have hG_cont : ContinuousOn G' (Icc 0 1) :=
      Y_fn_deriv2_seg_continuousOn d wζ (w - wζ) fun t ht => (hseg_norm t ht).trans_lt hr_mem.2
    have hG_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hG_cont.intervalIntegrable_of_Icc zero_le_one)
    have hw_diff : ‖w - wζ‖ ≤ 3 * δ := by
      have heq' : w - wζ = (w - ζ) - (wζ - ζ) := by ring
      rw [heq']
      calc ‖(w - ζ) - (wζ - ζ)‖ ≤ ‖w - ζ‖ + ‖wζ - ζ‖ := norm_sub_le _ _
        _ ≤ 2 * δ + δ := by linarith [hw_dist, hwζ_dist]
        _ = 3 * δ := by ring
    have hle_pt : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖G' t‖ ≤ 6 * C_2 * δ ^ (1 / 4 : ℝ) := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hsn := hseg_norm t ⟨ht.1.le, ht.2⟩
      have hwn : ‖wζ + (t : ℂ) * (w - wζ)‖ < 1 := hsn.trans_lt hr_mem.2
      have h1sn : δ ≤ 1 - ‖wζ + (t : ℂ) * (w - wζ)‖ := by dsimp [r] at hsn; linarith
      have hpow1 : (1 - ‖wζ + (t : ℂ) * (w - wζ)‖) ^ (-(5 / 4 : ℝ)) ≤ δ ^ (-(5 / 4 : ℝ)) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg hδ0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hδ0 _) (Real.rpow_le_rpow hδ0.le h1sn (by norm_num))
      have hpow2 : ‖wζ + (t : ℂ) * (w - wζ) - ζ‖ ^ (1 / 2 : ℝ) ≤ 2 * δ ^ (1 / 2 : ℝ) := by
        calc ‖wζ + (t : ℂ) * (w - wζ) - ζ‖ ^ (1 / 2 : ℝ)
            ≤ (2 * δ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (norm_nonneg _) (hseg_dist t ⟨ht.1.le, ht.2⟩) (by norm_num)
          _ = (2 : ℝ) ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hδ0.le
          _ ≤ 2 * δ ^ (1 / 2 : ℝ) := by gcongr
      have hexp : δ * (δ ^ (-(5 / 4 : ℝ)) * δ ^ (1 / 2 : ℝ)) = δ ^ (1 / 4 : ℝ) := by
        nth_rw 1 [← Real.rpow_one δ]
        rw [← Real.rpow_add hδ0, ← Real.rpow_add hδ0]; norm_num
      dsimp [G']
      rw [norm_mul]
      calc ‖w - wζ‖ * ‖E_fn d (wζ + (t : ℂ) * (w - wζ)) * Y_fn d (wζ + (t : ℂ) * (w - wζ))‖
          ≤ (3 * δ) * (C_2 * (1 - ‖wζ + (t : ℂ) * (w - wζ)‖) ^ (-(5 / 4 : ℝ)) *
              ‖wζ + (t : ℂ) * (w - wζ) - ζ‖ ^ (1 / 2 : ℝ)) :=
            mul_le_mul hw_diff (hYpp_bound _ hwn) (norm_nonneg _) (by positivity)
        _ ≤ (3 * δ) * (C_2 * δ ^ (-(5 / 4 : ℝ)) * (2 * δ ^ (1 / 2 : ℝ))) := by gcongr
        _ = 6 * C_2 * (δ * (δ ^ (-(5 / 4 : ℝ)) * δ ^ (1 / 2 : ℝ))) := by ring
        _ = 6 * C_2 * δ ^ (1 / 4 : ℝ) := by rw [hexp]
    have hnorm_diff : ‖deriv (Y_fn d) w - deriv (Y_fn d) wζ‖ ≤ 6 * C_2 * δ ^ (1 / 4 : ℝ) := by
      have hG0 : G 0 = deriv (Y_fn d) wζ := by dsimp [G]; simp
      have hG1 : G 1 = deriv (Y_fn d) w := by dsimp [G]; simp
      rw [← hG0, ← hG1, ← hG_ftc]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := 6 * C_2 * δ ^ (1 / 4 : ℝ)) hle_pt
    have hwζ_lim : ‖deriv (Y_fn d) wζ - d_lim‖ ≤ 4 * C_2 * δ ^ (1 / 4 : ℝ) := by
      have h1r : 1 - r = δ := by dsimp [r]; ring
      simpa [wζ, h1r] using hderiv_lim r hr_mem
    calc ‖deriv (Y_fn d) w - d_lim‖
        ≤ ‖deriv (Y_fn d) w - deriv (Y_fn d) wζ‖ + ‖deriv (Y_fn d) wζ - d_lim‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 6 * C_2 * δ ^ (1 / 4 : ℝ) + 4 * C_2 * δ ^ (1 / 4 : ℝ) := add_le_add hnorm_diff hwζ_lim
      _ = 10 * C_2 * δ ^ (1 / 4 : ℝ) := by ring
  -- Piece 2: chord from wζ to wz
  have hpiece2 : ‖(Y_fn d wz - Y_fn d wζ) - d_lim * (wz - wζ)‖ ≤ 10 * C_2 * δ ^ (5 / 4 : ℝ) := by
    let G : ℝ → ℂ := fun t => Y_fn d (wζ + (t : ℂ) * (wz - wζ)) - d_lim * ((t : ℂ) * (wz - wζ))
    let G' : ℝ → ℂ := fun t => (wz - wζ) * (deriv (Y_fn d) (wζ + (t : ℂ) * (wz - wζ)) - d_lim)
    have hseg_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖wζ + (t : ℂ) * (wz - wζ)‖ ≤ r := by
      intro t ht
      have heq' : wζ + (t : ℂ) * (wz - wζ) = ((1 - t : ℝ) : ℂ) * wζ + (t : ℂ) * wz := by push_cast; ring
      rw [heq']
      have hn1 : ‖((1 - t : ℝ) : ℂ) * wζ‖ = (1 - t) * ‖wζ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
      have hn2 : ‖(t : ℂ) * wz‖ = t * ‖wz‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc ‖((1 - t : ℝ) : ℂ) * wζ + (t : ℂ) * wz‖
          ≤ ‖((1 - t : ℝ) : ℂ) * wζ‖ + ‖(t : ℂ) * wz‖ := norm_add_le _ _
        _ = (1 - t) * ‖wζ‖ + t * ‖wz‖ := by rw [hn1, hn2]
        _ ≤ (1 - t) * r + t * r := add_le_add (mul_le_mul_of_nonneg_left hwζ_norm.le (by linarith [ht.2]))
            (mul_le_mul_of_nonneg_left hwz_norm ht.1)
        _ = r := by ring
    have hseg_dist : ∀ t ∈ Icc (0 : ℝ) 1, ‖wζ + (t : ℂ) * (wz - wζ) - ζ‖ ≤ 2 * δ := by
      intro t ht
      have heq' : wζ + (t : ℂ) * (wz - wζ) - ζ = ((1 - t : ℝ) : ℂ) * (wζ - ζ) + (t : ℂ) * (wz - ζ) := by
        push_cast; ring
      rw [heq']
      have hn1 : ‖((1 - t : ℝ) : ℂ) * (wζ - ζ)‖ = (1 - t) * ‖wζ - ζ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
      have hn2 : ‖(t : ℂ) * (wz - ζ)‖ = t * ‖wz - ζ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc ‖((1 - t : ℝ) : ℂ) * (wζ - ζ) + (t : ℂ) * (wz - ζ)‖
          ≤ ‖((1 - t : ℝ) : ℂ) * (wζ - ζ)‖ + ‖(t : ℂ) * (wz - ζ)‖ := norm_add_le _ _
        _ = (1 - t) * ‖wζ - ζ‖ + t * ‖wz - ζ‖ := by rw [hn1, hn2]
        _ ≤ (1 - t) * (2 * δ) + t * (2 * δ) :=
            add_le_add (mul_le_mul_of_nonneg_left (by linarith [hwζ_dist, hδ0]) (by linarith [ht.2]))
              (mul_le_mul_of_nonneg_left hwz_dist ht.1)
        _ = 2 * δ := by ring
    have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (G' t) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hwn : ‖wζ + (t : ℂ) * (wz - wζ)‖ < 1 := (hseg_norm t ht).trans_lt hr_mem.2
      have hlin1 : HasDerivAt (fun s : ℝ => wζ + (s : ℂ) * (wz - wζ)) (wz - wζ) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const (wz - wζ)).const_add wζ
      have hlin2 : HasDerivAt (fun s : ℝ => (s : ℂ) * (wz - wζ)) (wz - wζ) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt).mul_const (wz - wζ)
      refine (((Y_fn_hasDerivAt d hwn).comp t hlin1).sub (hlin2.const_mul d_lim)).congr_deriv ?_
      dsimp [G']; rw [Y_fn_deriv_eq d hwn]; ring
    have hG_cont : ContinuousOn G' (Icc 0 1) := by
      have h1 := (Y_fn_deriv_seg_continuousOn d wζ (wz - wζ) fun t ht => (hseg_norm t ht).trans_lt hr_mem.2).sub
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (wz - wζ) * d_lim) (Icc 0 1))
      refine h1.congr fun t _ => ?_
      dsimp [G']; ring
    have hG_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hG_cont.intervalIntegrable_of_Icc zero_le_one)
    have hG0 : G 0 = Y_fn d wζ := by dsimp [G]; simp
    have hG1 : G 1 = Y_fn d wz - d_lim * (wz - wζ) := by dsimp [G]; simp
    have hle_pt : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖G' t‖ ≤ 10 * C_2 * δ ^ (5 / 4 : ℝ) := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hbd := hchord_deriv (wζ + (t : ℂ) * (wz - wζ))
        (hseg_norm t ⟨ht.1.le, ht.2⟩) (hseg_dist t ⟨ht.1.le, ht.2⟩)
      have hexp : δ * δ ^ (1 / 4 : ℝ) = δ ^ (5 / 4 : ℝ) := by
        nth_rw 1 [← Real.rpow_one δ]; rw [← Real.rpow_add hδ0]; norm_num
      dsimp [G']; rw [norm_mul]
      calc ‖wz - wζ‖ * ‖deriv (Y_fn d) (wζ + (t : ℂ) * (wz - wζ)) - d_lim‖
          ≤ δ * (10 * C_2 * δ ^ (1 / 4 : ℝ)) := mul_le_mul hwz_wζ hbd (norm_nonneg _) hδ0.le
        _ = 10 * C_2 * (δ * δ ^ (1 / 4 : ℝ)) := by ring
        _ = 10 * C_2 * δ ^ (5 / 4 : ℝ) := by rw [hexp]
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := 10 * C_2 * δ ^ (5 / 4 : ℝ)) hle_pt
    have heq_sub : (Y_fn d wz - Y_fn d wζ) - d_lim * (wz - wζ) = G 1 - G 0 := by rw [hG0, hG1]; ring
    rw [heq_sub, ← hG_ftc]
    simpa using hnorm_int
  -- Piece 3: radial from wz to z
  have hpiece3 : ‖(Y_fn d z - Y_fn d wz) - d_lim * (z - wz)‖ ≤ (62 / 3) * C_2 * δ ^ (5 / 4 : ℝ) := by
    have hwz_lim : ‖deriv (Y_fn d) wz - d_lim‖ ≤ 10 * C_2 * δ ^ (1 / 4 : ℝ) :=
      hchord_deriv wz hwz_norm hwz_dist
    have hs_deriv : ∀ s ∈ Ico r 1,
        ‖deriv (Y_fn d) ((s : ℂ) * z) - d_lim‖ ≤
          10 * C_2 * δ ^ (1 / 4 : ℝ) + 8 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - s) ^ (-(1 / 4 : ℝ)) := by
      intro s hs
      let G : ℝ → ℂ := fun t => deriv (Y_fn d) ((t : ℂ) * z)
      let G' : ℝ → ℂ := fun t => z * (E_fn d ((t : ℂ) * z) * Y_fn d ((t : ℂ) * z))
      have hseg : ∀ t ∈ Icc r s, ‖(0 : ℂ) + (t : ℂ) * z‖ < 1 := by
        intro t ht
        rw [zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_mem.1.trans ht.1)]
        calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (ht.2.trans hs.2.le) (norm_nonneg _)
          _ < 1 := by linarith
      have hG_deriv : ∀ t ∈ Set.uIcc r s, HasDerivAt G (G' t) t := by
        intro t ht
        rw [Set.uIcc_of_le hs.1] at ht
        have htn : ‖(t : ℂ) * z‖ < 1 := by simpa using hseg t ht
        have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z t := by
          simpa using (Complex.ofRealCLM.hasDerivAt).mul_const z
        refine ((Y_fn_deriv_hasDerivAt d htn).comp t hlin).congr_deriv ?_
        dsimp [G']; ring
      have hG_cont : ContinuousOn G' (Icc r s) := by
        simpa [G'] using Y_fn_deriv2_seg_continuousOn d 0 z hseg
      have hG_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hG_cont.intervalIntegrable_of_Icc hs.1)
      have hle_pt : ∀ t ∈ Ioc r s, ‖G' t‖ ≤ 2 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - t) ^ (-(5 / 4 : ℝ)) := by
        intro t ht
        have ht_nn : 0 ≤ t := hr_mem.1.trans ht.1.le
        have h1t : 0 < 1 - t := by linarith [ht.2, hs.2]
        have htz_le : ‖(t : ℂ) * z‖ ≤ t := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn]
          exact mul_le_of_le_one_right ht_nn hz.le
        have htn : ‖(t : ℂ) * z‖ < 1 := htz_le.trans_lt (ht.2.trans_lt hs.2)
        have hpow1 : (1 - ‖(t : ℂ) * z‖) ^ (-(5 / 4 : ℝ)) ≤ (1 - t) ^ (-(5 / 4 : ℝ)) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_neg h1t.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos h1t _) (Real.rpow_le_rpow h1t.le (by linarith) (by norm_num))
        have htz_dist : ‖(t : ℂ) * z - ζ‖ ≤ 2 * δ := by
          have heq' : (t : ℂ) * z - ζ = -((1 - t : ℝ) : ℂ) * z + (z - ζ) := by push_cast; ring
          rw [heq']
          have h1tr : 1 - t ≤ 1 - r := by linarith [ht.1]
          have h1r0 : 0 ≤ 1 - r := by dsimp [r]; linarith [hr_mem.2]
          calc ‖-((1 - t : ℝ) : ℂ) * z + (z - ζ)‖
              ≤ ‖-((1 - t : ℝ) : ℂ) * z‖ + ‖z - ζ‖ := norm_add_le _ _
            _ = (1 - t) * ‖z‖ + δ := by
                rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h1t.le]
            _ ≤ (1 - r) * 1 + δ := add_le_add (mul_le_mul h1tr hz.le (norm_nonneg _) h1r0) le_rfl
            _ = 2 * δ := by dsimp [r]; ring
        have hpow2 : ‖(t : ℂ) * z - ζ‖ ^ (1 / 2 : ℝ) ≤ 2 * δ ^ (1 / 2 : ℝ) := by
          calc ‖(t : ℂ) * z - ζ‖ ^ (1 / 2 : ℝ)
              ≤ (2 * δ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) htz_dist (by norm_num)
            _ = (2 : ℝ) ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hδ0.le
            _ ≤ 2 * δ ^ (1 / 2 : ℝ) := by gcongr
        dsimp [G']; rw [norm_mul]
        calc ‖z‖ * ‖E_fn d ((t : ℂ) * z) * Y_fn d ((t : ℂ) * z)‖
            ≤ 1 * (C_2 * (1 - ‖(t : ℂ) * z‖) ^ (-(5 / 4 : ℝ)) * ‖(t : ℂ) * z - ζ‖ ^ (1 / 2 : ℝ)) :=
              mul_le_mul hz.le (hYpp_bound _ htn) (norm_nonneg _) zero_le_one
          _ ≤ 1 * (C_2 * (1 - t) ^ (-(5 / 4 : ℝ)) * (2 * δ ^ (1 / 2 : ℝ))) := by gcongr
          _ = 2 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - t) ^ (-(5 / 4 : ℝ)) := by ring
      have hcont_rhs : ContinuousOn (fun t : ℝ => 2 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - t) ^ (-(5 / 4 : ℝ))) (Icc r s) := by
        intro t ht
        have h1t : 0 < 1 - t := by linarith [ht.2, hs.2]
        exact (continuousAt_const.mul ((Continuous.sub continuous_const continuous_id).continuousAt.rpow
          continuousAt_const (Or.inl h1t.ne'))).continuousWithinAt
      have hnorm_int : ‖∫ t in r..s, G' t‖ ≤
          ∫ t in r..s, 2 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - t) ^ (-(5 / 4 : ℝ)) :=
        intervalIntegral.norm_integral_le_of_norm_le hs.1
          (Eventually.of_forall hle_pt) (hcont_rhs.intervalIntegrable_of_Icc hs.1)
      have hint_rpow := integral_one_sub_rpow (p := -(5 / 4 : ℝ)) hs.1 hs.2 (by norm_num)
      have h1r_nn : 0 ≤ (1 - r) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith [hr_mem.2]) _
      have hdiff_s : ‖deriv (Y_fn d) ((s : ℂ) * z) - deriv (Y_fn d) wz‖ ≤
          8 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - s) ^ (-(1 / 4 : ℝ)) := by
        have hG0 : G r = deriv (Y_fn d) wz := rfl
        have hG1 : G s = deriv (Y_fn d) ((s : ℂ) * z) := rfl
        rw [← hG0, ← hG1, ← hG_ftc]
        calc ‖∫ t in r..s, G' t‖
            ≤ ∫ t in r..s, 2 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - t) ^ (-(5 / 4 : ℝ)) := hnorm_int
          _ = 8 * C_2 * δ ^ (1 / 2 : ℝ) * ((1 - s) ^ (-(1 / 4 : ℝ)) - (1 - r) ^ (-(1 / 4 : ℝ))) := by
              rw [intervalIntegral.integral_const_mul, hint_rpow]; norm_num; ring
          _ ≤ 8 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - s) ^ (-(1 / 4 : ℝ)) := by
              have hc : 0 ≤ 8 * C_2 * δ ^ (1 / 2 : ℝ) := by positivity
              nlinarith
      calc ‖deriv (Y_fn d) ((s : ℂ) * z) - d_lim‖
          ≤ ‖deriv (Y_fn d) ((s : ℂ) * z) - deriv (Y_fn d) wz‖ + ‖deriv (Y_fn d) wz - d_lim‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 8 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - s) ^ (-(1 / 4 : ℝ)) + 10 * C_2 * δ ^ (1 / 4 : ℝ) :=
            add_le_add hdiff_s hwz_lim
        _ = 10 * C_2 * δ ^ (1 / 4 : ℝ) + 8 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - s) ^ (-(1 / 4 : ℝ)) := by ring
    let H : ℝ → ℂ := fun s => Y_fn d ((s : ℂ) * z) - Y_fn d wz - d_lim * ((s : ℂ) * z - wz)
    let H' : ℝ → ℂ := fun s => z * (deriv (Y_fn d) ((s : ℂ) * z) - d_lim)
    have hη_le : ∀ η ∈ Ioo (0 : ℝ) δ, ‖H (1 - η)‖ ≤ (62 / 3) * C_2 * δ ^ (5 / 4 : ℝ) := by
      intro η hη
      have hrη : r ≤ 1 - η := by dsimp [r]; linarith [hη.2]
      have hseg : ∀ s ∈ Icc r (1 - η), ‖(0 : ℂ) + (s : ℂ) * z‖ < 1 := by
        intro s hs
        rw [zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_mem.1.trans hs.1)]
        calc s * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith [hs.2, hη.1]) (norm_nonneg _)
          _ < 1 := by linarith
      have hH_deriv : ∀ s ∈ Set.uIcc r (1 - η), HasDerivAt H (H' s) s := by
        intro s hs
        rw [Set.uIcc_of_le hrη] at hs
        have hsn : ‖(s : ℂ) * z‖ < 1 := by simpa using hseg s hs
        have hlin1 : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z s := by
          simpa using (Complex.ofRealCLM.hasDerivAt).mul_const z
        have hlin2 : HasDerivAt (fun x : ℝ => (x : ℂ) * z - wz) z s := by
          simpa using hlin1.sub_const wz
        refine (((Y_fn_hasDerivAt d hsn).comp s hlin1).sub_const (Y_fn d wz) |>.sub
          (hlin2.const_mul d_lim)).congr_deriv ?_
        dsimp [H']; rw [Y_fn_deriv_eq d hsn]; ring
      have hH_cont : ContinuousOn H' (Icc r (1 - η)) := by
        have h1 := (Y_fn_deriv_seg_continuousOn d 0 z hseg).sub
          (continuousOn_const : ContinuousOn (fun _ : ℝ => z * d_lim) (Icc r (1 - η)))
        refine h1.congr fun s _ => ?_
        dsimp [H']; ring
      have hH_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hH_cont.intervalIntegrable_of_Icc hrη)
      have hH0 : H r = 0 := by dsimp [H, wz]; ring
      have hH_eq : H (1 - η) = ∫ s in r..(1 - η), H' s := by rw [hH_ftc, hH0, sub_zero]
      have hle_pt : ∀ s ∈ Ioc r (1 - η),
          ‖H' s‖ ≤ 10 * C_2 * δ ^ (1 / 4 : ℝ) + 8 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - s) ^ (-(1 / 4 : ℝ)) := by
        intro s hs
        dsimp [H']; rw [norm_mul]
        have hbd := hs_deriv s ⟨hs.1.le, by linarith [hs.2, hη.1]⟩
        calc ‖z‖ * ‖deriv (Y_fn d) ((s : ℂ) * z) - d_lim‖
            ≤ 1 * (10 * C_2 * δ ^ (1 / 4 : ℝ) + 8 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - s) ^ (-(1 / 4 : ℝ))) :=
              mul_le_mul hz.le hbd (norm_nonneg _) zero_le_one
          _ = 10 * C_2 * δ ^ (1 / 4 : ℝ) + 8 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - s) ^ (-(1 / 4 : ℝ)) := by ring
      have hcont_rhs : ContinuousOn
          (fun s : ℝ => 10 * C_2 * δ ^ (1 / 4 : ℝ) + 8 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - s) ^ (-(1 / 4 : ℝ)))
          (Icc r (1 - η)) := by
        intro s hs
        have h1s : 0 < 1 - s := by linarith [hs.2, hη.1]
        exact (continuousAt_const.add (continuousAt_const.mul
          ((Continuous.sub continuous_const continuous_id).continuousAt.rpow
            continuousAt_const (Or.inl h1s.ne')))).continuousWithinAt
      have hnorm_int : ‖∫ s in r..(1 - η), H' s‖ ≤
          ∫ s in r..(1 - η), (10 * C_2 * δ ^ (1 / 4 : ℝ) +
            8 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - s) ^ (-(1 / 4 : ℝ))) :=
        intervalIntegral.norm_integral_le_of_norm_le hrη
          (Eventually.of_forall hle_pt) (hcont_rhs.intervalIntegrable_of_Icc hrη)
      have hint_rpow := integral_one_sub_rpow (p := -(1 / 4 : ℝ)) hrη (by linarith [hη.1]) (by norm_num)
      have h1η : 1 - (1 - η) = η := by ring
      have h1r : 1 - r = δ := by dsimp [r]; ring
      rw [h1η, h1r] at hint_rpow
      have hcont1 : ContinuousOn (fun _ : ℝ => 10 * C_2 * δ ^ (1 / 4 : ℝ)) (Icc r (1 - η)) := continuousOn_const
      have hcont2 : ContinuousOn (fun s : ℝ => 8 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - s) ^ (-(1 / 4 : ℝ))) (Icc r (1 - η)) := by
        intro s hs
        have h1s : 0 < 1 - s := by linarith [hs.2, hη.1]
        exact (continuousAt_const.mul ((Continuous.sub continuous_const continuous_id).continuousAt.rpow
          continuousAt_const (Or.inl h1s.ne'))).continuousWithinAt
      have hexp1 : δ ^ (1 / 4 : ℝ) * δ = δ ^ (5 / 4 : ℝ) := by
        nth_rw 2 [← Real.rpow_one δ]; rw [← Real.rpow_add hδ0]; norm_num
      have hexp2 : δ ^ (1 / 2 : ℝ) * δ ^ (3 / 4 : ℝ) = δ ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_add hδ0]; norm_num
      have hη_pow : 0 ≤ η ^ (3 / 4 : ℝ) := Real.rpow_nonneg hη.1.le _
      rw [hH_eq]
      calc ‖∫ s in r..(1 - η), H' s‖
          ≤ ∫ s in r..(1 - η), (10 * C_2 * δ ^ (1 / 4 : ℝ) +
              8 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - s) ^ (-(1 / 4 : ℝ))) := hnorm_int
        _ = (∫ s in r..(1 - η), 10 * C_2 * δ ^ (1 / 4 : ℝ)) +
              ∫ s in r..(1 - η), 8 * C_2 * δ ^ (1 / 2 : ℝ) * (1 - s) ^ (-(1 / 4 : ℝ)) :=
            intervalIntegral.integral_add (hcont1.intervalIntegrable_of_Icc hrη) (hcont2.intervalIntegrable_of_Icc hrη)
        _ = 10 * C_2 * δ ^ (1 / 4 : ℝ) * (1 - η - r) +
              8 * C_2 * δ ^ (1 / 2 : ℝ) * ((4 / 3) * (δ ^ (3 / 4 : ℝ) - η ^ (3 / 4 : ℝ))) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, hint_rpow]
            norm_num; ring
        _ ≤ 10 * C_2 * (δ ^ (1 / 4 : ℝ) * δ) + (32 / 3) * C_2 * (δ ^ (1 / 2 : ℝ) * δ ^ (3 / 4 : ℝ)) := by
            have h1ηr : 1 - η - r ≤ δ := by dsimp [r]; linarith [hη.1]
            have hc1 : 0 ≤ 10 * C_2 * δ ^ (1 / 4 : ℝ) := by positivity
            have hc2 : 0 ≤ 8 * C_2 * δ ^ (1 / 2 : ℝ) := by positivity
            nlinarith
        _ = (62 / 3) * C_2 * δ ^ (5 / 4 : ℝ) := by rw [hexp1, hexp2]; ring
    have hlim_H : Tendsto (fun η : ℝ => ‖H (1 - η)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖H 1‖) := by
      have hY_t : Tendsto (fun η : ℝ => Y_fn d (((1 - η : ℝ) : ℂ) * z)) (𝓝[>] (0 : ℝ)) (𝓝 (Y_fn d z)) := by
        have hc : Continuous (fun η : ℝ => ((1 - η : ℝ) : ℂ) * z) :=
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul_const z
        have hlin_t : Tendsto (fun η : ℝ => ((1 - η : ℝ) : ℂ) * z) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        exact (Y_fn_hasDerivAt d hz).continuousAt.tendsto.comp hlin_t
      have hlin_t : Tendsto (fun η : ℝ => d_lim * (((1 - η : ℝ) : ℂ) * z - wz)) (𝓝[>] (0 : ℝ))
          (𝓝 (d_lim * (z - wz))) := by
        have hc : Continuous (fun η : ℝ => d_lim * (((1 - η : ℝ) : ℂ) * z - wz)) :=
          continuous_const.mul (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul_const z).sub continuous_const)
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hHt : Tendsto (fun η : ℝ => H (1 - η)) (𝓝[>] (0 : ℝ)) (𝓝 (H 1)) := by
        simpa [H] using (hY_t.sub tendsto_const_nhds).sub hlin_t
      exact hHt.norm
    have hf_pos : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), (0 : ℝ) < η := self_mem_nhdsWithin
    have hf_lt : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), η < δ :=
      eventually_nhdsWithin_iff.mpr (eventually_of_mem (Iio_mem_nhds hδ0) fun η hη _ => hη)
    have hfreq : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) δ := hf_pos.and hf_lt
    have hres := le_of_tendsto hlim_H (hfreq.mono fun η hη => hη_le η hη)
    simpa [H] using hres
  have hsum : Y_fn d z - d_lim * (z - ζ) =
      (Y_fn d wζ - d_lim * (wζ - ζ)) +
        ((Y_fn d wz - Y_fn d wζ) - d_lim * (wz - wζ)) +
        ((Y_fn d z - Y_fn d wz) - d_lim * (z - wz)) := by ring
  rw [hsum]
  calc ‖(Y_fn d wζ - d_lim * (wζ - ζ)) +
          ((Y_fn d wz - Y_fn d wζ) - d_lim * (wz - wζ)) +
          ((Y_fn d z - Y_fn d wz) - d_lim * (z - wz))‖
      ≤ ‖Y_fn d wζ - d_lim * (wζ - ζ)‖ +
          ‖(Y_fn d wz - Y_fn d wζ) - d_lim * (wz - wζ)‖ +
          ‖(Y_fn d z - Y_fn d wz) - d_lim * (z - wz)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (16 / 5) * C_2 * δ ^ (5 / 4 : ℝ) + 10 * C_2 * δ ^ (5 / 4 : ℝ) +
          (62 / 3) * C_2 * δ ^ (5 / 4 : ℝ) := add_le_add (add_le_add hpiece1 hpiece2) hpiece3
    _ ≤ 34 * C_2 * δ ^ (5 / 4 : ℝ) := by
        have hδ54 : 0 ≤ δ ^ (5 / 4 : ℝ) := Real.rpow_nonneg hδ0.le _
        nlinarith [hC2_pos]

private lemma boundary_zero_expansion (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hYζ : Y_cl d ζ = 0) :
    ∃ d_lim : ℂ, ∃ C_lin : ℝ, d_lim ≠ 0 ∧ 0 < C_lin ∧
      (∀ r ∈ Ico (0 : ℝ) 1,
        ‖deriv (Y_fn d) ((r : ℂ) * ζ) - d_lim‖ ≤ C_lin * (1 - r) ^ (1 / 4 : ℝ)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        ‖Y_cl d z - d_lim * (z - ζ)‖ ≤ C_lin * ‖z - ζ‖ ^ (5 / 4 : ℝ)) := by
  obtain ⟨M_Y, hM_pos, hM⟩ := Y_cl_bdd d
  obtain ⟨C_E, C_L, C_H, hCE_pos, hCL_pos, hCH_pos, hE_rpow, hYpp_bound, hrad_diff⟩ :=
    radial_deriv_diff_bound d hζ hYζ
  let C_2 : ℝ := C_E * C_L * C_H
  have hC2_pos : 0 < C_2 := by positivity
  obtain ⟨d_lim, hderiv_lim⟩ := radial_deriv_limit_exists d ζ hC2_pos hrad_diff
  have hd_ne : d_lim ≠ 0 :=
    radial_deriv_limit_ne_zero d hζ hYζ hCE_pos hCL_pos hC2_pos hE_rpow hderiv_lim
  have hexp_ball := boundary_zero_expansion_ball d hζ hYζ hC2_pos hYpp_bound hderiv_lim
  let C_big : ℝ := (M_Y + 2 * ‖d_lim‖) * 2 ^ (5 / 4 : ℝ)
  let C_lin : ℝ := max (4 * C_2) (max (34 * C_2) C_big)
  refine ⟨d_lim, C_lin, hd_ne, by positivity, fun r hr => ?_, fun z hz => ?_⟩
  · exact (hderiv_lim r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by linarith [hr.2]) _))
  · rw [mem_closedBall_zero_iff] at hz
    by_cases hδ : ‖z - ζ‖ < 1 / 2
    · have htend_lhs : Tendsto (fun s : ℝ => ‖Y_cl d ((s : ℂ) * z) - d_lim * ((s : ℂ) * z - ζ)‖)
          (𝓝[<] (1 : ℝ)) (𝓝 ‖Y_cl d z - d_lim * (z - ζ)‖) := by
        have h1 : Tendsto (fun s : ℝ => (s : ℂ) * z) (𝓝[<] (1 : ℝ)) (𝓝[closedBall (0 : ℂ) 1] z) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa using ((Complex.continuous_ofReal.mul_const z).tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
          have h1pos : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) < s :=
            eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
              fun s hs _ => hs)
          have h1lt : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), s < 1 := (self_mem_nhdsWithin : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), s < 1)
          filter_upwards [h1pos, h1lt] with s hs0 hs1
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
          exact mul_le_one₀ hs1.le (norm_nonneg _) hz
        have hY_t : Tendsto (fun s : ℝ => Y_cl d ((s : ℂ) * z)) (𝓝[<] (1 : ℝ)) (𝓝 (Y_cl d z)) :=
          (Y_cl_continuousOn d z (mem_closedBall_zero_iff.mpr hz)).tendsto.comp h1
        have hlin_t : Tendsto (fun s : ℝ => d_lim * ((s : ℂ) * z - ζ)) (𝓝[<] (1 : ℝ)) (𝓝 (d_lim * (z - ζ))) := by
          have hc : Continuous (fun s : ℝ => d_lim * ((s : ℂ) * z - ζ)) :=
            continuous_const.mul ((Complex.continuous_ofReal.mul_const z).sub continuous_const)
          simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
        exact (hY_t.sub hlin_t).norm
      have htend_rhs : Tendsto (fun s : ℝ => 34 * C_2 * ‖(s : ℂ) * z - ζ‖ ^ (5 / 4 : ℝ))
          (𝓝[<] (1 : ℝ)) (𝓝 (34 * C_2 * ‖z - ζ‖ ^ (5 / 4 : ℝ))) := by
        have hlin_t : Tendsto (fun s : ℝ => (s : ℂ) * z - ζ) (𝓝[<] (1 : ℝ)) (𝓝 (z - ζ)) := by
          have hc : Continuous (fun s : ℝ => (s : ℂ) * z - ζ) :=
            (Complex.continuous_ofReal.mul_const z).sub continuous_const
          simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
        have hrp : Tendsto (fun x : ℝ => x ^ (5 / 4 : ℝ)) (𝓝 ‖z - ζ‖) (𝓝 (‖z - ζ‖ ^ (5 / 4 : ℝ))) :=
          (Real.continuousAt_rpow_const ‖z - ζ‖ (5 / 4 : ℝ) (Or.inr (by norm_num))).tendsto
        exact (hrp.comp hlin_t.norm).const_mul (34 * C_2)
      have hfreq : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ),
          ‖Y_cl d ((s : ℂ) * z) - d_lim * ((s : ℂ) * z - ζ)‖ ≤ 34 * C_2 * ‖(s : ℂ) * z - ζ‖ ^ (5 / 4 : ℝ) := by
        have h1pos : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) < s :=
          eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
            fun s hs _ => hs)
        have h1lt : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), s < 1 := (self_mem_nhdsWithin : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), s < 1)
        have h1near : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), ‖(s : ℂ) * z - ζ‖ < 1 / 2 := by
          have hlin_t : Tendsto (fun s : ℝ => ‖(s : ℂ) * z - ζ‖) (𝓝[<] (1 : ℝ)) (𝓝 ‖z - ζ‖) := by
            have hc : Continuous (fun s : ℝ => (s : ℂ) * z - ζ) :=
              (Complex.continuous_ofReal.mul_const z).sub continuous_const
            simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds |>.norm
          exact hlin_t.eventually (Iio_mem_nhds hδ)
        filter_upwards [h1pos, h1lt, h1near] with s hs0 hs1 hsn_lt
        have hs_ball : (s : ℂ) * z ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
          calc s * ‖z‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hz hs0.le
            _ = s := mul_one s
            _ < 1 := hs1
        rw [Y_cl_eq_Y_fn d (mem_ball_zero_iff.mp hs_ball)]
        exact hexp_ball ((s : ℂ) * z) hs_ball hsn_lt
      have hle_lim : ‖Y_cl d z - d_lim * (z - ζ)‖ ≤ 34 * C_2 * ‖z - ζ‖ ^ (5 / 4 : ℝ) :=
        le_of_tendsto_of_tendsto htend_lhs htend_rhs hfreq
      exact hle_lim.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Real.rpow_nonneg (norm_nonneg _) _))
    · push Not at hδ
      have hdist_le2 : ‖z - ζ‖ ≤ 2 := by
        calc ‖z - ζ‖ ≤ ‖z‖ + ‖ζ‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add hz hζ.le
          _ = 2 := by norm_num
      have hpow1 : 1 ≤ 2 ^ (5 / 4 : ℝ) * ‖z - ζ‖ ^ (5 / 4 : ℝ) := by
        have h1 : (1 / 2 : ℝ) ^ (5 / 4 : ℝ) ≤ ‖z - ζ‖ ^ (5 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hδ (by norm_num)
        have h2 : 2 ^ (5 / 4 : ℝ) * (1 / 2 : ℝ) ^ (5 / 4 : ℝ) = 1 := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        calc (1 : ℝ) = 2 ^ (5 / 4 : ℝ) * (1 / 2 : ℝ) ^ (5 / 4 : ℝ) := h2.symm
          _ ≤ 2 ^ (5 / 4 : ℝ) * ‖z - ζ‖ ^ (5 / 4 : ℝ) := by gcongr
      calc ‖Y_cl d z - d_lim * (z - ζ)‖
          ≤ ‖Y_cl d z‖ + ‖d_lim * (z - ζ)‖ := norm_sub_le _ _
        _ ≤ M_Y + ‖d_lim‖ * 2 := by
            rw [norm_mul]
            exact add_le_add (hM z (mem_closedBall_zero_iff.mpr hz))
              (mul_le_mul_of_nonneg_left hdist_le2 (norm_nonneg _))
        _ = (M_Y + 2 * ‖d_lim‖) * 1 := by ring
        _ ≤ (M_Y + 2 * ‖d_lim‖) * (2 ^ (5 / 4 : ℝ) * ‖z - ζ‖ ^ (5 / 4 : ℝ)) := by gcongr
        _ = C_big * ‖z - ζ‖ ^ (5 / 4 : ℝ) := by dsimp [C_big]; ring
        _ ≤ C_lin * ‖z - ζ‖ ^ (5 / 4 : ℝ) := by
            gcongr; exact (le_max_right _ _).trans (le_max_right _ _)

/-! ## Section 4: Exclusion of competing boundary zeros and global lower bound |Y(z)| >= c |1 - z| -/

private lemma radial_A_limit_at_boundary_zero (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hYζ : Y_cl d ζ = 0) :
    Tendsto (fun r : ℝ => ζ * A_fn d ((r : ℂ) * ζ) * ((1 - r : ℝ) : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  obtain ⟨d_lim, C_lin, hd_ne, hClin_pos, hderiv_lim, hexp⟩ := boundary_zero_expansion d hζ hYζ
  have hderiv_t : Tendsto (fun r : ℝ => -deriv (Y_fn d) ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ)) (𝓝 (-d_lim)) := by
    have hbd : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ),
        ‖deriv (Y_fn d) ((r : ℂ) * ζ) - d_lim‖ ≤ C_lin * (1 - r) ^ (1 / 4 : ℝ) := by
      have h0 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ r :=
        eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
          fun r hr _ => hr.le)
      have h1 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1 := (self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)
      filter_upwards [h0, h1] with r hr0 hr1
      exact hderiv_lim r ⟨hr0, hr1⟩
    have hpow : Tendsto (fun r : ℝ => C_lin * (1 - r) ^ (1 / 4 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => (1 - r) ^ (1 / 4 : ℝ)) :=
        (continuous_const.sub continuous_id).rpow continuous_const fun _ => Or.inr (by norm_num)
      have ht := (hc.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
      rw [sub_self, Real.zero_rpow (by norm_num)] at ht
      simpa using ht.const_mul C_lin
    have hdiff0 : Tendsto (fun r : ℝ => ‖deriv (Y_fn d) ((r : ℂ) * ζ) - d_lim‖) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
        (Eventually.of_forall fun _ => norm_nonneg _) hbd
    have ht_lim : Tendsto (fun r : ℝ => deriv (Y_fn d) ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ)) (𝓝 d_lim) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hdiff0
    exact ht_lim.neg
  have hY_quot_t : Tendsto (fun r : ℝ => Y_fn d ((r : ℂ) * ζ) / (((1 - r : ℝ) : ℂ) * ζ))
      (𝓝[<] (1 : ℝ)) (𝓝 (-d_lim)) := by
    have hbd : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ),
        ‖Y_fn d ((r : ℂ) * ζ) / (((1 - r : ℝ) : ℂ) * ζ) - (-d_lim)‖ ≤ C_lin * (1 - r) ^ (1 / 4 : ℝ) := by
      have h0 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ r :=
        eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
          fun r hr _ => hr.le)
      have h1 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1 := (self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)
      filter_upwards [h0, h1] with r hr0 hr1
      have h1r : 0 < 1 - r := by linarith
      have hrn : ‖(r : ℂ) * ζ‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hζ, mul_one]; exact hr1
      have hden : ((1 - r : ℝ) : ℂ) * ζ ≠ 0 := by
        apply mul_ne_zero
        · exact Complex.ofReal_ne_zero.mpr h1r.ne'
        · intro hz0; rw [hz0, norm_zero] at hζ; norm_num at hζ
      have heq_num : Y_fn d ((r : ℂ) * ζ) / (((1 - r : ℝ) : ℂ) * ζ) - (-d_lim) =
          (Y_cl d ((r : ℂ) * ζ) - d_lim * ((r : ℂ) * ζ - ζ)) / (((1 - r : ℝ) : ℂ) * ζ) := by
        rw [Y_cl_eq_Y_fn d hrn]
        have hdiff_id : (r : ℂ) * ζ - ζ = -(((1 - r : ℝ) : ℂ) * ζ) := by push_cast; ring
        have h1r_c : ((1 - r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1r.ne'
        have hζ_ne : ζ ≠ 0 := by intro hz0; rw [hz0, norm_zero] at hζ; norm_num at hζ
        rw [hdiff_id]
        field_simp [h1r_c, hζ_ne]
      have hnorm_den : ‖((1 - r : ℝ) : ℂ) * ζ‖ = 1 - r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r.le, hζ, mul_one]
      have hdist_r : ‖(r : ℂ) * ζ - ζ‖ = 1 - r := by
        have hdiff_id : (r : ℂ) * ζ - ζ = -((1 - r : ℝ) : ℂ) * ζ := by push_cast; ring
        rw [hdiff_id, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h1r.le, hζ, mul_one]
      have hexp_r := hexp ((r : ℂ) * ζ) (mem_closedBall_zero_iff.mpr hrn.le)
      rw [hdist_r] at hexp_r
      have hpow_div : (1 - r) ^ (5 / 4 : ℝ) / (1 - r) = (1 - r) ^ (1 / 4 : ℝ) := by
        nth_rw 2 [← Real.rpow_one (1 - r)]
        rw [← Real.rpow_sub h1r]
        norm_num
      rw [heq_num, norm_div, hnorm_den]
      calc ‖Y_cl d ((r : ℂ) * ζ) - d_lim * ((r : ℂ) * ζ - ζ)‖ / (1 - r)
          ≤ (C_lin * (1 - r) ^ (5 / 4 : ℝ)) / (1 - r) := div_le_div_of_nonneg_right hexp_r h1r.le
        _ = C_lin * ((1 - r) ^ (5 / 4 : ℝ) / (1 - r)) := by ring
        _ = C_lin * (1 - r) ^ (1 / 4 : ℝ) := by rw [hpow_div]
    have hpow : Tendsto (fun r : ℝ => C_lin * (1 - r) ^ (1 / 4 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => (1 - r) ^ (1 / 4 : ℝ)) :=
        (continuous_const.sub continuous_id).rpow continuous_const fun _ => Or.inr (by norm_num)
      have ht := (hc.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
      rw [sub_self, Real.zero_rpow (by norm_num)] at ht
      simpa using ht.const_mul C_lin
    have hdiff0 : Tendsto (fun r : ℝ => ‖Y_fn d ((r : ℂ) * ζ) / (((1 - r : ℝ) : ℂ) * ζ) - (-d_lim)‖)
        (𝓝[<] (1 : ℝ)) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
        (Eventually.of_forall fun _ => norm_nonneg _) hbd
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hdiff0
  have hdiv_t : Tendsto (fun r : ℝ => (-deriv (Y_fn d) ((r : ℂ) * ζ)) /
      (Y_fn d ((r : ℂ) * ζ) / (((1 - r : ℝ) : ℂ) * ζ))) (𝓝[<] (1 : ℝ)) (𝓝 ((-d_lim) / (-d_lim))) :=
    hderiv_t.div hY_quot_t (neg_ne_zero.mpr hd_ne)
  rw [div_self (neg_ne_zero.mpr hd_ne)] at hdiv_t
  refine hdiv_t.congr' ?_
  have h0 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ r :=
    eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
      fun r hr _ => hr.le)
  have h1 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1 := (self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)
  filter_upwards [h0, h1] with r hr0 hr1
  have h1r : 0 < 1 - r := by linarith
  have hrn : ‖(r : ℂ) * ζ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hζ, mul_one]; exact hr1
  have hYn : Y_fn d ((r : ℂ) * ζ) ≠ 0 := Y_fn_ne_zero d _
  have hden : ((1 - r : ℝ) : ℂ) * ζ ≠ 0 := by
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr h1r.ne')
    intro hz0; rw [hz0, norm_zero] at hζ; norm_num at hζ
  rw [Y_fn_deriv_eq d hrn]
  field_simp [hYn, hden]

private noncomputable def d_diff (ζ : ℂ) (n : ℕ) : ℝ := 1 - (ζ ^ (n + 1)).re

private lemma d_diff_eq_norm_sq {ζ : ℂ} (hζ : ‖ζ‖ = 1) (n : ℕ) :
    d_diff ζ n = ‖1 - ζ ^ (n + 1)‖ ^ 2 / 2 := by
  let w : ℂ := ζ ^ (n + 1)
  have hw : ‖w‖ = 1 := by dsimp [w]; rw [norm_pow, hζ, one_pow]
  have hnsq : ‖1 - w‖ ^ 2 = (1 - w.re) ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im]; ring
  have hwsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq w
    rw [hw, one_pow, Complex.normSq_apply] at this
    linarith
  dsimp [d_diff]
  change 1 - w.re = ‖1 - w‖ ^ 2 / 2
  rw [hnsq]
  linarith

private lemma d_diff_nonneg {ζ : ℂ} (hζ : ‖ζ‖ = 1) (n : ℕ) : 0 ≤ d_diff ζ n := by
  rw [d_diff_eq_norm_sq hζ n]; positivity

private lemma d_diff_le_two {ζ : ℂ} (hζ : ‖ζ‖ = 1) (n : ℕ) : d_diff ζ n ≤ 2 := by
  have hnorm : ‖1 - ζ ^ (n + 1)‖ ≤ 2 := by
    calc ‖1 - ζ ^ (n + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ (n + 1)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_one, norm_pow, hζ, one_pow]
      _ = 2 := by norm_num
  rw [d_diff_eq_norm_sq hζ n]
  have hsq : ‖1 - ζ ^ (n + 1)‖ ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  linarith

private lemma d_diff_adj_ge {ζ : ℂ} (hζ : ‖ζ‖ = 1) (n : ℕ) :
    ‖1 - ζ‖ ^ 2 / 4 ≤ d_diff ζ n + d_diff ζ (n + 1) := by
  have hid : 1 - ζ = (1 - ζ ^ (n + 2)) - ζ * (1 - ζ ^ (n + 1)) := by ring
  have htri : ‖1 - ζ‖ ≤ ‖1 - ζ ^ (n + 1)‖ + ‖1 - ζ ^ (n + 2)‖ := by
    calc ‖1 - ζ‖ = ‖(1 - ζ ^ (n + 2)) - ζ * (1 - ζ ^ (n + 1))‖ := by rw [hid]
      _ ≤ ‖1 - ζ ^ (n + 2)‖ + ‖ζ * (1 - ζ ^ (n + 1))‖ := norm_sub_le _ _
      _ = ‖1 - ζ ^ (n + 2)‖ + ‖1 - ζ ^ (n + 1)‖ := by rw [norm_mul, hζ, one_mul]
      _ = ‖1 - ζ ^ (n + 1)‖ + ‖1 - ζ ^ (n + 2)‖ := add_comm _ _
  have hsq : ‖1 - ζ‖ ^ 2 ≤ 2 * (‖1 - ζ ^ (n + 1)‖ ^ 2 + ‖1 - ζ ^ (n + 2)‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖1 - ζ ^ (n + 1)‖ - ‖1 - ζ ^ (n + 2)‖)]
  rw [d_diff_eq_norm_sq hζ n, d_diff_eq_norm_sq hζ (n + 1)]
  linarith

private lemma d_diff_add_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) (i j : ℕ) :
    d_diff ζ (i + j + 1) ≤ 2 * (d_diff ζ i + d_diff ζ j) := by
  have hid : 1 - ζ ^ (i + j + 1 + 1) = (1 - ζ ^ (i + 1)) + ζ ^ (i + 1) * (1 - ζ ^ (j + 1)) := by
    have hexp : i + j + 1 + 1 = (i + 1) + (j + 1) := by omega
    rw [hexp, pow_add]; ring
  have htri : ‖1 - ζ ^ (i + j + 1 + 1)‖ ≤ ‖1 - ζ ^ (i + 1)‖ + ‖1 - ζ ^ (j + 1)‖ := by
    calc ‖1 - ζ ^ (i + j + 1 + 1)‖ = ‖(1 - ζ ^ (i + 1)) + ζ ^ (i + 1) * (1 - ζ ^ (j + 1))‖ := by rw [hid]
      _ ≤ ‖1 - ζ ^ (i + 1)‖ + ‖ζ ^ (i + 1) * (1 - ζ ^ (j + 1))‖ := norm_add_le _ _
      _ = ‖1 - ζ ^ (i + 1)‖ + ‖1 - ζ ^ (j + 1)‖ := by rw [norm_mul, norm_pow, hζ, one_pow, one_mul]
  have hsq : ‖1 - ζ ^ (i + j + 1 + 1)‖ ^ 2 ≤ 2 * (‖1 - ζ ^ (i + 1)‖ ^ 2 + ‖1 - ζ ^ (j + 1)‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖1 - ζ ^ (i + 1)‖ - ‖1 - ζ ^ (j + 1)‖)]
  rw [d_diff_eq_norm_sq hζ (i + j + 1), d_diff_eq_norm_sq hζ i, d_diff_eq_norm_sq hζ j]
  linarith

private noncomputable def D_real (d : RecData) (ζ : ℂ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, a_seq d n * d_diff ζ n * r ^ n

private noncomputable def U_D_real (d : RecData) (ζ : ℂ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, (a_seq d n * d_diff ζ n / ((n : ℝ) + 1)) * r ^ n

private lemma D_real_summable (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => a_seq d n * d_diff ζ n * r ^ n) := by
  refine ((a_summable_real d hr0 hr1).mul_left 2).of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · exact mul_nonneg (mul_nonneg (a_pos d n).le (d_diff_nonneg hζ n)) (pow_nonneg hr0 n)
  · have := d_diff_le_two hζ n
    calc a_seq d n * d_diff ζ n * r ^ n
        ≤ a_seq d n * 2 * r ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (d_diff_le_two hζ n) (a_pos d n).le)
            (pow_nonneg hr0 n)
      _ = 2 * (a_seq d n * r ^ n) := by ring

private lemma U_D_real_summable (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (a_seq d n * d_diff ζ n / ((n : ℝ) + 1)) * r ^ n) := by
  refine ((D_real_summable d hζ hr0 hr1)).of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · positivity [a_pos d n, d_diff_nonneg hζ n]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    exact mul_le_mul_of_nonneg_right
      (div_le_self (mul_nonneg (a_pos d n).le (d_diff_nonneg hζ n)) hn1) (pow_nonneg hr0 n)

private lemma D_real_eq (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    D_real d ζ r = A_real d r - (ζ * A_fn d ((r : ℂ) * ζ)).re := by
  have hrζ_lt : ‖(r : ℂ) * ζ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hζ, mul_one]; exact hr1
  have hsA : Summable (fun n : ℕ => (a_seq d n : ℂ) * ((r : ℂ) * ζ) ^ n) :=
    a_summable_complex d hrζ_lt
  have hmul : HasSum (fun n : ℕ => ζ * ((a_seq d n : ℂ) * ((r : ℂ) * ζ) ^ n)) (ζ * A_fn d ((r : ℂ) * ζ)) :=
    hsA.hasSum.mul_left ζ
  have hre : HasSum (fun n : ℕ => (ζ * ((a_seq d n : ℂ) * ((r : ℂ) * ζ) ^ n)).re)
      (ζ * A_fn d ((r : ℂ) * ζ)).re :=
    Complex.reCLM.hasSum hmul
  have hterm : ∀ n : ℕ, a_seq d n * (ζ ^ (n + 1)).re * r ^ n =
      (ζ * ((a_seq d n : ℂ) * ((r : ℂ) * ζ) ^ n)).re := by
    intro n
    have heq : ζ * ((a_seq d n : ℂ) * ((r : ℂ) * ζ) ^ n) =
        ((a_seq d n * r ^ n : ℝ) : ℂ) * ζ ^ (n + 1) := by
      rw [mul_pow, pow_succ']; push_cast; ring
    rw [heq, Complex.re_ofReal_mul]; ring
  dsimp [D_real, A_real, d_diff]
  rw [← ((a_summable_real d hr0 hr1).hasSum.sub (hre.congr_fun hterm)).tsum_eq]
  congr 1; ext n; ring

private lemma D_real_nonneg (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (_hr1 : r < 1) :
    0 ≤ D_real d ζ r :=
  tsum_nonneg fun n => mul_nonneg (mul_nonneg (a_pos d n).le (d_diff_nonneg hζ n)) (pow_nonneg hr0 n)

private lemma D_real_pos (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < D_real d ζ r := by
  have hs := D_real_summable d hζ hr0.le hr1
  have hadj := d_diff_adj_ge hζ 0
  have h1ζ : 0 < ‖1 - ζ‖ ^ 2 / 4 := by
    have : 1 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ1)
    have : 0 < ‖1 - ζ‖ := norm_pos_iff.mpr this
    positivity
  have hsum2 : (Finset.range 2).sum (fun n => a_seq d n * d_diff ζ n * r ^ n) ≤ D_real d ζ r :=
    hs.sum_le_tsum (Finset.range 2) fun n _ =>
      mul_nonneg (mul_nonneg (a_pos d n).le (d_diff_nonneg hζ n)) (pow_nonneg hr0.le n)
  have hfin_pos : 0 < a_seq d 0 * d_diff ζ 0 * r ^ 0 + a_seq d 1 * d_diff ζ 1 * r ^ 1 := by
    have h01 := min_le_left (a_seq d 0) (a_seq d 1 * r)
    have hmin_pos : 0 < min (a_seq d 0) (a_seq d 1 * r) :=
      lt_min (a_pos d 0) (mul_pos (a_pos d 1) hr0)
    have hle0 : min (a_seq d 0) (a_seq d 1 * r) * d_diff ζ 0 ≤ a_seq d 0 * d_diff ζ 0 * r ^ 0 := by
      simp only [pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (d_diff_nonneg hζ 0)
    have hle1 : min (a_seq d 0) (a_seq d 1 * r) * d_diff ζ 1 ≤ a_seq d 1 * d_diff ζ 1 * r ^ 1 := by
      rw [pow_one]
      calc min (a_seq d 0) (a_seq d 1 * r) * d_diff ζ 1
          ≤ (a_seq d 1 * r) * d_diff ζ 1 := mul_le_mul_of_nonneg_right (min_le_right _ _) (d_diff_nonneg hζ 1)
        _ = a_seq d 1 * d_diff ζ 1 * r := by ring
    linarith [mul_pos hmin_pos (h1ζ.trans_le hadj)]
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum2
  linarith

private lemma D_real_mono (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) : MonotoneOn (D_real d ζ) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  refine (D_real_summable d hζ hr₁.1 hr₁.2).tsum_le_tsum (fun n => ?_) (D_real_summable d hζ hr₂.1 hr₂.2)
  have hpow : r₁ ^ n ≤ r₂ ^ n := pow_le_pow_left₀ hr₁.1 hr₁₂ n
  exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (a_pos d n).le (d_diff_nonneg hζ n))

private noncomputable def D_deriv_real (d : RecData) (ζ : ℂ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * a_seq d (n + 1) * d_diff ζ (n + 1) * r ^ n

private lemma D_real_hasDerivAt (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasDerivAt (D_real d ζ) (D_deriv_real d ζ r) r := by
  have hc : ∀ s ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ => ‖a_seq d n * d_diff ζ n‖ * s ^ n) := by
    intro s hs
    have heq : (fun n : ℕ => ‖a_seq d n * d_diff ζ n‖ * s ^ n) =
        fun n : ℕ => a_seq d n * d_diff ζ n * s ^ n := by
      ext n; rw [Real.norm_of_nonneg (mul_nonneg (a_pos d n).le (d_diff_nonneg hζ n))]
    rw [heq]
    exact D_real_summable d hζ hs.1.le hs.2
  have hd := power_series_hasDerivAt_real hc (by linarith : -1 < r) hr1
  refine hd.congr_deriv ?_
  dsimp [D_deriv_real]
  congr 1; ext n; push_cast; ring

private lemma D_deriv_real_continuousOn (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b < 1) :
    ContinuousOn (D_deriv_real d ζ) (Icc a b) := by
  by_cases hab : a ≤ b
  · let M : ℝ := (b + 1) / 2
    have hM0 : 0 < M := by dsimp [M]; linarith
    have hM1 : M < 1 := by dsimp [M]; linarith
    have hc : ∀ s ∈ Ioo (0 : ℝ) 1,
        Summable (fun n : ℕ => ‖((a_seq d n * d_diff ζ n : ℝ) : ℂ)‖ * s ^ n) := by
      intro s hs
      have heq : (fun n : ℕ => ‖((a_seq d n * d_diff ζ n : ℝ) : ℂ)‖ * s ^ n) =
          fun n : ℕ => a_seq d n * d_diff ζ n * s ^ n := by
        ext n
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (a_pos d n).le (d_diff_nonneg hζ n))]
      rw [heq]
      exact D_real_summable d hζ hs.1.le hs.2
    have hsumM : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * a_seq d (n + 1) * d_diff ζ (n + 1) * M ^ n) := by
      have h := power_series_deriv_summable hc hM0.le hM1
      refine h.congr fun n => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (a_pos d (n + 1)).le (d_diff_nonneg hζ (n + 1)))]
      push_cast; ring
    change ContinuousOn (fun t : ℝ => ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * a_seq d (n + 1) * d_diff ζ (n + 1) * t ^ n) (Icc a b)
    refine continuousOn_tsum (fun n => (continuous_const.mul (continuous_pow n)).continuousOn) hsumM fun n t ht => ?_
    have ht0 : 0 ≤ t := ha.trans ht.1
    have htM : t ≤ M := by dsimp [M]; linarith [ht.2]
    have hpow : t ^ n ≤ M ^ n := pow_le_pow_left₀ ht0 htM n
    have hcoeff : 0 ≤ ((n + 1 : ℕ) : ℝ) * a_seq d (n + 1) * d_diff ζ (n + 1) := by
      positivity [a_pos d (n + 1), d_diff_nonneg hζ (n + 1)]
    rw [Real.norm_of_nonneg (mul_nonneg hcoeff (pow_nonneg ht0 n))]
    exact mul_le_mul_of_nonneg_left hpow hcoeff
  · intro t ht; exfalso; exact hab (ht.1.trans ht.2)

private lemma D_real_continuousOn (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ContinuousOn (D_real d ζ) (Ico 0 1) :=
  fun _ ht => (D_real_hasDerivAt d hζ ht.1 ht.2).continuousAt.continuousWithinAt

private lemma r_mul_U_D_eq_integral (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    r * U_D_real d ζ r = ∫ t in (0 : ℝ)..r, D_real d ζ t := by
  have hd_nn : ∀ n, 0 ≤ a_seq d n * d_diff ζ n := fun n => mul_nonneg (a_pos d n).le (d_diff_nonneg hζ n)
  let c : ℕ → ℝ := fun n => if n = 0 then 0 else a_seq d (n - 1) * d_diff ζ (n - 1) / (n : ℝ)
  have hc : ∀ x ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ => |c n| * x ^ n) := by
    intro x hx
    rw [← summable_nat_add_iff 1]
    have hsub : (fun n : ℕ => |c (n + 1)| * x ^ (n + 1)) =
        fun n : ℕ => ((a_seq d n * d_diff ζ n / ((n : ℝ) + 1)) * x ^ n) * x := by
      ext n; dsimp [c]; simp only [Nat.cast_add, Nat.cast_one]
      rw [abs_of_nonneg (div_nonneg (hd_nn n) (by positivity)), pow_succ]; ring
    rw [hsub]
    exact (U_D_real_summable d hζ hx.1.le hx.2).mul_right x
  let G : ℝ → ℝ := fun t => ∑' n : ℕ, c n * t ^ n
  have hG0 : G 0 = 0 := by
    dsimp [G]; rw [tsum_eq_single 0]
    · simp [c]
    · intro n hn; simp [hn]
  have hGr : G r = r * U_D_real d ζ r := by
    dsimp [G, U_D_real]
    have hsumG : Summable (fun n : ℕ => c n * r ^ n) := by
      rw [← summable_nat_add_iff 1]
      have hsub : (fun n : ℕ => c (n + 1) * r ^ (n + 1)) =
          fun n : ℕ => ((a_seq d n * d_diff ζ n / ((n : ℝ) + 1)) * r ^ n) * r := by
        ext n; simp [c, pow_succ]; ring
      rw [hsub]
      exact (U_D_real_summable d hζ hr0 hr1).mul_right r
    rw [hsumG.tsum_eq_zero_add]
    simp only [c, ↓reduceIte, zero_mul, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    have hsub : (fun n : ℕ => a_seq d n * d_diff ζ n / ((n : ℝ) + 1) * r ^ (n + 1)) =
        fun n : ℕ => r * (a_seq d n * d_diff ζ n / ((n : ℝ) + 1) * r ^ n) := by
      ext n; rw [pow_succ]; ring
    rw [hsub, tsum_mul_left]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r, HasDerivAt G (D_real d ζ t) t := by
    intro t ht
    rw [Set.uIcc_of_le hr0] at ht
    have hd := power_series_hasDerivAt_real hc (by linarith [ht.1] : -1 < t) (ht.2.trans_lt hr1)
    have hcongr : (fun n : ℕ => ((n : ℝ) + 1) * c (n + 1) * t ^ n) =
        fun n : ℕ => a_seq d n * d_diff ζ n * t ^ n := by
      ext n
      simp only [c, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]
    refine hd.congr_deriv ?_
    dsimp [D_real]; rw [hcongr]
  have hcont : ContinuousOn (D_real d ζ) (Icc 0 r) :=
    (D_real_continuousOn d hζ).mono (Icc_subset_Ico_right hr1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hr0)
  rw [hGr, hG0, sub_zero] at hftc
  exact hftc.symm

private lemma D_real_tendsto_atTop (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) :
    Tendsto (D_real d ζ) (𝓝[<] (1 : ℝ)) atTop := by
  have h1ζ_pos : 0 < ‖1 - ζ‖ ^ 2 / 4 := by
    have : 1 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ1)
    have : 0 < ‖1 - ζ‖ := norm_pos_iff.mpr this
    positivity
  let κ : ℝ := min 1 (d.c * a_seq d 0 / 2) * (‖1 - ζ‖ ^ 2 / 4)
  have hκ_pos : 0 < κ := by
    have := d.hc; have := a_pos d 0
    positivity
  have hstep : ∀ n : ℕ, d.c * a_seq d 0 * (a_seq d n / ((n : ℝ) + 1)) ≤ a_seq d (n + 1) := by
    intro n
    have hrec := a_rec d n
    have hle : d.K 0 n * a_seq d 0 * a_seq d n ≤
        ∑ i ∈ Finset.range (n + 1), d.K i (n - i) * a_seq d i * a_seq d (n - i) := by
      have hsub : d.K 0 (n - 0) * a_seq d 0 * a_seq d (n - 0) ≤
          ∑ i ∈ Finset.range (n + 1), d.K i (n - i) * a_seq d i * a_seq d (n - i) :=
        Finset.single_le_sum (f := fun i => d.K i (n - i) * a_seq d i * a_seq d (n - i))
          (fun i _ => mul_nonneg (mul_nonneg (d.hc.le.trans (d.hK i (n - i)).1) (a_pos d i).le) (a_pos d _).le)
          (Finset.mem_range.mpr (Nat.zero_lt_succ n))
      simpa using hsub
    have hK0 : d.c * a_seq d 0 * a_seq d n ≤ d.K 0 n * a_seq d 0 * a_seq d n := by
      have := (d.hK 0 n).1
      have := (a_pos d 0).le
      have := (a_pos d n).le
      gcongr
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc d.c * a_seq d 0 * (a_seq d n / ((n : ℝ) + 1))
        = (d.c * a_seq d 0 * a_seq d n) / ((n : ℝ) + 1) := by ring
      _ ≤ (((n : ℝ) + 1) * a_seq d (n + 1)) / ((n : ℝ) + 1) := by
          apply div_le_div_of_nonneg_right _ hn1.le
          linarith [hrec, hle, hK0]
      _ = a_seq d (n + 1) := by field_simp [hn1.ne']
  have hlower : ∀ r ∈ Ico (1 / 2 : ℝ) 1, (κ / 2) * U_real d r ≤ D_real d ζ r := by
    intro r hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have hr1 : r < 1 := hr.2
    have hD_s := D_real_summable d hζ hr0 hr1
    have hU_s := U_real_summable d hr0 hr1
    have hshift_s : Summable (fun n : ℕ => a_seq d (n + 1) * d_diff ζ (n + 1) * r ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hD_s
    have hshift_le : ∑' n : ℕ, a_seq d (n + 1) * d_diff ζ (n + 1) * r ^ (n + 1) ≤ D_real d ζ r := by
      dsimp [D_real]
      rw [hD_s.tsum_eq_zero_add]
      have h0 : 0 ≤ a_seq d 0 * d_diff ζ 0 * r ^ 0 :=
        mul_nonneg (mul_nonneg (a_pos d 0).le (d_diff_nonneg hζ 0)) (pow_nonneg hr0 0)
      linarith
    have hterm : ∀ n : ℕ, κ * (a_seq d n / ((n : ℝ) + 1) * r ^ n) ≤
        a_seq d n * d_diff ζ n * r ^ n + a_seq d (n + 1) * d_diff ζ (n + 1) * r ^ (n + 1) := by
      intro n
      have h1 : min 1 (d.c * a_seq d 0 / 2) * (a_seq d n / ((n : ℝ) + 1)) ≤ a_seq d n := by
        calc min 1 (d.c * a_seq d 0 / 2) * (a_seq d n / ((n : ℝ) + 1))
            ≤ 1 * (a_seq d n / 1) := by
              apply mul_le_mul (min_le_left _ _) _ (by positivity [a_pos d n]) zero_le_one
              exact div_le_div_of_nonneg_left (a_pos d n).le zero_lt_one (by linarith)
          _ = a_seq d n := by ring
      have h2 : min 1 (d.c * a_seq d 0 / 2) * (a_seq d n / ((n : ℝ) + 1)) * r ^ n ≤
          a_seq d (n + 1) * r ^ (n + 1) := by
        calc min 1 (d.c * a_seq d 0 / 2) * (a_seq d n / ((n : ℝ) + 1)) * r ^ n
            ≤ (d.c * a_seq d 0 / 2) * (a_seq d n / ((n : ℝ) + 1)) * r ^ n :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg (a_pos d n).le (by positivity)))
                (pow_nonneg hr0 n)
          _ = (d.c * a_seq d 0 * (a_seq d n / ((n : ℝ) + 1))) * ((1 / 2) * r ^ n) := by ring
          _ ≤ a_seq d (n + 1) * (r * r ^ n) := by
              apply mul_le_mul (hstep n) (mul_le_mul_of_nonneg_right hr.1 (pow_nonneg hr0 n))
                (by positivity) (a_pos d (n + 1)).le
          _ = a_seq d (n + 1) * r ^ (n + 1) := by rw [pow_succ']
      have hdn := d_diff_nonneg hζ n
      have hdn1 := d_diff_nonneg hζ (n + 1)
      have hadj := d_diff_adj_ge hζ n
      have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
      calc κ * (a_seq d n / ((n : ℝ) + 1) * r ^ n)
          ≤ (d_diff ζ n + d_diff ζ (n + 1)) * (min 1 (d.c * a_seq d 0 / 2) * (a_seq d n / ((n : ℝ) + 1)) * r ^ n) := by
            dsimp [κ]
            rw [show min 1 (d.c * a_seq d 0 / 2) * (‖1 - ζ‖ ^ 2 / 4) * (a_seq d n / ((n : ℝ) + 1) * r ^ n) =
                (‖1 - ζ‖ ^ 2 / 4) * (min 1 (d.c * a_seq d 0 / 2) * (a_seq d n / ((n : ℝ) + 1)) * r ^ n) by ring]
            have hmin_nn : 0 ≤ min 1 (d.c * a_seq d 0 / 2) := by positivity [d.hc, a_pos d 0]
            have hm_nn : 0 ≤ min 1 (d.c * a_seq d 0 / 2) * (a_seq d n / ((n : ℝ) + 1)) * r ^ n := by
              exact mul_nonneg (mul_nonneg hmin_nn (div_nonneg (a_pos d n).le (by positivity))) hrn
            exact mul_le_mul_of_nonneg_right hadj hm_nn
        _ = (min 1 (d.c * a_seq d 0 / 2) * (a_seq d n / ((n : ℝ) + 1))) * d_diff ζ n * r ^ n +
            (min 1 (d.c * a_seq d 0 / 2) * (a_seq d n / ((n : ℝ) + 1)) * r ^ n) * d_diff ζ (n + 1) := by ring
        _ ≤ a_seq d n * d_diff ζ n * r ^ n + (a_seq d (n + 1) * r ^ (n + 1)) * d_diff ζ (n + 1) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hdn) hrn
            · exact mul_le_mul_of_nonneg_right h2 hdn1
        _ = a_seq d n * d_diff ζ n * r ^ n + a_seq d (n + 1) * d_diff ζ (n + 1) * r ^ (n + 1) := by ring
    have hsum_le : κ * U_real d r ≤
        D_real d ζ r + ∑' n : ℕ, a_seq d (n + 1) * d_diff ζ (n + 1) * r ^ (n + 1) := by
      have h1 := (hU_s.mul_left κ).tsum_le_tsum hterm (hD_s.add hshift_s)
      rw [tsum_mul_left, hD_s.tsum_add hshift_s] at h1
      exact h1
    linarith
  have hU_top : Tendsto (U_real d) (𝓝[<] (1 : ℝ)) atTop := by
    have hlog_top : Tendsto (fun r : ℝ => Real.log (1 / (1 - r))) (𝓝[<] (1 : ℝ)) atTop := by
      have h1r : Tendsto (fun r : ℝ => 1 / (1 - r)) (𝓝[<] (1 : ℝ)) atTop := by
        have hsub : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          have hsub0 : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
            have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1))
            rw [sub_self] at ht
            exact ht.mono_left nhdsWithin_le_nhds
          refine ⟨hsub0, ?_⟩
          filter_upwards [(self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)] with r hr
          exact sub_pos.mpr (Set.mem_Iio.mp hr)
        exact hsub.inv_tendsto_nhdsGT_zero.congr fun r => (one_div (1 - r)).symm
      exact Real.tendsto_log_atTop.comp h1r
    refine tendsto_atTop_mono' _ ?_ hlog_top
    have h0 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), (1 / 2 : ℝ) ≤ r :=
      eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
        fun r hr _ => hr.le)
    have h1 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1 := (self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)
    filter_upwards [h0, h1] with r hr0 hr1
    have hru := r_mul_U_eq_integral d (by linarith) hr1
    have hA_le : ∀ t ∈ Icc (0 : ℝ) r, 1 / (1 - t) ≤ A_real d t := fun t ht =>
      A_real_ge_inv_one_sub d ht.1 (ht.2.trans_lt hr1)
    have hcont_lhs : ContinuousOn (fun t : ℝ => 1 / (1 - t)) (Icc 0 r) :=
      continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht => by
        dsimp; linarith [ht.2, hr1]
    have hcont_rhs : ContinuousOn (A_real d) (Icc 0 r) :=
      (A_real_continuousOn d).mono (Icc_subset_Ico_right hr1)
    have hint_le : ∫ t in (0 : ℝ)..r, 1 / (1 - t) ≤ ∫ t in (0 : ℝ)..r, A_real d t :=
      intervalIntegral.integral_mono_on (by linarith) (hcont_lhs.intervalIntegrable_of_Icc (by linarith))
        (hcont_rhs.intervalIntegrable_of_Icc (by linarith)) hA_le
    have hint_log : ∫ t in (0 : ℝ)..r, 1 / (1 - t) = Real.log (1 / (1 - r)) := by
      let G : ℝ → ℝ := fun t => -Real.log (1 - t)
      have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) r, HasDerivAt G (1 / (1 - t)) t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have h1t : 1 - t ≠ 0 := by linarith [ht.2, hr1]
        have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
        refine ((Real.hasDerivAt_log h1t).comp t hlin).neg.congr_deriv ?_
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
        (hcont_lhs.intervalIntegrable_of_Icc (by linarith))
      dsimp [G] at hftc
      rw [sub_zero, Real.log_one, neg_zero, sub_zero, ← Real.log_inv, ← one_div] at hftc
      exact hftc
    have hU_nn : 0 ≤ U_real d r := tsum_nonneg fun n => by positivity [a_pos d n, show 0 ≤ r from by linarith]
    calc Real.log (1 / (1 - r)) = ∫ t in (0 : ℝ)..r, 1 / (1 - t) := hint_log.symm
      _ ≤ ∫ t in (0 : ℝ)..r, A_real d t := hint_le
      _ = r * U_real d r := hru.symm
      _ ≤ 1 * U_real d r := mul_le_mul_of_nonneg_right hr1.le hU_nn
      _ = U_real d r := one_mul _
  have hκ2_pos : 0 < κ / 2 := by positivity
  refine tendsto_atTop_mono' _ ?_ (hU_top.const_mul_atTop hκ2_pos)
  have h0 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), (1 / 2 : ℝ) ≤ r :=
    eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      fun r hr _ => hr.le)
  have h1 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1 := (self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)
  filter_upwards [h0, h1] with r hr0 hr1
  exact hlower r ⟨hr0, hr1⟩


private lemma U_D_div_D_tendsto_zero (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) :
    Tendsto (fun r : ℝ => U_D_real d ζ r / D_real d ζ r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have h0 := integral_div_self_tendsto_zero (D_real_continuousOn d hζ)
    (fun t ht => D_real_nonneg d hζ ht.1 ht.2)
    (fun s t hs ht hst => D_real_mono d hζ hs ht hst)
    (D_real_tendsto_atTop d hζ hζ1)
  refine h0.congr' ?_
  filter_upwards [eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    fun r hr _ => hr), (self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)] with r hr_pos hr_lt
  have hr_ne : r ≠ 0 := hr_pos.ne'
  rw [← r_mul_U_D_eq_integral d hζ hr_pos.le hr_lt]
  field_simp [hr_ne]

private lemma E_diff_bound (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ E_real d r - (ζ ^ 2 * E_fn d ((r : ℂ) * ζ)).re ∧
      E_real d r - (ζ ^ 2 * E_fn d ((r : ℂ) * ζ)).re ≤
        8 * (U_D_real d ζ r * A_real d r + D_real d ζ r * U_real d r) := by
  have hrζ_lt : ‖(r : ℂ) * ζ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hζ, mul_one]; exact hr1
  have hsE_c : Summable (fun n : ℕ => (e_seq d n : ℂ) * ((r : ℂ) * ζ) ^ n) :=
    e_summable_complex d hrζ_lt
  have hmul : HasSum (fun n : ℕ => ζ ^ 2 * ((e_seq d n : ℂ) * ((r : ℂ) * ζ) ^ n))
      (ζ ^ 2 * E_fn d ((r : ℂ) * ζ)) :=
    hsE_c.hasSum.mul_left (ζ ^ 2)
  have hre : HasSum (fun n : ℕ => (ζ ^ 2 * ((e_seq d n : ℂ) * ((r : ℂ) * ζ) ^ n)).re)
      (ζ ^ 2 * E_fn d ((r : ℂ) * ζ)).re :=
    Complex.reCLM.hasSum hmul
  have hterm_re : ∀ n : ℕ, e_seq d n * (ζ ^ (n + 2)).re * r ^ n =
      (ζ ^ 2 * ((e_seq d n : ℂ) * ((r : ℂ) * ζ) ^ n)).re := by
    intro n
    have heq : ζ ^ 2 * ((e_seq d n : ℂ) * ((r : ℂ) * ζ) ^ n) =
        ((e_seq d n * r ^ n : ℝ) : ℂ) * ζ ^ (n + 2) := by
      rw [mul_pow, show n + 2 = 2 + n by omega, pow_add]; push_cast; ring
    rw [heq, Complex.re_ofReal_mul]; ring
  have hdiff_eq : E_real d r - (ζ ^ 2 * E_fn d ((r : ℂ) * ζ)).re =
      ∑' n : ℕ, e_seq d n * d_diff ζ (n + 1) * r ^ n := by
    dsimp [E_real, d_diff]
    rw [← ((e_summable_real d hr0 hr1).hasSum.sub (hre.congr_fun hterm_re)).tsum_eq]
    congr 1; ext n; ring
  have hdiff_s : Summable (fun n : ℕ => e_seq d n * d_diff ζ (n + 1) * r ^ n) := by
    have := ((e_summable_real d hr0 hr1).hasSum.sub (hre.congr_fun hterm_re)).summable
    refine this.congr fun n => ?_
    dsimp [d_diff]; ring
  have hnn : 0 ≤ E_real d r - (ζ ^ 2 * E_fn d ((r : ℂ) * ζ)).re := by
    rw [hdiff_eq]
    exact tsum_nonneg fun n => mul_nonneg (mul_nonneg (e_nonneg d n) (d_diff_nonneg hζ (n + 1))) (pow_nonneg hr0 n)
  refine ⟨hnn, ?_⟩
  have ha := a_summable_real d hr0 hr1
  have hu := U_real_summable d hr0 hr1
  have hD := D_real_summable d hζ hr0 hr1
  have hUD := U_D_real_summable d hζ hr0 hr1
  have hprod1 : Summable (fun n : ℕ => ∑ i ∈ Finset.range (n + 1),
      ((a_seq d i * d_diff ζ i / ((i : ℝ) + 1)) * r ^ i) * (a_seq d (n - i) * r ^ (n - i))) :=
    (summable_norm_sum_mul_range_of_summable_norm hUD.norm ha.norm).of_norm
  have hprod2 : Summable (fun n : ℕ => ∑ i ∈ Finset.range (n + 1),
      (a_seq d i * d_diff ζ i * r ^ i) * ((a_seq d (n - i) / (((n - i : ℕ) : ℝ) + 1)) * r ^ (n - i))) :=
    (summable_norm_sum_mul_range_of_summable_norm hD.norm hu.norm).of_norm
  have hsum1 : ∑' n : ℕ, ∑ i ∈ Finset.range (n + 1),
      ((a_seq d i * d_diff ζ i / ((i : ℝ) + 1)) * r ^ i) * (a_seq d (n - i) * r ^ (n - i)) =
      U_D_real d ζ r * A_real d r :=
    (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hUD.norm ha.norm).symm
  have hsum2 : ∑' n : ℕ, ∑ i ∈ Finset.range (n + 1),
      (a_seq d i * d_diff ζ i * r ^ i) * ((a_seq d (n - i) / (((n - i : ℕ) : ℝ) + 1)) * r ^ (n - i)) =
      D_real d ζ r * U_real d r :=
    (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hD.norm hu.norm).symm
  have hterm : ∀ n : ℕ, e_seq d n * d_diff ζ (n + 1) * r ^ n ≤
      8 * ∑ i ∈ Finset.range (n + 1),
        ((a_seq d i * d_diff ζ i / ((i : ℝ) + 1)) * r ^ i) * (a_seq d (n - i) * r ^ (n - i)) +
      8 * ∑ i ∈ Finset.range (n + 1),
        (a_seq d i * d_diff ζ i * r ^ i) * ((a_seq d (n - i) / (((n - i : ℕ) : ℝ) + 1)) * r ^ (n - i)) := by
    intro n
    dsimp [e_seq]
    rw [Finset.sum_mul, Finset.sum_mul]
    have hsplit : ∑ i ∈ Finset.range (n + 1), (1 - d.K i (n - i)) * a_seq d i * a_seq d (n - i) * d_diff ζ (n + 1) * r ^ n ≤
        4 * ∑ i ∈ Finset.range (n + 1),
          ((a_seq d i * d_diff ζ i / ((i : ℝ) + 1)) * r ^ i) * (a_seq d (n - i) * r ^ (n - i)) +
        4 * ∑ i ∈ Finset.range (n + 1),
          (a_seq d i * r ^ i) * ((a_seq d (n - i) * d_diff ζ (n - i) / (((n - i : ℕ) : ℝ) + 1)) * r ^ (n - i)) +
        4 * ∑ i ∈ Finset.range (n + 1),
          (a_seq d i * d_diff ζ i * r ^ i) * ((a_seq d (n - i) / (((n - i : ℕ) : ℝ) + 1)) * r ^ (n - i)) +
        4 * ∑ i ∈ Finset.range (n + 1),
          ((a_seq d i / ((i : ℝ) + 1)) * r ^ i) * (a_seq d (n - i) * d_diff ζ (n - i) * r ^ (n - i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hp : r ^ i * r ^ (n - i) = r ^ n := by rw [← pow_add]; congr 1; omega
      have hK := (d.hK i (n - i)).2.2
      have h1K : 0 ≤ 1 - d.K i (n - i) := sub_nonneg.mpr (d.hK i (n - i)).2.1
      have hd_add : d_diff ζ (n + 1) ≤ 2 * (d_diff ζ i + d_diff ζ (n - i)) := by
        have hid : n + 1 = i + (n - i) + 1 := by omega
        rw [hid]; exact d_diff_add_le hζ i (n - i)
      have hai := (a_pos d i).le
      have haj := (a_pos d (n - i)).le
      have hdi := d_diff_nonneg hζ i
      have hdj := d_diff_nonneg hζ (n - i)
      have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
      have hprod_le : (1 - d.K i (n - i)) * d_diff ζ (n + 1) ≤
          4 * (1 / ((i : ℝ) + 1) + 1 / (((n - i : ℕ) : ℝ) + 1)) * (d_diff ζ i + d_diff ζ (n - i)) := by
        calc (1 - d.K i (n - i)) * d_diff ζ (n + 1)
            ≤ (2 / ((i : ℝ) + 1) + 2 / (((n - i : ℕ) : ℝ) + 1)) * (2 * (d_diff ζ i + d_diff ζ (n - i))) :=
              mul_le_mul hK hd_add (d_diff_nonneg hζ (n + 1)) (by positivity)
          _ = 4 * (1 / ((i : ℝ) + 1) + 1 / (((n - i : ℕ) : ℝ) + 1)) * (d_diff ζ i + d_diff ζ (n - i)) := by ring
      calc (1 - d.K i (n - i)) * a_seq d i * a_seq d (n - i) * d_diff ζ (n + 1) * r ^ n
          = ((1 - d.K i (n - i)) * d_diff ζ (n + 1)) * (a_seq d i * a_seq d (n - i) * r ^ n) := by ring
        _ ≤ (4 * (1 / ((i : ℝ) + 1) + 1 / (((n - i : ℕ) : ℝ) + 1)) * (d_diff ζ i + d_diff ζ (n - i))) *
              (a_seq d i * a_seq d (n - i) * r ^ n) :=
            mul_le_mul_of_nonneg_right hprod_le (by positivity)
        _ = 4 * (((a_seq d i * d_diff ζ i / ((i : ℝ) + 1)) * r ^ i) * (a_seq d (n - i) * r ^ (n - i))) +
            4 * ((a_seq d i * r ^ i) * ((a_seq d (n - i) * d_diff ζ (n - i) / (((n - i : ℕ) : ℝ) + 1)) * r ^ (n - i))) +
            4 * ((a_seq d i * d_diff ζ i * r ^ i) * ((a_seq d (n - i) / (((n - i : ℕ) : ℝ) + 1)) * r ^ (n - i))) +
            4 * (((a_seq d i / ((i : ℝ) + 1)) * r ^ i) * (a_seq d (n - i) * d_diff ζ (n - i) * r ^ (n - i))) := by
            rw [← hp]; ring
    have hsym1 : ∑ i ∈ Finset.range (n + 1),
        (a_seq d i * r ^ i) * ((a_seq d (n - i) * d_diff ζ (n - i) / (((n - i : ℕ) : ℝ) + 1)) * r ^ (n - i)) =
        ∑ i ∈ Finset.range (n + 1),
          ((a_seq d i * d_diff ζ i / ((i : ℝ) + 1)) * r ^ i) * (a_seq d (n - i) * r ^ (n - i)) := by
      rw [← Finset.sum_range_reflect (fun i =>
        ((a_seq d i * d_diff ζ i / ((i : ℝ) + 1)) * r ^ i) * (a_seq d (n - i) * r ^ (n - i))) (n + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub1 : n + 1 - 1 - i = n - i := by omega
      have hsub2 : n - (n - i) = i := by omega
      rw [hsub1, hsub2]; ring
    have hsym2 : ∑ i ∈ Finset.range (n + 1),
        ((a_seq d i / ((i : ℝ) + 1)) * r ^ i) * (a_seq d (n - i) * d_diff ζ (n - i) * r ^ (n - i)) =
        ∑ i ∈ Finset.range (n + 1),
          (a_seq d i * d_diff ζ i * r ^ i) * ((a_seq d (n - i) / (((n - i : ℕ) : ℝ) + 1)) * r ^ (n - i)) := by
      rw [← Finset.sum_range_reflect (fun i =>
        (a_seq d i * d_diff ζ i * r ^ i) * ((a_seq d (n - i) / (((n - i : ℕ) : ℝ) + 1)) * r ^ (n - i))) (n + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub1 : n + 1 - 1 - i = n - i := by omega
      have hsub2 : n - (n - i) = i := by omega
      rw [hsub1, hsub2]; ring
    linarith
  rw [hdiff_eq]
  calc ∑' n : ℕ, e_seq d n * d_diff ζ (n + 1) * r ^ n
      ≤ ∑' n : ℕ, (8 * ∑ i ∈ Finset.range (n + 1),
          ((a_seq d i * d_diff ζ i / ((i : ℝ) + 1)) * r ^ i) * (a_seq d (n - i) * r ^ (n - i)) +
          8 * ∑ i ∈ Finset.range (n + 1),
            (a_seq d i * d_diff ζ i * r ^ i) * ((a_seq d (n - i) / (((n - i : ℕ) : ℝ) + 1)) * r ^ (n - i))) :=
        hdiff_s.tsum_le_tsum hterm ((hprod1.mul_left 8).add (hprod2.mul_left 8))
    _ = 8 * (U_D_real d ζ r * A_real d r) + 8 * (D_real d ζ r * U_real d r) := by
        rw [(hprod1.mul_left 8).tsum_add (hprod2.mul_left 8), tsum_mul_left, tsum_mul_left, hsum1, hsum2]
    _ = 8 * (U_D_real d ζ r * A_real d r + D_real d ζ r * U_real d r) := by ring

private lemma D_deriv_real_eq (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    D_deriv_real d ζ r =
      (A_real d r ^ 2 - E_real d r) -
        ((ζ ^ 2 * A_fn d ((r : ℂ) * ζ) ^ 2).re - (ζ ^ 2 * E_fn d ((r : ℂ) * ζ)).re) := by
  let B : ℝ → ℂ := fun t => ζ * A_fn d ((t : ℂ) * ζ)
  have htn : ‖(r : ℂ) * ζ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hζ, mul_one]; exact hr1
  have hB_deriv : HasDerivAt B (ζ ^ 2 * (A_fn d ((r : ℂ) * ζ) ^ 2 - E_fn d ((r : ℂ) * ζ))) r := by
    have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * ζ) ζ r := by
      simpa using (Complex.ofRealCLM.hasDerivAt).mul_const ζ
    have hA := (A_fn_hasDerivAt d htn).comp r hlin
    refine (hA.const_mul ζ).congr_deriv ?_
    ring
  have hBre_deriv : HasDerivAt (fun t : ℝ => (B t).re)
      ((ζ ^ 2 * A_fn d ((r : ℂ) * ζ) ^ 2).re - (ζ ^ 2 * E_fn d ((r : ℂ) * ζ)).re) r := by
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hB_deriv
    refine hd.congr_deriv ?_
    change (ζ ^ 2 * (A_fn d ((r : ℂ) * ζ) ^ 2 - E_fn d ((r : ℂ) * ζ))).re = _
    rw [mul_sub, Complex.sub_re]
  have hD_deriv := (A_real_hasDerivAt d (by linarith : -1 < r) hr1).sub hBre_deriv
  have heq : (fun t : ℝ => A_real d t - (B t).re) =ᶠ[𝓝 r] D_real d ζ :=
    Eventually.mono (Ioo_mem_nhds hr0 hr1) fun t ht => (D_real_eq d hζ ht.1.le ht.2).symm
  have hD1 := (D_real_hasDerivAt d hζ hr0.le hr1).deriv
  have hD2 := (hD_deriv.congr_of_eventuallyEq heq.symm).deriv
  exact hD1.symm.trans hD2

private lemma D_real_deriv_lower_bound (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) (hYζ : Y_cl d ζ = 0) :
    ∃ r₁ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ico r₁ 1,
      (3 / 2 : ℝ) / (1 - r) ≤ D_deriv_real d ζ r / D_real d ζ r := by
  have hB_lim := radial_A_limit_at_boundary_zero d hζ hYζ
  have hA_lim := A_real_tendsto_inv_one_sub d
  have hD_div_A : Tendsto (fun r : ℝ => D_real d ζ r / A_real d r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hBre_lim : Tendsto (fun r : ℝ => (ζ * A_fn d ((r : ℂ) * ζ)).re * (1 - r))
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have ht := Complex.continuous_re.continuousAt.tendsto.comp hB_lim
      have hcongr : (Complex.re ∘ fun r : ℝ => ζ * A_fn d ((r : ℂ) * ζ) * ((1 - r : ℝ) : ℂ)) =
          fun r : ℝ => (ζ * A_fn d ((r : ℂ) * ζ)).re * (1 - r) := by
        ext r; dsimp; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hcongr] at ht
      exact ht
    have hD_mul_lim : Tendsto (fun r : ℝ => D_real d ζ r * (1 - r)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hsub := hA_lim.sub hBre_lim
      rw [sub_self] at hsub
      refine hsub.congr' ?_
      have h0 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ r :=
        eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
          fun r hr _ => hr.le)
      have h1 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1 := (self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)
      filter_upwards [h0, h1] with r hr0 hr1
      rw [D_real_eq d hζ hr0 hr1]; ring
    have hdiv := Tendsto.div hD_mul_lim hA_lim (by norm_num)
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)] with r hr1
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    dsimp; field_simp [h1r]
  have hUD_lim := U_D_div_D_tendsto_zero d hζ hζ1
  have hU_lim := U_div_A_tendsto_zero d
  have hrem_lim : Tendsto (fun r : ℝ =>
      D_real d ζ r / A_real d r + 8 * (U_D_real d ζ r / D_real d ζ r + U_real d r / A_real d r))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using hD_div_A.add ((hUD_lim.add hU_lim).const_mul 8)
  have hfreq_small := hrem_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hfreq_pos : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) < r :=
    eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
      fun r hr _ => hr)
  have hfreq_lt : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1 := (self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)
  have hcomb : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) < r ∧ r < 1 ∧
      D_real d ζ r / A_real d r + 8 * (U_D_real d ζ r / D_real d ζ r + U_real d r / A_real d r) < 1 / 2 :=
    hfreq_pos.and (hfreq_lt.and hfreq_small)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ, hδ0, hδ_prop⟩ := hcomb
  let r₁ : ℝ := max (1 / 2) (1 - δ / 2)
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_lt : r₁ < 1 := by dsimp [r₁]; exact max_lt (by norm_num) (by linarith)
  refine ⟨r₁, ⟨hr₁_pos, hr₁_lt⟩, fun r hr => ?_⟩
  have hdist : dist r 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith [hr.2])]
    have : 1 - δ / 2 ≤ r := (le_max_right _ _).trans hr.1
    linarith
  have hprop := hδ_prop hdist hr.2
  have hr0 : 0 < r := hprop.1
  have hr1 : r < 1 := hprop.2.1
  have hrem := hprop.2.2
  have hAr : 0 < A_real d r := A_real_pos d hr0.le hr1
  have hDr : 0 < D_real d ζ r := D_real_pos d hζ hζ1 hr0 hr1
  have hDeq := D_deriv_real_eq d hζ hr0 hr1
  have hEbd := (E_diff_bound d hζ hr0.le hr1).2
  let B : ℂ := ζ * A_fn d ((r : ℂ) * ζ)
  have hBsq : (ζ ^ 2 * A_fn d ((r : ℂ) * ζ) ^ 2).re = B.re ^ 2 - B.im ^ 2 := by
    have heq : ζ ^ 2 * A_fn d ((r : ℂ) * ζ) ^ 2 = B ^ 2 := by dsimp [B]; ring
    rw [heq, sq, Complex.mul_re]; ring
  have hBre : B.re = A_real d r - D_real d ζ r := by
    have := D_real_eq d hζ hr0.le hr1
    dsimp [B]; linarith
  have hD_ge : (2 * A_real d r - D_real d ζ r) * D_real d ζ r -
      8 * (U_D_real d ζ r * A_real d r + D_real d ζ r * U_real d r) ≤ D_deriv_real d ζ r := by
    rw [hDeq, hBsq]
    have h1 : A_real d r ^ 2 - B.re ^ 2 = (2 * A_real d r - D_real d ζ r) * D_real d ζ r := by
      rw [hBre]; ring
    have hBim : 0 ≤ B.im ^ 2 := sq_nonneg _
    linarith
  have hdiv_ge : (3 / 2 : ℝ) * A_real d r ≤ D_deriv_real d ζ r / D_real d ζ r := by
    have hmul : (3 / 2 : ℝ) * (A_real d r * D_real d ζ r) ≤ D_deriv_real d ζ r := by
      have hrem_mul : D_real d ζ r ^ 2 + 8 * (U_D_real d ζ r * A_real d r + D_real d ζ r * U_real d r) <
          (1 / 2 : ℝ) * (A_real d r * D_real d ζ r) := by
        have h1 := mul_lt_mul_of_pos_right hrem (mul_pos hAr hDr)
        have hlhs : (D_real d ζ r / A_real d r + 8 * (U_D_real d ζ r / D_real d ζ r + U_real d r / A_real d r)) *
            (A_real d r * D_real d ζ r) =
            D_real d ζ r ^ 2 + 8 * (U_D_real d ζ r * A_real d r + D_real d ζ r * U_real d r) := by
          field_simp [hAr.ne', hDr.ne']
        rw [hlhs] at h1
        linarith
      linarith
    exact (le_div_iff₀ hDr).mpr (by linarith)
  have hA_inv : 1 / (1 - r) ≤ A_real d r := A_real_ge_inv_one_sub d hr0.le hr1
  calc (3 / 2 : ℝ) / (1 - r) = (3 / 2 : ℝ) * (1 / (1 - r)) := by ring
    _ ≤ (3 / 2 : ℝ) * A_real d r := mul_le_mul_of_nonneg_left hA_inv (by norm_num)
    _ ≤ D_deriv_real d ζ r / D_real d ζ r := hdiv_ge

private lemma no_other_boundary_zero (d : RecData) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) :
    Y_cl d ζ ≠ 0 := by
  intro hYζ
  obtain ⟨r₁, ⟨hr₁_pos, hr₁_lt⟩, hr₁_bd⟩ := D_real_deriv_lower_bound d hζ hζ1 hYζ
  have hD1_pos : 0 < D_real d ζ r₁ := D_real_pos d hζ hζ1 hr₁_pos hr₁_lt
  let c₀ : ℝ := D_real d ζ r₁ * (1 - r₁) ^ (3 / 2 : ℝ)
  have hc₀_pos : 0 < c₀ := by positivity [show 0 < 1 - r₁ by linarith]
  have hD_rpow : ∀ r ∈ Ico r₁ 1, c₀ * (1 - r) ^ (-(1 / 2 : ℝ)) ≤ D_real d ζ r * (1 - r) := by
    intro r hr
    have hr1r : r₁ ≤ r := hr.1
    have hderiv_log : ∀ t ∈ Set.uIcc r₁ r,
        HasDerivAt (fun x : ℝ => Real.log (D_real d ζ x)) (D_deriv_real d ζ t / D_real d ζ t) t := by
      intro t ht
      rw [Set.uIcc_of_le hr1r] at ht
      have ht0 : 0 < t := hr₁_pos.trans_le ht.1
      have ht1 : t < 1 := ht.2.trans_lt hr.2
      exact ((Real.hasDerivAt_log (D_real_pos d hζ hζ1 ht0 ht1).ne').comp t
        (D_real_hasDerivAt d hζ ht0.le ht1)).congr_deriv (by ring)
    have hcont_log : ContinuousOn (fun t : ℝ => D_deriv_real d ζ t / D_real d ζ t) (Icc r₁ r) := by
      refine ContinuousOn.div (D_deriv_real_continuousOn d hζ hr₁_pos.le hr.2)
        ((D_real_continuousOn d hζ).mono (fun t ht => ⟨hr₁_pos.le.trans ht.1, ht.2.trans_lt hr.2⟩))
        fun t ht => (D_real_pos d hζ hζ1 (hr₁_pos.trans_le ht.1) (ht.2.trans_lt hr.2)).ne'
    have hftc_log := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_log (hcont_log.intervalIntegrable_of_Icc hr1r)
    have hderiv_rhs : ∀ t ∈ Set.uIcc r₁ r,
        HasDerivAt (fun x : ℝ => -(3 / 2 : ℝ) * Real.log (1 - x)) ((3 / 2 : ℝ) / (1 - t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hr1r] at ht
      have h1t : 1 - t ≠ 0 := by linarith [ht.2, hr.2]
      have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
      refine (((Real.hasDerivAt_log h1t).comp t hlin).const_mul (-(3 / 2 : ℝ))).congr_deriv ?_
      ring
    have hcont_rhs : ContinuousOn (fun t : ℝ => (3 / 2 : ℝ) / (1 - t)) (Icc r₁ r) :=
      continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht => by
        dsimp; linarith [ht.2, hr.2]
    have hftc_rhs := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_rhs (hcont_rhs.intervalIntegrable_of_Icc hr1r)
    have hint_le : ∫ t in r₁..r, (3 / 2 : ℝ) / (1 - t) ≤
        ∫ t in r₁..r, D_deriv_real d ζ t / D_real d ζ t := by
      refine intervalIntegral.integral_mono_on hr1r (hcont_rhs.intervalIntegrable_of_Icc hr1r)
        (hcont_log.intervalIntegrable_of_Icc hr1r) fun t ht => ?_
      exact hr₁_bd t ⟨ht.1, ht.2.trans_lt hr.2⟩
    have hlog_ineq : Real.log (D_real d ζ r₁) + (3 / 2 : ℝ) * Real.log (1 - r₁) - (3 / 2 : ℝ) * Real.log (1 - r) ≤
        Real.log (D_real d ζ r) := by
      linarith
    have h1r₁ : 0 < 1 - r₁ := by linarith
    have h1r : 0 < 1 - r := by linarith [hr.2]
    have hDr_pos : 0 < D_real d ζ r := D_real_pos d hζ hζ1 (hr₁_pos.trans_le hr.1) hr.2
    have hexp_lhs : Real.exp (Real.log (D_real d ζ r₁) + (3 / 2 : ℝ) * Real.log (1 - r₁) -
        (3 / 2 : ℝ) * Real.log (1 - r)) =
        D_real d ζ r₁ * (1 - r₁) ^ (3 / 2 : ℝ) / (1 - r) ^ (3 / 2 : ℝ) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log hD1_pos]
      rw [mul_comm (3 / 2 : ℝ) (Real.log (1 - r₁)), mul_comm (3 / 2 : ℝ) (Real.log (1 - r)),
        ← Real.rpow_def_of_pos h1r₁, ← Real.rpow_def_of_pos h1r]
    have hexp_le := Real.exp_le_exp.mpr hlog_ineq
    rw [hexp_lhs, Real.exp_log hDr_pos] at hexp_le
    have hmul := mul_le_mul_of_nonneg_right hexp_le h1r.le
    have hpow_div : (1 - r) / (1 - r) ^ (3 / 2 : ℝ) = (1 - r) ^ (-(1 / 2 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one (1 - r)]
      rw [← Real.rpow_sub h1r]
      norm_num
    calc c₀ * (1 - r) ^ (-(1 / 2 : ℝ))
        = (D_real d ζ r₁ * (1 - r₁) ^ (3 / 2 : ℝ)) * ((1 - r) / (1 - r) ^ (3 / 2 : ℝ)) := by
            dsimp [c₀]; rw [hpow_div]
      _ = (D_real d ζ r₁ * (1 - r₁) ^ (3 / 2 : ℝ) / (1 - r) ^ (3 / 2 : ℝ)) * (1 - r) := by ring
      _ ≤ D_real d ζ r * (1 - r) := hmul
  have hRHS_lim : Tendsto (fun r : ℝ => D_real d ζ r * (1 - r)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hB_lim := radial_A_limit_at_boundary_zero d hζ hYζ
    have hBre_lim : Tendsto (fun r : ℝ => (ζ * A_fn d ((r : ℂ) * ζ)).re * (1 - r))
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have ht := Complex.continuous_re.continuousAt.tendsto.comp hB_lim
      have hcongr : (Complex.re ∘ fun r : ℝ => ζ * A_fn d ((r : ℂ) * ζ) * ((1 - r : ℝ) : ℂ)) =
          fun r : ℝ => (ζ * A_fn d ((r : ℂ) * ζ)).re * (1 - r) := by
        ext r; dsimp; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hcongr] at ht
      exact ht
    have hsub := (A_real_tendsto_inv_one_sub d).sub hBre_lim
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    have h0 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ r :=
      eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
        fun r hr _ => hr.le)
    have h1 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1 := (self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)
    filter_upwards [h0, h1] with r hr0 hr1
    rw [D_real_eq d hζ hr0 hr1]; ring
  have hLHS_top : Tendsto (fun r : ℝ => c₀ * (1 - r) ^ (-(1 / 2 : ℝ))) (𝓝[<] (1 : ℝ)) atTop := by
    have hsub : Tendsto (fun r : ℝ => (1 - r) ^ (1 / 2 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun r : ℝ => (1 - r) ^ (1 / 2 : ℝ)) :=
          (continuous_const.sub continuous_id).rpow continuous_const fun _ => Or.inr (by norm_num)
        have ht := (hc.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
        rw [sub_self, Real.zero_rpow (by norm_num)] at ht
        exact ht
      · filter_upwards [(self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)] with r hr
        exact Real.rpow_pos_of_pos (sub_pos.mpr hr) _
    have hinv : Tendsto (fun r : ℝ => ((1 - r) ^ (1 / 2 : ℝ))⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
      hsub.inv_tendsto_nhdsGT_zero
    have hcongr : (fun r : ℝ => ((1 - r) ^ (1 / 2 : ℝ))⁻¹) =ᶠ[𝓝[<] (1 : ℝ)]
        fun r : ℝ => (1 - r) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [(self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)] with r hr
      rw [Real.rpow_neg (sub_pos.mpr hr).le]
    exact (hinv.congr' hcongr).const_mul_atTop hc₀_pos
  have h1 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r ∈ Ico r₁ 1 := by
    have ha : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r₁ ≤ r :=
      eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds hr₁_lt) fun r hr _ => hr.le)
    have hb : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1 := (self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)
    exact ha.and hb
  have hTop_all : Tendsto (fun r : ℝ => D_real d ζ r * (1 - r)) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_atTop_mono' _ (h1.mono fun r hr => hD_rpow r hr) hLHS_top
  exact absurd (hTop_all.eventually (eventually_gt_atTop (1 : ℝ)) |>.and (hRHS_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
    fun ⟨r, hgt, hlt⟩ => by linarith

private lemma Y_cl_one_eq_zero (d : RecData) : Y_cl d 1 = 0 := by
  have hnorm_le : ∀ r ∈ Ico (0 : ℝ) 1, ‖Y_fn d (r : ℂ)‖ ≤ 1 - r := by
    intro r hr
    have hIA_eq : I_A d (r : ℂ) = ((r * U_real d r : ℝ) : ℂ) := by
      dsimp [I_A, U_real]
      have hterm : ∀ n : ℕ, (a_seq d n : ℂ) / ((n + 1 : ℕ) : ℂ) * (r : ℂ) ^ (n + 1) =
          (((a_seq d n / ((n : ℝ) + 1) * r ^ n) * r : ℝ) : ℂ) := by
        intro n; rw [pow_succ]; push_cast; ring
      have hs : Summable (fun n : ℕ => (a_seq d n / ((n : ℝ) + 1) * r ^ n) * r) :=
        (U_real_summable d hr.1 hr.2).mul_right r
      have hc : HasSum (fun n : ℕ => (((a_seq d n / ((n : ℝ) + 1) * r ^ n) * r : ℝ) : ℂ))
          (((∑' n : ℕ, (a_seq d n / ((n : ℝ) + 1) * r ^ n) * r : ℝ) : ℂ)) :=
        Complex.ofRealCLM.hasSum hs.hasSum
      rw [show (fun n : ℕ => (a_seq d n : ℂ) / ((n + 1 : ℕ) : ℂ) * (r : ℂ) ^ (n + 1)) =
          fun n : ℕ => (((a_seq d n / ((n : ℝ) + 1) * r ^ n) * r : ℝ) : ℂ) from funext hterm]
      rw [hc.tsum_eq, tsum_mul_right]; push_cast; ring
    have hru_ge : Real.log (1 / (1 - r)) ≤ r * U_real d r := by
      rw [r_mul_U_eq_integral d hr.1 hr.2]
      have hcont_lhs : ContinuousOn (fun t : ℝ => 1 / (1 - t)) (Icc 0 r) :=
        continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht => by
          dsimp; linarith [ht.2, hr.2]
      have hcont_rhs : ContinuousOn (A_real d) (Icc 0 r) :=
        (A_real_continuousOn d).mono (Icc_subset_Ico_right hr.2)
      have hint_le : ∫ t in (0 : ℝ)..r, 1 / (1 - t) ≤ ∫ t in (0 : ℝ)..r, A_real d t :=
        intervalIntegral.integral_mono_on hr.1 (hcont_lhs.intervalIntegrable_of_Icc hr.1)
          (hcont_rhs.intervalIntegrable_of_Icc hr.1) fun t ht => A_real_ge_inv_one_sub d ht.1 (ht.2.trans_lt hr.2)
      have hint_log : ∫ t in (0 : ℝ)..r, 1 / (1 - t) = Real.log (1 / (1 - r)) := by
        let G : ℝ → ℝ := fun t => -Real.log (1 - t)
        have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) r, HasDerivAt G (1 / (1 - t)) t := by
          intro t ht
          rw [Set.uIcc_of_le hr.1] at ht
          have h1t : 1 - t ≠ 0 := by linarith [ht.2, hr.2]
          have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
          refine ((Real.hasDerivAt_log h1t).comp t hlin).neg.congr_deriv ?_
          ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
          (hcont_lhs.intervalIntegrable_of_Icc hr.1)
        dsimp [G] at hftc
        rw [sub_zero, Real.log_one, neg_zero, sub_zero, ← Real.log_inv, ← one_div] at hftc
        exact hftc
      linarith
    have hnormY : ‖Y_fn d (r : ℂ)‖ = Real.exp (-(r * U_real d r)) := by
      dsimp [Y_fn]
      rw [hIA_eq, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    have h1r : 0 < 1 - r := by linarith [hr.2]
    rw [hnormY]
    calc Real.exp (-(r * U_real d r))
        ≤ Real.exp (-Real.log (1 / (1 - r))) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log (1 - r)) := by rw [one_div, Real.log_inv, neg_neg]
      _ = 1 - r := Real.exp_log h1r
  have hY_lim : Tendsto (fun r : ℝ => ‖Y_cl d (r : ℂ)‖) (𝓝[<] (1 : ℝ)) (𝓝 ‖Y_cl d 1‖) := by
    have h1 : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝[closedBall (0 : ℂ) 1] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
      have h0 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ r :=
        eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
          fun r hr _ => hr.le)
      have h1' : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1 := (self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)
      filter_upwards [h0, h1'] with r hr0 hr1
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact hr1.le
    exact ((Y_cl_continuousOn d 1 (mem_closedBall_zero_iff.mpr (by norm_num))).tendsto.comp h1).norm
  have hR_lim : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have hfreq : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), ‖Y_cl d (r : ℂ)‖ ≤ 1 - r := by
    have h0 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ r :=
      eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
        fun r hr _ => hr.le)
    have h1' : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1 := (self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)
    filter_upwards [h0, h1'] with r hr0 hr1
    have hrn : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
    rw [Y_cl_eq_Y_fn d hrn]
    exact hnorm_le r ⟨hr0, hr1⟩
  have hle0 : ‖Y_cl d 1‖ ≤ 0 := le_of_tendsto_of_tendsto hY_lim hR_lim hfreq
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

private lemma Y_cl_lower_bound (d : RecData) :
    ∃ c_Y : ℝ, 0 < c_Y ∧ ∀ z ∈ closedBall (0 : ℂ) 1, c_Y * ‖1 - z‖ ≤ ‖Y_cl d z‖ := by
  obtain ⟨d_lim, C_lin, hd_ne, hClin_pos, _, hexp⟩ :=
    boundary_zero_expansion d (ζ := 1) (by norm_num) (Y_cl_one_eq_zero d)
  have hd_pos : 0 < ‖d_lim‖ := norm_pos_iff.mpr hd_ne
  let δ₁ : ℝ := min (1 / 2) ((‖d_lim‖ / (2 * C_lin)) ^ 4)
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hnear : ∀ z ∈ closedBall (0 : ℂ) 1, ‖z - 1‖ < δ₁ → (‖d_lim‖ / 2) * ‖1 - z‖ ≤ ‖Y_cl d z‖ := by
    intro z hz hdist
    have hpow_le : C_lin * ‖z - 1‖ ^ (1 / 4 : ℝ) ≤ ‖d_lim‖ / 2 := by
      have h1 : ‖z - 1‖ ≤ (‖d_lim‖ / (2 * C_lin)) ^ (4 : ℝ) := by
        simpa using hdist.le.trans (min_le_right _ _)
      have h2 := Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hpow_eq : ((‖d_lim‖ / (2 * C_lin)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = ‖d_lim‖ / (2 * C_lin) := by
        rw [← Real.rpow_mul (by positivity)]; norm_num
      have h2' : ‖z - 1‖ ^ (1 / 4 : ℝ) ≤ ‖d_lim‖ / (2 * C_lin) := by
        calc ‖z - 1‖ ^ (1 / 4 : ℝ)
            ≤ ((‖d_lim‖ / (2 * C_lin)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := h2
          _ = ‖d_lim‖ / (2 * C_lin) := hpow_eq
      calc C_lin * ‖z - 1‖ ^ (1 / 4 : ℝ)
          ≤ C_lin * (‖d_lim‖ / (2 * C_lin)) := mul_le_mul_of_nonneg_left h2' hClin_pos.le
        _ = ‖d_lim‖ / 2 := by field_simp [hClin_pos.ne']
    have h54 : ‖z - 1‖ ^ (5 / 4 : ℝ) = ‖z - 1‖ ^ (1 / 4 : ℝ) * ‖z - 1‖ := by
      by_cases hz1 : z = 1
      · subst hz1; simp
      · have hp : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
        conv_rhs => rhs; rw [← Real.rpow_one ‖z - 1‖]
        rw [← Real.rpow_add hp]; norm_num
    have htri : ‖d_lim‖ * ‖z - 1‖ - ‖Y_cl d z - d_lim * (z - 1)‖ ≤ ‖Y_cl d z‖ := by
      have h := norm_add_le (Y_cl d z) (d_lim * (z - 1) - Y_cl d z)
      have heq : Y_cl d z + (d_lim * (z - 1) - Y_cl d z) = d_lim * (z - 1) := by ring
      rw [heq, norm_mul, norm_sub_rev (d_lim * (z - 1)) (Y_cl d z)] at h
      linarith
    have hexp_z := hexp z hz
    rw [norm_sub_rev z 1] at htri hpow_le
    rw [h54] at hexp_z
    calc (‖d_lim‖ / 2) * ‖1 - z‖
        = ‖d_lim‖ * ‖1 - z‖ - (‖d_lim‖ / 2) * ‖1 - z‖ := by ring
      _ ≤ ‖d_lim‖ * ‖1 - z‖ - (C_lin * ‖1 - z‖ ^ (1 / 4 : ℝ)) * ‖1 - z‖ := by gcongr
      _ = ‖d_lim‖ * ‖1 - z‖ - C_lin * (‖z - 1‖ ^ (1 / 4 : ℝ) * ‖z - 1‖) := by
          rw [norm_sub_rev z 1]; ring
      _ ≤ ‖d_lim‖ * ‖1 - z‖ - ‖Y_cl d z - d_lim * (z - 1)‖ := by linarith
      _ ≤ ‖Y_cl d z‖ := htri
  let S : Set ℂ := closedBall (0 : ℂ) 1 ∩ (ball (1 : ℂ) δ₁)ᶜ
  have hS_ne : S.Nonempty := by
    refine ⟨(-1 : ℂ), ?_⟩
    refine ⟨mem_closedBall_zero_iff.mpr (by norm_num), ?_⟩
    rw [mem_compl_iff, mem_ball, dist_eq_norm]
    have : ‖(-1 : ℂ) - 1‖ = 2 := by norm_num
    linarith [min_le_left (1 / 2 : ℝ) ((‖d_lim‖ / (2 * C_lin)) ^ 4)]
  have hS_compact : IsCompact S := (isCompact_closedBall 0 1).inter_right isOpen_ball.isClosed_compl
  have hS_cont : ContinuousOn (fun z : ℂ => ‖Y_cl d z‖) S :=
    ((Y_cl_continuousOn d).mono Set.inter_subset_left).norm
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hS_compact.exists_isMinOn hS_ne hS_cont
  have hz₀_ne1 : z₀ ≠ 1 := by
    intro h1
    have hmem := hz₀_mem.2
    rw [mem_compl_iff, mem_ball, h1, dist_self] at hmem
    exact hmem hδ₁_pos
  have hz₀_nz : Y_cl d z₀ ≠ 0 := by
    have hz₀_ball := mem_closedBall_zero_iff.mp hz₀_mem.1
    rcases lt_or_eq_of_le hz₀_ball with hlt | heq
    · rw [Y_cl_eq_Y_fn d hlt]; exact Y_fn_ne_zero d z₀
    · exact no_other_boundary_zero d heq hz₀_ne1
  have hm_pos : 0 < ‖Y_cl d z₀‖ := norm_pos_iff.mpr hz₀_nz
  refine ⟨min (‖d_lim‖ / 2) (‖Y_cl d z₀‖ / 2), by positivity, fun z hz => ?_⟩
  by_cases hdist : ‖z - 1‖ < δ₁
  · calc min (‖d_lim‖ / 2) (‖Y_cl d z₀‖ / 2) * ‖1 - z‖
        ≤ (‖d_lim‖ / 2) * ‖1 - z‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      _ ≤ ‖Y_cl d z‖ := hnear z hz hdist
  · have hzS : z ∈ S := ⟨hz, by rw [mem_compl_iff, mem_ball, dist_eq_norm]; exact hdist⟩
    have hmin_z : ‖Y_cl d z₀‖ ≤ ‖Y_cl d z‖ := hz₀_min hzS
    have h1z_le2 : ‖1 - z‖ ≤ 2 := by
      have hz' := mem_closedBall_zero_iff.mp hz
      calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (by norm_num) hz'
        _ = 2 := by norm_num
    calc min (‖d_lim‖ / 2) (‖Y_cl d z₀‖ / 2) * ‖1 - z‖
        ≤ (‖Y_cl d z₀‖ / 2) * ‖1 - z‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ ≤ (‖Y_cl d z₀‖ / 2) * 2 := mul_le_mul_of_nonneg_left h1z_le2 (by positivity)
      _ = ‖Y_cl d z₀‖ := by ring
      _ ≤ ‖Y_cl d z‖ := hmin_z



/-! ## Section 5: Coefficient bounds, Parseval for 1/H, and a_n -> 1 -/

private lemma A_fn_norm_le_div_one_sub (d : RecData) :
    ∃ C_A : ℝ, 0 < C_A ∧ ∀ z : ℂ, ‖z‖ < 1 →
      ‖A_fn d z‖ ≤ C_A * L_fn ‖z‖ ^ 2 / ‖1 - z‖ := by
  obtain ⟨c_Y, hcY_pos, hcY⟩ := Y_cl_lower_bound d
  obtain ⟨C_1, hC1_pos, hC1⟩ := Y_fn_deriv_bound d
  refine ⟨C_1 / c_Y, by positivity, fun z hz => ?_⟩
  have hz1 : 1 - z ≠ 0 := by
    intro h0
    have heq : z = 1 := by linear_combination -h0
    rw [heq, norm_one] at hz
    linarith
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr hz1
  have hY_ge : c_Y * ‖1 - z‖ ≤ ‖Y_fn d z‖ := by
    rw [← Y_cl_eq_Y_fn d hz]
    exact hcY z (mem_closedBall_zero_iff.mpr hz.le)
  have hY_pos : 0 < ‖Y_fn d z‖ := lt_of_lt_of_le (mul_pos hcY_pos h1z_pos) hY_ge
  have hderiv := Y_fn_deriv_eq d hz
  have hmul : ‖deriv (Y_fn d) z‖ = ‖A_fn d z‖ * ‖Y_fn d z‖ := by
    rw [hderiv, norm_mul, norm_neg]
  have hbd : ‖A_fn d z‖ * (c_Y * ‖1 - z‖) ≤ C_1 * L_fn ‖z‖ ^ 2 := by
    calc ‖A_fn d z‖ * (c_Y * ‖1 - z‖)
        ≤ ‖A_fn d z‖ * ‖Y_fn d z‖ := mul_le_mul_of_nonneg_left hY_ge (norm_nonneg _)
      _ = ‖deriv (Y_fn d) z‖ := hmul.symm
      _ ≤ C_1 * L_fn ‖z‖ ^ 2 := hC1 z hz
  calc ‖A_fn d z‖
      ≤ (C_1 * L_fn ‖z‖ ^ 2) / (c_Y * ‖1 - z‖) := (le_div_iff₀ (mul_pos hcY_pos h1z_pos)).mpr hbd
    _ = (C_1 / c_Y) * L_fn ‖z‖ ^ 2 / ‖1 - z‖ := by ring

private lemma circle_dist_lower_bound {r θ : ℝ} (hr12 : 1 / 2 ≤ r) (hr1 : r < 1)
    (hθ1 : -Real.pi ≤ θ) (hθ2 : θ ≤ Real.pi) :
    ((1 - r) + |θ|) / (2 * Real.pi) ≤ ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsin_ge : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
    have h1 : 0 ≤ |θ| / 2 := by positivity
    have h2 : |θ| / 2 ≤ Real.pi / 2 := by
      have : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ1, hθ2⟩
      linarith
    have hsin := Real.mul_le_sin h1 h2
    have hmul : 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi := by field_simp [hpi_pos.ne']
    rw [hmul] at hsin
    rcases le_total 0 θ with hθ0 | hθ0
    · rw [abs_of_nonneg hθ0] at hsin ⊢
      exact hsin.trans (le_abs_self _)
    · rw [abs_of_nonpos hθ0] at hsin ⊢
      have heq : Real.sin (-θ / 2) = -Real.sin (θ / 2) := by
        rw [show -θ / 2 = -(θ / 2) by ring, Real.sin_neg]
      rw [heq] at hsin
      exact hsin.trans (neg_le_abs _)
  have hsin_sq : (|θ| / Real.pi) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hsin_ge 2
    simpa [sq_abs] using h1
  have hcos_eq : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h2
    linarith
  have hnorm_sq : ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
    have hexp' : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
        ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    rw [← Complex.normSq_eq_norm_sq, hexp', Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, zero_sub, zero_add]
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc _
        = 1 - 2 * r * Real.cos θ + r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = 1 - 2 * r * Real.cos θ + r ^ 2 := by rw [hsc, mul_one]
      _ = (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by ring
      _ = (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by rw [hcos_eq]; ring
  have hpi2 : 1 ≤ 2 * Real.pi ^ 2 := by
    have : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  have hsq_le : (((1 - r) + |θ|) / (2 * Real.pi)) ^ 2 ≤
      ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := by
    have hsum_sq : ((1 - r) + |θ|) ^ 2 ≤ 2 * ((1 - r) ^ 2 + |θ| ^ 2) := by
      nlinarith [sq_nonneg ((1 - r) - |θ|)]
    calc (((1 - r) + |θ|) / (2 * Real.pi)) ^ 2
        = ((1 - r) + |θ|) ^ 2 / (4 * Real.pi ^ 2) := by ring
      _ ≤ (2 * ((1 - r) ^ 2 + |θ| ^ 2)) / (4 * Real.pi ^ 2) := by gcongr
      _ = (1 / (2 * Real.pi ^ 2)) * (1 - r) ^ 2 + (1 / 2) * (|θ| / Real.pi) ^ 2 := by
          field_simp [hpi_pos.ne']; ring
      _ ≤ 1 * (1 - r) ^ 2 + (4 * r) * Real.sin (θ / 2) ^ 2 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hpi2) (sq_nonneg _)
          · exact mul_le_mul (by linarith) hsin_sq (sq_nonneg _) (by linarith)
      _ = (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by ring
      _ = ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := hnorm_sq.symm
  exact le_of_sq_le_sq hsq_le (norm_nonneg _)

private lemma integral_one_div_add_abs_le (n : ℕ) (hn : 1 ≤ n) :
    ∫ θ in (-Real.pi)..Real.pi, 1 / (1 / ((n : ℝ) + 1) + |θ|) ≤ 6 * Real.log ((n : ℝ) + 2) := by
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hcont1 : ContinuousOn (fun θ : ℝ => 1 / (δ + |θ|)) (Icc (-Real.pi) 0) :=
    continuousOn_const.div (continuousOn_const.add continuous_abs.continuousOn) fun θ _ => by
      dsimp; linarith [abs_nonneg θ]
  have hcont2 : ContinuousOn (fun θ : ℝ => 1 / (δ + |θ|)) (Icc 0 Real.pi) :=
    continuousOn_const.div (continuousOn_const.add continuous_abs.continuousOn) fun θ _ => by
      dsimp; linarith [abs_nonneg θ]
  have hsplit : ∫ θ in (-Real.pi)..Real.pi, 1 / (δ + |θ|) =
      (∫ θ in (-Real.pi)..0, 1 / (δ + |θ|)) + ∫ θ in (0 : ℝ)..Real.pi, 1 / (δ + |θ|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont1.intervalIntegrable_of_Icc (by linarith [Real.pi_pos]))
      (hcont2.intervalIntegrable_of_Icc Real.pi_pos.le)).symm
  have hneg_eq : ∫ θ in (-Real.pi)..0, 1 / (δ + |θ|) = ∫ θ in (0 : ℝ)..Real.pi, 1 / (δ + θ) := by
    have hsub := intervalIntegral.integral_comp_neg (fun θ : ℝ => 1 / (δ + |θ|)) (a := (0 : ℝ)) (b := Real.pi)
    simp only [neg_zero] at hsub
    have hcongr : ∫ θ in (0 : ℝ)..Real.pi, 1 / (δ + |-θ|) = ∫ θ in (0 : ℝ)..Real.pi, 1 / (δ + θ) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      rw [abs_neg, abs_of_nonneg hθ.1]
    rw [← hsub, hcongr]
  have hpos_eq : ∫ θ in (0 : ℝ)..Real.pi, 1 / (δ + |θ|) = ∫ θ in (0 : ℝ)..Real.pi, 1 / (δ + θ) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    rw [abs_of_nonneg hθ.1]
  have hint_pos : ∫ θ in (0 : ℝ)..Real.pi, 1 / (δ + θ) = Real.log (1 + Real.pi / δ) := by
    let G : ℝ → ℝ := fun θ => Real.log (δ + θ)
    have hG_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt G (1 / (δ + θ)) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      have hne : δ + θ ≠ 0 := by linarith [hθ.1]
      have hlin : HasDerivAt (fun x : ℝ => δ + x) 1 θ := (hasDerivAt_id θ).const_add δ
      refine ((Real.hasDerivAt_log hne).comp θ hlin).congr_deriv ?_
      ring
    have hcont_p : ContinuousOn (fun θ : ℝ => 1 / (δ + θ)) (Icc 0 Real.pi) :=
      continuousOn_const.div (continuousOn_const.add continuousOn_id) fun θ hθ => by
        dsimp; linarith [hθ.1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont_p.intervalIntegrable_of_Icc Real.pi_pos.le)
    dsimp [G] at hftc
    rw [add_zero, ← Real.log_div (by linarith [Real.pi_pos]) hδ_pos.ne'] at hftc
    rw [hftc]
    congr 1; field_simp [hδ_pos.ne']
  have hlog_le : Real.log (1 + Real.pi / δ) ≤ 3 * Real.log ((n : ℝ) + 2) := by
    have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpoly : 1 + Real.pi / δ ≤ ((n : ℝ) + 2) ^ 3 := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have heq : 1 + Real.pi / δ = 1 + Real.pi * ((n : ℝ) + 1) := by
        dsimp [δ]; rw [one_div, div_inv_eq_mul]
      have hn0 : (0 : ℝ) ≤ n := by positivity
      rw [heq]
      calc 1 + Real.pi * ((n : ℝ) + 1) ≤ 1 + 4 * ((n : ℝ) + 1) := by gcongr
        _ ≤ ((n : ℝ) + 2) ^ 3 := by nlinarith [sq_nonneg (n : ℝ), pow_nonneg hn0 3]
    have hle := Real.log_le_log (by positivity) hpoly
    rw [Real.log_pow] at hle
    simpa using hle
  rw [hsplit, hneg_eq, hpos_eq, hint_pos]
  linarith

private lemma one_sub_inv_pow_ge (n : ℕ) (hn : 1 ≤ n) :
    (1 / 4 : ℝ) ≤ (1 - 1 / ((n : ℝ) + 1)) ^ n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hstep : 1 - 1 / ((n : ℝ) + 1) = (1 + 1 / (n : ℝ))⁻¹ := by
    field_simp [hn_pos.ne']; ring
  rw [hstep, inv_pow]
  have hle_exp : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
      simpa [add_comm] using Real.add_one_le_exp (1 / (n : ℝ))
    have hpow := pow_le_pow_left₀ (by positivity) h1 n
    have hexp : (Real.exp (1 / (n : ℝ))) ^ n = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1; field_simp [hn_pos.ne']
    linarith
  have hexp4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  simpa [one_div] using inv_anti₀ (by positivity) (hle_exp.trans hexp4)

private lemma a_seq_le_log_cube (d : RecData) :
    ∃ C_a : ℝ, 0 < C_a ∧ ∀ n : ℕ, a_seq d n ≤ C_a * Real.log ((n : ℝ) + 2) ^ 3 := by
  obtain ⟨C_A, hCA_pos, hCA⟩ := A_fn_norm_le_div_one_sub d
  let C_1 : ℝ := max (a_seq d 0 / Real.log 2 ^ 3) (216 * C_A)
  have hlog2_pos : 0 < Real.log 2 := half_lt_log_two.trans' (by norm_num)
  refine ⟨C_1, by positivity, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_add]
    calc a_seq d 0 = (a_seq d 0 / Real.log 2 ^ 3) * Real.log 2 ^ 3 := by field_simp [hlog2_pos.ne']
      _ ≤ C_1 * Real.log 2 ^ 3 := by gcongr; exact le_max_left _ _
  · let r : ℝ := 1 - 1 / ((n : ℝ) + 1)
    have hr12 : 1 / 2 ≤ r := by
      dsimp [r]
      have : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
      have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    have hr0 : 0 ≤ r := by linarith
    have hr1 : r < 1 := by dsimp [r]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hcoeff := circle_fourier_coeff (c := fun k : ℕ => (a_seq d k : ℂ)) (r := r) hr0
      (by simpa [Complex.norm_real, Real.norm_of_nonneg (a_pos d _).le] using a_summable_real d hr0 hr1)
      n
    have hfc_eq : (fun θ : ℝ => (∑' k : ℕ, (a_seq d k : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) =
        fun θ : ℝ => A_fn d ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := rfl
    rw [hfc_eq] at hcoeff
    -- Shift integral from [0, 2π] to [-π, π] via periodicity
    let g : ℝ → ℂ := fun θ => A_fn d ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
      Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))
    have hg_per : Function.Periodic g (2 * Real.pi) := by
      intro θ
      dsimp [g]
      have h1 : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ)) := by
        rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) + (2 * Real.pi : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have h2 : Complex.exp (-Complex.I * (n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
        rw [show -Complex.I * (n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
            -Complex.I * (n : ℂ) * (θ : ℂ) - (n : ℕ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, div_one]
      rw [h1, h2]
    have hg_cont : Continuous g := by
      have hcA : Continuous (fun θ : ℝ => A_fn d ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
        refine continuous_tsum (fun k => by fun_prop) (a_summable_real d hr0 hr1) fun k θ => ?_
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hr0, Real.norm_of_nonneg (a_pos d k).le,
          mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hcA.mul ((continuous_const.mul Complex.continuous_ofReal).cexp)
    have hint_shift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = ∫ θ in (-Real.pi)..Real.pi, g θ := by
      have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
          (∫ θ in (0 : ℝ)..Real.pi, g θ) + ∫ θ in Real.pi..(2 * Real.pi), g θ :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
      have h2 : ∫ θ in Real.pi..(2 * Real.pi), g θ = ∫ θ in (-Real.pi)..0, g θ := by
        have hsub := intervalIntegral.integral_comp_add_right g (2 * Real.pi) (a := -Real.pi) (b := 0)
        simp only [zero_add] at hsub
        rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hsub
        have hcongr : (fun θ : ℝ => g (θ + 2 * Real.pi)) = g := funext hg_per
        rw [hcongr] at hsub
        exact hsub.symm
      have h3 : ∫ θ in (-Real.pi)..Real.pi, g θ =
          (∫ θ in (-Real.pi)..0, g θ) + ∫ θ in (0 : ℝ)..Real.pi, g θ :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
      rw [h1, h2, h3, add_comm]
    have hcoeff_sym : (2 * Real.pi : ℂ) * ((a_seq d n : ℂ) * (r : ℂ) ^ n) =
        ∫ θ in (-Real.pi)..Real.pi, g θ := by
      rw [← hint_shift]; exact hcoeff.symm
    have hL_le : L_fn r ≤ 3 * Real.log ((n : ℝ) + 2) := by
      dsimp [L_fn]
      have h1r : 1 - r = 1 / ((n : ℝ) + 1) := by dsimp [r]; ring
      rw [h1r, one_div_one_div]
      have hlog_ge : 1 ≤ 2 * Real.log ((n : ℝ) + 2) := by
        have h1 := half_lt_log_two
        have h2 : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
          Real.log_le_log (by norm_num) (by linarith [show (0 : ℝ) ≤ n by positivity])
        linarith
      have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith
    have hL_nn : 0 ≤ L_fn r := by linarith [L_fn_ge_one hr0 hr1]
    let M_r : ℝ := 2 * Real.pi * C_A * (3 * Real.log ((n : ℝ) + 2)) ^ 2
    have hMr_nn : 0 ≤ M_r := by positivity
    have hbound_pt : ∀ θ ∈ Icc (-Real.pi) Real.pi,
        ‖g θ‖ ≤ M_r * (1 / (1 / ((n : ℝ) + 1) + |θ|)) := by
      intro θ hθ
      have hz_norm : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hz_lt : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ < 1 := by rw [hz_norm]; exact hr1
      have hA_bd := hCA ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) hz_lt
      rw [hz_norm] at hA_bd
      have hdist := circle_dist_lower_bound hr12 hr1 hθ.1 hθ.2
      have h1r_eq : 1 - r = 1 / ((n : ℝ) + 1) := by dsimp [r]; ring
      rw [h1r_eq] at hdist
      have hden_pos : 0 < (1 / ((n : ℝ) + 1) + |θ|) / (2 * Real.pi) := by positivity [Real.pi_pos]
      have hinv_le : (‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖)⁻¹ ≤
          (2 * Real.pi) * (1 / (1 / ((n : ℝ) + 1) + |θ|)) := by
        calc (‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖)⁻¹
            ≤ ((1 / ((n : ℝ) + 1) + |θ|) / (2 * Real.pi))⁻¹ := inv_anti₀ hden_pos hdist
          _ = (2 * Real.pi) * (1 / (1 / ((n : ℝ) + 1) + |θ|)) := by
              have h1n_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) + |θ| := by positivity
              field_simp [Real.pi_pos.ne', h1n_pos.ne']
      have hexp_norm : ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [show -Complex.I * (n : ℂ) * (θ : ℂ) = (-((n : ℝ) * θ) : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      dsimp [g]
      rw [norm_mul, hexp_norm, mul_one]
      calc ‖A_fn d ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖
          ≤ C_A * L_fn r ^ 2 / ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := hA_bd
        _ = (C_A * L_fn r ^ 2) * (‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (C_A * (3 * Real.log ((n : ℝ) + 2)) ^ 2) *
              ((2 * Real.pi) * (1 / (1 / ((n : ℝ) + 1) + |θ|))) := by gcongr
        _ = M_r * (1 / (1 / ((n : ℝ) + 1) + |θ|)) := by dsimp [M_r]; ring
    have hcont_rhs : ContinuousOn (fun θ : ℝ => M_r * (1 / (1 / ((n : ℝ) + 1) + |θ|))) (Icc (-Real.pi) Real.pi) :=
      continuousOn_const.mul (continuousOn_const.div (continuousOn_const.add continuous_abs.continuousOn)
        fun θ _ => by dsimp; linarith [abs_nonneg θ, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    have hnorm_int : ‖∫ θ in (-Real.pi)..Real.pi, g θ‖ ≤
        ∫ θ in (-Real.pi)..Real.pi, M_r * (1 / (1 / ((n : ℝ) + 1) + |θ|)) :=
      intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
        (Eventually.of_forall fun θ hθ => hbound_pt θ ⟨hθ.1.le, hθ.2⟩)
        (hcont_rhs.intervalIntegrable_of_Icc (by linarith [Real.pi_pos]))
    have hlhs_norm : ‖(2 * Real.pi : ℂ) * ((a_seq d n : ℂ) * (r : ℂ) ^ n)‖ =
        2 * Real.pi * (a_seq d n * r ^ n) := by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        norm_mul, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (by positivity [Real.pi_pos]),
        Complex.norm_real, Real.norm_of_nonneg (a_pos d n).le,
        Complex.norm_real, Real.norm_of_nonneg hr0]
    have hpi_ne : 2 * Real.pi ≠ 0 := by positivity [Real.pi_pos]
    have hrn_ge : (1 / 4 : ℝ) ≤ r ^ n := one_sub_inv_pow_ge n hn
    have hint_le := integral_one_div_add_abs_le n hn
    have har_le : 2 * Real.pi * (a_seq d n * r ^ n) ≤
        2 * Real.pi * (54 * C_A * Real.log ((n : ℝ) + 2) ^ 3) := by
      calc 2 * Real.pi * (a_seq d n * r ^ n)
          = ‖(2 * Real.pi : ℂ) * ((a_seq d n : ℂ) * (r : ℂ) ^ n)‖ := hlhs_norm.symm
        _ = ‖∫ θ in (-Real.pi)..Real.pi, g θ‖ := by rw [hcoeff_sym]
        _ ≤ ∫ θ in (-Real.pi)..Real.pi, M_r * (1 / (1 / ((n : ℝ) + 1) + |θ|)) := hnorm_int
        _ = M_r * ∫ θ in (-Real.pi)..Real.pi, 1 / (1 / ((n : ℝ) + 1) + |θ|) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ M_r * (6 * Real.log ((n : ℝ) + 2)) := mul_le_mul_of_nonneg_left hint_le hMr_nn
        _ = 2 * Real.pi * (54 * C_A * Real.log ((n : ℝ) + 2) ^ 3) := by dsimp [M_r]; ring
    have har_le' : a_seq d n * r ^ n ≤ 54 * C_A * Real.log ((n : ℝ) + 2) ^ 3 :=
      le_of_mul_le_mul_left har_le (by positivity [Real.pi_pos])
    calc a_seq d n = (a_seq d n * r ^ n) / r ^ n := by
          have : r ^ n ≠ 0 := by linarith
          field_simp [this]
      _ ≤ (54 * C_A * Real.log ((n : ℝ) + 2) ^ 3) / (1 / 4) := by
          apply div_le_div₀ (by positivity [log_add_two_pos n]) har_le' (by norm_num) hrn_ge
      _ = 216 * C_A * Real.log ((n : ℝ) + 2) ^ 3 := by ring
      _ ≤ C_1 * Real.log ((n : ℝ) + 2) ^ 3 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (log_add_two_pos n).le 3)

private lemma harmonic_sum_le_log (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), 1 / ((i : ℝ) + 1) ≤ 3 * Real.log ((n : ℝ) + 2) := by
  have htail : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 2) ≤ Real.log ((n : ℝ) + 1) := by
    induction n with
    | zero => simp [Real.log_one]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep : 1 / ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) := by
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        rw [← Real.log_div hn2.ne' hn1.ne']
        have h1 : 1 / ((n : ℝ) + 2) = 1 - ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
          field_simp [hn2.ne']; ring
        rw [h1]
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hn2 hn1)
        have hinv : (((n : ℝ) + 2) / ((n : ℝ) + 1))⁻¹ = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
          field_simp [hn1.ne', hn2.ne']
        rwa [hinv] at hlog
      rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring]
      linarith
  have hshift : ∑ i ∈ Finset.range (n + 1), 1 / ((i : ℝ) + 1) =
      1 + ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 2) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one]
    rw [add_comm]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have h1 : 1 ≤ 2 * Real.log ((n : ℝ) + 2) := by
    have := half_lt_log_two
    have := Real.log_le_log (by norm_num) (by linarith [show (0 : ℝ) ≤ n by positivity] : (2 : ℝ) ≤ (n : ℝ) + 2)
    linarith
  have h2 : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  linarith

private lemma e_seq_le_log_seven (d : RecData) :
    ∃ C_e : ℝ, 0 < C_e ∧ ∀ n : ℕ, e_seq d n ≤ C_e * Real.log ((n : ℝ) + 2) ^ 7 := by
  obtain ⟨C_a, hCa_pos, hCa⟩ := a_seq_le_log_cube d
  refine ⟨12 * C_a ^ 2, by positivity, fun n => ?_⟩
  have hlog_n : 0 < Real.log ((n : ℝ) + 2) := log_add_two_pos n
  have hsym : ∑ i ∈ Finset.range (n + 1), 1 / (((n - i : ℕ) : ℝ) + 1) =
      ∑ i ∈ Finset.range (n + 1), 1 / ((i : ℝ) + 1) := by
    rw [← Finset.sum_range_reflect (fun i => 1 / ((i : ℝ) + 1)) (n + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n + 1 - 1 - i = n - i by omega]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (1 - d.K i (n - i)) * a_seq d i * a_seq d (n - i) ≤
        2 * C_a ^ 2 * Real.log ((n : ℝ) + 2) ^ 6 * (1 / ((i : ℝ) + 1) + 1 / (((n - i : ℕ) : ℝ) + 1)) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hK := (d.hK i (n - i)).2.2
    have hi_log : Real.log ((i : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hin 2)
    have hni_log : Real.log (((n - i : ℕ) : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le n i) 2)
    have hai := (hCa i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_add_two_pos i).le hi_log 3) hCa_pos.le)
    have hani := (hCa (n - i)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_add_two_pos _).le hni_log 3) hCa_pos.le)
    calc (1 - d.K i (n - i)) * a_seq d i * a_seq d (n - i)
        ≤ (2 / ((i : ℝ) + 1) + 2 / (((n - i : ℕ) : ℝ) + 1)) * (a_seq d i * a_seq d (n - i)) := by
          rw [mul_assoc (1 - d.K i (n - i))]
          exact mul_le_mul_of_nonneg_right hK (mul_nonneg (a_pos d i).le (a_pos d (n - i)).le)
      _ ≤ (2 * (1 / ((i : ℝ) + 1) + 1 / (((n - i : ℕ) : ℝ) + 1))) *
            ((C_a * Real.log ((n : ℝ) + 2) ^ 3) * (C_a * Real.log ((n : ℝ) + 2) ^ 3)) := by
          apply mul_le_mul (by ring_nf; rfl) (mul_le_mul hai hani (a_pos d _).le (by positivity))
            (mul_nonneg (a_pos d i).le (a_pos d _).le) (by positivity)
      _ = 2 * C_a ^ 2 * Real.log ((n : ℝ) + 2) ^ 6 * (1 / ((i : ℝ) + 1) + 1 / (((n - i : ℕ) : ℝ) + 1)) := by ring
  dsimp [e_seq]
  calc ∑ i ∈ Finset.range (n + 1), (1 - d.K i (n - i)) * a_seq d i * a_seq d (n - i)
      ≤ ∑ i ∈ Finset.range (n + 1),
          2 * C_a ^ 2 * Real.log ((n : ℝ) + 2) ^ 6 * (1 / ((i : ℝ) + 1) + 1 / (((n - i : ℕ) : ℝ) + 1)) :=
        Finset.sum_le_sum hterm
    _ = 2 * C_a ^ 2 * Real.log ((n : ℝ) + 2) ^ 6 *
          (∑ i ∈ Finset.range (n + 1), 1 / ((i : ℝ) + 1) +
            ∑ i ∈ Finset.range (n + 1), 1 / (((n - i : ℕ) : ℝ) + 1)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = 4 * C_a ^ 2 * Real.log ((n : ℝ) + 2) ^ 6 * ∑ i ∈ Finset.range (n + 1), 1 / ((i : ℝ) + 1) := by
        rw [hsym]; ring
    _ ≤ 4 * C_a ^ 2 * Real.log ((n : ℝ) + 2) ^ 6 * (3 * Real.log ((n : ℝ) + 2)) := by
        gcongr; exact harmonic_sum_le_log n
    _ = 12 * C_a ^ 2 * Real.log ((n : ℝ) + 2) ^ 7 := by ring

private lemma y_seq_norm_le (d : RecData) :
    ∃ C_y : ℝ, 0 < C_y ∧ ∀ n : ℕ, ‖y_seq d n‖ ≤ C_y * Real.log ((n : ℝ) + 2) ^ 7 / ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨C_e, hCe_pos, hCe⟩ := e_seq_le_log_seven d
  let M_y : ℝ := ∑' n : ℕ, ‖y_seq d n‖
  have hy_sum := y_seq_summable d
  have hMy_pos : 0 < M_y := by
    have h0 : ‖y_seq d 0‖ ≤ M_y := hy_sum.le_tsum 0 (fun k _ => norm_nonneg _)
    rw [y_seq_zero, norm_one] at h0; linarith
  have hlog2_pos : 0 < Real.log 2 := half_lt_log_two.trans' (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := hlog2_pos.trans (Real.log_lt_log (by norm_num) (by norm_num))
  let C_y : ℝ := max (1 / Real.log 2 ^ 7) (max (4 * ‖y_seq d 1‖ / Real.log 3 ^ 7) (9 * C_e * M_y))
  refine ⟨C_y, by positivity, fun n => ?_⟩
  rcases n with _ | _ | m
  · simp only [Nat.cast_zero, zero_add, one_pow, div_one, y_seq_zero, norm_one]
    calc (1 : ℝ) = (1 / Real.log 2 ^ 7) * Real.log 2 ^ 7 := by field_simp [hlog2_pos.ne']
      _ ≤ C_y * Real.log 2 ^ 7 := by gcongr; exact le_max_left _ _
  · simp only [Nat.zero_add, Nat.cast_one]
    have h3 : (1 : ℝ) + 2 = 3 := by norm_num
    have h2 : ((1 : ℝ) + 1) ^ 2 = 4 := by norm_num
    rw [h3, h2]
    calc ‖y_seq d 1‖ = (4 * ‖y_seq d 1‖ / Real.log 3 ^ 7) * Real.log 3 ^ 7 / 4 := by
          field_simp [hlog3_pos.ne']
      _ ≤ C_y * Real.log 3 ^ 7 / 4 := by
          gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
  · have hrec := y_seq_rec d m
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hm3_pos : (0 : ℝ) < (m : ℝ) + 3 := by positivity
    have hnorm_rec : ((m : ℝ) + 2) * ((m : ℝ) + 1) * ‖y_seq d (m + 2)‖ =
        ‖∑ i ∈ Finset.range (m + 1), (e_seq d i : ℂ) * y_seq d (m - i)‖ := by
      have h1 := congrArg norm hrec
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at h1
      push_cast at h1; exact h1
    have hsum_le : ‖∑ i ∈ Finset.range (m + 1), (e_seq d i : ℂ) * y_seq d (m - i)‖ ≤
        C_e * Real.log ((m : ℝ) + 2) ^ 7 * M_y := by
      calc ‖∑ i ∈ Finset.range (m + 1), (e_seq d i : ℂ) * y_seq d (m - i)‖
          ≤ ∑ i ∈ Finset.range (m + 1), ‖(e_seq d i : ℂ) * y_seq d (m - i)‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range (m + 1), e_seq d i * ‖y_seq d (m - i)‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (e_nonneg d i)]
        _ ≤ ∑ i ∈ Finset.range (m + 1), (C_e * Real.log ((m : ℝ) + 2) ^ 7) * ‖y_seq d (m - i)‖ := by
            refine Finset.sum_le_sum fun i hi => ?_
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hi_log : Real.log ((i : ℝ) + 2) ≤ Real.log ((m : ℝ) + 2) :=
              Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right him 2)
            have he_le : e_seq d i ≤ C_e * Real.log ((m : ℝ) + 2) ^ 7 :=
              (hCe i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_add_two_pos i).le hi_log 7) hCe_pos.le)
            exact mul_le_mul_of_nonneg_right he_le (norm_nonneg _)
        _ = C_e * Real.log ((m : ℝ) + 2) ^ 7 * ∑ i ∈ Finset.range (m + 1), ‖y_seq d (m - i)‖ := by
            rw [← Finset.mul_sum]
        _ = C_e * Real.log ((m : ℝ) + 2) ^ 7 * ∑ i ∈ Finset.range (m + 1), ‖y_seq d i‖ := by
            congr 1
            rw [← Finset.sum_range_reflect (fun i => ‖y_seq d i‖) (m + 1)]
            refine Finset.sum_congr rfl fun i hi => ?_
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [show m + 1 - 1 - i = m - i by omega]
        _ ≤ C_e * Real.log ((m : ℝ) + 2) ^ 7 * M_y := by
            exact mul_le_mul_of_nonneg_left (hy_sum.sum_le_tsum _ (fun _ _ => norm_nonneg _))
              (mul_nonneg hCe_pos.le (pow_nonneg (log_add_two_pos m).le 7))
    have hdenom : ((m : ℝ) + 3) ^ 2 ≤ 9 * (((m : ℝ) + 2) * ((m : ℝ) + 1)) := by
      have hm0 : (0 : ℝ) ≤ m := by positivity
      nlinarith
    have hlog_m : Real.log ((m : ℝ) + 2) ≤ Real.log (((m + 2 : ℕ) : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    have hdiv_le : 1 / (((m : ℝ) + 2) * ((m : ℝ) + 1)) ≤ 9 / ((m : ℝ) + 3) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hm2_pos hm1_pos) (sq_pos_of_pos hm3_pos)]
      linarith
    calc ‖y_seq d (m + 2)‖
        = ‖∑ i ∈ Finset.range (m + 1), (e_seq d i : ℂ) * y_seq d (m - i)‖ / (((m : ℝ) + 2) * ((m : ℝ) + 1)) := by
          rw [← hnorm_rec]; field_simp [hm2_pos.ne', hm1_pos.ne']
      _ ≤ (C_e * Real.log ((m : ℝ) + 2) ^ 7 * M_y) / (((m : ℝ) + 2) * ((m : ℝ) + 1)) :=
          div_le_div_of_nonneg_right hsum_le (mul_pos hm2_pos hm1_pos).le
      _ = (C_e * Real.log ((m : ℝ) + 2) ^ 7 * M_y) * (1 / (((m : ℝ) + 2) * ((m : ℝ) + 1))) := by ring
      _ ≤ (C_e * Real.log (((m + 2 : ℕ) : ℝ) + 2) ^ 7 * M_y) * (9 / ((m : ℝ) + 3) ^ 2) := by
          apply mul_le_mul _ hdiv_le (by positivity) (by positivity [log_add_two_pos (m + 2)])
          gcongr; exact (log_add_two_pos m).le
      _ = (9 * C_e * M_y) * Real.log (((m + 2 : ℕ) : ℝ) + 2) ^ 7 / (((m + 2 : ℕ) : ℝ) + 1) ^ 2 := by
          push_cast; ring
      _ ≤ C_y * Real.log (((m + 2 : ℕ) : ℝ) + 2) ^ 7 / (((m + 2 : ℕ) : ℝ) + 1) ^ 2 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
              (pow_nonneg (log_add_two_pos (m + 2)).le 7))
            (by positivity)

private noncomputable def h_seq (d : RecData) (n : ℕ) : ℂ :=
  -∑' k : ℕ, y_seq d (k + n + 1)

private lemma h_seq_diff (d : RecData) (n : ℕ) : h_seq d (n + 1) - h_seq d n = y_seq d (n + 1) := by
  have hy_s : Summable (fun k : ℕ => y_seq d (k + n + 1)) :=
    (y_seq_summable d).of_norm.comp_injective fun i j h => by omega
  dsimp [h_seq]
  rw [hy_s.tsum_eq_zero_add]
  have hshift : (fun k : ℕ => y_seq d (k + 1 + n + 1)) = fun k : ℕ => y_seq d (k + (n + 1) + 1) := by
    ext k; congr 1; omega
  rw [zero_add, hshift]
  ring

private lemma h_seq_zero (d : RecData) : h_seq d 0 = 1 := by
  have hy_s : Summable (y_seq d) := (y_seq_summable d).of_norm
  have hsum1 : ∑' n : ℕ, y_seq d n = Y_cl d 1 := by
    dsimp [Y_cl]
    congr 1; ext n; simp
  rw [Y_cl_one_eq_zero d] at hsum1
  have hsplit := hy_s.tsum_eq_zero_add
  rw [hsum1, y_seq_zero] at hsplit
  dsimp [h_seq]
  have heq : (fun k : ℕ => y_seq d (k + 0 + 1)) = fun k : ℕ => y_seq d (k + 1) := by
    ext k; congr 1
  rw [heq]
  linear_combination hsplit

private lemma h_seq_norm_le_one (d : RecData) :
    ∃ C_h1 : ℝ, 0 < C_h1 ∧ ∀ n : ℕ, ‖h_seq d n‖ ≤ C_h1 * Real.log ((n : ℝ) + 2) ^ 7 / ((n : ℝ) + 1) := by
  obtain ⟨C_y, hCy_pos, hCy⟩ := y_seq_norm_le d
  obtain ⟨C_tail, hCt_pos, hCt⟩ := log_pow_tail_sum 7 (by norm_num)
  refine ⟨C_y * C_tail, by positivity, fun n => ?_⟩
  have hy_s : Summable (fun k : ℕ => y_seq d (k + n + 1)) :=
    (y_seq_summable d).of_norm.comp_injective fun i j h => by omega
  have htail := (hCt n).1
  have hle_pt : ∀ k : ℕ, ‖y_seq d (k + n + 1)‖ ≤
      C_y * ((Real.log ((k + n + 3 : ℕ) : ℝ)) ^ 7 / ((k + n + 2 : ℕ) : ℝ) ^ 2) := by
    intro k
    have h := hCy (k + n + 1)
    have h1 : ((k + n + 1 : ℕ) : ℝ) + 2 = ((k + n + 3 : ℕ) : ℝ) := by push_cast; ring
    have h2 : ((k + n + 1 : ℕ) : ℝ) + 1 = ((k + n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, h2] at h
    simpa [mul_div_assoc] using h
  dsimp [h_seq]
  rw [norm_neg]
  calc ‖∑' k : ℕ, y_seq d (k + n + 1)‖
      ≤ ∑' k : ℕ, ‖y_seq d (k + n + 1)‖ := norm_tsum_le_tsum_norm hy_s.norm
    _ ≤ ∑' k : ℕ, C_y * ((Real.log ((k + n + 3 : ℕ) : ℝ)) ^ 7 / ((k + n + 2 : ℕ) : ℝ) ^ 2) :=
        hy_s.norm.tsum_le_tsum hle_pt (htail.mul_left C_y)
    _ = C_y * ∑' k : ℕ, (Real.log ((k + n + 3 : ℕ) : ℝ)) ^ 7 / ((k + n + 2 : ℕ) : ℝ) ^ 2 :=
        tsum_mul_left
    _ ≤ C_y * (C_tail * Real.log ((n : ℝ) + 2) ^ 7 / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (hCt n).2 hCy_pos.le
    _ = C_y * C_tail * Real.log ((n : ℝ) + 2) ^ 7 / ((n : ℝ) + 1) := by ring

private noncomputable def f_seq (d : RecData) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n + 1), (e_seq d i : ℂ) * h_seq d (n - i)

private lemma f_seq_norm_le (d : RecData) :
    ∃ C_f : ℝ, 0 < C_f ∧ ∀ n : ℕ, ‖f_seq d n‖ ≤ C_f * Real.log ((n : ℝ) + 2) ^ 15 := by
  obtain ⟨C_e, hCe_pos, hCe⟩ := e_seq_le_log_seven d
  obtain ⟨C_h1, hCh1_pos, hCh1⟩ := h_seq_norm_le_one d
  refine ⟨3 * C_e * C_h1, by positivity, fun n => ?_⟩
  have hlog_n : 0 < Real.log ((n : ℝ) + 2) := log_add_two_pos n
  have hsym : ∑ i ∈ Finset.range (n + 1), 1 / (((n - i : ℕ) : ℝ) + 1) =
      ∑ i ∈ Finset.range (n + 1), 1 / ((i : ℝ) + 1) := by
    rw [← Finset.sum_range_reflect (fun i => 1 / ((i : ℝ) + 1)) (n + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n + 1 - 1 - i = n - i by omega]
  dsimp [f_seq]
  calc ‖∑ i ∈ Finset.range (n + 1), (e_seq d i : ℂ) * h_seq d (n - i)‖
      ≤ ∑ i ∈ Finset.range (n + 1), ‖(e_seq d i : ℂ) * h_seq d (n - i)‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (n + 1), e_seq d i * ‖h_seq d (n - i)‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (e_nonneg d i)]
    _ ≤ ∑ i ∈ Finset.range (n + 1),
          (C_e * Real.log ((n : ℝ) + 2) ^ 7) * (C_h1 * Real.log ((n : ℝ) + 2) ^ 7 / (((n - i : ℕ) : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hi_log : Real.log ((i : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hin 2)
        have hni_log : Real.log (((n - i : ℕ) : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le n i) 2)
        have he_le : e_seq d i ≤ C_e * Real.log ((n : ℝ) + 2) ^ 7 :=
          (hCe i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_add_two_pos i).le hi_log 7) hCe_pos.le)
        have hh_le : ‖h_seq d (n - i)‖ ≤ C_h1 * Real.log ((n : ℝ) + 2) ^ 7 / (((n - i : ℕ) : ℝ) + 1) := by
          calc ‖h_seq d (n - i)‖ ≤ C_h1 * Real.log (((n - i : ℕ) : ℝ) + 2) ^ 7 / (((n - i : ℕ) : ℝ) + 1) := hCh1 (n - i)
            _ ≤ C_h1 * Real.log ((n : ℝ) + 2) ^ 7 / (((n - i : ℕ) : ℝ) + 1) := by
                gcongr; exact (log_add_two_pos _).le
        exact mul_le_mul he_le hh_le (norm_nonneg _) (by positivity)
    _ = C_e * C_h1 * Real.log ((n : ℝ) + 2) ^ 14 *
          ∑ i ∈ Finset.range (n + 1), 1 / (((n - i : ℕ) : ℝ) + 1) := by
        have hsimp : ∑ i ∈ Finset.range (n + 1),
            (C_e * Real.log ((n : ℝ) + 2) ^ 7) * (C_h1 * Real.log ((n : ℝ) + 2) ^ 7 / (((n - i : ℕ) : ℝ) + 1)) =
            ∑ i ∈ Finset.range (n + 1),
              (C_e * C_h1 * Real.log ((n : ℝ) + 2) ^ 14) * (1 / (((n - i : ℕ) : ℝ) + 1)) := by
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsimp, ← Finset.mul_sum]
    _ = C_e * C_h1 * Real.log ((n : ℝ) + 2) ^ 14 *
          ∑ i ∈ Finset.range (n + 1), 1 / ((i : ℝ) + 1) := by rw [hsym]
    _ ≤ C_e * C_h1 * Real.log ((n : ℝ) + 2) ^ 14 * (3 * Real.log ((n : ℝ) + 2)) := by
        gcongr; exact harmonic_sum_le_log n
    _ = 3 * C_e * C_h1 * Real.log ((n : ℝ) + 2) ^ 15 := by ring

private lemma y_seq_rec_f_seq (d : RecData) (m : ℕ) :
    ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * y_seq d (m + 2) =
      f_seq d m - (if m = 0 then 0 else f_seq d (m - 1)) := by
  rw [y_seq_rec d m]
  cases m with
  | zero =>
    simp [f_seq, y_seq_zero, h_seq_zero]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    dsimp [f_seq]
    rw [Finset.sum_range_succ (fun x => (e_seq d x : ℂ) * y_seq d (k + 1 - x)) (k + 1)]
    conv_rhs => lhs; rw [Finset.sum_range_succ]
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    have h0 : k + 1 - (k + 1) = 0 := by omega
    rw [h0, h_seq_zero, ← y_seq_zero d]
    have heq : ∑ x ∈ Finset.range (k + 1),
        ((e_seq d x : ℂ) * h_seq d (k + 1 - x) - (e_seq d x : ℂ) * h_seq d (k - x)) =
        ∑ x ∈ Finset.range (k + 1), (e_seq d x : ℂ) * y_seq d (k + 1 - x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxk : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have h1 : k + 1 - x = (k - x) + 1 := by omega
      rw [h1, ← mul_sub, h_seq_diff d (k - x)]
    rw [heq]

private lemma h_seq_norm_le_two (d : RecData) :
    ∃ C_h2 : ℝ, 0 < C_h2 ∧ ∀ n : ℕ, ‖h_seq d n‖ ≤ C_h2 * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨C_y, hCy_pos, hCy⟩ := y_seq_norm_le d
  obtain ⟨C_f, hCf_pos, hCf⟩ := f_seq_norm_le d
  obtain ⟨C_tail, hCt_pos, hCt⟩ := log_pow_tail_sum 15 (by norm_num)
  obtain ⟨C_log, hClog_pos, hClog⟩ := log_le_rpow_const 15 (by norm_num)
  let C_h2 : ℝ := 32768 * C_y + C_f + 2 * C_f * C_tail
  refine ⟨C_h2, by positivity, fun n => ?_⟩
  let F_prev : ℕ → ℂ := fun m => if m = 0 then 0 else f_seq d (m - 1)
  let w : ℕ → ℝ := fun m => 1 / (((m : ℝ) + 2) * ((m : ℝ) + 1))
  have hw_nn : ∀ m : ℕ, 0 ≤ w m := fun m => by dsimp [w]; positivity
  have hF_bd : ∀ m : ℕ, ‖F_prev m‖ ≤ C_f * Real.log ((m : ℝ) + 2) ^ 15 := by
    intro m
    cases m with
    | zero => simp [F_prev]; positivity [log_add_two_pos 0]
    | succ k =>
      simp only [F_prev, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      refine (hCf k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (log_add_two_pos k).le
          (Real.log_le_log (by positivity) (by push_cast; linarith)) 15)
        hCf_pos.le)
  have hy_eq : ∀ m : ℕ, y_seq d (m + 2) = (w m : ℂ) * (F_prev (m + 1) - F_prev m) := by
    intro m
    have hrec := y_seq_rec_f_seq d m
    have hF1 : F_prev (m + 1) = f_seq d m := by simp [F_prev]
    have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [hF1]
    dsimp [F_prev, w]
    calc y_seq d (m + 2)
        = (((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * y_seq d (m + 2)) /
            (((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) := by field_simp [hm2, hm1]
      _ = (f_seq d m - (if m = 0 then 0 else f_seq d (m - 1))) /
            (((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) := by rw [hrec]
      _ = ((1 / (((m : ℝ) + 2) * ((m : ℝ) + 1)) : ℝ) : ℂ) *
            (f_seq d m - if m = 0 then 0 else f_seq d (m - 1)) := by
          push_cast; ring
  have hsum_parts : ∀ M : ℕ,
      ∑ k ∈ Finset.range (M + 1), y_seq d (k + n + 2) =
        (w (M + n) : ℂ) * F_prev (M + n + 1) - (w n : ℂ) * F_prev n +
        ∑ k ∈ Finset.range M, ((w (k + n) - w (k + n + 1) : ℝ) : ℂ) * F_prev (k + n + 1) := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.sum_range_one, zero_add, Finset.sum_range_zero, add_zero]
      rw [hy_eq n]; ring
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      rw [hy_eq (M + 1 + n)]
      push_cast
      have h1 : M + 1 + n + 1 = M + n + 2 := by omega
      have h2 : M + 1 + n = M + n + 1 := by omega
      rw [h1, h2]
      ring
  have hw_diff_bd : ∀ k : ℕ, 0 ≤ w (k + n) - w (k + n + 1) ∧
      w (k + n) - w (k + n + 1) ≤ 2 / (((n : ℝ) + 1) * ((k + n + 2 : ℕ) : ℝ) ^ 2) := by
    intro k
    let m : ℝ := ((k + n : ℕ) : ℝ)
    have hm1 : 0 < m + 1 := by positivity
    have hm2 : 0 < m + 2 := by positivity
    have hm3 : 0 < m + 3 := by positivity
    have hn1 : (n : ℝ) + 1 ≤ m + 1 := by dsimp [m]; push_cast; linarith
    have heq : w (k + n) - w (k + n + 1) = 2 / ((m + 1) * (m + 2) * (m + 3)) := by
      dsimp [w, m]; push_cast; field_simp [hm1.ne', hm2.ne', hm3.ne']; ring
    rw [heq]
    refine ⟨by positivity, ?_⟩
    have hden : ((n : ℝ) + 1) * ((k + n + 2 : ℕ) : ℝ) ^ 2 ≤ (m + 1) * (m + 2) * (m + 3) := by
      have hm2_eq : ((k + n + 2 : ℕ) : ℝ) = m + 2 := by dsimp [m]; push_cast; ring
      rw [hm2_eq]
      nlinarith [sq_nonneg m]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  have htail_bd : ∀ M : ℕ,
      ‖∑ k ∈ Finset.range (M + 1), y_seq d (k + n + 2)‖ ≤
        ‖(w (M + n) : ℂ) * F_prev (M + n + 1)‖ +
          (C_f + 2 * C_f * C_tail) * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2 := by
    intro M
    rw [hsum_parts M]
    have hwn_bd : ‖(w n : ℂ) * F_prev n‖ ≤ C_f * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn n)]
      have hden : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 2) * ((n : ℝ) + 1) := by
        have : (0 : ℝ) ≤ n := by positivity
        nlinarith
      calc w n * ‖F_prev n‖
          ≤ (1 / ((n : ℝ) + 1) ^ 2) * (C_f * Real.log ((n : ℝ) + 2) ^ 15) := by
            apply mul_le_mul _ (hF_bd n) (norm_nonneg _) (by positivity)
            dsimp [w]
            exact one_div_le_one_div_of_le (by positivity) hden
        _ = C_f * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2 := by ring
    have hsum_mid : ‖∑ k ∈ Finset.range M, ((w (k + n) - w (k + n + 1) : ℝ) : ℂ) * F_prev (k + n + 1)‖ ≤
        2 * C_f * C_tail * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2 := by
      calc ‖∑ k ∈ Finset.range M, ((w (k + n) - w (k + n + 1) : ℝ) : ℂ) * F_prev (k + n + 1)‖
          ≤ ∑ k ∈ Finset.range M, ‖((w (k + n) - w (k + n + 1) : ℝ) : ℂ) * F_prev (k + n + 1)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range M,
              (2 * C_f / ((n : ℝ) + 1)) * (Real.log ((k + n + 3 : ℕ) : ℝ) ^ 15 / ((k + n + 2 : ℕ) : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_diff_bd k).1]
            have hFk := hF_bd (k + n + 1)
            have hcast : ((k + n + 1 : ℕ) : ℝ) + 2 = ((k + n + 3 : ℕ) : ℝ) := by push_cast; ring
            rw [hcast] at hFk
            calc (w (k + n) - w (k + n + 1)) * ‖F_prev (k + n + 1)‖
                ≤ (2 / (((n : ℝ) + 1) * ((k + n + 2 : ℕ) : ℝ) ^ 2)) *
                    (C_f * Real.log ((k + n + 3 : ℕ) : ℝ) ^ 15) :=
                  mul_le_mul (hw_diff_bd k).2 hFk (norm_nonneg _) (by positivity)
              _ = (2 * C_f / ((n : ℝ) + 1)) *
                    (Real.log ((k + n + 3 : ℕ) : ℝ) ^ 15 / ((k + n + 2 : ℕ) : ℝ) ^ 2) := by
                  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                  have hkn2 : (0 : ℝ) < ((k + n + 2 : ℕ) : ℝ) := by positivity
                  field_simp [hn1.ne', hkn2.ne']
        _ = (2 * C_f / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range M,
              Real.log ((k + n + 3 : ℕ) : ℝ) ^ 15 / ((k + n + 2 : ℕ) : ℝ) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ (2 * C_f / ((n : ℝ) + 1)) * ∑' k : ℕ,
              Real.log ((k + n + 3 : ℕ) : ℝ) ^ 15 / ((k + n + 2 : ℕ) : ℝ) ^ 2 := by
            gcongr; exact (hCt n).1.sum_le_tsum _ (fun k _ => by positivity)
        _ ≤ (2 * C_f / ((n : ℝ) + 1)) * (C_tail * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1)) := by
            gcongr; exact (hCt n).2
        _ = 2 * C_f * C_tail * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2 := by
            have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            field_simp [hn1.ne']
    calc ‖(w (M + n) : ℂ) * F_prev (M + n + 1) - (w n : ℂ) * F_prev n +
            ∑ k ∈ Finset.range M, ((w (k + n) - w (k + n + 1) : ℝ) : ℂ) * F_prev (k + n + 1)‖
        ≤ ‖(w (M + n) : ℂ) * F_prev (M + n + 1)‖ + ‖(w n : ℂ) * F_prev n‖ +
            ‖∑ k ∈ Finset.range M, ((w (k + n) - w (k + n + 1) : ℝ) : ℂ) * F_prev (k + n + 1)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ‖(w (M + n) : ℂ) * F_prev (M + n + 1)‖ +
            C_f * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2 +
            2 * C_f * C_tail * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2 := by gcongr
      _ = ‖(w (M + n) : ℂ) * F_prev (M + n + 1)‖ +
            (C_f + 2 * C_f * C_tail) * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2 := by ring
  have hy_s2 : Summable (fun k : ℕ => y_seq d (k + n + 2)) :=
    (y_seq_summable d).of_norm.comp_injective fun i j h => by omega
  have hS_lim : Tendsto (fun M : ℕ => ‖∑ k ∈ Finset.range (M + 1), y_seq d (k + n + 2)‖) atTop
      (𝓝 ‖∑' k : ℕ, y_seq d (k + n + 2)‖) :=
    (hy_s2.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).norm
  have hbd_lim : Tendsto (fun M : ℕ => ‖(w (M + n) : ℂ) * F_prev (M + n + 1)‖) atTop (𝓝 0) := by
    have hle_M : ∀ M : ℕ, ‖(w (M + n) : ℂ) * F_prev (M + n + 1)‖ ≤
        (2 * C_f * C_log) * ((M : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      intro M
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn (M + n))]
      have hFM := hF_bd (M + n + 1)
      have hcast1 : ((M + n + 1 : ℕ) : ℝ) + 2 = ((M + n + 3 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast1] at hFM
      have hm1 : (0 : ℝ) < (M + n + 1 : ℕ) := by positivity
      have hm2 : (0 : ℝ) < (M + n + 2 : ℕ) := by positivity
      have hm3 : (0 : ℝ) < (M + n + 3 : ℕ) := by positivity
      have hlogM : Real.log ((M + n + 3 : ℕ) : ℝ) ^ 15 ≤
          C_log * ((M + n + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        have h1u : (1 : ℝ) ≤ ((M + n + 3 : ℕ) : ℝ) := by push_cast; linarith
        have hlog1 : Real.log ((M + n + 3 : ℕ) : ℝ) ≤ 1 + Real.log (2 * ((M + n + 3 : ℕ) : ℝ)) := by
          have hle := Real.log_le_log hm3 (by linarith : ((M + n + 3 : ℕ) : ℝ) ≤ 2 * ((M + n + 3 : ℕ) : ℝ))
          linarith
        have hlog_nn : 0 ≤ Real.log ((M + n + 3 : ℕ) : ℝ) := Real.log_nonneg h1u
        exact (pow_le_pow_left₀ hlog_nn hlog1 15).trans (hClog _ h1u)
      have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hpow_le : ((M + n + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / (((M + n + 2 : ℕ) : ℝ) * ((M + n + 1 : ℕ) : ℝ)) ≤
          2 * ((M : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        have hm3_le : ((M + n + 3 : ℕ) : ℝ) ≤ 4 * ((M + n + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [← Real.sqrt_eq_rpow]; norm_num
        have hnum : ((M + n + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * ((M + n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
          calc ((M + n + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
              ≤ (4 * ((M + n + 1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hm3.le hm3_le (by norm_num)
            _ = (4 : ℝ) ^ (1 / 2 : ℝ) * ((M + n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hm1.le
            _ = 2 * ((M + n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by rw [h4]
        have hden : ((M + n + 1 : ℕ) : ℝ) ^ 2 ≤ ((M + n + 2 : ℕ) : ℝ) * ((M + n + 1 : ℕ) : ℝ) := by
          have : ((M + n + 1 : ℕ) : ℝ) ≤ ((M + n + 2 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith
        have hpow_sub : ((M + n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((M + n + 1 : ℕ) : ℝ) ^ 2 =
            ((M + n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast ((M + n + 1 : ℕ) : ℝ) 2, ← Real.rpow_sub hm1]; norm_num
        have hmono : ((M + n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ((M : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg hm1.le, Real.rpow_neg hM1.le]
          refine inv_anti₀ (Real.rpow_pos_of_pos hM1 _) (Real.rpow_le_rpow hM1.le ?_ (by norm_num))
          push_cast; linarith
        calc ((M + n + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / (((M + n + 2 : ℕ) : ℝ) * ((M + n + 1 : ℕ) : ℝ))
            ≤ (2 * ((M + n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / ((M + n + 1 : ℕ) : ℝ) ^ 2 :=
              div_le_div₀ (by positivity) hnum (sq_pos_of_pos hm1) hden
          _ = 2 * (((M + n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((M + n + 1 : ℕ) : ℝ) ^ 2) := by ring
          _ = 2 * ((M + n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hpow_sub]
          _ ≤ 2 * ((M : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by gcongr
      have hw_eq : w (M + n) = 1 / (((M + n + 2 : ℕ) : ℝ) * ((M + n + 1 : ℕ) : ℝ)) := by
        dsimp [w]; push_cast; ring
      rw [hw_eq]
      calc (1 / (((M + n + 2 : ℕ) : ℝ) * ((M + n + 1 : ℕ) : ℝ))) * ‖F_prev (M + n + 1)‖
          ≤ (1 / (((M + n + 2 : ℕ) : ℝ) * ((M + n + 1 : ℕ) : ℝ))) * (C_f * (C_log * ((M + n + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact hFM.trans (mul_le_mul_of_nonneg_left hlogM hCf_pos.le)
        _ = (C_f * C_log) * (((M + n + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / (((M + n + 2 : ℕ) : ℝ) * ((M + n + 1 : ℕ) : ℝ))) := by ring
        _ ≤ (C_f * C_log) * (2 * ((M : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by gcongr
        _ = (2 * C_f * C_log) * ((M : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by ring
    have hpow_lim : Tendsto (fun M : ℕ => (2 * C_f * C_log) * ((M : ℝ) + 1) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
      have hsum32 := (sum_tail_rpow_three_halves 0).1
      have ht := hsum32.tendsto_atTop_zero
      have heq : (fun M : ℕ => ((M + 0 + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) =
          fun M : ℕ => ((M : ℝ) + 2) ^ (-(3 / 2 : ℝ)) := by
        ext M; push_cast; ring
      rw [heq] at ht
      have ht1 : Tendsto (fun M : ℕ => ((M : ℝ) + 1) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
        have hsub : Tendsto (fun M : ℕ => (((M - 1 : ℕ) : ℝ) + 2) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) :=
          ht.comp (tendsto_sub_atTop_nat 1)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsub
          (Eventually.of_forall fun _ => by positivity) ?_
        rw [eventually_atTop]
        refine ⟨1, fun M hM => ?_⟩
        cases M with
        | zero => omega
        | succ k => simp; ring_nf; exact le_rfl
      simpa using ht1.const_mul (2 * C_f * C_log)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_lim
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hle_M)
  have hsum_rhs_lim : Tendsto (fun M : ℕ => ‖(w (M + n) : ℂ) * F_prev (M + n + 1)‖ +
      (C_f + 2 * C_f * C_tail) * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2) atTop
      (𝓝 (0 + (C_f + 2 * C_f * C_tail) * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2)) :=
    hbd_lim.add tendsto_const_nhds
  have htail2_bd : ‖∑' k : ℕ, y_seq d (k + n + 2)‖ ≤
      (C_f + 2 * C_f * C_tail) * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2 := by
    have h := le_of_tendsto_of_tendsto hS_lim hsum_rhs_lim (Eventually.of_forall htail_bd)
    linarith
  have hy1_bd : ‖y_seq d (n + 1)‖ ≤ 32768 * C_y * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2 := by
    have hy1 := hCy (n + 1)
    have hlog_n1 : Real.log (((n + 1 : ℕ) : ℝ) + 2) ≤ 2 * Real.log ((n : ℝ) + 2) := by
      have hsq : ((n + 1 : ℕ) : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ 2 := by
        have hn0 : (0 : ℝ) ≤ n := by positivity
        push_cast; nlinarith
      have hle := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at hle
      simpa using hle
    have hlog_ge : 1 ≤ 2 * Real.log ((n : ℝ) + 2) := by
      have h1 := half_lt_log_two
      have h2 := Real.log_le_log (by norm_num) (by linarith [show (0 : ℝ) ≤ n by positivity] : (2 : ℝ) ≤ (n : ℝ) + 2)
      linarith
    have hlog7_15 : Real.log ((n : ℝ) + 2) ^ 7 ≤ 256 * Real.log ((n : ℝ) + 2) ^ 15 := by
      have h1 : 1 ≤ (2 * Real.log ((n : ℝ) + 2)) ^ 8 := one_le_pow₀ hlog_ge
      have h2 : (2 * Real.log ((n : ℝ) + 2)) ^ 8 = 256 * Real.log ((n : ℝ) + 2) ^ 8 := by ring
      rw [h2] at h1
      calc Real.log ((n : ℝ) + 2) ^ 7 = Real.log ((n : ℝ) + 2) ^ 7 * 1 := (mul_one _).symm
        _ ≤ Real.log ((n : ℝ) + 2) ^ 7 * (256 * Real.log ((n : ℝ) + 2) ^ 8) :=
            mul_le_mul_of_nonneg_left h1 (by positivity [(log_add_two_pos n).le])
        _ = 256 * Real.log ((n : ℝ) + 2) ^ 15 := by ring
    have hden : ((n : ℝ) + 1) ^ 2 ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      have hn0 : (0 : ℝ) ≤ n := by positivity
      push_cast; nlinarith
    calc ‖y_seq d (n + 1)‖
        ≤ C_y * Real.log (((n + 1 : ℕ) : ℝ) + 2) ^ 7 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := hy1
      _ ≤ C_y * (2 * Real.log ((n : ℝ) + 2)) ^ 7 / ((n : ℝ) + 1) ^ 2 := by
          apply div_le_div₀ (by positivity [(log_add_two_pos (n + 1)).le]) _ (by positivity) hden
          gcongr; exact (log_add_two_pos (n + 1)).le
      _ = 128 * C_y * Real.log ((n : ℝ) + 2) ^ 7 / ((n : ℝ) + 1) ^ 2 := by ring
      _ ≤ 128 * C_y * (256 * Real.log ((n : ℝ) + 2) ^ 15) / ((n : ℝ) + 1) ^ 2 := by gcongr
      _ = 32768 * C_y * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2 := by ring
  have hy_s1 : Summable (fun k : ℕ => y_seq d (k + n + 1)) :=
    (y_seq_summable d).of_norm.comp_injective fun i j h => by omega
  have hsplit_h : h_seq d n = -(y_seq d (n + 1) + ∑' k : ℕ, y_seq d (k + n + 2)) := by
    dsimp [h_seq]
    rw [hy_s1.tsum_eq_zero_add]
    have hshift : (fun k : ℕ => y_seq d (k + 1 + n + 1)) = fun k : ℕ => y_seq d (k + n + 2) := by
      ext k; congr 1; omega
    rw [zero_add, hshift]
  rw [hsplit_h, norm_neg]
  calc ‖y_seq d (n + 1) + ∑' k : ℕ, y_seq d (k + n + 2)‖
      ≤ ‖y_seq d (n + 1)‖ + ‖∑' k : ℕ, y_seq d (k + n + 2)‖ := norm_add_le _ _
    _ ≤ 32768 * C_y * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2 +
          (C_f + 2 * C_f * C_tail) * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2 :=
        add_le_add hy1_bd htail2_bd
    _ = C_h2 * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2 := by dsimp [C_h2]; ring

private lemma h_seq_summable (d : RecData) : Summable (fun n : ℕ => ‖h_seq d n‖) := by
  obtain ⟨C_h2, hCh2_pos, hCh2⟩ := h_seq_norm_le_two d
  obtain ⟨C_log, hClog_pos, hClog⟩ := log_le_rpow_const 15 (by norm_num)
  have hsum32 := (sum_tail_rpow_three_halves 0).1
  have hsum_maj : Summable (fun n : ℕ => (4 * C_h2 * C_log) * ((n + 0 + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    hsum32.mul_left _
  refine hsum_maj.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hcast : ((n + 0 + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  have hn2_le : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith [show (0 : ℝ) ≤ n by positivity]
  have hden : ((n : ℝ) + 2) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hpow_sub : ((n : ℝ) + 2) ^ (1 / 2 : ℝ) / ((n : ℝ) + 2) ^ 2 = ((n : ℝ) + 2) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast ((n : ℝ) + 2) 2, ← Real.rpow_sub hn2]; norm_num
  have hlog : Real.log ((n : ℝ) + 2) ^ 15 ≤ C_log * ((n : ℝ) + 2) ^ (1 / 2 : ℝ) := by
    have h1u : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n by positivity]
    have hlog1 : Real.log ((n : ℝ) + 2) ≤ 1 + Real.log (2 * ((n : ℝ) + 2)) := by
      have hle := Real.log_le_log hn2 (by linarith : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 2))
      linarith
    exact (pow_le_pow_left₀ (log_add_two_pos n).le hlog1 15).trans (hClog _ (by linarith))
  calc ‖h_seq d n‖
      ≤ C_h2 * Real.log ((n : ℝ) + 2) ^ 15 / ((n : ℝ) + 1) ^ 2 := hCh2 n
    _ ≤ C_h2 * (C_log * ((n : ℝ) + 2) ^ (1 / 2 : ℝ)) / ((n : ℝ) + 1) ^ 2 := by gcongr
    _ = (C_h2 * C_log * ((n : ℝ) + 2) ^ (1 / 2 : ℝ)) * (1 / ((n : ℝ) + 1) ^ 2) := by ring
    _ ≤ (C_h2 * C_log * ((n : ℝ) + 2) ^ (1 / 2 : ℝ)) * (4 / ((n : ℝ) + 2) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_div_iff₀ (sq_pos_of_pos hn1) (sq_pos_of_pos hn2)]
        linarith
    _ = (4 * C_h2 * C_log) * (((n : ℝ) + 2) ^ (1 / 2 : ℝ) / ((n : ℝ) + 2) ^ 2) := by ring
    _ = (4 * C_h2 * C_log) * ((n + 0 + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hpow_sub, hcast]

private lemma nh_seq_tendsto_zero (d : RecData) :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * h_seq d (n + 1)) atTop (𝓝 0) := by
  obtain ⟨C_h2, hCh2_pos, hCh2⟩ := h_seq_norm_le_two d
  obtain ⟨C_log, hClog_pos, hClog⟩ := log_le_rpow_const 15 (by norm_num)
  have hsum32 := (sum_tail_rpow_three_halves 0).1.tendsto_atTop_zero
  have heq : (fun n : ℕ => ((n + 0 + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) =
      fun n : ℕ => ((n : ℝ) + 2) ^ (-(3 / 2 : ℝ)) := by
    ext n; push_cast; ring
  rw [heq] at hsum32
  have hpow_lim : Tendsto (fun n : ℕ => (2 * C_h2 * C_log) * ((n : ℝ) + 3) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 3) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hpow : Tendsto (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      exact hpow.comp hsub
    simpa using h1.const_mul (2 * C_h2 * C_log)
  have hnorm_lim : Tendsto (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) * h_seq d (n + 1)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_lim
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun n => ?_)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hbd := hCh2 (n + 1)
    have hcast1 : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by push_cast; ring
    have hcast2 : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast1, hcast2] at hbd
    have hlog : Real.log ((n : ℝ) + 3) ^ 15 ≤ C_log * ((n : ℝ) + 3) ^ (1 / 2 : ℝ) := by
      have h1u : (1 : ℝ) ≤ (n : ℝ) + 3 := by linarith
      have hlog1 : Real.log ((n : ℝ) + 3) ≤ 1 + Real.log (2 * ((n : ℝ) + 3)) := by
        have hle := Real.log_le_log hn3 (by linarith : (n : ℝ) + 3 ≤ 2 * ((n : ℝ) + 3))
        linarith
      exact (pow_le_pow_left₀ (Real.log_nonneg h1u) hlog1 15).trans (hClog _ h1u)
    have hnum_den : ((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 2 ≤ 2 / ((n : ℝ) + 3) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hn2) hn3]
      have hn0 : (0 : ℝ) ≤ n := by positivity
      nlinarith
    have hpow_sub : ((n : ℝ) + 3) ^ (1 / 2 : ℝ) / ((n : ℝ) + 3) = ((n : ℝ) + 3) ^ (-(1 / 2 : ℝ)) := by
      nth_rw 2 [← Real.rpow_one ((n : ℝ) + 3)]
      rw [← Real.rpow_sub hn3]; norm_num
    rw [norm_mul, Complex.norm_natCast]
    calc ((n + 1 : ℕ) : ℝ) * ‖h_seq d (n + 1)‖
        ≤ ((n : ℝ) + 1) * (C_h2 * Real.log ((n : ℝ) + 3) ^ 15 / ((n : ℝ) + 2) ^ 2) := by
          push_cast; gcongr
      _ ≤ ((n : ℝ) + 1) * (C_h2 * (C_log * ((n : ℝ) + 3) ^ (1 / 2 : ℝ)) / ((n : ℝ) + 2) ^ 2) := by
          gcongr
      _ = (C_h2 * C_log * ((n : ℝ) + 3) ^ (1 / 2 : ℝ)) * (((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 2) := by ring
      _ ≤ (C_h2 * C_log * ((n : ℝ) + 3) ^ (1 / 2 : ℝ)) * (2 / ((n : ℝ) + 3)) := by
          apply mul_le_mul_of_nonneg_left hnum_den (by positivity)
      _ = (2 * C_h2 * C_log) * (((n : ℝ) + 3) ^ (1 / 2 : ℝ) / ((n : ℝ) + 3)) := by ring
      _ = (2 * C_h2 * C_log) * ((n : ℝ) + 3) ^ (-(1 / 2 : ℝ)) := by rw [hpow_sub]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim

private lemma nh_seq_sq_summable (d : RecData) :
    Summable (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) * h_seq d (n + 1)‖ ^ 2) := by
  obtain ⟨C_h2, hCh2_pos, hCh2⟩ := h_seq_norm_le_two d
  obtain ⟨C_log, hClog_pos, hClog⟩ := log_le_rpow_const 30 (by norm_num)
  have hsum32 := (sum_tail_rpow_three_halves 0).1
  have hsum_maj : Summable (fun n : ℕ => (4 * C_h2 ^ 2 * C_log) * ((n + 0 + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    hsum32.mul_left _
  refine hsum_maj.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hbd := hCh2 (n + 1)
  have hcast1 : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by push_cast; ring
  have hcast2 : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast1, hcast2] at hbd
  have hlog : Real.log ((n : ℝ) + 3) ^ 30 ≤ C_log * ((n : ℝ) + 3) ^ (1 / 2 : ℝ) := by
    have h1u : (1 : ℝ) ≤ (n : ℝ) + 3 := by linarith
    have hlog1 : Real.log ((n : ℝ) + 3) ≤ 1 + Real.log (2 * ((n : ℝ) + 3)) := by
      have hle := Real.log_le_log hn3 (by linarith : (n : ℝ) + 3 ≤ 2 * ((n : ℝ) + 3))
      linarith
    exact (pow_le_pow_left₀ (Real.log_nonneg h1u) hlog1 30).trans (hClog _ h1u)
  have hlog_sq : (Real.log ((n : ℝ) + 3) ^ 15) ^ 2 = Real.log ((n : ℝ) + 3) ^ 30 := by ring
  have hn12 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by
    have hn0 : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hden : ((n : ℝ) + 3) ^ 2 ≤ 4 * ((n : ℝ) + 2) ^ 2 := by
    have hn0 : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hpow_sub : ((n : ℝ) + 3) ^ (1 / 2 : ℝ) / ((n : ℝ) + 3) ^ 2 = ((n : ℝ) + 3) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast ((n : ℝ) + 3) 2, ← Real.rpow_sub hn3]; norm_num
  have hpow_mono : ((n : ℝ) + 3) ^ (-(3 / 2 : ℝ)) ≤ ((n + 0 + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg hn3.le, Real.rpow_neg (by positivity)]
    refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
    push_cast; linarith
  rw [norm_mul, Complex.norm_natCast]
  calc (((n + 1 : ℕ) : ℝ) * ‖h_seq d (n + 1)‖) ^ 2
      ≤ (((n : ℝ) + 1) * (C_h2 * Real.log ((n : ℝ) + 3) ^ 15 / ((n : ℝ) + 2) ^ 2)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        push_cast; gcongr
    _ = C_h2 ^ 2 * Real.log ((n : ℝ) + 3) ^ 30 * (((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 2) ^ 4) := by
        field_simp [hn2.ne']
    _ ≤ C_h2 ^ 2 * (C_log * ((n : ℝ) + 3) ^ (1 / 2 : ℝ)) * (1 / ((n : ℝ) + 2) ^ 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hlog (by positivity)) _ (by positivity) (by positivity)
        rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hn2)]
        calc ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 2) ^ 2 := by gcongr
          _ = 1 * ((n : ℝ) + 2) ^ 4 := by ring
    _ ≤ C_h2 ^ 2 * (C_log * ((n : ℝ) + 3) ^ (1 / 2 : ℝ)) * (4 / ((n : ℝ) + 3) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_div_iff₀ (sq_pos_of_pos hn2) (sq_pos_of_pos hn3)]
        linarith
    _ = (4 * C_h2 ^ 2 * C_log) * (((n : ℝ) + 3) ^ (1 / 2 : ℝ) / ((n : ℝ) + 3) ^ 2) := by ring
    _ = (4 * C_h2 ^ 2 * C_log) * ((n : ℝ) + 3) ^ (-(3 / 2 : ℝ)) := by rw [hpow_sub]
    _ ≤ (4 * C_h2 ^ 2 * C_log) * ((n + 0 + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr

private noncomputable def H_fn (d : RecData) (z : ℂ) : ℂ := ∑' n : ℕ, h_seq d n * z ^ n

private lemma H_fn_continuousOn (d : RecData) : ContinuousOn (H_fn d) (closedBall 0 1) := by
  refine continuousOn_tsum (fun n => by fun_prop) (h_seq_summable d) fun n z hz => ?_
  rw [mem_closedBall_zero_iff] at hz
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

private lemma H_fn_mul_one_sub (d : RecData) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (1 - z) * H_fn d z = Y_cl d z := by
  have hball : ∀ w : ℂ, ‖w‖ < 1 → (1 - w) * H_fn d w = Y_fn d w := by
    intro w hw
    have hsH : Summable (fun n : ℕ => h_seq d n * w ^ n) := by
      refine Summable.of_norm_bounded (h_seq_summable d) fun n => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw.le)
    have hmul : HasSum (fun n : ℕ => w * (h_seq d n * w ^ n)) (w * H_fn d w) := hsH.hasSum.mul_left w
    have hshift : HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else h_seq d (n - 1) * w ^ n) (w * H_fn d w) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      refine hmul.congr_fun fun n => ?_
      rw [pow_succ']; ring
    have hsub := hsH.hasSum.sub hshift
    have heq : (fun n : ℕ => h_seq d n * w ^ n - (if n = 0 then (0 : ℂ) else h_seq d (n - 1) * w ^ n)) =
        fun n : ℕ => y_seq d n * w ^ n := by
      ext n
      cases n with
      | zero => simp [h_seq_zero, y_seq_zero]
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [← sub_mul, h_seq_diff d k]
    rw [heq] at hsub
    have hY := Y_fn_hasSum d hw
    have hres := hsub.unique hY
    change H_fn d w - w * H_fn d w = Y_fn d w at hres
    linear_combination hres
  rw [mem_closedBall_zero_iff] at hz
  have htend_lhs : Tendsto (fun s : ℝ => (1 - (s : ℂ) * z) * H_fn d ((s : ℂ) * z)) (𝓝[<] (1 : ℝ))
      (𝓝 ((1 - z) * H_fn d z)) := by
    have h1 : Tendsto (fun s : ℝ => (s : ℂ) * z) (𝓝[<] (1 : ℝ)) (𝓝[closedBall (0 : ℂ) 1] z) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using ((Complex.continuous_ofReal.mul_const z).tendsto (1 : ℝ)).mono_left
          (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
      · have h0 : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ s :=
          eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
            fun s hs _ => hs.le)
        have h1' : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), s < 1 := (self_mem_nhdsWithin : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), s < 1)
        filter_upwards [h0, h1'] with s hs0 hs1
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
        exact mul_le_one₀ hs1.le (norm_nonneg _) hz
    have hH_t := (H_fn_continuousOn d z (mem_closedBall_zero_iff.mpr hz)).tendsto.comp h1
    have hc_t : Tendsto (fun s : ℝ => 1 - (s : ℂ) * z) (𝓝[<] (1 : ℝ)) (𝓝 (1 - z)) := by
      have hc : Continuous (fun s : ℝ => 1 - (s : ℂ) * z) :=
        continuous_const.sub (Complex.continuous_ofReal.mul_const z)
      simpa using (hc.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
    exact hc_t.mul hH_t
  have htend_rhs : Tendsto (fun s : ℝ => Y_cl d ((s : ℂ) * z)) (𝓝[<] (1 : ℝ)) (𝓝 (Y_cl d z)) := by
    have h1 : Tendsto (fun s : ℝ => (s : ℂ) * z) (𝓝[<] (1 : ℝ)) (𝓝[closedBall (0 : ℂ) 1] z) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using ((Complex.continuous_ofReal.mul_const z).tendsto (1 : ℝ)).mono_left
          (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
      · have h0 : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ s :=
          eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
            fun s hs _ => hs.le)
        have h1' : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), s < 1 := (self_mem_nhdsWithin : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), s < 1)
        filter_upwards [h0, h1'] with s hs0 hs1
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
        exact mul_le_one₀ hs1.le (norm_nonneg _) hz
    exact (Y_cl_continuousOn d z (mem_closedBall_zero_iff.mpr hz)).tendsto.comp h1
  have heq_ev : (fun s : ℝ => (1 - (s : ℂ) * z) * H_fn d ((s : ℂ) * z)) =ᶠ[𝓝[<] (1 : ℝ)]
      fun s : ℝ => Y_cl d ((s : ℂ) * z) := by
    have h0 : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ s :=
      eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
        fun s hs _ => hs.le)
    have h1' : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), s < 1 := (self_mem_nhdsWithin : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), s < 1)
    filter_upwards [h0, h1'] with s hs0 hs1
    have hsn : ‖(s : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
      calc s * ‖z‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hz hs0
        _ = s := mul_one s
        _ < 1 := hs1
    rw [Y_cl_eq_Y_fn d hsn]
    exact hball ((s : ℂ) * z) hsn
  exact tendsto_nhds_unique (htend_lhs.congr' heq_ev) htend_rhs

private lemma H_fn_lower_bound (d : RecData) :
    ∃ c_Y : ℝ, 0 < c_Y ∧ ∀ z ∈ closedBall (0 : ℂ) 1, c_Y ≤ ‖H_fn d z‖ := by
  obtain ⟨c_Y, hcY_pos, hcY⟩ := Y_cl_lower_bound d
  refine ⟨c_Y, hcY_pos, fun z hz => ?_⟩
  by_cases hz1 : z = 1
  · subst hz1
    have htend : Tendsto (fun s : ℝ => ‖H_fn d (s : ℂ)‖) (𝓝[<] (1 : ℝ)) (𝓝 ‖H_fn d 1‖) := by
      have h1 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝[closedBall (0 : ℂ) 1] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
            (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
        · have h0 : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ s :=
            eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
              fun s hs _ => hs.le)
          have h1' : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), s < 1 := (self_mem_nhdsWithin : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), s < 1)
          filter_upwards [h0, h1'] with s hs0 hs1
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs0]
          exact hs1.le
      exact ((H_fn_continuousOn d 1 (mem_closedBall_zero_iff.mpr (by norm_num))).tendsto.comp h1).norm
    have hfreq : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), c_Y ≤ ‖H_fn d (s : ℂ)‖ := by
      have h0 : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ s :=
        eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
          fun s hs _ => hs.le)
      have h1' : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), s < 1 := (self_mem_nhdsWithin : ∀ᶠ (s : ℝ) in 𝓝[<] (1 : ℝ), s < 1)
      filter_upwards [h0, h1'] with s hs0 hs1
      have h1s_ne : (1 : ℂ) - (s : ℂ) ≠ 0 := by
        intro h0'; apply hs1.ne
        exact Complex.ofReal_injective (by simpa using (sub_eq_zero.mp h0').symm)
      have h1s_pos : 0 < ‖(1 : ℂ) - (s : ℂ)‖ := norm_pos_iff.mpr h1s_ne
      have hs_mem : (s : ℂ) ∈ closedBall (0 : ℂ) 1 :=
        mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_of_nonneg hs0]; exact hs1.le)
      have hmul := hcY (s : ℂ) hs_mem
      rw [← H_fn_mul_one_sub d hs_mem, norm_mul, mul_comm c_Y] at hmul
      exact le_of_mul_le_mul_left hmul h1s_pos
    exact ge_of_tendsto htend hfreq
  · have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr h1z_ne
    have hmul := hcY z hz
    rw [← H_fn_mul_one_sub d hz, norm_mul, mul_comm c_Y] at hmul
    exact le_of_mul_le_mul_left hmul h1z_pos

/-! ## Section 5b: Parseval L^2 bound for 1/H, l^1 summability, and a_n -> 1 -/

private lemma H_fn_hasDerivAt (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (H_fn d) (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * h_seq d (n + 1) * z ^ n) z := by
  refine power_series_hasDerivAt_complex (c := h_seq d) (fun r hr => ?_) hz
  exact (h_seq_summable d).of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _)) fun n =>
    mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)

private lemma H_fn_deriv_eq (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (H_fn d) z = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * h_seq d (n + 1) * z ^ n :=
  (H_fn_hasDerivAt d hz).deriv

private lemma H_fn_differentiableOn (d : RecData) : DifferentiableOn ℂ (H_fn d) (ball 0 1) :=
  fun _ hz => (H_fn_hasDerivAt d (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt

private lemma H_fn_deriv_summable_of_lt (d : RecData) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) * h_seq d (n + 1)‖ * r ^ n) := by
  have h := power_series_deriv_summable (c := h_seq d) (fun r' hr' =>
    (h_seq_summable d).of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr'.1.le _)) fun n =>
      mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr'.1.le hr'.2.le)) hr0 hr1
  refine h.congr fun n => ?_
  rw [norm_mul, Complex.norm_natCast]; push_cast; rfl

private noncomputable def B_fn (d : RecData) (z : ℂ) : ℂ := (H_fn d z)⁻¹

private lemma B_fn_differentiableOn (d : RecData) : DifferentiableOn ℂ (B_fn d) (ball 0 1) := by
  obtain ⟨c_Y, hcY_pos, hcY⟩ := H_fn_lower_bound d
  refine (H_fn_differentiableOn d).inv fun z hz => ?_
  exact norm_pos_iff.mp (hcY_pos.trans_le (hcY z (ball_subset_closedBall hz)))

private noncomputable def b_seq (d : RecData) (n : ℕ) : ℂ :=
  iteratedDeriv n (B_fn d) 0 / (n.factorial : ℂ)

private lemma B_fn_hasSum (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => b_seq d n * z ^ n) (B_fn d z) :=
  differentiableOn_ball_hasSum (B_fn_differentiableOn d) (mem_ball_zero_iff.mpr hz)

private lemma b_seq_summable_of_lt (d : RecData) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ‖b_seq d n‖ * r ^ n) := by
  let r₁ : ℝ := (r + 1) / 2
  have hr1_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr1_lt : r₁ < 1 := by dsimp [r₁]; linarith
  have hr_lt_r1 : r < r₁ := by dsimp [r₁]; linarith
  have hnorm_r1 : ‖(r₁ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr1_pos.le]; exact hr1_lt
  have hs := (B_fn_hasSum d hnorm_r1).summable
  have ht := hs.tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
  let C : ℝ := 1 + ∑ k ∈ Finset.range N, ‖b_seq d k‖ * r₁ ^ k
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ k ∈ Finset.range N, ‖b_seq d k‖ * r₁ ^ k :=
      Finset.sum_nonneg fun _ _ => by positivity
    dsimp [C]; linarith
  have hbound : ∀ n : ℕ, ‖b_seq d n‖ * r₁ ^ n ≤ C := by
    intro n
    by_cases hn : n < N
    · have hle : ‖b_seq d n‖ * r₁ ^ n ≤ ∑ k ∈ Finset.range N, ‖b_seq d k‖ * r₁ ^ k :=
        Finset.single_le_sum (f := fun k => ‖b_seq d k‖ * r₁ ^ k) (fun k _ => by positivity)
          (Finset.mem_range.mpr hn)
      dsimp [C]; linarith
    · have h1 := hN n (Nat.not_lt.mp hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hr1_pos.le] at h1
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖b_seq d k‖ * r₁ ^ k :=
        Finset.sum_nonneg fun _ _ => by positivity
      dsimp [C]; linarith
  have hgeom : Summable (fun n : ℕ => C * (r / r₁) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr0 hr1_pos.le)
      ((div_lt_one hr1_pos).mpr hr_lt_r1)).mul_left C
  refine hgeom.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  calc ‖b_seq d n‖ * r ^ n
      = ‖b_seq d n‖ * (r₁ * (r / r₁)) ^ n := by
        congr 2; field_simp [hr1_pos.ne']
    _ = (‖b_seq d n‖ * r₁ ^ n) * (r / r₁) ^ n := by rw [mul_pow]; ring
    _ ≤ C * (r / r₁) ^ n := mul_le_mul_of_nonneg_right (hbound n) (by positivity)

private lemma B_fn_hasDerivAt (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (B_fn d) (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * b_seq d (n + 1) * z ^ n) z := by
  have hd := power_series_hasDerivAt_complex (c := b_seq d)
    (fun r hr => b_seq_summable_of_lt d hr.1.le hr.2) hz
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
  exact (B_fn_hasSum d (mem_ball_zero_iff.mp hw)).tsum_eq.symm

private lemma B_fn_deriv_eq (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (B_fn d) z = -deriv (H_fn d) z / H_fn d z ^ 2 := by
  obtain ⟨c_Y, hcY_pos, hcY⟩ := H_fn_lower_bound d
  have hHne : H_fn d z ≠ 0 :=
    norm_pos_iff.mp (hcY_pos.trans_le (hcY z (ball_subset_closedBall (mem_ball_zero_iff.mpr hz))))
  have hinv : HasDerivAt (B_fn d) (-(H_fn d z ^ 2)⁻¹ * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * h_seq d (n + 1) * z ^ n) z :=
    (hasDerivAt_inv hHne).comp z (H_fn_hasDerivAt d hz)
  rw [hinv.deriv, H_fn_deriv_eq d hz]
  ring

private lemma continuous_power_series_circle {c : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hc : Summable (fun k : ℕ => ‖c k‖ * r ^ k)) :
    Continuous (fun θ : ℝ => ∑' k : ℕ, c k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) := by
  refine continuous_tsum (fun k => by fun_prop) hc fun k θ => ?_
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma b_seq_l2_deriv_bound (d : RecData) :
    ∃ M_B : ℝ, 0 ≤ M_B ∧
      ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * ‖b_seq d (k + 1)‖ ^ 2 ≤ M_B := by
  obtain ⟨c_Y, hcY_pos, hcY⟩ := H_fn_lower_bound d
  let M_H : ℝ := ∑' k : ℕ, ‖((k + 1 : ℕ) : ℂ) * h_seq d (k + 1)‖ ^ 2
  have hMH_nn : 0 ≤ M_H := tsum_nonneg fun _ => sq_nonneg _
  refine ⟨M_H / c_Y ^ 4, by positivity, fun N => ?_⟩
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hr_bd : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∑ k ∈ Finset.range N, ‖((k + 1 : ℕ) : ℂ) * b_seq d (k + 1)‖ ^ 2 * r ^ (2 * k) ≤ M_H / c_Y ^ 4 := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1.le
    have hr1 : r < 1 := hr.2
    have hcB : Summable (fun k : ℕ => ‖((k + 1 : ℕ) : ℂ) * b_seq d (k + 1)‖ * r ^ k) := by
      have h := power_series_deriv_summable (c := b_seq d)
        (fun r' hr' => b_seq_summable_of_lt d hr'.1.le hr'.2) hr0 hr1
      refine h.congr fun k => ?_
      rw [norm_mul, Complex.norm_natCast]; push_cast; rfl
    have hcH : Summable (fun k : ℕ => ‖((k + 1 : ℕ) : ℂ) * h_seq d (k + 1)‖ * r ^ k) :=
      H_fn_deriv_summable_of_lt d hr0 hr1
    have hP_B := (circle_parseval_sq (c := fun k => ((k + 1 : ℕ) : ℂ) * b_seq d (k + 1)) hr0 hcB).1 N
    have hP_H_sum : Summable (fun k : ℕ => ‖((k + 1 : ℕ) : ℂ) * h_seq d (k + 1)‖ ^ 2 * r ^ (2 * k)) :=
      (nh_seq_sq_summable d).of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _)) fun k =>
        mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0 hr1.le)
    have hP_H := (circle_parseval_sq (c := fun k => ((k + 1 : ℕ) : ℂ) * h_seq d (k + 1)) hr0 hcH).2 hP_H_sum
    have hcontB : Continuous (fun θ : ℝ =>
        ‖∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * b_seq d (k + 1) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k‖ ^ 2) :=
      (continuous_power_series_circle hr0 hcB).norm.pow 2
    have hcontH : Continuous (fun θ : ℝ =>
        (1 / c_Y ^ 4) *
          ‖∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * h_seq d (k + 1) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k‖ ^ 2) :=
      continuous_const.mul ((continuous_power_series_circle hr0 hcH).norm.pow 2)
    have hpt : ∀ θ : ℝ,
        ‖∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * b_seq d (k + 1) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k‖ ^ 2 ≤
        (1 / c_Y ^ 4) *
          ‖∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * h_seq d (k + 1) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k‖ ^ 2 := by
      intro θ
      let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hz_norm : ‖z‖ = r := by
        dsimp [z]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      have hz1 : ‖z‖ < 1 := hz_norm.symm ▸ hr1
      have hB_eq : ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * b_seq d (k + 1) * z ^ k = deriv (B_fn d) z :=
        (B_fn_hasDerivAt d hz1).deriv.symm
      have hH_eq : ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * h_seq d (k + 1) * z ^ k = deriv (H_fn d) z :=
        (H_fn_deriv_eq d hz1).symm
      rw [hB_eq, hH_eq, B_fn_deriv_eq d hz1, norm_div, norm_neg, norm_pow, div_pow, ← pow_mul]
      have hcH_le : c_Y ≤ ‖H_fn d z‖ := hcY z (mem_closedBall_zero_iff.mpr hz1.le)
      have hcY4 : c_Y ^ 4 ≤ ‖H_fn d z‖ ^ 4 := pow_le_pow_left₀ hcY_pos.le hcH_le 4
      calc ‖deriv (H_fn d) z‖ ^ 2 / ‖H_fn d z‖ ^ (2 * 2)
          = ‖deriv (H_fn d) z‖ ^ 2 / ‖H_fn d z‖ ^ 4 := by norm_num
        _ ≤ ‖deriv (H_fn d) z‖ ^ 2 / c_Y ^ 4 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hcY_pos 4) hcY4
        _ = (1 / c_Y ^ 4) * ‖deriv (H_fn d) z‖ ^ 2 := by ring
    have hint_mono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.two_pi_pos.le
      (hcontB.intervalIntegrable 0 (2 * Real.pi))
      (hcontH.intervalIntegrable 0 (2 * Real.pi))
      (fun θ _ => hpt θ)
    have hsum_tsum : ∑' k : ℕ, ‖((k + 1 : ℕ) : ℂ) * h_seq d (k + 1)‖ ^ 2 * r ^ (2 * k) ≤ M_H :=
      hP_H_sum.tsum_le_tsum (fun k => mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0 hr1.le))
        (nh_seq_sq_summable d)
    calc ∑ k ∈ Finset.range N, ‖((k + 1 : ℕ) : ℂ) * b_seq d (k + 1)‖ ^ 2 * r ^ (2 * k)
        ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * b_seq d (k + 1) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k‖ ^ 2 := hP_B
      _ ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (1 / c_Y ^ 4) *
              ‖∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * h_seq d (k + 1) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hint_mono (by positivity)
      _ = (1 / c_Y ^ 4) * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * h_seq d (k + 1) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k‖ ^ 2) := by
          rw [intervalIntegral.integral_const_mul]; ring
      _ ≤ (1 / c_Y ^ 4) * ∑' k : ℕ, ‖((k + 1 : ℕ) : ℂ) * h_seq d (k + 1)‖ ^ 2 * r ^ (2 * k) :=
          mul_le_mul_of_nonneg_left hP_H (by positivity)
      _ ≤ (1 / c_Y ^ 4) * M_H := mul_le_mul_of_nonneg_left hsum_tsum (by positivity)
      _ = M_H / c_Y ^ 4 := by ring
  have hfreq : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ),
      ∑ k ∈ Finset.range N, ‖((k + 1 : ℕ) : ℂ) * b_seq d (k + 1)‖ ^ 2 * r ^ (2 * k) ≤ M_H / c_Y ^ 4 := by
    have h0 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), (0 : ℝ) < r :=
      eventually_nhdsWithin_iff.mpr (eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
        fun _ hs _ => hs)
    have h1 : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1 := (self_mem_nhdsWithin : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), r < 1)
    filter_upwards [h0, h1] with r hr0 hr1
    exact hr_bd r ⟨hr0, hr1⟩
  have htend : Tendsto (fun r : ℝ =>
      ∑ k ∈ Finset.range N, ‖((k + 1 : ℕ) : ℂ) * b_seq d (k + 1)‖ ^ 2 * r ^ (2 * k)) (𝓝[<] (1 : ℝ))
      (𝓝 (∑ k ∈ Finset.range N, ‖((k + 1 : ℕ) : ℂ) * b_seq d (k + 1)‖ ^ 2 * (1 : ℝ) ^ (2 * k))) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    exact tendsto_const_nhds.mul (((continuous_pow (2 * k)).tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ)))
  have hlim := le_of_tendsto htend hfreq
  refine le_trans (le_of_eq ?_) hlim
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, norm_mul, Complex.norm_natCast, mul_pow]
  push_cast; ring

private lemma inv_sq_summable : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
  have hsum32 := (sum_tail_rpow_three_halves 0).1.mul_left 4
  refine hsum32.of_nonneg_of_le (fun _ => by positivity) fun k => ?_
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ k by positivity]
  have hden : ((k : ℝ) + 2) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 2 := by
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith
  have hrpow : ((k : ℝ) + 2) ^ (3 / 2 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by
    rw [← Real.rpow_natCast ((k : ℝ) + 2) 2]
    exact Real.rpow_le_rpow_of_exponent_le hk2 (by norm_num)
  have hcast : ((k + 0 + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  calc 1 / ((k : ℝ) + 1) ^ 2
      ≤ 4 / ((k : ℝ) + 2) ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hk1) (sq_pos_of_pos (by positivity))]
        linarith
    _ ≤ 4 / ((k : ℝ) + 2) ^ (3 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by positivity) _) hrpow
    _ = 4 * ((k + 0 + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [hcast, Real.rpow_neg (by positivity), div_eq_mul_inv]

private lemma b_seq_summable (d : RecData) : Summable (fun n : ℕ => ‖b_seq d n‖) := by
  obtain ⟨M_B, hMB_nn, hMB⟩ := b_seq_l2_deriv_bound d
  let S2 : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun _ => by positivity
  have hshift : Summable (fun k : ℕ => ‖b_seq d (k + 1)‖) := by
    refine summable_of_sum_range_le (fun _ => norm_nonneg _) (c := Real.sqrt (S2 * M_B)) fun N => ?_
    refine Real.le_sqrt_of_sq_le ?_
    have heq : ∑ k ∈ Finset.range N, ‖b_seq d (k + 1)‖ =
        ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) * (((k : ℝ) + 1) * ‖b_seq d (k + 1)‖) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      field_simp [hk.ne']
    rw [heq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun k => 1 / ((k : ℝ) + 1)) (fun k => ((k : ℝ) + 1) * ‖b_seq d (k + 1)‖)
    have hs1 : ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) ^ 2 ≤ S2 := by
      have hsq : ∀ k : ℕ, (1 / ((k : ℝ) + 1)) ^ 2 = 1 / ((k : ℝ) + 1) ^ 2 := fun k => by
        rw [one_div, inv_pow, one_div]
      simp_rw [hsq]
      exact inv_sq_summable.sum_le_tsum _ (fun _ _ => by positivity)
    have hs2 : ∑ k ∈ Finset.range N, (((k : ℝ) + 1) * ‖b_seq d (k + 1)‖) ^ 2 ≤ M_B := by
      have hsq : ∀ k : ℕ, (((k : ℝ) + 1) * ‖b_seq d (k + 1)‖) ^ 2 = ((k : ℝ) + 1) ^ 2 * ‖b_seq d (k + 1)‖ ^ 2 :=
        fun k => by ring
      simp_rw [hsq]
      exact hMB N
    exact hcs.trans (mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hS2_nn)
  exact (summable_nat_add_iff 1).mp hshift

private lemma A_fn_eq_geom_sub_B_mul_Hderiv (d : RecData) {z : ℂ} (hz : ‖z‖ < 1) :
    A_fn d z = (1 - z)⁻¹ - B_fn d z * deriv (H_fn d) z := by
  obtain ⟨c_Y, hcY_pos, hcY⟩ := H_fn_lower_bound d
  have hz_mem : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz
  have hz1 : 1 - z ≠ 0 := by
    intro h0
    have : z = 1 := by linear_combination -h0
    rw [this, norm_one] at hz; linarith
  have hHne : H_fn d z ≠ 0 := norm_pos_iff.mp (hcY_pos.trans_le (hcY z (ball_subset_closedBall hz_mem)))
  have hderiv_lhs : HasDerivAt (fun w : ℂ => (1 - w) * H_fn d w)
      ((-1) * H_fn d z + (1 - z) * deriv (H_fn d) z) z := by
    have h1 : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
      change HasDerivAt ((fun _ : ℂ => (1 : ℂ)) - id) (-1) z
      simpa using (hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)
    have h2 : HasDerivAt (H_fn d) (deriv (H_fn d) z) z := by
      rw [H_fn_deriv_eq d hz]; exact H_fn_hasDerivAt d hz
    exact h1.mul h2
  have hderiv_rhs : HasDerivAt (Y_fn d) (-A_fn d z * Y_fn d z) z := Y_fn_hasDerivAt d hz
  have hev : Y_fn d =ᶠ[𝓝 z] (fun w : ℂ => (1 - w) * H_fn d w) := by
    filter_upwards [isOpen_ball.mem_nhds hz_mem] with w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    rw [H_fn_mul_one_sub d (ball_subset_closedBall hw), Y_cl_eq_Y_fn d hw1]
  have heq_deriv : (-1 : ℂ) * H_fn d z + (1 - z) * deriv (H_fn d) z = -A_fn d z * Y_fn d z :=
    (hderiv_lhs.congr_of_eventuallyEq hev).unique hderiv_rhs
  have hYz : Y_fn d z = (1 - z) * H_fn d z := by
    rw [← Y_cl_eq_Y_fn d hz, H_fn_mul_one_sub d (ball_subset_closedBall hz_mem)]
  rw [hYz] at heq_deriv
  dsimp [B_fn]
  calc A_fn d z
      = (A_fn d z * ((1 - z) * H_fn d z)) / ((1 - z) * H_fn d z) := by field_simp [hz1, hHne]
    _ = (H_fn d z - (1 - z) * deriv (H_fn d) z) / ((1 - z) * H_fn d z) := by
        congr 1; linear_combination heq_deriv
    _ = (1 - z)⁻¹ - (H_fn d z)⁻¹ * deriv (H_fn d) z := by field_simp [hz1, hHne]

private lemma a_seq_eq_one_sub_conv (d : RecData) (n : ℕ) :
    (a_seq d n : ℂ) = 1 - ∑ i ∈ Finset.range (n + 1), b_seq d i * (((n - i + 1 : ℕ) : ℂ) * h_seq d (n - i + 1)) := by
  let w_seq : ℕ → ℂ := fun m => ((m + 1 : ℕ) : ℂ) * h_seq d (m + 1)
  let c_conv : ℕ → ℂ := fun k => ∑ i ∈ Finset.range (k + 1), b_seq d i * w_seq (k - i)
  let g_diff : ℕ → ℂ := fun k => (a_seq d k : ℂ) - (1 - c_conv k)
  let r : ℝ := 1 / 2
  have hr0 : 0 ≤ r := by dsimp [r]; norm_num
  have hr1 : r < 1 := by dsimp [r]; norm_num
  have hsum_b : Summable (fun k : ℕ => ‖b_seq d k‖ * r ^ k) := b_seq_summable_of_lt d hr0 hr1
  have hsum_w : Summable (fun k : ℕ => ‖w_seq k‖ * r ^ k) := H_fn_deriv_summable_of_lt d hr0 hr1
  have hsum_geom : Summable (fun k : ℕ => ‖(1 : ℂ)‖ * r ^ k) := by
    simpa using (summable_geometric_of_lt_one hr0 hr1)
  have hsum_conv : Summable (fun k : ℕ => ‖c_conv k‖ * r ^ k) := by
    have hbf : Summable (fun k : ℕ => ‖b_seq d k * (r : ℂ) ^ k‖) := by
      refine hsum_b.congr fun k => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    have hwf : Summable (fun k : ℕ => ‖w_seq k * (r : ℂ) ^ k‖) := by
      refine hsum_w.congr fun k => ?_
      symm
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    have hm := summable_norm_sum_mul_range_of_summable_norm hbf hwf
    refine hm.congr fun k => ?_
    have heq_k : (∑ i ∈ Finset.range (k + 1), (b_seq d i * (r : ℂ) ^ i) * (w_seq (k - i) * (r : ℂ) ^ (k - i))) =
        c_conv k * (r : ℂ) ^ k := by
      dsimp [c_conv]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc (b_seq d i * (r : ℂ) ^ i) * (w_seq (k - i) * (r : ℂ) ^ (k - i))
          = b_seq d i * w_seq (k - i) * ((r : ℂ) ^ i * (r : ℂ) ^ (k - i)) := by ring
        _ = b_seq d i * w_seq (k - i) * (r : ℂ) ^ k := by rw [← pow_add, Nat.add_sub_cancel' hik]
    rw [heq_k, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
  have hsum_a : Summable (fun k : ℕ => ‖(a_seq d k : ℂ)‖ * r ^ k) := by
    simpa [Complex.norm_real, Real.norm_of_nonneg (a_pos d _).le] using a_summable_real d hr0 hr1
  have hsum_g : Summable (fun k : ℕ => ‖g_diff k‖ * r ^ k) := by
    have hmaj : Summable (fun k : ℕ => (‖(a_seq d k : ℂ)‖ * r ^ k) + (‖(1 : ℂ)‖ * r ^ k + ‖c_conv k‖ * r ^ k)) :=
      hsum_a.add (hsum_geom.add hsum_conv)
    refine hmaj.of_nonneg_of_le (fun _ => by positivity) fun k => ?_
    have htri : ‖g_diff k‖ ≤ ‖(a_seq d k : ℂ)‖ + (‖(1 : ℂ)‖ + ‖c_conv k‖) :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    calc ‖g_diff k‖ * r ^ k
        ≤ (‖(a_seq d k : ℂ)‖ + (‖(1 : ℂ)‖ + ‖c_conv k‖)) * r ^ k :=
          mul_le_mul_of_nonneg_right htri (by positivity)
      _ = ‖(a_seq d k : ℂ)‖ * r ^ k + (‖(1 : ℂ)‖ * r ^ k + ‖c_conv k‖ * r ^ k) := by ring
  have hcoeff := circle_fourier_coeff (c := g_diff) hr0 hsum_g n
  have hzero_int : ∀ θ : ℝ,
      (∑' k : ℕ, g_diff k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) = 0 := by
    intro θ
    let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hz_norm : ‖z‖ = r := by
      dsimp [z]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz1 : ‖z‖ < 1 := hz_norm.symm ▸ hr1
    have ha_s : Summable (fun k : ℕ => (a_seq d k : ℂ) * z ^ k) := a_summable_complex d hz1
    have h1_s : Summable (fun k : ℕ => (1 : ℂ) * z ^ k) := by
      simpa using (hasSum_geometric_of_norm_lt_one hz1).summable
    have hc_s : Summable (fun k : ℕ => c_conv k * z ^ k) := by
      refine hsum_conv.of_norm_bounded_eventually (Eventually.of_forall fun k => ?_)
      rw [norm_mul, norm_pow, hz_norm]
    have htsum_1 : (∑' k : ℕ, (1 : ℂ) * z ^ k) = (1 - z)⁻¹ := by
      simpa using (hasSum_geometric_of_norm_lt_one hz1).tsum_eq
    have hb_zn : Summable (fun k : ℕ => ‖b_seq d k * z ^ k‖) := by
      refine hsum_b.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
      rw [norm_mul, norm_pow, hz_norm]
    have hw_zn : Summable (fun k : ℕ => ‖w_seq k * z ^ k‖) := by
      refine hsum_w.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
      rw [norm_mul, norm_pow, hz_norm]
    have htsum_conv : (∑' k : ℕ, c_conv k * z ^ k) = B_fn d z * deriv (H_fn d) z := by
      rw [← (B_fn_hasSum d hz1).tsum_eq, H_fn_deriv_eq d hz1]
      rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hb_zn hw_zn]
      refine tsum_congr fun k => ?_
      dsimp [c_conv]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc b_seq d i * w_seq (k - i) * z ^ k
          = b_seq d i * w_seq (k - i) * (z ^ i * z ^ (k - i)) := by
            rw [← pow_add, Nat.add_sub_cancel' hik]
        _ = (b_seq d i * z ^ i) * (w_seq (k - i) * z ^ (k - i)) := by ring
    have hsplit : (∑' k : ℕ, g_diff k * z ^ k) =
        (∑' k : ℕ, (a_seq d k : ℂ) * z ^ k) - ((∑' k : ℕ, (1 : ℂ) * z ^ k) - ∑' k : ℕ, c_conv k * z ^ k) := by
      have h12 : Summable (fun k : ℕ => (1 : ℂ) * z ^ k - c_conv k * z ^ k) := h1_s.sub hc_s
      have hsub1 : (∑' k : ℕ, ((a_seq d k : ℂ) * z ^ k - ((1 : ℂ) * z ^ k - c_conv k * z ^ k))) =
          (∑' k : ℕ, (a_seq d k : ℂ) * z ^ k) - (∑' k : ℕ, ((1 : ℂ) * z ^ k - c_conv k * z ^ k)) :=
        ha_s.tsum_sub h12
      have hsub2 : (∑' k : ℕ, ((1 : ℂ) * z ^ k - c_conv k * z ^ k)) =
          (∑' k : ℕ, (1 : ℂ) * z ^ k) - ∑' k : ℕ, c_conv k * z ^ k :=
        h1_s.tsum_sub hc_s
      rw [← hsub2, ← hsub1]
      refine tsum_congr fun k => ?_
      dsimp [g_diff]; ring
    rw [hsplit, ← A_fn, htsum_1, htsum_conv, A_fn_eq_geom_sub_B_mul_Hderiv d hz1, sub_self]
  simp_rw [hzero_int, zero_mul, intervalIntegral.integral_zero] at hcoeff
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hr_ne : (r : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr (by dsimp [r]; norm_num))
  have hg0 : g_diff n = 0 := by
    have h1 := hcoeff.symm
    rw [mul_eq_zero, or_iff_right h2pi_ne, mul_eq_zero] at h1
    exact h1.resolve_right hr_ne
  exact sub_eq_zero.mp hg0

private lemma conv_l1_c0_tendsto_zero {u w : ℕ → ℂ} (hu : Summable (fun i : ℕ => ‖u i‖))
    (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), u i * w (n - i)) atTop (𝓝 0) := by
  have hw_norm : Tendsto (fun m : ℕ => ‖w m‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hw
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hw_norm 1 zero_lt_one
  let M_w : ℝ := 1 + ∑ k ∈ Finset.range N0, ‖w k‖
  have hMw_pos : 0 < M_w := by
    have : 0 ≤ ∑ k ∈ Finset.range N0, ‖w k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp [M_w]; linarith
  have hMw_bd : ∀ m : ℕ, ‖w m‖ ≤ M_w := by
    intro m
    by_cases hm : m < N0
    · have hle : ‖w m‖ ≤ ∑ k ∈ Finset.range N0, ‖w k‖ :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hm)
      dsimp [M_w]; linarith
    · have h1 := hN0 m (Nat.not_lt.mp hm)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      have : 0 ≤ ∑ k ∈ Finset.range N0, ‖w k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      dsimp [M_w]; linarith
  let U : ℝ := 1 + ∑' i : ℕ, ‖u i‖
  have hU_pos : 0 < U := by
    have : 0 ≤ ∑' i : ℕ, ‖u i‖ := tsum_nonneg fun _ => norm_nonneg _
    dsimp [U]; linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N_w, hNw⟩ := Metric.tendsto_atTop.mp hw_norm (ε / (2 * U)) (by positivity)
  obtain ⟨N_u, hNu⟩ := Metric.tendsto_atTop.mp hu.hasSum.tendsto_sum_nat (ε / (2 * M_w)) (by positivity)
  refine ⟨N_u + N_w, fun n hn => ?_⟩
  rw [dist_zero_right]
  have hNu_tail : ∑ i ∈ Finset.Ico N_u (n + 1), ‖u i‖ < ε / (2 * M_w) := by
    have h1 := hNu N_u le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hu.sum_le_tsum _ fun _ _ => norm_nonneg _))] at h1
    have hsplit : ∑ i ∈ Finset.range (n + 1), ‖u i‖ =
        (∑ i ∈ Finset.range N_u, ‖u i‖) + ∑ i ∈ Finset.Ico N_u (n + 1), ‖u i‖ :=
      (Finset.sum_range_add_sum_Ico (fun i => ‖u i‖) (by omega : N_u ≤ n + 1)).symm
    have hle_tsum := hu.sum_le_tsum (Finset.range (n + 1)) fun _ _ => norm_nonneg _
    linarith
  have hsplit_sum : ∑ i ∈ Finset.range (n + 1), u i * w (n - i) =
      (∑ i ∈ Finset.range N_u, u i * w (n - i)) + ∑ i ∈ Finset.Ico N_u (n + 1), u i * w (n - i) :=
    (Finset.sum_range_add_sum_Ico (fun i => u i * w (n - i)) (by omega : N_u ≤ n + 1)).symm
  have hhead : ‖∑ i ∈ Finset.range N_u, u i * w (n - i)‖ ≤ (∑ i ∈ Finset.range N_u, ‖u i‖) * (ε / (2 * U)) := by
    calc ‖∑ i ∈ Finset.range N_u, u i * w (n - i)‖
        ≤ ∑ i ∈ Finset.range N_u, ‖u i * w (n - i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range N_u, ‖u i‖ * (ε / (2 * U)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul]
          have hii : i < N_u := Finset.mem_range.mp hi
          have hnw := hNw (n - i) (by omega)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hnw
          exact mul_le_mul_of_nonneg_left hnw.le (norm_nonneg _)
      _ = (∑ i ∈ Finset.range N_u, ‖u i‖) * (ε / (2 * U)) := by rw [← Finset.sum_mul]
  have hhead_lt : ‖∑ i ∈ Finset.range N_u, u i * w (n - i)‖ < ε / 2 := by
    have hU_le : ∑ i ∈ Finset.range N_u, ‖u i‖ < U := by
      have := hu.sum_le_tsum (Finset.range N_u) fun _ _ => norm_nonneg _
      dsimp [U]; linarith
    calc ‖∑ i ∈ Finset.range N_u, u i * w (n - i)‖
        ≤ (∑ i ∈ Finset.range N_u, ‖u i‖) * (ε / (2 * U)) := hhead
      _ < U * (ε / (2 * U)) := mul_lt_mul_of_pos_right hU_le (by positivity)
      _ = ε / 2 := by field_simp [hU_pos.ne']
  have htail : ‖∑ i ∈ Finset.Ico N_u (n + 1), u i * w (n - i)‖ ≤ (∑ i ∈ Finset.Ico N_u (n + 1), ‖u i‖) * M_w := by
    calc ‖∑ i ∈ Finset.Ico N_u (n + 1), u i * w (n - i)‖
        ≤ ∑ i ∈ Finset.Ico N_u (n + 1), ‖u i * w (n - i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Ico N_u (n + 1), ‖u i‖ * M_w := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hMw_bd _) (norm_nonneg _)
      _ = (∑ i ∈ Finset.Ico N_u (n + 1), ‖u i‖) * M_w := by rw [← Finset.sum_mul]
  have htail_lt : ‖∑ i ∈ Finset.Ico N_u (n + 1), u i * w (n - i)‖ < ε / 2 := by
    calc ‖∑ i ∈ Finset.Ico N_u (n + 1), u i * w (n - i)‖
        ≤ (∑ i ∈ Finset.Ico N_u (n + 1), ‖u i‖) * M_w := htail
      _ < (ε / (2 * M_w)) * M_w := mul_lt_mul_of_pos_right hNu_tail hMw_pos
      _ = ε / 2 := by field_simp [hMw_pos.ne']
  calc ‖∑ i ∈ Finset.range (n + 1), u i * w (n - i)‖
      = ‖(∑ i ∈ Finset.range N_u, u i * w (n - i)) + ∑ i ∈ Finset.Ico N_u (n + 1), u i * w (n - i)‖ := by
        rw [hsplit_sum]
    _ ≤ ‖∑ i ∈ Finset.range N_u, u i * w (n - i)‖ + ‖∑ i ∈ Finset.Ico N_u (n + 1), u i * w (n - i)‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hhead_lt htail_lt
    _ = ε := by ring

private lemma a_seq_tendsto_one (d : RecData) : Tendsto (a_seq d) atTop (𝓝 1) := by
  have hconv : Tendsto (fun n : ℕ =>
      ∑ i ∈ Finset.range (n + 1), b_seq d i * (((n - i + 1 : ℕ) : ℂ) * h_seq d (n - i + 1))) atTop (𝓝 0) :=
    conv_l1_c0_tendsto_zero (u := b_seq d) (w := fun m : ℕ => ((m + 1 : ℕ) : ℂ) * h_seq d (m + 1))
      (b_seq_summable d) (nh_seq_tendsto_zero d)
  have hc_lim : Tendsto (fun n : ℕ => (a_seq d n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ => 1 -
        ∑ i ∈ Finset.range (n + 1), b_seq d i * (((n - i + 1 : ℕ) : ℂ) * h_seq d (n - i + 1)))
        atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hconv
    rw [sub_zero] at h1
    have heq : (fun n : ℕ => 1 - ∑ i ∈ Finset.range (n + 1),
        b_seq d i * (((n - i + 1 : ℕ) : ℂ) * h_seq d (n - i + 1))) =
        fun n : ℕ => (a_seq d n : ℂ) := funext fun n => (a_seq_eq_one_sub_conv d n).symm
    rwa [heq] at h1
  have hre : Tendsto (fun n : ℕ => ((a_seq d n : ℂ)).re) atTop (𝓝 ((1 : ℂ).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp hc_lim
  simpa using hre

theorem OMA.solution : OMA.R_oeis_a398540_R1.H2 := by
  intro v K c hc hv0 hK hrec
  let d : RecData := ⟨v, K, c, hc, hv0, hK, hrec⟩
  refine ⟨1 / R_rad d, one_div_pos.mpr (R_rad_pos d), ?_⟩
  refine (a_seq_tendsto_one d).congr fun n => ?_
  dsimp [d, a_seq]
  rw [one_div, inv_pow, div_eq_mul_inv, inv_inv, mul_comm]
