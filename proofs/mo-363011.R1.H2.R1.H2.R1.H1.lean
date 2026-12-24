import OMAReductions.R_mo_363011_R1_H2_R1_H2_R1

/-- Tight rational bracket for Real.exp x via Real.exp_bound with 10 terms (|x| ≤ 1). -/
private lemma exp_bounds_10 {x : ℝ} (hx : |x| ≤ 1) :
    (∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ)) - |x| ^ 10 * ((10 + 1 : ℝ) / ((10 : ℕ).factorial * 10)) ≤
      Real.exp x ∧
    Real.exp x ≤
      (∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ)) + |x| ^ 10 * ((10 + 1 : ℝ) / ((10 : ℕ).factorial * 10)) := by
  have h := Real.exp_bound hx (n := 10) (by norm_num)
  rw [abs_le] at h
  exact ⟨by linarith, by linarith⟩

/-- A rational q with 20 < q.den ≤ 50 cannot lie inside an open interval (lo, hi)
if for every integer d ∈ [21, 50] no integer m satisfies d * lo < m < d * hi. -/
private lemma rat_not_mem_Ioo_den_21_50 {x lo hi : ℝ} (hlo : lo < x) (hhi : x < hi)
    (hgap : ∀ d : ℕ, 21 ≤ d → d ≤ 50 → ∀ m : ℤ, ¬ ((d : ℝ) * lo < (m : ℝ) ∧ (m : ℝ) < (d : ℝ) * hi))
    {q : ℚ} (h1 : 20 < q.den) (h2 : q.den ≤ 50) : x ≠ (q : ℝ) := by
  intro heq
  have hd_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast (by omega : 0 < q.den)
  have hmul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    have := Rat.cast_def (K := ℝ) q
    rw [this]
    field_simp [hd_pos.ne']
  have hlo' : (q.den : ℝ) * lo < (q.num : ℝ) := by
    rw [← hmul, ← heq]
    exact mul_lt_mul_of_pos_left hlo hd_pos
  have hhi' : (q.num : ℝ) < (q.den : ℝ) * hi := by
    rw [← hmul, ← heq]
    exact mul_lt_mul_of_pos_left hhi hd_pos
  exact hgap q.den (by omega) h2 q.num ⟨hlo', hhi'⟩

private lemma no_int_between (k : ℤ) {m : ℤ} {lo hi : ℝ}
    (hlo : (k : ℝ) ≤ lo) (hhi : hi ≤ (k : ℝ) + 1)
    (hmlo : lo < (m : ℝ)) (hmhi : (m : ℝ) < hi) : False := by
  have h1 : (k : ℝ) < (m : ℝ) := lt_of_le_of_lt hlo hmlo
  have h2 : (m : ℝ) < (k + 1 : ℤ) := by
    have : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [this]; exact lt_of_lt_of_le hmhi hhi
  have hk1 : k < m := by exact_mod_cast h1
  have hk2 : m < k + 1 := by exact_mod_cast h2
  omega

theorem OMA.solution : OMA.R_mo_363011_R1_H2_R1_H2_R1.H1 := by
  intro ω hω hΩ q hq1 hq2
  have hω_lo : (0.56713 : ℝ) < ω := by
    by_contra hle
    push_neg at hle
    have hmul : ω * Real.exp ω ≤ (0.56713 : ℝ) * Real.exp (0.56713 : ℝ) :=
      mul_le_mul hle (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le (by norm_num)
    have hb := (exp_bounds_10 (x := (0.56713 : ℝ)) (by norm_num)).2
    have he : Real.exp (0.56713 : ℝ) < 1.76322 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial] at hb
      norm_num at hb
      linarith
    have : ω * Real.exp ω < 1 := by nlinarith
    linarith
  have hω_hi : ω < (0.56715 : ℝ) := by
    by_contra hle
    push_neg at hle
    have hmul : (0.56715 : ℝ) * Real.exp (0.56715 : ℝ) ≤ ω * Real.exp ω :=
      mul_le_mul hle (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le (by linarith)
    have hb := (exp_bounds_10 (x := (0.56715 : ℝ)) (by norm_num)).1
    have he : (1.76322 : ℝ) < Real.exp (0.56715 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial] at hb
      norm_num at hb
      linarith
    have : 1 < ω * Real.exp ω := by nlinarith
    linarith
  constructor
  · have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
    have harg_lo : (-0.89088 : ℝ) < -(Real.pi * ω) / 2 := by nlinarith
    have harg_hi : -(Real.pi * ω) / 2 < (-0.89084 : ℝ) := by nlinarith
    have ha_lo : (0.41026 : ℝ) < Real.exp (-(Real.pi * ω) / 2) := by
      have hb := (exp_bounds_10 (x := (-0.89088 : ℝ)) (by norm_num)).1
      have h1 : (0.41026 : ℝ) < Real.exp (-0.89088 : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial] at hb
        norm_num at hb
        linarith
      exact h1.trans (Real.exp_lt_exp.mpr harg_lo)
    have ha_hi : Real.exp (-(Real.pi * ω) / 2) < (0.41034 : ℝ) := by
      have hb := (exp_bounds_10 (x := (-0.89084 : ℝ)) (by norm_num)).2
      have h1 : Real.exp (-0.89084 : ℝ) < (0.41034 : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial] at hb
        norm_num at hb
        linarith
      exact (Real.exp_lt_exp.mpr harg_hi).trans h1
    refine rat_not_mem_Ioo_den_21_50 ha_lo ha_hi ?_ hq1 hq2
    intro d hd1 hd2 m ⟨hmlo, hmhi⟩
    interval_cases d
    · exact no_int_between 8 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 9 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 9 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 9 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 10 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 10 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 11 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 11 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 11 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 12 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 12 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 13 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 13 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 13 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 14 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 14 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 15 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 15 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 16 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 16 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 16 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 17 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 17 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 18 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 18 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 18 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 19 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 19 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 20 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 20 (by norm_num) (by norm_num) hmlo hmhi
  · have hlog_lo : (0.69314718 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_hi : Real.log 2 < (0.69314719 : ℝ) := by linarith [Real.log_two_lt_d9]
    have harg_lo : (0.39310 : ℝ) < Real.log 2 * ω := by nlinarith
    have harg_hi : Real.log 2 * ω < (0.39312 : ℝ) := by nlinarith
    have hrpow : Real.rpow 2 ω = Real.exp (Real.log 2 * ω) :=
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) ω
    have hb_lo : (1.48155 : ℝ) < Real.rpow 2 ω := by
      rw [hrpow]
      have hb := (exp_bounds_10 (x := (0.39310 : ℝ)) (by norm_num)).1
      have h1 : (1.48155 : ℝ) < Real.exp (0.39310 : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial] at hb
        norm_num at hb
        linarith
      exact h1.trans (Real.exp_lt_exp.mpr harg_lo)
    have hb_hi : Real.rpow 2 ω < (1.48163 : ℝ) := by
      rw [hrpow]
      have hb := (exp_bounds_10 (x := (0.39312 : ℝ)) (by norm_num)).2
      have h1 : Real.exp (0.39312 : ℝ) < (1.48163 : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial] at hb
        norm_num at hb
        linarith
      exact (Real.exp_lt_exp.mpr harg_hi).trans h1
    refine rat_not_mem_Ioo_den_21_50 hb_lo hb_hi ?_ hq1 hq2
    intro d hd1 hd2 m ⟨hmlo, hmhi⟩
    interval_cases d
    · exact no_int_between 31 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 32 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 34 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 35 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 37 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 38 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 40 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 41 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 42 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 44 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 45 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 47 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 48 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 50 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 51 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 53 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 54 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 56 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 57 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 59 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 60 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 62 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 63 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 65 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 66 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 68 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 69 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 71 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 72 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 74 (by norm_num) (by norm_num) hmlo hmhi
