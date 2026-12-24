import OMAReductions.R_mo_363011_R1_H2_R1_H2_R1_H2_R1

/-- Tight rational bracket for Real.exp x via Real.exp_bound with 10 terms (|x| ≤ 1). -/
private lemma exp_bounds_10 {x : ℝ} (hx : |x| ≤ 1) :
    (∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ)) - |x| ^ 10 * ((10 + 1 : ℝ) / ((10 : ℕ).factorial * 10)) ≤
      Real.exp x ∧
    Real.exp x ≤
      (∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ)) + |x| ^ 10 * ((10 + 1 : ℝ) / ((10 : ℕ).factorial * 10)) := by
  have h := Real.exp_bound hx (n := 10) (by norm_num)
  rw [abs_le] at h
  exact ⟨by linarith, by linarith⟩

/-- A reduced rational q with 50 < q.den ≤ 100 cannot lie inside (lo, hi). -/
private lemma rat_not_mem_Ioo_den_51_100 {x lo hi : ℝ} (hlo : lo < x) (hhi : x < hi)
    (hgap : ∀ d : ℕ, 51 ≤ d → d ≤ 100 → ∀ m : ℤ, Nat.Coprime m.natAbs d →
      ¬ ((d : ℝ) * lo < (m : ℝ) ∧ (m : ℝ) < (d : ℝ) * hi))
    {q : ℚ} (h1 : 50 < q.den) (h2 : q.den ≤ 100) : x ≠ (q : ℝ) := by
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
  exact hgap q.den (by omega) h2 q.num q.reduced ⟨hlo', hhi'⟩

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

private lemma int_eq_between (k : ℤ) {m : ℤ} {lo hi : ℝ}
    (hlo : (k : ℝ) - 1 ≤ lo) (hhi : hi ≤ (k : ℝ) + 1)
    (hmlo : lo < (m : ℝ)) (hmhi : (m : ℝ) < hi) : m = k := by
  have h1 : ((k - 1 : ℤ) : ℝ) < (m : ℝ) := by
    have : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
    rw [this]; exact lt_of_le_of_lt hlo hmlo
  have h2 : (m : ℝ) < ((k + 1 : ℤ) : ℝ) := by
    have : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [this]; exact lt_of_lt_of_le hmhi hhi
  have hk1 : k - 1 < m := by exact_mod_cast h1
  have hk2 : m < k + 1 := by exact_mod_cast h2
  omega

theorem OMA.solution : OMA.R_mo_363011_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
    refine rat_not_mem_Ioo_den_51_100 ha_lo ha_hi ?_ hq1 hq2
    intro d hd1 hd2 m hcop ⟨hmlo, hmhi⟩
    interval_cases d
    · exact no_int_between 20 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 21 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 21 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 22 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 22 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 22 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 23 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 23 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 24 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 24 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 25 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 25 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 25 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 26 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 26 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 27 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 27 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 27 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 28 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 28 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 29 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 29 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 29 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 30 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 30 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 31 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 31 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 32 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 32 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 32 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 33 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 33 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 34 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 34 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 34 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 35 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 35 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 36 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 36 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 36 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 37 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 37 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 38 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 38 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 38 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 39 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 39 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 40 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 40 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 41 (by norm_num) (by norm_num) hmlo hmhi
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
    refine rat_not_mem_Ioo_den_51_100 hb_lo hb_hi ?_ hq1 hq2
    intro d hd1 hd2 m hcop ⟨hmlo, hmhi⟩
    interval_cases d
    · exact no_int_between 75 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 77 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 78 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 80 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 81 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 82 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 84 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 85 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 87 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 88 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 90 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 91 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 93 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 94 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 96 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 97 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 99 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 100 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 102 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 103 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 105 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 106 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 108 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 109 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 111 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 112 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 114 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 115 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 117 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 118 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 120 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 121 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 122 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 124 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 125 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 127 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 128 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 130 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 131 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 133 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 134 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 136 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 137 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 139 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 140 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 142 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 143 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 145 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 146 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 148 (by norm_num) (by norm_num) hmlo hmhi
