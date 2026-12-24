import OMAReductions.R_mo_363011_R1_H2_R1

/-- Tight rational bracket for `Real.exp x` via `Real.exp_bound` with 8 terms (`|x| ≤ 1`). -/
private lemma exp_bounds_8 {x : ℝ} (hx : |x| ≤ 1) :
    (∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ)) - |x| ^ 8 * ((8 + 1 : ℝ) / ((8 : ℕ).factorial * 8)) ≤
      Real.exp x ∧
    Real.exp x ≤
      (∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ)) + |x| ^ 8 * ((8 + 1 : ℝ) / ((8 : ℕ).factorial * 8)) := by
  have h := Real.exp_bound hx (n := 8) (by norm_num)
  rw [abs_le] at h
  exact ⟨by linarith, by linarith⟩

/-- A rational `q` with `10 < q.den ≤ 20` cannot lie inside an open interval `(lo, hi)`
if for every integer `d ∈ [11, 20]` no integer `m` satisfies `d * lo < m < d * hi`. -/
private lemma rat_not_mem_Ioo_den_11_20 {x lo hi : ℝ} (hlo : lo < x) (hhi : x < hi)
    (hgap : ∀ d : ℕ, 11 ≤ d → d ≤ 20 → ∀ m : ℤ, ¬ ((d : ℝ) * lo < (m : ℝ) ∧ (m : ℝ) < (d : ℝ) * hi))
    {q : ℚ} (h1 : 10 < q.den) (h2 : q.den ≤ 20) : x ≠ (q : ℝ) := by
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

theorem OMA.solution : OMA.R_mo_363011_R1_H2_R1.H1 := by
  intro ω hω hΩ q hq1 hq2
  -- Step 1: Bracket ω ∈ (0.567, 0.5675) using monotonicity of x ↦ x * exp x on (0, ∞).
  have hω_lo : (0.567 : ℝ) < ω := by
    by_contra hle
    push_neg at hle
    have hmul : ω * Real.exp ω ≤ (0.567 : ℝ) * Real.exp (0.567 : ℝ) :=
      mul_le_mul hle (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le (by norm_num)
    have hb := (exp_bounds_8 (x := (0.567 : ℝ)) (by norm_num)).2
    have he : Real.exp (0.567 : ℝ) < 1.7635 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial] at hb
      norm_num at hb
      linarith
    have : ω * Real.exp ω < 1 := by nlinarith
    linarith
  have hω_hi : ω < (0.5675 : ℝ) := by
    by_contra hle
    push_neg at hle
    have hmul : (0.5675 : ℝ) * Real.exp (0.5675 : ℝ) ≤ ω * Real.exp ω :=
      mul_le_mul hle (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le (by linarith)
    have hb := (exp_bounds_8 (x := (0.5675 : ℝ)) (by norm_num)).1
    have he : (1.7635 : ℝ) < Real.exp (0.5675 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial] at hb
      norm_num at hb
      linarith
    have : 1 < ω * Real.exp ω := by nlinarith
    linarith
  constructor
  · -- Part 1: exp(-π * ω / 2) ∈ (0.4095, 0.4110), misses all rationals with 11 ≤ den ≤ 20.
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have harg_lo : (-0.892 : ℝ) < -(Real.pi * ω) / 2 := by nlinarith
    have harg_hi : -(Real.pi * ω) / 2 < (-0.890 : ℝ) := by nlinarith
    have ha_lo : (0.4095 : ℝ) < Real.exp (-(Real.pi * ω) / 2) := by
      have hb := (exp_bounds_8 (x := (-0.892 : ℝ)) (by norm_num)).1
      have h1 : (0.4095 : ℝ) < Real.exp (-0.892 : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial] at hb
        norm_num at hb
        linarith
      exact h1.trans (Real.exp_lt_exp.mpr harg_lo)
    have ha_hi : Real.exp (-(Real.pi * ω) / 2) < (0.4110 : ℝ) := by
      have hb := (exp_bounds_8 (x := (-0.890 : ℝ)) (by norm_num)).2
      have h1 : Real.exp (-0.890 : ℝ) < (0.4110 : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial] at hb
        norm_num at hb
        linarith
      exact (Real.exp_lt_exp.mpr harg_hi).trans h1
    refine rat_not_mem_Ioo_den_11_20 ha_lo ha_hi ?_ hq1 hq2
    intro d hd1 hd2 m ⟨hmlo, hmhi⟩
    interval_cases d
    · exact no_int_between 4 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 4 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 5 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 5 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 6 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 6 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 6 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 7 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 7 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 8 (by norm_num) (by norm_num) hmlo hmhi
  · -- Part 2: 2^ω ∈ (1.480, 1.483), misses all rationals with 11 ≤ den ≤ 20.
    have hlog_lo : (0.6931 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hlog_hi : Real.log 2 < (0.6932 : ℝ) := by
      linarith [Real.log_two_lt_d9]
    have harg_lo : (0.392 : ℝ) < Real.log 2 * ω := by nlinarith
    have harg_hi : Real.log 2 * ω < (0.394 : ℝ) := by nlinarith
    have hrpow : Real.rpow 2 ω = Real.exp (Real.log 2 * ω) :=
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) ω
    have hb_lo : (1.479 : ℝ) < Real.rpow 2 ω := by
      rw [hrpow]
      have hb := (exp_bounds_8 (x := (0.392 : ℝ)) (by norm_num)).1
      have h1 : (1.479 : ℝ) < Real.exp (0.392 : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial] at hb
        norm_num at hb
        linarith
      exact h1.trans (Real.exp_lt_exp.mpr harg_lo)
    have hb_hi : Real.rpow 2 ω < (1.483 : ℝ) := by
      rw [hrpow]
      have hb := (exp_bounds_8 (x := (0.394 : ℝ)) (by norm_num)).2
      have h1 : Real.exp (0.394 : ℝ) < (1.483 : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial] at hb
        norm_num at hb
        linarith
      exact (Real.exp_lt_exp.mpr harg_hi).trans h1
    refine rat_not_mem_Ioo_den_11_20 hb_lo hb_hi ?_ hq1 hq2
    intro d hd1 hd2 m ⟨hmlo, hmhi⟩
    interval_cases d
    · exact no_int_between 16 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 17 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 19 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 20 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 22 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 23 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 25 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 26 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 28 (by norm_num) (by norm_num) hmlo hmhi
    · exact no_int_between 29 (by norm_num) (by norm_num) hmlo hmhi
