import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_twentyone_le_rank_height_count_asymptotic_R1

/-! Bridge from eventual polynomial-root bounds `c(H)^(j+1) ≤ H` to `c(H) ≤ H^{o(1)}`. -/

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve
open scoped Topology
open Filter (atTop)

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_twentyone_le_rank_height_count_asymptotic_R1.H1 := by
  intro hpoly
  let c : ℕ → ℕ := fun H => {E ∈ heightLE H | 21 ≤ E.rank}.ncard
  refine ⟨fun H => Real.log (c H : ℝ) / Real.log (H : ℝ), ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨H₀, hH₀⟩ := hpoly j
    refine ⟨max H₀ 2, fun H hH => ?_⟩
    have hH2 : 2 ≤ H := le_trans (le_max_right _ _) hH
    have hH0 : H₀ ≤ H := le_trans (le_max_left _ _) hH
    have hlogH_pos : 0 < Real.log (H : ℝ) := by
      apply Real.log_pos
      exact_mod_cast (by omega : 1 < H)
    rw [Real.dist_eq, sub_zero]
    by_cases hc : c H = 0
    · simp [hc, hε]
    · have hc1 : (1 : ℝ) ≤ (c H : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hc)
      have hlogc_nn : 0 ≤ Real.log (c H : ℝ) := Real.log_nonneg hc1
      have hpow : ((c H : ℝ) ^ (j + 1)) ≤ (H : ℝ) := by exact_mod_cast hH₀ H hH0
      have hlog_le : ((j + 1 : ℕ) : ℝ) * Real.log (c H : ℝ) ≤ Real.log (H : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (pow_pos (by linarith) _) hpow
      have hf_nn : 0 ≤ Real.log (c H : ℝ) / Real.log (H : ℝ) :=
        div_nonneg hlogc_nn hlogH_pos.le
      have hf_le : Real.log (c H : ℝ) / Real.log (H : ℝ) ≤ 1 / ((j : ℝ) + 1) := by
        rw [div_le_div_iff₀ hlogH_pos (by positivity)]
        push_cast at hlog_le
        linarith
      rw [abs_of_nonneg hf_nn]
      exact lt_of_le_of_lt hf_le hj
  · intro H hH
    by_cases hc : c H = 0
    · simp only [c] at hc
      rw [hc, Nat.cast_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg H) _
    · have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
      have hlogH_ne : Real.log (H : ℝ) ≠ 0 := by
        apply ne_of_gt
        apply Real.log_pos
        exact_mod_cast hH
      have hc_pos : (0 : ℝ) < (c H : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hc)
      change (c H : ℝ) ≤ (H : ℝ) ^ (Real.log (c H : ℝ) / Real.log (H : ℝ))
      rw [Real.rpow_def_of_pos hH_pos, mul_div_cancel₀ _ hlogH_ne, Real.exp_log hc_pos]
