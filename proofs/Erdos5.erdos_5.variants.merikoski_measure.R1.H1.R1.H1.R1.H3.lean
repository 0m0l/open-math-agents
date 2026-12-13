import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R1.H3 := by
  intro β hβ ε he
  have intervals (i : Fin 4) :
      β i + (i.val : ℝ) * ε / 4 < β i + ((i.val : ℝ) + 1) * ε / 4 := by
    linarith
  choose q hlo hhi using fun i => exists_rat_btwn (intervals i)
  refine ⟨q, ?_, ?_⟩
  · intro i j hij
    have step : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have h : (q i : ℝ) < (q j : ℝ) := by
      linarith [hhi i, hlo j, hβ hij.le, mul_le_mul_of_nonneg_right step he.le]
    exact_mod_cast h
  · intro i
    have bound : (i.val : ℝ) + 1 ≤ 4 := by
      exact_mod_cast (show i.val + 1 ≤ 4 from i.isLt)
    have pos : 0 ≤ (i.val : ℝ) * ε := by positivity
    apply abs_lt.mpr
    constructor
    · linarith [hlo i]
    · linarith [hhi i, mul_le_mul_of_nonneg_right bound he.le]
