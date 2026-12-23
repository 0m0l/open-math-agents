import OMAStatements.S_mo_64793
import Mathlib

open OMA.S_mo_64793 in
theorem OMA.solution : type_of% @OMA.S_mo_64793.main := by
  have hX : ∀ p ∈ X, p.2.2.2 ^ 2 ≤ 1 ∧ p.1 ^ 2 ≤ 1 ∧ p.2.1 ^ 2 ≤ 1 ∧ p.2.2.1 ^ 2 ≤ 1 := by
    rintro p ⟨-, h⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2.1, sq_nonneg p.2.2.2]
  have hCV : CriticalValues = Set.Icc (-1 : ℝ) 1 := by
    ext r
    constructor
    · rintro ⟨p, hp, rfl, -, -, -⟩
      have := (sq_le_one_iff_abs_le_one _).mp (hX p hp).1
      exact abs_le.mp this
    · intro hr
      have hr' : r ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr hr)
      refine ⟨(0, 0, Real.sqrt (1 - r ^ 2), r), ⟨by simp, ?_⟩, rfl, by simp, by simp, by simp⟩
      simp only
      rw [Real.sq_sqrt (by linarith)]
      ring
  refine ⟨?_, hCV, ?_⟩
  · apply Metric.isCompact_of_isClosed_isBounded
    · apply IsClosed.inter
      · exact isClosed_eq (by fun_prop) continuous_const
      · exact isClosed_eq (by fun_prop) continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun p hp => ?_⟩
      obtain ⟨h4, h1, h2, h3⟩ := hX p hp
      rw [Metric.mem_closedBall, dist_zero_right]
      simp only [Prod.norm_def, Real.norm_eq_abs]
      rw [sq_le_one_iff_abs_le_one] at h1 h2 h3 h4
      exact max_le h1 (max_le h2 (max_le h3 h4))
  · rw [hCV]; exact Set.Icc_infinite (by norm_num)
