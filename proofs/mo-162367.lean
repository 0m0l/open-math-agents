import OMAStatements.S_mo_162367
import Mathlib
open OMA.S_mo_162367 MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_162367.main := by
  intro μ inst m
  classical
  let c := fun ij : ℕ × ℕ => if ij = (1,1) then (1:ℂ) else 0
  have hmem : (1,1) ∈ inds (m+2) := by simp [inds]
  refine ⟨c, ?_, ?_⟩
  · apply (integrable_const (1:ℝ)).mono'
    · unfold ratio mono
      apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards with z
      have hs : (1:ℝ) ≤ ∑ ij ∈ inds m, ‖mono ij z‖^2 := by
        have h := Finset.single_le_sum (f := fun ij => ‖mono ij z‖^2) (fun i _ => sq_nonneg _) (show (0,0) ∈ inds m by simp [inds])
        simpa [mono] using h
      simp only [ratio, c, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hmem, if_true, mono, pow_one, norm_mul]
      simp only [mono,norm_mul] at hs
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases h : ‖z.1‖^4 + ‖z.2‖^4 = 0
      · simp [h]
      · apply (div_le_one (mul_pos (lt_of_lt_of_le zero_lt_one hs) (lt_of_le_of_ne (by positivity) (Ne.symm h)))).2
        calc
          _ ≤ ‖z.1‖^4 + ‖z.2‖^4 := by nlinarith [sq_nonneg (‖z.1‖^2-‖z.2‖^2), sq_nonneg (‖z.1‖*‖z.2‖)]
          _ ≤ _ := le_mul_of_one_le_left (by positivity) hs
  · rintro ⟨a,b,h⟩
    have hh := h _ hmem
    have ha (uv : ℕ × ℕ) : ((1,1):ℕ × ℕ) ≠ (uv.1+2,uv.2) := by intro e; have := congrArg Prod.fst e; simp at this
    have hb (uv : ℕ × ℕ) : ((1,1):ℕ × ℕ) ≠ (uv.1,uv.2+2) := by intro e; have := congrArg Prod.snd e; simp at this
    simp [c, ha, hb] at hh
