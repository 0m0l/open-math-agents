import OMAStatements.S_mo_393774
import Mathlib

open Set MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393774.main) := by
  intro h
  have hG1 : ∀ y ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun y : ℝ => (1 - |y - 1|) / 2) ((1/2 : ℝ) / 1) (Icc 0 1) y := by
    intro y hy
    have hd : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) y := by simpa using (hasDerivAt_id y).div_const 2
    refine (hd.hasDerivWithinAt.congr (fun z hz => ?_) ?_).congr_deriv (by norm_num)
    · rw [abs_of_nonpos (by linarith [hz.2])]; ring
    · rw [abs_of_nonpos (by linarith [hy.2])]; ring
  have hG2 : ∀ y ∈ Icc (1:ℝ) 2, HasDerivWithinAt (fun y : ℝ => (1 - |y - 1|) / 2) ((-1/2 : ℝ) / 1) (Icc 1 2) y := by
    intro y hy
    have hd : HasDerivAt (fun y : ℝ => (2 - y) / 2) (-1 / 2) y := by
      simpa using ((hasDerivAt_id y).const_sub 2).div_const 2
    refine (hd.hasDerivWithinAt.congr (fun z hz => ?_) ?_).congr_deriv (by norm_num)
    · rw [abs_of_nonneg (by linarith [hz.1])]; ring
    · rw [abs_of_nonneg (by linarith [hy.1])]; ring
  have hu : ∀ y ∈ Icc (0:ℝ) 2, HasDerivWithinAt (fun _ : ℝ => (1:ℝ)) ((0:ℝ) / 1) (Icc 0 2) y := by
    intro y _
    simpa using hasDerivWithinAt_const y (Icc (0:ℝ) 2) (1:ℝ)
  have hc : ContinuousOn (fun y : ℝ => (1 - |y - 1|) / 2) (Icc 0 2) := by fun_prop
  have := h 0 2 1 1 (by norm_num) (by norm_num) (by norm_num) _ (1/2) (-1/2) hc (by norm_num) (by norm_num)
    hG1 hG2 (by norm_num) (fun _ => 1) 0 hu
  rw [frontier_Ioo (by norm_num : (0:ℝ) < 2)] at this
  have e : ∀ y : ℝ, (1:ℝ) * (if y = 0 then -(1/2 : ℝ) else -1/2) = -1/2 := by
    intro y; split_ifs <;> norm_num
  simp only [e] at this
  rw [setIntegral_const] at this
  have hcount : (Measure.count : Measure ℝ).real ({0, 2} : Set ℝ) = 2 := by
    rw [show ({0, 2} : Set ℝ) = ((({0, 2} : Finset ℝ)) : Set ℝ) by simp]
    rw [measureReal_def, Measure.count_apply_finset]
    norm_num
  rw [hcount] at this
  norm_num at this
