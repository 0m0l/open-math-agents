import OMAReductions.R_arxiv_1802_07309_R2_H3_R1
import Mathlib
open MeasureTheory Filter Topology

theorem OMA.solution : OMA.R_arxiv_1802_07309_R2_H3_R1.H1 := by
  intro Q hp l hi hq
  have one : Integrable (fun _ : ℝ => (1:ℝ)) Q := integrable_const _
  have sub : Integrable (fun x : ℝ => 1-x) Q := one.sub hi
  have z : Integrable (fun _ : ℝ => (0:ℝ)) Q := integrable_const _
  have pos : Integrable (fun x : ℝ => max 0 (1-x)) Q := z.sup sub
  have gap : 1 - (∫ x, x ∂Q) ≤ ∫ x, max 0 (1-x) ∂Q := by
    have h := integral_mono sub pos (fun x => le_max_right (0:ℝ) (1-x))
    rw [integral_sub one hi,integral_const] at h
    simpa using h
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [sq]
  apply le_trans (mul_le_of_le_one_right (le_max_left _ _)
    (max_le zero_le_one (sub_le_self _ hq)))
  exact max_le (integral_nonneg (fun _ => le_max_left _ _)) gap
