import OMAStatements.S_arxiv_2008_05389
import Mathlib.Order.Filter.AtTopBot.Field

open OMA.S_arxiv_2008_05389
open Filter
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_05389.main := by
  intro r t φ i hr ht hi hi₀ hφ
  have hc : 0 < (2 : ℝ) / r := div_pos (by norm_num) hr
  have hlim : Tendsto (fun n : ℕ => (2 / r) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono (fun n => ?_) hlim
  calc
    (2 / r) * (n : ℝ) = ∑ k ∈ Finset.range n, (2 : ℝ) / r := by
      simp [mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      have hcos := Real.cos_pos_of_mem_Ioo (hφ k)
      have hd : 0 < r * Real.cos (φ (i (k + 1))) := mul_pos hr hcos
      have hle : r * Real.cos (φ (i (k + 1))) ≤ r := by
        simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one (φ (i (k + 1)))) hr.le
      have hb : (2 : ℝ) / r ≤ 2 / (r * Real.cos (φ (i (k + 1)))) :=
        div_le_div_of_nonneg_left (by norm_num) hd hle
      have hs : 0 ≤ ∑ j ∈ Finset.Ico (i k) (i (k + 1)), (t (j + 1) - t j) := by
        apply Finset.sum_nonneg
        intro j hj
        exact sub_nonneg.mpr (ht.monotone (Nat.le_succ j))
      exact hb.trans (le_add_of_nonneg_left hs)
