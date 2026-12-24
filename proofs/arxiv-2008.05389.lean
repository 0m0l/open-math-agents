import OMAStatements.S_arxiv_2008_05389
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_05389.main := by
  intro r t φ i hr ht _hi _hi₀ hφ
  have hterm : ∀ k, 2 / r ≤ (∑ j ∈ Finset.Ico (i k) (i (k + 1)), (t (j + 1) - t j)) +
      2 / (r * Real.cos (φ (i (k + 1)))) := by
    intro k
    have hs : 0 ≤ ∑ j ∈ Finset.Ico (i k) (i (k + 1)), (t (j + 1) - t j) :=
      Finset.sum_nonneg (fun j _ => by linarith [ht (Nat.lt_succ_self j)])
    have hc : 0 < Real.cos (φ (i (k + 1))) :=
      Real.cos_pos_of_mem_Ioo (hφ k)
    have hc1 : Real.cos (φ (i (k + 1))) ≤ 1 := Real.cos_le_one _
    have : 2 / r ≤ 2 / (r * Real.cos (φ (i (k + 1)))) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    linarith
  apply Filter.tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ) * (2 / r))
  · intro n
    calc (n : ℝ) * (2 / r) = ∑ k ∈ Finset.range n, 2 / r := by simp
      _ ≤ _ := Finset.sum_le_sum (fun k _ => hterm k)
  · exact tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
