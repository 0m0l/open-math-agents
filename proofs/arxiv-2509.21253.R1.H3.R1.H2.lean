import OMAReductions.R_arxiv_2509_21253_R1_H3_R1
import Mathlib
open Finset

theorem OMA.solution : OMA.R_arxiv_2509_21253_R1_H3_R1.H2 := by
  intro b u T m w q hm hw ht hc
  have cs : (∑ j ∈ T, u j)^2 ≤ (T.card:ℝ) * ∑ j ∈ T, (u j)^2 :=
    sq_sum_le_card_mul_sum_sq
  have h : m^2 ≤ 4*((T.card:ℝ) * ∑ j ∈ T, (u j)^2) := by
    linarith only [pow_le_pow_left₀ hm ht 2, cs]
  have hi : ∑ j ∈ T, (u j)^2 ≤ ∑ j, (u j)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun j _ _ => sq_nonneg _)
  have last : 8*(T.card:ℝ) * (∑ j ∈ T, (u j)^2) ≤ q * ∑ j, (u j)^2 :=
    mul_le_mul hc hi (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) T.card])
  linarith only [mul_le_mul_of_nonneg_left h hw, mul_le_mul_of_nonneg_left last hw]
