import OMAReductions.R_arxiv_2309_00190_R2
import Mathlib
open Finset

theorem OMA.solution : OMA.R_arxiv_2309_00190_R2.H2 := by
  intro I J s t P Q x y u z nn balance totals
  have rearrange (A : I → J → ℝ) (b : J → ℝ) :
      (∑ j ∈ t, (∑ i ∈ s, A i j) * |b j - 1|) =
      ∑ i ∈ s, ∑ j ∈ t, A i j * |b j - 1| := by
    simp only [sum_mul]
    rw [sum_comm]
  rw [rearrange,rearrange,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have step (A : J → ℝ) (b : J → ℝ) (h : ∀ j ∈ t, 0 ≤ A j) :
      |(∑ j ∈ t, A j * b j) - ∑ j ∈ t, A j| ≤ ∑ j ∈ t, A j * |b j-1| := by
    rw [← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    refine sum_le_sum fun j hj => ?_
    rw [← mul_sub_one, abs_mul,abs_of_nonneg (h j hj)]
  have l := step (P i) x fun j hj => (nn i hi j hj).1
  have r := step (Q i) y fun j hj => (nn i hi j hj).2
  obtain ⟨pos,row⟩ := totals i hi
  have c : |(∑ j ∈ t, Q i j) - u i| = u i * |z i - 1| := by
    rw [row,← mul_sub_one,abs_mul,abs_of_nonneg pos]
  rw [balance i hi] at l
  exact abs_le.mpr ⟨by linarith [(abs_le.mp l).2,(abs_le.mp r).1,(abs_le.mp c.le).1],
    by linarith [(abs_le.mp l).1,(abs_le.mp r).2,(abs_le.mp c.le).2]⟩
