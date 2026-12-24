import OMAReductions.R_arxiv_2312_15956_R3
import Mathlib
open Finset

theorem OMA.solution : OMA.R_arxiv_2312_15956_R3.H1 := by
  intro D rat mul n B x sym
  let f (i j : Fin n) := D (x i) * ((B i j : ℝ) * x j)
  have terms (i j : Fin n) :
      D ((B i j : ℝ) * x i * x j) = f i j + f j i := by
    rw [mul,mul,rat]
    dsimp [f]
    rw [sym i j]
    ring
  calc
    _ = ∑ i, ∑ j, (f i j + f j i) := by simp only [map_sum,terms]
    _ = (∑ i, ∑ j, f i j) + ∑ i, ∑ j, f j i := by simp only [sum_add_distrib]
    _ = 2 * ∑ i, ∑ j, f i j := by
      conv_lhs => rhs; rw [sum_comm]
      rw [two_mul]
    _ = _ := by simp only [f,mul_sum]
