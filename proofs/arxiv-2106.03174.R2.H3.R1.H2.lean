import OMAReductions.R_arxiv_2106_03174_R2_H3_R1
import Mathlib

open Finset
open scoped RealInnerProductSpace

theorem OMA.solution : OMA.R_arxiv_2106_03174_R2_H3_R1.H2 := by
  intro n k D Z a B hd hp
  obtain ⟨ha,hb,hr,hc,he⟩ := hp
  have row : ∀ F : Fin n → Fin n → ℝ, (∀ i, (∑ j, F i j) ≤ D/2) →
      (∑ i, ∑ j, a i * F i j) ≤ D/2 := by
    intro F hf
    calc
      _ = ∑ i, a i * (∑ j, F i j) := by simp_rw [mul_sum]
      _ ≤ ∑ i, a i * (D/2) := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hf i) (ha i)
      _ = (∑ i, a i) * (D/2) := by rw [sum_mul]
      _ ≤ D/2 := mul_le_of_le_one_left (by positivity) hb
  have col : (∑ i, ∑ j, a j * B i j) ≤ D/2 := by
    rw [sum_comm]
    exact row (fun j i => B i j) hc
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp_rw [inner_sum]
  calc
    _ ≤ ∑ i, ∑ j, (a i + a j) * B i j :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => he i j
    _ = (∑ i, ∑ j, a i * B i j) + ∑ i, ∑ j, a j * B i j := by
      simp_rw [add_mul,sum_add_distrib]
    _ ≤ D := by linarith [row B hr]
