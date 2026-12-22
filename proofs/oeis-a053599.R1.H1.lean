import OMAReductions.R_oeis_a053599_R1
import Mathlib

-- Step oeis-a053599.R1.H1: hypothesis H1 of reduction oeis-a053599.R1
-- Credit: @lennyRug
-- H1 := b 0 = 0

open OMA.S_oeis_a053599 in
/-- No raised subset fits inside an interval with at most one element. -/
lemma OMA.b_small (N : ℕ) (hN : N ≤ 1) : b N = 0 := by
  classical
  unfold b bset
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hr
  rw [Finset.mem_powerset] at hS
  obtain ⟨m, hm, L, hL, hlt, -⟩ := hr
  have h1 := Finset.mem_Icc.mp (hS hm)
  have h2 := Finset.mem_Icc.mp (hS hL)
  omega

theorem OMA.solution : OMA.R_oeis_a053599_R1.H1 :=
  OMA.b_small 0 (by norm_num)
