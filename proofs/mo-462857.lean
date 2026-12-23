import OMAStatements.S_mo_462857
import Mathlib

open OMA.S_mo_462857

theorem OMA.solution : type_of% @OMA.S_mo_462857.main := by
  intro n Ω _ _ alpha weights labels h
  classical
  obtain ⟨-, -, -, hnew⟩ := h
  unfold expectedArrivalTimeSum arrivalTimeSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← hnew i, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  split_ifs <;> ring
