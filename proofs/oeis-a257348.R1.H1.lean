import OMAReductions.R_oeis_a257348_R1
import Mathlib

/-! The first eight iterates are `2, 3, 4, 7, 8, 15, 24, 60` for the trajectory of `2` and
`5, 6, 12, 28, 56, 120, 360, 1170` for the trajectory of `5`; each is computed by the kernel,
and the two lists are disjoint. -/

open OMA.S_oeis_a257348 in
theorem OMA.solution : OMA.R_oeis_a257348_R1.H1 := by
  intro i j hi hj
  have A : (sigma^[i]) 2 ∈ ({2, 3, 4, 7, 8, 15, 24, 60} : Finset ℕ) := by
    interval_cases i <;> decide +kernel
  have B : (sigma^[j]) 5 ∈ ({5, 6, 12, 28, 56, 120, 360, 1170} : Finset ℕ) := by
    interval_cases j <;> decide +kernel
  intro h
  rw [h] at A
  generalize (sigma^[j]) 5 = v at A B
  simp only [Finset.mem_insert, Finset.mem_singleton] at A B
  omega
