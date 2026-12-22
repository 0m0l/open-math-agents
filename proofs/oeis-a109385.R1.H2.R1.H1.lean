import OMAReductions.R_oeis_a109385_R1_H2_R1
import Mathlib

open OMA.S_oeis_a109385

theorem OMA.solution : OMA.R_oeis_a109385_R1_H2_R1.H1 := by
  have hall : ∀ f ∈ functionsOn 2,
      primeCount f ≤ ((functionsOn 2).filter (fun g => symmetric g = true)).sup primeCount := by
    decide +kernel
  intro f
  exact hall f (OMA.R_oeis_a109385_R1.in_functions f)
