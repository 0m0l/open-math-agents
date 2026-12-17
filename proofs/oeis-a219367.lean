import OMAStatements.S_oeis_a219367
import Mathlib

open OMA.S_oeis_a219367

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a219367.main) := by
  intro h; have a:=h.1 10; simp[lag,numerator]at a; linarith[a,h.2 0]
