import OMAReductions.R_oeis_a131280_R1_H2_R1

/-!
Proof of `oeis-a131280.R1.H2.R1.H1`: directly discharges hypothesis `H1` via `H1_holds`
proved in the parent reduction `reductions/oeis-a131280.R1.H2.R1.lean`.
-/

theorem OMA.solution : OMA.R_oeis_a131280_R1_H2_R1.H1 :=
  OMA.R_oeis_a131280_R1_H2_R1.H1_holds
