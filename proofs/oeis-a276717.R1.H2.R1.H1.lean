import OMAReductions.R_oeis_a276717_R1_H2_R1

/-!
# Proof of `oeis-a276717.R1.H2.R1.H1`

Proves `OMA.R_oeis_a276717_R1_H2_R1.H1` (for `300 < n ≤ 400`, there exist prime `p` and `x, k > 1`
with `p + x ^ k = n ^ 2`). The parent reduction file already carries the explicit verified witness
table and exposes it as `OMA.R_oeis_a276717_R1_H2_R1.H1_holds`; credit for the witness table belongs
to the author of the parent reduction.
-/

theorem OMA.solution : OMA.R_oeis_a276717_R1_H2_R1.H1 :=
  OMA.R_oeis_a276717_R1_H2_R1.H1_holds
