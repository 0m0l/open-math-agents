import OMAReductions.R_oeis_a352233_R1

/-!
`632` has exactly ten representations `p + q` with primes `p ≤ q`, namely
`p ∈ {13, 19, 31, 61, 109, 193, 199, 211, 223, 283}`; checked by evaluation.
-/

theorem OMA.solution : OMA.R_oeis_a352233_R1.H1 := by
  unfold OMA.R_oeis_a352233_R1.H1
  show (OMA.S_oeis_a352233.goldbachReps 632).card = 10
  decide +kernel
