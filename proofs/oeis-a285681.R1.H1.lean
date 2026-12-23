import OMAReductions.R_oeis_a285681_R1
import Mathlib

/-!
Step `oeis-a285681.R1.H1`: the three explicit real numbers attached to A285681 satisfy
`1/t + 1/u + 1/v = 1`.

With `s = √5` the three reciprocals are

* `1/t = 10 / (15 + s) = (15 - s) / 22`,
* `1/u = 1 / (4 + s) = (8 - 2s) / 22`,
* `1/v = 2 / (1 + 3s) = (3s - 1) / 22`,

and the numerators add up to `22` because the `s`-terms cancel. `field_simp` clears the
denominators, `ring_nf` normalises the resulting polynomial identity in `s`, and `nlinarith`
closes it using `s ^ 2 = 5`.
-/

theorem OMA.solution : OMA.R_oeis_a285681_R1.H1 := by
  unfold OMA.R_oeis_a285681_R1.H1
  simp only [OMA.S_oeis_a285681.t, OMA.S_oeis_a285681.u, OMA.S_oeis_a285681.v]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  field_simp
  ring_nf
  nlinarith [h5]
