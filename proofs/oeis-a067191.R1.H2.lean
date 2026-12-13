import OMAReductions.R_oeis_a067191_R1
import Mathlib

/-!
Step oeis-a067191.R1.H2: hypothesis H2 of reduction oeis-a067191.R1.

Each of the sixteen listed numbers 48, 54, 64, 70, 74, 76, 82, 86, 94, 104, 124, 136, 148, 158, 164
and 188 has exactly five Goldbach representations. The parent reduction already proves this
finite check as its lemma `h2_true` (one `decide` per listed number), so the step is that lemma.
-/

theorem OMA.solution : OMA.R_oeis_a067191_R1.H2 := OMA.R_oeis_a067191_R1.h2_true
