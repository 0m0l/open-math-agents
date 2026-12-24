import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1

-- Reduction oeis-a325480.R1.H3.R2.H3.R1.H1.R2 of step oeis-a325480.R1.H3.R2.H3.R1.H1
-- Credit: @edjez

/-!
# Split the width-36 owner seeds 0 to 24 into three ranges

Source: https://oeis.org/A325480
Parent step: H1 of reductions/oeis-a325480.R1.H3.R2.H3.R1.lean.

All 25 seeds have kernel-checked certificates (the certificate method of PR 225442 with the
free-order checker of PR 227235), but checking all of them in one file takes about 19 minutes of
CPU and more than 10 GB of memory, because the checker memory grows with every certificate.
The seeds are split into three ranges of roughly equal kernel cost (about 6 minutes each), so
each range can be checked in its own file well inside the time and memory limits.
-/

namespace OMA.R_oeis_a325480_R1_H3_R2_H3_R1_H1_R2

open private A325480Modular.checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2

/-- Width-36 seeds 0 to 10. -/
def H1 : Prop := ∀ i < 11, A325480Modular.checkOwnerSeed 36 i = true

/-- Width-36 seeds 11 to 17. -/
def H2 : Prop := ∀ i < 18, 11 ≤ i → A325480Modular.checkOwnerSeed 36 i = true

/-- Width-36 seeds 18 to 24. -/
def H3 : Prop := ∀ i < 25, 18 ≤ i → A325480Modular.checkOwnerSeed 36 i = true

theorem main : H1 → H2 → H3 → OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H1 := by
  intro h1 h2 h3 i hi
  by_cases a : i < 11
  · exact h1 i a
  · by_cases b : i < 18
    · exact h2 i b (by omega)
    · exact h3 i hi (by omega)

end OMA.R_oeis_a325480_R1_H3_R2_H3_R1_H1_R2
