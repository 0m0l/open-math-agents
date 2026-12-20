import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1

/-!
# Split width-36 seeds 0 to 24 into 4 parts

Source: https://oeis.org/A325480
Parent reduction: reductions/oeis-a325480.R1.H3.R2.H3.R1.lean.

H1 of the parent asks that the width-36 owner seeds 0 to 24 pass the modular
sieve. The kernel check of these seeds (free prime order with class kills) costs about
490 model seconds in total. One file for all of them stays inside the time limit but
needs about 8.45 GB of memory (measured), since memory grows with the kernel work done in a file.
The seeds are split into 4 ranges of about 103 to 136 model seconds each, so each
range can be checked in a file of about 6.5 GB.
-/

namespace OMA.R_oeis_a325480_R1_H3_R2_H3_R1_H1_R1

open private A325480Modular.checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2

/-- Width-36 seeds 0 to 9. -/
def H1 : Prop := ∀ i < 10, A325480Modular.checkOwnerSeed 36 i = true

/-- Width-36 seeds 10 to 14. -/
def H2 : Prop := ∀ i < 15, 10 ≤ i → A325480Modular.checkOwnerSeed 36 i = true

/-- Width-36 seeds 15 to 19. -/
def H3 : Prop := ∀ i < 20, 15 ≤ i → A325480Modular.checkOwnerSeed 36 i = true

/-- Width-36 seeds 20 to 24. -/
def H4 : Prop := ∀ i < 25, 20 ≤ i → A325480Modular.checkOwnerSeed 36 i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H1 := by
  intro h1 h2 h3 h4 i hi
  by_cases a : i < 10
  · exact h1 i a
  · by_cases b : i < 15
    · exact h2 i b (by omega)
    · by_cases c : i < 20
      · exact h3 i c (by omega)
      · exact h4 i (by omega) (by omega)

end OMA.R_oeis_a325480_R1_H3_R2_H3_R1_H1_R1
