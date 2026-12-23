import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Step proof for Erdos242.erdos_242.variants.schinzel_generalization.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2
-- Credit: @kingsznhone

theorem OMA.solution :
    OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro k hk
  refine ⟨84 * (k + 1), 2 * (k + 1) * (59 * k + 17),
    84 * (420 * k + 121) * (59 * k + 17), by omega, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith [sq_nonneg (k : ℤ)]
  · push_cast
    field_simp
    ring
