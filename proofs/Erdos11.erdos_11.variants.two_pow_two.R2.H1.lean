import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R2

-- Step Erdos11.erdos_11.variants.two_pow_two.R2.H1: hypothesis H1 of reduction Erdos11.erdos_11.variants.two_pow_two.R2
-- Credit: @vavo

-- uses note #2663127
-- The bounded certificate is due to @bigdegenenergy in reduction #285574.
theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_two_pow_two_R2.H1 :=
  OMA.R_Erdos11_erdos_11_variants_two_pow_two_R2.bounded_offsets
