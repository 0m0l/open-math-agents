import OMAReductions.R_Green41_green_41_variants_polynomial_bound_R2

-- Proof of OMA.R_Green41_green_41_variants_polynomial_bound_R2.H1.
-- Uses the theorem `disk_cover` proved by @bigdegenenergy in reductions/Green41.green_41.variants.polynomial_bound.R2.lean (PR #302117);
-- this file only exports it.

theorem OMA.solution : OMA.R_Green41_green_41_variants_polynomial_bound_R2.H1 := OMA.R_Green41_green_41_variants_polynomial_bound_R2.disk_cover
