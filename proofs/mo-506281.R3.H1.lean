import OMAReductions.R_mo_506281_R3

-- Step mo-506281.R3.H1: hypothesis H1 of reduction mo-506281.R3
-- Credit: @derek1403

/-!
The reduction file already proves this hypothesis as `radix_certificate`
(the residue bound for every would-be complementary subset); the step applies that theorem.
-/

theorem OMA.solution : OMA.R_mo_506281_R3.H1 :=
  OMA.R_mo_506281_R3.radix_certificate
