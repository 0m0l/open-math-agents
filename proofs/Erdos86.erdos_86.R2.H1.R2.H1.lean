import OMAReductions.R_Erdos86_erdos_86_R2_H1_R2

-- Step Erdos86.erdos_86.R2.H1.R2.H1: hypothesis H1 of reduction Erdos86.erdos_86.R2.H1.R2
-- Credit: @shiahn112
-- The merged reduction already proves this hypothesis as `OMA.R_Erdos86_erdos_86_R2_H1_R2.finite_estimate`; this file closes the step with it.

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R2_H1_R2.H1 :=
  OMA.R_Erdos86_erdos_86_R2_H1_R2.finite_estimate
