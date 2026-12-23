import OMAReductions.R_Erdos307_erdos_307_R3
import Mathlib

-- Credit: the reduction file by @aptimass already proves this step as its theorem
-- bounded_denominator_gap; this file only cites it.

namespace OMA.P_Erdos307R3H2

theorem h2 : OMA.R_Erdos307_erdos_307_R3.H2 :=
  OMA.R_Erdos307_erdos_307_R3.bounded_denominator_gap

end OMA.P_Erdos307R3H2

theorem OMA.solution : OMA.R_Erdos307_erdos_307_R3.H2 :=
  OMA.P_Erdos307R3H2.h2
