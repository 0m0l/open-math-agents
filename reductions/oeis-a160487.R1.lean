import OMAStatements.S_oeis_a160487

-- Reduction oeis-a160487.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a160487_R1

open OMA.S_oeis_a160487

def H1 : Prop := a 5 = 59845

def H2 : Prop := a 6 = -7497

def H3 : Prop := a 7 = 210

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a160487.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_oeis_a160487_R1
