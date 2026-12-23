import OMAReductions.R_mo_462321_R1

-- Step mo-462321.R1.H1: an orbit of naturals with no repeated value is injective, hence tends to infinity.
-- Credit: @umutakova7

theorem OMA.solution : OMA.R_mo_462321_R1.H1 :=
  fun h => (Function.Injective.of_lt_imp_ne h).nat_tendsto_atTop
