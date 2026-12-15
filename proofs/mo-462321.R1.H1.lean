import OMAReductions.R_mo_462321_R1

-- Step mo-462321.R1.H1: an orbit of naturals with no repeated value is injective, hence tends to infinity.
-- Credit: @umutakova7

open Filter Asymptotics

theorem OMA.solution : OMA.R_mo_462321_R1.H1 := by
  intro h
  apply Function.Injective.nat_tendsto_atTop
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h i j hlt hij
  · exact h j i hlt hij.symm
