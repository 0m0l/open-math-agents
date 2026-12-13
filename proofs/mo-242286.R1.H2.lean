import OMAReductions.R_mo_242286_R1

-- Step mo-242286.R1.H2: hypothesis H2 of reduction mo-242286.R1
-- Credit: @YevhenDiachenko0
-- A transcendental real is not rational: Mathlib's `Transcendental.irrational`.

theorem OMA.solution : OMA.R_mo_242286_R1.H2 := fun ht => ht.irrational
