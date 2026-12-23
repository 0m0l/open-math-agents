import OMAStatements.S_mo_256326
import Mathlib

-- Problem: mo-256326
-- Upstream: https://mathoverflow.net/questions/256326
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_256326.main := by
  intro n _
  exact MvPolynomial.esymmAlgHom_fin_bijective ℂ n
