import OMAStatements.S_mo_195887

-- Problem mo-195887: yes, the discrete 4-Laplacian differs from the discrete bi-Laplacian.
-- Upstream: statements/mo-195887.lean (declaration OMA.S_mo_195887.main)
-- Credit: @uchiha-asha
--
-- Take u = indicator of 0 and evaluate at 0: the 4-Laplacian gives (-1)^3 + (-1)^3 = -2,
-- while the Laplacian of u is -2 at 0 and 1 at the two neighbours, so the bi-Laplacian gives
-- (1 + 2) + (1 + 2) = 6.


theorem OMA.solution : type_of% @OMA.S_mo_195887.main := fun h => by
  have := congrFun (congrFun h (Pi.single 0 1)) 0
  norm_num [S_mo_195887.lap] at this
