import OMAStatements.S_mo_331354

-- Problem: The abc conjecture modulo variety
-- Upstream: formal-conjectures statements/mo-331354.lean:0 (declaration OMA.S_mo_331354.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Both directions are elementary: the realized high quality triples form a subset of all
-- high quality triples, and with A = X0, B = X1, C = X0 + X1, F = 0 in two variables every
-- high quality triple is realized (x = (u0, u1), d = 1).

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_331354.main :=
  ⟨fun h _ _ _ _ _ _ _ ε hε => (h ε hε).subset fun _ hu => hu.1,
   fun h ε hε => (h 2 (X 0) (X 1) (X 0 + X 1) 0 (by simp) (by simp [Set.infinite_univ]) ε hε).subset
     fun u hu => ⟨hu, ![u 0, u 1], 1, by simp [← hu.2.2.1]⟩⟩
