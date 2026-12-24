import OMAStatements.S_mo_107997

-- Problem: What is projective duality from modern point of view?
-- Upstream: statements/mo-107997.lean (declaration OMA.S_mo_107997.main)
-- Credit: @TeranUpchurch

open OMA.S_mo_107997

theorem OMA.solution : type_of% @OMA.S_mo_107997.main := by
  intro K _ V _ _ _
  constructor
  · intro S hS
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq S
    omega
  · intro T hT
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq T
    omega
