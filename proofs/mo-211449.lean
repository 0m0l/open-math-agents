import OMAStatements.S_mo_211449
/- References:
The mathlib Community, rank-nullity theorem, LinearMap.finrank_range_add_finrank_ker, https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.html
-/

-- Problem: mo-211449 (statement written in this run, statements/mo-211449.lean)
-- Credit: @julianibarz

theorem OMA.solution : type_of% @OMA.S_mo_211449.main := by
  classical
  intro F _ n C K _ _ _ _ _ _ dC dK _ _
  dsimp only
  constructor
  · intro f
    rw [LinearMap.mem_ker]
    constructor
    · intro h i
      exact sub_eq_zero.mp (congrFun h i)
    · intro h
      exact funext fun i => sub_eq_zero.mpr (h i)
  · have h := (OMA.S_mo_211449.chainMapConstraints dC dK).finrank_range_add_finrank_ker
    rw [Module.finrank_pi_fintype] at h
    simp only [Module.finrank_linearMap] at h
    omega
