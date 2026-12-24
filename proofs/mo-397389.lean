import OMAStatements.S_mo_397389
import Mathlib

-- Problem: mo-397389
-- Upstream: https://mathoverflow.net/questions/397389
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_397389

theorem OMA.solution : type_of% @OMA.S_mo_397389.main := by
  intro m
  let s : (Fin (m + 1) → ℤ) →ₗ[ℤ] ℤ :=
    ∑ i, LinearMap.proj i
  have hs (i : Fin (m + 1)) : s (Pi.single i 1) = 1 := by
    simp [s, LinearMap.sum_apply, Pi.single_apply]
  refine ⟨⟨Submodule.Quotient.mk (Pi.single (0 : Fin (m + 1)) (1 : ℤ)), 0, ?_⟩⟩
  intro h
  obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  have hz : s (topDifferential m a) = 0 := by
    simp only [topDifferential, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      map_sub, hs, sub_self, smul_zero, Finset.sum_const_zero]
  rw [ha, hs] at hz
  exact one_ne_zero hz
