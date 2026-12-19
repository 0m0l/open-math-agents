-- Upstream: statements/mo-279253.lean (declaration OMA.S_mo_279253.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_279253
import Mathlib

open OMA.S_mo_279253

theorem OMA.solution : type_of% @OMA.S_mo_279253.main := by
  intro k R G _ _ _ _ _ _ _ hc
  let ρ : R → R := fun x => (Fintype.card G : k)⁻¹ • ∑ g : G, g • x
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · intro x g
    show g • ((Fintype.card G : k)⁻¹ • ∑ h : G, h • x) = (Fintype.card G : k)⁻¹ • ∑ h : G, h • x
    rw [smul_comm g, Finset.smul_sum]
    congr 1
    simp_rw [smul_smul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => rfl)
  · intro a ha
    show (Fintype.card G : k)⁻¹ • ∑ g : G, g • a = a
    simp_rw [ha]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hc]
  · intro x y
    show (Fintype.card G : k)⁻¹ • ∑ g : G, g • (x + y) = (Fintype.card G : k)⁻¹ • ∑ g : G, g • x + (Fintype.card G : k)⁻¹ • ∑ g : G, g • y
    simp [smul_add, Finset.sum_add_distrib]
  · intro a x ha
    show (Fintype.card G : k)⁻¹ • ∑ g : G, g • (a * x) = a * ((Fintype.card G : k)⁻¹ • ∑ g : G, g • x)
    simp_rw [smul_mul', ha]
    rw [mul_smul_comm, Finset.mul_sum]
