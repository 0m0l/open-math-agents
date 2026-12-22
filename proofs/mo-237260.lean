import OMAStatements.S_mo_237260
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_237260.main := by
  intro E F G _ _ _ _ _ _ dA_star dA P B_A c ε
  dsimp only
  set DeltaA : E →ₗ[ℝ] G := dA.comp dA_star
  set LB : E →ₗ[ℝ] G := (dA + P).comp dA_star
  intro _hε hεc hker hdecomp hcoerc hpert
  have hLB_apply : ∀ β : E, LB β = DeltaA β + P (dA_star β) := by
    intro β
    simp [LB, DeltaA]
  have hcoerc_LB : ∀ β ∈ B_A, (c - ε) * ‖β‖ ≤ ‖LB β‖ := by
    intro β hβ
    have htri : ‖DeltaA β‖ ≤ ‖LB β‖ + ‖P (dA_star β)‖ := by
      have heq : DeltaA β = LB β + (-P (dA_star β)) := by
        rw [hLB_apply]; abel
      calc
        ‖DeltaA β‖ = ‖LB β + (-P (dA_star β))‖ := by rw [heq]
        _ ≤ ‖LB β‖ + ‖-P (dA_star β)‖ := norm_add_le _ _
        _ = ‖LB β‖ + ‖P (dA_star β)‖ := by rw [norm_neg]
    have h1 := hcoerc β hβ
    have h2 := hpert β hβ
    linarith
  have hinj_BA : ∀ β ∈ B_A, LB β = 0 → β = 0 := by
    intro β hβ h0
    have h1 := hcoerc_LB β hβ
    rw [h0, norm_zero] at h1
    have hnorm0 : ‖β‖ ≤ 0 := by nlinarith [norm_nonneg β]
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg β))
  refine ⟨?_, hcoerc_LB, hinj_BA⟩
  ext β
  simp only [LinearMap.mem_ker]
  constructor
  · intro hLB0
    rcases hdecomp β with ⟨β₀, hβ₀_ker, β₁, hβ₁_BA, rfl⟩
    have hstar0 : dA_star β₀ = 0 := by
      rw [hker, LinearMap.mem_ker] at hβ₀_ker
      exact hβ₀_ker
    have hLB_β₀ : LB β₀ = 0 := by
      simp [LB, hstar0]
    have hLB_β₁ : LB β₁ = 0 := by
      rw [map_add, hLB_β₀, zero_add] at hLB0
      exact hLB0
    have hβ₁0 : β₁ = 0 := hinj_BA β₁ hβ₁_BA hLB_β₁
    rw [hβ₁0, add_zero]
    exact hβ₀_ker
  · intro hΔ0
    have hstar0 : dA_star β = 0 := by
      have : β ∈ LinearMap.ker DeltaA := hΔ0
      rwa [hker, LinearMap.mem_ker] at this
    simp [LB, hstar0]
