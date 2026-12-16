import OMAStatements.S_mo_249091
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Group

open OMA.S_mo_249091

theorem OMA.solution : type_of% @OMA.S_mo_249091.main := by
  constructor
  · intro G _ σ _
    have hiff : ∀ g₁ g₂ : G,
        g₁ * (σ g₁)⁻¹ = g₂ * (σ g₂)⁻¹ ↔
          (QuotientGroup.mk g₁ : G ⧸ fixedSubgroup σ) = QuotientGroup.mk g₂ := by
      intro g₁ g₂
      rw [QuotientGroup.eq]
      change g₁ * (σ g₁)⁻¹ = g₂ * (σ g₂)⁻¹ ↔ σ (g₁⁻¹ * g₂) = g₁⁻¹ * g₂
      constructor
      · intro h
        have h1 : g₂⁻¹ * g₁ = (σ g₂)⁻¹ * σ g₁ := by
          calc
            g₂⁻¹ * g₁ = g₂⁻¹ * (g₁ * (σ g₁)⁻¹) * σ g₁ := by group
            _ = g₂⁻¹ * (g₂ * (σ g₂)⁻¹) * σ g₁ := by rw [h]
            _ = (σ g₂)⁻¹ * σ g₁ := by group
        have h2 : (g₂⁻¹ * g₁)⁻¹ = ((σ g₂)⁻¹ * σ g₁)⁻¹ := congrArg Inv.inv h1
        simp only [mul_inv_rev, inv_inv, ← map_inv, ← map_mul] at h2
        exact h2.symm
      · intro h
        have h1 : (σ g₁)⁻¹ * σ g₂ = g₁⁻¹ * g₂ := by
          simpa only [map_mul, map_inv] using h
        calc
          g₁ * (σ g₁)⁻¹ = g₁ * ((σ g₁)⁻¹ * σ g₂) * (σ g₂)⁻¹ := by group
          _ = g₁ * (g₁⁻¹ * g₂) * (σ g₂)⁻¹ := by rw [h1]
          _ = g₂ * (σ g₂)⁻¹ := by group
    let ι : (G ⧸ fixedSubgroup σ) → G :=
      Quotient.lift (fun g => g * (σ g)⁻¹) (fun g₁ g₂ h => (hiff g₁ g₂).2 (Quotient.sound h))
    refine ⟨ι, fun _ => rfl, ?_, ?_⟩
    · intro x y hxy
      refine Quotient.inductionOn₂ x y (fun g₁ g₂ h => ?_) hxy
      exact (hiff g₁ g₂).1 h
    · intro h g
      change (h * g) * (σ (h * g))⁻¹ = h * (g * (σ g)⁻¹) * (σ h)⁻¹
      rw [map_mul, mul_inv_rev]
      group
  · intro G _ _ σ hleft hright h
    rw [isometry_iff_dist_eq]
    intro x y
    rw [hright (σ h)⁻¹, hleft h]
