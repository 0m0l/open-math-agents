import OMAStatements.S_mo_495931

theorem OMA.solution : type_of% @OMA.S_mo_495931.main := by
  intro G _ _ _
  have hchar : ∀ (φ : G ≃* G), Continuous φ → Continuous φ.symm →
      φ '' connectedComponent (1 : G) = connectedComponent (1 : G) := by
    intro φ hφ hφ_inv
    apply Set.Subset.antisymm
    · have h1 := hφ.mapsTo_connectedComponent (1 : G)
      rw [map_one] at h1
      exact h1.image_subset
    · intro y hy
      have h1 := hφ_inv.mapsTo_connectedComponent (1 : G)
      rw [map_one] at h1
      exact ⟨φ.symm y, h1 hy, φ.apply_symm_apply y⟩
  have hnorm : (Subgroup.connectedComponentOfOne G).Normal := by
    refine ⟨fun x hx g => ?_⟩
    have hcont : Continuous (fun y : G => g * y * g⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have h1 := hcont.mapsTo_connectedComponent (1 : G)
    have h1' : g * (1 : G) * g⁻¹ = 1 := by simp
    rw [h1'] at h1
    exact h1 hx
  exact ⟨hnorm, isClosed_connectedComponent, hchar⟩
