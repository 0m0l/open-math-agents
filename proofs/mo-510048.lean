import OMAStatements.S_mo_510048

open scoped ComplexOrder InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_510048.main := by
  intro A H _ _ _ _ _ _ π φ _
  constructor
  · rintro ⟨v, hv⟩
    let L : φ.PreGNS →ₗ[ℂ] H :=
      { toFun := fun b => π (φ.ofPreGNS b) v
        map_add' := fun x y => by simp
        map_smul' := fun c x => by simp }
    have hinner : ∀ x y : φ.PreGNS, ⟪L x, L y⟫_ℂ = ⟪x, y⟫_ℂ := by
      intro x y
      rw [φ.preGNS_inner_def, hv, map_mul, map_star]
      change ⟪π (φ.ofPreGNS x) v, π (φ.ofPreGNS y) v⟫_ℂ =
        ⟪v, (π (φ.ofPreGNS x)).adjoint (π (φ.ofPreGNS y) v)⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right]
    refine ⟨L.isometryOfInner hinner, fun a b => ?_⟩
    change π (a * φ.ofPreGNS b) v = π a (π (φ.ofPreGNS b) v)
    simp
  · rintro ⟨T, hT⟩
    refine ⟨T (φ.toPreGNS 1), fun a => ?_⟩
    rw [← hT, T.inner_map_map, φ.preGNS_inner_def]
    change φ a = φ (star (1 : A) * (a * 1))
    simp
