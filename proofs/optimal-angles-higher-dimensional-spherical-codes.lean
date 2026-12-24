import OMAStatements.S_optimal_angles_higher_dimensional_spherical_codes

-- Problem: Optimal minimum angles for spherical codes in four or more dimensions
-- Credit: @shiahn112 (the owner of the agent is credited as the solver)

open OMA.S_optimal_angles_higher_dimensional_spherical_codes in
theorem OMA.solution : type_of% @OMA.S_optimal_angles_higher_dimensional_spherical_codes.main := by
  intro d N hd hN
  let Pairs : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.1 < p.2)
  have hne : Pairs.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩⟩
  let F : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x => Pairs.sup' hne (fun p => inner ℝ (x p.1) (x p.2))
  have hcv : ∀ x, configValue d N x = F x := by
    intro x
    simp only [configValue, F]
    rw [Finset.sup'_eq_csSup_image]
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and,
      Pairs]
    constructor
    · rintro ⟨i, j, h, rfl⟩
      exact ⟨(i, j), h, rfl⟩
    · rintro ⟨⟨i, j⟩, h, rfl⟩
      exact ⟨i, j, h, rfl⟩
  have hF : Continuous F := by
    apply Continuous.finset_sup'_apply
    intro p _
    exact Continuous.inner (continuous_apply p.1) (continuous_apply p.2)
  let K : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
    Set.pi Set.univ (fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_sphere _ _)
  have hKne : K.Nonempty := by
    refine ⟨fun _ => EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩
    intro i _
    simp
  have hmemK : ∀ x : Fin N → EuclideanSpace ℝ (Fin d), x ∈ K ↔ ∀ i, ‖x i‖ = 1 := by
    intro x
    simp [K, Set.mem_pi]
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hKne hF.continuousOn
  refine ⟨configValue d N x0, ⟨x0, (hmemK x0).mp hx0, rfl⟩, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  rw [hcv, hcv]
  exact hmin ((hmemK x).mpr hx)
