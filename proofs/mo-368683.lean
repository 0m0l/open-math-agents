import OMAStatements.S_mo_368683

/-!
Source: https://mathoverflow.net/questions/368683
Credit: @Kay0k1

Finite quotient case of the stable finite submodule construction for D_dif plus: every vector belongs to a finitely generated stable submodule for a finite linear action. No construction of a universal period ring or infinite semilinear descent.
-/

theorem OMA.solution : type_of% @OMA.S_mo_368683.main := by
  intro R M G _ _ _ _ _ ρ x
  let s := Set.range (fun g => ρ g x)
  refine ⟨Submodule.span R s, Submodule.fg_span (Set.finite_range _),
    Submodule.subset_span ⟨1, by simp⟩, ?_⟩
  intro g y hy
  suffices Submodule.span R s ≤ (Submodule.span R s).comap (ρ g) from this hy
  apply Submodule.span_le.mpr
  rintro _ ⟨h, rfl⟩
  change ρ g (ρ h x) ∈ Submodule.span R s
  exact Submodule.subset_span ⟨g*h, by simp only [map_mul]; rfl⟩
