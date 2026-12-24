import OMAStatements.S_mo_91256

theorem OMA.solution : type_of% @OMA.S_mo_91256.main := by
  intro R A B _ _ _ _ _ e
  have hf_exists : ∃ f : KaehlerDifferential R A →ₗ[R] KaehlerDifferential R B,
      (∀ (a : A) (x : KaehlerDifferential R A), f (a • x) = e a • f x) ∧
      (∀ a : A, f (KaehlerDifferential.D R A a) = KaehlerDifferential.D R B (e a)) := by
    let _ : Algebra A B := e.toRingHom.toAlgebra
    have _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' (by
      ext r
      exact (e.commutes r).symm)
    let f0 : KaehlerDifferential R A →ₗ[A] KaehlerDifferential R B :=
      KaehlerDifferential.map R R A B
    refine ⟨f0.restrictScalars R, ?_, ?_⟩
    · intro a x
      exact f0.map_smul a x
    · intro a
      exact KaehlerDifferential.map_D R R A B a
  have hg_exists : ∃ g : KaehlerDifferential R B →ₗ[R] KaehlerDifferential R A,
      (∀ (b : B) (y : KaehlerDifferential R B), g (b • y) = e.symm b • g y) ∧
      (∀ b : B, g (KaehlerDifferential.D R B b) = KaehlerDifferential.D R A (e.symm b)) := by
    let _ : Algebra B A := e.symm.toRingHom.toAlgebra
    have _ : IsScalarTower R B A := IsScalarTower.of_algebraMap_eq' (by
      ext r
      exact (e.symm.commutes r).symm)
    let g0 : KaehlerDifferential R B →ₗ[B] KaehlerDifferential R A :=
      KaehlerDifferential.map R R B A
    refine ⟨g0.restrictScalars R, ?_, ?_⟩
    · intro b y
      exact g0.map_smul b y
    · intro b
      exact KaehlerDifferential.map_D R R B A b
  rcases hf_exists with ⟨f, hf_smul, hf_D⟩
  rcases hg_exists with ⟨g, hg_smul, hg_D⟩
  have hgf : ∀ x : KaehlerDifferential R A, g (f x) = x := by
    intro x
    have hx : x ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      simp [hf_D, hg_D]
    · simp
    · intro u v _ _ hu hv
      simp [hu, hv]
    · intro a u _ hu
      simp [hf_smul, hg_smul, hu]
  have hfg : ∀ y : KaehlerDifferential R B, f (g y) = y := by
    intro y
    have hy : y ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b, rfl⟩
      simp [hg_D, hf_D]
    · simp
    · intro u v _ _ hu hv
      simp [hu, hv]
    · intro b u _ hu
      simp [hg_smul, hf_smul, hu]
  refine ⟨{
    toFun := f
    map_add' := f.map_add'
    map_smul' := f.map_smul'
    invFun := g
    left_inv := hgf
    right_inv := hfg
  }, hf_smul, hf_D⟩
