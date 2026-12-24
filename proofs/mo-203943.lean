import OMAStatements.S_mo_203943

theorem OMA.solution : type_of% @OMA.S_mo_203943.main := by
  intro R _
  constructor
  · intro η hnat
    constructor
    · rw [Subring.mem_center_iff]
      intro r
      let ρ : R →ₗ[R] R :=
        { toFun := fun x => x * r
          map_add' := fun x y => add_mul x y r
          map_smul' := fun c x => by simp [smul_eq_mul, mul_assoc] }
      have h1 : η R (ρ 1) = ρ (η R 1) := hnat R R ρ 1
      have h2 : η R r = r * η R 1 := by
        simpa [smul_eq_mul] using (η R).map_smul r (1 : R)
      simpa [ρ, one_mul, h2] using h1
    · intro M _ _ m
      let f : R →ₗ[R] M :=
        { toFun := fun r => r • m
          map_add' := fun x y => add_smul x y m
          map_smul' := fun c x => by simp [smul_eq_mul, mul_smul] }
      have h1 : η M (f 1) = f (η R 1) := hnat R M f 1
      simpa [f, one_smul] using h1
  · intro z hz
    refine ⟨fun M _ _ =>
      { toFun := fun m => z • m
        map_add' := fun x y => smul_add z x y
        map_smul' := fun r x => by
          simp only [RingHom.id_apply]
          rw [smul_smul, smul_smul, Subring.mem_center_iff.mp hz r] }, ?_, ?_⟩
    · intro M N _ _ _ _ f m
      exact (f.map_smul z m).symm
    · simp [smul_eq_mul]
