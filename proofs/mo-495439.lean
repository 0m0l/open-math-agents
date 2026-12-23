import OMAStatements.S_mo_495439

open Matrix

private theorem orthogonalProlongationZero (n : ℕ)
    (A : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hAso : ∀ u, A u ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ)
    (hAsymm : ∀ u v, (A u) *ᵥ v = (A v) *ᵥ u) : ∀ u, A u = 0 := by
  have skew : ∀ u v z : Fin n → ℝ, z ⬝ᵥ ((A u) *ᵥ v) = -(v ⬝ᵥ ((A u) *ᵥ z)) := by
    intro u v z
    have h := (LieAlgebra.Orthogonal.mem_so (Fin n) ℝ _).1 (hAso u)
    rw [dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec, neg_dotProduct, dotProduct_comm]
  have symm : ∀ u v z : Fin n → ℝ, z ⬝ᵥ ((A u) *ᵥ v) = z ⬝ᵥ ((A v) *ᵥ u) := by
    intro u v z
    rw [hAsymm]
  have vanishes : ∀ u v z : Fin n → ℝ, z ⬝ᵥ ((A u) *ᵥ v) = 0 := by
    intro u v z
    have h1 := skew u v z
    have h2 := symm u z v
    have h3 := skew z u v
    have h4 := symm z v u
    have h5 := skew v z u
    have h6 := symm v u z
    linarith
  intro u
  ext i j
  simpa using vanishes u (Pi.single j 1) (Pi.single i 1)

private theorem nonzeroSpencerClass (n : ℕ) (hn : 2 ≤ n) :
    ∃ R : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
      (∀ u v, R u v ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ) ∧
      (∀ u, R u u = 0) ∧
      (∀ u v w, (R u v) *ᵥ w + (R v w) *ᵥ u + (R w u) *ᵥ v = 0) ∧
      ¬ ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
        (∀ w u, T w u ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ) ∧
        (∀ w u v, (T w u) *ᵥ v = (T w v) *ᵥ u) ∧
        ∀ u v, R u v = T u v - T v u := by
  classical
  -- The constant curvature tensor has matrix u vᵀ − v uᵀ.
  let R : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.mk₂ ℝ (fun u v => vecMulVec u v - vecMulVec v u)
      (by
        intro a b c
        ext i j
        simp [vecMulVec_apply]
        ring)
      (by
        intro c a b
        ext i j
        simp [vecMulVec_apply]
        ring)
      (by
        intro a b c
        ext i j
        simp [vecMulVec_apply]
        ring)
      (by
        intro c a b
        ext i j
        simp [vecMulVec_apply]
        ring)
  have hR : ∀ u v, R u v = vecMulVec u v - vecMulVec v u := fun _ _ => rfl
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro u v
    rw [LieAlgebra.Orthogonal.mem_so, hR]
    ext i j
    simp [vecMulVec_apply]
    ring
  · intro u
    rw [hR, sub_self]
  · intro u v w
    ext i
    simp only [hR, Pi.add_apply, mulVec, dotProduct, Matrix.sub_apply, vecMulVec_apply, Pi.zero_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    ring
  · rintro ⟨T, hTso, hTsymm, hRT⟩
    have hT0 (w u : Fin n → ℝ) : T w u = 0 :=
      orthogonalProlongationZero n (T w) (hTso w) (hTsymm w) u
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h := hRT (Pi.single i0 1) (Pi.single i1 1)
    rw [hT0, hT0, sub_zero, hR] at h
    have h01 := congrFun (congrFun h i0) i1
    simp [vecMulVec_apply, i0, i1, Fin.ext_iff] at h01

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495439.main) := by
  intro h
  obtain ⟨R, hRso, hRalt, hRBianchi, hRnotBoundary⟩ := nonzeroSpencerClass 2 le_rfl
  exact hRnotBoundary (h 2 le_rfl R hRso hRalt hRBianchi)
