import OMAStatements.S_mo_326918

open OMA.S_mo_326918

theorem OMA.solution : type_of% @OMA.S_mo_326918.main := by
  intro R _ G _ _ Δ _ hunit e he x
  change augmentation R G (e * x) = 0
  have h1 : augmentation R G (e * ∑ δ : Δ, MonoidAlgebra.single (δ : G) (1 : R)) = 0 := by
    rw [he, map_zero]
  have hsum :
      augmentation R G (∑ δ : Δ, MonoidAlgebra.single (δ : G) (1 : R)) = (Fintype.card Δ : R) := by
    simp [augmentation, map_sum, MonoidAlgebra.lift_single]
  rw [map_mul, hsum] at h1
  obtain ⟨u, hu⟩ := hunit
  rw [← hu] at h1
  have he0 : augmentation R G e = 0 := by
    have h2 := congrArg (fun r : R => r * (↑u⁻¹ : R)) h1
    simpa [mul_assoc] using h2
  rw [map_mul, he0, zero_mul]
