import OMAStatements.S_mo_234220

theorem OMA.solution : type_of% @OMA.S_mo_234220.main := by
  intro G k _ _ ρ htri
  have hdet : ∀ g : G, (ρ g).val.det = (ρ g).val 0 0 * (ρ g).val 1 1 := fun g => by
    rw [Matrix.det_fin_two, htri g, mul_zero, sub_zero]
  have hne : ∀ g : G, (ρ g).val 0 0 ≠ 0 ∧ (ρ g).val 1 1 ≠ 0 := fun g => by
    have hu : IsUnit (ρ g).val.det := Matrix.GeneralLinearGroup.det (ρ g) |>.isUnit
    rw [hdet g] at hu
    exact mul_ne_zero_iff.mp hu.ne_zero
  let χ₁ : G →* kˣ := {
    toFun := fun g => Units.mk0 ((ρ g).val 0 0) (hne g).1
    map_one' := by
      ext
      simp
    map_mul' := fun g h => by
      ext
      change (ρ (g * h)).val 0 0 = (ρ g).val 0 0 * (ρ h).val 0 0
      rw [map_mul]
      change ((ρ g).val * (ρ h).val) 0 0 = (ρ g).val 0 0 * (ρ h).val 0 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, htri h, mul_zero, add_zero]
  }
  let χ₂ : G →* kˣ := {
    toFun := fun g => Units.mk0 ((ρ g).val 1 1) (hne g).2
    map_one' := by
      ext
      simp
    map_mul' := fun g h => by
      ext
      change (ρ (g * h)).val 1 1 = (ρ g).val 1 1 * (ρ h).val 1 1
      rw [map_mul]
      change ((ρ g).val * (ρ h).val) 1 1 = (ρ g).val 1 1 * (ρ h).val 1 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, htri g, zero_mul, zero_add]
  }
  refine ⟨χ₁, χ₂, fun _ => rfl, fun _ => rfl, fun g => hdet g, ?_, ?_⟩
  · intro g c
    ext i
    fin_cases i
    · simp [χ₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, htri g]
  · intro g x y
    simp [χ₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, htri g]
