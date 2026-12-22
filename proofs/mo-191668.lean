import OMAStatements.S_mo_191668

open OMA.S_mo_191668

theorem OMA.solution : type_of% @OMA.S_mo_191668.main := by
  intro G _ _ hl hr hnc
  refine ⟨?_, ?_⟩
  · refine Isometry.of_dist_eq ?_
    intro g h
    have h1 : dist g⁻¹ h⁻¹ = dist (g * g⁻¹) (g * h⁻¹) := (hl g g⁻¹ h⁻¹).symm
    have h2 : dist (g * g⁻¹ * h) (g * h⁻¹ * h) = dist (g * g⁻¹) (g * h⁻¹) := hr _ _ h
    rw [h1, ← h2]
    simp [dist_comm]
  · rintro ⟨a, b, hab⟩
    obtain ⟨x, y, hxy⟩ := hnc
    have h1 := hab 1
    simp only [inv_one, mul_one] at h1
    have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right h1.symm
    subst hb
    have key : ∀ u v : G, (u * v)⁻¹ = u⁻¹ * v⁻¹ := by
      intro u v
      rw [hab (u * v), hab u, hab v]
      simp [mul_assoc]
    apply hxy
    have := key y⁻¹ x⁻¹
    simp only [mul_inv_rev, inv_inv] at this
    exact this
