import OMAStatements.S_mo_485601
import Mathlib

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_485601.main := by
  intro V _ _ _ d hdd δ L
  have hdd' : ∀ x, d (d x) = 0 := fun x => by
    have := congrArg (fun f : V →ₗ[ℝ] V => f x) hdd
    simpa using this
  have hδ : ∀ x, δ x = LinearMap.adjoint d x := fun x => rfl
  have hL : ∀ x, L x = d (δ x) + δ (d x) := fun x => rfl
  have a1 : ∀ x y, ⟪δ x, y⟫_ℝ = ⟪x, d y⟫_ℝ := fun x y => LinearMap.adjoint_inner_left d y x
  have a2 : ∀ x y, ⟪x, δ y⟫_ℝ = ⟪d x, y⟫_ℝ := fun x y => LinearMap.adjoint_inner_right d x y
  have kerL : ∀ h, L h = 0 → d h = 0 ∧ δ h = 0 := by
    intro h hh
    have e : ⟪L h, h⟫_ℝ = ⟪δ h, δ h⟫_ℝ + ⟪d h, d h⟫_ℝ := by
      rw [hL, inner_add_left, real_inner_comm (δ h) (δ h), a2, a1]
      try rw [real_inner_comm]
    rw [hh, inner_zero_left] at e
    have p1 := real_inner_self_nonneg (x := δ h)
    have p2 := real_inner_self_nonneg (x := d h)
    have z1 : ⟪δ h, δ h⟫_ℝ = 0 := by linarith
    have z2 : ⟪d h, d h⟫_ℝ = 0 := by linarith
    exact ⟨inner_self_eq_zero.1 z2, inner_self_eq_zero.1 z1⟩
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply]
    rw [hL, hL, map_add, hdd', hdd', map_zero, add_zero, zero_add]
  · intro z hz
    rw [hL, hz, map_zero, add_zero]
  · intro z hz
    obtain ⟨p, hp, h, hh, rfl⟩ :=
      Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.range d) z
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hp
    have hdh : d h = 0 := by
      rw [map_add, hdd', zero_add] at hz; exact hz
    have hδh : δ h = 0 := by
      rw [Submodule.mem_orthogonal] at hh
      have := hh (d (δ h)) (LinearMap.mem_range_self d (δ h))
      have h2 : ⟪δ h, δ h⟫_ℝ = 0 := by rw [a2]; exact this
      exact inner_self_eq_zero.1 h2
    refine ⟨h, ⟨by rw [hL, hdh, hδh, map_zero, map_zero, add_zero], y, add_comm _ _⟩, ?_⟩
    rintro h' ⟨hL', y', he⟩
    obtain ⟨-, hδ'⟩ := kerL h' hL'
    have hw : h' - h = d (y - y') := by
      rw [map_sub]
      have : d y + h = h' + d y' := he
      rw [sub_eq_sub_iff_add_eq_add]
      exact this.symm
    have hδw : δ (h' - h) = 0 := by rw [map_sub, hδ', hδh, sub_zero]
    have : ⟪h' - h, h' - h⟫_ℝ = 0 := by
      calc ⟪h' - h, h' - h⟫_ℝ = ⟪d (y - y'), h' - h⟫_ℝ := by rw [← hw]
        _ = ⟪y - y', δ (h' - h)⟫_ℝ := (a2 _ _).symm
        _ = 0 := by rw [hδw, inner_zero_right]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
