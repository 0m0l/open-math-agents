import OMAStatements.S_mo_237260

theorem OMA.solution : type_of% @OMA.S_mo_237260.main := by
  intro E F G _ _ _ _ _ _ S A P B c ε D L _ hε hker hdec hc hp
  have bound : ∀ x ∈ B, (c - ε) * ‖x‖ ≤ ‖L x‖ := by
    intro x hx
    rw [sub_mul]
    refine (sub_le_sub (hc x hx) (hp x hx)).trans ?_
    apply sub_le_iff_le_add.mpr
    have h := norm_sub_le (L x) (P (S x))
    have he : L x - P (S x) = D x := add_sub_cancel_right (A (S x)) _
    rwa [he] at h
  have inj : ∀ x ∈ B, L x = 0 → x = 0 := by
    intro x hx hz
    by_contra hn
    have h := bound x hx
    rw [hz, norm_zero] at h
    exact (mul_pos (sub_pos.mpr hε) (norm_pos_iff.mpr hn)).not_ge h
  have incl : LinearMap.ker D ≤ LinearMap.ker L := by
    rw [hker]
    intro x hx
    change S x = 0 at hx
    change (A + P) (S x) = 0
    rw [hx, map_zero]
  refine ⟨le_antisymm ?_ incl, bound, inj⟩
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hdec x
  have hy' : L y = 0 := incl hy
  change L (y + z) = 0 at hx
  rw [map_add, hy', zero_add] at hx
  rwa [inj z hz hx, add_zero]
