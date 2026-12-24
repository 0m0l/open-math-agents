import OMAReductions.R_Erdos354_erdos_354_parts_ii_R1

theorem OMA.solution : OMA.R_Erdos354_erdos_354_parts_ii_R1.H1 := fun ⟨γ, h1, h2, h⟩ => ⟨γ, ⟨h1, h2⟩, fun α hα β hβ hirr => by
  obtain ⟨K, hK⟩ := h α β hα hβ fun p q hq e => hirr ⟨p / q, by
    have : (q : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; linarith⟩
  refine Filter.eventually_atTop.2 ⟨K, fun k hk => ?_⟩
  obtain ⟨S, T, e⟩ := hK k.toNat (by omega)
  refine ⟨S.image (2 * ·) ∪ T.image (2 * · + 1), ?_⟩
  rw [Finset.sum_union (by simp [Finset.disjoint_left]; omega), Finset.sum_image fun _ _ _ _ h => by simpa using h, Finset.sum_image fun _ _ _ _ h => by simpa using h]
  simp only [Erdos354.FloorMultiples.interleave, Erdos354.FloorMultiples, Nat.mul_mod_right, Nat.mul_add_mod, Nat.one_mod, one_ne_zero, if_true, if_false, Nat.mul_div_cancel_left _ two_pos, show ∀ i, (2 * i + 1) / 2 = i by omega, ← Int.natCast_floor_eq_floor (by positivity : 0 ≤ γ ^ _ * α), ← Int.natCast_floor_eq_floor (by positivity : 0 ≤ γ ^ _ * β)]
  have := congrArg (Nat.cast : ℕ → ℤ) e
  push_cast at this
  omega⟩
