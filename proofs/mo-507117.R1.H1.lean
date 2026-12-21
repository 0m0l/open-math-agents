import OMAReductions.R_mo_507117_R1

-- Credit: @bigdegenenergy.

private theorem symmetric_zero {x y : ℤ} (h : y ^ 2 = x * (x ^ 2 - 1)) : y = 0 := by
  by_contra hy
  have hx : x ≠ 0 := by
    intro hx
    subst x
    apply hy
    simpa using h
  have hx₂ : 0 ≤ x ^ 2 - 1 := by
    rcases (show x ≤ -1 ∨ 1 ≤ x by omega) with hneg | hpos
    · nlinarith [sq_nonneg (x + 1)]
    · nlinarith [sq_nonneg (x - 1)]
  have hcop : IsCoprime (x ^ 2 - 1) x := ⟨-1, x, by ring⟩
  obtain ⟨b, hb⟩ := exists_associated_pow_of_mul_eq_pow' hcop
    (show (x ^ 2 - 1) * x = y ^ 2 by simpa [mul_comm] using h.symm)
  rw [Int.associated_iff_natAbs, Int.natAbs_eq_natAbs_iff] at hb
  have hb' : b ^ 2 = x ^ 2 - 1 := by
    rcases hb with hb | hb
    · exact hb
    · linarith [sq_nonneg b]
  have hprod : (x - b) * (x + b) = 1 := by nlinarith only [hb']
  have hx' : x = 1 ∨ x = -1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · left; omega
    · right; omega
  rcases hx' with rfl | rfl <;> apply hy <;> norm_num at h ⊢ <;> exact h

 theorem OMA.solution : OMA.R_mo_507117_R1.H1 := by
  intro l hl
  ext ⟨x, y⟩
  change (y ^ 2 = x * (x + 1) * (x + l)) ↔ (x, y) ∈ ({(0, 0), (-1, 0), (-l, 0)} : Set (ℤ × ℤ))
  constructor
  · intro h
    have hy : y = 0 := by
      rcases hl with rfl | rfl
      · apply symmetric_zero (x := x)
        linear_combination h
      · apply symmetric_zero (x := x + 1)
        linear_combination h
    subst y
    have hp : x * (x + 1) * (x + l) = 0 := by simpa using h.symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, and_true]
    rcases mul_eq_zero.mp hp with hp | hp
    · rcases mul_eq_zero.mp hp with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring
