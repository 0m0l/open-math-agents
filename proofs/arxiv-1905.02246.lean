import OMAStatements.S_arxiv_1905_02246

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02246.main := by
  intro D L _ _ ι hcent σ ⟨x₀, hx₀⟩ hσ
  have hmem_ne : ∀ x : L, σ x ≠ x → ι x ∈ Subring.center D := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx (map_zero σ)
    have hzx : ι (x⁻¹ * σ x) ∈ Subring.center D := hσ x hx0
    by_cases hx1 : x + 1 = 0
    · have : x = -1 := eq_neg_of_add_eq_zero_left hx1
      rw [this, map_neg, map_one]
      exact Subring.neg_mem _ (Subring.one_mem _)
    · have hzx1 : ι ((x + 1)⁻¹ * σ (x + 1)) ∈ Subring.center D := hσ (x + 1) hx1
      set z₁ : L := x⁻¹ * σ x
      set z₂ : L := (x + 1)⁻¹ * σ (x + 1)
      have hz1 : σ x = x * z₁ := by
        simp only [z₁, mul_inv_cancel_left₀ hx0]
      have hz2 : σ x + 1 = (x + 1) * z₂ := by
        have : σ (x + 1) = (x + 1) * z₂ := by
          simp only [z₂, mul_inv_cancel_left₀ hx1]
        rwa [map_add, map_one] at this
      have heq : x * (z₁ - z₂) = z₂ - 1 := by
        linear_combination hz2 - hz1
      have hdiff : z₁ - z₂ ≠ 0 := by
        intro hd
        have hz21 : z₂ = 1 := sub_eq_zero.mp (by rw [← heq, hd, mul_zero])
        have hz11 : z₁ = 1 := by rw [sub_eq_zero.mp hd, hz21]
        exact hx (by rw [hz1, hz11, mul_one])
      have hx_expr : x = (z₂ - 1) * (z₁ - z₂)⁻¹ := by
        rw [← heq, mul_inv_cancel_right₀ hdiff]
      rw [hx_expr, map_mul, map_sub, map_one, map_inv₀]
      have h1 : ι z₂ - 1 ∈ Subring.center D := Subring.sub_mem _ hzx1 (Subring.one_mem _)
      have h2 : ι (z₁ - z₂) ∈ Subring.center D := by
        rw [map_sub]
        exact Subring.sub_mem _ hzx hzx1
      have h3 : (ι (z₁ - z₂))⁻¹ ∈ Subring.center D := by
        rw [Subring.mem_center_iff] at h2 ⊢
        intro d
        have hne : ι (z₁ - z₂) ≠ 0 := (map_ne_zero ι).mpr hdiff
        calc d * (ι (z₁ - z₂))⁻¹
            = (ι (z₁ - z₂))⁻¹ * (ι (z₁ - z₂) * d) * (ι (z₁ - z₂))⁻¹ := by
                rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
          _ = (ι (z₁ - z₂))⁻¹ * (d * ι (z₁ - z₂)) * (ι (z₁ - z₂))⁻¹ := by rw [h2 d]
          _ = (ι (z₁ - z₂))⁻¹ * d := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      exact Subring.mul_mem _ h1 h3
  have hall : ∀ y : L, ι y ∈ Subring.center D := by
    intro y
    by_cases hy : σ y = y
    · have hxy : σ (x₀ + y) ≠ x₀ + y := by
        rw [map_add, hy]
        intro h
        exact hx₀ (add_right_cancel h)
      have h1 := hmem_ne (x₀ + y) hxy
      have h2 := hmem_ne x₀ hx₀
      have : ι y = ι (x₀ + y) - ι x₀ := by rw [map_add]; abel
      rw [this]
      exact Subring.sub_mem _ h1 h2
    · exact hmem_ne y hy
  have hsurj : ∀ d : D, d ∈ Set.range ι := fun d =>
    hcent d fun x => Subring.mem_center_iff.mp (hall x) d
  intro a b
  obtain ⟨x, rfl⟩ := hsurj a
  obtain ⟨y, rfl⟩ := hsurj b
  rw [← map_mul, ← map_mul, mul_comm]
