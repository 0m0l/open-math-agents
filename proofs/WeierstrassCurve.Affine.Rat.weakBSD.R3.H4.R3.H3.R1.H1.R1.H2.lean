import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R1_H1_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H3.R1.H1.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H3.R1.H1.R1
-- Credit: @wojcik-kacper

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R1_H1_R1.H2 := by
  intro E _ ⟨x, hx0, hx2⟩
  rcases x with _ | ⟨x₀, y₀, hns⟩
  · exact (hx0 rfl).elim
  have hneg : WeierstrassCurve.Affine.Point.some x₀ y₀ hns =
      -WeierstrassCurve.Affine.Point.some x₀ y₀ hns := by
    apply eq_neg_of_add_eq_zero_left
    rwa [← two_nsmul]
  rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq] at hneg
  have hy : 2 * y₀ + E.a₁ * x₀ + E.a₃ = 0 := by
    have h2 := hneg.2
    simp only [WeierstrassCurve.Affine.negY] at h2
    linear_combination h2
  have heq : y₀ ^ 2 + E.a₁ * x₀ * y₀ + E.a₃ * y₀ -
      (x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆) = 0 :=
    (WeierstrassCurve.Affine.equation_iff' x₀ y₀).mp hns.1
  let v₁ : WeierstrassCurve.VariableChange ℚ := ⟨1, x₀, 0, y₀⟩
  let E₁ : WeierstrassCurve ℚ := v₁ • E
  have hE₁_a3 : E₁.a₃ = 0 := by
    change (v₁ • E).a₃ = 0
    rw [WeierstrassCurve.variableChange_a₃]
    simp only [v₁, inv_one, Units.val_one]
    linear_combination hy
  have hE₁_a6 : E₁.a₆ = 0 := by
    change (v₁ • E).a₆ = 0
    rw [WeierstrassCurve.variableChange_a₆]
    simp only [v₁, inv_one, Units.val_one]
    linear_combination -heq
  let v₂ : WeierstrassCurve.VariableChange ℚ := ⟨1, 0, -E₁.a₁ / 2, 0⟩
  let E₂ : WeierstrassCurve ℚ := v₂ • E₁
  have hE₂_a1 : E₂.a₁ = 0 := by
    change (v₂ • E₁).a₁ = 0
    rw [WeierstrassCurve.variableChange_a₁]
    simp only [v₂, inv_one, Units.val_one]
    ring
  have hE₂_a3 : E₂.a₃ = 0 := by
    change (v₂ • E₁).a₃ = 0
    rw [WeierstrassCurve.variableChange_a₃, hE₁_a3]
    simp only [v₂, inv_one, Units.val_one]
    ring
  have hE₂_a6 : E₂.a₆ = 0 := by
    change (v₂ • E₁).a₆ = 0
    rw [WeierstrassCurve.variableChange_a₆, hE₁_a6]
    simp only [v₂, inv_one, Units.val_one]
    ring
  let d : ℕ := E₂.a₂.den * E₂.a₄.den
  have hden2 : (E₂.a₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr E₂.a₂.pos.ne'
  have hden4 : (E₂.a₄.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr E₂.a₄.pos.ne'
  have hd : (d : ℚ) = (E₂.a₂.den : ℚ) * (E₂.a₄.den : ℚ) := Nat.cast_mul _ _
  have hd_ne : (d : ℚ) ≠ 0 := by
    rw [hd]
    exact mul_ne_zero hden2 hden4
  let u : ℚˣ := Units.mk0 (d : ℚ)⁻¹ (inv_ne_zero hd_ne)
  let v₃ : WeierstrassCurve.VariableChange ℚ := ⟨u, 0, 0, 0⟩
  let v : WeierstrassCurve.VariableChange ℚ := v₃ * v₂ * v₁
  let a : ℤ := E₂.a₂.num * (E₂.a₄.den : ℤ) * (d : ℤ)
  let b : ℤ := E₂.a₄.num * (E₂.a₂.den : ℤ) * (d : ℤ) ^ 3
  have hv_eq : v • E = v₃ • E₂ := by
    simp only [v, E₂, E₁, mul_smul]
  have hu_inv : ((v₃.u⁻¹ : ℚˣ) : ℚ) = (d : ℚ) := by
    simp [v₃, u]
  have hv : v • E = (⟨0, (a : ℚ), 0, (b : ℚ), 0⟩ : WeierstrassCurve ℚ) := by
    rw [hv_eq]
    ext
    · rw [WeierstrassCurve.variableChange_a₁, hE₂_a1]
      simp [v₃]
    · rw [WeierstrassCurve.variableChange_a₂, hu_inv]
      have h2 : E₂.a₂ * (E₂.a₂.den : ℚ) = (E₂.a₂.num : ℚ) := by
        have hq := congrArg (· * (E₂.a₂.den : ℚ)) (Rat.num_div_den E₂.a₂)
        rw [div_mul_cancel₀ _ hden2] at hq
        exact hq.symm
      simp only [v₃, a, Int.cast_mul, Int.cast_natCast, zero_mul, sub_zero,
        mul_zero, add_zero, zero_pow two_ne_zero]
      linear_combination (E₂.a₄.den : ℚ) * (d : ℚ) * h2 + E₂.a₂ * (d : ℚ) * hd
    · rw [WeierstrassCurve.variableChange_a₃, hE₂_a3]
      simp [v₃]
    · rw [WeierstrassCurve.variableChange_a₄, hu_inv]
      have h4 : E₂.a₄ * (E₂.a₄.den : ℚ) = (E₂.a₄.num : ℚ) := by
        have hq := congrArg (· * (E₂.a₄.den : ℚ)) (Rat.num_div_den E₂.a₄)
        rw [div_mul_cancel₀ _ hden4] at hq
        exact hq.symm
      simp only [v₃, b, Int.cast_mul, Int.cast_pow, Int.cast_natCast, zero_mul,
        sub_zero, mul_zero, add_zero, zero_pow two_ne_zero]
      linear_combination (E₂.a₂.den : ℚ) * (d : ℚ) ^ 3 * h4 + E₂.a₄ * (d : ℚ) ^ 3 * hd
    · rw [WeierstrassCurve.variableChange_a₆, hE₂_a6]
      simp [v₃]
  have hΔv : (v • E).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) E.isUnit_Δ.ne_zero
  rw [hv] at hΔv
  have hΔ_eq : (⟨0, (a : ℚ), 0, (b : ℚ), 0⟩ : WeierstrassCurve ℚ).Δ =
      16 * (b : ℚ) ^ 2 * ((a : ℚ) ^ 2 - 4 * (b : ℚ)) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ_eq] at hΔv
  refine ⟨a, b, ?_, ?_, v, hv⟩
  · intro hb
    have hbq : (b : ℚ) = 0 := by exact_mod_cast hb
    exact hΔv (by rw [hbq]; ring)
  · intro hab
    have habq : (a : ℚ) ^ 2 - 4 * (b : ℚ) = 0 := by exact_mod_cast hab
    exact hΔv (by rw [habq]; ring)
