import OMAStatements.S_mo_310887

theorem OMA.solution : type_of% @OMA.S_mo_310887.main := by
  intro E _ _ f p α β hα hαβ hmin hder hbounds
  have hβ : 0 < β := hα.trans_le hαβ
  -- adapted from `crit` in proofs/mo-306367.lean
  have hp0 : p 0 = 0 := by
    have hlocal : IsLocalMin f 0 := Filter.Eventually.of_forall hmin
    exact hlocal.hasFDerivAt_eq_zero (hder 0)
  have horigin (y : E) :
      α / 2 * ‖y‖ ^ 2 ≤ f y - f 0 ∧ f y - f 0 ≤ β / 2 * ‖y‖ ^ 2 := by
    obtain ⟨hl, hu⟩ := hbounds 0 y
    simp only [sub_zero, hp0, zero_apply, add_zero] at hl hu
    exact ⟨by linarith, by linarith⟩
  have hsub (y : E) (r : ℝ) : y - r • y = (1 - r) • y := by
    rw [sub_smul, one_smul]
  -- The tangent terms cancel in the weighted sum of the bounds at the two endpoints.
  have hchord (y : E) (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
      (1 - r) * (f y - f 0 + α / 2 * r * ‖y‖ ^ 2) ≤ f y - f (r • y) ∧
      f y - f (r • y) ≤ (1 - r) * (f y - f 0 + β / 2 * r * ‖y‖ ^ 2) := by
    obtain ⟨hl₀, hu₀⟩ := hbounds (r • y) 0
    obtain ⟨hl₁, hu₁⟩ := hbounds (r • y) y
    have hr' : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
    simp only [zero_sub, map_neg, norm_neg, hsub y r, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hr.1, abs_of_nonneg hr', map_smul, smul_eq_mul] at hl₀ hu₀ hl₁ hu₁
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left hl₀ hr', mul_le_mul_of_nonneg_left hl₁ hr.1]
    · nlinarith only [mul_le_mul_of_nonneg_left hu₀ hr', mul_le_mul_of_nonneg_left hu₁ hr.1]
  have hscaled (y : E) (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
      (1 - r) * (β + α * r) * (f y - f 0) ≤ β * (f y - f (r • y)) ∧
      α * (f y - f (r • y)) ≤ (1 - r) * (α + β * r) * (f y - f 0) := by
    have hr' : 0 ≤ (1 - r) * r := mul_nonneg (sub_nonneg.mpr hr.2) hr.1
    obtain ⟨hl, hu⟩ := hchord y r hr
    obtain ⟨hl₀, hu₀⟩ := horigin y
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left hl hβ.le,
        mul_le_mul_of_nonneg_left hu₀ (mul_nonneg hr' hα.le)]
    · nlinarith only [mul_le_mul_of_nonneg_left hu hα.le,
        mul_le_mul_of_nonneg_left hl₀ (mul_nonneg hr' hβ.le)]
  have hcompare (y z : E) (r s : ℝ) (hy : y ≠ 0)
      (hr : r ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1)
      (hinner : f (r • y) = f (s • z)) (houter : f y = f z) :
      1 - r ≤ (β / α) * (1 - s) := by
    have hF : 0 < f y - f 0 :=
      (mul_pos (by positivity) (pow_pos (norm_pos_iff.mpr hy) 2)).trans_le (horigin y).1
    have hleft := mul_le_mul_of_nonneg_left (hscaled y r hr).1 hα.le
    have hright := mul_le_mul_of_nonneg_left (hscaled z s hs).2 hβ.le
    rw [← houter, ← hinner] at hright
    have hpoly : (α * (1 - r)) * (α + β - α * (1 - r)) ≤
        (β * (1 - s)) * (α + β - β * (1 - s)) := by
      apply le_of_mul_le_mul_right _ hF
      nlinarith only [hleft, hright]
    rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm (1 - r) α]
    -- If the first scaled gap exceeds the second, their sum is below α + β.
    by_contra! hlt
    have hle : α * (1 - r) ≤ α :=
      mul_le_of_le_one_right hα.le (sub_le_self 1 hr.1)
    have hsum : 0 < α + β - α * (1 - r) - β * (1 - s) := by
      linarith only [hαβ, hlt, hle]
    have hprod := mul_pos (sub_pos.mpr hlt) hsum
    nlinarith only [hpoly, hprod]
  intro y₁ y₂ r₁ r₂ hy₁ hy₂ hr₁ hr₂ hinner houter
  dsimp only
  have hgap (y : E) (r : ℝ) (hy : y ≠ 0) (hr : r ≤ 1) :
      ‖y - r • y‖ / ‖y‖ = 1 - r := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr),
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hy)]
  rw [hgap y₁ r₁ hy₁ hr₁.2, hgap y₂ r₂ hy₂ hr₂.2]
  exact ⟨hcompare y₁ y₂ r₁ r₂ hy₁ hr₁ hr₂ hinner houter,
    hcompare y₂ y₁ r₂ r₁ hy₂ hr₂ hr₁ hinner.symm houter.symm⟩
