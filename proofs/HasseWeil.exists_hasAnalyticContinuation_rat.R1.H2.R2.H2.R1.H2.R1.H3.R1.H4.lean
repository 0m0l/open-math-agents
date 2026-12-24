import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1

open scoped Classical
open WeierstrassCurve Polynomial

namespace HasseWeilSingularFiber

section Translation

variable {K : Type*} [Field K]

private def transVC (x₀ y₀ : K) : VariableChange K :=
  ⟨1, x₀, 0, y₀⟩

private lemma transVC_a₁ (W : WeierstrassCurve K) (x₀ y₀ : K) :
    (transVC x₀ y₀ • W).a₁ = W.a₁ := by
  simp [transVC, variableChange_a₁]

private lemma transVC_a₂ (W : WeierstrassCurve K) (x₀ y₀ : K) :
    (transVC x₀ y₀ • W).a₂ = W.a₂ + 3 * x₀ := by
  simp [transVC, variableChange_a₂]

private lemma transVC_a₃ (W : WeierstrassCurve K) (x₀ y₀ : K) :
    (transVC x₀ y₀ • W).a₃ = W.a₃ + x₀ * W.a₁ + 2 * y₀ := by
  simp [transVC, variableChange_a₃]

private lemma transVC_a₄ (W : WeierstrassCurve K) (x₀ y₀ : K) :
    (transVC x₀ y₀ • W).a₄ = W.a₄ + 2 * x₀ * W.a₂ - y₀ * W.a₁ + 3 * x₀ ^ 2 := by
  simp [transVC, variableChange_a₄]

private lemma transVC_a₆ (W : WeierstrassCurve K) (x₀ y₀ : K) :
    (transVC x₀ y₀ • W).a₆ =
      W.a₆ + x₀ * W.a₄ + x₀ ^ 2 * W.a₂ + x₀ ^ 3 - y₀ * W.a₃ - y₀ ^ 2 - x₀ * y₀ * W.a₁ := by
  simp [transVC, variableChange_a₆]

private lemma transVC_equation (W : WeierstrassCurve K) (x₀ y₀ x y : K) :
    (transVC x₀ y₀ • W).toAffine.Equation (x - x₀) (y - y₀) ↔ W.toAffine.Equation x y := by
  rw [Affine.equation_iff, Affine.equation_iff]
  change (y - y₀) ^ 2 + (transVC x₀ y₀ • W).a₁ * (x - x₀) * (y - y₀) +
      (transVC x₀ y₀ • W).a₃ * (y - y₀) =
    (x - x₀) ^ 3 + (transVC x₀ y₀ • W).a₂ * (x - x₀) ^ 2 +
      (transVC x₀ y₀ • W).a₄ * (x - x₀) + (transVC x₀ y₀ • W).a₆ ↔
    y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆
  rw [transVC_a₁, transVC_a₂, transVC_a₃, transVC_a₄, transVC_a₆]
  constructor <;> intro h <;> linear_combination h

private lemma transVC_negY (W : WeierstrassCurve K) (x₀ y₀ x y : K) :
    (transVC x₀ y₀ • W).toAffine.negY (x - x₀) (y - y₀) = W.toAffine.negY x y - y₀ := by
  change -(y - y₀) - (transVC x₀ y₀ • W).a₁ * (x - x₀) - (transVC x₀ y₀ • W).a₃ =
    (-y - W.a₁ * x - W.a₃) - y₀
  rw [transVC_a₁, transVC_a₃]
  ring

private lemma transVC_nonsingular (W : WeierstrassCurve K) (x₀ y₀ x y : K) :
    (transVC x₀ y₀ • W).toAffine.Nonsingular (x - x₀) (y - y₀) ↔ W.toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff, Affine.nonsingular_iff, transVC_equation]
  apply and_congr_right
  intro _
  apply or_congr
  · change (transVC x₀ y₀ • W).a₁ * (y - y₀) ≠
        3 * (x - x₀) ^ 2 + 2 * (transVC x₀ y₀ • W).a₂ * (x - x₀) + (transVC x₀ y₀ • W).a₄ ↔
      W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄
    rw [transVC_a₁, transVC_a₂, transVC_a₄]
    constructor <;> intro h heq <;> apply h <;> linear_combination heq
  · change y - y₀ ≠ -(y - y₀) - (transVC x₀ y₀ • W).a₁ * (x - x₀) - (transVC x₀ y₀ • W).a₃ ↔
      y ≠ -y - W.a₁ * x - W.a₃
    rw [transVC_a₁, transVC_a₃]
    constructor <;> intro h heq <;> apply h <;> linear_combination heq

private lemma transVC_slope (W : WeierstrassCurve K) (x₀ y₀ x₁ x₂ y₁ y₂ : K) :
    (transVC x₀ y₀ • W).toAffine.slope (x₁ - x₀) (x₂ - x₀) (y₁ - y₀) (y₂ - y₀) =
      W.toAffine.slope x₁ x₂ y₁ y₂ := by
  by_cases hx : x₁ = x₂
  · subst hx
    by_cases hy : y₁ = W.toAffine.negY x₁ y₂
    · have hy' : y₁ - y₀ = (transVC x₀ y₀ • W).toAffine.negY (x₁ - x₀) (y₂ - y₀) := by
        rw [transVC_negY, hy]
      rw [Affine.slope_of_Y_eq rfl hy', Affine.slope_of_Y_eq rfl hy]
    · have hy' : y₁ - y₀ ≠ (transVC x₀ y₀ • W).toAffine.negY (x₁ - x₀) (y₂ - y₀) := by
        rw [transVC_negY]
        intro h
        exact hy (by linear_combination h)
      rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy]
      rw [transVC_negY]
      change (3 * (x₁ - x₀) ^ 2 + 2 * (transVC x₀ y₀ • W).a₂ * (x₁ - x₀) +
            (transVC x₀ y₀ • W).a₄ - (transVC x₀ y₀ • W).a₁ * (y₁ - y₀)) /
          (y₁ - y₀ - (W.toAffine.negY x₁ y₁ - y₀)) =
        (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / (y₁ - W.toAffine.negY x₁ y₁)
      rw [transVC_a₁, transVC_a₂, transVC_a₄]
      congr 1 <;> ring
  · have hx' : x₁ - x₀ ≠ x₂ - x₀ := fun h => hx (by linear_combination h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    congr 1 <;> ring

private lemma transVC_addX (W : WeierstrassCurve K) (x₀ y₀ x₁ x₂ ℓ : K) :
    (transVC x₀ y₀ • W).toAffine.addX (x₁ - x₀) (x₂ - x₀) ℓ =
      W.toAffine.addX x₁ x₂ ℓ - x₀ := by
  change ℓ ^ 2 + (transVC x₀ y₀ • W).a₁ * ℓ - (transVC x₀ y₀ • W).a₂ - (x₁ - x₀) - (x₂ - x₀) =
    (ℓ ^ 2 + W.a₁ * ℓ - W.a₂ - x₁ - x₂) - x₀
  rw [transVC_a₁, transVC_a₂]
  ring

private lemma transVC_addY (W : WeierstrassCurve K) (x₀ y₀ x₁ x₂ y₁ ℓ : K) :
    (transVC x₀ y₀ • W).toAffine.addY (x₁ - x₀) (x₂ - x₀) (y₁ - y₀) ℓ =
      W.toAffine.addY x₁ x₂ y₁ ℓ - y₀ := by
  unfold Affine.addY Affine.negAddY
  rw [transVC_addX]
  have h1 : ℓ * (W.toAffine.addX x₁ x₂ ℓ - x₀ - (x₁ - x₀)) + (y₁ - y₀) =
      (ℓ * (W.toAffine.addX x₁ x₂ ℓ - x₁) + y₁) - y₀ := by ring
  rw [h1, transVC_negY]

private noncomputable def translationEquiv (W : WeierstrassCurve K) (x₀ y₀ : K) :
    W.toAffine.Point ≃+ (transVC x₀ y₀ • W).toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (x - x₀) (y - y₀) ((transVC_nonsingular W x₀ y₀ x y).mpr h)
  invFun
    | .zero => .zero
    | .some x y h => .some (x + x₀) (y + y₀) (by
        have h' : (transVC x₀ y₀ • W).toAffine.Nonsingular ((x + x₀) - x₀) ((y + y₀) - y₀) := by
          simpa only [add_sub_cancel_right] using h
        exact (transVC_nonsingular W x₀ y₀ (x + x₀) (y + y₀)).mp h')
  left_inv P := by
    cases P with
    | zero => rfl
    | some x y h => simp
  right_inv P := by
    cases P with
    | zero => rfl
    | some x y h => simp
  map_add' P Q := by
    cases P with
    | zero =>
      rw [← Affine.Point.zero_def, zero_add]
      cases Q <;> simp [Affine.Point.zero_def]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        rw [← Affine.Point.zero_def, add_zero]
        simp [Affine.Point.zero_def]
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
        · have hxy' : x₁ - x₀ = x₂ - x₀ ∧
              y₁ - y₀ = (transVC x₀ y₀ • W).toAffine.negY (x₂ - x₀) (y₂ - y₀) := by
            rw [transVC_negY, hxy.1, hxy.2]
            exact ⟨rfl, rfl⟩
          rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
          rfl
        · have hxy' : ¬ (x₁ - x₀ = x₂ - x₀ ∧
              y₁ - y₀ = (transVC x₀ y₀ • W).toAffine.negY (x₂ - x₀) (y₂ - y₀)) := by
            intro h
            rw [transVC_negY] at h
            exact hxy ⟨by linear_combination h.1, by linear_combination h.2⟩
          rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
          simp only [Affine.Point.some.injEq]
          rw [transVC_slope, transVC_addX, transVC_addY]
          exact ⟨rfl, rfl⟩

end Translation

section NormalizedCurve

variable {K : Type*} [Field K]

private lemma norm_x_ne_zero {W : WeierstrassCurve K}
    (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = 0)
    {x y : K} (h : W.toAffine.Nonsingular x y) : x ≠ 0 := by
  intro hx
  rw [Affine.nonsingular_iff, Affine.equation_iff] at h
  change (y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) ∧
      (W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ∨ y ≠ -y - W.a₁ * x - W.a₃) at h
  rw [hx, ha₃, ha₄, ha₆] at h
  have hy0 : y = 0 := by
    have : y ^ 2 = 0 := by linear_combination h.1
    exact eq_zero_of_pow_eq_zero this
  rw [hy0] at h
  rcases h.2 with h1 | h2
  · exact h1 (by ring)
  · exact h2 (by ring)

private lemma norm_nonsingular_of_eq_ne {W : WeierstrassCurve K}
    (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = 0)
    {x y : K} (heq : W.toAffine.Equation x y) (hx : x ≠ 0) :
    W.toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff]
  refine ⟨heq, ?_⟩
  by_contra h
  push Not at h
  rw [Affine.equation_iff] at heq
  change y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ at heq
  change W.a₁ * y = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ∧ y = -y - W.a₁ * x - W.a₃ at h
  rw [ha₃, ha₄, ha₆] at heq
  rw [ha₃, ha₄] at h
  have h1 : x ^ 3 = 0 := by
    linear_combination 2 * heq - y * h.2 - x * h.1
  exact hx (eq_zero_of_pow_eq_zero h1)

private lemma norm_param {W : WeierstrassCurve K} {α β : K}
    (ha₁ : W.a₁ = -(α + β)) (ha₂ : W.a₂ = -(α * β))
    (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = 0)
    {x y : K} (h : W.toAffine.Nonsingular x y) :
    let t := y / x
    x = (t - α) * (t - β) ∧ y = t * x ∧ t ≠ α ∧ t ≠ β := by
  have hx : x ≠ 0 := norm_x_ne_zero ha₃ ha₄ ha₆ h
  have heq := h.1
  rw [Affine.equation_iff] at heq
  change y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ at heq
  rw [ha₁, ha₂, ha₃, ha₄, ha₆] at heq
  have hx_eq : x = (y / x - α) * (y / x - β) := by
    field_simp [hx]
    linear_combination -heq
  have hy_eq : y = (y / x) * x := by field_simp [hx]
  have hta : y / x ≠ α := by
    intro hta
    rw [hta, sub_self, zero_mul] at hx_eq
    exact hx hx_eq
  have htb : y / x ≠ β := by
    intro htb
    rw [htb, sub_self, mul_zero] at hx_eq
    exact hx hx_eq
  exact ⟨hx_eq, hy_eq, hta, htb⟩

private lemma norm_slope_eq {W : WeierstrassCurve K} {α β : K}
    (ha₁ : W.a₁ = -(α + β)) (ha₂ : W.a₂ = -(α * β))
    (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = 0)
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    let t₁ := y₁ / x₁
    let t₂ := y₂ / x₂
    t₁ + t₂ - α - β ≠ 0 ∧
    W.toAffine.slope x₁ x₂ y₁ y₂ =
      (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - (α + β) * (t₁ + t₂) + α * β) / (t₁ + t₂ - α - β) := by
  have hx₁ : x₁ ≠ 0 := norm_x_ne_zero ha₃ ha₄ ha₆ h₁
  have hx₂ : x₂ ≠ 0 := norm_x_ne_zero ha₃ ha₄ ha₆ h₂
  obtain ⟨hx₁_eq, hy₁_eq, _, _⟩ := norm_param ha₁ ha₂ ha₃ ha₄ ha₆ h₁
  obtain ⟨hx₂_eq, hy₂_eq, _, _⟩ := norm_param ha₁ ha₂ ha₃ ha₄ ha₆ h₂
  set t₁ := y₁ / x₁
  set t₂ := y₂ / x₂
  have hsum_ne : t₁ + t₂ - α - β ≠ 0 := by
    intro hsum
    have ht2 : t₂ = α + β - t₁ := by linear_combination hsum
    have hx_eq : x₁ = x₂ := by
      rw [hx₁_eq, hx₂_eq, ht2]
      ring
    have hy_eq : y₁ = W.toAffine.negY x₂ y₂ := by
      change y₁ = -y₂ - W.a₁ * x₂ - W.a₃
      rw [ha₁, ha₃, hy₁_eq, hy₂_eq, ← hx_eq, ht2]
      ring
    exact hxy ⟨hx_eq, hy_eq⟩
  refine ⟨hsum_ne, ?_⟩
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    have hy12 : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
    have ht12 : t₁ = t₂ := by simp only [t₁, t₂, hx, hy12]
    rw [Affine.slope_of_Y_ne hx hy]
    change (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / (y₁ - (-y₁ - W.a₁ * x₁ - W.a₃)) = _
    rw [ha₁, ha₂, ha₃, ha₄]
    have hden : y₁ - (-y₁ - -(α + β) * x₁ - 0) = x₁ * (2 * t₁ - α - β) := by
      rw [hy₁_eq]; ring
    have h2t : 2 * t₁ - α - β ≠ 0 := by
      rw [← ht12] at hsum_ne
      convert hsum_ne using 1; ring
    rw [hden, ← ht12, hy₁_eq, hx₁_eq]
    field_simp [hx₁, h2t, hsum_ne]
    ring
  · rw [Affine.slope_of_X_ne hx]
    have ht_ne : t₁ - t₂ ≠ 0 := by
      intro h
      have ht : t₁ = t₂ := sub_eq_zero.mp h
      apply hx
      rw [hx₁_eq, hx₂_eq, ht]
    have hxdiff : x₁ - x₂ = (t₁ - t₂) * (t₁ + t₂ - α - β) := by
      rw [hx₁_eq, hx₂_eq]; ring
    have hydiff : y₁ - y₂ =
        (t₁ - t₂) * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - (α + β) * (t₁ + t₂) + α * β) := by
      rw [hy₁_eq, hy₂_eq, hx₁_eq, hx₂_eq]; ring
    rw [hxdiff, hydiff]
    field_simp [ht_ne, hsum_ne]

private lemma norm_add_coords {W : WeierstrassCurve K} {α β : K}
    (ha₁ : W.a₁ = -(α + β)) (ha₂ : W.a₂ = -(α * β))
    (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = 0)
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    let t₁ := y₁ / x₁
    let t₂ := y₂ / x₂
    let d := t₁ + t₂ - α - β
    let ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
    let x₃ := W.toAffine.addX x₁ x₂ ℓ
    let y₃ := W.toAffine.addY x₁ x₂ y₁ ℓ
    d ≠ 0 ∧
    x₃ = x₁ * x₂ / d ^ 2 ∧
    y₃ - α * x₃ = ((t₁ - α) * (t₂ - α) / d) * x₃ ∧
    y₃ - β * x₃ = ((t₁ - β) * (t₂ - β) / d) * x₃ := by
  obtain ⟨hx₁_eq, hy₁_eq, _, _⟩ := norm_param ha₁ ha₂ ha₃ ha₄ ha₆ h₁
  obtain ⟨hx₂_eq, hy₂_eq, _, _⟩ := norm_param ha₁ ha₂ ha₃ ha₄ ha₆ h₂
  obtain ⟨hd, hslope⟩ := norm_slope_eq ha₁ ha₂ ha₃ ha₄ ha₆ h₁ h₂ hxy
  set t₁ := y₁ / x₁
  set t₂ := y₂ / x₂
  set d := t₁ + t₂ - α - β
  set N := t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - (α + β) * (t₁ + t₂) + α * β
  set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
  set x₃ := W.toAffine.addX x₁ x₂ ℓ
  set y₃ := W.toAffine.addY x₁ x₂ y₁ ℓ
  have hℓ : d * ℓ = N := by
    rw [hslope]
    exact mul_div_cancel₀ N hd
  have hx₃_eq : d ^ 2 * x₃ = x₁ * x₂ := by
    have hx₃_def : x₃ = ℓ ^ 2 - (α + β) * ℓ + α * β - x₁ - x₂ := by
      simp only [x₃, Affine.addX, ha₁, ha₂]; ring
    have h1 : d ^ 2 * x₃ = (d * ℓ) ^ 2 - (α + β) * d * (d * ℓ) +
        d ^ 2 * (α * β - x₁ - x₂) := by
      rw [hx₃_def]; ring
    rw [h1, hℓ, hx₁_eq, hx₂_eq]
    simp only [d, N]
    ring
  have hx₃_div : x₃ = x₁ * x₂ / d ^ 2 := (eq_div_iff (pow_ne_zero 2 hd)).mpr (by rw [mul_comm]; exact hx₃_eq)
  have hy₃_base : y₃ = -(ℓ * (x₃ - x₁) + y₁) + (α + β) * x₃ := by
    simp only [y₃, Affine.addY, Affine.negAddY, Affine.negY, ha₁, ha₃]; ring
  have hya : d ^ 3 * (y₃ - α * x₃) = (t₁ - α) * (t₂ - α) * (d ^ 2 * x₃) := by
    have h1 : d ^ 3 * (y₃ - α * x₃) =
        -(d * ℓ) * (d ^ 2 * x₃) + d ^ 2 * (d * ℓ) * x₁ - d ^ 3 * y₁ + β * d * (d ^ 2 * x₃) := by
      rw [hy₃_base]; ring
    rw [h1, hℓ, hx₃_eq, hy₁_eq, hx₁_eq, hx₂_eq]
    simp only [d, N]
    ring
  have hyb : d ^ 3 * (y₃ - β * x₃) = (t₁ - β) * (t₂ - β) * (d ^ 2 * x₃) := by
    have h1 : d ^ 3 * (y₃ - β * x₃) =
        -(d * ℓ) * (d ^ 2 * x₃) + d ^ 2 * (d * ℓ) * x₁ - d ^ 3 * y₁ + α * d * (d ^ 2 * x₃) := by
      rw [hy₃_base]; ring
    rw [h1, hℓ, hx₃_eq, hy₁_eq, hx₁_eq, hx₂_eq]
    simp only [d, N]
    ring
  refine ⟨hd, hx₃_div, ?_, ?_⟩
  · have hmul : d ^ 3 * (y₃ - α * x₃) = d ^ 3 * (((t₁ - α) * (t₂ - α) / d) * x₃) := by
      rw [hya]; field_simp [hd]
    exact mul_left_cancel₀ (pow_ne_zero 3 hd) hmul
  · have hmul : d ^ 3 * (y₃ - β * x₃) = d ^ 3 * (((t₁ - β) * (t₂ - β) / d) * x₃) := by
      rw [hyb]; field_simp [hd]
    exact mul_left_cancel₀ (pow_ne_zero 3 hd) hmul

private lemma nodal_to_ne_zero {W : WeierstrassCurve K} {α β : K}
    (ha₁ : W.a₁ = -(α + β)) (ha₂ : W.a₂ = -(α * β))
    (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = 0)
    {x y : K} (h : W.toAffine.Nonsingular x y) :
    (y - α * x) / (y - β * x) ≠ 0 := by
  have hx := norm_x_ne_zero ha₃ ha₄ ha₆ h
  obtain ⟨_, hy, hta, htb⟩ := norm_param ha₁ ha₂ ha₃ ha₄ ha₆ h
  have h1 : y - α * x ≠ 0 := by
    rw [hy]
    exact mul_ne_zero (sub_ne_zero.mpr hta) hx |> fun hn => by
      convert hn using 1; ring
  have h2 : y - β * x ≠ 0 := by
    rw [hy]
    exact mul_ne_zero (sub_ne_zero.mpr htb) hx |> fun hn => by
      convert hn using 1; ring
  exact div_ne_zero h1 h2

private lemma nodal_inv_nonsingular {W : WeierstrassCurve K} {α β : K}
    (ha₁ : W.a₁ = -(α + β)) (ha₂ : W.a₂ = -(α * β))
    (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = 0)
    (hab : α ≠ β) {u : K} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    let t := (u * β - α) / (u - 1)
    let x := (t - α) * (t - β)
    let y := t * x
    W.toAffine.Nonsingular x y := by
  intro t x y
  have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hta : t - α ≠ 0 := by
    have : t - α = u * (β - α) / (u - 1) := by
      simp only [t]; field_simp [hu1']; ring
    rw [this]
    exact div_ne_zero (mul_ne_zero hu0 (sub_ne_zero.mpr hab.symm)) hu1'
  have htb : t - β ≠ 0 := by
    have : t - β = (β - α) / (u - 1) := by
      simp only [t]; field_simp [hu1']; ring
    rw [this]
    exact div_ne_zero (sub_ne_zero.mpr hab.symm) hu1'
  have hx0 : x ≠ 0 := mul_ne_zero hta htb
  apply norm_nonsingular_of_eq_ne ha₃ ha₄ ha₆ _ hx0
  rw [Affine.equation_iff]
  change y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆
  rw [ha₁, ha₂, ha₃, ha₄, ha₆]
  simp only [y, x]
  ring

private noncomputable def nodalEquiv {W : WeierstrassCurve K} {α β : K}
    (ha₁ : W.a₁ = -(α + β)) (ha₂ : W.a₂ = -(α * β))
    (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = 0)
    (hab : α ≠ β) :
    W.toAffine.Point ≃+ Additive Kˣ where
  toFun
    | .zero => 0
    | .some x y h =>
      Additive.ofMul (Units.mk0 ((y - α * x) / (y - β * x))
        (nodal_to_ne_zero ha₁ ha₂ ha₃ ha₄ ha₆ h))
  invFun z :=
    let u := Additive.toMul z
    if hu1 : (u : K) = 1 then .zero
    else
      let t := ((u : K) * β - α) / ((u : K) - 1)
      let x := (t - α) * (t - β)
      let y := t * x
      .some x y (nodal_inv_nonsingular ha₁ ha₂ ha₃ ha₄ ha₆ hab u.ne_zero hu1)
  left_inv P := by
    cases P with
    | zero => simp
    | some x y h =>
      have hx := norm_x_ne_zero ha₃ ha₄ ha₆ h
      obtain ⟨hx_eq, hy_eq, hta, htb⟩ := norm_param ha₁ ha₂ ha₃ ha₄ ha₆ h
      set t := y / x
      have h1 : y - α * x = x * (t - α) := by rw [hy_eq]; ring
      have h2 : y - β * x = x * (t - β) := by rw [hy_eq]; ring
      have hval : (y - α * x) / (y - β * x) = (t - α) / (t - β) := by
        rw [h1, h2]
        field_simp [hx, sub_ne_zero.mpr htb]
      have hne1 : (y - α * x) / (y - β * x) ≠ 1 := by
        rw [hval]
        intro hq
        have : t - α = t - β := (div_eq_one_iff_eq (sub_ne_zero.mpr htb)).mp hq
        exact hab (by linear_combination -this)
      have hne1' : ((Additive.toMul (Additive.ofMul (Units.mk0 ((y - α * x) / (y - β * x))
          (nodal_to_ne_zero ha₁ ha₂ ha₃ ha₄ ha₆ h))) : Kˣ) : K) ≠ 1 := by
        simpa only [toMul_ofMul, Units.val_mk0] using hne1
      dsimp only
      rw [dif_neg hne1']
      simp only [toMul_ofMul, Units.val_mk0, Affine.Point.some.injEq]
      have ht_rec : ((y - α * x) / (y - β * x) * β - α) / ((y - α * x) / (y - β * x) - 1) = t := by
        rw [hval]
        have htb' : t - β ≠ 0 := sub_ne_zero.mpr htb
        have hab' : β - α ≠ 0 := sub_ne_zero.mpr hab.symm
        field_simp [htb', hab']
        ring
      refine ⟨?_, ?_⟩
      · rw [ht_rec]; exact hx_eq.symm
      · rw [ht_rec, ← hx_eq]; exact hy_eq.symm
  right_inv z := by
    set u := Additive.toMul z
    by_cases hu1 : (u : K) = 1
    · dsimp only
      rw [dif_pos hu1]
      apply Additive.toMul.injective
      ext
      simpa [u] using hu1.symm
    · dsimp only
      rw [dif_neg hu1]
      apply Additive.toMul.injective
      ext
      simp only [toMul_ofMul, Units.val_mk0]
      set t := ((u : K) * β - α) / ((u : K) - 1)
      set x := (t - α) * (t - β)
      set y := t * x
      have hu1' : (u : K) - 1 ≠ 0 := sub_ne_zero.mpr hu1
      have hta : t - α = (u : K) * (β - α) / ((u : K) - 1) := by
        simp only [t]; field_simp [hu1']; ring
      have htb : t - β = (β - α) / ((u : K) - 1) := by
        simp only [t]; field_simp [hu1']; ring
      have hba : β - α ≠ 0 := sub_ne_zero.mpr hab.symm
      have hx0 : x ≠ 0 := mul_ne_zero
        (by rw [hta]; exact div_ne_zero (mul_ne_zero u.ne_zero hba) hu1')
        (by rw [htb]; exact div_ne_zero hba hu1')
      have hy_a : y - α * x = x * (t - α) := by simp only [y]; ring
      have hy_b : y - β * x = x * (t - β) := by simp only [y]; ring
      rw [hy_a, hy_b, hta, htb]
      field_simp [hx0, hba, hu1']
      rfl
  map_add' P Q := by
    cases P with
    | zero =>
      rw [← Affine.Point.zero_def, zero_add]
      cases Q <;> simp
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        rw [← Affine.Point.zero_def, add_zero]
        simp
      | some x₂ y₂ h₂ =>
        have hx₁ := norm_x_ne_zero ha₃ ha₄ ha₆ h₁
        have hx₂ := norm_x_ne_zero ha₃ ha₄ ha₆ h₂
        obtain ⟨hx₁_eq, hy₁_eq, hta₁, htb₁⟩ := norm_param ha₁ ha₂ ha₃ ha₄ ha₆ h₁
        obtain ⟨hx₂_eq, hy₂_eq, hta₂, htb₂⟩ := norm_param ha₁ ha₂ ha₃ ha₄ ha₆ h₂
        set t₁ := y₁ / x₁
        set t₂ := y₂ / x₂
        have he₁ : (y₁ - α * x₁) / (y₁ - β * x₁) = (t₁ - α) / (t₁ - β) := by
          rw [hy₁_eq]; field_simp [hx₁, sub_ne_zero.mpr htb₁]
        have he₂ : (y₂ - α * x₂) / (y₂ - β * x₂) = (t₂ - α) / (t₂ - β) := by
          rw [hy₂_eq]; field_simp [hx₂, sub_ne_zero.mpr htb₂]
        by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
        · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
          apply Additive.toMul.injective
          ext
          simp only [toMul_zero, toMul_add, toMul_ofMul, Units.val_one, Units.val_mul,
            Units.val_mk0, he₁, he₂]
          have hsum : t₁ + t₂ = α + β := by
            have hy := hxy.2
            change y₁ = -y₂ - W.a₁ * x₂ - W.a₃ at hy
            rw [ha₁, ha₃, ← hxy.1, hy₁_eq, hy₂_eq, ← hxy.1] at hy
            have : x₁ * (t₁ + t₂ - (α + β)) = 0 := by linear_combination hy
            have := (mul_eq_zero.mp this).resolve_left hx₁
            linear_combination this
          have ht2 : t₂ = α + β - t₁ := by linear_combination hsum
          have htb1' : t₁ - β ≠ 0 := sub_ne_zero.mpr htb₁
          have htb2' : t₂ - β ≠ 0 := sub_ne_zero.mpr htb₂
          field_simp [htb1', htb2']
          rw [ht2]
          ring
        · rw [Affine.Point.add_some hxy]
          obtain ⟨hd, hx₃_div, hya, hyb⟩ := norm_add_coords ha₁ ha₂ ha₃ ha₄ ha₆ h₁ h₂ hxy
          apply Additive.toMul.injective
          ext
          simp only [toMul_add, toMul_ofMul, Units.val_mul, Units.val_mk0, he₁, he₂]
          set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
          set x₃ := W.toAffine.addX x₁ x₂ ℓ
          set y₃ := W.toAffine.addY x₁ x₂ y₁ ℓ
          have hx₃ : x₃ ≠ 0 := by
            rw [hx₃_div]
            exact div_ne_zero (mul_ne_zero hx₁ hx₂) (pow_ne_zero 2 hd)
          have htb1' : t₁ - β ≠ 0 := sub_ne_zero.mpr htb₁
          have htb2' : t₂ - β ≠ 0 := sub_ne_zero.mpr htb₂
          change t₁ + t₂ - α - β ≠ 0 at hd
          change y₃ - α * x₃ = (t₁ - α) * (t₂ - α) / (t₁ + t₂ - α - β) * x₃ at hya
          change y₃ - β * x₃ = (t₁ - β) * (t₂ - β) / (t₁ + t₂ - α - β) * x₃ at hyb
          rw [hya, hyb]
          field_simp [hx₃, hd, htb1', htb2']

private lemma cuspidal_to_den_ne_zero {W : WeierstrassCurve K} {α : K}
    (ha₁ : W.a₁ = -(2 * α)) (ha₂ : W.a₂ = -(α ^ 2))
    (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = 0)
    {x y : K} (h : W.toAffine.Nonsingular x y) :
    y - α * x ≠ 0 := by
  have ha₁' : W.a₁ = -(α + α) := by rw [ha₁]; ring
  have ha₂' : W.a₂ = -(α * α) := by rw [ha₂]; ring
  have hx := norm_x_ne_zero ha₃ ha₄ ha₆ h
  obtain ⟨_, hy, hta, _⟩ := norm_param ha₁' ha₂' ha₃ ha₄ ha₆ h
  rw [hy]
  have : y / x * x - α * x = (y / x - α) * x := by ring
  rw [this]
  exact mul_ne_zero (sub_ne_zero.mpr hta) hx

private lemma cuspidal_inv_nonsingular {W : WeierstrassCurve K} {α : K}
    (ha₁ : W.a₁ = -(2 * α)) (ha₂ : W.a₂ = -(α ^ 2))
    (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = 0)
    {u : K} (hu : u ≠ 0) :
    W.toAffine.Nonsingular (u⁻¹ ^ 2) ((u⁻¹ + α) * u⁻¹ ^ 2) := by
  apply norm_nonsingular_of_eq_ne ha₃ ha₄ ha₆ _ (pow_ne_zero 2 (inv_ne_zero hu))
  rw [Affine.equation_iff]
  change ((u⁻¹ + α) * u⁻¹ ^ 2) ^ 2 + W.a₁ * u⁻¹ ^ 2 * ((u⁻¹ + α) * u⁻¹ ^ 2) +
      W.a₃ * ((u⁻¹ + α) * u⁻¹ ^ 2) =
    (u⁻¹ ^ 2) ^ 3 + W.a₂ * (u⁻¹ ^ 2) ^ 2 + W.a₄ * u⁻¹ ^ 2 + W.a₆
  rw [ha₁, ha₂, ha₃, ha₄, ha₆]
  ring

private noncomputable def cuspidalEquiv {W : WeierstrassCurve K} {α : K}
    (ha₁ : W.a₁ = -(2 * α)) (ha₂ : W.a₂ = -(α ^ 2))
    (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = 0) :
    W.toAffine.Point ≃+ K where
  toFun
    | .zero => 0
    | .some x y _ => x / (y - α * x)
  invFun u :=
    if hu : u = 0 then .zero
    else .some (u⁻¹ ^ 2) ((u⁻¹ + α) * u⁻¹ ^ 2)
      (cuspidal_inv_nonsingular ha₁ ha₂ ha₃ ha₄ ha₆ hu)
  left_inv P := by
    cases P with
    | zero => simp
    | some x y h =>
      have ha₁' : W.a₁ = -(α + α) := by rw [ha₁]; ring
      have ha₂' : W.a₂ = -(α * α) := by rw [ha₂]; ring
      have hx := norm_x_ne_zero ha₃ ha₄ ha₆ h
      have hden := cuspidal_to_den_ne_zero ha₁ ha₂ ha₃ ha₄ ha₆ h
      obtain ⟨hx_eq, hy_eq, hta, _⟩ := norm_param ha₁' ha₂' ha₃ ha₄ ha₆ h
      have hu : x / (y - α * x) ≠ 0 := div_ne_zero hx hden
      dsimp only
      simp only [dif_neg hu, Affine.Point.some.injEq]
      have hinv : (x / (y - α * x))⁻¹ = y / x - α := by
        rw [inv_div]
        field_simp [hx]
      rw [hinv]
      refine ⟨?_, ?_⟩
      · rw [pow_two]; exact hx_eq.symm
      · calc (y / x - α + α) * (y / x - α) ^ 2 = (y / x) * ((y / x - α) * (y / x - α)) := by ring
          _ = (y / x) * x := by rw [← hx_eq]
          _ = y := hy_eq.symm
  right_inv u := by
    by_cases hu : u = 0
    · simp [hu]
    · dsimp only
      rw [dif_neg hu]
      dsimp only
      have hinv : u⁻¹ ≠ 0 := inv_ne_zero hu
      have h1 : (u⁻¹ + α) * u⁻¹ ^ 2 - α * u⁻¹ ^ 2 = u⁻¹ ^ 3 := by ring
      rw [h1]
      field_simp [hu, hinv]
  map_add' P Q := by
    have ha₁' : W.a₁ = -(α + α) := by rw [ha₁]; ring
    have ha₂' : W.a₂ = -(α * α) := by rw [ha₂]; ring
    cases P with
    | zero =>
      rw [← Affine.Point.zero_def, zero_add]
      cases Q <;> simp
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        rw [← Affine.Point.zero_def, add_zero]
        simp
      | some x₂ y₂ h₂ =>
        have hx₁ := norm_x_ne_zero ha₃ ha₄ ha₆ h₁
        have hx₂ := norm_x_ne_zero ha₃ ha₄ ha₆ h₂
        obtain ⟨hx₁_eq, hy₁_eq, hta₁, _⟩ := norm_param ha₁' ha₂' ha₃ ha₄ ha₆ h₁
        obtain ⟨hx₂_eq, hy₂_eq, hta₂, _⟩ := norm_param ha₁' ha₂' ha₃ ha₄ ha₆ h₂
        set t₁ := y₁ / x₁
        set t₂ := y₂ / x₂
        have hs₁ : x₁ / (y₁ - α * x₁) = (t₁ - α)⁻¹ := by
          rw [hy₁_eq]; field_simp [hx₁, sub_ne_zero.mpr hta₁]
        have hs₂ : x₂ / (y₂ - α * x₂) = (t₂ - α)⁻¹ := by
          rw [hy₂_eq]; field_simp [hx₂, sub_ne_zero.mpr hta₂]
        by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
        · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
          change 0 = x₁ / (y₁ - α * x₁) + x₂ / (y₂ - α * x₂)
          rw [hs₁, hs₂]
          have hsum : t₁ + t₂ = 2 * α := by
            have hy := hxy.2
            change y₁ = -y₂ - W.a₁ * x₂ - W.a₃ at hy
            rw [ha₁, ha₃, ← hxy.1, hy₁_eq, hy₂_eq, ← hxy.1] at hy
            have : x₁ * (t₁ + t₂ - 2 * α) = 0 := by linear_combination hy
            have := (mul_eq_zero.mp this).resolve_left hx₁
            linear_combination this
          have ht1a : t₁ - α ≠ 0 := sub_ne_zero.mpr hta₁
          have ht2a : t₂ - α ≠ 0 := sub_ne_zero.mpr hta₂
          field_simp [ht1a, ht2a]
          linear_combination -hsum
        · rw [Affine.Point.add_some hxy]
          obtain ⟨hd, hx₃_div, hya, _⟩ := norm_add_coords ha₁' ha₂' ha₃ ha₄ ha₆ h₁ h₂ hxy
          change W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) /
              (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) -
                α * W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)) =
            x₁ / (y₁ - α * x₁) + x₂ / (y₂ - α * x₂)
          rw [hs₁, hs₂]
          set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
          set x₃ := W.toAffine.addX x₁ x₂ ℓ
          set y₃ := W.toAffine.addY x₁ x₂ y₁ ℓ
          have hx₃ : x₃ ≠ 0 := by
            rw [hx₃_div]
            exact div_ne_zero (mul_ne_zero hx₁ hx₂) (pow_ne_zero 2 hd)
          have ht1a : t₁ - α ≠ 0 := sub_ne_zero.mpr hta₁
          have ht2a : t₂ - α ≠ 0 := sub_ne_zero.mpr hta₂
          change t₁ + t₂ - α - α ≠ 0 at hd
          change y₃ - α * x₃ = (t₁ - α) * (t₂ - α) / (t₁ + t₂ - α - α) * x₃ at hya
          rw [hya]
          field_simp [hx₃, hd, ht1a, ht2a]
          ring

end NormalizedCurve

section SingularPoint

private lemma exists_node_in_base {k : Type*} [Field k] (D : WeierstrassCurve k)
    (hΔ : D.Δ = 0) (hc₄ : D.c₄ ≠ 0) :
    let x₀ := (18 * D.b₆ - D.b₂ * D.b₄) / D.c₄
    ∃ y₀ : k,
      (transVC x₀ y₀ • D).a₃ = 0 ∧
      (transVC x₀ y₀ • D).a₄ = 0 ∧
      (transVC x₀ y₀ • D).a₆ = 0 ∧
      (transVC x₀ y₀ • D).a₁ ^ 2 + 4 * (transVC x₀ y₀ • D).a₂ ≠ 0 := by
  intro x₀
  by_cases h2 : (2 : k) = 0
  · have hneg : ∀ z : k, -z = z := fun z => by linear_combination -z * h2
    have ha₁_ne : D.a₁ ≠ 0 := by
      intro ha₁
      apply hc₄
      have : D.c₄ = D.a₁ ^ 4 + 2 * (4 * D.a₁ ^ 2 * D.a₂ + 8 * D.a₂ ^ 2 - 12 * D.b₄) := by
        simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂]; ring
      rw [this, ha₁, h2]; ring
    have hb₂ : D.b₂ = D.a₁ ^ 2 := by
      simp only [WeierstrassCurve.b₂]; linear_combination 2 * D.a₂ * h2
    have hb₄ : D.b₄ = D.a₁ * D.a₃ := by
      simp only [WeierstrassCurve.b₄]; linear_combination D.a₄ * h2
    have hb₆ : D.b₆ = D.a₃ ^ 2 := by
      simp only [WeierstrassCurve.b₆]; linear_combination 2 * D.a₆ * h2
    have hb₈ : D.b₈ = D.a₁ ^ 2 * D.a₆ + D.a₁ * D.a₃ * D.a₄ + D.a₂ * D.a₃ ^ 2 + D.a₄ ^ 2 := by
      simp only [WeierstrassCurve.b₈]
      linear_combination (2 * D.a₂ * D.a₆ - D.a₁ * D.a₃ * D.a₄ - D.a₄ ^ 2) * h2
    have hc₄_eq : D.c₄ = D.a₁ ^ 4 := by
      simp only [WeierstrassCurve.c₄, hb₂]; linear_combination -12 * D.b₄ * h2
    have hΔ_eq : D.Δ = D.a₁ ^ 4 * D.b₈ + D.a₃ ^ 4 + D.a₁ ^ 3 * D.a₃ ^ 3 := by
      have h1 : D.Δ = -D.b₂ ^ 2 * D.b₈ - 8 * D.b₄ ^ 3 - 27 * D.b₆ ^ 2 + 9 * D.b₂ * D.b₄ * D.b₆ := rfl
      rw [h1, hb₂, hb₄, hb₆]
      linear_combination (-D.a₁ ^ 4 * D.b₈ - 4 * D.a₁ ^ 3 * D.a₃ ^ 3 - 14 * D.a₃ ^ 4 +
        4 * D.a₁ ^ 3 * D.a₃ ^ 3) * h2
    have hx₀_eq : x₀ = D.a₃ / D.a₁ := by
      simp only [x₀, hc₄_eq, hb₂, hb₄]
      have hnum : 18 * D.b₆ - D.a₁ ^ 2 * (D.a₁ * D.a₃) = D.a₁ ^ 3 * D.a₃ := by
        linear_combination (9 * D.b₆ - D.a₁ ^ 3 * D.a₃) * h2
      rw [hnum]
      field_simp [ha₁_ne]
    refine ⟨(x₀ ^ 2 + D.a₄) / D.a₁, ?_, ?_, ?_, ?_⟩
    · rw [transVC_a₃]
      have h1 : x₀ * D.a₁ = D.a₃ := by rw [hx₀_eq]; exact div_mul_cancel₀ _ ha₁_ne
      linear_combination h1 + (D.a₃ + (x₀ ^ 2 + D.a₄) / D.a₁) * h2
    · rw [transVC_a₄]
      have h1 : (x₀ ^ 2 + D.a₄) / D.a₁ * D.a₁ = x₀ ^ 2 + D.a₄ := div_mul_cancel₀ _ ha₁_ne
      rw [h1]
      linear_combination (x₀ * D.a₂ + x₀ ^ 2) * h2
    · rw [transVC_a₆]
      have hmul : D.a₁ ^ 6 * (D.a₆ + x₀ * D.a₄ + x₀ ^ 2 * D.a₂ + x₀ ^ 3 -
          (x₀ ^ 2 + D.a₄) / D.a₁ * D.a₃ - ((x₀ ^ 2 + D.a₄) / D.a₁) ^ 2 -
          x₀ * ((x₀ ^ 2 + D.a₄) / D.a₁) * D.a₁) = 0 := by
        have hΔ0 : D.a₁ ^ 4 * D.b₈ + D.a₃ ^ 4 + D.a₁ ^ 3 * D.a₃ ^ 3 = 0 := hΔ_eq.symm.trans hΔ
        rw [hb₈] at hΔ0
        rw [hx₀_eq]
        field_simp [ha₁_ne]
        linear_combination hΔ0 +
          (-D.a₁ ^ 3 * D.a₃ ^ 3 - D.a₁ ^ 5 * D.a₃ * D.a₄ - D.a₃ ^ 4 - D.a₁ ^ 2 * D.a₃ ^ 2 * D.a₄ -
            D.a₁ ^ 4 * D.a₄ ^ 2) * h2
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 6 ha₁_ne)
    · rw [transVC_a₁, transVC_a₂]
      intro h0
      apply ha₁_ne
      have : D.a₁ ^ 2 = 0 := by linear_combination h0 - 2 * (D.a₂ + 3 * x₀) * h2
      exact eq_zero_of_pow_eq_zero this
  · refine ⟨-(D.a₁ * x₀ + D.a₃) / 2, ?_, ?_, ?_, ?_⟩
    · rw [transVC_a₃]
      field_simp [h2]
      ring
    · rw [transVC_a₄]
      have hid : 6 * (18 * D.b₆ - D.b₂ * D.b₄) ^ 2 +
          D.b₂ * D.c₄ * (18 * D.b₆ - D.b₂ * D.b₄) + D.b₄ * D.c₄ ^ 2 = -72 * D.Δ := by
        simp only [WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        ring
      have hmul : 2 * D.c₄ ^ 2 * (D.a₄ + 2 * x₀ * D.a₂ - (-(D.a₁ * x₀ + D.a₃) / 2) * D.a₁ +
          3 * x₀ ^ 2) = 0 := by
        have hstep : 2 * D.c₄ ^ 2 * (D.a₄ + 2 * x₀ * D.a₂ - (-(D.a₁ * x₀ + D.a₃) / 2) * D.a₁ +
            3 * x₀ ^ 2) =
          6 * (18 * D.b₆ - D.b₂ * D.b₄) ^ 2 +
            D.b₂ * D.c₄ * (18 * D.b₆ - D.b₂ * D.b₄) + D.b₄ * D.c₄ ^ 2 := by
          simp only [x₀]
          field_simp [h2, hc₄]
          simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄]
          ring
        rw [hstep, hid, hΔ, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2 (pow_ne_zero 2 hc₄))
    · rw [transVC_a₆]
      have hid : 4 * (18 * D.b₆ - D.b₂ * D.b₄) ^ 3 +
          D.b₂ * D.c₄ * (18 * D.b₆ - D.b₂ * D.b₄) ^ 2 +
          2 * D.b₄ * D.c₄ ^ 2 * (18 * D.b₆ - D.b₂ * D.b₄) +
          D.b₆ * D.c₄ ^ 3 = 4 * D.c₆ * D.Δ := by
        simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
          WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        ring
      have hmul : 4 * D.c₄ ^ 3 * (D.a₆ + x₀ * D.a₄ + x₀ ^ 2 * D.a₂ + x₀ ^ 3 -
          (-(D.a₁ * x₀ + D.a₃) / 2) * D.a₃ - (-(D.a₁ * x₀ + D.a₃) / 2) ^ 2 -
          x₀ * (-(D.a₁ * x₀ + D.a₃) / 2) * D.a₁) = 0 := by
        have hstep : 4 * D.c₄ ^ 3 * (D.a₆ + x₀ * D.a₄ + x₀ ^ 2 * D.a₂ + x₀ ^ 3 -
            (-(D.a₁ * x₀ + D.a₃) / 2) * D.a₃ - (-(D.a₁ * x₀ + D.a₃) / 2) ^ 2 -
            x₀ * (-(D.a₁ * x₀ + D.a₃) / 2) * D.a₁) =
          4 * (18 * D.b₆ - D.b₂ * D.b₄) ^ 3 +
            D.b₂ * D.c₄ * (18 * D.b₆ - D.b₂ * D.b₄) ^ 2 +
            2 * D.b₄ * D.c₄ ^ 2 * (18 * D.b₆ - D.b₂ * D.b₄) +
            D.b₆ * D.c₄ ^ 3 := by
          simp only [x₀]
          field_simp [h2, hc₄]
          simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
          ring
        rw [hstep, hid, hΔ, mul_zero]
      have h4 : (4 : k) ≠ 0 := by
        have : (4 : k) = 2 * 2 := by ring
        rw [this]; exact mul_ne_zero h2 h2
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h4 (pow_ne_zero 3 hc₄))
    · have hc₄' : (transVC x₀ (-(D.a₁ * x₀ + D.a₃) / 2) • D).c₄ = D.c₄ := by
        simp [transVC, variableChange_c₄]
      intro h0
      apply hc₄
      rw [← hc₄']
      set D' := transVC x₀ (-(D.a₁ * x₀ + D.a₃) / 2) • D
      have ha₃' : D'.a₃ = 0 := by
        rw [transVC_a₃]; field_simp [h2]; ring
      have ha₄' : D'.a₄ = 0 := by
        rw [transVC_a₄]
        have hid : 6 * (18 * D.b₆ - D.b₂ * D.b₄) ^ 2 +
            D.b₂ * D.c₄ * (18 * D.b₆ - D.b₂ * D.b₄) + D.b₄ * D.c₄ ^ 2 = -72 * D.Δ := by
          simp only [WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
            WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
        have hmul : 2 * D.c₄ ^ 2 * (D.a₄ + 2 * x₀ * D.a₂ - (-(D.a₁ * x₀ + D.a₃) / 2) * D.a₁ +
            3 * x₀ ^ 2) = 0 := by
          have hstep : 2 * D.c₄ ^ 2 * (D.a₄ + 2 * x₀ * D.a₂ - (-(D.a₁ * x₀ + D.a₃) / 2) * D.a₁ +
              3 * x₀ ^ 2) =
            6 * (18 * D.b₆ - D.b₂ * D.b₄) ^ 2 +
              D.b₂ * D.c₄ * (18 * D.b₆ - D.b₂ * D.b₄) + D.b₄ * D.c₄ ^ 2 := by
            simp only [x₀]; field_simp [h2, hc₄]
            simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
          rw [hstep, hid, hΔ, mul_zero]
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2 (pow_ne_zero 2 hc₄))
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ha₃', ha₄']
      linear_combination (D'.a₁ ^ 2 + 4 * D'.a₂) * h0

private lemma exists_sqrt_algClosed {K : Type*} [Field K] [IsAlgClosed K] (a : K) :
    ∃ r : K, r ^ 2 = a := by
  have hdeg : (X ^ 2 - C a : K[X]).degree ≠ 0 := by
    rw [degree_X_pow_sub_C (by norm_num : 0 < 2) a]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ 2 - C a) hdeg
  rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
  exact ⟨r, hr⟩

private lemma exists_cbrt_algClosed {K : Type*} [Field K] [IsAlgClosed K] (a : K) :
    ∃ r : K, r ^ 3 = a := by
  have hdeg : (X ^ 3 - C a : K[X]).degree ≠ 0 := by
    rw [degree_X_pow_sub_C (by norm_num : 0 < 3) a]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ 3 - C a) hdeg
  rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
  exact ⟨r, hr⟩

private lemma exists_cusp_in_algClosed {K : Type*} [Field K] [IsAlgClosed K]
    (W : WeierstrassCurve K) (hΔ : W.Δ = 0) (hc₄ : W.c₄ = 0) :
    ∃ x₀ y₀ α : K,
      (transVC x₀ y₀ • W).a₃ = 0 ∧
      (transVC x₀ y₀ • W).a₄ = 0 ∧
      (transVC x₀ y₀ • W).a₆ = 0 ∧
      (transVC x₀ y₀ • W).a₁ = -(2 * α) ∧
      (transVC x₀ y₀ • W).a₂ = -(α ^ 2) := by
  by_cases h2 : (2 : K) = 0
  · have ha₁ : W.a₁ = 0 := by
      have : W.a₁ ^ 4 = 0 := by
        have hc₄' : W.c₄ = W.a₁ ^ 4 + 2 * (4 * W.a₁ ^ 2 * W.a₂ + 8 * W.a₂ ^ 2 - 12 * W.b₄) := by
          simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂]; ring
        linear_combination hc₄ - hc₄' - (4 * W.a₁ ^ 2 * W.a₂ + 8 * W.a₂ ^ 2 - 12 * W.b₄) * h2
      exact eq_zero_of_pow_eq_zero this
    have ha₃ : W.a₃ = 0 := by
      have hb₂ : W.b₂ = 0 := by
        simp only [WeierstrassCurve.b₂, ha₁]; linear_combination 2 * W.a₂ * h2
      have hb₄ : W.b₄ = 0 := by
        simp only [WeierstrassCurve.b₄, ha₁]; linear_combination W.a₄ * h2
      have hb₆ : W.b₆ = W.a₃ ^ 2 := by
        simp only [WeierstrassCurve.b₆]; linear_combination 2 * W.a₆ * h2
      have : W.a₃ ^ 4 = 0 := by
        have hΔ' : W.Δ = -W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2 +
            9 * W.b₂ * W.b₄ * W.b₆ := rfl
        rw [hb₂, hb₄, hb₆] at hΔ'
        linear_combination -hΔ + hΔ' - 13 * W.a₃ ^ 4 * h2
      exact eq_zero_of_pow_eq_zero this
    obtain ⟨x₀, hx₀⟩ := exists_sqrt_algClosed W.a₄
    obtain ⟨y₀, hy₀⟩ := exists_sqrt_algClosed (W.a₆ + x₀ * W.a₄ + x₀ ^ 2 * W.a₂ + x₀ ^ 3)
    obtain ⟨α, hα⟩ := exists_sqrt_algClosed (W.a₂ + 3 * x₀)
    refine ⟨x₀, y₀, α, ?_, ?_, ?_, ?_, ?_⟩
    · rw [transVC_a₃, ha₁, ha₃]; linear_combination y₀ * h2
    · rw [transVC_a₄, ha₁]; linear_combination -hx₀ + (x₀ * W.a₂ + 2 * x₀ ^ 2) * h2
    · rw [transVC_a₆, ha₁, ha₃]; linear_combination -hy₀
    · rw [transVC_a₁, ha₁]; linear_combination α * h2
    · rw [transVC_a₂]; linear_combination -hα + α ^ 2 * h2
  · by_cases h3 : (3 : K) = 0
    · have hb₂ : W.b₂ = 0 := by
        have : W.b₂ ^ 2 = 0 := by
          have hc₄' : W.c₄ = W.b₂ ^ 2 - 24 * W.b₄ := rfl
          linear_combination hc₄ - hc₄' + 8 * W.b₄ * h3
        exact eq_zero_of_pow_eq_zero this
      have hb₄ : W.b₄ = 0 := by
        have : W.b₄ ^ 3 = 0 := by
          have hΔ' : W.Δ = -W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2 +
              9 * W.b₂ * W.b₄ * W.b₆ := rfl
          have h8 : (8 : K) ≠ 0 := by
            have : (8 : K) = 2 * 2 * 2 := by ring
            rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
          have hmul : 8 * W.b₄ ^ 3 = 0 := by
            linear_combination -hΔ + hΔ' - W.b₂ * W.b₈ * hb₂ - 9 * W.b₆ ^ 2 * h3 +
              3 * W.b₂ * W.b₄ * W.b₆ * h3
          exact (mul_eq_zero.mp hmul).resolve_left h8
        exact eq_zero_of_pow_eq_zero this
      have h4 : (4 : K) ≠ 0 := by
        have : (4 : K) = 2 * 2 := by ring
        rw [this]; exact mul_ne_zero h2 h2
      obtain ⟨x₀, hx₀⟩ := exists_cbrt_algClosed (-W.b₆ / 4)
      set y₀ := -(W.a₁ * x₀ + W.a₃) / 2
      set α := -W.a₁ / 2
      refine ⟨x₀, y₀, α, ?_, ?_, ?_, ?_, ?_⟩
      · rw [transVC_a₃]; simp only [y₀]; field_simp [h2]; ring
      · rw [transVC_a₄]
        have hmul : 2 * (W.a₄ + 2 * x₀ * W.a₂ - y₀ * W.a₁ + 3 * x₀ ^ 2) = 0 := by
          have : 2 * (W.a₄ + 2 * x₀ * W.a₂ - y₀ * W.a₁ + 3 * x₀ ^ 2) =
              W.b₄ + W.b₂ * x₀ + 6 * x₀ ^ 2 := by
            simp only [y₀, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
            field_simp [h2]; ring
          rw [this, hb₂, hb₄]
          linear_combination 2 * x₀ ^ 2 * h3
        exact (mul_eq_zero.mp hmul).resolve_left h2
      · rw [transVC_a₆]
        have hmul : 4 * (W.a₆ + x₀ * W.a₄ + x₀ ^ 2 * W.a₂ + x₀ ^ 3 - y₀ * W.a₃ -
            y₀ ^ 2 - x₀ * y₀ * W.a₁) = 0 := by
          have : 4 * (W.a₆ + x₀ * W.a₄ + x₀ ^ 2 * W.a₂ + x₀ ^ 3 - y₀ * W.a₃ -
              y₀ ^ 2 - x₀ * y₀ * W.a₁) =
              4 * x₀ ^ 3 + W.b₂ * x₀ ^ 2 + 2 * W.b₄ * x₀ + W.b₆ := by
            simp only [y₀, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
            field_simp [h2]; ring
          rw [this, hb₂, hb₄, hx₀]
          field_simp [h4]; ring
        exact (mul_eq_zero.mp hmul).resolve_left h4
      · rw [transVC_a₁]; simp only [α]; field_simp [h2]
      · rw [transVC_a₂]
        have hmul : 4 * (W.a₂ + 3 * x₀) = 4 * -(α ^ 2) := by
          have hb₂' : W.a₁ ^ 2 + 4 * W.a₂ = 0 := hb₂
          simp only [α]
          field_simp [h2]
          linear_combination hb₂' + 4 * x₀ * h3
        exact (mul_left_cancel₀ h4 hmul)
    · have h12 : (12 : K) ≠ 0 := by
        have : (12 : K) = 2 * 2 * 3 := by ring
        rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
      have h4 : (4 : K) ≠ 0 := by
        have : (4 : K) = 2 * 2 := by ring
        rw [this]; exact mul_ne_zero h2 h2
      have hc₆ : W.c₆ = 0 := by
        have hid : W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.Δ := by
          simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
            WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
          ring
        have : W.c₆ ^ 2 = 0 := by
          rw [hc₄, hΔ] at hid
          linear_combination -hid
        exact eq_zero_of_pow_eq_zero this
      have hb₄ : 24 * W.b₄ = W.b₂ ^ 2 := by
        have : W.b₂ ^ 2 - 24 * W.b₄ = 0 := hc₄
        linear_combination -this
      have hb₆ : 432 * W.b₆ = W.b₂ ^ 3 := by
        have : -W.b₂ ^ 3 + 36 * W.b₂ * W.b₄ - 216 * W.b₆ = 0 := hc₆
        linear_combination -2 * this + 3 * W.b₂ * hb₄
      set x₀ := -W.b₂ / 12
      set y₀ := -(W.a₁ * x₀ + W.a₃) / 2
      set α := -W.a₁ / 2
      refine ⟨x₀, y₀, α, ?_, ?_, ?_, ?_, ?_⟩
      · rw [transVC_a₃]; simp only [y₀]; field_simp [h2]; ring
      · rw [transVC_a₄]
        have hmul : 48 * (W.a₄ + 2 * x₀ * W.a₂ - y₀ * W.a₁ + 3 * x₀ ^ 2) = 0 := by
          have : 48 * (W.a₄ + 2 * x₀ * W.a₂ - y₀ * W.a₁ + 3 * x₀ ^ 2) =
              24 * (W.b₄ + W.b₂ * x₀ + 6 * x₀ ^ 2) := by
            simp only [y₀, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
            field_simp [h2]; ring
          rw [this]
          have hx₀' : 12 * x₀ = -W.b₂ := mul_div_cancel₀ (-W.b₂) h12
          have : 144 * (24 * (W.b₄ + W.b₂ * x₀ + 6 * x₀ ^ 2)) =
              144 * (24 * W.b₄) + 288 * W.b₂ * (12 * x₀) + 144 * (12 * x₀) ^ 2 := by ring
          have h0 : 144 * (24 * (W.b₄ + W.b₂ * x₀ + 6 * x₀ ^ 2)) = 0 := by
            rw [this, hx₀', hb₄]; ring
          have h144 : (144 : K) ≠ 0 := by
            have : (144 : K) = 12 * 12 := by ring
            rw [this]; exact mul_ne_zero h12 h12
          exact (mul_eq_zero.mp h0).resolve_left h144
        have h48 : (48 : K) ≠ 0 := by
          have : (48 : K) = 4 * 12 := by ring
          rw [this]; exact mul_ne_zero h4 h12
        exact (mul_eq_zero.mp hmul).resolve_left h48
      · rw [transVC_a₆]
        have hmul : 1728 * (W.a₆ + x₀ * W.a₄ + x₀ ^ 2 * W.a₂ + x₀ ^ 3 - y₀ * W.a₃ -
            y₀ ^ 2 - x₀ * y₀ * W.a₁) = 0 := by
          have : 1728 * (W.a₆ + x₀ * W.a₄ + x₀ ^ 2 * W.a₂ + x₀ ^ 3 - y₀ * W.a₃ -
              y₀ ^ 2 - x₀ * y₀ * W.a₁) =
              432 * (4 * x₀ ^ 3 + W.b₂ * x₀ ^ 2 + 2 * W.b₄ * x₀ + W.b₆) := by
            simp only [y₀, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
            field_simp [h2]; ring
          rw [this]
          have hx₀' : 12 * x₀ = -W.b₂ := mul_div_cancel₀ (-W.b₂) h12
          have h1728 : (1728 : K) ≠ 0 := by
            have : (1728 : K) = 12 * 12 * 12 := by ring
            rw [this]; exact mul_ne_zero (mul_ne_zero h12 h12) h12
          have h0 : 1728 * (432 * (4 * x₀ ^ 3 + W.b₂ * x₀ ^ 2 + 2 * W.b₄ * x₀ + W.b₆)) = 0 := by
            have hexp : 1728 * (432 * (4 * x₀ ^ 3 + W.b₂ * x₀ ^ 2 + 2 * W.b₄ * x₀ + W.b₆)) =
                1728 * (12 * x₀) ^ 3 + 5184 * W.b₂ * (12 * x₀) ^ 2 +
                5184 * (24 * W.b₄) * (12 * x₀) + 1728 * (432 * W.b₆) := by ring
            rw [hexp, hx₀', hb₄, hb₆]; ring
          exact (mul_eq_zero.mp h0).resolve_left h1728
        have h1728 : (1728 : K) ≠ 0 := by
          have : (1728 : K) = 12 * 12 * 12 := by ring
          rw [this]; exact mul_ne_zero (mul_ne_zero h12 h12) h12
        exact (mul_eq_zero.mp hmul).resolve_left h1728
      · rw [transVC_a₁]; simp only [α]; field_simp [h2]
      · rw [transVC_a₂]
        have hmul : 4 * (W.a₂ + 3 * x₀) = 4 * -(α ^ 2) := by
          simp only [x₀, α, WeierstrassCurve.b₂]
          field_simp [h2, h12]
          ring
        exact mul_left_cancel₀ h4 hmul

end SingularPoint

section FiniteFieldFrobenius

private lemma frobenius_fix_iff_mem_range (k : Type*) [Field k] [Fintype k]
    (K : Type*) [Field K] [Algebra k K] (x : K) :
    x ^ Fintype.card k = x ↔ ∃ c : k, algebraMap k K c = x := by
  constructor
  · intro hx
    set q := Fintype.card k
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    set P : K[X] := X ^ q - X
    have hPne : P ≠ 0 := by
      intro h0
      have h1 : P.coeff q = 0 := by rw [h0, coeff_zero]
      have h2 : P.coeff q = 1 := by
        simp only [P, coeff_sub, coeff_X_pow, coeff_X, show (1 : ℕ) ≠ q by omega, ite_true,
          ite_false, sub_zero]
      exact one_ne_zero (h2.symm.trans h1)
    have hdeg : P.natDegree ≤ q := by
      refine (natDegree_sub_le _ _).trans ?_
      simp only [natDegree_X_pow, natDegree_X]
      exact Nat.max_le.mpr ⟨le_rfl, by omega⟩
    set S : Finset K := Finset.univ.image (algebraMap k K)
    have hScard : S.card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap k K).injective, Finset.card_univ]
    have hSsub : S ⊆ P.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
      rcases Finset.mem_image.mp hz with ⟨c, _, rfl⟩
      rw [← map_pow, FiniteField.pow_card]
    have hcard_le : P.roots.toFinset.card ≤ S.card := by
      calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' P
        _ ≤ q := hdeg
        _ = S.card := hScard.symm
    have hSeq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hSsub hcard_le
    have hx_mem : x ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
      exact hx
    rw [← hSeq] at hx_mem
    rcases Finset.mem_image.mp hx_mem with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩
    rw [← map_pow, FiniteField.pow_card]

private lemma quad_degree_eq_two {k : Type*} [Field k] (a₁ a₂ : k) :
    (X ^ 2 + C a₁ * X - C a₂ : k[X]).degree = 2 := by
  have h1 : (X ^ 2 + C a₁ * X : k[X]).degree = 2 := by
    rw [degree_add_eq_left_of_degree_lt]
    · simp
    · rw [degree_X_pow]
      calc (C a₁ * X : k[X]).degree ≤ (C a₁).degree + X.degree := degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
        _ < (2 : WithBot ℕ) := by decide
  rw [sub_eq_add_neg, degree_add_eq_left_of_degree_lt]
  · exact h1
  · rw [h1, degree_neg]
    exact lt_of_le_of_lt degree_C_le (by decide)

private lemma splits_quad_iff_exists_root {k : Type*} [Field k] (a₁ a₂ : k) :
    (X ^ 2 + C a₁ * X - C a₂ : k[X]).Splits ↔ ∃ r : k, r ^ 2 + a₁ * r - a₂ = 0 := by
  set f : k[X] := X ^ 2 + C a₁ * X - C a₂
  have hf_deg : f.degree = 2 := quad_degree_eq_two a₁ a₂
  constructor
  · intro hsp
    obtain ⟨r, hr⟩ := hsp.exists_eval_eq_zero (by rw [hf_deg]; decide)
    simp only [f, eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X] at hr
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    set s := -a₁ - r
    have hfac : f = (X - C r) * (X - C s) := by
      have hr' : a₂ = r ^ 2 + a₁ * r := by linear_combination -hr
      have hmul : (X - C r) * (X - C s) =
          X ^ 2 + C (-(r + s)) * X + C (r * s) := by
        simp only [map_neg, map_add, map_mul]
        ring
      rw [hmul]
      have h1 : -(r + s) = a₁ := by simp only [s]; ring
      have h2 : r * s = -a₂ := by simp only [s, hr']; ring
      rw [h1, h2, map_neg, ← sub_eq_add_neg]
    rw [hfac]
    exact (Splits.X_sub_C r).mul (Splits.X_sub_C s)

end FiniteFieldFrobenius

section AbstractDVR

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {E : Type*} [Field E] [Algebra R E] [IsFractionRing R E]

private lemma singular_fiber_abstract
    [hfin : Fintype (IsLocalRing.ResidueField R)]
    (M : WeierstrassCurve E) [M.IsMinimal R]
    (hnotGood : ¬ M.HasGoodReduction R) :
    let k := IsLocalRing.ResidueField R
    let D := M.reduction R
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    let F := Affine.Point.map (W' := D.toAffine)
      (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
    if M.HasMultiplicativeReduction R then
      ∃ e : Y ≃+ Additive (AlgebraicClosure k)ˣ, ∀ P : Y,
        e (F P) = (if M.HasSplitMultiplicativeReduction R then (Nat.card k : ℤ)
          else -(Nat.card k : ℤ)) • e P
    else Nonempty (Y ≃+ AlgebraicClosure k) := by
  set k := IsLocalRing.ResidueField R
  set D := M.reduction R
  set K := AlgebraicClosure k
  have hΔ : D.Δ = 0 := by
    have hnotEll : ¬ D.IsElliptic := by
      rwa [← WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R]
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, not_not] at hnotEll
    exact hnotEll
  dsimp only
  by_cases hMult : M.HasMultiplicativeReduction R
  · rw [if_pos hMult]
    have hc₄ : D.c₄ ≠ 0 := by
      have hval1 := hMult.multiplicativeReduction
      rw [← WeierstrassCurve.integralModel_c₄_eq R M] at hval1
      have hnotmem : (M.integralModel R).c₄ ∉ IsLocalRing.maximalIdeal R := by
        intro hmem
        have hlt :=
          (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
            (K := E) (IsDiscreteValuationRing.maximalIdeal R) (M.integralModel R).c₄).mpr hmem
        exact lt_irrefl 1 (hval1 ▸ hlt)
      change ((M.integralModel R).map (IsLocalRing.residue R)).c₄ ≠ 0
      rw [WeierstrassCurve.map_c₄, ne_eq, IsLocalRing.residue_eq_zero_iff]
      exact hnotmem
    set x₀ : k := (18 * D.b₆ - D.b₂ * D.b₄) / D.c₄
    obtain ⟨y₀, ha₃, ha₄, ha₆, hdisc⟩ := exists_node_in_base D hΔ hc₄
    set D' : WeierstrassCurve k := transVC x₀ y₀ • D
    set DK : WeierstrassCurve K := D.baseChange K
    set D'K : WeierstrassCurve K := transVC (algebraMap k K x₀) (algebraMap k K y₀) • DK
    have hD'K_eq : D'K = D'.baseChange K := by
      change transVC (algebraMap k K x₀) (algebraMap k K y₀) • D.map (algebraMap k K) =
        (transVC x₀ y₀ • D).map (algebraMap k K)
      rw [← WeierstrassCurve.map_variableChange]
      congr 1
      ext <;> simp [transVC, WeierstrassCurve.VariableChange.map]
    have hDK_a₁ : D'K.a₁ = algebraMap k K D'.a₁ := by rw [hD'K_eq]; rfl
    have hDK_a₂ : D'K.a₂ = algebraMap k K D'.a₂ := by rw [hD'K_eq]; rfl
    have hDK_a₃ : D'K.a₃ = 0 := by rw [hD'K_eq]; change algebraMap k K D'.a₃ = 0; rw [ha₃, map_zero]
    have hDK_a₄ : D'K.a₄ = 0 := by rw [hD'K_eq]; change algebraMap k K D'.a₄ = 0; rw [ha₄, map_zero]
    have hDK_a₆ : D'K.a₆ = 0 := by rw [hD'K_eq]; change algebraMap k K D'.a₆ = 0; rw [ha₆, map_zero]
    have hdegK : (X ^ 2 + C D'K.a₁ * X - C D'K.a₂ : K[X]).degree ≠ 0 := by
      rw [quad_degree_eq_two]; decide
    obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (X ^ 2 + C D'K.a₁ * X - C D'K.a₂) hdegK
    simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X] at hα_root
    set β : K := -D'K.a₁ - α
    have hαβ_sum : D'K.a₁ = -(α + β) := by simp only [β]; ring
    have hαβ_prod : D'K.a₂ = -(α * β) := by simp only [β]; linear_combination -hα_root
    have hα_ne_β : α ≠ β := by
      intro hEq
      have h0 : D'K.a₁ ^ 2 + 4 * D'K.a₂ = 0 := by
        rw [hαβ_sum, hαβ_prod, hEq]; ring
      rw [hDK_a₁, hDK_a₂] at h0
      have h0' : algebraMap k K (D'.a₁ ^ 2 + 4 * D'.a₂) = 0 := by
        simpa only [map_add, map_pow, map_mul, map_ofNat] using h0
      exact hdisc ((map_eq_zero_iff (algebraMap k K) (algebraMap k K).injective).mp h0')
    have hsplit_iff : M.HasSplitMultiplicativeReduction R ↔
        (X ^ 2 + C D'.a₁ * X - C D'.a₂ : k[X]).Splits := by
      rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
      have hpoly_eq :
          Polynomial.map (algebraMap R k)
            (C (M.integralModel R).c₄ * X ^ 2 +
              C ((M.integralModel R).a₁ * (M.integralModel R).c₄) * X -
              C (54 * (M.integralModel R).b₆ - 3 * (M.integralModel R).b₂ * (M.integralModel R).b₄ +
                (M.integralModel R).a₂ * (M.integralModel R).c₄)) =
          C D.c₄ * (X ^ 2 + C D'.a₁ * X - C D'.a₂) := by
        have hres : algebraMap R k = IsLocalRing.residue R := rfl
        rw [hres]
        simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_C, Polynomial.map_X, map_sub, map_add, map_mul, map_ofNat]
        have hDa₁ : IsLocalRing.residue R (M.integralModel R).a₁ = D.a₁ := rfl
        have hDa₂ : IsLocalRing.residue R (M.integralModel R).a₂ = D.a₂ := rfl
        have hDb₂ : IsLocalRing.residue R (M.integralModel R).b₂ = D.b₂ := by
          change IsLocalRing.residue R _ = ((M.integralModel R).map (IsLocalRing.residue R)).b₂
          rw [WeierstrassCurve.map_b₂]
        have hDb₄ : IsLocalRing.residue R (M.integralModel R).b₄ = D.b₄ := by
          change IsLocalRing.residue R _ = ((M.integralModel R).map (IsLocalRing.residue R)).b₄
          rw [WeierstrassCurve.map_b₄]
        have hDb₆ : IsLocalRing.residue R (M.integralModel R).b₆ = D.b₆ := by
          change IsLocalRing.residue R _ = ((M.integralModel R).map (IsLocalRing.residue R)).b₆
          rw [WeierstrassCurve.map_b₆]
        have hDc₄ : IsLocalRing.residue R (M.integralModel R).c₄ = D.c₄ := by
          change IsLocalRing.residue R _ = ((M.integralModel R).map (IsLocalRing.residue R)).c₄
          rw [WeierstrassCurve.map_c₄]
        rw [hDa₁, hDa₂, hDb₂, hDb₄, hDb₆, hDc₄]
        have hD'a₁ : D'.a₁ = D.a₁ := transVC_a₁ D x₀ y₀
        have hD'a₂ : D.c₄ * D'.a₂ = 54 * D.b₆ - 3 * D.b₂ * D.b₄ + D.a₂ * D.c₄ := by
          rw [transVC_a₂ D x₀ y₀]
          simp only [x₀]
          field_simp [hc₄]
          ring
        rw [mul_sub, mul_add, ← mul_assoc, ← C_mul (a := D.c₄) (b := D'.a₂), hD'a₂, hD'a₁]
        simp only [Polynomial.map_ofNat, C_add, C_sub, C_mul, C_ofNat]
        ring
      constructor
      · rintro ⟨_, hsp⟩
        have hqne : (X ^ 2 + C D'.a₁ * X - C D'.a₂ : k[X]) ≠ 0 := by
          intro h0
          have := congrArg Polynomial.degree h0
          rw [quad_degree_eq_two, degree_zero] at this
          exact absurd this (by decide)
        exact Splits.of_dvd (hpoly_eq ▸ hsp) (mul_ne_zero (C_ne_zero.mpr hc₄) hqne) (dvd_mul_left _ _)
      · intro hsp
        exact ⟨hMult, hpoly_eq.symm ▸ (Splits.C D.c₄).mul hsp⟩
    set φ : K →ₐ[k] K := FiniteField.frobeniusAlgHom k K
    have hφ_apply : ∀ z : K, φ z = z ^ Fintype.card k := fun _ => rfl
    have hφ_root : φ α = α ∨ φ α = β := by
      have h0 : φ (α ^ 2 + D'K.a₁ * α - D'K.a₂) = 0 := by rw [hα_root, map_zero]
      simp only [map_sub, map_add, map_pow, map_mul, hDK_a₁, hDK_a₂, AlgHom.commutes] at h0
      have hfac : (φ α - α) * (φ α - β) = 0 := by
        have hα' : α ^ 2 + algebraMap k K D'.a₁ * α - algebraMap k K D'.a₂ = 0 := by
          rwa [← hDK_a₁, ← hDK_a₂]
        have hsum' : α + β = -algebraMap k K D'.a₁ := by
          rw [← hDK_a₁, hαβ_sum, neg_neg]
        clear_value β
        linear_combination h0 - hα' - (φ α - α) * hsum'
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
    have hφ_sum : φ α + φ β = α + β := by
      rw [← map_add]
      have : α + β = algebraMap k K (-D'.a₁) := by
        rw [map_neg, ← hDK_a₁, hαβ_sum, neg_neg]
      rw [this, AlgHom.commutes]
    have hφ_action :
        (M.HasSplitMultiplicativeReduction R → φ α = α ∧ φ β = β) ∧
        (¬ M.HasSplitMultiplicativeReduction R → φ α = β ∧ φ β = α) := by
      constructor
      · intro hSplit
        rw [hsplit_iff, splits_quad_iff_exists_root] at hSplit
        rcases hSplit with ⟨r, hr⟩
        have hrK : (algebraMap k K r) ^ 2 + D'K.a₁ * (algebraMap k K r) - D'K.a₂ = 0 := by
          have := congrArg (algebraMap k K) hr
          simpa only [map_sub, map_add, map_pow, map_mul, map_zero, ← hDK_a₁, ← hDK_a₂] using this
        have hfac : (algebraMap k K r - α) * (algebraMap k K r - β) = 0 := by
          rw [hαβ_sum, hαβ_prod] at hrK
          linear_combination hrK
        rcases mul_eq_zero.mp hfac with h1 | h2
        · have hα_eq : α = algebraMap k K r := (sub_eq_zero.mp h1).symm
          have hφα : φ α = α := by rw [hα_eq, AlgHom.commutes]
          exact ⟨hφα, by linear_combination hφ_sum - hφα⟩
        · have hβ_eq : β = algebraMap k K r := (sub_eq_zero.mp h2).symm
          have hφβ : φ β = β := by rw [hβ_eq, AlgHom.commutes]
          exact ⟨by linear_combination hφ_sum - hφβ, hφβ⟩
      · intro hNotSplit
        have hφα_ne : φ α ≠ α := by
          intro hφα
          apply hNotSplit
          rw [hsplit_iff, splits_quad_iff_exists_root]
          obtain ⟨c, hc⟩ := (frobenius_fix_iff_mem_range k K α).mp (by rwa [← hφ_apply])
          refine ⟨c, ?_⟩
          apply (algebraMap k K).injective
          simpa only [map_sub, map_add, map_pow, map_mul, map_zero, hc, ← hDK_a₁, ← hDK_a₂] using hα_root
        have hφα : φ α = β := hφ_root.resolve_left hφα_ne
        exact ⟨hφα, by linear_combination hφ_sum - hφα⟩
    set τ₁ : DK.toAffine.Point ≃+ D'K.toAffine.Point :=
      translationEquiv DK (algebraMap k K x₀) (algebraMap k K y₀)
    set eN : D'K.toAffine.Point ≃+ Additive Kˣ :=
      nodalEquiv hαβ_sum hαβ_prod hDK_a₃ hDK_a₄ hDK_a₆ hα_ne_β
    refine ⟨τ₁.trans eN, ?_⟩
    intro P
    have hcard : Nat.card k = Fintype.card k := Nat.card_eq_fintype_card
    cases P with
    | zero =>
      have hF0 : Affine.Point.map (W' := D.toAffine) φ (0 : DK.toAffine.Point) = 0 :=
        Affine.Point.map_zero φ
      change (τ₁.trans eN) (Affine.Point.map (W' := D.toAffine) φ 0) =
        _ • (τ₁.trans eN) 0
      rw [hF0, map_zero, smul_zero]
    | some x y h =>
      have hφh : DK.toAffine.Nonsingular (φ x) (φ y) :=
        (D.toAffine.baseChange_nonsingular φ.injective x y).mpr h
      have hFsome : Affine.Point.map (W' := D.toAffine) φ (.some x y h) =
          .some (φ x) (φ y) hφh := rfl
      have h1 : D'K.toAffine.Nonsingular (x - algebraMap k K x₀) (y - algebraMap k K y₀) :=
        (transVC_nonsingular DK (algebraMap k K x₀) (algebraMap k K y₀) x y).mpr h
      have h2 : D'K.toAffine.Nonsingular (φ x - algebraMap k K x₀) (φ y - algebraMap k K y₀) :=
        (transVC_nonsingular DK (algebraMap k K x₀) (algebraMap k K y₀) (φ x) (φ y)).mpr hφh
      have heP : (τ₁.trans eN) (.some x y h) =
          eN (.some (x - algebraMap k K x₀) (y - algebraMap k K y₀) h1) := rfl
      have heFP : (τ₁.trans eN)
          (Affine.Point.map (W' := D.toAffine) φ (.some x y h)) =
          eN (.some (φ x - algebraMap k K x₀) (φ y - algebraMap k K y₀) h2) := by
        rw [hFsome]; rfl
      have hφ_map : ∀ f : K →ₐ[k] K, f = φ →
          (τ₁.trans eN) (Affine.Point.map (W' := D.toAffine) f (.some x y h)) =
          eN (.some (φ x - algebraMap k K x₀) (φ y - algebraMap k K y₀) h2) := by
        rintro _ rfl; exact heFP
      refine Eq.trans (hφ_map _ ?_) (Eq.trans ?_ (congrArg _ heP.symm))
      · ext z
        change z ^ _ = z ^ _
        congr 1
        congr 1
        exact Subsingleton.elim _ _
      set X₁ := x - algebraMap k K x₀
      set Y₁ := y - algebraMap k K y₀
      have hφX₁ : φ X₁ = φ x - algebraMap k K x₀ := by
        simp only [X₁, map_sub, AlgHom.commutes]
      have hφY₁ : φ Y₁ = φ y - algebraMap k K y₀ := by
        simp only [Y₁, map_sub, AlgHom.commutes]
      split_ifs with hSplit
      · obtain ⟨hφα, hφβ⟩ := hφ_action.1 hSplit
        apply Additive.toMul.injective
        ext
        rw [hcard, toMul_zsmul, zpow_natCast]
        simp only [eN, nodalEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, toMul_ofMul,
          Units.val_pow_eq_pow_val, Units.val_mk0, ← hφX₁, ← hφY₁]
        change (φ Y₁ - α * φ X₁) / (φ Y₁ - β * φ X₁) =
          ((Y₁ - α * X₁) / (Y₁ - β * X₁)) ^ Fintype.card k
        simp only [← hφ_apply, map_div₀, map_sub, map_mul, hφα, hφβ]
      · obtain ⟨hφα, hφβ⟩ := hφ_action.2 hSplit
        apply Additive.toMul.injective
        ext
        rw [hcard, toMul_zsmul, zpow_neg, zpow_natCast]
        simp only [eN, nodalEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, toMul_ofMul,
          Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0, ← hφX₁, ← hφY₁]
        change (φ Y₁ - α * φ X₁) / (φ Y₁ - β * φ X₁) =
          (((Y₁ - α * X₁) / (Y₁ - β * X₁)) ^ Fintype.card k)⁻¹
        simp only [← hφ_apply, map_div₀, map_sub, map_mul, hφα, hφβ, inv_div]
  · rw [if_neg hMult]
    have hAdd : M.HasAdditiveReduction R := by
      rcases WeierstrassCurve.hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
          (R := R) (W := M) with h1 | h2 | h3
      · exact (hnotGood h1).elim
      · exact (hMult h2).elim
      · exact h3
    have hc₄ : D.c₄ = 0 := by
      have hlt := hAdd.additiveReduction
      rw [← WeierstrassCurve.integralModel_c₄_eq R M] at hlt
      have hmem : (M.integralModel R).c₄ ∈ IsLocalRing.maximalIdeal R :=
        (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
          (K := E) (IsDiscreteValuationRing.maximalIdeal R) (M.integralModel R).c₄).mp hlt
      change ((M.integralModel R).map (IsLocalRing.residue R)).c₄ = 0
      rw [WeierstrassCurve.map_c₄, IsLocalRing.residue_eq_zero_iff]
      exact hmem
    set DK : WeierstrassCurve K := D.baseChange K
    have hΔK : DK.Δ = 0 := by
      change (D.map (algebraMap k K)).Δ = 0
      rw [WeierstrassCurve.map_Δ, hΔ, map_zero]
    have hc₄K : DK.c₄ = 0 := by
      change (D.map (algebraMap k K)).c₄ = 0
      rw [WeierstrassCurve.map_c₄, hc₄, map_zero]
    obtain ⟨x₀, y₀, α, ha₃, ha₄, ha₆, ha₁, ha₂⟩ := exists_cusp_in_algClosed DK hΔK hc₄K
    exact ⟨(translationEquiv DK x₀ y₀).trans (cuspidalEquiv ha₁ ha₂ ha₃ ha₄ ha₆)⟩

end AbstractDVR

end HasseWeilSingularFiber

open HasseWeilSingularFiber in
theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1.H4 := by
  intro v _ M _
  exact singular_fiber_abstract (v.adicCompletionIntegers ℚ) M
