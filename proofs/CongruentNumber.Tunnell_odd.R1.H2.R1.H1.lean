import OMAReductions.R_CongruentNumber_Tunnell_odd_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `CongruentNumber.Tunnell_odd.R1.H2.R1.H1`

Decomposes every nonzero `n : ℕ` as `b ^ 2 * d` with `Squarefree d` and `b ≠ 0`
(`Nat.sq_mul_squarefree`), exhibiting the congruent-number curve `E_n : y² = x³ - n²x` as the
pure scaling variable change `C = ⟨b⁻¹, 0, 0, 0⟩` of `E_d : y² = x³ - d²x`:
1. Constructs the explicit `AddEquiv` `E_n.toAffine.Point ≃+ E_d.toAffine.Point` sending
   `(x, y) ↦ (b⁻² x, b⁻³ y)`.
2. Proves `E_n.LFunction = E_d.LFunction` place-by-place: two minimal models of isomorphic curves
   over `ℚ_v` have equal discriminant valuation; at good-reduction places they differ by an
   `R`-integral variable change (giving equal residue point counts), and at bad-reduction places
   the invariant identity `c₄³ = 1728 Δ` rules out multiplicative reduction so both local
   polynomials equal `1`.
-/

namespace TunnellOddH1

open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing

private lemma card_point_variableChange {k : Type*} [CommRing k] [Nontrivial k]
    (C : VariableChange k) (W : WeierstrassCurve k) [W.IsElliptic] :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let fx (D : VariableChange k) (x : k) := x * D.u ^ 2 + D.r
  let fy (D : VariableChange k) (x y : k) := y * D.u ^ 3 + x * D.s * D.u ^ 2 + D.t
  have hix : ∀ (D : VariableChange k) x, fx D⁻¹ (fx D x) = x := fun D x => by
    simp only [fx, VariableChange.inv_def]; linear_combination x * pow_mul_pow_eq_one 2 D.u.mul_inv
  have hiy : ∀ (D : VariableChange k) x y, fy D⁻¹ (fx D x) (fy D x y) = y := fun D x y => by
    simp only [fx, fy, VariableChange.inv_def]; linear_combination y * pow_mul_pow_eq_one 3 D.u.mul_inv
  have hns : ∀ (D : VariableChange k) (V : WeierstrassCurve k) [V.IsElliptic] x y,
      (D • V).toAffine.Nonsingular x y → V.toAffine.Nonsingular (fx D x) (fy D x y) := by
    intro D V _ x y h
    have : (D • V).toAffine.IsElliptic := inferInstanceAs (D • V).IsElliptic
    have : V.toAffine.IsElliptic := inferInstanceAs V.IsElliptic
    have heq := Affine.equation_iff_nonsingular.mpr h
    let T (a b : k) : VariableChange k := ⟨1, a, 0, b⟩
    let S : VariableChange k := ⟨D.u, 0, D.s, 0⟩
    have hm : T x y * D = S * T (fx D x) (fy D x y) := by
      ext <;> simp [T, S, fx, fy, VariableChange.mul_def]
    rw [Affine.equation_iff_variableChange, Affine.equation_zero] at heq
    change (T x y • (D • V)).a₆ = 0 at heq
    rw [← mul_smul, hm, mul_smul] at heq
    have ha6 : (S • (T (fx D x) (fy D x y) • V)).a₆ =
        (D.u⁻¹ ^ 6 : kˣ) * (T (fx D x) (fy D x y) • V).a₆ := by
      simp [S, variableChange_a₆]
    rw [ha6, Units.mul_right_eq_zero] at heq
    exact Affine.equation_iff_nonsingular.mp <|
      (Affine.equation_iff_variableChange (W := V.toAffine) _ _).mpr (Affine.equation_zero.mpr heq)
  exact Nat.card_congr
    { toFun := fun | .zero => .zero | .some x y h => .some (fx C x) (fy C x y) (hns C W x y h)
      invFun := fun
        | .zero => .zero
        | .some x y h => .some (fx C⁻¹ x) (fy C⁻¹ x y)
            (hns C⁻¹ (C • W) x y (by rwa [inv_smul_smul]))
      left_inv := by rintro (_ | ⟨x, y, h⟩) <;> simp [hix, hiy]
      right_inv := by
        rintro (_ | ⟨x, y, h⟩)
        · rfl
        · have hx := hix C⁻¹ x; have hy := hiy C⁻¹ x y; rw [inv_inv] at hx hy; simp [hx, hy] }

private lemma exists_variableChange_of_unit_Δ {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W₁ W₂ : WeierstrassCurve R) (D : VariableChange K) (hD : D • (W₁⁄K) = W₂⁄K)
    (hΔ₁ : (maximalIdeal R).valuation K (algebraMap R K W₁.Δ) = 1)
    (hΔ₂ : (maximalIdeal R).valuation K (algebraMap R K W₂.Δ) = 1) :
    ∃ DR : VariableChange R, DR • W₁ = W₂ := by
  set v := (maximalIdeal R).valuation K
  have hle : ∀ r : R, v (algebraMap R K r) ≤ 1 := (maximalIdeal R).valuation_le_one
  have hm : ∀ {a b : K} {M}, v a ≤ 1 → v b ≤ M → v (a * b) ≤ M := fun ha hb => by
    rw [map_mul]; exact (mul_le_mul' ha hb).trans (by rw [one_mul])
  have ha : ∀ {a b : K} {M}, v a ≤ M → v b ≤ M → v (a + b) ≤ M :=
    fun x y => (v.map_add _ _).trans (max_le x y)
  have hs' : ∀ {a b : K} {M}, v a ≤ M → v b ≤ M → v (a - b) ≤ M :=
    fun x y => (v.map_sub _ _).trans (max_le x y)
  have hpow : ∀ {x : K} {n : ℕ}, 1 ≤ n → v (x ^ (n + 1)) ≤ max 1 (v x ^ n) → v x ≤ 1 := by
    intro x n hn h; by_contra hgt; push Not at hgt
    have hlt : max 1 (v x ^ n) < v x ^ (n + 1) := max_lt (one_lt_pow₀ hgt (by omega))
      (by rw [pow_succ]; exact lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans hgt) n) hgt)
    exact not_le_of_gt hlt (by rwa [map_pow] at h)
  have hu : v (D.u : K) = 1 := by
    have h12 : v (D.u : K)⁻¹ ^ 12 = 1 := by
      have h := congrArg (fun W : WeierstrassCurve K => v W.Δ) hD
      simpa [variableChange_Δ, baseChange, map_Δ, Units.val_inv_eq_inv_val, hΔ₁, hΔ₂] using h
    have h1 : v (D.u : K)⁻¹ = 1 := by
      rcases lt_trichotomy (v (D.u : K)⁻¹) 1 with hlt | heq | hgt
      · exact absurd h12 (pow_lt_one₀ zero_le hlt (by decide) : v (D.u : K)⁻¹ ^ 12 < 1).ne
      · exact heq
      · exact absurd h12 (one_lt_pow₀ hgt (by decide)).ne'
    have hmul : v (D.u : K) * v (D.u : K)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ D.u.ne_zero, map_one]
    rwa [h1, mul_one] at hmul
  have hup : ∀ n : ℕ, v ((D.u : K) ^ n) ≤ 1 := fun n => by rw [map_pow, hu, one_pow]
  have hr : v D.r ≤ 1 := by
    apply hpow (n := 3) (by decide)
    have h6 := congrArg WeierstrassCurve.b₆ hD; rw [variableChange_b₆] at h6
    have h8 := congrArg WeierstrassCurve.b₈ hD; rw [variableChange_b₈] at h8
    have hr4 : D.r ^ 4 = (D.u : K) ^ 6 * (W₂⁄K).b₆ * D.r - (D.u : K) ^ 8 * (W₂⁄K).b₈ +
        (W₁⁄K).b₄ * D.r ^ 2 + 2 * ((W₁⁄K).b₆ * D.r) + (W₁⁄K).b₈ := by
      linear_combination D.r * ((D.u : K) ^ 6) * h6 - ((D.u : K) ^ 8) * h8 +
        ((W₁⁄K).b₈ + 3 * D.r * (W₁⁄K).b₆ + 3 * D.r ^ 2 * (W₁⁄K).b₄ + D.r ^ 3 * (W₁⁄K).b₂ +
          3 * D.r ^ 4) * pow_mul_pow_eq_one 8 D.u.mul_inv -
        D.r * ((W₁⁄K).b₆ + 2 * D.r * (W₁⁄K).b₄ + D.r ^ 2 * (W₁⁄K).b₂ + 4 * D.r ^ 3) *
          pow_mul_pow_eq_one 6 D.u.mul_inv
    rw [hr4]
    have hM1 : (1 : WithZero (Multiplicative ℤ)) ≤ max 1 (v D.r ^ 3) := le_max_left _ _
    have hMr : v D.r ≤ max 1 (v D.r ^ 3) := by
      rcases le_or_gt (v D.r) 1 with h | h
      · exact h.trans hM1
      · exact (le_self_pow₀ h.le (by decide)).trans (le_max_right _ _)
    have hMr2 : v (D.r ^ 2) ≤ max 1 (v D.r ^ 3) := by
      rw [map_pow]; rcases le_or_gt (v D.r) 1 with h | h
      · exact (pow_le_one₀ zero_le h).trans hM1
      · exact (pow_le_pow_right₀ h.le (by decide)).trans (le_max_right _ _)
    exact ha (ha (ha (hs' (hm (hm (hup 6) (by simpa [baseChange] using hle W₂.b₆)) hMr)
      (le_trans (hm (hup 8) (by simpa [baseChange] using hle W₂.b₈)) hM1))
      (hm (by simpa [baseChange] using hle W₁.b₄) hMr2))
      (hm (by simpa [map_ofNat] using hle 2) (hm (by simpa [baseChange] using hle W₁.b₆) hMr)))
      (le_trans (by simpa [baseChange] using hle W₁.b₈) hM1)
  have hrp : ∀ n : ℕ, v (D.r ^ n) ≤ 1 := fun n => by rw [map_pow]; exact pow_le_one₀ zero_le hr
  have hs : v D.s ≤ 1 := by
    apply hpow (n := 1) (by decide)
    have h := congrArg WeierstrassCurve.a₂ hD; rw [variableChange_a₂] at h
    have ha2 : D.s ^ 2 = (W₁⁄K).a₂ - (W₁⁄K).a₁ * D.s + 3 * D.r - (D.u : K) ^ 2 * (W₂⁄K).a₂ := by
      linear_combination -((D.u : K) ^ 2) * h +
        ((W₁⁄K).a₂ - D.s * (W₁⁄K).a₁ + 3 * D.r - D.s ^ 2) * pow_mul_pow_eq_one 2 D.u.mul_inv
    rw [ha2, pow_one]
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ max 1 (v D.s) := le_max_left _ _
    exact hs' (ha (hs' (le_trans (hle W₁.a₂) h1) (hm (hle W₁.a₁) (le_max_right _ _)))
      (le_trans (hm (by simpa [map_ofNat] using hle 3) hr) h1))
      (le_trans (hm (hup 2) (hle W₂.a₂)) h1)
  have ht : v D.t ≤ 1 := by
    apply hpow (n := 1) (by decide)
    have h := congrArg WeierstrassCurve.a₆ hD; rw [variableChange_a₆] at h
    have ha6 : D.t ^ 2 = (W₁⁄K).a₆ + D.r * (W₁⁄K).a₄ + D.r ^ 2 * (W₁⁄K).a₂ + D.r ^ 3 -
        (W₁⁄K).a₃ * D.t - D.r * ((W₁⁄K).a₁ * D.t) - (D.u : K) ^ 6 * (W₂⁄K).a₆ := by
      linear_combination -((D.u : K) ^ 6) * h +
        ((W₁⁄K).a₆ + D.r * (W₁⁄K).a₄ + D.r ^ 2 * (W₁⁄K).a₂ + D.r ^ 3 - D.t * (W₁⁄K).a₃ - D.t ^ 2 -
          D.r * D.t * (W₁⁄K).a₁) * pow_mul_pow_eq_one 6 D.u.mul_inv
    rw [ha6, pow_one]
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ max 1 (v D.t) := le_max_left _ _
    exact hs' (hs' (hs' (ha (ha (ha (le_trans (hle W₁.a₆) h1) (le_trans (hm hr (hle W₁.a₄)) h1))
      (le_trans (hm (hrp 2) (hle W₁.a₂)) h1)) (le_trans (hrp 3) h1))
      (hm (hle W₁.a₃) (le_max_right _ _))) (hm hr (hm (hle W₁.a₁) (le_max_right _ _))))
      (le_trans (hm (hup 6) (hle W₂.a₆)) h1)
  obtain ⟨uR, huR⟩ := exists_lift_of_le_one hu.le
  obtain ⟨uR', huR'⟩ := exists_lift_of_le_one (show v (D.u : K)⁻¹ ≤ 1 by rw [map_inv₀, hu, inv_one])
  obtain ⟨rR, hrR⟩ := exists_lift_of_le_one hr
  obtain ⟨sR, hsR⟩ := exists_lift_of_le_one hs
  obtain ⟨tR, htR⟩ := exists_lift_of_le_one ht
  have hinj := IsFractionRing.injective R K
  let uU : Rˣ := ⟨uR, uR',
    hinj (by rw [map_mul, huR, huR', mul_inv_cancel₀ D.u.ne_zero, map_one]),
    hinj (by rw [map_mul, huR', huR, inv_mul_cancel₀ D.u.ne_zero, map_one])⟩
  refine ⟨⟨uU, rR, sR, tR⟩, ?_⟩
  have hK : ((VariableChange.mk uU rR sR tR • W₁)⁄K) = W₂⁄K := by
    rw [baseChange, ← map_variableChange,
      show (VariableChange.mk uU rR sR tR).map (algebraMap R K) = D by
        ext <;> simp [VariableChange.map, uU, huR, hrR, hsR, htR]]
    exact hD
  ext
  · exact hinj (congrArg WeierstrassCurve.a₁ hK)
  · exact hinj (congrArg WeierstrassCurve.a₂ hK)
  · exact hinj (congrArg WeierstrassCurve.a₃ hK)
  · exact hinj (congrArg WeierstrassCurve.a₄ hK)
  · exact hinj (congrArg WeierstrassCurve.a₆ hK)

private lemma localPolynomial_eq_of_c4_cube {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W₁ W₂ : WeierstrassCurve K) (C : VariableChange K) (hC : C • W₂ = W₁)
    (hc4 : W₂.c₄ ^ 3 = 1728 * W₂.Δ) :
    W₁.localPolynomial R = W₂.localPolynomial R := by
  let D₁ : VariableChange K := (W₁.exists_isMinimal R).choose
  let D₂ : VariableChange K := (W₂.exists_isMinimal R).choose
  let M₁ : WeierstrassCurve K := W₁.minimal R
  let M₂ : WeierstrassCurve K := W₂.minimal R
  let D : VariableChange K := D₂ * C⁻¹ * D₁⁻¹
  have hD : D • M₁ = M₂ := by
    change (D₂ * C⁻¹ * D₁⁻¹) • (D₁ • W₁) = D₂ • W₂
    rw [mul_smul, mul_smul, inv_smul_smul, ← hC, inv_smul_smul]
  have hval_le : ∀ {A B : WeierstrassCurve K} [IsMinimal R A] [IsIntegral R B]
      (E : VariableChange K), E • A = B →
      (maximalIdeal R).valuation K B.Δ ≤ (maximalIdeal R).valuation K A.Δ := by
    intro A B _ _ E hE
    have hmax := (inferInstance : IsMinimal R A).val_Δ_maximal
    by_contra hlt; push Not at hlt
    have hle : valuation_Δ_aux R ((1 : VariableChange K) • A) ≤ valuation_Δ_aux R (E • A) := by
      change (valuation_Δ_aux R ((1 : VariableChange K) • A) : WithZero (Multiplicative ℤ)) ≤
        (valuation_Δ_aux R (E • A) : WithZero (Multiplicative ℤ))
      rw [one_smul, hE, valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral]
      exact hlt.le
    have hge := hmax.2 (by dsimp only; rwa [hE]) hle
    change (valuation_Δ_aux R (E • A) : WithZero (Multiplicative ℤ)) ≤
      (valuation_Δ_aux R ((1 : VariableChange K) • A) : WithZero (Multiplicative ℤ)) at hge
    rw [one_smul, hE, valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at hge
    exact not_le_of_gt hlt hge
  have hΔ_eq : (maximalIdeal R).valuation K M₁.Δ = (maximalIdeal R).valuation K M₂.Δ :=
    le_antisymm (hval_le D⁻¹ (by rw [← hD, inv_smul_smul])) (hval_le D hD)
  have hgood_iff : M₁.HasGoodReduction R ↔ M₂.HasGoodReduction R := by
    rw [hasGoodReduction_iff, hasGoodReduction_iff, hΔ_eq]
    exact ⟨fun h => ⟨inferInstance, h.2⟩, fun h => ⟨inferInstance, h.2⟩⟩
  have hc4_smul : ∀ (X : VariableChange K), (X • W₂).c₄ ^ 3 = 1728 * (X • W₂).Δ := by
    intro X
    rw [variableChange_c₄, variableChange_Δ, Units.val_inv_eq_inv_val, mul_pow, ← pow_mul]
    linear_combination (X.u : K)⁻¹ ^ 12 * hc4
  have hno_mult : ∀ {M : WeierstrassCurve K} [IsMinimal R M],
      M.c₄ ^ 3 = 1728 * M.Δ → ¬ M.HasMultiplicativeReduction R := by
    intro M _ hrel hm
    have h1 : (maximalIdeal R).valuation K (M.c₄ ^ 3) = 1 := by
      rw [map_pow, hm.multiplicativeReduction, one_pow]
    have h2 : (maximalIdeal R).valuation K (1728 * M.Δ) ≤ (maximalIdeal R).valuation K M.Δ := by
      rw [map_mul, ← map_ofNat (algebraMap R K) 1728]
      exact (mul_le_mul' ((maximalIdeal R).valuation_le_one 1728) le_rfl).trans (by rw [one_mul])
    rw [hrel] at h1
    exact not_lt_of_ge (h1 ▸ h2) hm.badReduction
  unfold WeierstrassCurve.localPolynomial
  by_cases hg : M₁.HasGoodReduction R
  · have hg₂ : M₂.HasGoodReduction R := hgood_iff.mp hg
    obtain ⟨DR, hDR⟩ := exists_variableChange_of_unit_Δ (M₁.integralModel R) (M₂.integralModel R) D
      (by rw [baseChange_integralModel_eq, baseChange_integralModel_eq, hD])
      (by rw [integralModel_Δ_eq]; exact hg.goodReduction)
      (by rw [integralModel_Δ_eq]; exact hg₂.goodReduction)
    have hred : (DR.map (IsLocalRing.residue R)) • (M₁.reduction R) = M₂.reduction R := by
      unfold WeierstrassCurve.reduction; rw [map_variableChange, hDR]
    have : (M₁.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    have hcard : Nat.card (M₁.reduction R).toAffine.Point =
        Nat.card (M₂.reduction R).toAffine.Point := by
      rw [← hred, card_point_variableChange]
    dsimp only [M₁, M₂] at hg hg₂ hcard
    rw [if_pos hg, if_pos hg₂, hcard]
  · have hg₂ : ¬ M₂.HasGoodReduction R := mt hgood_iff.mpr hg
    have hnm₁ : ¬ M₁.HasMultiplicativeReduction R :=
      hno_mult (by change (D₁ • W₁).c₄ ^ 3 = 1728 * (D₁ • W₁).Δ; rw [← hC, ← mul_smul]; exact hc4_smul _)
    have hnm₂ : ¬ M₂.HasMultiplicativeReduction R := hno_mult (hc4_smul D₂)
    have hns₁ : ¬ M₁.HasSplitMultiplicativeReduction R := fun h => hnm₁ h.toHasMultiplicativeReduction
    have hns₂ : ¬ M₂.HasSplitMultiplicativeReduction R := fun h => hnm₂ h.toHasMultiplicativeReduction
    dsimp only [M₁, M₂] at hg hg₂ hns₁ hns₂ hnm₁ hnm₂
    rw [if_neg hg, if_neg hns₁, if_neg hnm₁, if_neg hg₂, if_neg hns₂, if_neg hnm₂]

private def scalePointEquiv (a : ℚ) (ha : a ≠ 0) (u : ℚˣ) :
    ((VariableChange.mk u 0 0 0) • (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℚ)).toAffine.Point ≃+
      (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℚ).toAffine.Point := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, a, 0⟩
  let C : VariableChange ℚ := ⟨u, 0, 0, 0⟩
  have hu : (u : ℚ) ≠ 0 := u.ne_zero
  have : W.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ : W.Δ = -64 * a ^ 3 := by simp [W, Δ, b₂, b₄, b₆, b₈]; ring
    rw [hΔ, isUnit_iff_ne_zero]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)
  have : W.toAffine.IsElliptic := inferInstanceAs W.IsElliptic
  have : (C • W).toAffine.IsElliptic := inferInstanceAs (C • W).IsElliptic
  have hsome : ∀ {V : WeierstrassCurve ℚ} {x₁ x₂ y₁ y₂ : ℚ}
      {h₁ : V.toAffine.Nonsingular x₁ y₁} {h₂ : V.toAffine.Nonsingular x₂ y₂},
      x₁ = x₂ → y₁ = y₂ → (Affine.Point.some x₁ y₁ h₁ : V.toAffine.Point) = .some x₂ y₂ h₂ := by
    intro V x₁ x₂ y₁ y₂ h₁ h₂ hx hy; subst hx hy; rfl
  have hEq : ∀ x y : ℚ,
      W.toAffine.Equation ((u : ℚ) ^ 2 * x) ((u : ℚ) ^ 3 * y) ↔ (C • W).toAffine.Equation x y := by
    intro x y
    simp only [Affine.equation_iff, WeierstrassCurve.toAffine, W, C, variableChange_def,
      Units.val_inv_eq_inv_val, zero_mul, add_zero, sub_zero, mul_zero, zero_add]
    constructor
    · intro h
      apply mul_left_cancel₀ (pow_ne_zero 6 hu)
      linear_combination h - a * x * (u : ℚ) ^ 2 * pow_mul_pow_eq_one 4 (mul_inv_cancel₀ hu)
    · intro h
      linear_combination (u : ℚ) ^ 6 * h +
        a * x * (u : ℚ) ^ 2 * pow_mul_pow_eq_one 4 (mul_inv_cancel₀ hu)
  have hNegY : ∀ x y : ℚ,
      W.toAffine.negY ((u : ℚ) ^ 2 * x) ((u : ℚ) ^ 3 * y) =
        (u : ℚ) ^ 3 * (C • W).toAffine.negY x y := fun _ _ => by
    simp [Affine.negY, WeierstrassCurve.toAffine, W, C, variableChange_def]
  have hAddX : ∀ x₁ x₂ ℓ : ℚ,
      W.toAffine.addX ((u : ℚ) ^ 2 * x₁) ((u : ℚ) ^ 2 * x₂) ((u : ℚ) * ℓ) =
        (u : ℚ) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ := fun _ _ _ => by
    simp [Affine.addX, WeierstrassCurve.toAffine, W, C, variableChange_def]; ring
  have hAddY : ∀ x₁ x₂ y₁ ℓ : ℚ,
      W.toAffine.addY ((u : ℚ) ^ 2 * x₁) ((u : ℚ) ^ 2 * x₂) ((u : ℚ) ^ 3 * y₁) ((u : ℚ) * ℓ) =
        (u : ℚ) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ := fun _ _ _ _ => by
    simp [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, WeierstrassCurve.toAffine,
      W, C, variableChange_def]; ring
  have hSlope : ∀ {x₁ x₂ y₁ y₂ : ℚ},
      (C • W).toAffine.Equation x₁ y₁ → (C • W).toAffine.Equation x₂ y₂ →
      ¬ (x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂) →
      W.toAffine.slope ((u : ℚ) ^ 2 * x₁) ((u : ℚ) ^ 2 * x₂) ((u : ℚ) ^ 3 * y₁) ((u : ℚ) ^ 3 * y₂) =
        (u : ℚ) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ := by
    intro x₁ x₂ y₁ y₂ e₁ e₂ hxy
    rcases eq_or_ne x₁ x₂ with rfl | hx
    · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
      obtain rfl := Affine.Y_eq_of_Y_ne e₁ e₂ rfl hy
      have hΦy : (u : ℚ) ^ 3 * y₁ ≠ W.toAffine.negY ((u : ℚ) ^ 2 * x₁) ((u : ℚ) ^ 3 * y₁) := by
        rw [hNegY]; exact fun h => hy (mul_left_cancel₀ (pow_ne_zero 3 hu) h)
      rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
        ← mul_div_assoc, div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
      simp only [Affine.negY, WeierstrassCurve.toAffine, W, C, variableChange_def,
        Units.val_inv_eq_inv_val, zero_mul, add_zero, sub_zero, mul_zero, zero_add]
      linear_combination -2 * a * y₁ * pow_mul_pow_eq_one 4 (mul_inv_cancel₀ hu)
    · have hΦx : (u : ℚ) ^ 2 * x₁ ≠ (u : ℚ) ^ 2 * x₂ :=
        fun h => hx (mul_left_cancel₀ (pow_ne_zero 2 hu) h)
      rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx,
        ← mul_div_assoc, div_eq_div_iff (sub_ne_zero.mpr hΦx) (sub_ne_zero.mpr hx)]
      ring
  have hInvNs : ∀ X Y : ℚ, W.toAffine.Nonsingular X Y →
      (C • W).toAffine.Nonsingular ((u : ℚ)⁻¹ ^ 2 * X) ((u : ℚ)⁻¹ ^ 3 * Y) := by
    intro X Y h
    refine Affine.equation_iff_nonsingular.mp ((hEq _ _).mp ?_)
    have hX : (u : ℚ) ^ 2 * ((u : ℚ)⁻¹ ^ 2 * X) = X := by
      linear_combination X * pow_mul_pow_eq_one 2 (mul_inv_cancel₀ hu)
    have hY : (u : ℚ) ^ 3 * ((u : ℚ)⁻¹ ^ 3 * Y) = Y := by
      linear_combination Y * pow_mul_pow_eq_one 3 (mul_inv_cancel₀ hu)
    rw [hX, hY]
    exact Affine.equation_iff_nonsingular.mpr h
  refine
    { toFun := fun
        | .zero => .zero
        | .some x y h => .some ((u : ℚ) ^ 2 * x) ((u : ℚ) ^ 3 * y)
            (Affine.equation_iff_nonsingular.mp ((hEq x y).mpr (Affine.equation_iff_nonsingular.mpr h)))
      invFun := fun
        | .zero => .zero
        | .some X Y h => .some ((u : ℚ)⁻¹ ^ 2 * X) ((u : ℚ)⁻¹ ^ 3 * Y) (hInvNs X Y h)
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · rintro (_ | ⟨x, y, h⟩)
    · rfl
    · dsimp only
      refine hsome ?_ ?_
      · linear_combination x * pow_mul_pow_eq_one 2 (inv_mul_cancel₀ hu)
      · linear_combination y * pow_mul_pow_eq_one 3 (inv_mul_cancel₀ hu)
  · rintro (_ | ⟨X, Y, h⟩)
    · rfl
    · dsimp only
      refine hsome ?_ ?_
      · linear_combination X * pow_mul_pow_eq_one 2 (mul_inv_cancel₀ hu)
      · linear_combination Y * pow_mul_pow_eq_one 3 (mul_inv_cancel₀ hu)
  · rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · dsimp only
      have e₁ := Affine.equation_iff_nonsingular.mpr h₁
      have e₂ := Affine.equation_iff_nonsingular.mpr h₂
      by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
      · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        refine (Affine.Point.add_of_Y_eq (by rw [hxy.1]) (by rw [hNegY, hxy.2])).symm
      · have hxy' : ¬ ((u : ℚ) ^ 2 * x₁ = (u : ℚ) ^ 2 * x₂ ∧
            (u : ℚ) ^ 3 * y₁ = W.toAffine.negY ((u : ℚ) ^ 2 * x₂) ((u : ℚ) ^ 3 * y₂)) := by
          rintro ⟨hX, hY⟩
          have hx := mul_left_cancel₀ (pow_ne_zero 2 hu) hX
          subst hx
          rw [hNegY] at hY
          exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) hY⟩
        rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
        dsimp only
        exact hsome (by rw [hSlope e₁ e₂ hxy, hAddX]) (by rw [hSlope e₁ e₂ hxy, hAddY])

end TunnellOddH1

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R1_H2_R1.H1 := by
  intro n hn
  obtain ⟨d, b, hbd, hsq⟩ := Nat.sq_mul_squarefree n
  have hb0 : b ≠ 0 := by
    intro h; rw [h, zero_pow (by decide : 2 ≠ 0), zero_mul] at hbd; exact hn hbd.symm
  have hd0 : d ≠ 0 := hsq.ne_zero
  let Eₙ : WeierstrassCurve ℚ := ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩
  let E_d : WeierstrassCurve ℚ := ⟨0, 0, 0, -((d : ℚ) ^ 2), 0⟩
  let u : ℚˣ := Units.mk0 (b : ℚ)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr hb0))
  let C : WeierstrassCurve.VariableChange ℚ := ⟨u, 0, 0, 0⟩
  have hCE : C • E_d = Eₙ := by
    ext
    · simp [C, E_d, Eₙ, WeierstrassCurve.variableChange_def]
    · simp [C, E_d, Eₙ, WeierstrassCurve.variableChange_def]
    · simp [C, E_d, Eₙ, WeierstrassCurve.variableChange_def]
    · simp only [C, E_d, Eₙ, u, WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val,
        Units.val_mk0, inv_inv, zero_mul, sub_zero, add_zero, mul_zero]
      have hcast : ((b : ℚ) ^ 2 * (d : ℚ)) = (n : ℚ) := by exact_mod_cast hbd
      rw [← hcast]; ring
    · simp [C, E_d, Eₙ, WeierstrassCurve.variableChange_def]
  have hc4Q : E_d.c₄ ^ 3 = 1728 * E_d.Δ := by
    simp only [E_d, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hL : Eₙ.LFunction = E_d.LFunction := by
    unfold WeierstrassCurve.LFunction
    congr 1
    funext v
    unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
    have hCV : C.map (algebraMap ℚ (v.adicCompletion ℚ)) • E_d.baseChange (v.adicCompletion ℚ) =
        Eₙ.baseChange (v.adicCompletion ℚ) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_variableChange, hCE]
    have hc4V : (E_d.baseChange (v.adicCompletion ℚ)).c₄ ^ 3 =
        1728 * (E_d.baseChange (v.adicCompletion ℚ)).Δ := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
        ← map_pow, hc4Q, map_mul, map_ofNat]
    rw [TunnellOddH1.localPolynomial_eq_of_c4_cube _ _ _ hCV hc4V]
  have ha_ne : -((d : ℚ) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd0))
  have hpt : Nonempty (Eₙ.toAffine.Point ≃+ E_d.toAffine.Point) := by
    rw [← hCE]
    exact ⟨TunnellOddH1.scalePointEquiv (-(d : ℚ) ^ 2) ha_ne u⟩
  exact ⟨d, b, hsq, hb0, hbd, hL, hpt⟩
