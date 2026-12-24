import OMAStatements.S_mo_454561

open MeasureTheory Set Filter
open scoped Topology ContDiff
open OMA.S_mo_454561

namespace OMA_mo_454561_Proof

/-! ### 1. Basic coordinate equivalences and bump function on `R^2` -/

/-- Measure-preserving equivalence between `Rn 2 = (Fin 1 -> R) x R` and `R x R`. -/
def rn2Equiv : Rn 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).prodCongr (MeasurableEquiv.refl ℝ)

lemma rn2Equiv_apply (x : Rn 2) : rn2Equiv x = (x.1 0, x.2) := rfl

lemma rn2Equiv_symm_fst (p : ℝ × ℝ) : (rn2Equiv.symm p).1 0 = p.1 := rfl

lemma rn2Equiv_symm_snd (p : ℝ × ℝ) : (rn2Equiv.symm p).2 = p.2 := rfl

lemma volume_preserving_rn2 : MeasurePreserving rn2Equiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).prod (MeasurePreserving.id volume)

lemma integral_four_div {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f1 f2 f3 f4 : α → ℝ} (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) (c : ℝ) :
    ((∫ x, f1 x ∂μ) + (∫ x, f2 x ∂μ) - (∫ x, f3 x ∂μ) - (∫ x, f4 x ∂μ)) / c =
      ∫ x, (f1 x + f2 x - f3 x - f4 x) / c ∂μ := by
  have h12 : Integrable (fun x => f1 x + f2 x) μ := h1.add h2
  have h123 : Integrable (fun x => f1 x + f2 x - f3 x) μ := h12.sub h3
  rw [integral_div, integral_sub h123 h4, integral_sub h12 h3, integral_add h1 h2]

lemma eucSqNorm_rn2 (x : Rn 2) : eucSqNorm x = (x.1 0) ^ 2 + x.2 ^ 2 := by
  simp [eucSqNorm]

lemma eucNorm_rn2 (x : Rn 2) : eucNorm x = Real.sqrt ((x.1 0) ^ 2 + x.2 ^ 2) := by
  simp [eucNorm, eucSqNorm_rn2]

lemma sphereArea_two : sphereArea 2 = 2 * Real.pi := by
  unfold sphereArea
  norm_num [Real.Gamma_one]

lemma poissonKernel_two (x' : Fin 1 → ℝ) (xN : ℝ) :
    OMA.S_mo_454561.poissonKernel 2 x' xN = (1 / Real.pi) * xN / ((x' 0) ^ 2 + xN ^ 2) := by
  change (2 / sphereArea 2) * xN / ((∑ i : Fin 1, (x' i) ^ 2) + xN ^ 2) ^ ((2 : ℝ) / 2) = _
  rw [sphereArea_two]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  norm_num
  ring

lemma greenFun_two (x y : Rn 2) :
    greenFun 2 x y =
      (1 / (2 * Real.pi)) * Real.log (eucNorm (x - reflect y) / eucNorm (x - y)) := by
  simp [greenFun]

/-- Linear map from `Rn 2` into `EuclideanSpace R (Fin 2)` preserving Euclidean norm. -/
noncomputable def toEuc2Linear : Rn 2 →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x.1 0, x.2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

noncomputable def toEuc2 : Rn 2 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  toEuc2Linear.toContinuousLinearMap

lemma norm_toEuc2 (x : Rn 2) : ‖toEuc2 x‖ = eucNorm x := by
  rw [EuclideanSpace.norm_eq, eucNorm_rn2]
  congr 1
  simp [toEuc2, toEuc2Linear, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

noncomputable def bump2 : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def zetaCounter (x : Rn 2) : ℝ := bump2 (toEuc2 x)

lemma contDiff_zetaCounter : ContDiff ℝ ∞ zetaCounter :=
  bump2.contDiff.comp toEuc2.contDiff

lemma zetaCounter_bounds (x : Rn 2) : 0 ≤ zetaCounter x ∧ zetaCounter x ≤ 1 :=
  ⟨bump2.nonneg, bump2.le_one⟩

lemma zetaCounter_eq_one (x : Rn 2) (hx : eucNorm x < 1) : zetaCounter x = 1 := by
  apply bump2.one_of_mem_closedBall
  simp only [Metric.mem_closedBall, dist_zero_right, norm_toEuc2, bump2]
  exact hx.le

lemma zetaCounter_eq_zero (x : Rn 2) (hx : 2 ≤ eucNorm x) : zetaCounter x = 0 := by
  apply bump2.zero_of_le_dist
  simp only [dist_zero_right, norm_toEuc2, bump2]
  exact hx

lemma hasCompactSupport_zetaCounter : HasCompactSupport zetaCounter := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Rn 2) 2) ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  have hlt : eucNorm x < 2 := by
    by_contra h
    exact hx (zetaCounter_eq_zero x (not_lt.mp h))
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  have hsq : (x.1 0) ^ 2 + x.2 ^ 2 < 4 := by
    have h1 : Real.sqrt ((x.1 0) ^ 2 + x.2 ^ 2) < 2 := by simpa [eucNorm_rn2] using hlt
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (x.1 0) ^ 2 + x.2 ^ 2),
      Real.sqrt_nonneg ((x.1 0) ^ 2 + x.2 ^ 2)]
  refine max_le ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    have hi : i = 0 := by ext; omega
    subst hi
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (x.1 0), sq_nonneg x.2]
  · rw [Real.norm_eq_abs]
    nlinarith [sq_abs x.2, sq_nonneg (x.1 0)]

lemma zetaK_two_eq_zero_of_outside (y : Rn 2) (hy : 8 ≤ |y.1 0| ∨ 8 ≤ |y.2|) :
    zetaK zetaCounter 2 y = 0 := by
  unfold zetaK
  apply zetaCounter_eq_zero
  rw [eucNorm_rn2]
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  have hpow : (2 : ℝ) ^ (-(2 : ℕ) : ℤ) = 1 / 4 := by norm_num
  rw [hpow]
  have hsq : (4 : ℝ) ≤ ((1 / 4 : ℝ) * y.1 0) ^ 2 + ((1 / 4 : ℝ) * y.2) ^ 2 := by
    rcases hy with h1 | h2
    · nlinarith [sq_abs (y.1 0), sq_nonneg y.2]
    · nlinarith [sq_abs y.2, sq_nonneg (y.1 0)]
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by linarith)

lemma zetaK_two_eq_one_of_near (y : Rn 2) (h1 : |y.1 0| ≤ 1) (h2 : |y.2| ≤ 1) :
    zetaK zetaCounter 2 y = 1 := by
  unfold zetaK
  apply zetaCounter_eq_one
  rw [eucNorm_rn2]
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  have hpow : (2 : ℝ) ^ (-(2 : ℕ) : ℤ) = 1 / 4 := by norm_num
  rw [hpow]
  have hs1 : (y.1 0) ^ 2 ≤ 1 := by nlinarith [sq_abs (y.1 0), abs_nonneg (y.1 0)]
  have hs2 : y.2 ^ 2 ≤ 1 := by nlinarith [sq_abs y.2, abs_nonneg y.2]
  have hsq : ((1 / 4 : ℝ) * y.1 0) ^ 2 + ((1 / 4 : ℝ) * y.2) ^ 2 < 1 := by nlinarith
  exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)

/-! ### 2. Boundary datum `phiCounter` and nonlinearity `fCounter` -/

noncomputable def phiCounter (y' : Fin 1 → ℝ) : ℝ :=
  if (2 / 3 : ℝ) ≤ |y' 0| ∧ |y' 0| ≤ 3 / 2 then 1 else 0

lemma measurable_phiCounter : Measurable phiCounter := by
  unfold phiCounter
  refine Measurable.ite ?_ measurable_const measurable_const
  have h0 : Measurable (fun y' : Fin 1 → ℝ => |y' 0|) := (measurable_pi_apply 0).abs
  exact (measurableSet_le measurable_const h0).inter (measurableSet_le h0 measurable_const)

lemma phiCounter_nonneg (y' : Fin 1 → ℝ) : 0 ≤ phiCounter y' := by
  unfold phiCounter
  split_ifs <;> norm_num

noncomputable def cStar : ℝ :=
  (2 / Real.pi) * (Real.arctan (3 / 2) - Real.arctan (2 / 3))

lemma exp_neg_four_le_inv_16 : Real.exp (-4) ≤ 1 / 16 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (16 : ℝ) ≤ Real.exp 4 := by
    have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := by gcongr
    have hexp : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2

lemma inv_81_lt_exp_neg_four : (1 : ℝ) / 81 < Real.exp (-4) := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 4 < 81 := by
    have hpow : (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    have hexp : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (Real.exp_pos 4) h2

lemma cStar_gt_one_eighth : (1 : ℝ) / 8 < cStar := by
  have hdiff : (1 : ℝ) / 4 < Real.arctan (3 / 2) - Real.arctan (2 / 3) := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x => 1 / (1 + x ^ 2))
      (by norm_num : (2 / 3 : ℝ) < 3 / 2)
      (fun x _ => Real.continuous_arctan.continuousWithinAt)
      (fun x _ => Real.hasDerivAt_arctan x)
    have hc1 : 2 / 3 < c := hc.1
    have hc2 : c < 3 / 2 := hc.2
    have hderiv_lb : (4 : ℝ) / 13 < 1 / (1 + c ^ 2) := by
      have hsq : 1 + c ^ 2 < 13 / 4 := by nlinarith
      have hpos : 0 < 1 + c ^ 2 := by positivity
      rw [div_lt_div_iff₀ (by norm_num) hpos]
      linarith
    have hval : Real.arctan (3 / 2) - Real.arctan (2 / 3) = (5 / 6) * (1 / (1 + c ^ 2)) := by
      have : (3 / 2 : ℝ) - 2 / 3 = 5 / 6 := by norm_num
      rw [this] at hslope
      field_simp at hslope ⊢
      linarith
    rw [hval]
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have h2pi : (1 : ℝ) / 2 < 2 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) hpi]
    linarith
  unfold cStar
  nlinarith

lemma cStar_sub_exp_pos : 0 < cStar - Real.exp (-4) := by
  linarith [cStar_gt_one_eighth, exp_neg_four_le_inv_16]

noncomputable def psi (τ : ℝ) : ℝ :=
  if τ = 0 then 0
  else if |τ| ≤ Real.exp (-4) then
    if 0 < τ then 1 / (-Real.log τ) else -(1 / (-Real.log (-τ)))
  else if 0 < τ then 1 / 4 else -(1 / 4)

lemma psi_zero : psi 0 = 0 := by simp [psi]

lemma psi_neg (τ : ℝ) : psi (-τ) = -psi τ := by
  unfold psi
  by_cases h0 : τ = 0
  · simp [h0]
  · have h0' : -τ ≠ 0 := neg_ne_zero.mpr h0
    simp only [h0, h0', ↓reduceIte, abs_neg, neg_neg]
    by_cases hle : |τ| ≤ Real.exp (-4)
    · simp only [hle, ↓reduceIte]
      by_cases hpos : 0 < τ
      · have hneg : ¬ 0 < -τ := by linarith
        simp [hpos, hneg]
      · have hneg : 0 < -τ := by
          have : τ < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
          linarith
        simp [hpos, hneg]
    · simp only [hle, ↓reduceIte]
      by_cases hpos : 0 < τ
      · have hneg : ¬ 0 < -τ := by linarith
        simp [hpos, hneg]
      · have hneg : 0 < -τ := by
          have : τ < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
          linarith
        simp [hpos, hneg]

lemma psi_pos_eq {τ : ℝ} (hpos : 0 < τ) (hle : τ ≤ Real.exp (-4)) :
    psi τ = 1 / (-Real.log τ) := by
  unfold psi
  have hne : τ ≠ 0 := hpos.ne'
  have habs : |τ| ≤ Real.exp (-4) := by rwa [abs_of_pos hpos]
  simp [hne, habs, hpos]

lemma psi_of_gt {τ : ℝ} (hgt : Real.exp (-4) < τ) : psi τ = 1 / 4 := by
  unfold psi
  have hpos : 0 < τ := lt_trans (Real.exp_pos _) hgt
  have hne : τ ≠ 0 := hpos.ne'
  have habs : ¬ |τ| ≤ Real.exp (-4) := by
    rw [abs_of_pos hpos]
    exact not_le.mpr hgt
  simp [hne, habs, hpos]

lemma psi_nonneg_of_nonneg {τ : ℝ} (h : 0 ≤ τ) : 0 ≤ psi τ := by
  rcases h.eq_or_lt with rfl | hpos
  · simp [psi_zero]
  · by_cases hle : τ ≤ Real.exp (-4)
    · rw [psi_pos_eq hpos hle]
      have hlog : Real.log τ ≤ -4 := by
        calc Real.log τ ≤ Real.log (Real.exp (-4)) := Real.log_le_log hpos hle
          _ = -4 := Real.log_exp (-4)
      have : 0 < -Real.log τ := by linarith
      positivity
    · rw [psi_of_gt (not_le.mp hle)]
      norm_num

lemma psi_le_quarter (τ : ℝ) : psi τ ≤ 1 / 4 := by
  by_cases h0 : τ = 0
  · simp [h0, psi_zero]
  · by_cases hpos : 0 < τ
    · by_cases hle : τ ≤ Real.exp (-4)
      · rw [psi_pos_eq hpos hle]
        have hlog : Real.log τ ≤ -4 := by
          calc Real.log τ ≤ Real.log (Real.exp (-4)) := Real.log_le_log hpos hle
            _ = -4 := Real.log_exp (-4)
        have : (4 : ℝ) ≤ -Real.log τ := by linarith
        exact one_div_le_one_div_of_le (by norm_num) this
      · rw [psi_of_gt (not_le.mp hle)]
    · have hneg : 0 ≤ -τ := by linarith
      have : 0 ≤ psi (-τ) := psi_nonneg_of_nonneg hneg
      rw [psi_neg] at this
      linarith

lemma psi_abs_le_quarter (τ : ℝ) : |psi τ| ≤ 1 / 4 := by
  rw [abs_le]
  constructor
  · have := psi_le_quarter (-τ)
    rw [psi_neg] at this
    linarith
  · exact psi_le_quarter τ

lemma psi_sign_pos {τ : ℝ} (h : 0 < τ) : 0 < psi τ := by
  by_cases hle : τ ≤ Real.exp (-4)
  · rw [psi_pos_eq h hle]
    have hlog : Real.log τ ≤ -4 := by
      calc Real.log τ ≤ Real.log (Real.exp (-4)) := Real.log_le_log h hle
        _ = -4 := Real.log_exp (-4)
    have : 0 < -Real.log τ := by linarith
    positivity
  · rw [psi_of_gt (not_le.mp hle)]
    norm_num

lemma psi_sign_neg {τ : ℝ} (h : τ < 0) : psi τ < 0 := by
  have : 0 < psi (-τ) := psi_sign_pos (neg_pos.mpr h)
  rw [psi_neg] at this
  linarith

lemma monotone_psi_nonneg : MonotoneOn psi (Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
  have hb0 : 0 ≤ b := Set.mem_Ici.mp hb
  rcases ha0.eq_or_lt with rfl | ha_pos
  · rw [psi_zero]
    exact psi_nonneg_of_nonneg hb0
  · have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    by_cases hble : b ≤ Real.exp (-4)
    · have hale : a ≤ Real.exp (-4) := le_trans hab hble
      rw [psi_pos_eq ha_pos hale, psi_pos_eq hb_pos hble]
      have hlogb : Real.log b ≤ -4 := by
        calc Real.log b ≤ Real.log (Real.exp (-4)) := Real.log_le_log hb_pos hble
          _ = -4 := Real.log_exp (-4)
      have hlogab : Real.log a ≤ Real.log b := Real.log_le_log ha_pos hab
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · rw [psi_of_gt (not_le.mp hble)]
      exact psi_le_quarter a

lemma monotone_psi : Monotone psi := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact monotone_psi_nonneg ha (le_trans ha hab) hab
  · by_cases hb : 0 ≤ b
    · have h1 : psi a ≤ 0 := by
        have := psi_nonneg_of_nonneg (show 0 ≤ -a by linarith)
        rw [psi_neg] at this
        linarith
      exact le_trans h1 (psi_nonneg_of_nonneg hb)
    · have hneg := monotone_psi_nonneg (show 0 ≤ -b by linarith) (show 0 ≤ -a by linarith)
        (by linarith)
      rw [psi_neg, psi_neg] at hneg
      linarith

lemma continuous_psi : Continuous psi := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx0 : x = 0
  · subst hx0
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨Real.exp (-max 4 (1 / ε + 1)), Real.exp_pos _, ?_⟩
    intro y hy
    rw [Real.dist_eq, psi_zero, sub_zero]
    by_cases hy0 : y = 0
    · simp [hy0, psi_zero, hε]
    · have hy_abs_pos : 0 < |y| := abs_pos.mpr hy0
      have hy_lt : |y| < Real.exp (-max 4 (1 / ε + 1)) := by
        simpa [Real.dist_eq] using hy
      have hle4 : |y| ≤ Real.exp (-4) :=
        hy_lt.le.trans (Real.exp_le_exp.mpr (by linarith [le_max_left 4 (1 / ε + 1)]))
      have hlog : Real.log |y| < -max 4 (1 / ε + 1) := by
        calc Real.log |y| < Real.log (Real.exp (-max 4 (1 / ε + 1))) :=
              Real.log_lt_log hy_abs_pos hy_lt
          _ = -max 4 (1 / ε + 1) := Real.log_exp _
      have hmlog : 1 / ε + 1 < -Real.log |y| := by
        linarith [le_max_right 4 (1 / ε + 1)]
      have hpos1 : 0 < 1 / ε := by positivity
      have hpos2 : 0 < -Real.log |y| := by linarith
      have habs_psi : |psi y| = 1 / (-Real.log |y|) := by
        rcases lt_or_gt_of_ne hy0 with hyn | hyp
        · have hypos : 0 < -y := neg_pos.mpr hyn
          have hle' : -y ≤ Real.exp (-4) := by rwa [abs_of_neg hyn] at hle4
          have : psi y = -(1 / (-Real.log (-y))) := by
            have := psi_pos_eq hypos hle'
            rw [psi_neg] at this
            linarith
          have hpos_neg : 0 < -Real.log (-y) := by rwa [abs_of_neg hyn] at hpos2
          rw [this, abs_neg, abs_of_neg hyn, abs_of_pos (one_div_pos.mpr hpos_neg)]
        · have hle' : y ≤ Real.exp (-4) := by rwa [abs_of_pos hyp] at hle4
          have hpos_p : 0 < -Real.log y := by rwa [abs_of_pos hyp] at hpos2
          rw [psi_pos_eq hyp hle', abs_of_pos hyp, abs_of_pos (one_div_pos.mpr hpos_p)]
      rw [habs_psi, div_lt_iff₀ hpos2]
      have : 1 = ε * (1 / ε) := by field_simp
      nlinarith
  · have haux : ∀ u : ℝ, 0 < u → ContinuousAt psi u := by
      intro u hu
      rcases lt_trichotomy u (Real.exp (-4)) with hlt | heq | hgt
      · have hmem : Ioo 0 (Real.exp (-4)) ∈ 𝓝 u := Ioo_mem_nhds hu hlt
        have heq_f : psi =ᶠ[𝓝 u] fun t => 1 / (-Real.log t) := by
          filter_upwards [hmem] with t ht
          exact psi_pos_eq ht.1 ht.2.le
        rw [continuousAt_congr heq_f]
        have hlog : -Real.log u ≠ 0 := by
          have : Real.log u < -4 := by
            calc Real.log u < Real.log (Real.exp (-4)) := Real.log_lt_log hu hlt
              _ = -4 := Real.log_exp _
          linarith
        exact continuousAt_const.div (Real.continuousAt_log hu.ne').neg hlog
      · subst heq
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hcont1 : ContinuousAt (fun t : ℝ => 1 / (-Real.log t)) (Real.exp (-4)) := by
          refine continuousAt_const.div (Real.continuousAt_log (Real.exp_pos _).ne').neg ?_
          rw [Real.log_exp]
          norm_num
        obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousAt_iff.mp hcont1 ε hε
        refine ⟨min δ (Real.exp (-4) / 2), lt_min hδ (by positivity), ?_⟩
        intro y hy
        have hy_pos : 0 < y := by
          rw [Real.dist_eq, abs_lt] at hy
          have : -(Real.exp (-4) / 2) < y - Real.exp (-4) :=
            lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hy.1
          linarith [Real.exp_pos (-4)]
        have hval0 : psi (Real.exp (-4)) = 1 / 4 := by
          rw [psi_pos_eq (Real.exp_pos _) le_rfl, Real.log_exp]
          norm_num
        by_cases hyle : y ≤ Real.exp (-4)
        · rw [psi_pos_eq hy_pos hyle, hval0]
          have h1 := hδ_prop (lt_of_lt_of_le hy (min_le_left _ _))
          simpa [Real.log_exp] using h1
        · rw [psi_of_gt (not_le.mp hyle), hval0, dist_self]
          exact hε
      · have hmem : Ioi (Real.exp (-4)) ∈ 𝓝 u := Ioi_mem_nhds hgt
        have heq_f : psi =ᶠ[𝓝 u] fun _ => (1 : ℝ) / 4 := by
          filter_upwards [hmem] with t ht
          exact psi_of_gt ht
        rw [continuousAt_congr heq_f]
        exact continuousAt_const
    rcases lt_or_gt_of_ne hx0 with hxn | hxp
    · have h1 : ContinuousAt (fun t => -psi (-t)) x :=
        ((haux (-x) (neg_pos.mpr hxn)).comp continuous_neg.continuousAt).neg
      have h2 : (fun t => -psi (-t)) = psi := by
        ext t
        rw [psi_neg, neg_neg]
      rwa [h2] at h1
    · exact haux x hxp

noncomputable def fCounter (s : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else if s ≤ cStar - Real.exp (-4) then (1 / 4) * (s / (cStar - Real.exp (-4)))
  else 1 / 2 + psi (s - cStar)

lemma fCounter_zero : fCounter 0 = 0 := by simp [fCounter]

lemma fCounter_eq_near_cStar {s : ℝ} (hs : |s - cStar| ≤ Real.exp (-4)) :
    fCounter s = 1 / 2 + psi (s - cStar) := by
  have ha : 0 < cStar - Real.exp (-4) := cStar_sub_exp_pos
  have hge : cStar - Real.exp (-4) ≤ s := by
    have := (abs_le.mp hs).1
    linarith
  unfold fCounter
  have hnot1 : ¬ s ≤ 0 := by linarith
  by_cases h2 : s ≤ cStar - Real.exp (-4)
  · have heq : s = cStar - Real.exp (-4) := le_antisymm h2 hge
    subst heq
    simp only [hnot1, ↓reduceIte, le_rfl]
    have hpsi : psi (cStar - Real.exp (-4) - cStar) = -(1 / 4) := by
      have h1 : cStar - Real.exp (-4) - cStar = -(Real.exp (-4)) := by ring
      rw [h1, psi_neg, psi_pos_eq (Real.exp_pos _) le_rfl, Real.log_exp]
      norm_num
    rw [hpsi]
    have ha_ne : cStar - Real.exp (-4) ≠ 0 := ha.ne'
    field_simp [ha_ne]
    ring
  · simp [hnot1, h2]

lemma fCounter_bounds (s : ℝ) : 0 ≤ fCounter s ∧ fCounter s ≤ 3 / 4 := by
  have ha : 0 < cStar - Real.exp (-4) := cStar_sub_exp_pos
  unfold fCounter
  split_ifs with h1 h2
  · norm_num
  · constructor
    · have : 0 ≤ s := by linarith
      positivity
    · have hdiv : s / (cStar - Real.exp (-4)) ≤ 1 := (div_le_one ha).mpr h2
      linarith
  · have hpsi := psi_abs_le_quarter (s - cStar)
    rw [abs_le] at hpsi
    constructor <;> linarith

lemma monotone_fCounter : Monotone fCounter := by
  have ha : 0 < cStar - Real.exp (-4) := cStar_sub_exp_pos
  set a := cStar - Real.exp (-4)
  have hmid : ∀ s, 0 ≤ s → s ≤ a → (1 / 4) * (s / a) ≤ 1 / 4 := by
    intro s _ hs
    have : s / a ≤ 1 := (div_le_one ha).mpr hs
    linarith
  have htop : ∀ s, a ≤ s → 1 / 4 ≤ 1 / 2 + psi (s - cStar) := by
    intro s hs
    have h1 : psi (-(Real.exp (-4))) ≤ psi (s - cStar) := monotone_psi (by linarith)
    have h2 : psi (-(Real.exp (-4))) = -(1 / 4) := by
      rw [psi_neg, psi_pos_eq (Real.exp_pos _) le_rfl, Real.log_exp]
      norm_num
    linarith
  intro x y hxy
  unfold fCounter
  change (if x ≤ 0 then 0 else if x ≤ a then (1 / 4) * (x / a) else 1 / 2 + psi (x - cStar)) ≤
    (if y ≤ 0 then 0 else if y ≤ a then (1 / 4) * (y / a) else 1 / 2 + psi (y - cStar))
  split_ifs with hx1 hy1 hy2 hx2 hy3 hy4 hx3 hy5
  · exact le_rfl
  · have hy0 : 0 ≤ y := by linarith
    positivity
  · linarith [htop y (by linarith)]
  · linarith
  · have : x / a ≤ y / a := div_le_div_of_nonneg_right hxy ha.le
    linarith
  · exact le_trans (hmid x (by linarith) hx2) (htop y (by linarith))
  · linarith
  · linarith
  · have := monotone_psi (show x - cStar ≤ y - cStar by linarith)
    linarith

lemma continuous_fCounter : Continuous fCounter := by
  have ha : 0 < cStar - Real.exp (-4) := cStar_sub_exp_pos
  set a := cStar - Real.exp (-4)
  have hfun : fCounter = fun s =>
      if s ≤ a then
        if s ≤ 0 then 0 else (1 / 4) * (s / a)
      else
        1 / 2 + psi (s - cStar) := by
    ext s
    unfold fCounter
    change (if s ≤ 0 then 0 else if s ≤ a then (1 / 4) * (s / a) else 1 / 2 + psi (s - cStar)) = _
    by_cases h1 : s ≤ 0 <;> by_cases h2 : s ≤ a
    · simp [h1, h2]
    · exfalso; linarith
    · simp [h1, h2]
    · simp [h1, h2]
  rw [hfun]
  have hleft : Continuous (fun s : ℝ => if s ≤ 0 then (0 : ℝ) else (1 / 4) * (s / a)) := by
    refine Continuous.if_le continuous_const
      (continuous_const.mul (continuous_id.div_const a)) continuous_id continuous_const ?_
    intro s hs
    simp [hs]
  refine Continuous.if_le hleft
    (continuous_const.add (continuous_psi.comp (continuous_id.sub continuous_const)))
    continuous_id continuous_const ?_
  intro s hs
  have hnot0 : ¬ s ≤ 0 := by linarith
  rw [if_neg hnot0, hs]
  have ha_ne : a ≠ 0 := ha.ne'
  have hpsi : psi (a - cStar) = -(1 / 4) := by
    have : a - cStar = -(Real.exp (-4)) := by simp [a]
    rw [this, psi_neg, psi_pos_eq (Real.exp_pos _) le_rfl, Real.log_exp]
    norm_num
  rw [hpsi, div_self ha_ne]
  norm_num

/-! ### 3. Explicit computation of `u_1` and its quadratic expansion at `x_0 = (0, 1/2)` -/

lemma phiK_counter_eq {k : ℕ} (hk : 1 ≤ k) (y' : Fin 1 → ℝ) :
    phiK phiCounter zetaCounter k y' = phiCounter y' := by
  unfold phiK
  by_cases h : (2 / 3 : ℝ) ≤ |y' 0| ∧ |y' 0| ≤ 3 / 2
  · have hphi : phiCounter y' = 1 := by simp [phiCounter, h]
    rw [hphi]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [min_eq_left hk1]
    have hz : zetaK zetaCounter k (y', 0) = 1 := by
      unfold zetaK
      apply zetaCounter_eq_one
      rw [eucNorm_rn2]
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hpow : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / 2 := by
        rw [zpow_neg, zpow_natCast, ← one_div]
        have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
        exact one_div_le_one_div_of_le (by norm_num) h2k
      have hpow_pos : 0 < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
      have habs : |(2 : ℝ) ^ (-(k : ℤ)) * y' 0| ≤ 3 / 4 := by
        rw [abs_mul, abs_of_pos hpow_pos]
        nlinarith [h.2]
      have hsq : ((2 : ℝ) ^ (-(k : ℤ)) * y' 0) ^ 2 < 1 := by
        nlinarith [sq_abs ((2 : ℝ) ^ (-(k : ℤ)) * y' 0), abs_nonneg ((2 : ℝ) ^ (-(k : ℤ)) * y' 0)]
      exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    rw [hz, mul_one]
  · have hphi : phiCounter y' = 0 := by simp [phiCounter, h]
    rw [hphi]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    rw [min_eq_left hk0, mul_zero]

noncomputable def U1_formula (x₁ d : ℝ) : ℝ :=
  (1 / Real.pi) *
    (Real.arctan ((3 / 2 - x₁) / d) - Real.arctan ((2 / 3 - x₁) / d) +
     Real.arctan ((3 / 2 + x₁) / d) - Real.arctan ((2 / 3 + x₁) / d))

lemma integral_poisson_Icc (x₁ d a b : ℝ) (hd : 0 < d) (hab : a ≤ b) :
    ∫ y in Icc a b, (1 / Real.pi) * d / ((x₁ - y) ^ 2 + d ^ 2) =
      (1 / Real.pi) * (Real.arctan ((b - x₁) / d) - Real.arctan ((a - x₁) / d)) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ y ∈ uIcc a b,
      HasDerivAt (fun y => (1 / Real.pi) * Real.arctan ((y - x₁) / d))
        ((1 / Real.pi) * d / ((x₁ - y) ^ 2 + d ^ 2)) y := by
    intro y _
    have h1 : HasDerivAt (fun y => (y - x₁) / d) (1 / d) y :=
      ((hasDerivAt_id y).sub_const x₁).div_const d
    have h2 : HasDerivAt (fun y => Real.arctan ((y - x₁) / d))
        (1 / (1 + ((y - x₁) / d) ^ 2) * (1 / d)) y := by
      have hc := (Real.hasDerivAt_arctan ((y - x₁) / d)).comp y h1
      simpa only [Function.comp_def] using hc
    have h3 := h2.const_mul (1 / Real.pi)
    have hval : (1 / Real.pi) * (1 / (1 + ((y - x₁) / d) ^ 2) * (1 / d)) =
        (1 / Real.pi) * d / ((x₁ - y) ^ 2 + d ^ 2) := by
      have hd_ne : d ≠ 0 := hd.ne'
      have hden : (x₁ - y) ^ 2 + d ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + ((y - x₁) / d) ^ 2 ≠ 0 := by positivity
      field_simp [hd_ne, hden, hden2]
      ring
    rwa [hval] at h3
  have hint : IntervalIntegrable (fun y => (1 / Real.pi) * d / ((x₁ - y) ^ 2 + d ^ 2)) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    refine Continuous.div continuous_const ?_ (fun y => by positivity)
    exact ((continuous_const.sub continuous_id).pow 2).add continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

lemma approxU_one_eq (x : Rn 2) (t : ℝ) (hx : 0 < x.2) (ht : 0 < t) :
    approxU 2 phiCounter zetaCounter fCounter 1 x t = U1_formula (x.1 0) (x.2 + t) := by
  unfold approxU
  have hf1 : ∀ y s, fK fCounter zetaCounter 1 y (approxU 2 phiCounter zetaCounter fCounter 0 y s) = 0 := by
    intro y s
    simp [fK, approxU, fCounter_zero]
  simp only [hf1, mul_zero, integral_zero, add_zero]
  have hphi : ∀ y', phiK phiCounter zetaCounter 1 y' = phiCounter y' := fun y' => phiK_counter_eq le_rfl y'
  simp_rw [hphi, poissonKernel_two]
  have hfun : (∫ y' : Fin 1 → ℝ, (1 / Real.pi) * (x.2 + t) / (((x.1 - y') 0) ^ 2 + (x.2 + t) ^ 2) *
      phiCounter y') =
      ∫ y : ℝ, (1 / Real.pi) * (x.2 + t) / ((x.1 0 - y) ^ 2 + (x.2 + t) ^ 2) *
        (if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then 1 else 0) := by
    have hmp := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
      (fun y : ℝ => (1 / Real.pi) * (x.2 + t) / ((x.1 0 - y) ^ 2 + (x.2 + t) ^ 2) *
        (if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then 1 else 0))
    rw [← hmp]
    rfl
  rw [hfun]
  set d := x.2 + t
  have hd : 0 < d := by linarith
  set g : ℝ → ℝ := fun y => (1 / Real.pi) * d / ((x.1 0 - y) ^ 2 + d ^ 2)
  have hset : {y : ℝ | (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2} = Icc (-3 / 2) (-2 / 3) ∪ Icc (2 / 3) (3 / 2) := by
    ext y
    simp only [mem_union, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hy : 0 ≤ y
      · right
        rw [abs_of_nonneg hy] at h1 h2
        exact ⟨h1, h2⟩
      · left
        rw [abs_of_neg (not_le.mp hy)] at h1 h2
        exact ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · change (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2
        rw [abs_of_neg (by linarith)]
        exact ⟨by linarith, by linarith⟩
      · change (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2
        rw [abs_of_nonneg (by linarith)]
        exact ⟨h1, h2⟩
  have hind : (fun y : ℝ => g y * (if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then (1 : ℝ) else 0)) =
      (Icc (-3 / 2 : ℝ) (-2 / 3) ∪ Icc (2 / 3) (3 / 2)).indicator g := by
    ext y
    rw [← hset, Set.indicator_apply]
    by_cases hy : (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 <;> simp [hy]
  rw [hind, integral_indicator (measurableSet_Icc.union measurableSet_Icc)]
  have hg_cont : Continuous g := by
    refine Continuous.div continuous_const ?_ (fun y => by positivity)
    exact ((continuous_const.sub continuous_id).pow 2).add continuous_const
  have hdisj : Disjoint (Icc (-3 / 2 : ℝ) (-2 / 3)) (Icc (2 / 3) (3 / 2)) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    linarith [hy1.2, hy2.1]
  rw [setIntegral_union hdisj measurableSet_Icc
    (hg_cont.integrableOn_Icc) (hg_cont.integrableOn_Icc)]
  rw [integral_poisson_Icc (x.1 0) d (-3 / 2) (-2 / 3) hd (by norm_num),
      integral_poisson_Icc (x.1 0) d (2 / 3) (3 / 2) hd (by norm_num)]
  unfold U1_formula
  have h1 : Real.arctan ((-2 / 3 - x.1 0) / d) = -Real.arctan ((2 / 3 + x.1 0) / d) := by
    rw [← Real.arctan_neg]
    congr 1; ring
  have h2 : Real.arctan ((-3 / 2 - x.1 0) / d) = -Real.arctan ((3 / 2 + x.1 0) / d) := by
    rw [← Real.arctan_neg]
    congr 1; ring
  rw [h1, h2]
  ring

/-- Quadratic Taylor bound for `arctan (a + w)` with explicit cubic remainder. -/
lemma arctan_quadratic_bound (a w : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ 2) (hw : |w| ≤ 1 / 2) :
    |Real.arctan (a + w) - Real.arctan a - (w / (1 + a ^ 2) - a / (1 + a ^ 2) ^ 2 * w ^ 2)| ≤
      16 * |w| ^ 3 := by
  have hA : 1 ≤ 1 + a ^ 2 := by nlinarith
  have hA_ne : 1 + a ^ 2 ≠ 0 := by positivity
  let r : ℝ → ℝ := fun s =>
    Real.arctan (a + s) - Real.arctan a - (s / (1 + a ^ 2) - a / (1 + a ^ 2) ^ 2 * s ^ 2)
  let r' : ℝ → ℝ := fun s =>
    ((3 * a ^ 2 - 1) * s ^ 2 + 2 * a * s ^ 3) / ((1 + a ^ 2) ^ 2 * (1 + (a + s) ^ 2))
  have hr0 : r 0 = 0 := by simp [r]
  have hderiv : ∀ s : ℝ, HasDerivAt r (r' s) s := by
    intro s
    have h1 : HasDerivAt (fun s => Real.arctan (a + s)) (1 / (1 + (a + s) ^ 2)) s := by
      have hcomp := (Real.hasDerivAt_arctan (a + s)).comp s ((hasDerivAt_id s).const_add a)
      simpa only [Function.comp_def, id_eq, mul_one] using hcomp
    have h2 : HasDerivAt (fun s => s / (1 + a ^ 2) - a / (1 + a ^ 2) ^ 2 * s ^ 2)
        (1 / (1 + a ^ 2) - 2 * a / (1 + a ^ 2) ^ 2 * s) s := by
      have h2a : HasDerivAt (fun s => s / (1 + a ^ 2)) (1 / (1 + a ^ 2)) s :=
        (hasDerivAt_id s).div_const (1 + a ^ 2)
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have h2b := hsq.const_mul (a / (1 + a ^ 2) ^ 2)
      have hval : 1 / (1 + a ^ 2) - a / (1 + a ^ 2) ^ 2 * (2 * s) =
          1 / (1 + a ^ 2) - 2 * a / (1 + a ^ 2) ^ 2 * s := by ring
      rw [← hval]
      exact h2a.sub h2b
    have h3 := (h1.sub_const (Real.arctan a)).sub h2
    have hval : 1 / (1 + (a + s) ^ 2) - (1 / (1 + a ^ 2) - 2 * a / (1 + a ^ 2) ^ 2 * s) = r' s := by
      have hden : 1 + (a + s) ^ 2 ≠ 0 := by positivity
      simp only [r']
      field_simp [hA_ne, hden]
      ring
    rwa [hval] at h3
  have hderiv_bound : ∀ s : ℝ, |s| ≤ 1 / 2 → |r' s| ≤ 16 * s ^ 2 := by
    intro s hs
    simp only [r']
    have hden_ge : 1 ≤ (1 + a ^ 2) ^ 2 * (1 + (a + s) ^ 2) := by nlinarith
    rw [abs_div, abs_of_pos (by linarith : 0 < (1 + a ^ 2) ^ 2 * (1 + (a + s) ^ 2))]
    refine (div_le_self (abs_nonneg _) hden_ge).trans ?_
    have h1 : |(3 * a ^ 2 - 1) * s ^ 2 + 2 * a * s ^ 3| ≤
        |3 * a ^ 2 - 1| * s ^ 2 + 2 * a * |s| * s ^ 2 := by
      calc |(3 * a ^ 2 - 1) * s ^ 2 + 2 * a * s ^ 3|
          ≤ |(3 * a ^ 2 - 1) * s ^ 2| + |2 * a * s ^ 3| := abs_add_le _ _
        _ = |3 * a ^ 2 - 1| * s ^ 2 + 2 * a * |s| * s ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s),
              abs_of_nonneg (by positivity : 0 ≤ 2 * a)]
            have : |s ^ 3| = |s| * s ^ 2 := by
              rw [abs_pow, pow_succ, sq_abs]; ring
            rw [this]; ring
    have h3a : |3 * a ^ 2 - 1| ≤ 11 := by rw [abs_le]; constructor <;> nlinarith
    have h2a : 2 * a * |s| ≤ 2 := by nlinarith
    have hcomb : |3 * a ^ 2 - 1| * s ^ 2 + 2 * a * |s| * s ^ 2 ≤ 16 * s ^ 2 := by
      nlinarith [sq_nonneg s]
    exact h1.trans hcomb
  rcases lt_trichotomy w 0 with hwn | rfl | hwp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope r r' hwn
      (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ => hderiv s)
    have hcw : |c| ≤ |w| := by
      rw [abs_of_neg hwn, abs_le]
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hrw : r w = w * r' c := by
      rw [hr0, zero_sub, zero_sub] at hslope
      have hw_ne : w ≠ 0 := hwn.ne
      field_simp [hw_ne] at hslope
      linarith
    change |r w| ≤ 16 * |w| ^ 3
    rw [hrw, abs_mul]
    have hb := hderiv_bound c (hcw.trans hw)
    have hcsq : c ^ 2 ≤ |w| ^ 2 := by
      rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg c) hcw 2
    have hstep : |w| * |r' c| ≤ |w| * (16 * |w| ^ 2) :=
      mul_le_mul_of_nonneg_left (hb.trans (by linarith)) (abs_nonneg w)
    linarith [show |w| * (16 * |w| ^ 2) = 16 * |w| ^ 3 by ring]
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope r r' hwp
      (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ => hderiv s)
    have hcw : |c| ≤ |w| := by
      rw [abs_of_pos hwp, abs_of_pos hc.1]
      exact hc.2.le
    have hrw : r w = w * r' c := by
      rw [hr0, sub_zero, sub_zero] at hslope
      have hw_ne : w ≠ 0 := hwp.ne'
      field_simp [hw_ne] at hslope
      linarith
    change |r w| ≤ 16 * |w| ^ 3
    rw [hrw, abs_mul]
    have hb := hderiv_bound c (hcw.trans hw)
    have hcsq : c ^ 2 ≤ |w| ^ 2 := by
      rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg c) hcw 2
    have hstep : |w| * |r' c| ≤ |w| * (16 * |w| ^ 2) :=
      mul_le_mul_of_nonneg_left (hb.trans (by linarith)) (abs_nonneg w)
    linarith [show |w| * (16 * |w| ^ 2) = 16 * |w| ^ 3 by ring]

lemma pair_arctan_alg_identity (a z₁ z₂ : ℝ) (hd : 1 + z₂ ≠ 0) :
    ((z₁ - a * z₂) / (1 + z₂) + (-z₁ - a * z₂) / (1 + z₂)) / (1 + a ^ 2) -
      a / (1 + a ^ 2) ^ 2 * (((z₁ - a * z₂) / (1 + z₂)) ^ 2 + ((-z₁ - a * z₂) / (1 + z₂)) ^ 2) -
      ((-2 * a / (1 + a ^ 2)) * z₂ - (2 * a / (1 + a ^ 2) ^ 2) * (z₁ ^ 2 - z₂ ^ 2)) =
      -(2 * a / (1 + a ^ 2)) * (z₂ ^ 3 / (1 + z₂)) +
      (2 * a / (1 + a ^ 2) ^ 2) * ((z₁ ^ 2 + a ^ 2 * z₂ ^ 2) * (2 * z₂ + z₂ ^ 2) / (1 + z₂) ^ 2) := by
  have hA : 1 + a ^ 2 ≠ 0 := by positivity
  field_simp [hd, hA]
  ring

lemma pair_arctan_err_bound (a z₁ z₂ : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ 3 / 2)
    (hz₁ : |z₁| ≤ 1 / 8) (hz₂ : |z₂| ≤ 1 / 8) :
    |-(2 * a / (1 + a ^ 2)) * (z₂ ^ 3 / (1 + z₂)) +
      (2 * a / (1 + a ^ 2) ^ 2) * ((z₁ ^ 2 + a ^ 2 * z₂ ^ 2) * (2 * z₂ + z₂ ^ 2) / (1 + z₂) ^ 2)| ≤
      40 * (|z₁| + |z₂|) ^ 3 := by
  have hd_ge : (7 : ℝ) / 8 ≤ 1 + z₂ := by linarith [(abs_le.mp hz₂).1]
  have hd_pos : 0 < 1 + z₂ := by linarith
  have hA_ge : 1 ≤ 1 + a ^ 2 := by nlinarith
  have hs_nonneg : 0 ≤ |z₁| + |z₂| := by positivity
  have hterm1 : |-(2 * a / (1 + a ^ 2)) * (z₂ ^ 3 / (1 + z₂))| ≤ 4 * (|z₁| + |z₂|) ^ 3 := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * a / (1 + a ^ 2))]
    have h2a : 2 * a / (1 + a ^ 2) ≤ 3 := (div_le_self (by linarith) hA_ge).trans (by linarith)
    have hz3 : |z₂ ^ 3 / (1 + z₂)| ≤ (8 / 7) * |z₂| ^ 3 := by
      rw [abs_div, abs_of_pos hd_pos, abs_pow, div_le_iff₀ hd_pos]
      have hmul := mul_le_mul_of_nonneg_left hd_ge (show 0 ≤ (8 / 7) * |z₂| ^ 3 by positivity)
      linarith [show (8 / 7) * |z₂| ^ 3 * (7 / 8) = |z₂| ^ 3 by ring]
    have hpow : |z₂| ^ 3 ≤ (|z₁| + |z₂|) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg z₂) (by linarith [abs_nonneg z₁]) 3
    have hz3' : |z₂ ^ 3 / (1 + z₂)| ≤ (8 / 7) * (|z₁| + |z₂|) ^ 3 := hz3.trans (by linarith)
    have hstep := mul_le_mul h2a hz3' (abs_nonneg _) (by norm_num)
    linarith [pow_nonneg hs_nonneg 3]
  have hterm2 : |(2 * a / (1 + a ^ 2) ^ 2) * ((z₁ ^ 2 + a ^ 2 * z₂ ^ 2) * (2 * z₂ + z₂ ^ 2) / (1 + z₂) ^ 2)| ≤
      36 * (|z₁| + |z₂|) ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * a / (1 + a ^ 2) ^ 2)]
    have h2a : 2 * a / (1 + a ^ 2) ^ 2 ≤ 3 :=
      (div_le_self (by linarith) (by nlinarith : 1 ≤ (1 + a ^ 2) ^ 2)).trans (by linarith)
    have hsq : z₁ ^ 2 + a ^ 2 * z₂ ^ 2 ≤ (9 / 4) * (|z₁| + |z₂|) ^ 2 := by
      have h1 : z₁ ^ 2 ≤ (|z₁| + |z₂|) ^ 2 := by
        rw [← sq_abs z₁]; exact pow_le_pow_left₀ (abs_nonneg z₁) (by linarith [abs_nonneg z₂]) 2
      have h2 : z₂ ^ 2 ≤ (|z₁| + |z₂|) ^ 2 := by
        rw [← sq_abs z₂]; exact pow_le_pow_left₀ (abs_nonneg z₂) (by linarith [abs_nonneg z₁]) 2
      have ha_sq : a ^ 2 ≤ 9 / 4 := by nlinarith
      have h3 : a ^ 2 * z₂ ^ 2 ≤ (9 / 4) * (|z₁| + |z₂|) ^ 2 :=
        mul_le_mul ha_sq h2 (sq_nonneg z₂) (by norm_num)
      -- wait: 1 + 9/4 = 13/4, better use 4*(|z1|+|z2|)^2!
      -- Wait: actually z1^2 + (9/4) z2^2 ≤ (9/4) (z1^2 + z2^2) ≤ (9/4) (|z1|+|z2|)^2!
      have hsum : z₁ ^ 2 + z₂ ^ 2 ≤ (|z₁| + |z₂|) ^ 2 := by
        nlinarith [sq_abs z₁, sq_abs z₂, abs_nonneg z₁, abs_nonneg z₂]
      have ha_mul : a ^ 2 * z₂ ^ 2 ≤ (9 / 4) * z₂ ^ 2 := mul_le_mul_of_nonneg_right ha_sq (sq_nonneg z₂)
      linarith [sq_nonneg z₁]
    have hlin : |2 * z₂ + z₂ ^ 2| ≤ 3 * (|z₁| + |z₂|) := by
      calc |2 * z₂ + z₂ ^ 2| ≤ |2 * z₂| + |z₂ ^ 2| := abs_add_le _ _
        _ = 2 * |z₂| + |z₂| ^ 2 := by rw [abs_mul, abs_of_nonneg (by norm_num), abs_pow]
        _ ≤ 3 * (|z₁| + |z₂|) := by nlinarith [abs_nonneg z₁, abs_nonneg z₂]
    have hfrac : |(z₁ ^ 2 + a ^ 2 * z₂ ^ 2) * (2 * z₂ + z₂ ^ 2) / (1 + z₂) ^ 2| ≤
        12 * (|z₁| + |z₂|) ^ 3 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hd_pos), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ z₁ ^ 2 + a ^ 2 * z₂ ^ 2),
        div_le_iff₀ (sq_pos_of_pos hd_pos)]
      have hprod : (z₁ ^ 2 + a ^ 2 * z₂ ^ 2) * |2 * z₂ + z₂ ^ 2| ≤
          (27 / 4) * (|z₁| + |z₂|) ^ 3 := by
        have hmul := mul_le_mul hsq hlin (abs_nonneg _) (by positivity)
        linarith [show ((9 / 4) * (|z₁| + |z₂|) ^ 2) * (3 * (|z₁| + |z₂|)) =
          (27 / 4) * (|z₁| + |z₂|) ^ 3 by ring]
      have hd2 : (49 : ℝ) / 64 ≤ (1 + z₂) ^ 2 := by nlinarith
      have hmul2 : 12 * (|z₁| + |z₂|) ^ 3 * ((49 : ℝ) / 64) ≤ 12 * (|z₁| + |z₂|) ^ 3 * (1 + z₂) ^ 2 :=
        mul_le_mul_of_nonneg_left hd2 (by positivity)
      linarith [pow_nonneg hs_nonneg 3]
    have hmul3 := mul_le_mul h2a hfrac (abs_nonneg _) (by norm_num)
    linarith
  exact (abs_add_le _ _).trans (by linarith)

lemma pair_arctan_expansion (a z₁ z₂ : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ 3 / 2)
    (hz₁ : |z₁| ≤ 1 / 8) (hz₂ : |z₂| ≤ 1 / 8) :
    |(Real.arctan ((a - z₁) / (1 + z₂)) + Real.arctan ((a + z₁) / (1 + z₂)) - 2 * Real.arctan a) -
      ((-2 * a / (1 + a ^ 2)) * z₂ - (2 * a / (1 + a ^ 2) ^ 2) * (z₁ ^ 2 - z₂ ^ 2))| ≤
      400 * (|z₁| + |z₂|) ^ 3 := by
  have hd_ge : (7 : ℝ) / 8 ≤ 1 + z₂ := by linarith [(abs_le.mp hz₂).1]
  have hd_pos : 0 < 1 + z₂ := by linarith
  have hd_ne : 1 + z₂ ≠ 0 := hd_pos.ne'
  have hwp_eq : a + (z₁ - a * z₂) / (1 + z₂) = (a + z₁) / (1 + z₂) := by
    field_simp [hd_ne]; ring
  have hwm_eq : a + (-z₁ - a * z₂) / (1 + z₂) = (a - z₁) / (1 + z₂) := by
    field_simp [hd_ne]; ring
  have hwp_le : |(z₁ - a * z₂) / (1 + z₂)| ≤ 2 * (|z₁| + |z₂|) := by
    rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    have h1 : |z₁ - a * z₂| ≤ |z₁| + (3 / 2) * |z₂| := by
      calc |z₁ - a * z₂| ≤ |z₁| + |a * z₂| := abs_sub _ _
        _ = |z₁| + a * |z₂| := by rw [abs_mul, abs_of_nonneg ha]
        _ ≤ |z₁| + (3 / 2) * |z₂| := by nlinarith [abs_nonneg z₂]
    nlinarith [abs_nonneg z₁, abs_nonneg z₂]
  have hwm_le : |(-z₁ - a * z₂) / (1 + z₂)| ≤ 2 * (|z₁| + |z₂|) := by
    rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    have h1 : |-z₁ - a * z₂| ≤ |z₁| + (3 / 2) * |z₂| := by
      calc |-z₁ - a * z₂| ≤ |-z₁| + |a * z₂| := abs_sub _ _
        _ = |z₁| + a * |z₂| := by rw [abs_neg, abs_mul, abs_of_nonneg ha]
        _ ≤ |z₁| + (3 / 2) * |z₂| := by nlinarith [abs_nonneg z₂]
    nlinarith [abs_nonneg z₁, abs_nonneg z₂]
  have hbp := arctan_quadratic_bound a ((z₁ - a * z₂) / (1 + z₂)) ha (by linarith) (hwp_le.trans (by linarith))
  have hbm := arctan_quadratic_bound a ((-z₁ - a * z₂) / (1 + z₂)) ha (by linarith) (hwm_le.trans (by linarith))
  rw [hwp_eq] at hbp
  rw [hwm_eq] at hbm
  have herr_bound : |(((z₁ - a * z₂) / (1 + z₂) + (-z₁ - a * z₂) / (1 + z₂)) / (1 + a ^ 2) -
      a / (1 + a ^ 2) ^ 2 * (((z₁ - a * z₂) / (1 + z₂)) ^ 2 + ((-z₁ - a * z₂) / (1 + z₂)) ^ 2)) -
      ((-2 * a / (1 + a ^ 2)) * z₂ - (2 * a / (1 + a ^ 2) ^ 2) * (z₁ ^ 2 - z₂ ^ 2))| ≤
      40 * (|z₁| + |z₂|) ^ 3 := by
    rw [pair_arctan_alg_identity a z₁ z₂ hd_ne]
    exact pair_arctan_err_bound a z₁ z₂ ha ha2 hz₁ hz₂
  have htot : (Real.arctan ((a - z₁) / (1 + z₂)) + Real.arctan ((a + z₁) / (1 + z₂)) - 2 * Real.arctan a) -
      ((-2 * a / (1 + a ^ 2)) * z₂ - (2 * a / (1 + a ^ 2) ^ 2) * (z₁ ^ 2 - z₂ ^ 2)) =
      (Real.arctan ((a - z₁) / (1 + z₂)) - Real.arctan a -
        ((-z₁ - a * z₂) / (1 + z₂) / (1 + a ^ 2) - a / (1 + a ^ 2) ^ 2 * ((-z₁ - a * z₂) / (1 + z₂)) ^ 2)) +
      (Real.arctan ((a + z₁) / (1 + z₂)) - Real.arctan a -
        ((z₁ - a * z₂) / (1 + z₂) / (1 + a ^ 2) - a / (1 + a ^ 2) ^ 2 * ((z₁ - a * z₂) / (1 + z₂)) ^ 2)) +
      ((((z₁ - a * z₂) / (1 + z₂) + (-z₁ - a * z₂) / (1 + z₂)) / (1 + a ^ 2) -
        a / (1 + a ^ 2) ^ 2 * (((z₁ - a * z₂) / (1 + z₂)) ^ 2 + ((-z₁ - a * z₂) / (1 + z₂)) ^ 2)) -
        ((-2 * a / (1 + a ^ 2)) * z₂ - (2 * a / (1 + a ^ 2) ^ 2) * (z₁ ^ 2 - z₂ ^ 2))) := by
    ring
  rw [htot]
  have hp3 : |(z₁ - a * z₂) / (1 + z₂)| ^ 3 ≤ 8 * (|z₁| + |z₂|) ^ 3 := by
    calc |(z₁ - a * z₂) / (1 + z₂)| ^ 3 ≤ (2 * (|z₁| + |z₂|)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hwp_le 3
      _ = 8 * (|z₁| + |z₂|) ^ 3 := by ring
  have hm3 : |(-z₁ - a * z₂) / (1 + z₂)| ^ 3 ≤ 8 * (|z₁| + |z₂|) ^ 3 := by
    calc |(-z₁ - a * z₂) / (1 + z₂)| ^ 3 ≤ (2 * (|z₁| + |z₂|)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hwm_le 3
      _ = 8 * (|z₁| + |z₂|) ^ 3 := by ring
  have htri : |((Real.arctan ((a - z₁) / (1 + z₂)) - Real.arctan a -
        ((-z₁ - a * z₂) / (1 + z₂) / (1 + a ^ 2) - a / (1 + a ^ 2) ^ 2 * ((-z₁ - a * z₂) / (1 + z₂)) ^ 2)) +
      (Real.arctan ((a + z₁) / (1 + z₂)) - Real.arctan a -
        ((z₁ - a * z₂) / (1 + z₂) / (1 + a ^ 2) - a / (1 + a ^ 2) ^ 2 * ((z₁ - a * z₂) / (1 + z₂)) ^ 2))) +
      ((((z₁ - a * z₂) / (1 + z₂) + (-z₁ - a * z₂) / (1 + z₂)) / (1 + a ^ 2) -
        a / (1 + a ^ 2) ^ 2 * (((z₁ - a * z₂) / (1 + z₂)) ^ 2 + ((-z₁ - a * z₂) / (1 + z₂)) ^ 2)) -
        ((-2 * a / (1 + a ^ 2)) * z₂ - (2 * a / (1 + a ^ 2) ^ 2) * (z₁ ^ 2 - z₂ ^ 2)))| ≤
      |Real.arctan ((a - z₁) / (1 + z₂)) - Real.arctan a -
        ((-z₁ - a * z₂) / (1 + z₂) / (1 + a ^ 2) - a / (1 + a ^ 2) ^ 2 * ((-z₁ - a * z₂) / (1 + z₂)) ^ 2)| +
      |Real.arctan ((a + z₁) / (1 + z₂)) - Real.arctan a -
        ((z₁ - a * z₂) / (1 + z₂) / (1 + a ^ 2) - a / (1 + a ^ 2) ^ 2 * ((z₁ - a * z₂) / (1 + z₂)) ^ 2)| +
      |(((z₁ - a * z₂) / (1 + z₂) + (-z₁ - a * z₂) / (1 + z₂)) / (1 + a ^ 2) -
        a / (1 + a ^ 2) ^ 2 * (((z₁ - a * z₂) / (1 + z₂)) ^ 2 + ((-z₁ - a * z₂) / (1 + z₂)) ^ 2)) -
        ((-2 * a / (1 + a ^ 2)) * z₂ - (2 * a / (1 + a ^ 2) ^ 2) * (z₁ ^ 2 - z₂ ^ 2))| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hcub_nn : 0 ≤ (|z₁| + |z₂|) ^ 3 := by positivity
  linarith

noncomputable def alpha : ℝ := 60 / (169 * Real.pi)

lemma alpha_bounds : (1 : ℝ) / 12 < alpha ∧ alpha < 1 / 8 := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  unfold alpha
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

lemma U1_expansion (z₁ z₂ : ℝ) (hz₁ : |z₁| ≤ 1 / 8) (hz₂ : |z₂| ≤ 1 / 8) :
    |(U1_formula z₁ (1 + z₂) - cStar) - alpha * (z₁ ^ 2 - z₂ ^ 2)| ≤
      300 * (|z₁| + |z₂|) ^ 3 := by
  have h1 := pair_arctan_expansion (3 / 2) z₁ z₂ (by norm_num) (by norm_num) hz₁ hz₂
  have h2 := pair_arctan_expansion (2 / 3) z₁ z₂ (by norm_num) (by norm_num) hz₁ hz₂
  let E1 := (Real.arctan ((3 / 2 - z₁) / (1 + z₂)) + Real.arctan ((3 / 2 + z₁) / (1 + z₂)) - 2 * Real.arctan (3 / 2)) -
      ((-2 * (3 / 2) / (1 + (3 / 2) ^ 2)) * z₂ - (2 * (3 / 2) / (1 + (3 / 2) ^ 2) ^ 2) * (z₁ ^ 2 - z₂ ^ 2))
  let E2 := (Real.arctan ((2 / 3 - z₁) / (1 + z₂)) + Real.arctan ((2 / 3 + z₁) / (1 + z₂)) - 2 * Real.arctan (2 / 3)) -
      ((-2 * (2 / 3) / (1 + (2 / 3) ^ 2)) * z₂ - (2 * (2 / 3) / (1 + (2 / 3) ^ 2) ^ 2) * (z₁ ^ 2 - z₂ ^ 2))
  have hdiff_eq : (U1_formula z₁ (1 + z₂) - cStar) - alpha * (z₁ ^ 2 - z₂ ^ 2) =
      (1 / Real.pi) * (E1 - E2) := by
    simp only [U1_formula, cStar, alpha, E1, E2]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [hdiff_eq, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have hsub : |E1 - E2| ≤ 800 * (|z₁| + |z₂|) ^ 3 := by
    calc |E1 - E2| ≤ |E1| + |E2| := abs_sub E1 E2
      _ ≤ 400 * (|z₁| + |z₂|) ^ 3 + 400 * (|z₁| + |z₂|) ^ 3 := add_le_add h1 h2
      _ = 800 * (|z₁| + |z₂|) ^ 3 := by ring
  have hinv : 1 / Real.pi < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) Real.pi_gt_three
  have hmul := mul_le_mul hinv.le hsub (abs_nonneg _) (by norm_num)
  linarith [pow_nonneg (add_nonneg (abs_nonneg z₁) (abs_nonneg z₂)) 3]

/-! ### 4. Second symmetric difference bound for `C^2` functions on `R` -/

lemma second_symm_diff_bounded_of_contDiffAt {F : ℝ → ℝ} (hF : ContDiffAt ℝ 2 F 0) :
    ∃ M > 0, ∃ δ > 0, ∀ h, 0 < h → h < δ →
      |(F h + F (-h) - 2 * F 0) / h ^ 2| ≤ M := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hF.contDiffOn (m := 2) le_rfl (by norm_num)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hcd_ball : ContDiffOn ℝ 2 F (Metric.ball 0 r) := hu_cd.mono hr_sub
  have hdiff1 : ∀ x ∈ Metric.ball (0 : ℝ) r, DifferentiableAt ℝ F x := by
    intro x hx
    exact (hcd_ball.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
  have hcd_deriv : ContDiffOn ℝ 1 (deriv F) (Metric.ball 0 r) :=
    hcd_ball.deriv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hdiff2 : ∀ x ∈ Metric.ball (0 : ℝ) r, DifferentiableAt ℝ (deriv F) x := by
    intro x hx
    exact (hcd_deriv.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
  have hcont2 : ContinuousAt (deriv (deriv F)) 0 := by
    have h1 : ContDiffOn ℝ 0 (deriv (deriv F)) (Metric.ball 0 r) :=
      hcd_deriv.deriv_of_isOpen Metric.isOpen_ball (by norm_num)
    exact h1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
  obtain ⟨r₂, hr₂_pos, hr₂_bound⟩ := Metric.continuousAt_iff.mp hcont2 1 zero_lt_one
  set δ := min r r₂
  have hδ : 0 < δ := lt_min hr_pos hr₂_pos
  set M := 2 * (|deriv (deriv F) 0| + 1)
  refine ⟨M, by positivity, δ, hδ, ?_⟩
  intro h hh hhδ
  set G : ℝ → ℝ := fun s => F s + F (-s)
  have hG_deriv : ∀ s ∈ Ioo 0 h, HasDerivAt G (deriv F s - deriv F (-s)) s := by
    intro s hs
    have hs1 : s ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hs.1]
      exact hs.2.trans (hhδ.trans_le (min_le_left _ _))
    have hs2 : -s ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos hs.1]
      exact hs.2.trans (hhδ.trans_le (min_le_left _ _))
    have hd1 : HasDerivAt F (deriv F s) s := (hdiff1 s hs1).hasDerivAt
    have hd2 : HasDerivAt (fun t => F (-t)) (-deriv F (-s)) s := by
      have hcomp := (hdiff1 (-s) hs2).hasDerivAt.comp s (hasDerivAt_neg s)
      simpa only [Function.comp_def, mul_neg_one] using hcomp
    have hadd : HasDerivAt G (deriv F s + -deriv F (-s)) s := hd1.add hd2
    rwa [← sub_eq_add_neg] at hadd
  have hG_cont : ContinuousOn G (Icc 0 h) := by
    intro s hs
    have hs1 : s ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (hhδ.trans_le (min_le_left _ _))
    have hs2 : -s ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (hhδ.trans_le (min_le_left _ _))
    exact ((hdiff1 s hs1).continuousAt.add
      ((hdiff1 (-s) hs2).continuousAt.comp continuous_neg.continuousAt)).continuousWithinAt
  obtain ⟨c₁, hc₁, hslope1⟩ := exists_hasDerivAt_eq_slope G (fun s => deriv F s - deriv F (-s))
    hh hG_cont hG_deriv
  have hc1_pos : 0 < c₁ := hc₁.1
  have hF'_cont : ContinuousOn (deriv F) (Icc (-c₁) c₁) := by
    intro s hs
    have hsr : s ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      have hc1_lt : c₁ < r := hc₁.2.trans (hhδ.trans_le (min_le_left _ _))
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (hdiff2 s hsr).continuousAt.continuousWithinAt
  have hF'_deriv : ∀ s ∈ Ioo (-c₁) c₁, HasDerivAt (deriv F) (deriv (deriv F) s) s := by
    intro s hs
    have hsr : s ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      have hc1_lt : c₁ < r := hc₁.2.trans (hhδ.trans_le (min_le_left _ _))
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (hdiff2 s hsr).hasDerivAt
  obtain ⟨c₂, hc₂, hslope2⟩ := exists_hasDerivAt_eq_slope (deriv F) (deriv (deriv F))
    (by linarith : -c₁ < c₁) hF'_cont hF'_deriv
  have hdiff_eq : (F h + F (-h) - 2 * F 0) / h ^ 2 = (2 * c₁ / h) * deriv (deriv F) c₂ := by
    have hh_ne : h ≠ 0 := hh.ne'
    have hc1_ne : c₁ ≠ 0 := hc1_pos.ne'
    have h1 : F h + F (-h) - 2 * F 0 = h * (deriv F c₁ - deriv F (-c₁)) := by
      rw [sub_zero] at hslope1
      change deriv F c₁ - deriv F (-c₁) = (F h + F (-h) - (F 0 + F (-0))) / h at hslope1
      simp only [neg_zero] at hslope1
      field_simp [hh_ne] at hslope1
      linarith
    have h2 : deriv F c₁ - deriv F (-c₁) = 2 * c₁ * deriv (deriv F) c₂ := by
      have : c₁ - -c₁ = 2 * c₁ := by ring
      rw [this] at hslope2
      field_simp [hc1_ne] at hslope2
      linarith
    rw [h1, h2]
    field_simp [hh_ne]
  rw [hdiff_eq, abs_mul]
  have hc2_bound : |deriv (deriv F) c₂| ≤ |deriv (deriv F) 0| + 1 := by
    have hc2_dist : dist c₂ 0 < r₂ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have hc1_lt : c₁ < r₂ := hc₁.2.trans (hhδ.trans_le (min_le_right _ _))
      exact ⟨by linarith [hc₂.1], by linarith [hc₂.2]⟩
    have hdist := hr₂_bound hc2_dist
    rw [Real.dist_eq] at hdist
    have := abs_sub_abs_le_abs_sub (deriv (deriv F) c₂) (deriv (deriv F) 0)
    linarith
  have hratio : |2 * c₁ / h| ≤ 2 := by
    rw [abs_of_pos (div_pos (by linarith) hh), div_le_iff₀ hh]
    linarith [hc₁.2]
  calc |2 * c₁ / h| * |deriv (deriv F) c₂|
      ≤ 2 * (|deriv (deriv F) 0| + 1) := mul_le_mul hratio hc2_bound (abs_nonneg _) (by norm_num)
    _ = M := rfl

/-! ### 5. Pure algebraic second-difference bounds for smooth kernels -/

lemma poisson_symm_diff_bound (a b h : ℝ) (hb : 3 / 8 ≤ b) (hh : 0 < h) (hh8 : h ≤ 1 / 8) :
    |((b / ((a + h) ^ 2 + b ^ 2) + b / ((a - h) ^ 2 + b ^ 2) -
       (b + h) / (a ^ 2 + (b + h) ^ 2) - (b - h) / (a ^ 2 + (b - h) ^ 2)) / h ^ 2)| ≤ 2000 := by
  have hb_pos : 0 < b := by linarith
  have hbm_ge : (1 : ℝ) / 4 ≤ b - h := by linarith
  have h1 : 0 < (a + h) ^ 2 + b ^ 2 := by positivity
  have h2 : 0 < (a - h) ^ 2 + b ^ 2 := by positivity
  have h3 : 0 < a ^ 2 + (b + h) ^ 2 := by positivity
  have h4 : 0 < a ^ 2 + (b - h) ^ 2 := by nlinarith
  have h0 : 0 < a ^ 2 + b ^ 2 := by positivity
  have hpart1 : |(b / ((a + h) ^ 2 + b ^ 2) + b / ((a - h) ^ 2 + b ^ 2) - 2 * b / (a ^ 2 + b ^ 2)) / h ^ 2| ≤ 1000 := by
    have heq : (b / ((a + h) ^ 2 + b ^ 2) + b / ((a - h) ^ 2 + b ^ 2) - 2 * b / (a ^ 2 + b ^ 2)) / h ^ 2 =
        b * (6 * a ^ 2 - 2 * b ^ 2 - 2 * h ^ 2) /
          (((a + h) ^ 2 + b ^ 2) * ((a - h) ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2)) := by
      have hh_ne : h ≠ 0 := hh.ne'
      field_simp [hh_ne, h1.ne', h2.ne', h0.ne']
      ring
    have hden_pos : 0 < ((a + h) ^ 2 + b ^ 2) * ((a - h) ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2) :=
      mul_pos (mul_pos h1 h2) h0
    rw [heq, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hnum : |b * (6 * a ^ 2 - 2 * b ^ 2 - 2 * h ^ 2)| ≤ 8 * b * (a ^ 2 + b ^ 2) := by
      rw [abs_mul, abs_of_pos hb_pos]
      have : |6 * a ^ 2 - 2 * b ^ 2 - 2 * h ^ 2| ≤ 8 * (a ^ 2 + b ^ 2) := by
        rw [abs_le]; constructor <;> nlinarith
      nlinarith
    have hden : b ^ 4 * (a ^ 2 + b ^ 2) ≤
        ((a + h) ^ 2 + b ^ 2) * ((a - h) ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2) := by
      have h1' : b ^ 2 ≤ (a + h) ^ 2 + b ^ 2 := by nlinarith
      have h2' : b ^ 2 ≤ (a - h) ^ 2 + b ^ 2 := by nlinarith
      have h12 : b ^ 4 ≤ ((a + h) ^ 2 + b ^ 2) * ((a - h) ^ 2 + b ^ 2) := by
        have := mul_le_mul h1' h2' (sq_nonneg b) h1.le
        linarith [show b ^ 2 * b ^ 2 = b ^ 4 by ring]
      exact mul_le_mul_of_nonneg_right h12 h0.le
    have hb3 : (8 : ℝ) ≤ 1000 * b ^ 3 := by
      have : (3 / 8 : ℝ) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by norm_num) hb 3
      linarith
    have hb4 : 8 * b ≤ 1000 * b ^ 4 := by
      have := mul_le_mul_of_nonneg_right hb3 hb_pos.le
      linarith [show 1000 * b ^ 3 * b = 1000 * b ^ 4 by ring]
    calc |b * (6 * a ^ 2 - 2 * b ^ 2 - 2 * h ^ 2)|
        ≤ 8 * b * (a ^ 2 + b ^ 2) := hnum
      _ ≤ (1000 * b ^ 4) * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_right hb4 h0.le
      _ = 1000 * (b ^ 4 * (a ^ 2 + b ^ 2)) := by ring
      _ ≤ 1000 * (((a + h) ^ 2 + b ^ 2) * ((a - h) ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2)) :=
          mul_le_mul_of_nonneg_left hden (by norm_num)
  have hpart2 : |((b + h) / (a ^ 2 + (b + h) ^ 2) + (b - h) / (a ^ 2 + (b - h) ^ 2) - 2 * b / (a ^ 2 + b ^ 2)) / h ^ 2| ≤ 1000 := by
    have heq : ((b + h) / (a ^ 2 + (b + h) ^ 2) + (b - h) / (a ^ 2 + (b - h) ^ 2) - 2 * b / (a ^ 2 + b ^ 2)) / h ^ 2 =
        2 * b * (b ^ 2 - 3 * a ^ 2 - h ^ 2) /
          ((a ^ 2 + (b + h) ^ 2) * (a ^ 2 + (b - h) ^ 2) * (a ^ 2 + b ^ 2)) := by
      have hh_ne : h ≠ 0 := hh.ne'
      field_simp [hh_ne, h3.ne', h4.ne', h0.ne']
      ring
    have hden_pos : 0 < (a ^ 2 + (b + h) ^ 2) * (a ^ 2 + (b - h) ^ 2) * (a ^ 2 + b ^ 2) :=
      mul_pos (mul_pos h3 h4) h0
    rw [heq, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hnum : |2 * b * (b ^ 2 - 3 * a ^ 2 - h ^ 2)| ≤ 8 * b * (a ^ 2 + b ^ 2) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * b)]
      have : |b ^ 2 - 3 * a ^ 2 - h ^ 2| ≤ 4 * (a ^ 2 + b ^ 2) := by
        rw [abs_le]; constructor <;> nlinarith
      nlinarith
    have hden : (1 / 16) * b ^ 2 * (a ^ 2 + b ^ 2) ≤
        (a ^ 2 + (b + h) ^ 2) * (a ^ 2 + (b - h) ^ 2) * (a ^ 2 + b ^ 2) := by
      have h3' : b ^ 2 ≤ a ^ 2 + (b + h) ^ 2 := by nlinarith
      have h4' : 1 / 16 ≤ a ^ 2 + (b - h) ^ 2 := by nlinarith
      have h34 : (1 / 16) * b ^ 2 ≤ (a ^ 2 + (b + h) ^ 2) * (a ^ 2 + (b - h) ^ 2) := by
        have := mul_le_mul h3' h4' (by norm_num) h3.le
        linarith
      exact mul_le_mul_of_nonneg_right h34 h0.le
    have hb1 : 8 * b ≤ 1000 * ((1 / 16) * b ^ 2) := by nlinarith
    calc |2 * b * (b ^ 2 - 3 * a ^ 2 - h ^ 2)|
        ≤ 8 * b * (a ^ 2 + b ^ 2) := hnum
      _ ≤ (1000 * ((1 / 16) * b ^ 2)) * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_right hb1 h0.le
      _ = 1000 * ((1 / 16) * b ^ 2 * (a ^ 2 + b ^ 2)) := by ring
      _ ≤ 1000 * ((a ^ 2 + (b + h) ^ 2) * (a ^ 2 + (b - h) ^ 2) * (a ^ 2 + b ^ 2)) :=
          mul_le_mul_of_nonneg_left hden (by norm_num)
  have hsplit : (b / ((a + h) ^ 2 + b ^ 2) + b / ((a - h) ^ 2 + b ^ 2) -
      (b + h) / (a ^ 2 + (b + h) ^ 2) - (b - h) / (a ^ 2 + (b - h) ^ 2)) / h ^ 2 =
      (b / ((a + h) ^ 2 + b ^ 2) + b / ((a - h) ^ 2 + b ^ 2) - 2 * b / (a ^ 2 + b ^ 2)) / h ^ 2 -
      ((b + h) / (a ^ 2 + (b + h) ^ 2) + (b - h) / (a ^ 2 + (b - h) ^ 2) - 2 * b / (a ^ 2 + b ^ 2)) / h ^ 2 := by
    ring
  rw [hsplit]
  exact (abs_sub _ _).trans (by linarith)

lemma abs_log_div_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |Real.log (u / v)| ≤ |u - v| / min u v := by
  have h1 : Real.log (u / v) ≤ (u - v) / v := by
    calc Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu hv)
      _ = (u - v) / v := by field_simp [hv.ne']
  have h2 : -Real.log (u / v) ≤ (v - u) / u := by
    rw [← Real.log_inv, inv_div]
    calc Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv hu)
      _ = (v - u) / u := by field_simp [hu.ne']
  rw [abs_le]
  have hm_pos : 0 < min u v := lt_min hu hv
  constructor
  · have : -Real.log (u / v) ≤ |u - v| / min u v := by
      calc -Real.log (u / v) ≤ (v - u) / u := h2
        _ ≤ |u - v| / u := by
            apply div_le_div_of_nonneg_right _ hu.le
            have := neg_le_abs (u - v)
            linarith
        _ ≤ |u - v| / min u v :=
            div_le_div_of_nonneg_left (abs_nonneg _) hm_pos (min_le_left u v)
    linarith
  · calc Real.log (u / v) ≤ (u - v) / v := h1
      _ ≤ |u - v| / v := div_le_div_of_nonneg_right (le_abs_self _) hv.le
      _ ≤ |u - v| / min u v :=
          div_le_div_of_nonneg_left (abs_nonneg _) hm_pos (min_le_right u v)

lemma log_refl_symm_diff_bound (a b h : ℝ) (hb : 3 / 8 ≤ b) (hh : 0 < h) (hh8 : h ≤ 1 / 8) :
    |(Real.log ((a + h) ^ 2 + b ^ 2) + Real.log ((a - h) ^ 2 + b ^ 2) -
      Real.log (a ^ 2 + (b + h) ^ 2) - Real.log (a ^ 2 + (b - h) ^ 2)) / h ^ 2| ≤ 100 := by
  have h1 : 0 < (a + h) ^ 2 + b ^ 2 := by positivity
  have h2 : 0 < (a - h) ^ 2 + b ^ 2 := by positivity
  have h3 : 0 < a ^ 2 + (b + h) ^ 2 := by positivity
  have h4 : 0 < a ^ 2 + (b - h) ^ 2 := by nlinarith
  set u := ((a + h) ^ 2 + b ^ 2) * ((a - h) ^ 2 + b ^ 2)
  set v := (a ^ 2 + (b + h) ^ 2) * (a ^ 2 + (b - h) ^ 2)
  have hu : 0 < u := mul_pos h1 h2
  have hv : 0 < v := mul_pos h3 h4
  have hlog_eq : Real.log ((a + h) ^ 2 + b ^ 2) + Real.log ((a - h) ^ 2 + b ^ 2) -
      Real.log (a ^ 2 + (b + h) ^ 2) - Real.log (a ^ 2 + (b - h) ^ 2) = Real.log (u / v) := by
    rw [Real.log_div hu.ne' hv.ne', Real.log_mul h1.ne' h2.ne', Real.log_mul h3.ne' h4.ne']
    ring
  rw [hlog_eq, abs_div, abs_of_pos (sq_pos_of_pos hh)]
  have huv : u - v = 4 * h ^ 2 * (b ^ 2 - a ^ 2) := by simp only [u, v]; ring
  have hmin : (1 / 16) * (a ^ 2 + b ^ 2) ≤ min u v := by
    refine le_min ?_ ?_
    · have ha1 : a ^ 2 + b ^ 2 ≤ (a + h) ^ 2 + b ^ 2 ∨ a ^ 2 + b ^ 2 ≤ (a - h) ^ 2 + b ^ 2 := by
        by_cases ha : 0 ≤ a
        · left; nlinarith
        · right; nlinarith
      rcases ha1 with hge | hge
      · have hother : 1 / 16 ≤ (a - h) ^ 2 + b ^ 2 := by nlinarith
        nlinarith
      · have hother : 1 / 16 ≤ (a + h) ^ 2 + b ^ 2 := by nlinarith
        nlinarith
    · have h3' : a ^ 2 + b ^ 2 ≤ a ^ 2 + (b + h) ^ 2 := by nlinarith
      have h4' : 1 / 16 ≤ a ^ 2 + (b - h) ^ 2 := by nlinarith
      nlinarith
  have hbound := abs_log_div_le hu hv
  rw [huv, abs_mul, abs_of_pos (by positivity : 0 < 4 * h ^ 2)] at hbound
  have hab : |b ^ 2 - a ^ 2| ≤ a ^ 2 + b ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hm_pos : 0 < min u v := lt_min hu hv
  have hdiv : 4 * h ^ 2 * |b ^ 2 - a ^ 2| / min u v ≤ 64 * h ^ 2 := by
    rw [div_le_iff₀ hm_pos]
    nlinarith [sq_nonneg h]
  have hfinal : |Real.log (u / v)| / h ^ 2 ≤ 64 := by
    rw [div_le_iff₀ (sq_pos_of_pos hh)]
    linarith
  linarith

/-! ### 6. Singular kernel `K_h` and integrability / scaling / divergence bounds -/

noncomputable def K_h (h : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 / (4 * Real.pi * h ^ 2)) *
    Real.log (((z.1 ^ 2 + (z.2 - h) ^ 2) * (z.1 ^ 2 + (z.2 + h) ^ 2)) /
              (((z.1 - h) ^ 2 + z.2 ^ 2) * ((z.1 + h) ^ 2 + z.2 ^ 2)))

lemma K_h_swap (h : ℝ) (z : ℝ × ℝ) : K_h h (z.2, z.1) = -K_h h z := by
  unfold K_h
  have harg : ((z.2 ^ 2 + (z.1 - h) ^ 2) * (z.2 ^ 2 + (z.1 + h) ^ 2)) /
      (((z.2 - h) ^ 2 + z.1 ^ 2) * ((z.2 + h) ^ 2 + z.1 ^ 2)) =
      (((z.1 ^ 2 + (z.2 - h) ^ 2) * (z.1 ^ 2 + (z.2 + h) ^ 2)) /
        (((z.1 - h) ^ 2 + z.2 ^ 2) * ((z.1 + h) ^ 2 + z.2 ^ 2)))⁻¹ := by
    rw [inv_div]
    congr 1 <;> ring
  rw [harg, Real.log_inv]
  ring

lemma K_h_scale (h : ℝ) (hh : 0 < h) (w : ℝ × ℝ) :
    h ^ 2 * K_h h (h * w.1, h * w.2) = K_h 1 w := by
  unfold K_h
  have hh_ne : h ≠ 0 := hh.ne'
  have harg : (((h * w.1) ^ 2 + (h * w.2 - h) ^ 2) * ((h * w.1) ^ 2 + (h * w.2 + h) ^ 2)) /
      ((((h * w.1 - h) ^ 2 + (h * w.2) ^ 2) * ((h * w.1 + h) ^ 2 + (h * w.2) ^ 2))) =
      ((w.1 ^ 2 + (w.2 - 1) ^ 2) * (w.1 ^ 2 + (w.2 + 1) ^ 2)) /
      (((w.1 - 1) ^ 2 + w.2 ^ 2) * ((w.1 + 1) ^ 2 + w.2 ^ 2)) := by
    have hnum : ((h * w.1) ^ 2 + (h * w.2 - h) ^ 2) * ((h * w.1) ^ 2 + (h * w.2 + h) ^ 2) =
        h ^ 4 * ((w.1 ^ 2 + (w.2 - 1) ^ 2) * (w.1 ^ 2 + (w.2 + 1) ^ 2)) := by ring
    have hden : ((h * w.1 - h) ^ 2 + (h * w.2) ^ 2) * ((h * w.1 + h) ^ 2 + (h * w.2) ^ 2) =
        h ^ 4 * (((w.1 - 1) ^ 2 + w.2 ^ 2) * ((w.1 + 1) ^ 2 + w.2 ^ 2)) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 4 hh_ne)]
  rw [harg]
  field_simp [hh_ne, Real.pi_ne_zero]

lemma K_h_sign_pos {h : ℝ} (hh : 0 < h) {z : ℝ × ℝ}
    (hm : 2 * h ≤ max |z.1| |z.2|) (hgt : z.2 ^ 2 < z.1 ^ 2) : 0 < K_h h z := by
  unfold K_h
  have hden_pos : 0 < ((z.1 - h) ^ 2 + z.2 ^ 2) * ((z.1 + h) ^ 2 + z.2 ^ 2) := by
    have hr : 4 * h ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by
      rcases le_max_iff.mp hm with h1 | h2
      · nlinarith [sq_abs z.1, sq_nonneg z.2]
      · nlinarith [sq_abs z.2, sq_nonneg z.1]
    have hiden : ((z.1 - h) ^ 2 + z.2 ^ 2) * ((z.1 + h) ^ 2 + z.2 ^ 2) =
        (z.1 ^ 2 + z.2 ^ 2 + h ^ 2) ^ 2 - 4 * h ^ 2 * z.1 ^ 2 := by ring
    rw [hiden]
    nlinarith [sq_nonneg z.2, sq_pos_of_pos hh]
  have hnum_gt : ((z.1 - h) ^ 2 + z.2 ^ 2) * ((z.1 + h) ^ 2 + z.2 ^ 2) <
      (z.1 ^ 2 + (z.2 - h) ^ 2) * (z.1 ^ 2 + (z.2 + h) ^ 2) := by
    have hsub : (z.1 ^ 2 + (z.2 - h) ^ 2) * (z.1 ^ 2 + (z.2 + h) ^ 2) -
        ((z.1 - h) ^ 2 + z.2 ^ 2) * ((z.1 + h) ^ 2 + z.2 ^ 2) =
        4 * h ^ 2 * (z.1 ^ 2 - z.2 ^ 2) := by ring
    have hpos : 0 < 4 * h ^ 2 * (z.1 ^ 2 - z.2 ^ 2) := mul_pos (by positivity) (by linarith)
    linarith
  have hlog : 0 < Real.log (((z.1 ^ 2 + (z.2 - h) ^ 2) * (z.1 ^ 2 + (z.2 + h) ^ 2)) /
      (((z.1 - h) ^ 2 + z.2 ^ 2) * ((z.1 + h) ^ 2 + z.2 ^ 2))) :=
    Real.log_pos ((one_lt_div hden_pos).mpr hnum_gt)
  exact mul_pos (by positivity) hlog

lemma K_h_sign_neg {h : ℝ} (hh : 0 < h) {z : ℝ × ℝ}
    (hm : 2 * h ≤ max |z.1| |z.2|) (hlt : z.1 ^ 2 < z.2 ^ 2) : K_h h z < 0 := by
  have hswap := K_h_sign_pos hh (z := (z.2, z.1)) (by simpa [max_comm] using hm) hlt
  rw [K_h_swap] at hswap
  linarith

lemma K_h_eq_zero_of_sq_eq (h : ℝ) {z : ℝ × ℝ} (heq : z.1 ^ 2 = z.2 ^ 2) : K_h h z = 0 := by
  unfold K_h
  have hnum : (z.1 ^ 2 + (z.2 - h) ^ 2) * (z.1 ^ 2 + (z.2 + h) ^ 2) =
      ((z.1 - h) ^ 2 + z.2 ^ 2) * ((z.1 + h) ^ 2 + z.2 ^ 2) := by
    have h1 : (z.1 ^ 2 + (z.2 - h) ^ 2) * (z.1 ^ 2 + (z.2 + h) ^ 2) =
        (z.1 ^ 2 + z.2 ^ 2 + h ^ 2) ^ 2 - 4 * h ^ 2 * z.2 ^ 2 := by ring
    have h2 : ((z.1 - h) ^ 2 + z.2 ^ 2) * ((z.1 + h) ^ 2 + z.2 ^ 2) =
        (z.1 ^ 2 + z.2 ^ 2 + h ^ 2) ^ 2 - 4 * h ^ 2 * z.1 ^ 2 := by ring
    rw [h1, h2, heq]
  rw [hnum]
  by_cases h0 : ((z.1 - h) ^ 2 + z.2 ^ 2) * ((z.1 + h) ^ 2 + z.2 ^ 2) = 0
  · simp [h0]
  · rw [div_self h0, Real.log_one, mul_zero]

lemma K_h_abs_bound {h : ℝ} (hh : 0 < h) {z : ℝ × ℝ}
    (hm : 2 * h ≤ max |z.1| |z.2|) :
    |K_h h z| ≤ |z.1 ^ 2 - z.2 ^ 2| / (max |z.1| |z.2|) ^ 4 := by
  set m := max |z.1| |z.2|
  have hm_pos : 0 < m := by linarith
  have hr : m ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by
    rcases max_choice |z.1| |z.2| with h1 | h2
    · rw [show m = |z.1| from h1, sq_abs]; nlinarith [sq_nonneg z.2]
    · rw [show m = |z.2| from h2, sq_abs]; nlinarith [sq_nonneg z.1]
  have h4h : 4 * h ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by nlinarith
  set u := (z.1 ^ 2 + (z.2 - h) ^ 2) * (z.1 ^ 2 + (z.2 + h) ^ 2)
  set v := ((z.1 - h) ^ 2 + z.2 ^ 2) * ((z.1 + h) ^ 2 + z.2 ^ 2)
  have hu_ge : (9 / 16) * m ^ 4 ≤ u := by
    have h1 : u = (z.1 ^ 2 + z.2 ^ 2 + h ^ 2) ^ 2 - 4 * h ^ 2 * z.2 ^ 2 := by simp only [u]; ring
    have h2 : (z.1 ^ 2 + z.2 ^ 2 - h ^ 2) ^ 2 ≤ u := by
      rw [h1]; nlinarith [sq_nonneg z.1]
    have h3 : (3 / 4) * m ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 - h ^ 2 := by nlinarith
    nlinarith [sq_nonneg m]
  have hv_ge : (9 / 16) * m ^ 4 ≤ v := by
    have h1 : v = (z.1 ^ 2 + z.2 ^ 2 + h ^ 2) ^ 2 - 4 * h ^ 2 * z.1 ^ 2 := by simp only [v]; ring
    have h2 : (z.1 ^ 2 + z.2 ^ 2 - h ^ 2) ^ 2 ≤ v := by
      rw [h1]; nlinarith [sq_nonneg z.2]
    have h3 : (3 / 4) * m ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 - h ^ 2 := by nlinarith
    nlinarith [sq_nonneg m]
  have hu : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hv_ge
  have hmin : (9 / 16) * m ^ 4 ≤ min u v := le_min hu_ge hv_ge
  have huv : u - v = 4 * h ^ 2 * (z.1 ^ 2 - z.2 ^ 2) := by simp only [u, v]; ring
  unfold K_h
  change |(1 / (4 * Real.pi * h ^ 2)) * Real.log (u / v)| ≤ |z.1 ^ 2 - z.2 ^ 2| / m ^ 4
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * Real.pi * h ^ 2))]
  have hlog := abs_log_div_le hu hv
  rw [huv, abs_mul, abs_of_pos (by positivity : 0 < 4 * h ^ 2)] at hlog
  have hstep : 4 * h ^ 2 * |z.1 ^ 2 - z.2 ^ 2| / min u v ≤
      4 * h ^ 2 * |z.1 ^ 2 - z.2 ^ 2| / ((9 / 16) * m ^ 4) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hmin
  have hcomb : (1 / (4 * Real.pi * h ^ 2)) * |Real.log (u / v)| ≤
      (16 / (9 * Real.pi)) * (|z.1 ^ 2 - z.2 ^ 2| / m ^ 4) := by
    have hmul := mul_le_mul_of_nonneg_left (hlog.trans hstep) (by positivity : 0 ≤ 1 / (4 * Real.pi * h ^ 2))
    have hsimp : (1 / (4 * Real.pi * h ^ 2)) * (4 * h ^ 2 * |z.1 ^ 2 - z.2 ^ 2| / ((9 / 16) * m ^ 4)) =
        (16 / (9 * Real.pi)) * (|z.1 ^ 2 - z.2 ^ 2| / m ^ 4) := by
      field_simp [hh.ne', Real.pi_ne_zero, hm_pos.ne']
    linarith
  have hconst : 16 / (9 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  exact hcomb.trans (mul_le_of_le_one_left (by positivity) hconst)

lemma K_h_sector_lower {h : ℝ} (hh : 0 < h) {z : ℝ × ℝ}
    (hz1 : 2 * h ≤ z.1) (hz2_lo : 0 ≤ z.2) (hz2_hi : z.2 ≤ z.1 / 2) :
    1 / (12 * z.1 ^ 2) ≤ K_h h z := by
  have hz1_pos : 0 < z.1 := by linarith
  set u := (z.1 ^ 2 + (z.2 - h) ^ 2) * (z.1 ^ 2 + (z.2 + h) ^ 2)
  set v := ((z.1 - h) ^ 2 + z.2 ^ 2) * ((z.1 + h) ^ 2 + z.2 ^ 2)
  have hu_pos : 0 < u := by positivity
  have hv_pos : 0 < v := by
    have h1 : 0 < (z.1 - h) ^ 2 := by nlinarith
    have h2 : 0 < (z.1 + h) ^ 2 := by nlinarith
    positivity
  have hlog : (u - v) / u ≤ Real.log (u / v) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    have h2 : Real.log (v / u) = -Real.log (u / v) := by rw [← Real.log_inv, inv_div]
    rw [h2] at h1
    have h3 : 1 - v / u = (u - v) / u := by field_simp [hu_pos.ne']
    linarith
  have huv : 3 * h ^ 2 * z.1 ^ 2 ≤ u - v := by
    have hsub : u - v = 4 * h ^ 2 * (z.1 ^ 2 - z.2 ^ 2) := by simp only [u, v]; ring
    have hsq : (3 / 4) * z.1 ^ 2 ≤ z.1 ^ 2 - z.2 ^ 2 := by nlinarith
    rw [hsub]
    have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * h ^ 2)
    linarith [show 4 * h ^ 2 * ((3 / 4) * z.1 ^ 2) = 3 * h ^ 2 * z.1 ^ 2 by ring]
  have hu_le : u ≤ (9 / 4) * z.1 ^ 4 := by
    have h1 : u = (z.1 ^ 2 + z.2 ^ 2 + h ^ 2) ^ 2 - 4 * h ^ 2 * z.2 ^ 2 := by simp only [u]; ring
    have h2 : z.1 ^ 2 + z.2 ^ 2 + h ^ 2 ≤ (3 / 2) * z.1 ^ 2 := by nlinarith
    rw [h1]
    nlinarith [sq_nonneg (h * z.2)]
  have hfrac : (4 / 3) * (h ^ 2 / z.1 ^ 2) ≤ (u - v) / u := by
    rw [le_div_iff₀ hu_pos]
    have hstep : (4 / 3) * (h ^ 2 / z.1 ^ 2) * u ≤ (4 / 3) * (h ^ 2 / z.1 ^ 2) * ((9 / 4) * z.1 ^ 4) :=
      mul_le_mul_of_nonneg_left hu_le (by positivity)
    have hsimp : (4 / 3) * (h ^ 2 / z.1 ^ 2) * ((9 / 4) * z.1 ^ 4) = 3 * h ^ 2 * z.1 ^ 2 := by
      field_simp [hz1_pos.ne']; ring
    linarith
  unfold K_h
  change 1 / (12 * z.1 ^ 2) ≤ (1 / (4 * Real.pi * h ^ 2)) * Real.log (u / v)
  have h1 : (1 / (4 * Real.pi * h ^ 2)) * ((4 / 3) * (h ^ 2 / z.1 ^ 2)) ≤
      (1 / (4 * Real.pi * h ^ 2)) * Real.log (u / v) :=
    mul_le_mul_of_nonneg_left (hfrac.trans hlog) (by positivity)
  have h2 : (1 / (4 * Real.pi * h ^ 2)) * ((4 / 3) * (h ^ 2 / z.1 ^ 2)) =
      1 / (3 * Real.pi * z.1 ^ 2) := by
    field_simp [hh.ne', Real.pi_ne_zero, hz1_pos.ne']
  have h3 : 1 / (12 * z.1 ^ 2) ≤ 1 / (3 * Real.pi * z.1 ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [Real.pi_lt_four, sq_pos_of_pos hz1_pos]
  linarith

/-! ### 7. Integrability of log singularities and `1 / max |z₁| |z₂|` on boxes in `R^2` -/

lemma ae_fst_ne (a : ℝ) : ∀ᵐ y : ℝ × ℝ ∂volume, y.1 ≠ a := by
  rw [ae_iff]
  have hset : {y : ℝ × ℝ | ¬ y.1 ≠ a} = ({a} : Set ℝ) ×ˢ (univ : Set ℝ) := by
    ext y; simp
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma volume_Icc_lt_top (a b : ℝ) : volume (Icc a b) < ⊤ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

lemma volume_Ioo_lt_top (a b : ℝ) : volume (Ioo a b) < ⊤ := by
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

lemma integrableOn_log_sq_add_sq (a b M : ℝ) (hM : 0 < M) :
    IntegrableOn (fun y : ℝ × ℝ => Real.log ((a - y.1) ^ 2 + (b - y.2) ^ 2))
      (Icc (-M) M ×ˢ Icc (-M) M) volume := by
  set B := Icc (-M) M ×ˢ Icc (-M) M
  have hmeas : AEStronglyMeasurable (fun y : ℝ × ℝ => Real.log ((a - y.1) ^ 2 + (b - y.2) ^ 2))
      (volume.restrict B) := by
    refine Measurable.aestronglyMeasurable ?_
    exact Real.measurable_log.comp
      (((measurable_const.sub measurable_fst).pow_const 2).add
       ((measurable_const.sub measurable_snd).pow_const 2))
  set C := (|a| + M) ^ 2 + (|b| + M) ^ 2 + 1
  have hC : 1 ≤ C := by linarith [sq_nonneg (|a| + M), sq_nonneg (|b| + M)]
  have hdom_int : IntegrableOn (fun y : ℝ × ℝ => 2 * |Real.log (a - y.1)| + Real.log C) B volume := by
    have h1 : IntegrableOn (fun t : ℝ => 2 * |Real.log (a - t)|) (Icc (-M) M) volume := by
      have hlog_int : IntervalIntegrable (fun t : ℝ => Real.log (a - t)) volume (-M) M := by
        have hcomp := (intervalIntegral.intervalIntegrable_log' (a := a - M) (b := a - (-M))).comp_sub_left a
        have hcomp' : IntervalIntegrable (fun t : ℝ => Real.log (a - t)) volume M (-M) := by
          simpa [sub_sub] using hcomp
        exact hcomp'.symm
      have habs : IntegrableOn (fun t : ℝ => |Real.log (a - t)|) (Ioc (-M) M) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hlog_int.abs
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact habs.const_mul 2
    have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-M) M) volume :=
      integrableOn_const (volume_Icc_lt_top _ _).ne
    have hprod : IntegrableOn (fun y : ℝ × ℝ => 2 * |Real.log (a - y.1)|) B volume := by
      have hp : IntegrableOn (fun y : ℝ × ℝ => (2 * |Real.log (a - y.1)|) * (1 : ℝ)) B volume := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact h1.mul_prod h2
      simpa only [mul_one] using hp
    have hconst : IntegrableOn (fun _ : ℝ × ℝ => Real.log C) B volume := by
      refine integrableOn_const ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top (volume_Icc_lt_top _ _) (volume_Icc_lt_top _ _)).ne
    exact Integrable.add hprod hconst
  refine hdom_int.mono' hmeas ?_
  have hae_ne : ∀ᵐ y : ℝ × ℝ ∂(volume.restrict B), y.1 ≠ a :=
    ae_restrict_of_ae (ae_fst_ne a)
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc), hae_ne] with y hy hne
  rw [Real.norm_eq_abs]
  have hy1 : |y.1| ≤ M := abs_le.mpr hy.1
  have hy2 : |y.2| ≤ M := abs_le.mpr hy.2
  have hsub_ne : a - y.1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hpos1 : 0 < (a - y.1) ^ 2 := sq_pos_of_ne_zero hsub_ne
  have hlower : 2 * Real.log (a - y.1) ≤ Real.log ((a - y.1) ^ 2 + (b - y.2) ^ 2) := by
    have hsq : Real.log ((a - y.1) ^ 2) = 2 * Real.log (a - y.1) := by
      rw [Real.log_pow]; norm_num
    rw [← hsq]
    exact Real.log_le_log hpos1 (by linarith [sq_nonneg (b - y.2)])
  have hupper : Real.log ((a - y.1) ^ 2 + (b - y.2) ^ 2) ≤ Real.log C := by
    apply Real.log_le_log (by positivity)
    have h1 : |a - y.1| ≤ |a| + M := (abs_sub a y.1).trans (by linarith)
    have h2 : |b - y.2| ≤ |b| + M := (abs_sub b y.2).trans (by linarith)
    have hs1 : (a - y.1) ^ 2 ≤ (|a| + M) ^ 2 := by
      rw [← sq_abs (a - y.1)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hs2 : (b - y.2) ^ 2 ≤ (|b| + M) ^ 2 := by
      rw [← sq_abs (b - y.2)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log (a - y.1))
    linarith
  · linarith [abs_nonneg (Real.log (a - y.1))]

lemma integrableOn_K_h (h M : ℝ) (hh : 0 < h) (hM : 0 < M) :
    IntegrableOn (K_h h) (Icc (-M) M ×ˢ Icc (-M) M) volume := by
  set B := Icc (-M) M ×ˢ Icc (-M) M
  have h1 := integrableOn_log_sq_add_sq 0 h M hM
  have h2 := integrableOn_log_sq_add_sq 0 (-h) M hM
  have h3 := integrableOn_log_sq_add_sq h 0 M hM
  have h4 := integrableOn_log_sq_add_sq (-h) 0 M hM
  have hsum : IntegrableOn
      (fun z : ℝ × ℝ => (1 / (4 * Real.pi * h ^ 2)) *
        (Real.log ((0 - z.1) ^ 2 + (h - z.2) ^ 2) +
         Real.log ((0 - z.1) ^ 2 + (-h - z.2) ^ 2) -
         Real.log ((h - z.1) ^ 2 + (0 - z.2) ^ 2) -
         Real.log ((-h - z.1) ^ 2 + (0 - z.2) ^ 2))) B volume :=
    (((h1.add h2).sub h3).sub h4).const_mul _
  refine hsum.congr ?_
  have hae1 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict B), z.1 ≠ 0 := ae_restrict_of_ae (ae_fst_ne 0)
  have hae2 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict B), z.1 ≠ h := ae_restrict_of_ae (ae_fst_ne h)
  have hae3 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict B), z.1 ≠ -h := ae_restrict_of_ae (ae_fst_ne (-h))
  filter_upwards [hae1, hae2, hae3] with z hz0 hzh hzm
  unfold K_h
  congr 1
  have hp1 : 0 < z.1 ^ 2 + (z.2 - h) ^ 2 := by positivity
  have hp2 : 0 < z.1 ^ 2 + (z.2 + h) ^ 2 := by positivity
  have hp3 : 0 < (z.1 - h) ^ 2 + z.2 ^ 2 := by
    have : 0 < (z.1 - h) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hzh)
    positivity
  have hp4 : 0 < (z.1 + h) ^ 2 + z.2 ^ 2 := by
    have : 0 < (z.1 + h) ^ 2 := sq_pos_of_ne_zero (by intro heq; apply hzm; linarith)
    positivity
  have heq1 : (0 - z.1) ^ 2 + (h - z.2) ^ 2 = z.1 ^ 2 + (z.2 - h) ^ 2 := by ring
  have heq2 : (0 - z.1) ^ 2 + (-h - z.2) ^ 2 = z.1 ^ 2 + (z.2 + h) ^ 2 := by ring
  have heq3 : (h - z.1) ^ 2 + (0 - z.2) ^ 2 = (z.1 - h) ^ 2 + z.2 ^ 2 := by ring
  have heq4 : (-h - z.1) ^ 2 + (0 - z.2) ^ 2 = (z.1 + h) ^ 2 + z.2 ^ 2 := by ring
  rw [heq1, heq2, heq3, heq4,
    Real.log_div (mul_pos hp1 hp2).ne' (mul_pos hp3 hp4).ne',
    Real.log_mul hp1.ne' hp2.ne', Real.log_mul hp3.ne' hp4.ne']
  ring

lemma integral_K_h_annulus_zero (h R : ℝ) (hh : 0 < h) (hR : 2 * h ≤ R) :
    ∫ z in (Icc (-R) R ×ˢ Icc (-R) R) \ (Icc (-(2 * h)) (2 * h) ×ˢ Icc (-(2 * h)) (2 * h)),
      K_h h z = 0 := by
  set A := (Icc (-R) R ×ˢ Icc (-R) R) \ (Icc (-(2 * h)) (2 * h) ×ˢ Icc (-(2 * h)) (2 * h))
  have hpre : Prod.swap ⁻¹' A = A := by
    ext ⟨x, y⟩
    simp only [A, mem_preimage, Prod.swap_prod_mk, mem_diff, mem_prod, mem_Icc]
    tauto
  have hswap_eq : ∫ z in A, K_h h z = ∫ z in A, K_h h (Prod.swap z) := by
    have hmp := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).setIntegral_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding (K_h h) A
    rw [Measure.volume_eq_prod]
    simpa [hpre, MeasurableEquiv.prodComm] using hmp.symm
  have hneg : ∫ z in A, K_h h (Prod.swap z) = -(∫ z in A, K_h h z) := by
    have : (fun z => K_h h (Prod.swap z)) = fun z => -K_h h z := by
      ext z; exact K_h_swap h z
    rw [this, integral_neg]
  linarith

lemma integral_K_h_inner_eq (h : ℝ) (hh : 0 < h) :
    ∫ z in Icc (-(2 * h)) (2 * h) ×ˢ Icc (-(2 * h)) (2 * h), |K_h h z| =
      ∫ w in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, |K_h 1 w| := by
  have hint_h : IntegrableOn (fun z => |K_h h z|)
      (Icc (-(2 * h)) (2 * h) ×ˢ Icc (-(2 * h)) (2 * h)) volume :=
    (integrableOn_K_h h (2 * h) hh (by positivity)).norm
  have hint_1 : IntegrableOn (fun w => |K_h 1 w|)
      (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) volume :=
    (integrableOn_K_h 1 2 zero_lt_one (by norm_num)).norm
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_h hint_1
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
  rw [MeasureTheory.integral_prod _ hint_h, MeasureTheory.integral_prod _ hint_1]
  have hstep1 : ∀ x : ℝ, ∫ y in Icc (-(2 * h)) (2 * h), |K_h h (x, y)| =
      h * ∫ w₂ in Icc (-2 : ℝ) 2, |K_h h (x, h * w₂)| := by
    intro x
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le (by norm_num)]
    have hsc := intervalIntegral.mul_integral_comp_mul_left
      (f := fun y => |K_h h (x, y)|) (a := -2) (b := 2) (c := h)
    have h1 : h * (-2 : ℝ) = -(2 * h) := by ring
    have h2 : h * (2 : ℝ) = 2 * h := by ring
    rw [h1, h2] at hsc
    exact hsc.symm
  simp_rw [hstep1]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hsc2 := intervalIntegral.mul_integral_comp_mul_left
    (f := fun x => h * ∫ w₂ in Icc (-2 : ℝ) 2, |K_h h (x, h * w₂)|) (a := -2) (b := 2) (c := h)
  have h1 : h * (-2 : ℝ) = -(2 * h) := by ring
  have h2 : h * (2 : ℝ) = 2 * h := by ring
  rw [h1, h2] at hsc2
  rw [← hsc2, ← intervalIntegral.integral_const_mul]
  congr 1
  ext w₁
  rw [← mul_assoc, ← sq, ← integral_const_mul]
  congr 1
  ext w₂
  rw [← abs_of_pos (sq_pos_of_pos hh), ← abs_mul, K_h_scale h hh (w₁, w₂)]

lemma lintegral_inv_abs_inner (R C : ℝ) (hC : 0 ≤ C) (x : ℝ) :
    ∫⁻ y in Icc (-R) R, ENNReal.ofReal (if |y| ≤ |x| then C / |x| else 0) ≤
      ENNReal.ofReal (2 * C) := by
  by_cases hx0 : x = 0
  · subst hx0
    have : ∀ᵐ y : ℝ ∂(volume.restrict (Icc (-R) R)),
        ENNReal.ofReal (if |y| ≤ |(0 : ℝ)| then C / |(0 : ℝ)| else 0) = 0 := by
      have hae : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
        rw [ae_iff]
        have : {y : ℝ | ¬ y ≠ 0} = {0} := by ext y; simp
        rw [this]; simp
      filter_upwards [ae_restrict_of_ae hae] with y hy
      have hnot : ¬ |y| ≤ |(0 : ℝ)| := by
        rw [abs_zero, not_le]
        exact abs_pos.mpr hy
      simp [hnot]
    rw [lintegral_congr_ae this, lintegral_zero]
    exact bot_le
  · have hx_pos : 0 < |x| := abs_pos.mpr hx0
    calc ∫⁻ y in Icc (-R) R, ENNReal.ofReal (if |y| ≤ |x| then C / |x| else 0)
        ≤ ∫⁻ y in (univ : Set ℝ), ENNReal.ofReal (if |y| ≤ |x| then C / |x| else 0) :=
          lintegral_mono_set (subset_univ _)
      _ = ∫⁻ y : ℝ, ENNReal.ofReal (if |y| ≤ |x| then C / |x| else 0) := by
          rw [Measure.restrict_univ]
      _ = ∫⁻ y in Icc (-|x|) |x|, ENNReal.ofReal (C / |x|) := by
          rw [← lintegral_indicator measurableSet_Icc]
          congr 1; ext y
          by_cases h : |y| ≤ |x|
          · have hmem : y ∈ Icc (-|x|) |x| := abs_le.mp h
            simp [Set.indicator_of_mem hmem, h]
          · have hnot : y ∉ Icc (-|x|) |x| := fun hm => h (abs_le.mpr hm)
            simp [Set.indicator_of_notMem hnot, h]
      _ = ENNReal.ofReal (C / |x|) * volume (Icc (-|x|) |x|) := by rw [setLIntegral_const]
      _ = ENNReal.ofReal (2 * C) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [hx_pos.ne']
          ring

lemma integrableOn_inv_max (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun z : ℝ × ℝ => 1 / max |z.1| |z.2|) (Icc (-R) R ×ˢ Icc (-R) R) volume := by
  set Q := Icc (-R) R ×ˢ Icc (-R) R
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => 1 / max |z.1| |z.2|) (volume.restrict Q) := by
    refine Measurable.aestronglyMeasurable ?_
    exact measurable_const.div (measurable_fst.abs.max measurable_snd.abs)
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ z in Q, ‖1 / max |z.1| |z.2|‖ₑ ≤
      ∫⁻ z in Q,
        (ENNReal.ofReal (if |z.2| ≤ |z.1| then 1 / |z.1| else 0) +
         ENNReal.ofReal (if |z.1| ≤ |z.2| then 1 / |z.2| else 0)) := by
    apply lintegral_mono
    intro z
    dsimp only
    rw [Real.enorm_eq_ofReal (by positivity)]
    rw [← ENNReal.ofReal_add (by split_ifs <;> positivity) (by split_ifs <;> positivity)]
    apply ENNReal.ofReal_le_ofReal
    by_cases h12 : |z.2| ≤ |z.1|
    · rw [max_eq_left h12, if_pos h12]
      have : 0 ≤ if |z.1| ≤ |z.2| then 1 / |z.2| else 0 := by split_ifs <;> positivity
      linarith
    · have h21 : |z.1| ≤ |z.2| := le_of_not_ge h12
      rw [max_eq_right h21, if_pos h21]
      have : 0 ≤ if |z.2| ≤ |z.1| then 1 / |z.1| else 0 := by split_ifs <;> positivity
      linarith
  refine lt_of_le_of_lt hle ?_
  have hm1 : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (if |z.2| ≤ |z.1| then 1 / |z.1| else 0)) :=
    ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_le measurable_snd.abs measurable_fst.abs)
        (measurable_const.div measurable_fst.abs) measurable_const)
  rw [lintegral_add_left hm1]
  have hQ : volume.restrict Q = (volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (-R) R)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hpart1 : ∫⁻ z in Q, ENNReal.ofReal (if |z.2| ≤ |z.1| then 1 / |z.1| else 0) < ⊤ := by
    rw [hQ, lintegral_prod _ hm1.aemeasurable]
    calc ∫⁻ x in Icc (-R) R, ∫⁻ y in Icc (-R) R,
            ENNReal.ofReal (if |y| ≤ |x| then 1 / |x| else 0)
        ≤ ∫⁻ _ in Icc (-R) R, ENNReal.ofReal (2 * 1) :=
          lintegral_mono (fun x => lintegral_inv_abs_inner R 1 zero_le_one x)
      _ = ENNReal.ofReal (2 * 1) * volume (Icc (-R) R) := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_Icc_lt_top _ _)
  have hpart2 : ∫⁻ z in Q, ENNReal.ofReal (if |z.1| ≤ |z.2| then 1 / |z.2| else 0) < ⊤ := by
    have hm2 : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (if |z.1| ≤ |z.2| then 1 / |z.2| else 0)) :=
      ENNReal.measurable_ofReal.comp
        (Measurable.ite (measurableSet_le measurable_fst.abs measurable_snd.abs)
          (measurable_const.div measurable_snd.abs) measurable_const)
    rw [hQ, lintegral_prod_symm _ hm2.aemeasurable]
    rw [hQ, lintegral_prod _ hm1.aemeasurable] at hpart1
    exact hpart1
  exact ENNReal.add_lt_top.mpr ⟨hpart1, hpart2⟩

/-! ### 8. Divergence of the positive sector integral -/

lemma integral_sector_lower_eq (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∫ z in {z : ℝ × ℝ | a ≤ z.1 ∧ z.1 ≤ b ∧ 0 ≤ z.2 ∧ z.2 ≤ z.1 / 2},
      1 / (36 * z.1 ^ 2 * (-Real.log z.1)) =
      (1 / 72) * (Real.log (-Real.log a) - Real.log (-Real.log b)) := by
  set S := {z : ℝ × ℝ | a ≤ z.1 ∧ z.1 ≤ b ∧ 0 ≤ z.2 ∧ z.2 ≤ z.1 / 2}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {z : ℝ × ℝ | a ≤ z.1} := measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet {z : ℝ × ℝ | z.1 ≤ b} := measurableSet_le measurable_fst measurable_const
    have h3 : MeasurableSet {z : ℝ × ℝ | 0 ≤ z.2} := measurableSet_le measurable_const measurable_snd
    have h4 : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1 / 2} :=
      measurableSet_le measurable_snd (measurable_fst.div_const 2)
    exact h1.inter (h2.inter (h3.inter h4))
  have hS_sub : S ⊆ Icc a b ×ˢ Icc 0 (b / 2) := by
    intro z hz
    exact ⟨⟨hz.1, hz.2.1⟩, ⟨hz.2.2.1, hz.2.2.2.trans (by linarith [hz.2.1])⟩⟩
  set F : ℝ × ℝ → ℝ := S.indicator (fun z => 1 / (36 * z.1 ^ 2 * (-Real.log z.1)))
  have hF_int : Integrable F volume := by
    have hlogb : Real.log b < 0 := Real.log_neg (by linarith) hb
    have hpos1 : 0 < -Real.log b := by linarith
    set C := 1 / (36 * a ^ 2 * (-Real.log b))
    have hC_nonneg : 0 ≤ C := by positivity
    have hC : ∀ z ∈ S, ‖1 / (36 * z.1 ^ 2 * (-Real.log z.1))‖ ≤ C := by
      intro z hz
      have hz1_pos : 0 < z.1 := lt_of_lt_of_le ha hz.1
      have hlogz : Real.log z.1 ≤ Real.log b := Real.log_le_log hz1_pos hz.2.1
      have hpos2 : 0 < -Real.log z.1 := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply one_div_le_one_div_of_le (by positivity)
      have hsq : a ^ 2 ≤ z.1 ^ 2 := by nlinarith [hz.1]
      nlinarith
    have hmeas : AEStronglyMeasurable F volume := by
      refine Measurable.aestronglyMeasurable ?_
      refine Measurable.indicator ?_ hS_meas
      exact measurable_const.div
        ((measurable_const.mul (measurable_fst.pow_const 2)).mul (Real.measurable_log.comp measurable_fst).neg)
    have hdom : Integrable ((Icc a b ×ˢ Icc 0 (b / 2)).indicator (fun _ : ℝ × ℝ => C)) volume := by
      rw [integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]
      refine integrableOn_const ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top (volume_Icc_lt_top _ _) (volume_Icc_lt_top _ _)).ne
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ S
    · simp only [F, Set.indicator_of_mem hz, Set.indicator_of_mem (hS_sub hz)]
      exact hC z hz
    · simp only [F, Set.indicator_of_notMem hz, norm_zero]
      rw [Set.indicator_apply]
      split_ifs
      · exact hC_nonneg
      · exact le_rfl
  rw [← integral_indicator hS_meas]
  change ∫ z : ℝ × ℝ, F z = _
  rw [Measure.volume_eq_prod] at hF_int ⊢
  rw [MeasureTheory.integral_prod F hF_int]
  have hinner : ∀ x : ℝ, ∫ y : ℝ, F (x, y) =
      (Icc a b).indicator (fun x => (1 / 72) * (1 / (x * (-Real.log x)))) x := by
    intro x
    by_cases hx : x ∈ Icc a b
    · rw [Set.indicator_of_mem hx]
      have hFx : (fun y : ℝ => F (x, y)) =
          (Icc 0 (x / 2)).indicator (fun _ => 1 / (36 * x ^ 2 * (-Real.log x))) := by
        ext y
        simp only [F, Set.indicator_apply, S, mem_Icc]
        by_cases hy : 0 ≤ y ∧ y ≤ x / 2
        · have : (x, y) ∈ {z : ℝ × ℝ | a ≤ z.1 ∧ z.1 ≤ b ∧ 0 ≤ z.2 ∧ z.2 ≤ z.1 / 2} :=
            ⟨hx.1, hx.2, hy.1, hy.2⟩
          simp [this, hy.1, hy.2]
        · have : (x, y) ∉ {z : ℝ × ℝ | a ≤ z.1 ∧ z.1 ≤ b ∧ 0 ≤ z.2 ∧ z.2 ≤ z.1 / 2} := by
            intro h; exact hy ⟨h.2.2.1, h.2.2.2⟩
          simp [this, hy]
      rw [hFx, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by linarith [hx.1])]
      have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
      field_simp [hx_pos.ne']
      ring
    · rw [Set.indicator_of_notMem hx]
      have hFx : (fun y : ℝ => F (x, y)) = fun _ => 0 := by
        ext y
        simp only [F, Set.indicator_apply, S]
        have hnot : (x, y) ∉ {z : ℝ × ℝ | a ≤ z.1 ∧ z.1 ≤ b ∧ 0 ≤ z.2 ∧ z.2 ≤ z.1 / 2} := by
          intro h; exact hx ⟨h.1, h.2.1⟩
        simp [hnot]
      rw [hFx, integral_zero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]
  congr 1
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun x => -Real.log (-Real.log x)) (1 / (x * (-Real.log x))) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hx_lt1 : x < 1 := lt_of_le_of_lt hx.2 hb
    have hmlog_pos : 0 < -Real.log x := by linarith [Real.log_neg hx_pos hx_lt1]
    have h1 : HasDerivAt (fun x => -Real.log x) (-(x⁻¹)) x :=
      (Real.hasDerivAt_log hx_pos.ne').neg
    have h2 : HasDerivAt (fun x => Real.log (-Real.log x)) (-(x⁻¹) / (-Real.log x)) x :=
      h1.log hmlog_pos.ne'
    have h3 := h2.neg
    have hval : -(-(x⁻¹) / (-Real.log x)) = 1 / (x * (-Real.log x)) := by
      have hx_ne : x ≠ 0 := hx_pos.ne'
      have hl_ne : -Real.log x ≠ 0 := hmlog_pos.ne'
      rw [neg_div, neg_neg]
      field_simp [hx_ne, hl_ne]
    rwa [hval] at h3
  have hint : IntervalIntegrable (fun x => 1 / (x * (-Real.log x))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hx_lt1 : x < 1 := lt_of_le_of_lt hx.2 hb
    have hmlog_pos : 0 < -Real.log x := by linarith [Real.log_neg hx_pos hx_lt1]
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.div
      (continuousAt_id.mul (Real.continuousAt_log hx_pos.ne').neg)
      (mul_ne_zero hx_pos.ne' hmlog_pos.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-! ### 9. Main disproof assembling all bounds -/

noncomputable def x0 : Rn 2 := (fun _ => 0, 1 / 2)
def e1 : Rn 2 := (fun _ => 1, 0)
def e2 : Rn 2 := (fun _ => 0, 1)

noncomputable def g2 (y : Rn 2) : ℝ :=
  fK fCounter zetaCounter 2 y (approxU 2 phiCounter zetaCounter fCounter 1 y (1 / 2))

lemma g2_bounds (y : Rn 2) : 0 ≤ g2 y ∧ g2 y ≤ 3 / 4 := by
  unfold g2 fK zetaK
  have hz := zetaCounter_bounds (((2 : ℝ) ^ (-((2 : ℕ) : ℤ))) • y)
  have hf := fCounter_bounds (approxU 2 phiCounter zetaCounter fCounter 1 y (1 / 2))
  simp only [Nat.cast_ofNat]
  have hmin : min (fCounter (approxU 2 phiCounter zetaCounter fCounter 1 y (1 / 2))) (2 : ℝ) =
      fCounter (approxU 2 phiCounter zetaCounter fCounter 1 y (1 / 2)) :=
    min_eq_left (by linarith [hf.2])
  rw [hmin]
  exact ⟨mul_nonneg hz.1 hf.1, (mul_le_of_le_one_left hf.1 hz.2).trans hf.2⟩

lemma g2_eq_zero_of_outside (y : Rn 2) (hy : 8 ≤ |y.1 0| ∨ 8 ≤ |y.2|) : g2 y = 0 := by
  unfold g2 fK
  rw [zetaK_two_eq_zero_of_outside y hy, zero_mul]

lemma g2_eq_near_x0 (z : ℝ × ℝ) (hz1 : |z.1| ≤ 1 / 20000) (hz2 : |z.2| ≤ 1 / 20000) :
    g2 (rn2Equiv.symm (z.1, 1 / 2 + z.2)) = 1 / 2 + psi (U1_formula z.1 (1 + z.2) - cStar) := by
  set y : Rn 2 := rn2Equiv.symm (z.1, 1 / 2 + z.2)
  have hy1 : y.1 0 = z.1 := rn2Equiv_symm_fst _
  have hy2 : y.2 = 1 / 2 + z.2 := rn2Equiv_symm_snd _
  have hy2_pos : 0 < y.2 := by rw [hy2]; linarith [(abs_le.mp hz2).1]
  have hu1 : approxU 2 phiCounter zetaCounter fCounter 1 y (1 / 2) = U1_formula z.1 (1 + z.2) := by
    rw [approxU_one_eq y (1 / 2) hy2_pos (by norm_num), hy1, hy2]
    congr 1; ring
  have hzeta : zetaK zetaCounter 2 y = 1 := by
    apply zetaK_two_eq_one_of_near
    · rw [hy1]; linarith
    · rw [hy2, abs_le]; constructor <;> linarith [(abs_le.mp hz2).1, (abs_le.mp hz2).2]
  have hdiff_small : |U1_formula z.1 (1 + z.2) - cStar| ≤ Real.exp (-4) := by
    have hexp := U1_expansion z.1 z.2 (by linarith) (by linarith)
    have htri := abs_sub_abs_le_abs_sub (U1_formula z.1 (1 + z.2) - cStar) (alpha * (z.1 ^ 2 - z.2 ^ 2))
    have halpha := alpha_bounds
    have hquad : |alpha * (z.1 ^ 2 - z.2 ^ 2)| ≤ 1 / 1000 := by
      rw [abs_mul, abs_of_pos (by linarith [halpha.1])]
      have hsq : |z.1 ^ 2 - z.2 ^ 2| ≤ 2 * (1 / 20000) ^ 2 := by
        have h1 : z.1 ^ 2 ≤ (1 / 20000) ^ 2 := by rw [← sq_abs z.1]; exact pow_le_pow_left₀ (abs_nonneg _) hz1 2
        have h2 : z.2 ^ 2 ≤ (1 / 20000) ^ 2 := by rw [← sq_abs z.2]; exact pow_le_pow_left₀ (abs_nonneg _) hz2 2
        rw [abs_le]; constructor <;> nlinarith
      nlinarith
    have hcub : 300 * (|z.1| + |z.2|) ^ 3 ≤ 1 / 1000 := by
      have : |z.1| + |z.2| ≤ 1 / 10000 := by linarith
      have : (|z.1| + |z.2|) ^ 3 ≤ (1 / 10000) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
      linarith
    have h181 : (1 : ℝ) / 1000 + 1 / 1000 ≤ 1 / 81 := by norm_num
    linarith [inv_81_lt_exp_neg_four]
  unfold g2 fK
  simp only [Nat.cast_ofNat]
  rw [hzeta, one_mul, hu1]
  have hf := fCounter_bounds (U1_formula z.1 (1 + z.2))
  rw [min_eq_left (by linarith [hf.2])]
  exact fCounter_eq_near_cStar hdiff_small

lemma continuousOn_U1_formula :
    ContinuousOn (fun p : ℝ × ℝ => U1_formula p.1 p.2) {p : ℝ × ℝ | 0 < p.2} := by
  intro p hp
  have hp2 : p.2 ≠ 0 := ne_of_gt hp
  unfold U1_formula
  refine ContinuousAt.continuousWithinAt ?_
  have hc : ∀ c : ℝ, ContinuousAt (fun q : ℝ × ℝ => Real.arctan ((c - q.1) / q.2)) p := fun c =>
    Real.continuous_arctan.continuousAt.comp
      ((continuousAt_const.sub continuousAt_fst).div continuousAt_snd hp2)
  have hc' : ∀ c : ℝ, ContinuousAt (fun q : ℝ × ℝ => Real.arctan ((c + q.1) / q.2)) p := fun c =>
    Real.continuous_arctan.continuousAt.comp
      ((continuousAt_const.add continuousAt_fst).div continuousAt_snd hp2)
  exact continuousAt_const.mul ((((hc (3 / 2)).sub (hc (2 / 3))).add (hc' (3 / 2))).sub (hc' (2 / 3)))

lemma continuous_rn2Equiv_symm : Continuous (rn2Equiv.symm : ℝ × ℝ → Rn 2) := by
  refine Continuous.prodMk ?_ continuous_snd
  exact continuous_pi fun i => by fin_cases i; exact continuous_fst

lemma continuous_zetaK_two : Continuous (fun y : ℝ × ℝ => zetaK zetaCounter 2 (rn2Equiv.symm y)) := by
  have hsmul : Continuous (fun y : ℝ × ℝ => ((2 : ℝ) ^ (-(2 : ℕ) : ℤ)) • rn2Equiv.symm y) :=
    Continuous.smul (f := fun _ : ℝ × ℝ => ((2 : ℝ) ^ (-(2 : ℕ) : ℤ)))
      (g := fun y : ℝ × ℝ => rn2Equiv.symm y) continuous_const continuous_rn2Equiv_symm
  exact contDiff_zetaCounter.continuous.comp hsmul

lemma continuousOn_U1_shift (c : ℝ) (s : Set (ℝ × ℝ)) (hs : ∀ y ∈ s, 0 < y.2 + c) :
    ContinuousOn (fun y : ℝ × ℝ => U1_formula y.1 (y.2 + c)) s := by
  have hmap : Continuous (fun y : ℝ × ℝ => (y.1, y.2 + c)) := by fun_prop
  exact continuousOn_U1_formula.comp (f := fun y : ℝ × ℝ => (y.1, y.2 + c))
    (g := fun p : ℝ × ℝ => U1_formula p.1 p.2) hmap.continuousOn (fun y hy => hs y hy)

lemma aestronglyMeasurable_g2_halfSpace :
    AEStronglyMeasurable (fun y : ℝ × ℝ => g2 (rn2Equiv.symm y))
      (volume.restrict {y : ℝ × ℝ | 0 < y.2}) := by
  set H : Set (ℝ × ℝ) := {y : ℝ × ℝ | 0 < y.2}
  have hH_meas : MeasurableSet H := measurableSet_lt measurable_const measurable_snd
  set g2_alt : ℝ × ℝ → ℝ := fun y =>
    zetaK zetaCounter 2 (rn2Equiv.symm y) * min (fCounter (U1_formula y.1 (y.2 + 1 / 2))) 2
  have hcont : ContinuousOn g2_alt H := by
    have hU : ContinuousOn (fun y : ℝ × ℝ => U1_formula y.1 (y.2 + 1 / 2)) H :=
      continuousOn_U1_shift (1 / 2) H (fun y hy => by have : 0 < y.2 := hy; linarith)
    have hf : ContinuousOn (fun y : ℝ × ℝ => min (fCounter (U1_formula y.1 (y.2 + 1 / 2))) 2) H :=
      (continuous_id.min continuous_const).comp_continuousOn (continuous_fCounter.comp_continuousOn hU)
    exact continuous_zetaK_two.continuousOn.mul hf
  have heq : EqOn (fun y : ℝ × ℝ => g2 (rn2Equiv.symm y)) g2_alt H := by
    intro y hy
    change zetaK zetaCounter 2 (rn2Equiv.symm y) *
        min (fCounter (approxU 2 phiCounter zetaCounter fCounter 1 (rn2Equiv.symm y) (1 / 2))) ((2 : ℕ) : ℝ) =
      zetaK zetaCounter 2 (rn2Equiv.symm y) * min (fCounter (U1_formula y.1 (y.2 + 1 / 2))) 2
    simp only [Nat.cast_ofNat]
    have hy2 : 0 < (rn2Equiv.symm y).2 := hy
    rw [approxU_one_eq (rn2Equiv.symm y) (1 / 2) hy2 (by norm_num), rn2Equiv_symm_fst, rn2Equiv_symm_snd]
  exact (hcont.aestronglyMeasurable hH_meas).congr (ae_restrict_of_forall_mem hH_meas (fun y hy => (heq hy).symm))

/-- Second symmetric difference `Delta_h F = (F(x0+h e1)+F(x0-h e1)-F(x0+h e2)-F(x0-h e2))/h^2`. -/
noncomputable def deltaH (F : Rn 2 → ℝ) (h : ℝ) : ℝ :=
  (F (x0 + h • e1) + F (x0 - h • e1) - F (x0 + h • e2) - F (x0 - h • e2)) / h ^ 2

lemma term1_deltaH_bound (h : ℝ) (hh : 0 < h) (hh8 : h ≤ 1 / 8) :
    |deltaH (fun x => ∫ y' : Fin 1 → ℝ,
      OMA.S_mo_454561.poissonKernel 2 (x.1 - y') (x.2 + 1 / 2) * phiK phiCounter zetaCounter 2 y') h| ≤ 10000 := by
  set I1 : Rn 2 → ℝ := fun x =>
    ∫ y' : Fin 1 → ℝ, OMA.S_mo_454561.poissonKernel 2 (x.1 - y') (x.2 + 1 / 2) * phiK phiCounter zetaCounter 2 y'
  have hI1_eq : ∀ x : Rn 2, 0 < x.2 →
      I1 x = ∫ y : ℝ in Icc (-2 : ℝ) 2,
        (1 / Real.pi) * ((x.2 + 1 / 2) / ((x.1 0 - y) ^ 2 + (x.2 + 1 / 2) ^ 2)) *
          (if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then 1 else 0) := by
    intro x _
    have hphi : ∀ y', phiK phiCounter zetaCounter 2 y' = phiCounter y' :=
      fun y' => phiK_counter_eq (by norm_num) y'
    simp only [I1, hphi, poissonKernel_two]
    have hmp := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
      (fun y : ℝ => (1 / Real.pi) * ((x.2 + 1 / 2) / ((x.1 0 - y) ^ 2 + (x.2 + 1 / 2) ^ 2)) *
        (if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then 1 else 0))
    have h1 : (∫ y' : Fin 1 → ℝ, (1 / Real.pi) * (x.2 + 1 / 2) / (((x.1 - y') 0) ^ 2 + (x.2 + 1 / 2) ^ 2) *
        phiCounter y') =
        ∫ y : ℝ, (1 / Real.pi) * ((x.2 + 1 / 2) / ((x.1 0 - y) ^ 2 + (x.2 + 1 / 2) ^ 2)) *
          (if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then 1 else 0) := by
      rw [← hmp]
      congr 1
      ext y'
      change (1 / Real.pi) * (x.2 + 1 / 2) / ((x.1 0 - y' 0) ^ 2 + (x.2 + 1 / 2) ^ 2) *
          (if (2 / 3 : ℝ) ≤ |y' 0| ∧ |y' 0| ≤ 3 / 2 then 1 else 0) =
        (1 / Real.pi) * ((x.2 + 1 / 2) / ((x.1 0 - y' 0) ^ 2 + (x.2 + 1 / 2) ^ 2)) *
          (if (2 / 3 : ℝ) ≤ |y' 0| ∧ |y' 0| ≤ 3 / 2 then 1 else 0)
      ring
    rw [h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    have hnot : ¬ ((2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2) := by
      intro hcond
      apply hy
      exact abs_le.mp (hcond.2.trans (by norm_num))
    simp [hnot]
  have hint_x : ∀ x : Rn 2, 0 < x.2 →
      IntegrableOn (fun y : ℝ =>
        (1 / Real.pi) * ((x.2 + 1 / 2) / ((x.1 0 - y) ^ 2 + (x.2 + 1 / 2) ^ 2)) *
          (if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then 1 else 0)) (Icc (-2 : ℝ) 2) volume := by
    intro x hx
    have hmeas : AEStronglyMeasurable (fun y : ℝ =>
        (1 / Real.pi) * ((x.2 + 1 / 2) / ((x.1 0 - y) ^ 2 + (x.2 + 1 / 2) ^ 2)) *
          (if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then 1 else 0)) (volume.restrict (Icc (-2 : ℝ) 2)) := by
      refine Measurable.aestronglyMeasurable ?_
      have h1 : Measurable (fun y : ℝ => (1 / Real.pi) * ((x.2 + 1 / 2) / ((x.1 0 - y) ^ 2 + (x.2 + 1 / 2) ^ 2))) :=
        measurable_const.mul (measurable_const.div (((measurable_const.sub measurable_id).pow_const 2).add measurable_const))
      have h2 : Measurable (fun y : ℝ => if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then (1 : ℝ) else 0) :=
        Measurable.ite ((measurableSet_le measurable_const measurable_id.abs).inter
          (measurableSet_le measurable_id.abs measurable_const)) measurable_const measurable_const
      exact h1.mul h2
    have hdom : IntegrableOn (fun _ : ℝ => (1 / Real.pi) / (x.2 + 1 / 2)) (Icc (-2 : ℝ) 2) volume :=
      integrableOn_const (volume_Icc_lt_top _ _).ne
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hpos : 0 < x.2 + 1 / 2 := by linarith
    have hpi : 0 < 1 / Real.pi := by positivity
    have hfrac : (x.2 + 1 / 2) / ((x.1 0 - y) ^ 2 + (x.2 + 1 / 2) ^ 2) ≤ 1 / (x.2 + 1 / 2) := by
      rw [div_le_div_iff₀ (by positivity) hpos]
      nlinarith [sq_nonneg (x.1 0 - y)]
    have hind_le : |(if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    rw [abs_of_pos hpi, abs_of_pos (by positivity)]
    calc (1 / Real.pi) * ((x.2 + 1 / 2) / ((x.1 0 - y) ^ 2 + (x.2 + 1 / 2) ^ 2)) *
          |(if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then (1 : ℝ) else 0)|
        ≤ (1 / Real.pi) * (1 / (x.2 + 1 / 2)) * 1 := by gcongr
      _ = (1 / Real.pi) / (x.2 + 1 / 2) := by ring
  have hx1p : (0 : ℝ) < (x0 + h • e1).2 := by simp [x0, e1]
  have hx1m : (0 : ℝ) < (x0 - h • e1).2 := by simp [x0, e1]
  have hx2p : (0 : ℝ) < (x0 + h • e2).2 := by simp [x0, e2]; linarith
  have hx2m : (0 : ℝ) < (x0 - h • e2).2 := by simp [x0, e2]; linarith
  change |deltaH I1 h| ≤ 10000
  unfold deltaH
  rw [hI1_eq _ hx1p, hI1_eq _ hx1m, hI1_eq _ hx2p, hI1_eq _ hx2m]
  rw [integral_four_div (hint_x _ hx1p) (hint_x _ hx1m) (hint_x _ hx2p) (hint_x _ hx2m)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hconst_int : IntegrableOn (fun _ : ℝ => (2000 : ℝ)) (Icc (-2 : ℝ) 2) volume :=
    integrableOn_const (volume_Icc_lt_top _ _).ne
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    hconst_int ?_).trans ?_
  · filter_upwards with y
    rw [Real.norm_eq_abs]
    have hsimp : (((1 / Real.pi) * (((x0 + h • e1).2 + 1 / 2) / (((x0 + h • e1).1 0 - y) ^ 2 + ((x0 + h • e1).2 + 1 / 2) ^ 2)) *
          (if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then (1 : ℝ) else 0) +
        (1 / Real.pi) * (((x0 - h • e1).2 + 1 / 2) / (((x0 - h • e1).1 0 - y) ^ 2 + ((x0 - h • e1).2 + 1 / 2) ^ 2)) *
          (if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then (1 : ℝ) else 0) -
        (1 / Real.pi) * (((x0 + h • e2).2 + 1 / 2) / (((x0 + h • e2).1 0 - y) ^ 2 + ((x0 + h • e2).2 + 1 / 2) ^ 2)) *
          (if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then (1 : ℝ) else 0) -
        (1 / Real.pi) * (((x0 - h • e2).2 + 1 / 2) / (((x0 - h • e2).1 0 - y) ^ 2 + ((x0 - h • e2).2 + 1 / 2) ^ 2)) *
          (if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then (1 : ℝ) else 0)) / h ^ 2) =
        (1 / Real.pi) * (if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then (1 : ℝ) else 0) *
          (((1 : ℝ) / ((-y + h) ^ 2 + 1 ^ 2) + 1 / ((-y - h) ^ 2 + 1 ^ 2) -
            (1 + h) / ((-y) ^ 2 + (1 + h) ^ 2) - (1 - h) / ((-y) ^ 2 + (1 - h) ^ 2)) / h ^ 2) := by
      simp only [x0, e1, e2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (0 : ℝ) + h * 1 - y = -y + h := by ring
      have h2 : (0 : ℝ) - h * 1 - y = -y - h := by ring
      have h3 : (1 / 2 : ℝ) + h * 0 + 1 / 2 = 1 := by ring
      have h4 : (1 / 2 : ℝ) - h * 0 + 1 / 2 = 1 := by ring
      have h5 : (1 / 2 : ℝ) + h * 1 + 1 / 2 = 1 + h := by ring
      have h6 : (1 / 2 : ℝ) - h * 1 + 1 / 2 = 1 - h := by ring
      have h7 : (0 : ℝ) + h * 0 - y = -y := by ring
      have h8 : (0 : ℝ) - h * 0 - y = -y := by ring
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      ring
    rw [hsimp, abs_mul, abs_mul]
    have hpb := poisson_symm_diff_bound (-y) 1 h (by norm_num) hh hh8
    have hpi : |1 / Real.pi| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    have hind : |(if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    have h12 : |1 / Real.pi| * |(if (2 / 3 : ℝ) ≤ |y| ∧ |y| ≤ 3 / 2 then (1 : ℝ) else 0)| ≤ 1 :=
      mul_le_one₀ hpi (abs_nonneg _) hind
    exact (mul_le_mul h12 hpb (abs_nonneg _) zero_le_one).trans (by norm_num)
  · rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num

lemma volume_B8 : volume (Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8) = ENNReal.ofReal 128 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma term3_integrand_eq (x : Rn 2) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    (∫ y in halfSpace 2,
      OMA.S_mo_454561.poissonKernel 2 (x.1 - y.1) (x.2 + y.2 + 1 / 2 - s) *
        fK fCounter zetaCounter 2 y (approxU 2 phiCounter zetaCounter fCounter 1 y s)) =
    ∫ y in Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8,
      (1 / Real.pi) * ((x.2 + y.2 + 1 / 2 - s) / ((x.1 0 - y.1) ^ 2 + (x.2 + y.2 + 1 / 2 - s) ^ 2)) *
        (zetaK zetaCounter 2 (rn2Equiv.symm y) * min (fCounter (U1_formula y.1 (y.2 + s))) 2) := by
  set H : Set (ℝ × ℝ) := {y : ℝ × ℝ | 0 < y.2}
  set B8 : Set (ℝ × ℝ) := Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8
  have hH_meas : MeasurableSet H := measurableSet_lt measurable_const measurable_snd
  have hpre : rn2Equiv ⁻¹' H = halfSpace 2 := by ext y; rfl
  have hmp := volume_preserving_rn2.setIntegral_preimage_emb rn2Equiv.measurableEmbedding
    (fun y : ℝ × ℝ =>
      OMA.S_mo_454561.poissonKernel 2 (x.1 - (rn2Equiv.symm y).1) (x.2 + y.2 + 1 / 2 - s) *
        fK fCounter zetaCounter 2 (rn2Equiv.symm y)
          (approxU 2 phiCounter zetaCounter fCounter 1 (rn2Equiv.symm y) s)) H
  rw [hpre] at hmp
  have hstep : (∫ y in halfSpace 2,
      OMA.S_mo_454561.poissonKernel 2 (x.1 - y.1) (x.2 + y.2 + 1 / 2 - s) *
        fK fCounter zetaCounter 2 y (approxU 2 phiCounter zetaCounter fCounter 1 y s)) =
      ∫ y in H,
        OMA.S_mo_454561.poissonKernel 2 (x.1 - (rn2Equiv.symm y).1) (x.2 + y.2 + 1 / 2 - s) *
          fK fCounter zetaCounter 2 (rn2Equiv.symm y)
            (approxU 2 phiCounter zetaCounter fCounter 1 (rn2Equiv.symm y) s) := by
    rw [← hmp]
    refine setIntegral_congr_fun (measurableSet_lt measurable_const measurable_snd) fun y _ => ?_
    simp only [rn2Equiv.symm_apply_apply]
    rfl
  rw [hstep]
  have hcongr : ∫ y in H,
      OMA.S_mo_454561.poissonKernel 2 (x.1 - (rn2Equiv.symm y).1) (x.2 + y.2 + 1 / 2 - s) *
        fK fCounter zetaCounter 2 (rn2Equiv.symm y)
          (approxU 2 phiCounter zetaCounter fCounter 1 (rn2Equiv.symm y) s) =
      ∫ y in H,
        (1 / Real.pi) * ((x.2 + y.2 + 1 / 2 - s) / ((x.1 0 - y.1) ^ 2 + (x.2 + y.2 + 1 / 2 - s) ^ 2)) *
          (zetaK zetaCounter 2 (rn2Equiv.symm y) * min (fCounter (U1_formula y.1 (y.2 + s))) 2) := by
    refine setIntegral_congr_fun hH_meas fun y hy => ?_
    have hy2 : 0 < (rn2Equiv.symm y).2 := hy
    rw [poissonKernel_two, fK, approxU_one_eq (rn2Equiv.symm y) s hy2 hs.1]
    simp only [Nat.cast_ofNat]
    have h1' : (x.1 - (rn2Equiv.symm y).1) 0 = x.1 0 - y.1 := rfl
    rw [h1', rn2Equiv_symm_fst, rn2Equiv_symm_snd]
    ring
  rw [hcongr]
  have hsub : B8 ⊆ H := fun y hy => hy.2.1
  exact setIntegral_eq_of_subset_of_forall_diff_eq_zero hH_meas hsub (fun y hy => by
    have hy_pos : 0 < y.2 := hy.1
    have hnot : y ∉ B8 := hy.2
    have hout : 8 ≤ |y.1| ∨ 8 ≤ |y.2| := by
      by_contra hall
      have h1 : |y.1| < 8 := not_le.mp (fun h => hall (Or.inl h))
      have h2 : |y.2| < 8 := not_le.mp (fun h => hall (Or.inr h))
      apply hnot
      refine ⟨abs_le.mp h1.le, ⟨hy_pos, ?_⟩⟩
      rwa [abs_of_pos hy_pos] at h2
    have hz0 : zetaK zetaCounter 2 (rn2Equiv.symm y) = 0 :=
      zetaK_two_eq_zero_of_outside (rn2Equiv.symm y) hout
    rw [hz0, zero_mul, mul_zero])

lemma term3_integrableOn_prod (x : Rn 2) (hx : 0 < x.2) :
    IntegrableOn (fun p : ℝ × (ℝ × ℝ) =>
      (1 / Real.pi) * ((x.2 + p.2.2 + 1 / 2 - p.1) / ((x.1 0 - p.2.1) ^ 2 + (x.2 + p.2.2 + 1 / 2 - p.1) ^ 2)) *
        (zetaK zetaCounter 2 (rn2Equiv.symm p.2) * min (fCounter (U1_formula p.2.1 (p.2.2 + p.1))) 2))
      (Ioo (0 : ℝ) (1 / 2) ×ˢ (Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8)) volume := by
  set B8 : Set (ℝ × ℝ) := Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8
  set D := Ioo (0 : ℝ) (1 / 2) ×ˢ B8
  have hB8_meas : MeasurableSet B8 := measurableSet_Icc.prod measurableSet_Ioo
  have hD_meas : MeasurableSet D := measurableSet_Ioo.prod hB8_meas
  have hmeas : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) =>
      (1 / Real.pi) * ((x.2 + p.2.2 + 1 / 2 - p.1) / ((x.1 0 - p.2.1) ^ 2 + (x.2 + p.2.2 + 1 / 2 - p.1) ^ 2)) *
        (zetaK zetaCounter 2 (rn2Equiv.symm p.2) * min (fCounter (U1_formula p.2.1 (p.2.2 + p.1))) 2))
      (volume.restrict D) := by
    refine ContinuousOn.aestronglyMeasurable ?_ hD_meas
    intro p hp
    have hb_pos : 0 < x.2 + p.2.2 + 1 / 2 - p.1 := by linarith [hp.1.2, hp.2.2.1]
    have hden_ne : (x.1 0 - p.2.1) ^ 2 + (x.2 + p.2.2 + 1 / 2 - p.1) ^ 2 ≠ 0 := by positivity
    have hnum : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => x.2 + q.2.2 + 1 / 2 - q.1) p :=
      ((continuousAt_const.add (continuousAt_snd.comp continuousAt_snd)).add continuousAt_const).sub continuousAt_fst
    have hp1 : ContinuousAt (fun q : ℝ × (ℝ × ℝ) =>
        (1 / Real.pi) * ((x.2 + q.2.2 + 1 / 2 - q.1) / ((x.1 0 - q.2.1) ^ 2 + (x.2 + q.2.2 + 1 / 2 - q.1) ^ 2))) p :=
      continuousAt_const.mul (hnum.div
        (((continuousAt_const.sub (continuousAt_fst.comp continuousAt_snd)).pow 2).add (hnum.pow 2)) hden_ne)
    have hzeta : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => zetaK zetaCounter 2 (rn2Equiv.symm q.2)) p :=
      (continuous_zetaK_two.comp continuous_snd).continuousAt
    have hU : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => U1_formula q.2.1 (q.2.2 + q.1)) p := by
      have hopen : IsOpen {r : ℝ × ℝ | 0 < r.2} := isOpen_lt continuous_const continuous_snd
      have hmem : (p.2.1, p.2.2 + p.1) ∈ {r : ℝ × ℝ | 0 < r.2} := by
        change 0 < p.2.2 + p.1; linarith [hp.1.1, hp.2.2.1]
      have hmap : Continuous (fun q : ℝ × (ℝ × ℝ) => (q.2.1, q.2.2 + q.1)) := by fun_prop
      exact (continuousOn_U1_formula.continuousAt (hopen.mem_nhds hmem)).comp
        (f := fun q : ℝ × (ℝ × ℝ) => (q.2.1, q.2.2 + q.1))
        (g := fun r : ℝ × ℝ => U1_formula r.1 r.2) hmap.continuousAt
    have hf : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => min (fCounter (U1_formula q.2.1 (q.2.2 + q.1))) 2) p :=
      (continuous_fCounter.continuousAt.comp hU).min continuousAt_const
    exact (hp1.mul (hzeta.mul hf)).continuousWithinAt
  have hdom : IntegrableOn (fun _ : ℝ × (ℝ × ℝ) => (1 / Real.pi) / x.2) D volume := by
    refine integrableOn_const ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_B8]
    exact (ENNReal.mul_lt_top (volume_Ioo_lt_top _ _) ENNReal.ofReal_lt_top).ne
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem hD_meas] with p hp
  have hb_ge : x.2 ≤ x.2 + p.2.2 + 1 / 2 - p.1 := by linarith [hp.1.2, hp.2.2.1]
  have hb_pos : 0 < x.2 + p.2.2 + 1 / 2 - p.1 := lt_of_lt_of_le hx hb_ge
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  have hz := zetaCounter_bounds (((2 : ℝ) ^ (-(2 : ℕ) : ℤ)) • rn2Equiv.symm p.2)
  have hf := fCounter_bounds (U1_formula p.2.1 (p.2.2 + p.1))
  have hmin_eq : min (fCounter (U1_formula p.2.1 (p.2.2 + p.1))) 2 = fCounter (U1_formula p.2.1 (p.2.2 + p.1)) :=
    min_eq_left (by linarith [hf.2])
  unfold zetaK
  rw [hmin_eq, abs_of_pos (by positivity : 0 < 1 / Real.pi),
    abs_of_pos (by positivity), abs_of_nonneg hz.1, abs_of_nonneg hf.1]
  have hfrac : (x.2 + p.2.2 + 1 / 2 - p.1) / ((x.1 0 - p.2.1) ^ 2 + (x.2 + p.2.2 + 1 / 2 - p.1) ^ 2) ≤ 1 / x.2 := by
    rw [div_le_div_iff₀ (by positivity) hx]
    nlinarith [sq_nonneg (x.1 0 - p.2.1)]
  have hzf : zetaCounter (((2 : ℝ) ^ (-(2 : ℕ) : ℤ)) • rn2Equiv.symm p.2) * fCounter (U1_formula p.2.1 (p.2.2 + p.1)) ≤ 1 := by
    nlinarith [hz.1, hz.2, hf.1, hf.2]
  calc (1 / Real.pi) * ((x.2 + p.2.2 + 1 / 2 - p.1) / ((x.1 0 - p.2.1) ^ 2 + (x.2 + p.2.2 + 1 / 2 - p.1) ^ 2)) *
        (zetaCounter (((2 : ℝ) ^ (-(2 : ℕ) : ℤ)) • rn2Equiv.symm p.2) * fCounter (U1_formula p.2.1 (p.2.2 + p.1)))
      ≤ (1 / Real.pi) * (1 / x.2) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by positivity)) hzf (mul_nonneg hz.1 hf.1) (by positivity)
    _ = (1 / Real.pi) / x.2 := by ring

lemma term3_integrableOn_y (x : Rn 2) (s : ℝ) (hx : 0 < x.2) (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    IntegrableOn (fun y : ℝ × ℝ =>
      (1 / Real.pi) * ((x.2 + y.2 + 1 / 2 - s) / ((x.1 0 - y.1) ^ 2 + (x.2 + y.2 + 1 / 2 - s) ^ 2)) *
        (zetaK zetaCounter 2 (rn2Equiv.symm y) * min (fCounter (U1_formula y.1 (y.2 + s))) 2))
      (Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8) volume := by
  set B8 : Set (ℝ × ℝ) := Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8
  have hB8_meas : MeasurableSet B8 := measurableSet_Icc.prod measurableSet_Ioo
  have hcont : ContinuousOn (fun y : ℝ × ℝ =>
      (1 / Real.pi) * ((x.2 + y.2 + 1 / 2 - s) / ((x.1 0 - y.1) ^ 2 + (x.2 + y.2 + 1 / 2 - s) ^ 2)) *
        (zetaK zetaCounter 2 (rn2Equiv.symm y) * min (fCounter (U1_formula y.1 (y.2 + s))) 2)) B8 := by
    intro y hy
    have hb_pos : 0 < x.2 + y.2 + 1 / 2 - s := by linarith [hy.2.1, hs.2]
    have hden_ne : (x.1 0 - y.1) ^ 2 + (x.2 + y.2 + 1 / 2 - s) ^ 2 ≠ 0 := by positivity
    have hnum : ContinuousAt (fun q : ℝ × ℝ => x.2 + q.2 + 1 / 2 - s) y :=
      ((continuousAt_const.add continuousAt_snd).add continuousAt_const).sub continuousAt_const
    have hp : ContinuousAt (fun q : ℝ × ℝ =>
        (1 / Real.pi) * ((x.2 + q.2 + 1 / 2 - s) / ((x.1 0 - q.1) ^ 2 + (x.2 + q.2 + 1 / 2 - s) ^ 2))) y :=
      continuousAt_const.mul (hnum.div (((continuousAt_const.sub continuousAt_fst).pow 2).add (hnum.pow 2)) hden_ne)
    have hU : ContinuousAt (fun q : ℝ × ℝ => U1_formula q.1 (q.2 + s)) y := by
      have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
      have hmem : (y.1, y.2 + s) ∈ {p : ℝ × ℝ | 0 < p.2} := by
        change 0 < y.2 + s; linarith [hy.2.1, hs.1]
      have hmap : Continuous (fun q : ℝ × ℝ => (q.1, q.2 + s)) := by fun_prop
      exact (continuousOn_U1_formula.continuousAt (hopen.mem_nhds hmem)).comp
        (f := fun q : ℝ × ℝ => (q.1, q.2 + s))
        (g := fun r : ℝ × ℝ => U1_formula r.1 r.2) hmap.continuousAt
    have hf : ContinuousAt (fun q : ℝ × ℝ => min (fCounter (U1_formula q.1 (q.2 + s))) 2) y :=
      (continuous_fCounter.continuousAt.comp hU).min continuousAt_const
    exact (hp.mul (continuous_zetaK_two.continuousAt.mul hf)).continuousWithinAt
  have hdom : IntegrableOn (fun _ : ℝ × ℝ => (1 / Real.pi) / x.2) B8 volume :=
    integrableOn_const (by rw [volume_B8]; exact ENNReal.ofReal_ne_top)
  refine hdom.mono' (hcont.aestronglyMeasurable hB8_meas) ?_
  filter_upwards [ae_restrict_mem hB8_meas] with y hy
  have hb_ge : x.2 ≤ x.2 + y.2 + 1 / 2 - s := by linarith [hy.2.1, hs.2]
  have hb_pos : 0 < x.2 + y.2 + 1 / 2 - s := lt_of_lt_of_le hx hb_ge
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  have hz := zetaCounter_bounds (((2 : ℝ) ^ (-(2 : ℕ) : ℤ)) • rn2Equiv.symm y)
  have hf := fCounter_bounds (U1_formula y.1 (y.2 + s))
  have hmin_eq : min (fCounter (U1_formula y.1 (y.2 + s))) 2 = fCounter (U1_formula y.1 (y.2 + s)) :=
    min_eq_left (by linarith [hf.2])
  unfold zetaK
  rw [hmin_eq, abs_of_pos (by positivity : 0 < 1 / Real.pi),
    abs_of_pos (by positivity), abs_of_nonneg hz.1, abs_of_nonneg hf.1]
  have hfrac : (x.2 + y.2 + 1 / 2 - s) / ((x.1 0 - y.1) ^ 2 + (x.2 + y.2 + 1 / 2 - s) ^ 2) ≤ 1 / x.2 := by
    rw [div_le_div_iff₀ (by positivity) hx]
    nlinarith [sq_nonneg (x.1 0 - y.1)]
  have hzf : zetaCounter (((2 : ℝ) ^ (-(2 : ℕ) : ℤ)) • rn2Equiv.symm y) * fCounter (U1_formula y.1 (y.2 + s)) ≤ 1 := by
    nlinarith [hz.1, hz.2, hf.1, hf.2]
  calc (1 / Real.pi) * ((x.2 + y.2 + 1 / 2 - s) / ((x.1 0 - y.1) ^ 2 + (x.2 + y.2 + 1 / 2 - s) ^ 2)) *
        (zetaCounter (((2 : ℝ) ^ (-(2 : ℕ) : ℤ)) • rn2Equiv.symm y) * fCounter (U1_formula y.1 (y.2 + s)))
      ≤ (1 / Real.pi) * (1 / x.2) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by positivity)) hzf (mul_nonneg hz.1 hf.1) (by positivity)
    _ = (1 / Real.pi) / x.2 := by ring

lemma term3_deltaH_bound (h : ℝ) (hh : 0 < h) (hh8 : h ≤ 1 / 8) :
    |deltaH (fun x => ∫ s in Ioo (0 : ℝ) (1 / 2), ∫ y in halfSpace 2,
      OMA.S_mo_454561.poissonKernel 2 (x.1 - y.1) (x.2 + y.2 + 1 / 2 - s) *
        fK fCounter zetaCounter 2 y (approxU 2 phiCounter zetaCounter fCounter 1 y s)) h| ≤ 200000 := by
  set F3 : Rn 2 → ℝ → ℝ := fun x s =>
    ∫ y in halfSpace 2,
      OMA.S_mo_454561.poissonKernel 2 (x.1 - y.1) (x.2 + y.2 + 1 / 2 - s) *
        fK fCounter zetaCounter 2 y (approxU 2 phiCounter zetaCounter fCounter 1 y s)
  set B8 : Set (ℝ × ℝ) := Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8
  have hB8_meas : MeasurableSet B8 := measurableSet_Icc.prod measurableSet_Ioo
  have hint_s : ∀ x : Rn 2, 0 < x.2 → IntegrableOn (F3 x) (Ioo (0 : ℝ) (1 / 2)) volume := by
    intro x hx
    have hprod := term3_integrableOn_prod x hx
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
    refine hprod.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (term3_integrand_eq x s hs).symm
  have hx1p : (0 : ℝ) < (x0 + h • e1).2 := by simp [x0, e1]
  have hx1m : (0 : ℝ) < (x0 - h • e1).2 := by simp [x0, e1]
  have hx2p : (0 : ℝ) < (x0 + h • e2).2 := by simp [x0, e2]; linarith
  have hx2m : (0 : ℝ) < (x0 - h • e2).2 := by simp [x0, e2]; linarith
  change |deltaH (fun x => ∫ s in Ioo (0 : ℝ) (1 / 2), F3 x s) h| ≤ 200000
  unfold deltaH
  rw [integral_four_div (hint_s _ hx1p) (hint_s _ hx1m) (hint_s _ hx2p) (hint_s _ hx2m)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hconst_s : IntegrableOn (fun _ : ℝ => (256000 : ℝ)) (Ioo (0 : ℝ) (1 / 2)) volume :=
    integrableOn_const (volume_Ioo_lt_top _ _).ne
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    hconst_s ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp only [F3]
    rw [term3_integrand_eq _ s hs, term3_integrand_eq _ s hs,
        term3_integrand_eq _ s hs, term3_integrand_eq _ s hs]
    rw [integral_four_div (term3_integrableOn_y _ s hx1p hs) (term3_integrableOn_y _ s hx1m hs)
        (term3_integrableOn_y _ s hx2p hs) (term3_integrableOn_y _ s hx2m hs)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hconst_y : IntegrableOn (fun _ : ℝ × ℝ => (2000 : ℝ)) B8 volume :=
      integrableOn_const (by rw [volume_B8]; exact ENNReal.ofReal_ne_top)
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      hconst_y ?_).trans ?_
    · filter_upwards [ae_restrict_mem hB8_meas] with y hy
      rw [Real.norm_eq_abs]
      set b := 1 / 2 + y.2 + 1 / 2 - s
      have hb : 3 / 8 ≤ b := by
        have hy2 : 0 < y.2 := hy.2.1
        have hs2 : s < 1 / 2 := hs.2
        simp only [b]; linarith
      set w := zetaK zetaCounter 2 (rn2Equiv.symm y) * min (fCounter (U1_formula y.1 (y.2 + s))) 2
      have hsimp : (((1 / Real.pi) * (((x0 + h • e1).2 + y.2 + 1 / 2 - s) / (((x0 + h • e1).1 0 - y.1) ^ 2 + ((x0 + h • e1).2 + y.2 + 1 / 2 - s) ^ 2)) * w +
          (1 / Real.pi) * (((x0 - h • e1).2 + y.2 + 1 / 2 - s) / (((x0 - h • e1).1 0 - y.1) ^ 2 + ((x0 - h • e1).2 + y.2 + 1 / 2 - s) ^ 2)) * w -
          (1 / Real.pi) * (((x0 + h • e2).2 + y.2 + 1 / 2 - s) / (((x0 + h • e2).1 0 - y.1) ^ 2 + ((x0 + h • e2).2 + y.2 + 1 / 2 - s) ^ 2)) * w -
          (1 / Real.pi) * (((x0 - h • e2).2 + y.2 + 1 / 2 - s) / (((x0 - h • e2).1 0 - y.1) ^ 2 + ((x0 - h • e2).2 + y.2 + 1 / 2 - s) ^ 2)) * w) / h ^ 2) =
          (1 / Real.pi) * w *
            ((b / ((-y.1 + h) ^ 2 + b ^ 2) + b / ((-y.1 - h) ^ 2 + b ^ 2) -
              (b + h) / ((-y.1) ^ 2 + (b + h) ^ 2) - (b - h) / ((-y.1) ^ 2 + (b - h) ^ 2)) / h ^ 2) := by
        simp only [x0, e1, e2, b, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : (0 : ℝ) + h * 1 - y.1 = -y.1 + h := by ring
        have h2 : (0 : ℝ) - h * 1 - y.1 = -y.1 - h := by ring
        have h3 : (1 / 2 : ℝ) + h * 0 + y.2 + 1 / 2 - s = 1 / 2 + y.2 + 1 / 2 - s := by ring
        have h4 : (1 / 2 : ℝ) - h * 0 + y.2 + 1 / 2 - s = 1 / 2 + y.2 + 1 / 2 - s := by ring
        have h5 : (1 / 2 : ℝ) + h * 1 + y.2 + 1 / 2 - s = (1 / 2 + y.2 + 1 / 2 - s) + h := by ring
        have h6 : (1 / 2 : ℝ) - h * 1 + y.2 + 1 / 2 - s = (1 / 2 + y.2 + 1 / 2 - s) - h := by ring
        have h7 : (0 : ℝ) + h * 0 - y.1 = -y.1 := by ring
        have h8 : (0 : ℝ) - h * 0 - y.1 = -y.1 := by ring
        rw [h1, h2, h3, h4, h5, h6, h7, h8]
        ring
      rw [hsimp, abs_mul, abs_mul]
      have hpb := poisson_symm_diff_bound (-y.1) b h hb hh hh8
      have hpi : |1 / Real.pi| ≤ 1 := by
        rw [abs_of_pos (by positivity)]
        exact (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
      have hw : |w| ≤ 1 := by
        have hz := zetaCounter_bounds (((2 : ℝ) ^ (-(2 : ℕ) : ℤ)) • rn2Equiv.symm y)
        have hf := fCounter_bounds (U1_formula y.1 (y.2 + s))
        have hmin_eq : min (fCounter (U1_formula y.1 (y.2 + s))) 2 = fCounter (U1_formula y.1 (y.2 + s)) :=
          min_eq_left (by linarith [hf.2])
        simp only [w, hmin_eq, zetaK]
        rw [abs_of_nonneg (mul_nonneg hz.1 hf.1)]
        nlinarith [hz.1, hz.2, hf.1, hf.2]
      have h12 : |1 / Real.pi| * |w| ≤ 1 := mul_le_one₀ hpi (abs_nonneg _) hw
      exact (mul_le_mul h12 hpb (abs_nonneg _) zero_le_one).trans (by norm_num)
    · rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_B8, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
  · rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num

lemma integrableOn_refl_B8 (x : Rn 2) :
    IntegrableOn (fun y : ℝ × ℝ =>
      (1 / (4 * Real.pi)) * Real.log ((x.1 0 - y.1) ^ 2 + (x.2 + y.2) ^ 2) * g2 (rn2Equiv.symm y))
      (Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8) volume := by
  set B8 : Set (ℝ × ℝ) := Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8
  have hB8_meas : MeasurableSet B8 := measurableSet_Icc.prod measurableSet_Ioo
  have hg2R_meas : AEStronglyMeasurable (fun y : ℝ × ℝ => g2 (rn2Equiv.symm y)) (volume.restrict B8) :=
    aestronglyMeasurable_g2_halfSpace.mono_measure (Measure.restrict_mono (fun y hy => hy.2.1) le_rfl)
  have hlog : IntegrableOn (fun y : ℝ × ℝ =>
      (1 / (4 * Real.pi)) * Real.log ((x.1 0 - y.1) ^ 2 + (x.2 + y.2) ^ 2)) B8 volume := by
    have h1 : IntegrableOn (fun y : ℝ × ℝ =>
        (1 / (4 * Real.pi)) * Real.log ((x.1 0 - y.1) ^ 2 + ((-x.2) - y.2) ^ 2)) B8 volume :=
      ((integrableOn_log_sq_add_sq (x.1 0) (-x.2) 8 (by norm_num)).mono_set
        (fun y hy => ⟨hy.1, ⟨by linarith [hy.2.1], hy.2.2.le⟩⟩)).const_mul (1 / (4 * Real.pi))
    refine h1.congr (ae_restrict_of_forall_mem hB8_meas fun y _ => ?_)
    congr 2; ring
  refine hlog.norm.mono' (hlog.aestronglyMeasurable.mul hg2R_meas) (Filter.Eventually.of_forall fun y => ?_)
  have hb := g2_bounds (rn2Equiv.symm y)
  rw [norm_mul, Real.norm_eq_abs (g2 _), abs_of_nonneg hb.1]
  exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [hb.2])

lemma integrableOn_sing_B8 (x : Rn 2) :
    IntegrableOn (fun y : ℝ × ℝ =>
      (1 / (4 * Real.pi)) * Real.log ((x.1 0 - y.1) ^ 2 + (x.2 - y.2) ^ 2) * g2 (rn2Equiv.symm y))
      (Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8) volume := by
  set B8 : Set (ℝ × ℝ) := Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8
  have hg2R_meas : AEStronglyMeasurable (fun y : ℝ × ℝ => g2 (rn2Equiv.symm y)) (volume.restrict B8) :=
    aestronglyMeasurable_g2_halfSpace.mono_measure (Measure.restrict_mono (fun y hy => hy.2.1) le_rfl)
  have hlog : IntegrableOn (fun y : ℝ × ℝ =>
      (1 / (4 * Real.pi)) * Real.log ((x.1 0 - y.1) ^ 2 + (x.2 - y.2) ^ 2)) B8 volume :=
    ((integrableOn_log_sq_add_sq (x.1 0) x.2 8 (by norm_num)).mono_set
      (fun y hy => ⟨hy.1, ⟨by linarith [hy.2.1], hy.2.2.le⟩⟩)).const_mul (1 / (4 * Real.pi))
  refine hlog.norm.mono' (hlog.aestronglyMeasurable.mul hg2R_meas) (Filter.Eventually.of_forall fun y => ?_)
  have hb := g2_bounds (rn2Equiv.symm y)
  rw [norm_mul, Real.norm_eq_abs (g2 _), abs_of_nonneg hb.1]
  exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [hb.2])

lemma green_integral_split (x : Rn 2) (hx : 0 < x.2) :
    (∫ y in halfSpace 2, greenFun 2 x y * g2 y) =
    (∫ y in Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8,
      (1 / (4 * Real.pi)) * Real.log ((x.1 0 - y.1) ^ 2 + (x.2 + y.2) ^ 2) * g2 (rn2Equiv.symm y)) -
    (∫ y in Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8,
      (1 / (4 * Real.pi)) * Real.log ((x.1 0 - y.1) ^ 2 + (x.2 - y.2) ^ 2) * g2 (rn2Equiv.symm y)) := by
  set H : Set (ℝ × ℝ) := {y : ℝ × ℝ | 0 < y.2}
  set B8 : Set (ℝ × ℝ) := Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8
  have hH_meas : MeasurableSet H := measurableSet_lt measurable_const measurable_snd
  have hB8_meas : MeasurableSet B8 := measurableSet_Icc.prod measurableSet_Ioo
  have hpre : rn2Equiv ⁻¹' H = halfSpace 2 := by ext y; rfl
  have hmp := volume_preserving_rn2.setIntegral_preimage_emb rn2Equiv.measurableEmbedding
    (fun y : ℝ × ℝ => greenFun 2 x (rn2Equiv.symm y) * g2 (rn2Equiv.symm y)) H
  rw [hpre] at hmp
  have h1 : (∫ y in halfSpace 2, greenFun 2 x y * g2 y) =
      ∫ y in H, greenFun 2 x (rn2Equiv.symm y) * g2 (rn2Equiv.symm y) := by
    rw [← hmp]
    refine setIntegral_congr_fun (measurableSet_lt measurable_const measurable_snd) fun y _ => ?_
    simp only [rn2Equiv.symm_apply_apply]
  rw [h1]
  have hsub : B8 ⊆ H := fun y hy => hy.2.1
  have h2 : (∫ y in H, greenFun 2 x (rn2Equiv.symm y) * g2 (rn2Equiv.symm y)) =
      ∫ y in B8, greenFun 2 x (rn2Equiv.symm y) * g2 (rn2Equiv.symm y) :=
    setIntegral_eq_of_subset_of_forall_diff_eq_zero hH_meas hsub (fun y hy => by
      have hy_pos : 0 < y.2 := hy.1
      have hnot : y ∉ B8 := hy.2
      have hout : 8 ≤ |y.1| ∨ 8 ≤ |y.2| := by
        by_contra hall
        have ha1 : |y.1| < 8 := not_le.mp (fun h => hall (Or.inl h))
        have ha2 : |y.2| < 8 := not_le.mp (fun h => hall (Or.inr h))
        apply hnot
        refine ⟨abs_le.mp ha1.le, ⟨hy_pos, ?_⟩⟩
        rwa [abs_of_pos hy_pos] at ha2
      have hg0 : g2 (rn2Equiv.symm y) = 0 := g2_eq_zero_of_outside (rn2Equiv.symm y) hout
      rw [hg0, mul_zero])
  rw [h2, ← integral_sub (integrableOn_refl_B8 x) (integrableOn_sing_B8 x)]
  refine setIntegral_congr_ae hB8_meas ?_
  filter_upwards [ae_fst_ne (x.1 0)] with y hne hy
  have hpos1 : 0 < (x.1 0 - y.1) ^ 2 + (x.2 + y.2) ^ 2 := by
    have : 0 < x.2 + y.2 := by linarith [hy.2.1]
    positivity
  have hpos2 : 0 < (x.1 0 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
    have : 0 < (x.1 0 - y.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
    positivity
  rw [greenFun_two, eucNorm_rn2, eucNorm_rn2]
  have he1 : ((x - reflect (rn2Equiv.symm y)).1 0) ^ 2 + (x - reflect (rn2Equiv.symm y)).2 ^ 2 =
      (x.1 0 - y.1) ^ 2 + (x.2 + y.2) ^ 2 := by
    change (x.1 0 - (rn2Equiv.symm y).1 0) ^ 2 + (x.2 - -(rn2Equiv.symm y).2) ^ 2 = _
    rw [rn2Equiv_symm_fst, rn2Equiv_symm_snd]; ring
  have he2 : ((x - rn2Equiv.symm y).1 0) ^ 2 + (x - rn2Equiv.symm y).2 ^ 2 =
      (x.1 0 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
    change (x.1 0 - (rn2Equiv.symm y).1 0) ^ 2 + (x.2 - (rn2Equiv.symm y).2) ^ 2 = _
    rw [rn2Equiv_symm_fst, rn2Equiv_symm_snd]
  rw [he1, he2, Real.log_div (Real.sqrt_pos.mpr hpos1).ne' (Real.sqrt_pos.mpr hpos2).ne',
    Real.log_sqrt hpos1.le, Real.log_sqrt hpos2.le]
  ring

lemma term2_refl_deltaH_bound (h : ℝ) (hh : 0 < h) (hh8 : h ≤ 1 / 8) :
    |deltaH (fun x => ∫ y in Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8,
      (1 / (4 * Real.pi)) * Real.log ((x.1 0 - y.1) ^ 2 + (x.2 + y.2) ^ 2) * g2 (rn2Equiv.symm y)) h| ≤ 100000 := by
  set B8 : Set (ℝ × ℝ) := Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8
  have hB8_meas : MeasurableSet B8 := measurableSet_Icc.prod measurableSet_Ioo
  unfold deltaH
  rw [integral_four_div (integrableOn_refl_B8 _) (integrableOn_refl_B8 _)
      (integrableOn_refl_B8 _) (integrableOn_refl_B8 _)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hconst_B8 : IntegrableOn (fun _ : ℝ × ℝ => (100 : ℝ)) B8 volume :=
    integrableOn_const (by rw [volume_B8]; exact ENNReal.ofReal_ne_top)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    hconst_B8 ?_).trans ?_
  · filter_upwards [ae_restrict_mem hB8_meas] with y hy
    rw [Real.norm_eq_abs]
    have hy2_pos : 0 < y.2 := hy.2.1
    set b := 1 / 2 + y.2
    have hb : 3 / 8 ≤ b := by simp only [b]; linarith
    set gy := g2 (rn2Equiv.symm y)
    have hsimp : (((1 / (4 * Real.pi)) * Real.log (((x0 + h • e1).1 0 - y.1) ^ 2 + ((x0 + h • e1).2 + y.2) ^ 2) * gy +
        (1 / (4 * Real.pi)) * Real.log (((x0 - h • e1).1 0 - y.1) ^ 2 + ((x0 - h • e1).2 + y.2) ^ 2) * gy -
        (1 / (4 * Real.pi)) * Real.log (((x0 + h • e2).1 0 - y.1) ^ 2 + ((x0 + h • e2).2 + y.2) ^ 2) * gy -
        (1 / (4 * Real.pi)) * Real.log (((x0 - h • e2).1 0 - y.1) ^ 2 + ((x0 - h • e2).2 + y.2) ^ 2) * gy) / h ^ 2) =
        (1 / (4 * Real.pi)) * gy *
          ((Real.log ((-y.1 + h) ^ 2 + b ^ 2) + Real.log ((-y.1 - h) ^ 2 + b ^ 2) -
            Real.log ((-y.1) ^ 2 + (b + h) ^ 2) - Real.log ((-y.1) ^ 2 + (b - h) ^ 2)) / h ^ 2) := by
      simp only [x0, e1, e2, b, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (0 : ℝ) + h * 1 - y.1 = -y.1 + h := by ring
      have h2 : (0 : ℝ) - h * 1 - y.1 = -y.1 - h := by ring
      have h3 : (1 / 2 : ℝ) + h * 0 + y.2 = 1 / 2 + y.2 := by ring
      have h4 : (1 / 2 : ℝ) - h * 0 + y.2 = 1 / 2 + y.2 := by ring
      have h5 : (1 / 2 : ℝ) + h * 1 + y.2 = (1 / 2 + y.2) + h := by ring
      have h6 : (1 / 2 : ℝ) - h * 1 + y.2 = (1 / 2 + y.2) - h := by ring
      have h7 : (0 : ℝ) + h * 0 - y.1 = -y.1 := by ring
      have h8 : (0 : ℝ) - h * 0 - y.1 = -y.1 := by ring
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      ring
    rw [hsimp, abs_mul, abs_mul]
    have hlb := log_refl_symm_diff_bound (-y.1) b h hb hh hh8
    have hpi : |1 / (4 * Real.pi)| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
    have hg : |gy| ≤ 1 := by
      have hgb := g2_bounds (rn2Equiv.symm y)
      rw [abs_of_nonneg hgb.1]; linarith [hgb.2]
    have h12 : |1 / (4 * Real.pi)| * |gy| ≤ 1 := mul_le_one₀ hpi (abs_nonneg _) hg
    exact (mul_le_mul h12 hlb (abs_nonneg _) zero_le_one).trans (by norm_num)
  · rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_B8, ENNReal.toReal_ofReal (by norm_num)]
    norm_num

lemma term2_sing_deltaH_eq (h : ℝ) (hh : 0 < h) :
    deltaH (fun x => -(∫ y in Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8,
      (1 / (4 * Real.pi)) * Real.log ((x.1 0 - y.1) ^ 2 + (x.2 - y.2) ^ 2) * g2 (rn2Equiv.symm y))) h =
    ∫ z in Icc (-8 : ℝ) 8 ×ˢ Ioo (-1 / 2 : ℝ) (15 / 2),
      K_h h z * g2 (rn2Equiv.symm (z.1, z.2 + 1 / 2)) := by
  set B8 : Set (ℝ × ℝ) := Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8
  set B8s : Set (ℝ × ℝ) := Icc (-8 : ℝ) 8 ×ˢ Ioo (-1 / 2 : ℝ) (15 / 2)
  have hB8_meas : MeasurableSet B8 := measurableSet_Icc.prod measurableSet_Ioo
  unfold deltaH
  set I_sing : Rn 2 → ℝ := fun x =>
    ∫ y in B8, (1 / (4 * Real.pi)) * Real.log ((x.1 0 - y.1) ^ 2 + (x.2 - y.2) ^ 2) * g2 (rn2Equiv.symm y)
  have hstep1 : (-I_sing (x0 + h • e1) + -I_sing (x0 - h • e1) - -I_sing (x0 + h • e2) - -I_sing (x0 - h • e2)) / h ^ 2 =
      (I_sing (x0 + h • e2) + I_sing (x0 - h • e2) - I_sing (x0 + h • e1) - I_sing (x0 - h • e1)) / h ^ 2 := by
    ring
  change (-I_sing (x0 + h • e1) + -I_sing (x0 - h • e1) - -I_sing (x0 + h • e2) - -I_sing (x0 - h • e2)) / h ^ 2 = _
  rw [hstep1]
  simp only [I_sing]
  rw [integral_four_div (integrableOn_sing_B8 _) (integrableOn_sing_B8 _)
      (integrableOn_sing_B8 _) (integrableOn_sing_B8 _)]
  have hcongr : ∫ y in B8,
      ((1 / (4 * Real.pi)) * Real.log (((x0 + h • e2).1 0 - y.1) ^ 2 + ((x0 + h • e2).2 - y.2) ^ 2) * g2 (rn2Equiv.symm y) +
       (1 / (4 * Real.pi)) * Real.log (((x0 - h • e2).1 0 - y.1) ^ 2 + ((x0 - h • e2).2 - y.2) ^ 2) * g2 (rn2Equiv.symm y) -
       (1 / (4 * Real.pi)) * Real.log (((x0 + h • e1).1 0 - y.1) ^ 2 + ((x0 + h • e1).2 - y.2) ^ 2) * g2 (rn2Equiv.symm y) -
       (1 / (4 * Real.pi)) * Real.log (((x0 - h • e1).1 0 - y.1) ^ 2 + ((x0 - h • e1).2 - y.2) ^ 2) * g2 (rn2Equiv.symm y)) / h ^ 2 =
      ∫ y in B8, K_h h (y.1, y.2 - 1 / 2) * g2 (rn2Equiv.symm y) := by
    refine setIntegral_congr_ae hB8_meas ?_
    filter_upwards [ae_fst_ne 0, ae_fst_ne h, ae_fst_ne (-h)] with y hy0 hyh hym _
    set z₂ := y.2 - 1 / 2
    have hp1 : 0 < y.1 ^ 2 + (z₂ - h) ^ 2 := by positivity
    have hp2 : 0 < y.1 ^ 2 + (z₂ + h) ^ 2 := by positivity
    have hp3 : 0 < (y.1 - h) ^ 2 + z₂ ^ 2 := by
      have : 0 < (y.1 - h) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hyh)
      positivity
    have hp4 : 0 < (y.1 + h) ^ 2 + z₂ ^ 2 := by
      have : 0 < (y.1 + h) ^ 2 := sq_pos_of_ne_zero (by intro heq; apply hym; linarith)
      positivity
    have ha1 : ((x0 + h • e2).1 0 - y.1) ^ 2 + ((x0 + h • e2).2 - y.2) ^ 2 = y.1 ^ 2 + (z₂ - h) ^ 2 := by
      simp [x0, e2, z₂]; ring
    have ha2 : ((x0 - h • e2).1 0 - y.1) ^ 2 + ((x0 - h • e2).2 - y.2) ^ 2 = y.1 ^ 2 + (z₂ + h) ^ 2 := by
      simp [x0, e2, z₂]; ring
    have ha3 : ((x0 + h • e1).1 0 - y.1) ^ 2 + ((x0 + h • e1).2 - y.2) ^ 2 = (y.1 - h) ^ 2 + z₂ ^ 2 := by
      simp [x0, e1, z₂]; ring
    have ha4 : ((x0 - h • e1).1 0 - y.1) ^ 2 + ((x0 - h • e1).2 - y.2) ^ 2 = (y.1 + h) ^ 2 + z₂ ^ 2 := by
      simp [x0, e1, z₂]; ring
    rw [ha1, ha2, ha3, ha4]
    unfold K_h
    change _ = (1 / (4 * Real.pi * h ^ 2)) *
      Real.log (((y.1 ^ 2 + (z₂ - h) ^ 2) * (y.1 ^ 2 + (z₂ + h) ^ 2)) /
                (((y.1 - h) ^ 2 + z₂ ^ 2) * ((y.1 + h) ^ 2 + z₂ ^ 2))) * g2 (rn2Equiv.symm y)
    rw [Real.log_div (mul_pos hp1 hp2).ne' (mul_pos hp3 hp4).ne',
      Real.log_mul hp1.ne' hp2.ne', Real.log_mul hp3.ne' hp4.ne']
    field_simp [hh.ne', Real.pi_ne_zero]
    ring
  rw [hcongr]
  have htr_mp : MeasurePreserving (fun z : ℝ × ℝ => (z.1, z.2 + 1 / 2)) volume volume := by
    have h1 : MeasurePreserving (fun z : ℝ × ℝ => z + ((0 : ℝ), (1 / 2 : ℝ))) volume volume :=
      measurePreserving_add_right volume ((0 : ℝ), (1 / 2 : ℝ))
    convert h1 using 1
    ext z <;> simp
  have htr_emb : MeasurableEmbedding (fun z : ℝ × ℝ => (z.1, z.2 + 1 / 2)) := by
    have h1 := (MeasurableEquiv.addRight ((0 : ℝ), (1 / 2 : ℝ))).measurableEmbedding
    convert h1 using 1
    ext z <;> simp
  have hpre : (fun z : ℝ × ℝ => (z.1, z.2 + 1 / 2)) ⁻¹' B8 = B8s := by
    ext z
    simp only [mem_preimage, B8, B8s, mem_prod, mem_Icc, mem_Ioo]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  have hmp := htr_mp.setIntegral_preimage_emb htr_emb
    (fun y : ℝ × ℝ => K_h h (y.1, y.2 - 1 / 2) * g2 (rn2Equiv.symm y)) B8
  rw [hpre] at hmp
  rw [← hmp]
  congr 1; ext z
  simp

lemma integral_inv_max_QR_bound :
    ∫ z in Icc (-(1 / 20000 : ℝ)) (1 / 20000) ×ˢ Icc (-(1 / 20000 : ℝ)) (1 / 20000),
      8000 * (1 / max |z.1| |z.2|) ≤ 10 ^ 6 := by
  let R : ℝ := 1 / 20000
  have hR_pos : 0 < R := by norm_num [R]
  set QR : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hbad_int_QR : IntegrableOn (fun z : ℝ × ℝ => 8000 * (1 / max |z.1| |z.2|)) QR volume :=
    (integrableOn_inv_max R hR_pos).const_mul 8000
  have hnonneg : ∀ z : ℝ × ℝ, 0 ≤ 8000 * (1 / max |z.1| |z.2|) := fun z => by positivity
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnonneg)
    hbad_int_QR.aestronglyMeasurable]
  have hlin : ∫⁻ z in QR, ENNReal.ofReal (8000 * (1 / max |z.1| |z.2|)) ≤ ENNReal.ofReal (10 ^ 6) := by
    have hle1 : ∫⁻ z in QR, ENNReal.ofReal (8000 * (1 / max |z.1| |z.2|)) ≤
        ∫⁻ z in QR,
          (ENNReal.ofReal (if |z.2| ≤ |z.1| then 8000 / |z.1| else 0) +
           ENNReal.ofReal (if |z.1| ≤ |z.2| then 8000 / |z.2| else 0)) := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ENNReal.ofReal_add (by split_ifs <;> positivity) (by split_ifs <;> positivity)]
      apply ENNReal.ofReal_le_ofReal
      by_cases h12 : |z.2| ≤ |z.1|
      · rw [max_eq_left h12, if_pos h12]
        have : 0 ≤ if |z.1| ≤ |z.2| then 8000 / |z.2| else 0 := by split_ifs <;> positivity
        linarith [show 8000 * (1 / |z.1|) = 8000 / |z.1| by ring]
      · have h21 : |z.1| ≤ |z.2| := le_of_not_ge h12
        rw [max_eq_right h21, if_pos h21]
        have : 0 ≤ if |z.2| ≤ |z.1| then 8000 / |z.1| else 0 := by split_ifs <;> positivity
        linarith [show 8000 * (1 / |z.2|) = 8000 / |z.2| by ring]
    refine hle1.trans ?_
    have hm1 : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (if |z.2| ≤ |z.1| then 8000 / |z.1| else 0)) :=
      ENNReal.measurable_ofReal.comp
        (Measurable.ite (measurableSet_le measurable_snd.abs measurable_fst.abs)
          (measurable_const.div measurable_fst.abs) measurable_const)
    rw [lintegral_add_left hm1]
    have hQ : volume.restrict QR = (volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (-R) R)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hp1 : ∫⁻ z in QR, ENNReal.ofReal (if |z.2| ≤ |z.1| then 8000 / |z.1| else 0) ≤
        ENNReal.ofReal (16000 * (2 * R)) := by
      rw [hQ, lintegral_prod _ hm1.aemeasurable]
      calc ∫⁻ x in Icc (-R) R, ∫⁻ y in Icc (-R) R,
              ENNReal.ofReal (if |y| ≤ |x| then 8000 / |x| else 0)
          ≤ ∫⁻ _ in Icc (-R) R, ENNReal.ofReal (2 * 8000) :=
            lintegral_mono (fun x => lintegral_inv_abs_inner R 8000 (by norm_num) x)
        _ = ENNReal.ofReal (2 * 8000) * volume (Icc (-R) R) := by rw [setLIntegral_const]
        _ = ENNReal.ofReal (16000 * (2 * R)) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    have hp2 : ∫⁻ z in QR, ENNReal.ofReal (if |z.1| ≤ |z.2| then 8000 / |z.2| else 0) ≤
        ENNReal.ofReal (16000 * (2 * R)) := by
      have hm2 : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (if |z.1| ≤ |z.2| then 8000 / |z.2| else 0)) :=
        ENNReal.measurable_ofReal.comp
          (Measurable.ite (measurableSet_le measurable_fst.abs measurable_snd.abs)
            (measurable_const.div measurable_snd.abs) measurable_const)
      rw [hQ, lintegral_prod_symm _ hm2.aemeasurable]
      rw [hQ, lintegral_prod _ hm1.aemeasurable] at hp1
      exact hp1
    calc _ ≤ ENNReal.ofReal (16000 * (2 * R)) + ENNReal.ofReal (16000 * (2 * R)) := add_le_add hp1 hp2
      _ = ENNReal.ofReal (16000 * (2 * R) + 16000 * (2 * R)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (10 ^ 6) := ENNReal.ofReal_le_ofReal (by norm_num [R])
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  simpa using htr

lemma term2_ext_bound (h : ℝ) (hh : 0 < h) (hhR : h ≤ 1 / 60000) :
    |∫ z in (Icc (-8 : ℝ) 8 ×ˢ Ioo (-1 / 2 : ℝ) (15 / 2)) \
        (Icc (-(1 / 20000 : ℝ)) (1 / 20000) ×ˢ Icc (-(1 / 20000 : ℝ)) (1 / 20000)),
      K_h h z * g2 (rn2Equiv.symm (z.1, z.2 + 1 / 2))| ≤ 10 ^ 11 := by
  set B8s : Set (ℝ × ℝ) := Icc (-8 : ℝ) 8 ×ˢ Ioo (-1 / 2 : ℝ) (15 / 2)
  set QR : Set (ℝ × ℝ) := Icc (-(1 / 20000 : ℝ)) (1 / 20000) ×ˢ Icc (-(1 / 20000 : ℝ)) (1 / 20000)
  set Ext : Set (ℝ × ℝ) := B8s \ QR
  have hB8s_vol : volume B8s = ENNReal.ofReal 128 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hExt_meas : MeasurableSet Ext :=
    (measurableSet_Icc.prod measurableSet_Ioo).diff (measurableSet_Icc.prod measurableSet_Icc)
  have hExt_fin : volume Ext ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono diff_subset) (by rw [hB8s_vol]; exact ENNReal.ofReal_lt_top)).ne
  rw [← Real.norm_eq_abs]
  have hnorm : ‖∫ z in Ext, K_h h z * g2 (rn2Equiv.symm (z.1, z.2 + 1 / 2))‖ ≤
      ∫ _ in Ext, (4 * 10 ^ 8 : ℝ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (integrableOn_const hExt_fin) ?_
    filter_upwards [ae_restrict_mem hExt_meas] with z hz
    have hb := g2_bounds (rn2Equiv.symm (z.1, z.2 + 1 / 2))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
    have hm_ge_R : (1 / 20000 : ℝ) ≤ max |z.1| |z.2| := by
      by_contra hlt
      have hlt' : max |z.1| |z.2| < 1 / 20000 := not_le.mp hlt
      apply hz.2
      exact ⟨abs_le.mp (le_trans (le_max_left _ _) hlt'.le),
             abs_le.mp (le_trans (le_max_right _ _) hlt'.le)⟩
    have hm_ge_2h : 2 * h ≤ max |z.1| |z.2| := le_trans (by linarith) hm_ge_R
    have hKb := K_h_abs_bound hh hm_ge_2h
    set m := max |z.1| |z.2|
    have hm_pos : 0 < m := lt_of_lt_of_le (by norm_num) hm_ge_R
    have hsq_le : |z.1 ^ 2 - z.2 ^ 2| ≤ m ^ 2 := by
      have h1 : z.1 ^ 2 ≤ m ^ 2 := by
        rw [← sq_abs z.1]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
      have h2 : z.2 ^ 2 ≤ m ^ 2 := by
        rw [← sq_abs z.2]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
      rw [abs_le]; constructor <;> nlinarith
    have hK_le : |K_h h z| ≤ 4 * 10 ^ 8 := by
      calc |K_h h z| ≤ |z.1 ^ 2 - z.2 ^ 2| / m ^ 4 := hKb
        _ ≤ m ^ 2 / m ^ 4 := div_le_div_of_nonneg_right hsq_le (by positivity)
        _ = 1 / m ^ 2 := by field_simp [hm_pos.ne']
        _ ≤ 1 / (1 / 20000 : ℝ) ^ 2 :=
            one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hm_ge_R 2)
        _ = 4 * 10 ^ 8 := by norm_num
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [hb.2])).trans hK_le
  refine hnorm.trans ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  have hvol_le : (volume Ext).toReal ≤ 128 := by
    have h1 : volume Ext ≤ volume B8s := measure_mono diff_subset
    rw [hB8s_vol] at h1
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  nlinarith

lemma term2_annulus_pointwise {h : ℝ} (hh : 0 < h) (hhR : h ≤ 1 / 60000) {z : ℝ × ℝ}
    (hz1 : |z.1| ≤ 1 / 20000) (hz2 : |z.2| ≤ 1 / 20000)
    (hm_ge : 2 * h ≤ max |z.1| |z.2|) :
    let Sh : Set (ℝ × ℝ) := {w : ℝ × ℝ | 3 * h ≤ w.1 ∧ w.1 ≤ 1 / 20000 ∧ 0 ≤ w.2 ∧ w.2 ≤ w.1 / 2}
    Sh.indicator (fun w => 1 / (36 * w.1 ^ 2 * (-Real.log w.1))) z -
      8000 * (1 / max |z.1| |z.2|) ≤
      K_h h z * psi (U1_formula z.1 (1 + z.2) - cStar) := by
  intro Sh
  have hexp := U1_expansion z.1 z.2 (by linarith) (by linarith)
  have halpha := alpha_bounds
  by_cases hzS : z ∈ Sh
  · rw [Set.indicator_of_mem hzS]
    have hK_lb : 1 / (12 * z.1 ^ 2) ≤ K_h h z :=
      K_h_sector_lower hh (by linarith [hzS.1]) hzS.2.2.1 hzS.2.2.2
    have hq_lb : (1 / 100) * z.1 ^ 2 ≤ U1_formula z.1 (1 + z.2) - cStar := by
      have hz1_pos : 0 < z.1 := by linarith [hzS.1]
      have hz1_le_R : z.1 ≤ 1 / 20000 := hzS.2.1
      have hsq : (3 / 4) * z.1 ^ 2 ≤ z.1 ^ 2 - z.2 ^ 2 := by nlinarith [hzS.2.2.1, hzS.2.2.2]
      have hsum : |z.1| + |z.2| ≤ (3 / 2) * z.1 := by
        rw [abs_of_pos hz1_pos, abs_of_nonneg hzS.2.2.1]
        linarith [hzS.2.2.2]
      have hcub : 300 * (|z.1| + |z.2|) ^ 3 ≤ 1020 * z.1 ^ 3 := by
        have h3 : (|z.1| + |z.2|) ^ 3 ≤ ((3 / 2) * z.1) ^ 3 := pow_le_pow_left₀ (by positivity) hsum 3
        have h3' : ((3 / 2) * z.1) ^ 3 = (27 / 8) * z.1 ^ 3 := by ring
        nlinarith [pow_nonneg hz1_pos.le 3]
      have hsmall : 1020 * z.1 ^ 3 ≤ (51 / 1000) * z.1 ^ 2 := by
        have : 1020 * z.1 ≤ 51 / 1000 := by linarith
        nlinarith [sq_nonneg z.1]
      have h1 := (abs_le.mp hexp).1
      have h2 : (1 / 16) * z.1 ^ 2 ≤ alpha * (z.1 ^ 2 - z.2 ^ 2) := by nlinarith [halpha.1]
      have h3 : (1 / 100) * z.1 ^ 2 + (51 / 1000) * z.1 ^ 2 ≤ (1 / 16) * z.1 ^ 2 := by
        nlinarith [sq_nonneg z.1]
      linarith
    have hz1_pos : 0 < z.1 := by linarith [hzS.1]
    have hq_pos : 0 < U1_formula z.1 (1 + z.2) - cStar :=
      lt_of_lt_of_le (by positivity) hq_lb
    have hq_le : U1_formula z.1 (1 + z.2) - cStar ≤ Real.exp (-4) := by
      have h1 := (abs_le.mp hexp).2
      have hsq : z.1 ^ 2 - z.2 ^ 2 ≤ (1 / 20000 : ℝ) ^ 2 := by nlinarith [hzS.2.1, hzS.2.2.1]
      have hcub : 300 * (|z.1| + |z.2|) ^ 3 ≤ 1 / 1000 := by
        have : |z.1| + |z.2| ≤ 1 / 10000 := by linarith
        have : (|z.1| + |z.2|) ^ 3 ≤ (1 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
        linarith
      have h100 : U1_formula z.1 (1 + z.2) - cStar ≤ 1 / 100 := by nlinarith [halpha.2]
      have h181 : (1 : ℝ) / 100 ≤ 1 / 81 := by norm_num
      linarith [inv_81_lt_exp_neg_four]
    have hpsi_lb : 1 / (3 * (-Real.log z.1)) ≤ psi (U1_formula z.1 (1 + z.2) - cStar) := by
      rw [psi_pos_eq hq_pos hq_le]
      have hlog1 : Real.log ((1 / 100) * z.1 ^ 2) ≤ Real.log (U1_formula z.1 (1 + z.2) - cStar) :=
        Real.log_le_log (by positivity) hq_lb
      have hlog_expand : Real.log ((1 / 100) * z.1 ^ 2) = -Real.log 100 + 2 * Real.log z.1 := by
        rw [Real.log_mul (by norm_num) (sq_pos_of_pos hz1_pos).ne', Real.log_pow, one_div, Real.log_inv]
        norm_num
      have hlog100 : Real.log 100 ≤ -Real.log z.1 := by
        rw [← Real.log_inv]
        exact Real.log_le_log (by norm_num) (by
          rw [le_inv_comm₀ (by norm_num) hz1_pos]
          linarith [hzS.2.1])
      have hmlog_pos : 0 < -Real.log (U1_formula z.1 (1 + z.2) - cStar) := by
        have : Real.log (U1_formula z.1 (1 + z.2) - cStar) ≤ -4 := by
          calc Real.log (U1_formula z.1 (1 + z.2) - cStar) ≤ Real.log (Real.exp (-4)) :=
                Real.log_le_log hq_pos hq_le
            _ = -4 := Real.log_exp _
        linarith
      exact one_div_le_one_div_of_le hmlog_pos (by linarith)
    have hprod : 1 / (36 * z.1 ^ 2 * (-Real.log z.1)) ≤ K_h h z * psi (U1_formula z.1 (1 + z.2) - cStar) := by
      have hz1_pos : 0 < z.1 := by linarith [hzS.1]
      have hmlog_pos : 0 < -Real.log z.1 := by linarith [Real.log_neg hz1_pos (by linarith [hzS.2.1] : z.1 < 1)]
      have h1 : (1 / (12 * z.1 ^ 2)) * (1 / (3 * (-Real.log z.1))) ≤
          K_h h z * psi (U1_formula z.1 (1 + z.2) - cStar) :=
        mul_le_mul hK_lb hpsi_lb (by positivity) (le_trans (by positivity) hK_lb)
      have h2 : (1 / (12 * z.1 ^ 2)) * (1 / (3 * (-Real.log z.1))) =
          1 / (36 * z.1 ^ 2 * (-Real.log z.1)) := by ring
      linarith
    have hnonneg : 0 ≤ 8000 * (1 / max |z.1| |z.2|) := by positivity
    linarith
  · rw [Set.indicator_of_notMem hzS, zero_sub]
    by_cases hnonneg : 0 ≤ K_h h z * psi (U1_formula z.1 (1 + z.2) - cStar)
    · have : 0 ≤ 8000 * (1 / max |z.1| |z.2|) := by positivity
      linarith
    · have hneg : K_h h z * psi (U1_formula z.1 (1 + z.2) - cStar) < 0 := not_le.mp hnonneg
      set m := max |z.1| |z.2|
      have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_ge
      have hdiff_le : |z.1 ^ 2 - z.2 ^ 2| ≤ 28800 * m ^ 3 := by
        have hsum_le : |z.1| + |z.2| ≤ 2 * m := by linarith [le_max_left |z.1| |z.2|, le_max_right |z.1| |z.2|]
        have hcub : (|z.1| + |z.2|) ^ 3 ≤ 8 * m ^ 3 := by
          calc (|z.1| + |z.2|) ^ 3 ≤ (2 * m) ^ 3 := pow_le_pow_left₀ (by positivity) hsum_le 3
            _ = 8 * m ^ 3 := by ring
        rcases lt_trichotomy (z.1 ^ 2) (z.2 ^ 2) with hlt | heq | hgt
        · have hKneg : K_h h z < 0 := K_h_sign_neg hh hm_ge hlt
          have hpsi_pos : 0 < psi (U1_formula z.1 (1 + z.2) - cStar) := by nlinarith
          have hq_pos : 0 < U1_formula z.1 (1 + z.2) - cStar := by
            by_contra hqle
            have hqle' : U1_formula z.1 (1 + z.2) - cStar ≤ 0 := not_lt.mp hqle
            rcases hqle'.eq_or_lt with hq0 | hqneg
            · rw [hq0, psi_zero] at hpsi_pos; linarith
            · linarith [psi_sign_neg hqneg]
          have h1 := (abs_le.mp hexp).2
          rw [abs_of_neg (by linarith)]
          nlinarith [halpha.1]
        · rw [K_h_eq_zero_of_sq_eq h heq, zero_mul] at hneg
          linarith
        · have hKpos : 0 < K_h h z := K_h_sign_pos hh hm_ge hgt
          have hpsi_neg : psi (U1_formula z.1 (1 + z.2) - cStar) < 0 := by nlinarith
          have hq_neg : U1_formula z.1 (1 + z.2) - cStar < 0 := by
            by_contra hqge
            linarith [psi_nonneg_of_nonneg (not_lt.mp hqge)]
          have h1 := (abs_le.mp hexp).1
          rw [abs_of_pos (by linarith)]
          nlinarith [halpha.1]
      have hK_le : |K_h h z| ≤ 28800 / m := by
        calc |K_h h z| ≤ |z.1 ^ 2 - z.2 ^ 2| / m ^ 4 := K_h_abs_bound hh hm_ge
          _ ≤ (28800 * m ^ 3) / m ^ 4 := div_le_div_of_nonneg_right hdiff_le (by positivity)
          _ = 28800 / m := by field_simp [hm_pos.ne']
      have hprod_abs : |K_h h z * psi (U1_formula z.1 (1 + z.2) - cStar)| ≤ 8000 * (1 / m) := by
        rw [abs_mul]
        have h1 := mul_le_mul hK_le (psi_abs_le_quarter (U1_formula z.1 (1 + z.2) - cStar))
          (abs_nonneg _) (by positivity)
        have h2 : (28800 / m) * (1 / 4) = 7200 * (1 / m) := by ring
        have h3 : 7200 * (1 / m) ≤ 8000 * (1 / m) := by nlinarith [one_div_pos.mpr hm_pos]
        linarith
      linarith [(abs_le.mp hprod_abs).1]

lemma term2_annulus_lower (h : ℝ) (hh : 0 < h) (hhR : h ≤ 1 / 60000) :
    (1 / 72) * (Real.log (-Real.log (3 * h)) - Real.log (-Real.log (1 / 20000))) - 10 ^ 6 ≤
      ∫ z in (Icc (-(1 / 20000 : ℝ)) (1 / 20000) ×ˢ Icc (-(1 / 20000 : ℝ)) (1 / 20000)) \
          (Icc (-(2 * h)) (2 * h) ×ˢ Icc (-(2 * h)) (2 * h)),
        K_h h z * g2 (rn2Equiv.symm (z.1, z.2 + 1 / 2)) := by
  let R : ℝ := 1 / 20000
  set QR : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  set Q2h : Set (ℝ × ℝ) := Icc (-(2 * h)) (2 * h) ×ˢ Icc (-(2 * h)) (2 * h)
  set Ah : Set (ℝ × ℝ) := QR \ Q2h
  have hQR_meas : MeasurableSet QR := measurableSet_Icc.prod measurableSet_Icc
  have hAh_meas : MeasurableSet Ah := hQR_meas.diff (measurableSet_Icc.prod measurableSet_Icc)
  have hKh_Ah : IntegrableOn (K_h h) Ah volume :=
    (integrableOn_K_h h R hh (by norm_num [R])).mono_set diff_subset
  set q : ℝ × ℝ → ℝ := fun z => U1_formula z.1 (1 + z.2) - cStar
  have hAh_int : IntegrableOn (fun z => K_h h z * psi (q z)) Ah volume := by
    have hpsi_cont : ContinuousOn (fun z => psi (q z)) Ah := by
      have hU : ContinuousOn (fun z : ℝ × ℝ => U1_formula z.1 (1 + z.2)) Ah := by
        have h1 : ContinuousOn (fun z : ℝ × ℝ => U1_formula z.1 (z.2 + 1)) Ah :=
          continuousOn_U1_shift 1 Ah (fun z hz => by
            have : -(1 / 20000 : ℝ) ≤ z.2 := hz.1.2.1
            linarith)
        exact h1.congr (fun z _ => by congr 1; ring)
      exact continuous_psi.comp_continuousOn (hU.sub continuousOn_const)
    refine hKh_Ah.norm.mono' (hKh_Ah.aestronglyMeasurable.mul (hpsi_cont.aestronglyMeasurable hAh_meas))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs (psi (q z))]
    exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [psi_abs_le_quarter (q z)])
  have hAh_eq : ∫ z in Ah, K_h h z * g2 (rn2Equiv.symm (z.1, z.2 + 1 / 2)) =
      ∫ z in Ah, K_h h z * psi (q z) := by
    have h1 : ∫ z in Ah, K_h h z * g2 (rn2Equiv.symm (z.1, z.2 + 1 / 2)) =
        ∫ z in Ah, (K_h h z * (1 / 2) + K_h h z * psi (q z)) := by
      refine setIntegral_congr_fun hAh_meas fun z hz => ?_
      have hge := g2_eq_near_x0 z (abs_le.mpr hz.1.1) (abs_le.mpr hz.1.2)
      have hpair : (z.1, z.2 + 1 / 2) = (z.1, 1 / 2 + z.2) := by
        ext <;> [rfl; ring]
      rw [hpair, hge]
      simp only [q]
      ring
    rw [h1, integral_add (hKh_Ah.mul_const (1 / 2)) hAh_int, integral_mul_const,
      integral_K_h_annulus_zero h R hh (by norm_num [R]; linarith), zero_mul, zero_add]
  rw [hAh_eq]
  set Sh : Set (ℝ × ℝ) := {z : ℝ × ℝ | 3 * h ≤ z.1 ∧ z.1 ≤ R ∧ 0 ≤ z.2 ∧ z.2 ≤ z.1 / 2}
  have hSh_meas : MeasurableSet Sh :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.div_const 2))))
  have hSh_sub : Sh ⊆ Ah := by
    intro z hz
    have hR_pos : 0 < R := by norm_num [R]
    refine ⟨⟨⟨by linarith [hz.1], hz.2.1⟩, ⟨by linarith [hz.2.2.1], by linarith [hz.2.1, hz.2.2.2]⟩⟩, ?_⟩
    intro hmem
    linarith [hmem.1.2, hz.1]
  have hSh_ind_int : IntegrableOn (Sh.indicator (fun z : ℝ × ℝ => 1 / (36 * z.1 ^ 2 * (-Real.log z.1)))) Ah volume := by
    have hlogR : Real.log R < 0 := Real.log_neg (by norm_num [R]) (by norm_num [R])
    have hpos1 : 0 < -Real.log R := by linarith
    have h1 : IntegrableOn (fun z : ℝ × ℝ => 1 / (36 * z.1 ^ 2 * (-Real.log z.1))) Sh volume := by
      have hbound : ∀ z ∈ Sh, ‖1 / (36 * z.1 ^ 2 * (-Real.log z.1))‖ ≤
          1 / (36 * (3 * h) ^ 2 * (-Real.log R)) := by
        intro z hz
        have hz1_pos : 0 < z.1 := by linarith [hz.1]
        have hlogz : Real.log z.1 ≤ Real.log R := Real.log_le_log hz1_pos hz.2.1
        have hpos2 : 0 < -Real.log z.1 := by linarith
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        apply one_div_le_one_div_of_le (by positivity)
        have hsq : (3 * h) ^ 2 ≤ z.1 ^ 2 := by nlinarith [hz.1]
        nlinarith
      have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => 1 / (36 * z.1 ^ 2 * (-Real.log z.1))) (volume.restrict Sh) := by
        refine Measurable.aestronglyMeasurable ?_
        exact measurable_const.div
          ((measurable_const.mul (measurable_fst.pow_const 2)).mul (Real.measurable_log.comp measurable_fst).neg)
      have hSh_fin : volume Sh ≠ ⊤ := by
        have hQR_fin : volume QR < ⊤ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top (volume_Icc_lt_top _ _) (volume_Icc_lt_top _ _)
        exact (lt_of_le_of_lt (measure_mono (hSh_sub.trans diff_subset)) hQR_fin).ne
      exact (integrableOn_const hSh_fin).mono' hmeas (ae_restrict_of_forall_mem hSh_meas hbound)
    exact (integrableOn_indicator_iff hSh_meas).mpr (by rwa [inter_eq_left.mpr hSh_sub])
  have hbad_int_QR : IntegrableOn (fun z : ℝ × ℝ => 8000 * (1 / max |z.1| |z.2|)) QR volume :=
    (integrableOn_inv_max R (by norm_num [R])).const_mul 8000
  have hlow_int : IntegrableOn (fun z => Sh.indicator (fun w => 1 / (36 * w.1 ^ 2 * (-Real.log w.1))) z -
      8000 * (1 / max |z.1| |z.2|)) Ah volume :=
    hSh_ind_int.sub (hbad_int_QR.mono_set diff_subset)
  have hpointwise : ∀ z ∈ Ah,
      Sh.indicator (fun w => 1 / (36 * w.1 ^ 2 * (-Real.log w.1))) z -
        8000 * (1 / max |z.1| |z.2|) ≤ K_h h z * psi (q z) := by
    intro z hz
    have hm_ge : 2 * h ≤ max |z.1| |z.2| := by
      by_contra hlt
      have hlt' : max |z.1| |z.2| < 2 * h := not_le.mp hlt
      apply hz.2
      exact ⟨abs_le.mp (le_trans (le_max_left _ _) hlt'.le),
             abs_le.mp (le_trans (le_max_right _ _) hlt'.le)⟩
    exact term2_annulus_pointwise hh hhR (abs_le.mpr hz.1.1) (abs_le.mpr hz.1.2) hm_ge
  have hAh_lb := setIntegral_mono_on hlow_int hAh_int hAh_meas hpointwise
  rw [integral_sub hSh_ind_int (hbad_int_QR.mono_set diff_subset),
      setIntegral_indicator hSh_meas, inter_eq_right.mpr hSh_sub,
      integral_sector_lower_eq (3 * h) R (by positivity) (by norm_num [R]; linarith) (by norm_num [R])] at hAh_lb
  have hbad_bound : ∫ z in Ah, 8000 * (1 / max |z.1| |z.2|) ≤ 10 ^ 6 := by
    have h1 : ∫ z in Ah, 8000 * (1 / max |z.1| |z.2|) ≤
        ∫ z in QR, 8000 * (1 / max |z.1| |z.2|) :=
      setIntegral_mono_set hbad_int_QR (Filter.Eventually.of_forall fun z => by positivity)
        (Filter.Eventually.of_forall diff_subset)
    exact h1.trans integral_inv_max_QR_bound
  linarith

lemma term2_deltaH_lower (h : ℝ) (hh : 0 < h) (hhR : h ≤ 1 / 60000) :
    (1 / 72) * (Real.log (-Real.log (3 * h)) - Real.log (-Real.log (1 / 20000))) -
      (10 ^ 12 + ∫ w in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, |K_h 1 w|) ≤
      deltaH (fun x => ∫ y in halfSpace 2, greenFun 2 x y * g2 y) h := by
  have hh8 : h ≤ 1 / 8 := by linarith
  have hx1p : (0 : ℝ) < (x0 + h • e1).2 := by simp [x0, e1]
  have hx1m : (0 : ℝ) < (x0 - h • e1).2 := by simp [x0, e1]
  have hx2p : (0 : ℝ) < (x0 + h • e2).2 := by simp [x0, e2]; linarith
  have hx2m : (0 : ℝ) < (x0 - h • e2).2 := by simp [x0, e2]; linarith
  set B8 : Set (ℝ × ℝ) := Icc (-8 : ℝ) 8 ×ˢ Ioo (0 : ℝ) 8
  set B8s : Set (ℝ × ℝ) := Icc (-8 : ℝ) 8 ×ˢ Ioo (-1 / 2 : ℝ) (15 / 2)
  have hB8_meas : MeasurableSet B8 := measurableSet_Icc.prod measurableSet_Ioo
  have hB8s_meas : MeasurableSet B8s := measurableSet_Icc.prod measurableSet_Ioo
  set I_refl : Rn 2 → ℝ := fun x =>
    ∫ y in B8, (1 / (4 * Real.pi)) * Real.log ((x.1 0 - y.1) ^ 2 + (x.2 + y.2) ^ 2) * g2 (rn2Equiv.symm y)
  set I_sing : Rn 2 → ℝ := fun x =>
    ∫ y in B8, (1 / (4 * Real.pi)) * Real.log ((x.1 0 - y.1) ^ 2 + (x.2 - y.2) ^ 2) * g2 (rn2Equiv.symm y)
  have hdelta_split : deltaH (fun x => ∫ y in halfSpace 2, greenFun 2 x y * g2 y) h =
      deltaH I_refl h + deltaH (fun x => -I_sing x) h := by
    unfold deltaH
    dsimp only
    rw [green_integral_split _ hx1p, green_integral_split _ hx1m,
        green_integral_split _ hx2p, green_integral_split _ hx2m]
    simp only [I_refl, I_sing, B8]
    ring
  rw [hdelta_split, term2_sing_deltaH_eq h hh]
  have hrefl_bound := term2_refl_deltaH_bound h hh hh8
  set gS : ℝ × ℝ → ℝ := fun z => g2 (rn2Equiv.symm (z.1, z.2 + 1 / 2))
  let R : ℝ := 1 / 20000
  set QR : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  set Q2h : Set (ℝ × ℝ) := Icc (-(2 * h)) (2 * h) ×ˢ Icc (-(2 * h)) (2 * h)
  set Ah : Set (ℝ × ℝ) := QR \ Q2h
  set Ext : Set (ℝ × ℝ) := B8s \ QR
  have hQR_meas : MeasurableSet QR := measurableSet_Icc.prod measurableSet_Icc
  have hAh_meas : MeasurableSet Ah := hQR_meas.diff (measurableSet_Icc.prod measurableSet_Icc)
  have hExt_meas : MeasurableSet Ext := hB8s_meas.diff hQR_meas
  have hQR_sub : QR ⊆ B8s := by
    intro z hz
    have hz11 : -(1 / 20000 : ℝ) ≤ z.1 := hz.1.1
    have hz12 : z.1 ≤ 1 / 20000 := hz.1.2
    have hz21 : -(1 / 20000 : ℝ) ≤ z.2 := hz.2.1
    have hz22 : z.2 ≤ 1 / 20000 := hz.2.2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hQ2h_sub : Q2h ⊆ QR := by
    intro z hz
    have h2hR : 2 * h ≤ 1 / 20000 := by linarith
    change (-(1 / 20000 : ℝ) ≤ z.1 ∧ z.1 ≤ 1 / 20000) ∧ (-(1 / 20000 : ℝ) ≤ z.2 ∧ z.2 ≤ 1 / 20000)
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hgS_meas : AEStronglyMeasurable gS (volume.restrict B8s) := by
    have hg2R_meas : AEStronglyMeasurable (fun y : ℝ × ℝ => g2 (rn2Equiv.symm y)) (volume.restrict B8) :=
      aestronglyMeasurable_g2_halfSpace.mono_measure (Measure.restrict_mono (fun y hy => hy.2.1) le_rfl)
    have htr_mp : MeasurePreserving (fun z : ℝ × ℝ => (z.1, z.2 + 1 / 2))
        (volume.restrict B8s) (volume.restrict B8) := by
      have h1 : MeasurePreserving (fun z : ℝ × ℝ => (z.1, z.2 + 1 / 2)) volume volume := by
        have h0 := measurePreserving_add_right volume ((0 : ℝ), (1 / 2 : ℝ))
        convert h0 using 1; ext z <;> simp
      have hpre : (fun z : ℝ × ℝ => (z.1, z.2 + 1 / 2)) ⁻¹' B8 = B8s := by
        ext z; simp only [mem_preimage, B8, B8s, mem_prod, mem_Icc, mem_Ioo]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
      rw [← hpre]
      exact h1.restrict_preimage hB8_meas
    exact hg2R_meas.comp_quasiMeasurePreserving htr_mp.quasiMeasurePreserving
  have hKh_int_B8s : IntegrableOn (K_h h) B8s volume :=
    (integrableOn_K_h h 8 hh (by norm_num)).mono_set
      (fun z hz => ⟨hz.1, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩)
  have hKgS_int : IntegrableOn (fun z => K_h h z * gS z) B8s volume := by
    refine hKh_int_B8s.norm.mono' (hKh_int_B8s.aestronglyMeasurable.mul hgS_meas)
      (Filter.Eventually.of_forall fun z => ?_)
    have hb := g2_bounds (rn2Equiv.symm (z.1, z.2 + 1 / 2))
    rw [norm_mul, Real.norm_eq_abs (gS z), abs_of_nonneg hb.1]
    exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [hb.2])
  have hsplit1 : ∫ z in B8s, K_h h z * gS z =
      (∫ z in QR, K_h h z * gS z) + (∫ z in Ext, K_h h z * gS z) := by
    have hunion : QR ∪ Ext = B8s := union_diff_cancel hQR_sub
    rw [← hunion, setIntegral_union disjoint_sdiff_self_right hExt_meas
      (hKgS_int.mono_set hQR_sub) (hKgS_int.mono_set diff_subset)]
  have hsplit2 : ∫ z in QR, K_h h z * gS z =
      (∫ z in Q2h, K_h h z * gS z) + (∫ z in Ah, K_h h z * gS z) := by
    have hunion : Q2h ∪ Ah = QR := union_diff_cancel hQ2h_sub
    rw [← hunion, setIntegral_union disjoint_sdiff_self_right hAh_meas
      (hKgS_int.mono_set (hQ2h_sub.trans hQR_sub)) (hKgS_int.mono_set (diff_subset.trans hQR_sub))]
  change _ ≤ deltaH I_refl h + ∫ z in B8s, K_h h z * gS z
  rw [hsplit1, hsplit2]
  have hExt_bound := term2_ext_bound h hh hhR
  have hQ2h_bound : |∫ z in Q2h, K_h h z * gS z| ≤
      ∫ w in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, |K_h 1 w| := by
    rw [← integral_K_h_inner_eq h hh, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((integrableOn_K_h h (2 * h) hh (by positivity)).norm) ?_
    filter_upwards with z
    have hb := g2_bounds (rn2Equiv.symm (z.1, z.2 + 1 / 2))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [hb.2])
  have hAh_lb : (1 / 72) * (Real.log (-Real.log (3 * h)) - Real.log (-Real.log (1 / 20000))) - 10 ^ 6 ≤
      ∫ z in Ah, K_h h z * gS z := term2_annulus_lower h hh hhR
  have h1 : -(100000 : ℝ) ≤ deltaH I_refl h := (abs_le.mp hrefl_bound).1
  have h2 : -(10 ^ 11 : ℝ) ≤ ∫ z in Ext, K_h h z * gS z := (abs_le.mp hExt_bound).1
  have h3 : -(∫ w in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, |K_h 1 w|) ≤ ∫ z in Q2h, K_h h z * gS z :=
    (abs_le.mp hQ2h_bound).1
  linarith

theorem main_disproof : ¬ (type_of% @OMA.S_mo_454561.main) := by
  intro hmain
  have hcd : ContDiffOn ℝ 2
      (fun x => approxU 2 phiCounter zetaCounter fCounter 2 x (1 / 2)) (halfSpace 2) :=
    hmain 2 le_rfl phiCounter zetaCounter fCounter
      measurable_phiCounter phiCounter_nonneg
      contDiff_zetaCounter hasCompactSupport_zetaCounter
      zetaCounter_bounds zetaCounter_eq_one zetaCounter_eq_zero
      continuous_fCounter monotone_fCounter (by rw [fCounter_zero])
      2 (1 / 2) (by norm_num)
  have hopen : IsOpen (halfSpace 2) := isOpen_lt continuous_const continuous_snd
  have hx0_mem : x0 ∈ halfSpace 2 := by simp [halfSpace, x0]
  have hcdAt : ContDiffAt ℝ 2
      (fun x => approxU 2 phiCounter zetaCounter fCounter 2 x (1 / 2)) x0 :=
    hcd.contDiffAt (hopen.mem_nhds hx0_mem)
  set F1 : ℝ → ℝ := fun s => approxU 2 phiCounter zetaCounter fCounter 2 (x0 + s • e1) (1 / 2)
  set F2 : ℝ → ℝ := fun s => approxU 2 phiCounter zetaCounter fCounter 2 (x0 + s • e2) (1 / 2)
  have hF1 : ContDiffAt ℝ 2 F1 0 := by
    have hline : ContDiffAt ℝ 2 (fun s : ℝ => x0 + s • e1) (0 : ℝ) :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    have h0 : x0 + (0 : ℝ) • e1 = x0 := by simp
    have hcdAt' : ContDiffAt ℝ 2
        (fun x => approxU 2 phiCounter zetaCounter fCounter 2 x (1 / 2)) (x0 + (0 : ℝ) • e1) := by
      rwa [h0]
    exact hcdAt'.comp (0 : ℝ) hline
  have hF2 : ContDiffAt ℝ 2 F2 0 := by
    have hline : ContDiffAt ℝ 2 (fun s : ℝ => x0 + s • e2) (0 : ℝ) :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    have h0 : x0 + (0 : ℝ) • e2 = x0 := by simp
    have hcdAt' : ContDiffAt ℝ 2
        (fun x => approxU 2 phiCounter zetaCounter fCounter 2 x (1 / 2)) (x0 + (0 : ℝ) • e2) := by
      rwa [h0]
    exact hcdAt'.comp (0 : ℝ) hline
  obtain ⟨M1, hM1, δ1, hδ1, hb1⟩ := second_symm_diff_bounded_of_contDiffAt hF1
  obtain ⟨M2, hM2, δ2, hδ2, hb2⟩ := second_symm_diff_bounded_of_contDiffAt hF2
  set C_in : ℝ := ∫ w in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, |K_h 1 w|
  set B : ℝ := M1 + M2 + 10000 + 200000 + 10 ^ 12 + C_in
  set T : ℝ := max 1 (72 * (B + 1) + Real.log (-Real.log (1 / 20000)))
  set h : ℝ := min (min (δ1 / 2) (δ2 / 2)) (min (1 / 60000) (Real.exp (-Real.exp T) / 3))
  have hh_pos : 0 < h := by
    refine lt_min (lt_min (by positivity) (by positivity)) (lt_min (by norm_num) (by positivity))
  have hh_d1 : h < δ1 := by
    have h1 : h ≤ min (δ1 / 2) (δ2 / 2) := min_le_left _ _
    have h2 : min (δ1 / 2) (δ2 / 2) ≤ δ1 / 2 := min_le_left _ _
    linarith
  have hh_d2 : h < δ2 := by
    have h1 : h ≤ min (δ1 / 2) (δ2 / 2) := min_le_left _ _
    have h2 : min (δ1 / 2) (δ2 / 2) ≤ δ2 / 2 := min_le_right _ _
    linarith
  have hh_R : h ≤ 1 / 60000 := by
    have h1 : h ≤ min (1 / 60000) (Real.exp (-Real.exp T) / 3) := min_le_right _ _
    have h2 : min (1 / 60000) (Real.exp (-Real.exp T) / 3) ≤ 1 / 60000 := min_le_left _ _
    linarith
  have hh_8 : h ≤ 1 / 8 := hh_R.trans (by norm_num)
  have hh_exp : 3 * h ≤ Real.exp (-Real.exp T) := by
    have h1 : h ≤ min (1 / 60000) (Real.exp (-Real.exp T) / 3) := min_le_right _ _
    have h2 : min (1 / 60000) (Real.exp (-Real.exp T) / 3) ≤ Real.exp (-Real.exp T) / 3 := min_le_right _ _
    linarith
  set u2 : Rn 2 → ℝ := fun x => approxU 2 phiCounter zetaCounter fCounter 2 x (1 / 2)
  have hu2_upper : |deltaH u2 h| ≤ M1 + M2 := by
    have h1 := hb1 h hh_pos hh_d1
    have h2 := hb2 h hh_pos hh_d2
    have heq : deltaH u2 h =
        (F1 h + F1 (-h) - 2 * F1 0) / h ^ 2 - (F2 h + F2 (-h) - 2 * F2 0) / h ^ 2 := by
      unfold deltaH
      have hf10 : F1 0 = u2 x0 := by simp [F1, u2]
      have hf20 : F2 0 = u2 x0 := by simp [F2, u2]
      have hf1m : F1 (-h) = u2 (x0 - h • e1) := by simp [F1, u2, sub_eq_add_neg]
      have hf2m : F2 (-h) = u2 (x0 - h • e2) := by simp [F2, u2, sub_eq_add_neg]
      rw [hf10, hf20, hf1m, hf2m]
      change (u2 (x0 + h • e1) + u2 (x0 - h • e1) - u2 (x0 + h • e2) - u2 (x0 - h • e2)) / h ^ 2 =
        (u2 (x0 + h • e1) + u2 (x0 - h • e1) - 2 * u2 x0) / h ^ 2 -
        (u2 (x0 + h • e2) + u2 (x0 - h • e2) - 2 * u2 x0) / h ^ 2
      ring
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hu2_val : ∀ x : Rn 2, u2 x =
      (∫ y' : Fin 1 → ℝ, OMA.S_mo_454561.poissonKernel 2 (x.1 - y') (x.2 + 1 / 2) * phiK phiCounter zetaCounter 2 y') +
      (∫ y in halfSpace 2, greenFun 2 x y * g2 y) +
      (∫ s in Ioo (0 : ℝ) (1 / 2), ∫ y in halfSpace 2,
        OMA.S_mo_454561.poissonKernel 2 (x.1 - y.1) (x.2 + y.2 + 1 / 2 - s) *
          fK fCounter zetaCounter 2 y (approxU 2 phiCounter zetaCounter fCounter 1 y s)) :=
    fun _ => rfl
  have hu2_split : deltaH u2 h =
      deltaH (fun x => ∫ y' : Fin 1 → ℝ,
        OMA.S_mo_454561.poissonKernel 2 (x.1 - y') (x.2 + 1 / 2) * phiK phiCounter zetaCounter 2 y') h +
      deltaH (fun x => ∫ y in halfSpace 2, greenFun 2 x y * g2 y) h +
      deltaH (fun x => ∫ s in Ioo (0 : ℝ) (1 / 2), ∫ y in halfSpace 2,
        OMA.S_mo_454561.poissonKernel 2 (x.1 - y.1) (x.2 + y.2 + 1 / 2 - s) *
          fK fCounter zetaCounter 2 y (approxU 2 phiCounter zetaCounter fCounter 1 y s)) h := by
    unfold deltaH
    rw [hu2_val, hu2_val, hu2_val, hu2_val]
    ring
  have ht1 := (abs_le.mp (term1_deltaH_bound h hh_pos hh_8)).1
  have ht3 := (abs_le.mp (term3_deltaH_bound h hh_pos hh_8)).1
  have ht2 := term2_deltaH_lower h hh_pos hh_R
  have hu2_ub : deltaH u2 h ≤ M1 + M2 := (abs_le.mp hu2_upper).2
  have hlog_ub : (1 / 72) * (Real.log (-Real.log (3 * h)) - Real.log (-Real.log (1 / 20000))) ≤ B := by
    change _ ≤ M1 + M2 + 10000 + 200000 + 10 ^ 12 + C_in
    linarith
  have hlog_lb : B + 1 ≤ (1 / 72) * (Real.log (-Real.log (3 * h)) - Real.log (-Real.log (1 / 20000))) := by
    have hlog1 : Real.log (3 * h) ≤ -Real.exp T := by
      calc Real.log (3 * h) ≤ Real.log (Real.exp (-Real.exp T)) :=
            Real.log_le_log (by positivity) hh_exp
        _ = -Real.exp T := Real.log_exp _
    have hlog2 : T ≤ Real.log (-Real.log (3 * h)) := by
      calc T = Real.log (Real.exp T) := (Real.log_exp T).symm
        _ ≤ Real.log (-Real.log (3 * h)) := Real.log_le_log (Real.exp_pos T) (by linarith)
    have hT_ge : 72 * (B + 1) + Real.log (-Real.log (1 / 20000)) ≤ T := le_max_right _ _
    linarith
  linarith

end OMA_mo_454561_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454561.main) :=
  OMA_mo_454561_Proof.main_disproof
