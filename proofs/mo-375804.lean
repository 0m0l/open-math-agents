import OMAStatements.S_mo_375804

open OMA.S_mo_375804
open Metric Topology Filter MeasureTheory InnerProductSpace Laplacian

noncomputable section

abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev b4 : OrthonormalBasis (Fin 4) ℝ E4 := EuclideanSpace.basisFun (Fin 4) ℝ

private def axisPt (t : ℝ) : E4 := t • b4 3

private lemma axisPt_apply (t : ℝ) (i : Fin 4) : axisPt t i = if i = 3 then t else 0 := by
  fin_cases i <;> simp [axisPt, b4, PiLp.smul_apply]

private lemma norm_sq_sub_axisPt (x : E4) (t : ℝ) :
    ‖x - axisPt t‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + (x 3 - t) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [axisPt_apply, Real.norm_eq_abs, sq_abs]

private lemma norm_axisPt (t : ℝ) : ‖axisPt t‖ = |t| := by
  rw [axisPt, norm_smul, Real.norm_eq_abs, b4.orthonormal.norm_eq_one, mul_one]

private def Sseg : Set E4 := { x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ 0 ≤ x 3 ∧ x 3 ≤ 1 / 2 }

private lemma Sseg_eq_image : Sseg = axisPt '' Set.Icc 0 (1 / 2) := by
  ext x; constructor
  · rintro ⟨h0, h1, h2, h3a, h3b⟩; refine ⟨x 3, ⟨h3a, h3b⟩, ?_⟩
    ext i; fin_cases i <;> simp [axisPt_apply, h0, h1, h2]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; simpa [Sseg, axisPt_apply, ht0] using ht1

private lemma isClosed_Sseg : IsClosed Sseg :=
  (Sseg_eq_image ▸ isCompact_Icc.image (continuous_id.smul continuous_const)).isClosed

private def innerCLM : E4 →L[ℝ] (E4 →L[ℝ] ℝ) where
  toLinearMap := { toFun := innerSL ℝ, map_add' := map_add (innerSL ℝ), map_smul' := fun r x => by ext v; simp }
  cont := (innerSL ℝ).continuous

private def kern (x : E4) (t : ℝ) : ℝ := t ^ (3 / 2 : ℝ) * (‖x - axisPt t‖ ^ 2)⁻¹
private def uPot (x : E4) : ℝ := ∫ t in (0 : ℝ)..(1 / 2 : ℝ), kern x t
private def gInv (y : E4) : ℝ := (‖y‖ ^ 2)⁻¹
private def gInv' (y : E4) : E4 →L[ℝ] ℝ := (-2 * (‖y‖ ^ 2)⁻¹ ^ 2) • innerSL ℝ y
private def gInv'' (y : E4) : E4 →L[ℝ] (E4 →L[ℝ] ℝ) :=
  ((8 * (‖y‖ ^ 2)⁻¹ ^ 3) • innerSL ℝ y).smulRight (innerSL ℝ y) + (-2 * (‖y‖ ^ 2)⁻¹ ^ 2) • innerCLM

private lemma continuousAt_gInv'' {y : E4} (hy : y ≠ 0) : ContinuousAt gInv'' y := by
  have h0 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  have h1 : ContinuousAt (fun x : E4 => (8 * (‖x‖ ^ 2)⁻¹ ^ 3) • innerSL ℝ x) y :=
    (((continuousAt_id.norm.pow 2).inv₀ h0).pow 3 |>.const_mul 8).smul (innerSL ℝ).continuous.continuousAt
  have hsm : ContinuousAt (fun x : E4 => ((8 * (‖x‖ ^ 2)⁻¹ ^ 3) • innerSL ℝ x).smulRight (innerSL ℝ x)) y :=
    (ContinuousLinearMap.smulRightL ℝ E4 (E4 →L[ℝ] ℝ)).continuous₂.continuousAt.comp
      (h1.prodMk (innerSL ℝ).continuous.continuousAt)
  exact hsm.add ((((continuousAt_id.norm.pow 2).inv₀ h0).pow 2 |>.const_mul (-2)).smul continuousAt_const)

private lemma hasFDerivAt_gInv {y : E4} (hy : y ≠ 0) : HasFDerivAt gInv (gInv' y) y := by
  have hns : HasFDerivAt (fun z : E4 => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y :=
    ((hasFDerivAt_id y).norm_sq).congr_fderiv (by ext v; simp [two_smul])
  exact ((hasDerivAt_inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))).comp_hasFDerivAt y hns).congr_fderiv
    (by ext v; simp [gInv', smul_eq_mul]; ring)

private lemma hasFDerivAt_gInv' {y : E4} (hy : y ≠ 0) : HasFDerivAt gInv' (gInv'' y) y := by
  have h0 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  have hns : HasFDerivAt (fun z : E4 => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y :=
    ((hasFDerivAt_id y).norm_sq).congr_fderiv (by ext v; simp [two_smul])
  have hinv2 := ((hasDerivAt_inv (pow_ne_zero 2 h0)).comp_hasFDerivAt y (hns.pow 2)).const_mul (-2)
  have hc : HasFDerivAt (fun z : E4 => -2 * (‖z‖ ^ 2)⁻¹ ^ 2) ((8 * (‖y‖ ^ 2)⁻¹ ^ 3) • innerSL ℝ y) y := by
    have heq : (fun z : E4 => -2 * (‖z‖ ^ 2)⁻¹ ^ 2) = fun z => (-2 : ℝ) * ((‖z‖ ^ 2) ^ 2)⁻¹ := by ext z; rw [inv_pow]
    rw [heq]
    exact hinv2.congr_fderiv (by ext v; simp [smul_eq_mul]; field_simp; ring)
  exact (hc.smul innerCLM.hasFDerivAt).congr_fderiv (by rw [add_comm]; rfl)

private lemma norm_gInv'_le {y : E4} {r : ℝ} (hr : 0 < r) (hy : r ≤ ‖y‖) : ‖gInv' y‖ ≤ 2 * r⁻¹ ^ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hr hy
  simp only [gInv', ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
  calc |(-2 * (‖y‖ ^ 2)⁻¹ ^ 2) * ⟪y, v⟫_ℝ| = (2 * (‖y‖ ^ 2)⁻¹ ^ 2) * |⟪y, v⟫_ℝ| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ (2 * (‖y‖ ^ 2)⁻¹ ^ 2) * (‖y‖ * ‖v‖) := by gcongr; exact abs_real_inner_le_norm y v
    _ = (2 * ‖y‖⁻¹ ^ 3) * ‖v‖ := by field_simp
    _ ≤ (2 * r⁻¹ ^ 3) * ‖v‖ := by gcongr

private lemma norm_gInv''_le {y : E4} {r : ℝ} (hr : 0 < r) (hy : r ≤ ‖y‖) :
    ‖gInv'' y‖ ≤ (8 + 2 * ‖innerCLM‖) * r⁻¹ ^ 4 := by
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hr hy
  have h1 : ‖((8 * (‖y‖ ^ 2)⁻¹ ^ 3) • innerSL ℝ y).smulRight (innerSL ℝ y)‖ ≤ 8 * r⁻¹ ^ 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs]
    calc |8 * (‖y‖ ^ 2)⁻¹ ^ 3 * ⟪y, v⟫_ℝ * ⟪y, w⟫_ℝ|
        = 8 * (‖y‖ ^ 2)⁻¹ ^ 3 * |⟪y, v⟫_ℝ| * |⟪y, w⟫_ℝ| := by
          simp [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8)]
      _ ≤ 8 * (‖y‖ ^ 2)⁻¹ ^ 3 * (‖y‖ * ‖v‖) * (‖y‖ * ‖w‖) := by gcongr <;> exact abs_real_inner_le_norm _ _
      _ = 8 * ‖y‖⁻¹ ^ 4 * ‖v‖ * ‖w‖ := by field_simp
      _ ≤ 8 * r⁻¹ ^ 4 * ‖v‖ * ‖w‖ := by gcongr
  have h2 : ‖(-2 * (‖y‖ ^ 2)⁻¹ ^ 2) • innerCLM‖ ≤ 2 * ‖innerCLM‖ * r⁻¹ ^ 4 := by
    have hsm : ‖(-2 * (‖y‖ ^ 2)⁻¹ ^ 2) • innerCLM‖ ≤ ‖-2 * (‖y‖ ^ 2)⁻¹ ^ 2‖ * ‖innerCLM‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
        simp only [ContinuousLinearMap.smul_apply, norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (innerCLM.le_opNorm v) (norm_nonneg _)
    calc ‖(-2 * (‖y‖ ^ 2)⁻¹ ^ 2) • innerCLM‖ ≤ ‖-2 * (‖y‖ ^ 2)⁻¹ ^ 2‖ * ‖innerCLM‖ := hsm
      _ = 2 * (‖y‖ ^ 4)⁻¹ * ‖innerCLM‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity), inv_pow, ← pow_mul]
      _ ≤ 2 * (r ^ 4)⁻¹ * ‖innerCLM‖ := by gcongr
      _ = 2 * ‖innerCLM‖ * r⁻¹ ^ 4 := by rw [inv_pow]; ring
  unfold gInv''
  calc ‖((8 * (‖y‖ ^ 2)⁻¹ ^ 3) • innerSL ℝ y).smulRight (innerSL ℝ y) + (-2 * (‖y‖ ^ 2)⁻¹ ^ 2) • innerCLM‖
      ≤ _ := ContinuousLinearMap.opNorm_add_le _ _
    _ ≤ 8 * r⁻¹ ^ 4 + 2 * ‖innerCLM‖ * r⁻¹ ^ 4 := add_le_add h1 h2
    _ = _ := by ring

private lemma sum_gInv''_zero {y : E4} (hy : y ≠ 0) : ∑ i : Fin 4, gInv'' y (b4 i) (b4 i) = 0 := by
  have h1 : ∑ i : Fin 4, ⟪y, b4 i⟫_ℝ * ⟪y, b4 i⟫_ℝ = ‖y‖ ^ 2 := by simpa [real_inner_comm, sq] using b4.sum_sq_inner_right y
  have h2 : ∑ i : Fin 4, ⟪b4 i, b4 i⟫_ℝ = 4 := by simp [real_inner_self_eq_norm_sq, b4.orthonormal.1]
  have h0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  simp only [gInv'', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, innerSL_apply_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1' : ∑ i : Fin 4, 8 * (‖y‖ ^ 2)⁻¹ ^ 3 * ⟪y, b4 i⟫_ℝ * ⟪y, b4 i⟫_ℝ =
      8 * (‖y‖ ^ 2)⁻¹ ^ 3 * ∑ i : Fin 4, ⟪y, b4 i⟫_ℝ * ⟪y, b4 i⟫_ℝ := by simp_rw [Finset.mul_sum, mul_assoc]
  rw [h1', h1, h2]; field_simp; ring

private lemma dist_Sseg_pos {x₀ : E4} (hx₀ : x₀ ∉ Sseg) :
    ∃ d > 0, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), d ≤ ‖x₀ - axisPt t‖ := by
  have hcont : Continuous (fun t => ‖x₀ - axisPt t‖) := (continuous_const.sub (continuous_id.smul continuous_const)).norm
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) hcont.continuousOn
  exact ⟨_, norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hx₀ (Sseg_eq_image ▸ ⟨t₀, ht₀, h.symm⟩)), fun t ht => hmin ht⟩

private lemma norm_smul_clm2 (a : ℝ) (L : E4 →L[ℝ] (E4 →L[ℝ] ℝ)) : ‖a • L‖ ≤ |a| * ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    simp only [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (L.le_opNorm v) (abs_nonneg a)

private lemma harmonicOnNhd_uPot : HarmonicOnNhd uPot Ssegᶜ := by
  intro x₀ hx₀
  obtain ⟨d, hd, hdist⟩ := dist_Sseg_pos hx₀
  have hne : ∀ x ∈ ball x₀ (d / 2), ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), d / 2 ≤ ‖x - axisPt t‖ := fun x hx t ht => by
    have htr := norm_sub_le_norm_sub_add_norm_sub x₀ x (axisPt t)
    rw [norm_sub_rev x₀ x] at htr; linarith [hdist t ht, mem_ball_iff_norm.mp hx]
  have hne0 : ∀ x ∈ ball x₀ (d / 2), ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), x - axisPt t ≠ 0 :=
    fun x hx t ht => norm_pos_iff.mp (lt_of_lt_of_le (half_pos hd) (hne x hx t ht))
  let F' (x : E4) (t : ℝ) : E4 →L[ℝ] ℝ := (t ^ (3 / 2 : ℝ)) • gInv' (x - axisPt t)
  let F'' (x : E4) (t : ℝ) : E4 →L[ℝ] (E4 →L[ℝ] ℝ) := (t ^ (3 / 2 : ℝ)) • gInv'' (x - axisPt t)
  have hax : Continuous axisPt := continuous_id.smul continuous_const
  have hkern_c : ∀ x ∈ ball x₀ (d / 2), ContinuousOn (kern x) (Set.Icc 0 (1 / 2)) := fun x hx t ht =>
    ((continuousAt_id.rpow_const (Or.inr (by norm_num))).mul (((continuousAt_const.sub hax.continuousAt).norm.pow 2).inv₀
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne0 x hx t ht))))).continuousWithinAt
  have hF'_c : ∀ x ∈ ball x₀ (d / 2), ContinuousOn (F' x) (Set.Icc 0 (1 / 2)) := fun x hx t ht => by
    have hs : ContinuousAt (fun s => x - axisPt s) t := continuousAt_const.sub hax.continuousAt
    exact ((continuousAt_id.rpow_const (Or.inr (by norm_num))).smul ((((hs.norm.pow 2).inv₀
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne0 x hx t ht)))).pow 2 |>.const_mul (-2)).smul
        ((innerSL ℝ).continuous.continuousAt.comp hs))).continuousWithinAt
  have hF''_c : ∀ x ∈ ball x₀ (d / 2), ContinuousOn (F'' x) (Set.Icc 0 (1 / 2)) := fun x hx t ht => by
    have hs : ContinuousAt (fun s => x - axisPt s) t := continuousAt_const.sub hax.continuousAt
    have hg : ContinuousAt (fun s => gInv'' (x - axisPt s)) t :=
      ContinuousAt.comp (f := fun s => x - axisPt s) (g := gInv'') (continuousAt_gInv'' (hne0 x hx t ht)) hs
    exact ((continuousAt_id.rpow_const (Or.inr (by norm_num))).smul hg).continuousWithinAt
  have hF_diff : ∀ x ∈ ball x₀ (d / 2), HasFDerivAt uPot (∫ t in (0 : ℝ)..(1 / 2), F' x t) x := fun x hx => by
    have hbm := isOpen_ball.mem_nhds hx
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun _ => 2 * (d / 2)⁻¹ ^ 3) hbm ?_
      ((hkern_c x hx).intervalIntegrable_of_Icc (by norm_num)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hbm] with y hy
      exact ((hkern_c y hy).mono (by rw [Set.uIoc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
    · exact ((hF'_c x hx).mono (by rw [Set.uIoc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards with t ht y hy
      rw [Set.uIoc_of_le (by norm_num)] at ht
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      calc t ^ (3 / 2 : ℝ) * ‖gInv' (y - axisPt t)‖ ≤ 1 * (2 * (d / 2)⁻¹ ^ 3) := by
            gcongr; exact Real.rpow_le_one ht.1.le (by linarith [ht.2]) (by norm_num)
            exact norm_gInv'_le (half_pos hd) (hne y hy t ⟨ht.1.le, ht.2⟩)
        _ = 2 * (d / 2)⁻¹ ^ 3 := one_mul _
    · filter_upwards with t ht y hy
      rw [Set.uIoc_of_le (by norm_num)] at ht
      exact (((hasFDerivAt_gInv (hne0 y hy t ⟨ht.1.le, ht.2⟩)).comp y
        ((hasFDerivAt_id y).sub_const _)).const_smul (t ^ (3 / 2 : ℝ))).congr_fderiv (by ext v; simp [F'])
  have hF'_diff : ∀ x ∈ ball x₀ (d / 2),
      HasFDerivAt (fderiv ℝ uPot) (∫ t in (0 : ℝ)..(1 / 2), F'' x t) x := fun x hx => by
    have hbm := isOpen_ball.mem_nhds hx
    refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun _ => (8 + 2 * ‖innerCLM‖) * (d / 2)⁻¹ ^ 4) hbm ?_
      ((hF'_c x hx).intervalIntegrable_of_Icc (by norm_num)) ?_ ?_ intervalIntegrable_const ?_).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hbm fun y hy => (hF_diff y hy).fderiv)
    · filter_upwards [hbm] with y hy
      exact ((hF'_c y hy).mono (by rw [Set.uIoc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
    · exact ((hF''_c x hx).mono (by rw [Set.uIoc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards with t ht y hy
      rw [Set.uIoc_of_le (by norm_num)] at ht
      calc ‖F'' y t‖ ≤ |t ^ (3 / 2 : ℝ)| * ‖gInv'' (y - axisPt t)‖ := norm_smul_clm2 _ _
        _ ≤ 1 * ((8 + 2 * ‖innerCLM‖) * (d / 2)⁻¹ ^ 4) := by
          rw [abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
          gcongr; exact Real.rpow_le_one ht.1.le (by linarith [ht.2]) (by norm_num)
          exact norm_gInv''_le (half_pos hd) (hne y hy t ⟨ht.1.le, ht.2⟩)
        _ = _ := one_mul _
    · filter_upwards with t ht y hy
      rw [Set.uIoc_of_le (by norm_num)] at ht
      exact (((hasFDerivAt_gInv' (hne0 y hy t ⟨ht.1.le, ht.2⟩)).comp y
        ((hasFDerivAt_id y).sub_const _)).const_smul (t ^ (3 / 2 : ℝ))).congr_fderiv (by ext v w; simp [F''])
  have hF''_contAt : ∀ z ∈ ball x₀ (d / 2), ContinuousAt (fun x => ∫ t in (0 : ℝ)..(1 / 2), F'' x t) z := fun z hz => by
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ => (8 + 2 * ‖innerCLM‖) * (d / 2)⁻¹ ^ 4) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact ((hF''_c y hy).mono (by rw [Set.uIoc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num)] at ht
      calc ‖F'' y t‖ ≤ |t ^ (3 / 2 : ℝ)| * ‖gInv'' (y - axisPt t)‖ := norm_smul_clm2 _ _
        _ ≤ 1 * ((8 + 2 * ‖innerCLM‖) * (d / 2)⁻¹ ^ 4) := by
          rw [abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
          gcongr; exact Real.rpow_le_one ht.1.le (by linarith [ht.2]) (by norm_num)
          exact norm_gInv''_le (half_pos hd) (hne y hy t ⟨ht.1.le, ht.2⟩)
        _ = _ := one_mul _
    · filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num)] at ht
      have hs : ContinuousAt (fun x => x - axisPt t) z := continuousAt_id.sub continuousAt_const
      exact (continuousAt_const (y := t ^ (3 / 2 : ℝ))).smul
        (ContinuousAt.comp (f := fun x => x - axisPt t) (g := gInv'')
          (continuousAt_gInv'' (hne0 z hz t ⟨ht.1.le, ht.2⟩)) hs)
  have hF'_cd1 : ContDiffAt ℝ 1 (fun x => ∫ t in (0 : ℝ)..(1 / 2), F' x t) x₀ :=
    (contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨_, ⟨ball x₀ (d / 2), ball_mem_nhds x₀ (half_pos hd), hF'_diff⟩,
        contDiffAt_zero.mpr ⟨ball x₀ (d / 2), ball_mem_nhds x₀ (half_pos hd),
          fun z hz => (hF''_contAt z hz).continuousWithinAt⟩⟩).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (ball_mem_nhds x₀ (half_pos hd)) fun y hy => (hF_diff y hy).fderiv.symm)
  refine ⟨contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_, ⟨ball x₀ (d / 2), ball_mem_nhds x₀ (half_pos hd), hF_diff⟩, hF'_cd1⟩, ?_⟩
  filter_upwards [ball_mem_nhds x₀ (half_pos hd)] with y hy
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b4]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, (hF'_diff y hy).fderiv]
  have hswap : ∀ i : Fin 4, (∫ t in (0 : ℝ)..(1 / 2), F'' y t) (b4 i) (b4 i) =
      ∫ t in (0 : ℝ)..(1 / 2), F'' y t (b4 i) (b4 i) := fun i => by
    let L₂ : (E4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (b4 i)
    let G' (x : E4) (t : ℝ) : E4 →L[ℝ] ℝ := L₂.comp (F'' x t)
    have hG'_c : ∀ z ∈ ball x₀ (d / 2), ContinuousOn (G' z) (Set.Icc 0 (1 / 2)) := fun z hz =>
      ((ContinuousLinearMap.compL ℝ E4 (E4 →L[ℝ] ℝ) ℝ) L₂).continuous.comp_continuousOn (hF''_c z hz)
    have hψ_eq : ∀ z ∈ ball x₀ (d / 2), fderiv ℝ uPot z (b4 i) = ∫ t in (0 : ℝ)..(1 / 2), F' z t (b4 i) := fun z hz => by
      rw [(hF_diff z hz).fderiv, ContinuousLinearMap.intervalIntegral_apply ((hF'_c z hz).intervalIntegrable_of_Icc (by norm_num))]
    have hψ1 : HasFDerivAt (fun z => fderiv ℝ uPot z (b4 i)) (L₂.comp (∫ t in (0 : ℝ)..(1 / 2), F'' y t)) y :=
      L₂.hasFDerivAt.comp y (hF'_diff y hy)
    have hbm := isOpen_ball.mem_nhds hy
    have hψ2 : HasFDerivAt (fun z => fderiv ℝ uPot z (b4 i)) (∫ t in (0 : ℝ)..(1 / 2), G' y t) y := by
      refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (bound := fun _ => ‖L₂‖ * ((8 + 2 * ‖innerCLM‖) * (d / 2)⁻¹ ^ 4)) hbm ?_
        ((L₂.continuous.comp_continuousOn (hF'_c y hy)).intervalIntegrable_of_Icc (by norm_num)) ?_ ?_
        intervalIntegrable_const ?_).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hbm hψ_eq)
      · filter_upwards [hbm] with z hz
        exact ((L₂.continuous.comp_continuousOn (hF'_c z hz)).mono
          (by rw [Set.uIoc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
      · exact ((hG'_c y hy).mono
          (by rw [Set.uIoc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards with t ht z hz
        rw [Set.uIoc_of_le (by norm_num)] at ht
        have hF''_bd : ‖F'' z t‖ ≤ (8 + 2 * ‖innerCLM‖) * (d / 2)⁻¹ ^ 4 := by
          calc ‖F'' z t‖ ≤ |t ^ (3 / 2 : ℝ)| * ‖gInv'' (z - axisPt t)‖ := norm_smul_clm2 _ _
            _ ≤ 1 * ((8 + 2 * ‖innerCLM‖) * (d / 2)⁻¹ ^ 4) := by
              rw [abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
              gcongr; exact Real.rpow_le_one ht.1.le (by linarith [ht.2]) (by norm_num)
              exact norm_gInv''_le (half_pos hd) (hne z hz t ⟨ht.1.le, ht.2⟩)
            _ = _ := one_mul _
        exact (ContinuousLinearMap.opNorm_comp_le L₂ (F'' z t)).trans
          (mul_le_mul_of_nonneg_left hF''_bd (norm_nonneg _))
      · filter_upwards with t ht z hz
        rw [Set.uIoc_of_le (by norm_num)] at ht
        exact L₂.hasFDerivAt.comp z ((((hasFDerivAt_gInv' (hne0 z hz t ⟨ht.1.le, ht.2⟩)).comp z
          ((hasFDerivAt_id z).sub_const _)).const_smul (t ^ (3 / 2 : ℝ))).congr_fderiv (by ext v w; simp [F'']))
    have heq := hψ1.unique hψ2
    have happ := congrArg (fun L : E4 →L[ℝ] ℝ => L (b4 i)) heq
    have hG'_int : IntervalIntegrable (G' y) volume 0 (1 / 2) := (hG'_c y hy).intervalIntegrable_of_Icc (by norm_num)
    rw [ContinuousLinearMap.intervalIntegral_apply hG'_int] at happ
    exact happ
  simp_rw [hswap]
  have h_int : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      IntervalIntegrable (fun t => F'' y t (b4 i) (b4 i)) volume 0 (1 / 2) := fun i _ =>
    (((ContinuousLinearMap.apply ℝ ℝ (b4 i)).continuous.comp
      (ContinuousLinearMap.apply ℝ (E4 →L[ℝ] ℝ) (b4 i)).continuous).comp_continuousOn
      (hF''_c y hy)).intervalIntegrable_of_Icc (by norm_num)
  rw [← intervalIntegral.integral_finsetSum h_int]
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_, intervalIntegral.integral_zero]
  · rfl
  · rw [Set.uIcc_of_le (by norm_num)] at ht
    simp only [F'', Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [sum_gInv''_zero (hne0 y hy t ht), mul_zero]

private lemma harmonicOnNhd_gInv : HarmonicOnNhd gInv ({(0 : E4)}ᶜ) := by
  intro x₀ hx₀
  have hcd1 : ContDiffAt ℝ 1 gInv' x₀ := contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨gInv'', ⟨{(0 : E4)}ᶜ, isOpen_ne.mem_nhds hx₀, fun _ h => hasFDerivAt_gInv' h⟩,
      contDiffAt_zero.mpr ⟨{(0 : E4)}ᶜ, isOpen_ne.mem_nhds hx₀, fun y hy => (continuousAt_gInv'' hy).continuousWithinAt⟩⟩
  refine ⟨contDiffAt_succ_iff_hasFDerivAt.mpr ⟨gInv', ⟨{(0 : E4)}ᶜ, isOpen_ne.mem_nhds hx₀, fun _ h => hasFDerivAt_gInv h⟩, hcd1⟩, ?_⟩
  filter_upwards [isOpen_ne.mem_nhds hx₀] with y hy
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b4]
  have hf : fderiv ℝ gInv =ᶠ[𝓝 y] gInv' :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hy) fun z hz => (hasFDerivAt_gInv hz).fderiv
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hf.fderiv_eq, (hasFDerivAt_gInv' hy).fderiv]
  exact sum_gInv''_zero hy

private lemma uPot_neg_axis_le {s : ℝ} (hs : 0 < s) : uPot (axisPt (-s)) ≤ 2 := by
  have hint1 : IntervalIntegrable (kern (axisPt (-s))) volume 0 (1 / 2) :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) fun t ht => by
      have hpos : 0 < ‖axisPt (-s) - axisPt t‖ ^ 2 := by
        rw [norm_sq_sub_axisPt]; simp [axisPt_apply]; nlinarith [ht.1, hs]
      exact ((continuousAt_id.rpow_const (Or.inr (by norm_num))).mul
        (((continuousAt_const.sub (continuous_id.smul continuous_const).continuousAt).norm.pow 2).inv₀ hpos.ne')).continuousWithinAt
  have hae : kern (axisPt (-s)) ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) (1 / 2))] fun t : ℝ => t ^ (-(1 / 2 : ℝ)) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    change ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) (1 / 2)), kern (axisPt (-s)) t ≤ t ^ (-(1 / 2 : ℝ))
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun t ht => ?_
    have hsq : t ^ 2 ≤ ‖axisPt (-s) - axisPt t‖ ^ 2 := by
      rw [norm_sq_sub_axisPt]; simp [axisPt_apply]; nlinarith [ht.1, hs]
    calc kern (axisPt (-s)) t ≤ t ^ (3 / 2 : ℝ) * (t ^ 2)⁻¹ := by
          unfold kern; gcongr
          · exact Real.rpow_nonneg ht.1.le _
          · exact pow_pos ht.1 2
      _ = t ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_neg ht.1.le, ← Real.rpow_add ht.1]; norm_num
  have hmono := intervalIntegral.integral_mono_ae_restrict (by norm_num : (0 : ℝ) ≤ 1 / 2) hint1
    (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)) hae
  have hrpow : ∫ t in (0 : ℝ)..(1 / 2), t ^ (-(1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := by
    rw [integral_rpow (Or.inl (by norm_num))]; norm_num
  have hbd : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  unfold uPot; linarith [hmono, hrpow]

private lemma uPot_nonneg (x : E4) : 0 ≤ uPot x :=
  intervalIntegral.integral_nonneg (by norm_num) fun t ht => mul_nonneg (Real.rpow_nonneg ht.1 _) (inv_nonneg.mpr (sq_nonneg _))

private lemma uPot_ge_on_subinterval {x : E4} {a b M : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) (hx : x ∉ Sseg)
    (hlow : ∀ t ∈ Set.Icc a b, M ≤ kern x t) : (b - a) * M ≤ uPot x := by
  obtain ⟨d, hd, hdist⟩ := dist_Sseg_pos hx
  have hint : IntervalIntegrable (kern x) volume 0 (1 / 2) :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) fun t ht =>
      ((continuousAt_id.rpow_const (Or.inr (by norm_num))).mul
        (((continuousAt_const.sub (continuous_id.smul continuous_const).continuousAt).norm.pow 2).inv₀
          (pow_ne_zero 2 (lt_of_lt_of_le hd (hdist t ht)).ne'))).continuousWithinAt
  have h1 : (b - a) * M ≤ ∫ t in a..b, kern x t := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (hint.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ha hb)) hlow
  have ha0 : 0 ≤ ∫ t in (0 : ℝ)..a, kern x t := intervalIntegral.integral_nonneg ha fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.1 _) (inv_nonneg.mpr (sq_nonneg _))
  have hb0 : 0 ≤ ∫ t in b..(1 / 2), kern x t := intervalIntegral.integral_nonneg hb fun t ht =>
    mul_nonneg (Real.rpow_nonneg (le_trans ha (le_trans hab ht.1)) _) (inv_nonneg.mpr (sq_nonneg _))
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by rw [Set.uIcc_of_le ha, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (le_trans hab hb)))
    (hint.mono_set (by rw [Set.uIcc_of_le (le_trans hab hb), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ha le_rfl))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ha hb))
    (hint.mono_set (by rw [Set.uIcc_of_le hb, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc (le_trans ha hab) le_rfl))
  unfold uPot; linarith [hsp1, hsp2]

private lemma uPot_gt_near_Sseg {z : E4} (hz : z ∈ Sseg) (hz0 : z ≠ 0) (M : ℝ) :
    ∃ δ > 0, ∀ x ∈ ball z δ ∩ Ssegᶜ, M < uPot x := by
  have hz3_pos : 0 < z 3 := by
    by_contra hle; apply hz0; ext i; fin_cases i <;> simp [hz.1, hz.2.1, hz.2.2.1]; linarith [hz.2.2.2.1]
  have hz_eq : z = axisPt (z 3) := by ext i; fin_cases i <;> simp [axisPt_apply, hz.1, hz.2.1, hz.2.2.1]
  set q := (z 3 / 2) ^ (3 / 2 : ℝ); have hq : 0 < q := Real.rpow_pos_of_pos (half_pos hz3_pos) _
  set δ := min (1 / 8) (min (z 3 / 2) (q / (4 * (max M 1 + 1)))); have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ2 : δ ≤ z 3 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ3 : δ ≤ q / (4 * (max M 1 + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨δ, hδ, fun x ⟨hx, hxS⟩ => ?_⟩
  let a : ℝ := if z 3 ≤ 1 / 4 then z 3 else z 3 - δ
  let b : ℝ := if z 3 ≤ 1 / 4 then z 3 + δ else z 3
  have ha : 0 ≤ a := by dsimp [a]; split_ifs <;> linarith
  have hb : b ≤ 1 / 2 := by dsimp [b]; split_ifs <;> linarith [hz.2.2.2.2]
  have hsub := uPot_ge_on_subinterval ha (by dsimp [a, b]; split_ifs <;> linarith) hb hxS (M := q / (4 * δ ^ 2)) fun t ht => by
    have hzt : |z 3 - t| ≤ δ := by dsimp [a, b] at ht; split_ifs at ht <;> rw [abs_le] <;> constructor <;> linarith [ht.1, ht.2]
    have hnt : ‖x - axisPt t‖ ≤ 2 * δ := calc
      ‖x - axisPt t‖ ≤ ‖x - z‖ + ‖z - axisPt t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖x - z‖ + ‖axisPt (z 3 - t)‖ := by
        congr 2; ext i; fin_cases i <;> simp [axisPt_apply, hz.1, hz.2.1, hz.2.2.1]
      _ ≤ δ + |z 3 - t| := by rw [norm_axisPt]; gcongr; exact (mem_ball_iff_norm.mp hx).le
      _ ≤ 2 * δ := by linarith
    have hn0 : 0 < ‖x - axisPt t‖ ^ 2 := by
      obtain ⟨d, hd, hdd⟩ := dist_Sseg_pos hxS
      exact pow_pos (lt_of_lt_of_le hd (hdd t ⟨le_trans ha ht.1, le_trans ht.2 hb⟩)) 2
    have hsq : ‖x - axisPt t‖ ^ 2 ≤ 4 * δ ^ 2 := by nlinarith [norm_nonneg (x - axisPt t)]
    have ht_ge : z 3 / 2 ≤ t := by
      dsimp [a] at ht; split_ifs at ht <;> linarith [ht.1]
    calc q / (4 * δ ^ 2) ≤ t ^ (3 / 2 : ℝ) * (4 * δ ^ 2)⁻¹ := by
          rw [div_eq_mul_inv]; gcongr; exact Real.rpow_le_rpow (by positivity) ht_ge (by norm_num)
      _ ≤ kern x t := by unfold kern; gcongr; exact Real.rpow_nonneg (by linarith) _
  rw [show b - a = δ by dsimp [a, b]; split_ifs <;> ring, show δ * (q / (4 * δ ^ 2)) = q / (4 * δ) by field_simp] at hsub
  have hlt : max M 1 + 1 ≤ q / (4 * δ) :=
    (le_div_iff₀ (by positivity)).mpr (by rw [le_div_iff₀ (by positivity)] at hδ3; linarith)
  linarith [le_max_left M 1]

private lemma uPot_gt_ten_on_cusp {x : E4} (hxB : x ∈ ball (0 : E4) (1 / 10000))
    (hxS : x ∉ Sseg) (hx3 : 0 < x 3) (hxc : Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ x 3 ^ 2) : 10 < uPot x := by
  have hx3_lt : x 3 < 1 / 10000 := by
    have h1 : x 3 ^ 2 ≤ ‖x‖ ^ 2 := by
      have := norm_sq_sub_axisPt x 0; rw [show axisPt 0 = 0 by simp [axisPt], sub_zero] at this
      rw [this]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    linarith [le_abs_self (x 3), abs_le_of_sq_le_sq' h1 (norm_nonneg _), mem_ball_zero_iff.mp hxB]
  set t₀ := x 3
  have hsub := uPot_ge_on_subinterval (by nlinarith : 0 ≤ t₀ - t₀ ^ 2)
    (by nlinarith : t₀ - t₀ ^ 2 ≤ t₀ + t₀ ^ 2) (by nlinarith : t₀ + t₀ ^ 2 ≤ 1 / 2) hxS
    (M := (t₀ / 2) ^ (3 / 2 : ℝ) / (2 * t₀ ^ 4)) fun t ht => by
    have hsq_p : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ t₀ ^ 4 := by
      calc x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = (Real.sqrt _) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (t₀ ^ 2) ^ 2 := by gcongr
        _ = t₀ ^ 4 := by ring
    have hsq : ‖x - axisPt t‖ ^ 2 ≤ 2 * t₀ ^ 4 := by
      rw [norm_sq_sub_axisPt]
      have : (x 3 - t) ^ 2 ≤ t₀ ^ 4 := by nlinarith [ht.1, ht.2, sq_nonneg (t₀ ^ 2 - (x 3 - t)), sq_nonneg (t₀ ^ 2 + (x 3 - t))]
      linarith
    have hn0 : 0 < ‖x - axisPt t‖ ^ 2 := by
      obtain ⟨d, hd, hdd⟩ := dist_Sseg_pos hxS
      exact pow_pos (lt_of_lt_of_le hd (hdd t ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)) 2
    have ht_ge : t₀ / 2 ≤ t := by nlinarith [ht.1]
    calc (t₀ / 2) ^ (3 / 2 : ℝ) / (2 * t₀ ^ 4) ≤ t ^ (3 / 2 : ℝ) * (2 * t₀ ^ 4)⁻¹ := by
          rw [div_eq_mul_inv]; gcongr
      _ ≤ kern x t := by unfold kern; gcongr; exact Real.rpow_nonneg (by linarith) _
  have hmul : (t₀ + t₀ ^ 2 - (t₀ - t₀ ^ 2)) * ((t₀ / 2) ^ (3 / 2 : ℝ) / (2 * t₀ ^ 4)) =
      (1 / 2 : ℝ) ^ (3 / 2 : ℝ) * t₀ ^ (-(1 / 2 : ℝ)) := by
    have hpow : t₀ ^ (3 / 2 : ℝ) = t₀ ^ 2 * t₀ ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast t₀ 2, ← Real.rpow_add hx3]; norm_num
    rw [div_eq_mul_inv, div_eq_mul_one_div t₀ 2, Real.mul_rpow hx3.le (by norm_num : (0 : ℝ) ≤ 1 / 2), hpow]
    field_simp; ring
  rw [hmul] at hsub
  have h12 : (1 / 4 : ℝ) < (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
    have : ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 1 / 8 := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (3 / 2 : ℝ)]
  have ht_inv : 100 ≤ t₀ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hx3.le (1 / 2), le_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos hx3 _)]
    have hsq : (t₀ ^ (1 / 2 : ℝ)) ^ (2 : ℕ) < (1 / 100 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx3.le]; norm_num; linarith
    nlinarith [Real.rpow_pos_of_pos hx3 (1 / 2 : ℝ)]
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375804.main) := by
  intro hmain
  let Ω : Set E4 := { x | ‖x‖ < 1 / 4 ∧ x ∉ Sseg ∧ uPot x < 10 }
  have hu_cont : ContinuousOn uPot Ssegᶜ := harmonicOnNhd_uPot.continuousOn
  have hΩ_open : IsOpen Ω := by
    have h1 := (hu_cont.mono (Set.inter_subset_right : ball (0 : E4) (1 / 4) ∩ Ssegᶜ ⊆ Ssegᶜ)).isOpen_inter_preimage
      (isOpen_ball.inter isClosed_Sseg.isOpen_compl) (isOpen_Iio : IsOpen (Set.Iio (10 : ℝ)))
    convert h1 using 1; ext x; simp [Ω, mem_ball_zero_iff, and_assoc]
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_ball.subset fun x hx => mem_ball_zero_iff.mpr hx.1
  have h0_mem_S : (0 : E4) ∈ Sseg := by simp [Sseg]
  have h0_fr : (0 : E4) ∈ frontier Ω := by
    refine ⟨mem_closure_iff_nhds.mpr fun U hU => ?_, fun h => (interior_subset h).2.1 h0_mem_S⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU; set s := min (δ / 2) (1 / 8); have hs : 0 < s := by positivity
    refine ⟨axisPt (-s), hsub (mem_ball_zero_iff.mpr (by rw [norm_axisPt, abs_neg, abs_of_pos hs]; linarith [min_le_left (δ / 2) (1 / 8 : ℝ)])),
      by rw [norm_axisPt, abs_neg, abs_of_pos hs]; linarith [min_le_right (δ / 2) (1 / 8 : ℝ)],
      fun h => by linarith [h.2.2.2.1, show axisPt (-s) 3 = -s by simp [axisPt_apply]], by linarith [uPot_neg_axis_le hs]⟩
  have hcusp : ∀ x ∈ Ω ∩ ball 0 (1 / 10000), x ⟨4 - 1, by omega⟩ <
      1 * (Real.sqrt (∑ i : Fin (4 - 1), (x (Fin.castLE (Nat.sub_le 4 1) i)) ^ 2)) ^ (1 / (2 : ℝ)) := by
    intro x ⟨hxΩ, hxB⟩
    have hsum : ∑ i : Fin 3, (x (Fin.castLE (Nat.sub_le 4 1) i)) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [Fin.sum_univ_three]; rfl
    change x 3 < _; rw [one_mul, hsum]
    by_cases hx3 : x 3 < 0
    · exact lt_of_lt_of_le hx3 (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    · push Not at hx3; rcases eq_or_lt_of_le hx3 with h0 | hpos
      · rw [← h0]; refine Real.rpow_pos_of_pos (Real.sqrt_pos.mpr ?_) _
        by_contra hle
        have h1 : x 3 ^ 2 ≤ ‖x‖ ^ 2 := by
          have := norm_sq_sub_axisPt x 0; rw [show axisPt 0 = 0 by simp [axisPt], sub_zero] at this
          rw [this]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
        have hlt : x 3 < 1 / 2 := by linarith [hxΩ.1, abs_le_of_sq_le_sq' h1 (norm_nonneg _), le_abs_self (x 3)]
        exact hxΩ.2.1 ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)],
          by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)],
          by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)], hx3, hlt.le⟩
      · by_contra hle; push Not at hle
        have hle2 : Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ x 3 ^ 2 := by
          have := Real.rpow_le_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hle (by norm_num : (0 : ℝ) ≤ 2)
          rw [← Real.rpow_mul (Real.sqrt_nonneg _), one_div_mul_cancel (by norm_num), Real.rpow_one, Real.rpow_two] at this
          exact this
        linarith [uPot_gt_ten_on_cusp hxB hxΩ.2.1 hpos hle2, hxΩ.2.2]
  obtain ⟨w, ρ, hρ, ⟨hw_lsc, hw_cmp⟩, hw_pos, hw_lim⟩ :=
    hmain 4 (by omega) Ω hΩ_open hΩ_bdd h0_fr ⟨1, 2, 1 / 10000, by norm_num, by norm_num, by norm_num, hcusp⟩
  set δ₀ := min ρ (1 / 8); have hδ₀ : 0 < δ₀ := by positivity
  let z₀ := axisPt (δ₀ / 2)
  have hz₀_S : z₀ ∈ Sseg := ⟨by simp [z₀, axisPt_apply], by simp [z₀, axisPt_apply], by simp [z₀, axisPt_apply],
    by simp [z₀, axisPt_apply]; positivity, by simp [z₀, axisPt_apply]; linarith [min_le_right ρ (1 / 8 : ℝ)]⟩
  have hz₀_ne : z₀ ≠ 0 := fun h => by have := congrArg (fun v : E4 => v 3) h; simp [z₀, axisPt_apply] at this; linarith
  obtain ⟨η₀, hη₀, hη₀_gt⟩ := uPot_gt_near_Sseg hz₀_S hz₀_ne 5
  set η_cut := min η₀ (δ₀ / 2); have hη_cut : 0 < η_cut := by positivity
  have hη_cut_gt : ∀ x ∈ ball z₀ η_cut ∩ Ssegᶜ, 5 < uPot x := fun x hx =>
    hη₀_gt x ⟨Metric.ball_subset_ball (min_le_left _ _) hx.1, hx.2⟩
  let K : Set E4 := (sphere 0 (δ₀ / 2) \ ball z₀ η_cut) ∩ { x | uPot x ≤ 5 }
  have hK_sub_Sc : sphere (0 : E4) (δ₀ / 2) \ ball z₀ η_cut ⊆ Ssegᶜ := fun x ⟨hxsp, hxb⟩ hxS => by
    apply hxb; rw [mem_ball_iff_norm, sub_eq_zero.mpr ?_, norm_zero]; · exact hη_cut
    have hsq := norm_sq_sub_axisPt x 0
    rw [show axisPt 0 = 0 by simp [axisPt], sub_zero] at hsq
    simp only [sub_zero, hxS.1, hxS.2.1, hxS.2.2.1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add] at hsq
    have hx3 : x 3 = δ₀ / 2 := by
      have habs : |x 3| = δ₀ / 2 := by rw [← Real.sqrt_sq_eq_abs, ← hsq, Real.sqrt_sq (norm_nonneg _), mem_sphere_zero_iff_norm.mp hxsp]
      rwa [abs_of_nonneg hxS.2.2.2.1] at habs
    ext i; fin_cases i <;> simp [z₀, axisPt_apply, hxS.1, hxS.2.1, hxS.2.2.1, hx3]
  have hK_comp : IsCompact K := by
    have h1 : IsCompact (sphere (0 : E4) (δ₀ / 2) \ ball z₀ η_cut) := (isCompact_sphere 0 _).diff isOpen_ball
    refine h1.of_isClosed_subset ?_ Set.inter_subset_left
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro y hy
    by_cases hy1 : y ∈ sphere (0 : E4) (δ₀ / 2) \ ball z₀ η_cut
    · have hgt : 5 < uPot y := by by_contra hle; push Not at hle; exact hy ⟨hy1, hle⟩
      filter_upwards [(hu_cont.continuousAt (isClosed_Sseg.isOpen_compl.mem_nhds (hK_sub_Sc hy1))).eventually (isOpen_Ioi.mem_nhds hgt)]
        with x hx hmem; linarith [hx, show uPot x ≤ 5 from hmem.2]
    · filter_upwards [h1.isClosed.isOpen_compl.mem_nhds hy1] with x hx hmem; exact hx hmem.1
  have hK_ne : K.Nonempty := by
    refine ⟨axisPt (-(δ₀ / 2)), ⟨mem_sphere_zero_iff_norm.mpr (by rw [norm_axisPt, abs_neg, abs_of_pos (half_pos hδ₀)]),
      fun hb => ?_⟩, show uPot (axisPt (-(δ₀ / 2))) ≤ 5 by linarith [uPot_neg_axis_le (half_pos hδ₀)]⟩
    have : axisPt (-(δ₀ / 2)) - z₀ = axisPt (-δ₀) := by ext i; fin_cases i <;> simp [z₀, axisPt_apply]; ring
    rw [mem_ball_iff_norm, this, norm_axisPt, abs_neg, abs_of_pos hδ₀] at hb
    linarith [min_le_right η₀ (δ₀ / 2)]
  have hK_sub_Ω : K ⊆ Ω ∩ ball 0 ρ := fun x hx =>
    ⟨⟨by linarith [mem_sphere_zero_iff_norm.mp hx.1.1, min_le_right ρ (1 / 8 : ℝ)], hK_sub_Sc hx.1,
        by linarith [show uPot x ≤ 5 from hx.2]⟩,
      mem_ball_zero_iff.mpr (by linarith [mem_sphere_zero_iff_norm.mp hx.1.1, min_le_left ρ (1 / 8 : ℝ)])⟩
  obtain ⟨x_min, hx_min, hw_min⟩ := LowerSemicontinuousOn.exists_isMinOn hK_ne hK_comp (hw_lsc.mono hK_sub_Ω)
  set c := w x_min; have hc : 0 < c := hw_pos x_min (hK_sub_Ω hx_min)
  let h (x : E4) : ℝ := (c / 5) * (5 - uPot x)
  let W : Set E4 := Ω ∩ ball 0 (δ₀ / 2)
  have hW_open : IsOpen W := hΩ_open.inter isOpen_ball
  have hW_sub : W ⊆ Ω ∩ ball 0 ρ := fun x hx =>
    ⟨hx.1, mem_ball_zero_iff.mpr (lt_of_lt_of_le (mem_ball_zero_iff.mp hx.2) (by linarith [min_le_left ρ (1 / 8 : ℝ)]))⟩
  have hlsc_at : ∀ y ∈ Ω ∩ ball 0 ρ, LowerSemicontinuousAt w y := fun y hy b hb => by
    have h1 := hw_lsc y hy b hb
    rwa [nhdsWithin_eq_nhds.mpr ((hΩ_open.inter isOpen_ball).mem_nhds hy)] at h1
  have hcmp : ∀ x ∈ W, h x ≤ w x := fun x₀ hx₀ => le_of_forall_pos_le_add fun ε' hε' => by
    set ε := ε' * ‖x₀‖ ^ 2 / 2; have hx₀_ne : x₀ ≠ 0 := fun h0 => (h0 ▸ hx₀.1).2.1 h0_mem_S; have hε : 0 < ε := by positivity
    set η := ε' / 2; have hη : 0 < η := half_pos hε'
    let K' : Set E4 := { x ∈ W | w x + ε * gInv x - h x ≤ -η }
    have hK'_closed : IsClosed K' := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro y hy
      by_cases hyW : y ∈ W
      · have hy_gt : -η < w y + (ε * gInv y - h y) := by by_contra hle; push Not at hle; exact hy ⟨hyW, by linarith⟩
        have hy_ne : y ≠ 0 := fun h0 => (h0 ▸ hyW.1).2.1 h0_mem_S
        have hcont : ContinuousAt (fun x => ε * gInv x - h x) y :=
          (continuousAt_const.mul ((continuousAt_id.norm.pow 2).inv₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy_ne)))).sub
            (continuousAt_const.mul (continuousAt_const.sub (hu_cont.continuousAt (isClosed_Sseg.isOpen_compl.mem_nhds hyW.1.2.1))))
        filter_upwards [((hlsc_at y (hW_sub hyW)).add hcont.lowerSemicontinuousAt) (-η) hy_gt] with x hx hmem
        linarith [show w x + ε * gInv x - h x ≤ -η from hmem.2]
      · by_cases hyCl : y ∈ closure W
        · have hy_bd : ‖y‖ ≤ δ₀ / 2 := mem_closedBall_zero_iff.mp
            ((closure_minimal (Set.inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall) hyCl)
          by_cases hy0 : y = 0
          · subst hy0
            refine Filter.eventually_of_mem (ball_mem_nhds 0 (Real.sqrt_pos.mpr (show 0 < ε / (c + 1) by positivity))) fun x hxB hmem => ?_
            have hx_ne : x ≠ 0 := fun h0 => (h0 ▸ hmem.1.1).2.1 h0_mem_S
            have hlt : ‖x‖ ^ 2 < ε / (c + 1) := by have := Real.sq_sqrt (show (0 : ℝ) ≤ ε / (c + 1) by positivity); nlinarith [mem_ball_zero_iff.mp hxB, norm_nonneg x]
            have hg : c < ε * gInv x := by rw [gInv, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hx_ne) 2)]; nlinarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < c + 1)).mp hlt]
            have hh : h x ≤ c := by dsimp [h]; nlinarith [uPot_nonneg x]
            linarith [hw_pos x (hW_sub hmem.1), show w x + ε * gInv x - h x ≤ -η from hmem.2]
          · by_cases hyS : y ∈ Sseg
            · obtain ⟨δ₁, hδ₁, hgt⟩ := uPot_gt_near_Sseg hyS hy0 10
              filter_upwards [ball_mem_nhds y hδ₁] with x hxB hmem; linarith [hgt x ⟨hxB, hmem.1.1.2.1⟩, hmem.1.1.2.2]
            · have hy_cont : ContinuousAt h y := continuousAt_const.mul (continuousAt_const.sub (hu_cont.continuousAt (isClosed_Sseg.isOpen_compl.mem_nhds hyS)))
              by_cases hyΩ : y ∈ Ω
              · have hy_sp : ‖y‖ = δ₀ / 2 := by have hnb : y ∉ ball (0 : E4) (δ₀ / 2) := fun hb => hyW ⟨hyΩ, hb⟩; linarith [mem_ball_zero_iff.not.mp hnb]
                by_cases hyu : uPot y ≤ 5
                · have hyK : y ∈ K := ⟨⟨mem_sphere_zero_iff_norm.mpr hy_sp, fun hb => by linarith [hη_cut_gt y ⟨hb, hyS⟩]⟩, hyu⟩
                  have hcont : ContinuousAt (fun x => ε * gInv x - h x) y :=
                    (continuousAt_const.mul ((continuousAt_id.norm.pow 2).inv₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy0)))).sub hy_cont
                  have hyρ : y ∈ Ω ∩ ball 0 ρ := ⟨hyΩ, mem_ball_zero_iff.mpr (by linarith [min_le_left ρ (1 / 8 : ℝ)])⟩
                  have hlsc := (hlsc_at y hyρ).add hcont.lowerSemicontinuousAt
                  have : 0 < w y + (ε * gInv y - h y) := by
                    have : h y ≤ c := by dsimp [h]; nlinarith [uPot_nonneg y]
                    have : 0 < ε * gInv y := mul_pos hε (inv_pos.mpr (pow_pos (norm_pos_iff.mpr hy0) 2))
                    linarith [show c ≤ w y from hw_min hyK]
                  filter_upwards [hlsc (-η) (by linarith)] with x hx hmem; linarith [show w x + ε * gInv x - h x ≤ -η from hmem.2]
                · push Not at hyu
                  have hhy : h y < 0 := by dsimp [h]; nlinarith
                  filter_upwards [hy_cont.eventually (isOpen_Iio.mem_nhds hhy)] with x hx hmem
                  linarith [hx, hw_pos x (hW_sub hmem.1), show 0 ≤ ε * gInv x by unfold gInv; positivity,
                    show w x + ε * gInv x - h x ≤ -η from hmem.2]
              · have hy_u : 10 ≤ uPot y := by by_contra hlt; push Not at hlt; exact hyΩ ⟨by linarith [min_le_right ρ (1 / 8 : ℝ)], hyS, hlt⟩
                have hhy : h y < 0 := by dsimp [h]; nlinarith
                filter_upwards [hy_cont.eventually (isOpen_Iio.mem_nhds hhy)] with x hx hmem
                linarith [hx, hw_pos x (hW_sub hmem.1), show 0 ≤ ε * gInv x by unfold gInv; positivity,
                  show w x + ε * gInv x - h x ≤ -η from hmem.2]
        · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hyCl] with x hx hmem; exact hx (subset_closure hmem.1)
    have hex : ∀ x ∈ K', ∃ r > 0, closedBall x r ⊆ W := fun x hx => by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW_open x hx.1; exact ⟨r / 2, half_pos hr, closedBall_subset_ball (by linarith) |>.trans hsub⟩
    choose! rad hrad_pos hrad_sub using hex
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := ((isCompact_closedBall (0 : E4) (δ₀ / 2)).of_isClosed_subset hK'_closed
      fun x hx => ball_subset_closedBall hx.1.2).elim_finite_subcover_image
      (fun _ _ => isOpen_ball) fun x hx => Set.mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (hrad_pos x hx)⟩
    let V : Set E4 := ⋃ x ∈ t, ball x (rad x)
    have hV_open : IsOpen V := isOpen_biUnion fun _ _ => isOpen_ball
    have hV_cl : closure V ⊆ W := by rw [ht_fin.closure_biUnion]; exact Set.iUnion₂_subset fun x hx => closure_ball_subset_closedBall.trans (hrad_sub x (ht_sub hx))
    let φ (x : E4) : ℝ := h x - ε * gInv x - η
    have hφ_harm : HarmonicContOnCl φ V := HarmonicOnNhd.harmonicContOnCl fun x hx =>
      ((((harmonicAt_const (5 : ℝ)).sub (harmonicOnNhd_uPot x (hV_cl hx).1.2.1)).const_smul (c := c / 5)).sub
        ((harmonicOnNhd_gInv x (fun h0 => (h0 ▸ (hV_cl hx).1).2.1 h0_mem_S)).const_smul (c := ε))).sub (harmonicAt_const η)
    have hV_le := hw_cmp V hV_open (hV_cl.trans hW_sub)
      ((isCompact_closedBall (0 : E4) (δ₀ / 2)).of_isClosed_subset isClosed_closure (hV_cl.trans fun _ hx => ball_subset_closedBall hx.2))
      φ hφ_harm fun x hx => by
        by_contra hlt; push Not at hlt
        exact hx.2 (hV_open.interior_eq.symm ▸ ht_cov ⟨hV_cl hx.1, by dsimp [φ] at hlt; linarith⟩)
    have hx₀_le : φ x₀ ≤ w x₀ := by
      by_cases hx₀K : x₀ ∈ K'
      · exact hV_le x₀ (ht_cov hx₀K)
      · by_contra hlt; push Not at hlt; exact hx₀K ⟨hx₀, by dsimp [φ] at hlt; linarith⟩
    have hg_le : ε * gInv x₀ ≤ ε' / 2 := by
      have h0 : 0 < ‖x₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx₀_ne) 2
      dsimp [ε, gInv]; rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    dsimp [φ, η] at hx₀_le; linarith
  have hten : Tendsto (fun k : ℕ => axisPt (-(min (δ₀ / 4) (1 / 16 : ℝ) / (k + 1)))) atTop (𝓝[Ω] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have hc : ContinuousAt (fun t : ℝ => axisPt (-t)) 0 := ((continuous_id.neg).smul continuous_const).continuousAt
      simpa [axisPt, Function.comp_def] using hc.tendsto.comp (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    · have hs : 0 < min (δ₀ / 4) (1 / 16 : ℝ) / (k + 1) := by positivity
      refine ⟨?_, fun hS => by linarith [hS.2.2.2.1, show axisPt (-(min (δ₀ / 4) (1 / 16 : ℝ) / (k + 1))) 3 =
          -(min (δ₀ / 4) (1 / 16 : ℝ) / (k + 1)) by simp [axisPt_apply]], by linarith [uPot_neg_axis_le hs]⟩
      rw [norm_axisPt, abs_neg, abs_of_pos hs]
      have h1 : min (δ₀ / 4) (1 / 16 : ℝ) / (k + 1) ≤ min (δ₀ / 4) (1 / 16 : ℝ) := div_le_self (by positivity) (by linarith)
      linarith [min_le_right (δ₀ / 4) (1 / 16 : ℝ), min_le_right ρ (1 / 8 : ℝ)]
  have hlim_le : (c / 5) * 3 ≤ 0 := ge_of_tendsto (hw_lim.comp hten) (Eventually.of_forall fun k => by
    have hs : 0 < min (δ₀ / 4) (1 / 16 : ℝ) / (k + 1) := by positivity
    have h1 : min (δ₀ / 4) (1 / 16 : ℝ) / (k + 1) ≤ min (δ₀ / 4) (1 / 16 : ℝ) := div_le_self (by positivity) (by linarith)
    have hmem : axisPt (-(min (δ₀ / 4) (1 / 16 : ℝ) / (k + 1))) ∈ W := by
      refine ⟨⟨?_, fun hS => by linarith [hS.2.2.2.1, show axisPt (-(min (δ₀ / 4) (1 / 16 : ℝ) / (k + 1))) 3 =
          -(min (δ₀ / 4) (1 / 16 : ℝ) / (k + 1)) by simp [axisPt_apply]], by linarith [uPot_neg_axis_le hs]⟩, ?_⟩
      · rw [norm_axisPt, abs_neg, abs_of_pos hs]; linarith [min_le_right (δ₀ / 4) (1 / 16 : ℝ), min_le_right ρ (1 / 8 : ℝ)]
      · rw [mem_ball_zero_iff, norm_axisPt, abs_neg, abs_of_pos hs]; linarith [min_le_left (δ₀ / 4) (1 / 16 : ℝ)]
    have := hcmp _ hmem; dsimp [h] at this; change (c / 5) * 3 ≤ w _; nlinarith [uPot_neg_axis_le hs])
  linarith

end
