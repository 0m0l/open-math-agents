import OMAStatements.S_arxiv_2507_05034

open MeasureTheory Filter Topology Metric Set
open scoped FourierTransform RealInnerProductSpace ContDiff Pointwise

namespace Arxiv250705034Proof

abbrev Plane := OMA.S_arxiv_2507_05034.Plane
noncomputable abbrev scalingConst := OMA.S_arxiv_2507_05034.scalingConst
abbrev collar := OMA.S_arxiv_2507_05034.collar
abbrev HasSmoothBoundary := OMA.S_arxiv_2507_05034.HasSmoothBoundary
abbrev interactionPairs := OMA.S_arxiv_2507_05034.interactionPairs
abbrev IsSolution := OMA.S_arxiv_2507_05034.IsSolution

/-! ### Section 1: Kernel integrability and Fourier multiplier lower bound -/

lemma scalingConst_pos {δ β : ℝ} (hδ : 0 < δ) (hβ4 : β < 4) : 0 < scalingConst δ β := by
  unfold scalingConst
  exact div_pos (mul_pos two_pos (by linarith)) (mul_pos Real.pi_pos (Real.rpow_pos_of_pos hδ _))

lemma integrableOn_norm_rpow_ball {δ β : ℝ} (hβ4 : β < 4) :
    IntegrableOn (fun h : Plane => ‖h‖ ^ (2 - β)) (ball 0 δ) volume := by
  have hd : 1 ≤ Module.finrank ℝ Plane := by
    simp [Plane]
  have hα : β - 2 < Module.finrank ℝ Plane := by
    simp [Plane]; linarith
  have hmeas : AEStronglyMeasurable (fun h : Plane => ‖h‖ ^ (2 - β)) volume :=
    ((continuous_norm.aemeasurable.pow_const _).aestronglyMeasurable)
  have hdec : ∀ᵐ (h : Plane) ∂volume.restrict (ball (0 : Plane) δ),
      ‖‖h‖ ^ (2 - β)‖ ≤ 1 * ‖h‖ ^ (-(β - 2)) := by
    filter_upwards with h
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _), one_mul, neg_sub]
  exact integrableOn_ball_of_norm_le_rpow hd hα hdec hmeas

lemma integrable_one_add_abs_rpow_neg {p : ℝ} (hp : 1 < p) :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-p)) volume := by
  have hpos : IntegrableOn (fun t : ℝ => (1 + t) ^ (-p)) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun x : ℝ => x ^ (-p)) (Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have h2 : IntegrableOn (fun t : ℝ => (t + 1) ^ (-p)) ((fun t : ℝ => t + 1) ⁻¹' Ioi 1) volume :=
      (measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
        (measurableEmbedding_addRight (1 : ℝ)) |>.mpr h1
    have hpre : (fun t : ℝ => t + 1) ⁻¹' Ioi (1 : ℝ) = Ioi 0 := by
      ext t; simp
    rw [hpre] at h2
    exact h2.congr_fun (fun t _ => by ring_nf) measurableSet_Ioi
  have hIoi : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-p)) (Ioi 0) volume :=
    hpos.congr_fun (fun t ht => by simp [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-p)) (Iic 0) volume := by
    have hneg : IntegrableOn ((fun t : ℝ => (1 + |t|) ^ (-p)) ∘ Neg.neg) (Ici 0) volume := by
      have h3 : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-p)) (Ici 0) volume :=
        Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hIoi
      exact h3.congr_fun (fun t _ => by simp [Function.comp, abs_neg]) measurableSet_Ici
    have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mp (by
        have hpre : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext t; simp
        rw [hpre]
        exact hneg)
    exact hcomp
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

lemma integrable_inv_one_add_norm_rpow_sq {β : ℝ} (hβ3 : 3 < β) :
    Integrable (fun ξ : Plane => (1 + ‖ξ‖ ^ (β - 2))⁻¹ ^ 2) volume := by
  let p : ℝ := β - 2
  have hp : 1 < p := by dsimp [p]; linarith
  have h1d : Integrable (fun t : ℝ => (1 + |t|) ^ (-p)) volume :=
    integrable_one_add_abs_rpow_neg hp
  have hprod : Integrable (fun q : ℝ × ℝ => (1 + |q.1|) ^ (-p) * (1 + |q.2|) ^ (-p)) volume :=
    h1d.mul_prod h1d
  let e : Plane ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hdom : Integrable (fun ξ : Plane => (1 + |ξ 0|) ^ (-p) * (1 + |ξ 1|) ^ (-p)) volume := by
    have hcomp := he.integrable_comp_emb e.measurableEmbedding |>.mpr hprod
    exact hcomp
  have hdom' : Integrable (fun ξ : Plane => (2 : ℝ) ^ (2 * p) *
      ((1 + |ξ 0|) ^ (-p) * (1 + |ξ 1|) ^ (-p))) volume := hdom.const_mul _
  refine hdom'.mono' ?_ ?_
  · exact (continuous_const.add (continuous_norm.rpow_const fun _ => Or.inr (by linarith))).inv₀
      (fun ξ => ne_of_gt (by change 0 < 1 + ‖ξ‖ ^ (β - 2); linarith [Real.rpow_nonneg (norm_nonneg ξ) (β - 2)]))
      |>.pow 2 |>.aestronglyMeasurable
  · filter_upwards with ξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h0 : |ξ 0| ≤ ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 0
    have h1 : |ξ 1| ≤ ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 1
    have hden_pos : 0 < 1 + ‖ξ‖ ^ p := by positivity
    have hle_side : ∀ t : ℝ, |t| ≤ ‖ξ‖ → (1 + |t|) ^ p ≤ (2 : ℝ) ^ p * (1 + ‖ξ‖ ^ p) := by
      intro t ht
      have h1t : 1 + |t| ≤ 2 * max 1 ‖ξ‖ := by
        have := le_max_left (1 : ℝ) ‖ξ‖
        have := le_max_right (1 : ℝ) ‖ξ‖
        linarith
      calc (1 + |t|) ^ p ≤ (2 * max 1 ‖ξ‖) ^ p :=
            Real.rpow_le_rpow (by positivity) h1t (by linarith)
        _ = 2 ^ p * (max 1 ‖ξ‖) ^ p := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 ^ p * (1 + ‖ξ‖ ^ p) := by
            gcongr
            rcases max_choice (1 : ℝ) ‖ξ‖ with hm | hm <;> rw [hm]
            · simp only [Real.one_rpow]; linarith [Real.rpow_nonneg (norm_nonneg ξ) p]
            · linarith
    have ha := hle_side (ξ 0) h0
    have hb := hle_side (ξ 1) h1
    have hmul : (1 + |ξ 0|) ^ p * (1 + |ξ 1|) ^ p ≤
        (2 : ℝ) ^ (2 * p) * (1 + ‖ξ‖ ^ p) ^ 2 := by
      calc (1 + |ξ 0|) ^ p * (1 + |ξ 1|) ^ p
          ≤ (2 ^ p * (1 + ‖ξ‖ ^ p)) * (2 ^ p * (1 + ‖ξ‖ ^ p)) :=
            mul_le_mul ha hb (by positivity) (by positivity)
        _ = (2 ^ p * 2 ^ p) * (1 + ‖ξ‖ ^ p) ^ 2 := by ring
        _ = 2 ^ (2 * p) * (1 + ‖ξ‖ ^ p) ^ 2 := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), two_mul]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← mul_inv,
      inv_pow, mul_comm ((2 : ℝ) ^ (2 * p)), ← div_eq_inv_mul, inv_eq_one_div,
      div_le_div_iff₀ (sq_pos_of_pos hden_pos) (by positivity), one_mul]
    exact hmul

noncomputable def multiplier (δ β : ℝ) (ξ : Plane) : ℝ :=
  scalingConst δ β * ∫ h in ball (0 : Plane) δ,
    (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β)

lemma integrableOn_multiplier_integrand {δ β : ℝ} (hβ4 : β < 4) (ξ : Plane) :
    IntegrableOn (fun h : Plane => (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β))
      (ball 0 δ) volume := by
  have hbase : IntegrableOn (fun h : Plane => (2 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖h‖ ^ (2 - β))
      (ball 0 δ) volume := (integrableOn_norm_rpow_ball hβ4).const_mul _
  refine hbase.mono' ?_ ?_
  · exact ((continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
      (continuous_norm.aemeasurable.pow_const _).aestronglyMeasurable).restrict
  · filter_upwards with h
    have h1cos : 0 ≤ 1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫) := by linarith [Real.cos_le_one (2 * Real.pi * ⟪ξ, h⟫)]
    rw [Real.norm_of_nonneg (mul_nonneg h1cos (Real.rpow_nonneg (norm_nonneg h) _))]
    have hcos_bd : 1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫) ≤ (2 * Real.pi * ⟪ξ, h⟫) ^ 2 / 2 := by
      have hsq := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * ⟪ξ, h⟫)
      linarith
    have hcs : |⟪ξ, h⟫| ≤ ‖ξ‖ * ‖h‖ := abs_real_inner_le_norm ξ h
    have hsq_bd : (2 * Real.pi * ⟪ξ, h⟫) ^ 2 / 2 ≤ (2 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖h‖ ^ 2 := by
      have h1 : ⟪ξ, h⟫ ^ 2 ≤ (‖ξ‖ * ‖h‖) ^ 2 := by
        rw [← sq_abs ⟪ξ, h⟫]
        exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      nlinarith [sq_nonneg Real.pi, sq_nonneg ‖ξ‖, sq_nonneg ‖h‖]
    by_cases hh : h = 0
    · subst hh; simp; exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
    · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr hh
      calc (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β)
          ≤ ((2 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖h‖ ^ 2) * ‖h‖ ^ (-β) :=
            mul_le_mul_of_nonneg_right (hcos_bd.trans hsq_bd) (Real.rpow_nonneg hnp.le _)
        _ = (2 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * (‖h‖ ^ (2 : ℝ) * ‖h‖ ^ (-β)) := by
            rw [Real.rpow_two]; ring
        _ = (2 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖h‖ ^ (2 - β) := by
            rw [← Real.rpow_add hnp, sub_eq_add_neg]

lemma multiplier_nonneg {δ β : ℝ} (hδ : 0 < δ) (hβ4 : β < 4) (ξ : Plane) :
    0 ≤ multiplier δ β ξ := by
  unfold multiplier
  apply mul_nonneg (scalingConst_pos hδ hβ4).le
  apply setIntegral_nonneg measurableSet_ball
  intro h _
  exact mul_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * ⟪ξ, h⟫)])
    (Real.rpow_nonneg (norm_nonneg h) _)

/-- Rotational + scaling lower bound: `m(ξ) ≥ c₀ ‖ξ‖^{β-2}` for `‖ξ‖ ≥ 1/δ`. -/
lemma multiplier_lower_bound {δ β : ℝ} (hδ : 0 < δ) (hβ3 : 3 < β) (hβ4 : β < 4) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ξ : Plane, 1 / δ ≤ ‖ξ‖ → c₀ * ‖ξ‖ ^ (β - 2) ≤ multiplier δ β ξ := by
  let e₀ : Plane := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let I₀ : ℝ := ∫ y in ball (0 : Plane) 1, (1 - Real.cos (2 * Real.pi * ⟪e₀, y⟫)) * ‖y‖ ^ (-β)
  have hI₀_pos : 0 < I₀ := by
    let S : Set Plane := ball ((1 / 2 : ℝ) • e₀) (1 / 8)
    have hS_sub : S ⊆ ball (0 : Plane) 1 := by
      intro y hy
      rw [mem_ball_zero_iff]
      rw [mem_ball, dist_eq_norm] at hy
      have h1 : ‖(1 / 2 : ℝ) • e₀‖ = 1 / 2 := by rw [norm_smul, he₀]; norm_num
      have htri := norm_le_norm_add_norm_sub' y ((1 / 2 : ℝ) • e₀)
      linarith
    have hS_val : ∀ y ∈ S, (1 / 2 : ℝ) ≤ (1 - Real.cos (2 * Real.pi * ⟪e₀, y⟫)) * ‖y‖ ^ (-β) := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have hy0 : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp (hS_sub hy)).le
      have hy_pos : 0 < ‖y‖ := by
        have h1 : ‖(1 / 2 : ℝ) • e₀‖ = 1 / 2 := by rw [norm_smul, he₀]; norm_num
        have := norm_sub_norm_le ((1 / 2 : ℝ) • e₀) y
        rw [norm_sub_rev] at this
        linarith
      have hpow : (1 : ℝ) ≤ ‖y‖ ^ (-β) := by
        rw [Real.rpow_neg hy_pos.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos hy_pos β)).mpr
          (Real.rpow_le_one hy_pos.le hy0 (by linarith))
      have hinner : |⟪e₀, y⟫ - 1 / 2| < 1 / 8 := by
        have heq : ⟪e₀, y⟫ - 1 / 2 = ⟪e₀, y - (1 / 2 : ℝ) • e₀⟫ := by
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₀]; ring
        rw [heq]
        calc |⟪e₀, y - (1 / 2 : ℝ) • e₀⟫| ≤ ‖e₀‖ * ‖y - (1 / 2 : ℝ) • e₀‖ := abs_real_inner_le_norm _ _
          _ = ‖y - (1 / 2 : ℝ) • e₀‖ := by rw [he₀, one_mul]
          _ < 1 / 8 := hy
      have harg_lo : 3 * Real.pi / 4 < 2 * Real.pi * ⟪e₀, y⟫ := by
        have := (abs_lt.mp hinner).1
        nlinarith [Real.pi_pos]
      have harg_hi : 2 * Real.pi * ⟪e₀, y⟫ < 5 * Real.pi / 4 := by
        have := (abs_lt.mp hinner).2
        nlinarith [Real.pi_pos]
      have hcos_neg : Real.cos (2 * Real.pi * ⟪e₀, y⟫) ≤ 0 := by
        apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> linarith [Real.pi_pos]
      calc (1 / 2 : ℝ) ≤ (1 - Real.cos (2 * Real.pi * ⟪e₀, y⟫)) * 1 := by linarith
        _ ≤ (1 - Real.cos (2 * Real.pi * ⟪e₀, y⟫)) * ‖y‖ ^ (-β) :=
            mul_le_mul_of_nonneg_left hpow (by linarith)
    have hint_S : IntegrableOn (fun y : Plane => (1 - Real.cos (2 * Real.pi * ⟪e₀, y⟫)) * ‖y‖ ^ (-β))
        S volume := (integrableOn_multiplier_integrand hβ4 e₀).mono_set hS_sub
    have hvol_pos : 0 < (volume S).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' (measure_ball_lt_top.ne)
    have hle1 : (1 / 2 : ℝ) * (volume S).toReal ≤
        ∫ y in S, (1 - Real.cos (2 * Real.pi * ⟪e₀, y⟫)) * ‖y‖ ^ (-β) := by
      have := setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne)) hint_S
        measurableSet_ball hS_val
      simpa [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] using this
    have hle2 : ∫ y in S, (1 - Real.cos (2 * Real.pi * ⟪e₀, y⟫)) * ‖y‖ ^ (-β) ≤ I₀ :=
      setIntegral_mono_set (integrableOn_multiplier_integrand hβ4 e₀)
        (ae_of_all _ fun y => mul_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * ⟪e₀, y⟫)])
          (Real.rpow_nonneg (norm_nonneg y) _))
        (Eventually.of_forall hS_sub)
    linarith [mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) hvol_pos]
  refine ⟨scalingConst δ β * I₀, mul_pos (scalingConst_pos hδ hβ4) hI₀_pos, fun ξ hξ => ?_⟩
  have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le (by positivity) hξ
  have hinv_le : ‖ξ‖⁻¹ ≤ δ := by
    rw [inv_le_comm₀ hξ_pos hδ]; simpa [one_div] using hξ
  -- Build orthogonal rotation `Q : Plane ≃ₗᵢ[ℝ] Plane` sending `e₀` to `‖ξ‖⁻¹ • ξ`
  let u : Plane := ‖ξ‖⁻¹ • ξ
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξ_pos.ne']
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h2 : ‖u‖ ^ 2 = ∑ i : Fin 2, ‖u i‖ ^ 2 := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow, Fin.sum_univ_two] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2.symm
  let Qfun : Plane →ₗ[ℝ] Plane :=
    { toFun := fun y => (WithLp.toLp 2 ![u 0 * y 0 - u 1 * y 1, u 1 * y 0 + u 0 * y 1])
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  have hQ_norm : ∀ y : Plane, ‖Qfun y‖ = ‖y‖ := by
    intro y
    have hsq : ‖Qfun y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Qfun, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hu_sq]
    nlinarith [norm_nonneg (Qfun y), norm_nonneg y]
  let Q : Plane ≃ₗᵢ[ℝ] Plane :=
    LinearIsometry.toLinearIsometryEquiv ⟨Qfun, hQ_norm⟩ rfl
  have hQ_inner : ∀ y : Plane, ⟪ξ, Q y⟫ = ‖ξ‖ * ⟪e₀, y⟫ := by
    intro y
    have hξu : ξ = ‖ξ‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hξ_pos.ne']
    have he₀y : ⟪e₀, y⟫ = y 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₀]
    rw [he₀y]
    nth_rw 1 [hξu]
    rw [inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.conj_to_real, Q, LinearIsometry.coe_toLinearIsometryEquiv,
      LinearIsometry.coe_mk, Qfun, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply]
    calc ‖ξ‖ * ((u.ofLp 0 * y.ofLp 0 - u.ofLp 1 * y.ofLp 1) * u.ofLp 0 +
          (u.ofLp 1 * y.ofLp 0 + u.ofLp 0 * y.ofLp 1) * u.ofLp 1)
        = ‖ξ‖ * ((u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * y.ofLp 0) := by ring
      _ = ‖ξ‖ * y.ofLp 0 := by rw [hu_sq, one_mul]
  -- Now restrict integral from `ball 0 δ` to `ball 0 ‖ξ‖⁻¹`, then change variables `h = ‖ξ‖⁻¹ • Q y`
  have hball_sub : ball (0 : Plane) ‖ξ‖⁻¹ ⊆ ball (0 : Plane) δ := ball_subset_ball hinv_le
  have hstep1 : ∫ h in ball (0 : Plane) ‖ξ‖⁻¹, (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β) ≤
      ∫ h in ball (0 : Plane) δ, (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β) :=
    setIntegral_mono_set (integrableOn_multiplier_integrand hβ4 ξ)
      (ae_of_all _ fun h => mul_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * ⟪ξ, h⟫)])
        (Real.rpow_nonneg (norm_nonneg h) _))
      (Eventually.of_forall hball_sub)
  -- Change of variables: `h = ‖ξ‖⁻¹ • (Q y)`
  have hstep2 : ∫ h in ball (0 : Plane) ‖ξ‖⁻¹, (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β) =
      ‖ξ‖ ^ (β - 2) * I₀ := by
    have hsmul : ∫ h in ball (0 : Plane) ‖ξ‖⁻¹, (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β) =
        (‖ξ‖⁻¹ ^ (Module.finrank ℝ Plane)) •
          ∫ z in ball (0 : Plane) 1,
            (1 - Real.cos (2 * Real.pi * ⟪ξ, ‖ξ‖⁻¹ • z⟫)) * ‖‖ξ‖⁻¹ • z‖ ^ (-β) := by
      have hsc := Measure.setIntegral_comp_smul_of_pos (μ := volume)
        (fun h : Plane => (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β))
        (ball (0 : Plane) 1) (inv_pos.mpr hξ_pos)
      have hball : (‖ξ‖⁻¹ : ℝ) • ball (0 : Plane) 1 = ball (0 : Plane) ‖ξ‖⁻¹ := by
        ext p
        simp only [mem_smul_set, mem_ball_zero_iff]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [norm_smul, norm_inv, norm_norm]
          calc ‖ξ‖⁻¹ * ‖z‖ < ‖ξ‖⁻¹ * 1 := mul_lt_mul_of_pos_left hz (inv_pos.mpr hξ_pos)
            _ = ‖ξ‖⁻¹ := mul_one _
        · intro hp
          refine ⟨‖ξ‖ • p, ?_, by rw [smul_smul, inv_mul_cancel₀ hξ_pos.ne', one_smul]⟩
          rw [norm_smul, norm_norm]
          calc ‖ξ‖ * ‖p‖ < ‖ξ‖ * ‖ξ‖⁻¹ := mul_lt_mul_of_pos_left hp hξ_pos
            _ = 1 := mul_inv_cancel₀ hξ_pos.ne'
      rw [hball] at hsc
      rw [hsc, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [hsmul, smul_eq_mul]
    have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
    rw [hdim]
    -- Apply rotation `z = Q y`
    have hrot : ∫ z in ball (0 : Plane) 1,
        (1 - Real.cos (2 * Real.pi * ⟪ξ, ‖ξ‖⁻¹ • z⟫)) * ‖‖ξ‖⁻¹ • z‖ ^ (-β) =
        ∫ y in ball (0 : Plane) 1,
          (1 - Real.cos (2 * Real.pi * ⟪ξ, ‖ξ‖⁻¹ • Q y⟫)) * ‖‖ξ‖⁻¹ • Q y‖ ^ (-β) := by
      have hmp := Q.measurePreserving
      have hQball : Q ⁻¹' ball (0 : Plane) 1 = ball (0 : Plane) 1 := by
        ext y; simp
      conv_rhs => rw [← hQball]
      exact (hmp.setIntegral_preimage_emb Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding _ _).symm
    rw [hrot]
    have hcongr : ∀ y : Plane,
        (1 - Real.cos (2 * Real.pi * ⟪ξ, ‖ξ‖⁻¹ • Q y⟫)) * ‖‖ξ‖⁻¹ • Q y‖ ^ (-β) =
        ‖ξ‖ ^ β * ((1 - Real.cos (2 * Real.pi * ⟪e₀, y⟫)) * ‖y‖ ^ (-β)) := by
      intro y
      have harg : 2 * Real.pi * ⟪ξ, ‖ξ‖⁻¹ • Q y⟫ = 2 * Real.pi * ⟪e₀, y⟫ := by
        rw [inner_smul_right, hQ_inner y]
        field_simp [hξ_pos.ne']
      rw [harg, norm_smul, norm_inv, norm_norm, Q.norm_map,
        Real.mul_rpow (inv_nonneg.mpr hξ_pos.le) (norm_nonneg y),
        Real.inv_rpow hξ_pos.le, Real.rpow_neg hξ_pos.le, inv_inv]
      ring
    simp_rw [hcongr, integral_const_mul]
    rw [← mul_assoc]
    congr 1
    rw [inv_pow, ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_neg hξ_pos.le, ← Real.rpow_add hξ_pos]
    congr 1; push_cast; ring
  unfold multiplier
  rw [mul_assoc, mul_comm I₀, ← hstep2]
  exact mul_le_mul_of_nonneg_left hstep1 (scalingConst_pos hδ hβ4).le

lemma integrable_inv_one_add_multiplier_sq {δ β : ℝ} (hδ : 0 < δ) (hβ3 : 3 < β) (hβ4 : β < 4) :
    Integrable (fun ξ : Plane => (1 + multiplier δ β ξ)⁻¹ ^ 2) volume := by
  rcases multiplier_lower_bound hδ hβ3 hβ4 with ⟨c₀, hc₀, hlb⟩
  let C : ℝ := max (1 / c₀) (1 + (1 / δ) ^ (β - 2))
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hbase := (integrable_inv_one_add_norm_rpow_sq hβ3).const_mul (C ^ 2)
  have hmeas : AEStronglyMeasurable (fun ξ : Plane => (1 + multiplier δ β ξ)⁻¹ ^ 2) volume := by
    have hcont : Continuous (multiplier δ β) := by
      unfold multiplier
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro ξ₀
      refine continuousAt_of_dominated (F := fun ξ h => (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β))
        (bound := fun h => (2 * Real.pi ^ 2 * (‖ξ₀‖ + 1) ^ 2) * ‖h‖ ^ (2 - β)) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun ξ =>
          ((continuous_const.sub (Real.continuous_cos.comp
            (continuous_const.mul (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
            (continuous_norm.aemeasurable.pow_const _).aestronglyMeasurable).restrict
      · filter_upwards [ball_mem_nhds ξ₀ zero_lt_one] with ξ hξ
        filter_upwards with h
        have hξ_bd : ‖ξ‖ ≤ ‖ξ₀‖ + 1 := by
          have := norm_sub_norm_le ξ ξ₀
          rw [mem_ball, dist_eq_norm] at hξ
          linarith
        have h1cos : 0 ≤ 1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫) := by
          linarith [Real.cos_le_one (2 * Real.pi * ⟪ξ, h⟫)]
        rw [Real.norm_of_nonneg (mul_nonneg h1cos (Real.rpow_nonneg (norm_nonneg h) _))]
        have hcos_bd : 1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫) ≤ (2 * Real.pi * ⟪ξ, h⟫) ^ 2 / 2 := by
          linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * ⟪ξ, h⟫)]
        have hcs : |⟪ξ, h⟫| ≤ ‖ξ‖ * ‖h‖ := abs_real_inner_le_norm ξ h
        have hsq_bd : (2 * Real.pi * ⟪ξ, h⟫) ^ 2 / 2 ≤ (2 * Real.pi ^ 2 * (‖ξ₀‖ + 1) ^ 2) * ‖h‖ ^ 2 := by
          have h1 : ⟪ξ, h⟫ ^ 2 ≤ ((‖ξ₀‖ + 1) * ‖h‖) ^ 2 := by
            rw [← sq_abs ⟪ξ, h⟫]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (hcs.trans (mul_le_mul_of_nonneg_right hξ_bd (norm_nonneg h))) 2
          nlinarith [sq_nonneg Real.pi, sq_nonneg (‖ξ₀‖ + 1), sq_nonneg ‖h‖]
        by_cases hh : h = 0
        · subst hh; simp; exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
        · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr hh
          calc (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β)
              ≤ ((2 * Real.pi ^ 2 * (‖ξ₀‖ + 1) ^ 2) * ‖h‖ ^ 2) * ‖h‖ ^ (-β) :=
                mul_le_mul_of_nonneg_right (hcos_bd.trans hsq_bd) (Real.rpow_nonneg hnp.le _)
            _ = (2 * Real.pi ^ 2 * (‖ξ₀‖ + 1) ^ 2) * (‖h‖ ^ (2 : ℝ) * ‖h‖ ^ (-β)) := by
                rw [Real.rpow_two]; ring
            _ = (2 * Real.pi ^ 2 * (‖ξ₀‖ + 1) ^ 2) * ‖h‖ ^ (2 - β) := by
                rw [← Real.rpow_add hnp, sub_eq_add_neg]
      · exact (integrableOn_norm_rpow_ball hβ4).const_mul _
      · filter_upwards with h
        exact ((continuous_const.sub (Real.continuous_cos.comp
          (continuous_const.mul (continuous_id.inner continuous_const)))).mul continuous_const).continuousAt
    exact ((continuous_const.add hcont).inv₀ fun ξ =>
      ne_of_gt (by change 0 < 1 + multiplier δ β ξ; linarith [multiplier_nonneg hδ hβ4 ξ])).pow 2
      |>.aestronglyMeasurable
  refine hbase.mono' hmeas ?_
  filter_upwards with ξ
  have hm := multiplier_nonneg hδ hβ4 ξ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hkey : 1 + ‖ξ‖ ^ (β - 2) ≤ C * (1 + multiplier δ β ξ) := by
    by_cases hbig : 1 / δ ≤ ‖ξ‖
    · have h1 := hlb ξ hbig
      have h1c : 1 ≤ C := le_trans (by linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 / δ) (β - 2)])
        (le_max_right _ _)
      have h2c : 1 / c₀ ≤ C := le_max_left _ _
      have h3 : ‖ξ‖ ^ (β - 2) ≤ C * multiplier δ β ξ := by
        calc ‖ξ‖ ^ (β - 2) = (1 / c₀) * (c₀ * ‖ξ‖ ^ (β - 2)) := by field_simp [hc₀.ne']
          _ ≤ C * multiplier δ β ξ := mul_le_mul h2c h1 (by positivity) hC.le
      nlinarith
    · push Not at hbig
      have hpow : ‖ξ‖ ^ (β - 2) ≤ (1 / δ) ^ (β - 2) :=
        Real.rpow_le_rpow (norm_nonneg ξ) hbig.le (by linarith)
      have h2c : 1 + (1 / δ) ^ (β - 2) ≤ C := le_max_right _ _
      nlinarith
  have hdiv : (1 + multiplier δ β ξ)⁻¹ ≤ C * (1 + ‖ξ‖ ^ (β - 2))⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    linarith
  calc (1 + multiplier δ β ξ)⁻¹ ^ 2
      ≤ (C * (1 + ‖ξ‖ ^ (β - 2))⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
    _ = C ^ 2 * (1 + ‖ξ‖ ^ (β - 2))⁻¹ ^ 2 := mul_pow _ _ 2

/-! ### Section 2: Fourier L¹∩L² Plancherel and L¹ Fourier Inversion -/

lemma memLp_fourier_of_integrable_memLp {f : Plane → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    MemLp (𝓕 f) 2 volume := by
  let fLp : Lp (α := Plane) ℂ 2 := hf2.toLp f
  let gLp : Lp (α := Plane) ℂ 2 := 𝓕 fLp
  have hcont_F : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
  have hae : (gLp : Plane → ℂ) =ᵐ[volume] 𝓕 f := by
    apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp gLp).locallyIntegrable (by norm_num)) hcont_F.locallyIntegrable
    intro φ hφ_sm hφ_cpt
    have hφ1 : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφ_cpt.comp_left rfl
    have hφ2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
    let ψ : SchwartzMap Plane ℂ := hφ1.toSchwartzMap hφ2
    have hlhs : ∫ x, φ x • (gLp : Plane → ℂ) x = (gLp : TemperedDistribution Plane ℂ) ψ := by
      simp [ψ, Lp.toTemperedDistribution_apply]
    have hstep : (gLp : TemperedDistribution Plane ℂ) ψ = (fLp : TemperedDistribution Plane ℂ) (𝓕 ψ) := by
      have h1 : (gLp : TemperedDistribution Plane ℂ) = 𝓕 (fLp : TemperedDistribution Plane ℂ) :=
        (Lp.fourier_toTemperedDistribution_eq fLp).symm
      rw [h1]
      rfl
    have hmid : (fLp : TemperedDistribution Plane ℂ) (𝓕 ψ) = ∫ x, (𝓕 (ψ : Plane → ℂ) x) * f x := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      simp only [fLp, SchwartzMap.fourier_coe, hx, smul_eq_mul]
    have hrhs : ∫ x, φ x • 𝓕 f x = ∫ x, (𝓕 (ψ : Plane → ℂ) x) * f x := by
      have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ Plane)
        Real.continuous_fourierChar continuous_inner (ψ.integrable (μ := volume)) hf1
      have hLflip : (innerₗ Plane).flip = innerₗ Plane := by
        ext x y; exact real_inner_comm x y
      rw [hLflip] at hflip
      simpa [ψ, smul_eq_mul, mul_comm] using! hflip.symm
    rw [hlhs, hstep, hmid, hrhs]
  exact (Lp.memLp gLp).ae_eq hae

lemma continuous_fourierInv_and_ae_eq {f : Plane → ℂ}
    (hf1 : Integrable f volume) (hFf1 : Integrable (𝓕 f) volume) :
    Continuous (𝓕⁻ (𝓕 f)) ∧ 𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
  have hcont : Continuous (𝓕⁻ (𝓕 f)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner.neg hFf1
  refine ⟨hcont, ?_⟩
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable hf1.locallyIntegrable
  intro φ hφ_sm hφ_cpt
  have hφ1 : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφ_cpt.comp_left rfl
  have hφ2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  let ψ : SchwartzMap Plane ℂ := hφ1.toSchwartzMap hφ2
  have hLflip : (innerₗ Plane).flip = innerₗ Plane := by
    ext x y; exact real_inner_comm x y
  have h1 : ∫ x, φ x • 𝓕⁻ (𝓕 f) x = ∫ ξ, (𝓕⁻ (ψ : Plane → ℂ) ξ) * 𝓕 f ξ := by
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ Plane)
      Real.continuous_fourierChar continuous_inner.neg (ψ.integrable (μ := volume)) hFf1
    have hnegflip : (-innerₗ Plane).flip = -innerₗ Plane := by
      ext x y; simp [real_inner_comm]
    rw [hnegflip] at hflip
    simpa [ψ, smul_eq_mul] using! hflip.symm
  have h2 : ∫ ξ, (𝓕⁻ (ψ : Plane → ℂ) ξ) * 𝓕 f ξ = ∫ x, (𝓕 (𝓕⁻ (ψ : Plane → ℂ)) x) * f x := by
    have hinv_int : Integrable (𝓕⁻ (ψ : Plane → ℂ)) volume := by
      rw [← SchwartzMap.fourierInv_coe]
      exact (𝓕⁻ ψ).integrable (μ := volume)
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ Plane)
      Real.continuous_fourierChar continuous_inner hinv_int hf1
    rw [hLflip] at hflip
    simpa [smul_eq_mul] using! hflip.symm
  have h3 : 𝓕 (𝓕⁻ (ψ : Plane → ℂ)) = (ψ : Plane → ℂ) := by
    have hFint : Integrable (𝓕 (ψ : Plane → ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 ψ).integrable (μ := volume)
    exact Continuous.fourier_fourierInv_eq ψ.continuous (ψ.integrable (μ := volume)) hFint
  rw [h1, h2, h3]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [ψ]

/-! ### Section 3: Smooth cutoff difference bounds and principal-value operator `Hphi` -/

lemma exists_bound_of_continuous_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {g : Plane → E} (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Plane, ‖g x‖ ≤ M := by
  rcases hg_cpt.exists_bound_of_continuousOn hg_cont.continuousOn with ⟨M, hM⟩
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (hM x hx).trans (le_max_left _ _)
  · have hzero : g x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hzero, norm_zero]
    exact le_max_right _ _

lemma exists_lipschitz_of_contDiff_hasCompactSupport {ψ : Plane → ℝ}
    (hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cpt : HasCompactSupport ψ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Plane, |ψ x - ψ y| ≤ L * ‖x - y‖ := by
  have hdiff : Differentiable ℝ ψ := hψ_sm.differentiable (by simp)
  have hf_cont : Continuous (fderiv ℝ ψ) :=
    (hψ_sm.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuous
  have hf_cpt : HasCompactSupport (fderiv ℝ ψ) := hψ_cpt.fderiv ℝ
  rcases exists_bound_of_continuous_hasCompactSupport hf_cont hf_cpt with ⟨L, hL, hbd⟩
  refine ⟨L, hL, fun x y => ?_⟩
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff z)
    (fun z _ => hbd z) (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using h

lemma exists_second_diff_bound_of_contDiff_hasCompactSupport {ψ : Plane → ℝ}
    (hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cpt : HasCompactSupport ψ) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x h : Plane, |ψ (x + h) + ψ (x - h) - 2 * ψ x| ≤ C₂ * ‖h‖ ^ 2 := by
  have hdiff : Differentiable ℝ ψ := hψ_sm.differentiable (by simp)
  let e0 : Plane := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : Plane := EuclideanSpace.single 1 (1 : ℝ)
  have hD_sm : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) :=
    hψ_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have h0_sm : ContDiff ℝ (⊤ : ℕ∞) (fun z : Plane => fderiv ℝ ψ z e0) :=
    (ContinuousLinearMap.apply ℝ ℝ e0).contDiff.comp hD_sm
  have h1_sm : ContDiff ℝ (⊤ : ℕ∞) (fun z : Plane => fderiv ℝ ψ z e1) :=
    (ContinuousLinearMap.apply ℝ ℝ e1).contDiff.comp hD_sm
  have h0_cpt : HasCompactSupport (fun z : Plane => fderiv ℝ ψ z e0) := hψ_cpt.fderiv_apply ℝ e0
  have h1_cpt : HasCompactSupport (fun z : Plane => fderiv ℝ ψ z e1) := hψ_cpt.fderiv_apply ℝ e1
  rcases exists_lipschitz_of_contDiff_hasCompactSupport h0_sm h0_cpt with ⟨L0, hL0, hlip0⟩
  rcases exists_lipschitz_of_contDiff_hasCompactSupport h1_sm h1_cpt with ⟨L1, hL1, hlip1⟩
  have hD_lip : ∀ a b h : Plane,
      |(fderiv ℝ ψ a - fderiv ℝ ψ b) h| ≤ (L0 + L1) * ‖a - b‖ * ‖h‖ := by
    intro a b h
    have hh_decomp : h = h 0 • e0 + h 1 • e1 := by
      ext i
      fin_cases i <;> simp [e0, e1]
    have heval : (fderiv ℝ ψ a - fderiv ℝ ψ b) h =
        h 0 * (fderiv ℝ ψ a e0 - fderiv ℝ ψ b e0) +
        h 1 * (fderiv ℝ ψ a e1 - fderiv ℝ ψ b e1) := by
      conv_lhs => rw [hh_decomp]
      simp [map_add, map_smul, smul_eq_mul]
    rw [heval]
    have h0_le : |h 0| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h 0
    have h1_le : |h 1| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h 1
    calc |h 0 * (fderiv ℝ ψ a e0 - fderiv ℝ ψ b e0) +
          h 1 * (fderiv ℝ ψ a e1 - fderiv ℝ ψ b e1)|
        ≤ |h 0 * (fderiv ℝ ψ a e0 - fderiv ℝ ψ b e0)| +
          |h 1 * (fderiv ℝ ψ a e1 - fderiv ℝ ψ b e1)| := abs_add_le _ _
      _ = |h 0| * |fderiv ℝ ψ a e0 - fderiv ℝ ψ b e0| +
          |h 1| * |fderiv ℝ ψ a e1 - fderiv ℝ ψ b e1| := by rw [abs_mul, abs_mul]
      _ ≤ ‖h‖ * (L0 * ‖a - b‖) + ‖h‖ * (L1 * ‖a - b‖) :=
          add_le_add (mul_le_mul h0_le (hlip0 a b) (abs_nonneg _) (norm_nonneg h))
            (mul_le_mul h1_le (hlip1 a b) (abs_nonneg _) (norm_nonneg h))
      _ = (L0 + L1) * ‖a - b‖ * ‖h‖ := by ring
  refine ⟨2 * (L0 + L1), by linarith, fun x h => ?_⟩
  let g : ℝ → ℝ := fun t => ψ (x + t • h) + ψ (x - t • h)
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g ((fderiv ℝ ψ (x + t • h) - fderiv ℝ ψ (x - t • h)) h) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => x + s • h) h t := by
      have := ((hasDerivAt_id t).smul_const h).const_add x
      rwa [one_smul] at this
    have h2 : HasDerivAt (fun s : ℝ => x - s • h) (-h) t := by
      have := (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const h)
      rwa [one_smul, zero_sub] at this
    have hd1 : HasDerivAt (fun s : ℝ => ψ (x + s • h)) ((fderiv ℝ ψ (x + t • h)) h) t :=
      (hdiff (x + t • h)).hasFDerivAt.comp_hasDerivAt t h1
    have hd2 : HasDerivAt (fun s : ℝ => ψ (x - s • h)) ((fderiv ℝ ψ (x - t • h)) (-h)) t :=
      (hdiff (x - t • h)).hasFDerivAt.comp_hasDerivAt t h2
    have hval : (fderiv ℝ ψ (x + t • h)) h + (fderiv ℝ ψ (x - t • h)) (-h) =
        (fderiv ℝ ψ (x + t • h) - fderiv ℝ ψ (x - t • h)) h := by
      rw [FunLike.coe_sub, Pi.sub_apply, map_neg]; ring
    rw [← hval]
    exact hd1.add hd2
  have hbd_g : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(fderiv ℝ ψ (x + t • h) - fderiv ℝ ψ (x - t • h)) h‖ ≤ 2 * (L0 + L1) * ‖h‖ ^ 2 := by
    intro t ht
    have hdiff_pt : (x + t • h) - (x - t • h) = (2 * t) • h := by
      rw [two_mul, add_smul]; abel
    rw [Real.norm_eq_abs]
    calc |(fderiv ℝ ψ (x + t • h) - fderiv ℝ ψ (x - t • h)) h|
        ≤ (L0 + L1) * ‖(x + t • h) - (x - t • h)‖ * ‖h‖ := hD_lip _ _ h
      _ = (L0 + L1) * (2 * t * ‖h‖) * ‖h‖ := by
          rw [hdiff_pt, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
      _ ≤ (L0 + L1) * (2 * 1 * ‖h‖) * ‖h‖ := by
          have h1 : 2 * t * ‖h‖ ≤ 2 * 1 * ‖h‖ := by nlinarith [ht.2, norm_nonneg h]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith)) (norm_nonneg h)
      _ = 2 * (L0 + L1) * ‖h‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hg_deriv t).hasDerivWithinAt) hbd_g (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 - g 0 = ψ (x + h) + ψ (x - h) - 2 * ψ x := by
    dsimp only [g]
    rw [one_smul, zero_smul, add_zero, sub_zero]
    ring
  rw [hg1, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

def ann (ε δ : ℝ) : Set Plane := {h : Plane | ε < ‖h‖ ∧ ‖h‖ < δ}

lemma measurableSet_ann (ε δ : ℝ) : MeasurableSet (ann ε δ) :=
  (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isOpen_lt continuous_norm continuous_const).measurableSet

lemma ann_subset_ball {ε δ : ℝ} : ann ε δ ⊆ ball (0 : Plane) δ := fun _ hh =>
  mem_ball_zero_iff.mpr hh.2

lemma neg_preimage_ann (ε δ : ℝ) : Neg.neg ⁻¹' ann ε δ = ann ε δ := by
  ext h; simp [ann]

noncomputable def Hphi (φ : Plane → ℝ) (δ β : ℝ) (x : Plane) : ℝ :=
  -(1 / 2 : ℝ) * ∫ h in ball (0 : Plane) δ, (φ (x + h) + φ (x - h) - 2 * φ x) * ‖h‖ ^ (-β)

lemma integrableOn_second_diff_rpow {φ : Plane → ℝ} {δ β : ℝ}
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ) (hβ4 : β < 4) (x : Plane) :
    IntegrableOn (fun h : Plane => (φ (x + h) + φ (x - h) - 2 * φ x) * ‖h‖ ^ (-β))
      (ball (0 : Plane) δ) volume := by
  rcases exists_second_diff_bound_of_contDiff_hasCompactSupport hφ_sm hφ_cpt with ⟨C₂, hC₂, hbd⟩
  have hdom : IntegrableOn (fun h : Plane => C₂ * ‖h‖ ^ (2 - β)) (ball (0 : Plane) δ) volume :=
    (integrableOn_norm_rpow_ball hβ4).const_mul C₂
  have hcont : Continuous φ := hφ_sm.continuous
  refine hdom.mono' ?_ ?_
  · exact (((hcont.comp (continuous_const.add continuous_id)).add
      (hcont.comp (continuous_const.sub continuous_id))).sub continuous_const).aestronglyMeasurable.mul
      (continuous_norm.aemeasurable.pow_const _).aestronglyMeasurable |>.restrict
  · filter_upwards with h
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
    by_cases hh : h = 0
    · subst hh
      have hz : φ (x + 0) + φ (x - 0) - 2 * φ x = 0 := by simp; ring
      rw [hz, abs_zero, zero_mul, norm_zero]
      exact mul_nonneg hC₂ (Real.rpow_nonneg le_rfl _)
    · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr hh
      calc |φ (x + h) + φ (x - h) - 2 * φ x| * ‖h‖ ^ (-β)
          ≤ (C₂ * ‖h‖ ^ 2) * ‖h‖ ^ (-β) :=
            mul_le_mul_of_nonneg_right (hbd x h) (Real.rpow_nonneg hnp.le _)
        _ = C₂ * (‖h‖ ^ (2 : ℝ) * ‖h‖ ^ (-β)) := by rw [Real.rpow_two]; ring
        _ = C₂ * ‖h‖ ^ (2 - β) := by rw [← Real.rpow_add hnp, sub_eq_add_neg]

lemma continuous_Hphi {φ : Plane → ℝ} {δ β : ℝ}
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ) (hβ4 : β < 4) :
    Continuous (Hphi φ δ β) := by
  rcases exists_second_diff_bound_of_contDiff_hasCompactSupport hφ_sm hφ_cpt with ⟨C₂, hC₂, hbd⟩
  have hcont : Continuous φ := hφ_sm.continuous
  unfold Hphi
  apply continuous_const.mul
  rw [continuous_iff_continuousAt]
  intro x₀
  refine continuousAt_of_dominated
    (F := fun x h => (φ (x + h) + φ (x - h) - 2 * φ x) * ‖h‖ ^ (-β))
    (bound := fun h => C₂ * ‖h‖ ^ (2 - β)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      ((((hcont.comp (continuous_const.add continuous_id)).add
        (hcont.comp (continuous_const.sub continuous_id))).sub continuous_const).aestronglyMeasurable.mul
        (continuous_norm.aemeasurable.pow_const _).aestronglyMeasurable).restrict
  · exact Eventually.of_forall fun x => Eventually.of_forall fun h => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
      by_cases hh : h = 0
      · subst hh
        have hz : φ (x + 0) + φ (x - 0) - 2 * φ x = 0 := by simp; ring
        rw [hz, abs_zero, zero_mul, norm_zero]
        exact mul_nonneg hC₂ (Real.rpow_nonneg le_rfl _)
      · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr hh
        calc |φ (x + h) + φ (x - h) - 2 * φ x| * ‖h‖ ^ (-β)
            ≤ (C₂ * ‖h‖ ^ 2) * ‖h‖ ^ (-β) :=
              mul_le_mul_of_nonneg_right (hbd x h) (Real.rpow_nonneg hnp.le _)
          _ = C₂ * (‖h‖ ^ (2 : ℝ) * ‖h‖ ^ (-β)) := by rw [Real.rpow_two]; ring
          _ = C₂ * ‖h‖ ^ (2 - β) := by rw [← Real.rpow_add hnp, sub_eq_add_neg]
  · exact (integrableOn_norm_rpow_ball hβ4).const_mul C₂
  · filter_upwards with h
    exact ((((hcont.comp (continuous_id.add continuous_const)).add
      (hcont.comp (continuous_id.sub continuous_const))).sub
      (continuous_const.mul hcont)).mul continuous_const).continuousAt

lemma ann_diff_eq_second_diff {φ : Plane → ℝ} {ε δ β : ℝ}
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ)
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (x : Plane) :
    ∫ h in ann ε δ, (φ x - φ (x + h)) * ‖h‖ ^ (-β) =
      -(1 / 2 : ℝ) * ∫ h in ann ε δ, (φ (x + h) + φ (x - h) - 2 * φ x) * ‖h‖ ^ (-β) := by
  have hcont : Continuous φ := hφ_sm.continuous
  rcases exists_bound_of_continuous_hasCompactSupport hcont hφ_cpt with ⟨M, hM, hbd⟩
  have hvol : volume (ann ε δ) < (⊤ : ENNReal) :=
    lt_of_le_of_lt (measure_mono ann_subset_ball) measure_ball_lt_top
  have hint_shift : ∀ s : ℝ, IntegrableOn (fun h : Plane => (φ x - φ (x + s • h)) * ‖h‖ ^ (-β))
      (ann ε δ) volume := by
    intro s
    have hconst : IntegrableOn (fun _ : Plane => (2 * M) * ε ^ (-β)) (ann ε δ) volume :=
      integrableOn_const (hs := hvol.ne)
    refine hconst.mono' ?_ ?_
    · exact ((continuous_const.sub (hcont.comp (continuous_const.add
        (continuous_id.const_smul s)))).aestronglyMeasurable.mul
        (continuous_norm.aemeasurable.pow_const _).aestronglyMeasurable).restrict
    · filter_upwards [ae_restrict_mem (measurableSet_ann ε δ)] with h hh
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
      have h1 : |φ x - φ (x + s • h)| ≤ 2 * M := by
        have hx := hbd x; have hy := hbd (x + s • h)
        rw [Real.norm_eq_abs] at hx hy
        linarith [abs_sub (φ x) (φ (x + s • h))]
      have h2 : ‖h‖ ^ (-β) ≤ ε ^ (-β) := by
        rw [Real.rpow_neg (norm_nonneg h), Real.rpow_neg hε.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hε β)
          (Real.rpow_le_rpow hε.le hh.1.le hβ0)
      exact mul_le_mul h1 h2 (Real.rpow_nonneg (norm_nonneg h) _) (by linarith)
  have hint_p : IntegrableOn (fun h : Plane => (φ x - φ (x + h)) * ‖h‖ ^ (-β)) (ann ε δ) volume := by
    simpa using hint_shift 1
  have hint_m : IntegrableOn (fun h : Plane => (φ x - φ (x - h)) * ‖h‖ ^ (-β)) (ann ε δ) volume := by
    simpa [sub_eq_add_neg] using hint_shift (-1)
  have hsym : ∫ h in ann ε δ, (φ x - φ (x + h)) * ‖h‖ ^ (-β) =
      ∫ h in ann ε δ, (φ x - φ (x - h)) * ‖h‖ ^ (-β) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure Plane)
    have hcomp := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg Plane).measurableEmbedding
      (fun h : Plane => (φ x - φ (x + h)) * ‖h‖ ^ (-β)) (ann ε δ)
    rw [neg_preimage_ann] at hcomp
    simpa [sub_eq_add_neg, norm_neg] using hcomp.symm
  have hsum : ∫ h in ann ε δ, ((φ x - φ (x + h)) * ‖h‖ ^ (-β) + (φ x - φ (x - h)) * ‖h‖ ^ (-β)) =
      2 * ∫ h in ann ε δ, (φ x - φ (x + h)) * ‖h‖ ^ (-β) := by
    rw [integral_add hint_p hint_m, ← hsym]; ring
  have hneg : ∫ h in ann ε δ, (φ (x + h) + φ (x - h) - 2 * φ x) * ‖h‖ ^ (-β) =
      -(∫ h in ann ε δ, ((φ x - φ (x + h)) * ‖h‖ ^ (-β) + (φ x - φ (x - h)) * ‖h‖ ^ (-β))) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun (measurableSet_ann ε δ) fun h _ => ?_
    ring
  rw [hneg, hsum]; ring

lemma ann_diff_bound_and_tendsto {φ : Plane → ℝ} {δ β : ℝ}
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ∀ x : Plane,
        |∫ h in ann ε δ, (φ x - φ (x + h)) * ‖h‖ ^ (-β)| ≤ M) ∧
    (∀ x : Plane, Tendsto (fun ε : ℝ => ∫ h in ann ε δ, (φ x - φ (x + h)) * ‖h‖ ^ (-β))
        (𝓝[>] 0) (𝓝 (Hphi φ δ β x))) := by
  rcases exists_second_diff_bound_of_contDiff_hasCompactSupport hφ_sm hφ_cpt with ⟨C₂, hC₂, hbd⟩
  have hK_int : IntegrableOn (fun h : Plane => ‖h‖ ^ (2 - β)) (ball (0 : Plane) δ) volume :=
    integrableOn_norm_rpow_ball hβ4
  let K : ℝ := ∫ h in ball (0 : Plane) δ, ‖h‖ ^ (2 - β)
  have hK_nonneg : 0 ≤ K := setIntegral_nonneg measurableSet_ball fun h _ =>
    Real.rpow_nonneg (norm_nonneg h) _
  have hpt_bd : ∀ x h : Plane, ‖(φ (x + h) + φ (x - h) - 2 * φ x) * ‖h‖ ^ (-β)‖ ≤
      C₂ * ‖h‖ ^ (2 - β) := by
    intro x h
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
    by_cases hh : h = 0
    · subst hh
      have hz : φ (x + 0) + φ (x - 0) - 2 * φ x = 0 := by simp; ring
      rw [hz, abs_zero, zero_mul, norm_zero]
      exact mul_nonneg hC₂ (Real.rpow_nonneg le_rfl _)
    · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr hh
      calc |φ (x + h) + φ (x - h) - 2 * φ x| * ‖h‖ ^ (-β)
          ≤ (C₂ * ‖h‖ ^ 2) * ‖h‖ ^ (-β) :=
            mul_le_mul_of_nonneg_right (hbd x h) (Real.rpow_nonneg hnp.le _)
        _ = C₂ * (‖h‖ ^ (2 : ℝ) * ‖h‖ ^ (-β)) := by rw [Real.rpow_two]; ring
        _ = C₂ * ‖h‖ ^ (2 - β) := by rw [← Real.rpow_add hnp, sub_eq_add_neg]
  constructor
  · refine ⟨(1 / 2 : ℝ) * (C₂ * K), by positivity, fun ε hε x => ?_⟩
    rw [ann_diff_eq_second_diff hφ_sm hφ_cpt hε hβ0 x, abs_mul,
      abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc |∫ h in ann ε δ, (φ (x + h) + φ (x - h) - 2 * φ x) * ‖h‖ ^ (-β)|
        = ‖∫ h in ann ε δ, (φ (x + h) + φ (x - h) - 2 * φ x) * ‖h‖ ^ (-β)‖ := rfl
      _ ≤ ∫ h in ann ε δ, ‖(φ (x + h) + φ (x - h) - 2 * φ x) * ‖h‖ ^ (-β)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ h in ann ε δ, C₂ * ‖h‖ ^ (2 - β) := by
          apply setIntegral_mono_on
          · exact ((integrableOn_second_diff_rpow hφ_sm hφ_cpt hβ4 x).mono_set ann_subset_ball).norm
          · exact IntegrableOn.mono_set (hK_int.const_mul C₂) ann_subset_ball
          · exact measurableSet_ann ε δ
          · intro h _; exact hpt_bd x h
      _ ≤ ∫ h in ball (0 : Plane) δ, C₂ * ‖h‖ ^ (2 - β) :=
          setIntegral_mono_set (hK_int.const_mul C₂)
            (ae_of_all _ fun h => mul_nonneg hC₂ (Real.rpow_nonneg (norm_nonneg h) _))
            (Eventually.of_forall ann_subset_ball)
      _ = C₂ * K := integral_const_mul _ _
  · intro x
    have hEq : (fun ε : ℝ => ∫ h in ann ε δ, (φ x - φ (x + h)) * ‖h‖ ^ (-β)) =ᶠ[𝓝[>] 0]
        (fun ε : ℝ => -(1 / 2 : ℝ) *
          ∫ h in ball (0 : Plane) δ,
            (ann ε δ).indicator (fun h => (φ (x + h) + φ (x - h) - 2 * φ x) * ‖h‖ ^ (-β)) h) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [ann_diff_eq_second_diff hφ_sm hφ_cpt hε hβ0 x]
      congr 1
      rw [setIntegral_indicator (measurableSet_ann ε δ), inter_eq_right.mpr ann_subset_ball]
    refine (Tendsto.congr' hEq.symm ?_)
    unfold Hphi
    apply Tendsto.const_mul
    refine tendsto_integral_filter_of_dominated_convergence
      (fun h => C₂ * ‖h‖ ^ (2 - β)) ?_ ?_ (hK_int.const_mul C₂) ?_
    · exact Eventually.of_forall fun ε =>
        ((integrableOn_second_diff_rpow hφ_sm hφ_cpt hβ4 x).aestronglyMeasurable.indicator
          (measurableSet_ann ε δ))
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun h => by
        by_cases hh : h ∈ ann ε δ
        · rw [indicator_of_mem hh]; exact hpt_bd x h
        · rw [indicator_of_notMem hh, norm_zero]
          exact mul_nonneg hC₂ (Real.rpow_nonneg (norm_nonneg h) _)
    · have hne0 : ∀ᵐ h : Plane ∂volume.restrict (ball (0 : Plane) δ), h ≠ 0 := by
        rw [ae_iff]
        have hsub : {h : Plane | ¬h ≠ 0} = {(0 : Plane)} := by ext h; simp
        rw [hsub]
        exact le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans (by simp))
      filter_upwards [ae_restrict_mem measurableSet_ball, hne0] with h hball h0
      have hnp : 0 < ‖h‖ := norm_pos_iff.mpr h0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hnp] with ε hε
      have hmem : h ∈ ann ε δ := ⟨hε.2, mem_ball_zero_iff.mp hball⟩
      rw [indicator_of_mem hmem]

/-! ### Section 4A: Product/shear helpers, Cauchy-Schwarz, and `L¹ ∩ L²` estimates -/

lemma cauchy_schwarz_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ ∧
      (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hfg : Integrable (fun x => f x * g x) μ := by
    refine ((hf2.add hg2).div_const 2).mono' (hfm.mul hgm) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    change |f x| * |g x| ≤ (f x ^ 2 + g x ^ 2) / 2
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]
  refine ⟨hfg, ?_⟩
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, g x ^ 2 ∂μ
  set C := ∫ x, f x * g x ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * C + B := by
    intro t
    have h1 : Integrable (fun x => t ^ 2 * f x ^ 2) μ := hf2.const_mul _
    have h2 : Integrable (fun x => 2 * t * (f x * g x)) μ := hfg.const_mul _
    have h12 : Integrable (fun x => t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) μ := h1.add h2
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : ∫ x, (t * f x + g x) ^ 2 ∂μ = t ^ 2 * A + 2 * t * C + B := by
      have heq : (fun x => (t * f x + g x) ^ 2) =
          (fun x => (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) + g x ^ 2) := by
        ext x; ring
      rw [heq, integral_add h12 hg2, integral_add h1 h2,
        integral_const_mul, integral_const_mul]
    linarith
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  rcases hA.eq_or_lt with hA0 | hApos
  · have hC0 : C = 0 := by
      by_contra hCne
      have hq := hquad (-(B + 1) / (2 * C))
      rw [← hA0, mul_zero, zero_add] at hq
      have hsimp : 2 * (-(B + 1) / (2 * C)) * C + B = -1 := by
        field_simp [hCne]; ring
      linarith
    rw [hC0, zero_pow two_ne_zero, ← hA0, zero_mul]
  · have hq := hquad (-C / A)
    have hsimp : (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = (A * B - C ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hq
    rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

noncomputable def shearAdd : Plane × Plane ≃ᵐ Plane × Plane :=
  MeasurableEquiv.shearAddRight Plane

lemma measurePreserving_shearAdd :
    MeasurePreserving shearAdd (volume : Measure (Plane × Plane)) volume :=
  measurePreserving_prod_add volume volume

lemma measure_diagonal_zero :
    (volume : Measure (Plane × Plane)) {p : Plane × Plane | p.1 = p.2} = 0 := by
  have hpre : shearAdd ⁻¹' {p : Plane × Plane | p.1 = p.2} = univ ×ˢ {(0 : Plane)} := by
    ext ⟨x, h⟩
    simp [shearAdd, MeasurableEquiv.shearAddRight]
  have hvol := measurePreserving_shearAdd.measure_preimage_emb shearAdd.measurableEmbedding
    {p : Plane × Plane | p.1 = p.2}
  rw [← hvol, hpre, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma measurableSet_interactionPairs {Ω : Set Plane} (hΩ : MeasurableSet Ω) (δ : ℝ) :
    MeasurableSet (interactionPairs Ω δ) := by
  have hdist : MeasurableSet {p : Plane × Plane | dist p.1 p.2 < δ} :=
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  have hmem : MeasurableSet {p : Plane × Plane | p.1 ∈ Ω ∨ p.2 ∈ Ω} :=
    (hΩ.preimage measurable_fst).union (hΩ.preimage measurable_snd)
  exact hdist.inter hmem

lemma integrableOn_norm_rpow_interactionPairs {Ω : Set Plane} {δ β : ℝ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hβ4 : β < 4) :
    IntegrableOn (fun p : Plane × Plane => ‖p.1 - p.2‖ ^ (2 - β))
      (interactionPairs Ω δ) volume := by
  let S1 : Set (Plane × Plane) := {p | p.1 ∈ Ω ∧ dist p.1 p.2 < δ}
  let S2 : Set (Plane × Plane) := {p | p.2 ∈ Ω ∧ dist p.1 p.2 < δ}
  have hunion : interactionPairs Ω δ = S1 ∪ S2 := by
    ext p
    simp only [interactionPairs, OMA.S_arxiv_2507_05034.interactionPairs, S1, S2,
      mem_union, mem_ofPred_eq]
    tauto
  have hS1_pre : shearAdd ⁻¹' S1 = Ω ×ˢ ball (0 : Plane) δ := by
    ext ⟨x, h⟩
    simp [S1, shearAdd, MeasurableEquiv.shearAddRight, dist_eq_norm]
  have hS1_int : IntegrableOn (fun p : Plane × Plane => ‖p.1 - p.2‖ ^ (2 - β)) S1 volume := by
    rw [← (measurePreserving_shearAdd.integrableOn_comp_preimage shearAdd.measurableEmbedding)]
    rw [hS1_pre]
    have hcomp : IntegrableOn (fun p : Plane × Plane => (1 : ℝ) * ‖p.2‖ ^ (2 - β))
        (Ω ×ˢ ball (0 : Plane) δ) (volume.prod volume) := by
      have h1 : IntegrableOn (fun _ : Plane => (1 : ℝ)) Ω volume :=
        integrableOn_const (hs := hΩ_bdd.measure_lt_top.ne)
      have h2 : IntegrableOn (fun h : Plane => ‖h‖ ^ (2 - β)) (ball (0 : Plane) δ) volume :=
        integrableOn_norm_rpow_ball hβ4
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact h1.mul_prod h2
    rw [Measure.volume_eq_prod]
    refine hcomp.congr_fun (fun p _ => ?_) (hΩ_meas.prod measurableSet_ball)
    simp [shearAdd, MeasurableEquiv.shearAddRight]
  have hS2_int : IntegrableOn (fun p : Plane × Plane => ‖p.1 - p.2‖ ^ (2 - β)) S2 volume := by
    have hpre : Prod.swap ⁻¹' S1 = S2 := by
      ext p; simp [S1, S2, dist_comm]
    have hmp : MeasurePreserving (Prod.swap : Plane × Plane → Plane × Plane) volume volume := by
      rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
    have h1 := (hmp.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding).mpr hS1_int
    rw [hpre] at h1
    refine h1.congr_fun (fun p _ => ?_)
      ((hΩ_meas.preimage measurable_snd).inter
        (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet)
    simp [norm_sub_rev]
  rw [hunion]
  exact hS1_int.union hS2_int

lemma fourier_ofReal_re {f : Plane → ℝ} (hf : Integrable f volume) (ξ : Plane) :
    (𝓕 (fun x : Plane => (f x : ℂ)) ξ).re =
      ∫ x : Plane, f x * Real.cos (2 * Real.pi * ⟪x, ξ⟫) := by
  rw [Real.fourier_eq']
  have hint : Integrable (fun x : Plane => Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) • (f x : ℂ)) volume := by
    refine hf.norm.mono' ?_ ?_
    · have hcont : Continuous (fun x : Plane => Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
      exact hcont.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    · filter_upwards with x
      rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hre := Complex.reCLM.integral_comp_comm hint
  change Complex.reCLM (∫ x : Plane, Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) • (f x : ℂ)) = _
  rw [← hre]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Complex.reCLM_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
  have hcos : Real.cos (-2 * Real.pi * ⟪x, ξ⟫) = Real.cos (2 * Real.pi * ⟪x, ξ⟫) := by
    rw [show -2 * Real.pi * ⟪x, ξ⟫ = -(2 * Real.pi * ⟪x, ξ⟫) by ring, Real.cos_neg]
  rw [hcos, mul_comm]

lemma fourier_ofReal_im {f : Plane → ℝ} (hf : Integrable f volume) (ξ : Plane) :
    (𝓕 (fun x : Plane => (f x : ℂ)) ξ).im =
      ∫ x : Plane, f x * (-Real.sin (2 * Real.pi * ⟪x, ξ⟫)) := by
  rw [Real.fourier_eq']
  have hint : Integrable (fun x : Plane => Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) • (f x : ℂ)) volume := by
    refine hf.norm.mono' ?_ ?_
    · have hcont : Continuous (fun x : Plane => Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
      exact hcont.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    · filter_upwards with x
      rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have him := Complex.imCLM.integral_comp_comm hint
  change Complex.imCLM (∫ x : Plane, Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) • (f x : ℂ)) = _
  rw [← him]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Complex.imCLM_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_add, Complex.exp_ofReal_mul_I_im]
  have hsin : Real.sin (-2 * Real.pi * ⟪x, ξ⟫) = -Real.sin (2 * Real.pi * ⟪x, ξ⟫) := by
    rw [show -2 * Real.pi * ⟪x, ξ⟫ = -(2 * Real.pi * ⟪x, ξ⟫) by ring, Real.sin_neg]
  rw [hsin, mul_comm]

lemma dist_ge_of_notMem_of_mem_closedBall {Ω : Set Plane} {x₀ : Plane} {r : ℝ}
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) {x y : Plane}
    (hx : x ∉ Ω) (hy : y ∈ closedBall x₀ (2 * r)) : r ≤ ‖x - y‖ := by
  by_contra hlt
  push Not at hlt
  have hmem : x ∈ closedBall x₀ (3 * r) := by
    rw [mem_closedBall] at hy ⊢
    have htri := dist_triangle x y x₀
    rw [dist_eq_norm x y] at htri
    linarith
  exact hx (hball3 hmem)

lemma isBounded_union_collar {Ω : Set Plane} (hΩ_bdd : Bornology.IsBounded Ω) {δ : ℝ} (hδ : 0 < δ) :
    Bornology.IsBounded (Ω ∪ collar Ω δ) := by
  rcases hΩ_bdd.subset_closedBall (0 : Plane) with ⟨R, hR⟩
  refine (isBounded_closedBall (x := (0 : Plane)) (r := R + δ)).subset ?_
  rintro y (hy | ⟨_, x, hx, hxy⟩)
  · have := hR hy
    rw [mem_closedBall] at this ⊢; linarith
  · have := hR hx
    rw [mem_closedBall] at this ⊢
    have htri := dist_triangle y x 0
    rw [dist_comm] at hxy
    linarith

lemma aestronglyMeasurable_u_add {Ω : Set Plane} {δ : ℝ} {u : Plane → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Ω ∪ collar Ω δ))) :
    AEStronglyMeasurable (fun p : Plane × Plane => u (p.1 + p.2))
      (volume.restrict (Ω ×ˢ ball (0 : Plane) δ)) := by
  have hqmp : Measure.QuasiMeasurePreserving (fun p : Plane × Plane => p.1 + p.2)
      (volume.restrict (Ω ×ˢ ball (0 : Plane) δ)) (volume.restrict (Ω ∪ collar Ω δ)) := by
    refine ⟨measurable_add, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
    rw [Measure.restrict_apply hs] at h0
    rw [Measure.map_apply measurable_add hs, Measure.restrict_apply (measurable_add hs)]
    have hsub : (fun p : Plane × Plane => p.1 + p.2) ⁻¹' s ∩ (Ω ×ˢ ball (0 : Plane) δ) ⊆
        shearAdd ⁻¹' (Ω ×ˢ (s ∩ (Ω ∪ collar Ω δ))) := by
      rintro ⟨x, h⟩ ⟨hxs, hxΩ, hh⟩
      refine ⟨hxΩ, hxs, ?_⟩
      by_cases hmem : x + h ∈ Ω
      · exact Or.inl hmem
      · refine Or.inr ⟨hmem, x, hxΩ, ?_⟩
        rw [dist_eq_norm]
        change ‖x - (x + h)‖ ≤ δ
        have : x - (x + h) = -h := by abel
        rw [this, norm_neg]
        exact (mem_ball_zero_iff.mp hh).le
    have hvol0 : (volume : Measure (Plane × Plane)) (shearAdd ⁻¹' (Ω ×ˢ (s ∩ (Ω ∪ collar Ω δ)))) = 0 := by
      rw [measurePreserving_shearAdd.measure_preimage_emb shearAdd.measurableEmbedding,
        Measure.volume_eq_prod, Measure.prod_prod, h0, mul_zero]
    exact measure_mono_null hsub hvol0
  exact hu_meas.comp_quasiMeasurePreserving hqmp

lemma aestronglyMeasurable_u_fst_snd_interactionPairs {Ω : Set Plane} {δ : ℝ} {u : Plane → ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hδ : 0 < δ)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Ω ∪ collar Ω δ))) :
    AEStronglyMeasurable (fun p : Plane × Plane => u p.1) (volume.restrict (interactionPairs Ω δ)) ∧
    AEStronglyMeasurable (fun p : Plane × Plane => u p.2) (volume.restrict (interactionPairs Ω δ)) := by
  have hsub_prod : interactionPairs Ω δ ⊆ (Ω ∪ collar Ω δ) ×ˢ (Ω ∪ collar Ω δ) := by
    rintro ⟨x, y⟩ ⟨hxy, hx | hy⟩
    · refine ⟨Or.inl hx, ?_⟩
      by_cases hy : y ∈ Ω
      · exact Or.inl hy
      · exact Or.inr ⟨hy, x, hx, hxy.le⟩
    · refine ⟨?_, Or.inl hy⟩
      by_cases hx : x ∈ Ω
      · exact Or.inl hx
      · exact Or.inr ⟨hx, y, hy, by simpa [dist_comm] using hxy.le⟩
  have hfin : volume (Ω ∪ collar Ω δ) < (⊤ : ENNReal) :=
    (isBounded_union_collar hΩ_bdd hδ).measure_lt_top
  constructor
  · have hqmp : Measure.QuasiMeasurePreserving (Prod.fst : Plane × Plane → Plane)
        (volume.restrict (interactionPairs Ω δ)) (volume.restrict (Ω ∪ collar Ω δ)) := by
      refine ⟨measurable_fst, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
      rw [Measure.restrict_apply hs] at h0
      rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
      have hsub : Prod.fst ⁻¹' s ∩ interactionPairs Ω δ ⊆
          (s ∩ (Ω ∪ collar Ω δ)) ×ˢ (Ω ∪ collar Ω δ) := by
        rintro p ⟨hps, hp⟩
        exact ⟨⟨hps, (hsub_prod hp).1⟩, (hsub_prod hp).2⟩
      refine measure_mono_null hsub ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod, h0, zero_mul]
    exact hu_meas.comp_quasiMeasurePreserving hqmp
  · have hqmp : Measure.QuasiMeasurePreserving (Prod.snd : Plane × Plane → Plane)
        (volume.restrict (interactionPairs Ω δ)) (volume.restrict (Ω ∪ collar Ω δ)) := by
      refine ⟨measurable_snd, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
      rw [Measure.restrict_apply hs] at h0
      rw [Measure.map_apply measurable_snd hs, Measure.restrict_apply (measurable_snd hs)]
      have hsub : Prod.snd ⁻¹' s ∩ interactionPairs Ω δ ⊆
          (Ω ∪ collar Ω δ) ×ˢ (s ∩ (Ω ∪ collar Ω δ)) := by
        rintro p ⟨hps, hp⟩
        exact ⟨(hsub_prod hp).1, ⟨hps, (hsub_prod hp).2⟩⟩
      refine measure_mono_null hsub ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod, h0, mul_zero]
    exact hu_meas.comp_quasiMeasurePreserving hqmp

/-! ### Section 4B: Local cutoff functions `locW`, `locG1`, `locG2A`, `locG2B`, `locG2C` in `L¹ ∩ L²` -/

noncomputable def localBump (x₀ : Plane) {r : ℝ} (hr : 0 < r) : ContDiffBump x₀ :=
  ⟨r, 2 * r, hr, by linarith⟩

noncomputable def locW (φ u : Plane → ℝ) (x : Plane) : ℝ := φ x * u x

noncomputable def locG1 (Ω : Set Plane) (f φ : Plane → ℝ) (x : Plane) : ℝ :=
  Ω.indicator (fun x => -(f x * φ x)) x

noncomputable def locG2A (Ω : Set Plane) (δ β : ℝ) (u φ : Plane → ℝ) (x : Plane) : ℝ :=
  Ω.indicator (fun x => ∫ h in ball (0 : Plane) δ,
    (u (x + h) - u x) * (φ x - φ (x + h)) * ‖h‖ ^ (-β)) x

noncomputable def locG2B (Ω : Set Plane) (δ β : ℝ) (u φ : Plane → ℝ) (x : Plane) : ℝ :=
  Ω.indicator (fun x => u x * Hphi φ δ β x) x

noncomputable def locG2C (Ω : Set Plane) (δ β : ℝ) (u φ : Plane → ℝ) (x : Plane) : ℝ :=
  Ωᶜ.indicator (fun x => ∫ h in ball (0 : Plane) δ,
    (-(locW φ u (x + h))) * ‖h‖ ^ (-β)) x

noncomputable def locG (Ω : Set Plane) (δ β : ℝ) (f u φ : Plane → ℝ) (x : Plane) : ℝ :=
  locG1 Ω f φ x + scalingConst δ β *
    (locG2A Ω δ β u φ x + locG2B Ω δ β u φ x + locG2C Ω δ β u φ x)

lemma memLp_and_integrable_indicator_mul {Ω : Set Plane} {u g : Plane → ℝ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hu : MemLp u 2 (volume.restrict Ω)) (hg_cont : Continuous g)
    (M : ℝ) (hg_bd : ∀ x : Plane, |g x| ≤ M) :
    MemLp (Ω.indicator (fun x => u x * g x)) 2 volume ∧
    Integrable (Ω.indicator (fun x => u x * g x)) volume := by
  have hmeas_Ω : AEStronglyMeasurable (fun x => u x * g x) (volume.restrict Ω) :=
    hu.aestronglyMeasurable.mul hg_cont.aestronglyMeasurable
  have hsq_u : Integrable (fun x => u x ^ 2) (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  have hsq_prod : Integrable (fun x => (u x * g x) ^ 2) (volume.restrict Ω) := by
    refine (hsq_u.const_mul (M ^ 2)).mono' (hmeas_Ω.pow 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    have hg2 : g x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (g x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd x) 2
    nlinarith [sq_nonneg (u x)]
  have hmem_Ω : MemLp (fun x => u x * g x) 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq hmeas_Ω).mpr hsq_prod
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_bdd.measure_lt_top⟩
  have hint_Ω : Integrable (fun x => u x * g x) (volume.restrict Ω) :=
    hmem_Ω.integrable one_le_two
  have hint_all : Integrable (Ω.indicator (fun x => u x * g x)) volume :=
    (integrable_indicator_iff hΩ_meas).mpr hint_Ω
  have hsq_all : Integrable (fun x => (Ω.indicator (fun x => u x * g x) x) ^ 2) volume := by
    have heq : (fun x => (Ω.indicator (fun x => u x * g x) x) ^ 2) =
        Ω.indicator (fun x => (u x * g x) ^ 2) := by
      ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    rw [heq, integrable_indicator_iff hΩ_meas]
    exact hsq_prod
  exact ⟨(memLp_two_iff_integrable_sq hint_all.aestronglyMeasurable).mpr hsq_all, hint_all⟩

lemma locW_eq_indicator {Ω : Set Plane} {x₀ : Plane} {r : ℝ} (hr : 0 < r)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) (u : Plane → ℝ) :
    locW (localBump x₀ hr) u = Ω.indicator (fun x => u x * localBump x₀ hr x) := by
  ext x
  by_cases hx : x ∈ Ω
  · simp [locW, hx, mul_comm]
  · have hnot : x ∉ tsupport (localBump x₀ hr : Plane → ℝ) := by
      rw [(localBump x₀ hr).tsupport_eq]
      intro hmem
      have hsub : closedBall x₀ (2 * r) ⊆ closedBall x₀ (3 * r) :=
        closedBall_subset_closedBall (by linarith)
      exact hx (hball3 (hsub hmem))
    have hz : (localBump x₀ hr : Plane → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [locW, hx, hz]

lemma locW_memLp_and_integrable {Ω : Set Plane} {x₀ : Plane} {r : ℝ} (hr : 0 < r)
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) {u : Plane → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) :
    MemLp (locW (localBump x₀ hr) u) 2 volume ∧
    Integrable (locW (localBump x₀ hr) u) volume := by
  rw [locW_eq_indicator hr hball3 u]
  exact memLp_and_integrable_indicator_mul hΩ_meas hΩ_bdd hu (localBump x₀ hr).continuous
    1 fun x => by
      rw [abs_of_nonneg (localBump x₀ hr).nonneg]
      exact (localBump x₀ hr).le_one

lemma locG1_memLp_and_integrable {Ω : Set Plane} {x₀ : Plane} {r : ℝ} (hr : 0 < r)
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {f : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (locG1 Ω f (localBump x₀ hr)) 2 volume ∧
    Integrable (locG1 Ω f (localBump x₀ hr)) volume := by
  have heq : locG1 Ω f (localBump x₀ hr) =
      Ω.indicator (fun x => f x * (-(localBump x₀ hr x))) := by
    ext x; by_cases hx : x ∈ Ω <;> simp [locG1, hx]
  rw [heq]
  exact memLp_and_integrable_indicator_mul hΩ_meas hΩ_bdd hf (localBump x₀ hr).continuous.neg
    1 fun x => by
      rw [abs_neg, abs_of_nonneg (localBump x₀ hr).nonneg]
      exact (localBump x₀ hr).le_one

lemma Hphi_bound {φ : Plane → ℝ} {δ β : ℝ}
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ) (hβ4 : β < 4) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Plane, |Hphi φ δ β x| ≤ M := by
  rcases exists_second_diff_bound_of_contDiff_hasCompactSupport hφ_sm hφ_cpt with ⟨C₂, hC₂, hbd⟩
  have hK_int : IntegrableOn (fun h : Plane => ‖h‖ ^ (2 - β)) (ball (0 : Plane) δ) volume :=
    integrableOn_norm_rpow_ball hβ4
  let K : ℝ := ∫ h in ball (0 : Plane) δ, ‖h‖ ^ (2 - β)
  have hK_nn : 0 ≤ K := setIntegral_nonneg measurableSet_ball fun h _ =>
    Real.rpow_nonneg (norm_nonneg h) _
  refine ⟨(1 / 2 : ℝ) * (C₂ * K), by positivity, fun x => ?_⟩
  unfold Hphi
  rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc |∫ h in ball (0 : Plane) δ, (φ (x + h) + φ (x - h) - 2 * φ x) * ‖h‖ ^ (-β)|
      = ‖∫ h in ball (0 : Plane) δ, (φ (x + h) + φ (x - h) - 2 * φ x) * ‖h‖ ^ (-β)‖ := rfl
    _ ≤ ∫ h in ball (0 : Plane) δ, ‖(φ (x + h) + φ (x - h) - 2 * φ x) * ‖h‖ ^ (-β)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ h in ball (0 : Plane) δ, C₂ * ‖h‖ ^ (2 - β) := by
        apply setIntegral_mono_on (integrableOn_second_diff_rpow hφ_sm hφ_cpt hβ4 x).norm
          (hK_int.const_mul C₂) measurableSet_ball
        intro h _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
        by_cases hh : h = 0
        · subst hh
          have hz : φ (x + 0) + φ (x - 0) - 2 * φ x = 0 := by simp; ring
          rw [hz, abs_zero, zero_mul, norm_zero]
          exact mul_nonneg hC₂ (Real.rpow_nonneg le_rfl _)
        · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr hh
          calc |φ (x + h) + φ (x - h) - 2 * φ x| * ‖h‖ ^ (-β)
              ≤ (C₂ * ‖h‖ ^ 2) * ‖h‖ ^ (-β) :=
                mul_le_mul_of_nonneg_right (hbd x h) (Real.rpow_nonneg hnp.le _)
            _ = C₂ * (‖h‖ ^ (2 : ℝ) * ‖h‖ ^ (-β)) := by rw [Real.rpow_two]; ring
            _ = C₂ * ‖h‖ ^ (2 - β) := by rw [← Real.rpow_add hnp, sub_eq_add_neg]
    _ = C₂ * K := integral_const_mul _ _

lemma locG2B_memLp_and_integrable {Ω : Set Plane} {δ β : ℝ} {φ u : Plane → ℝ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ) (hβ4 : β < 4)
    (hu : MemLp u 2 (volume.restrict Ω)) :
    MemLp (locG2B Ω δ β u φ) 2 volume ∧
    Integrable (locG2B Ω δ β u φ) volume := by
  rcases Hphi_bound (δ := δ) hφ_sm hφ_cpt hβ4 with ⟨M, _, hbd⟩
  exact memLp_and_integrable_indicator_mul hΩ_meas hΩ_bdd hu (continuous_Hphi hφ_sm hφ_cpt hβ4)
    M hbd

lemma integrableOn_energy_shear {Ω : Set Plane} {δ β : ℝ} {u : Plane → ℝ}
    (hΩ_meas : MeasurableSet Ω)
    (hen : Integrable (fun p : Plane × Plane => (u p.1 - u p.2) ^ 2 * ‖p.1 - p.2‖ ^ (-β))
      (volume.restrict (interactionPairs Ω δ))) :
    IntegrableOn (fun p : Plane × Plane => (u (p.1 + p.2) - u p.1) ^ 2 * ‖p.2‖ ^ (-β))
      (Ω ×ˢ ball (0 : Plane) δ) volume := by
  let S1 : Set (Plane × Plane) := {p | p.1 ∈ Ω ∧ dist p.1 p.2 < δ}
  have hS1_sub : S1 ⊆ interactionPairs Ω δ := fun p hp => ⟨hp.2, Or.inl hp.1⟩
  have hS1_int : IntegrableOn (fun p : Plane × Plane => (u p.1 - u p.2) ^ 2 * ‖p.1 - p.2‖ ^ (-β))
      S1 volume := IntegrableOn.mono_set hen hS1_sub
  have hS1_pre : shearAdd ⁻¹' S1 = Ω ×ˢ ball (0 : Plane) δ := by
    ext ⟨x, h⟩; simp [S1, shearAdd, MeasurableEquiv.shearAddRight, dist_eq_norm]
  have hcomp := (measurePreserving_shearAdd.integrableOn_comp_preimage
    shearAdd.measurableEmbedding).mpr hS1_int
  rw [hS1_pre] at hcomp
  refine hcomp.congr_fun (fun p _ => ?_) (hΩ_meas.prod measurableSet_ball)
  simp only [Function.comp_apply, shearAdd, MeasurableEquiv.shearAddRight]
  have h1 : (p.1 - (p.1 + p.2)) = -p.2 := by abel
  have h2 : (u p.1 - u (p.1 + p.2)) ^ 2 = (u (p.1 + p.2) - u p.1) ^ 2 := by ring
  change (u p.1 - u (p.1 + p.2)) ^ 2 * ‖p.1 - (p.1 + p.2)‖ ^ (-β) = _
  rw [h1, norm_neg, h2]

lemma integrableOn_F2A_prod {Ω : Set Plane} {δ β : ℝ} {u φ : Plane → ℝ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hβ4 : β < 4)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Ω ∪ collar Ω δ)))
    (hu_L2 : MemLp u 2 (volume.restrict Ω))
    (hen : Integrable (fun p : Plane × Plane => (u p.1 - u p.2) ^ 2 * ‖p.1 - p.2‖ ^ (-β))
      (volume.restrict (interactionPairs Ω δ))) :
    IntegrableOn (fun p : Plane × Plane =>
        (u (p.1 + p.2) - u p.1) * (φ p.1 - φ (p.1 + p.2)) * ‖p.2‖ ^ (-β))
      (Ω ×ˢ ball (0 : Plane) δ) volume := by
  rcases exists_lipschitz_of_contDiff_hasCompactSupport hφ_sm hφ_cpt with ⟨L, hL, hlip⟩
  have h_en : IntegrableOn (fun p : Plane × Plane => (u (p.1 + p.2) - u p.1) ^ 2 * ‖p.2‖ ^ (-β))
      (Ω ×ˢ ball (0 : Plane) δ) volume := integrableOn_energy_shear hΩ_meas hen
  have h_rpow : IntegrableOn (fun p : Plane × Plane => ‖p.2‖ ^ (2 - β))
      (Ω ×ˢ ball (0 : Plane) δ) volume := by
    have h1 : IntegrableOn (fun _ : Plane => (1 : ℝ)) Ω volume :=
      integrableOn_const (hs := hΩ_bdd.measure_lt_top.ne)
    have h2 : IntegrableOn (fun h : Plane => ‖h‖ ^ (2 - β)) (ball (0 : Plane) δ) volume :=
      integrableOn_norm_rpow_ball hβ4
    have hmul : Integrable (fun p : Plane × Plane => (1 : ℝ) * ‖p.2‖ ^ (2 - β))
        ((volume.restrict Ω).prod (volume.restrict (ball (0 : Plane) δ))) := h1.mul_prod h2
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hmul
    simpa [IntegrableOn] using hmul
  have hu1_meas : AEStronglyMeasurable (fun p : Plane × Plane => u p.1)
      (volume.restrict (Ω ×ˢ ball (0 : Plane) δ)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hu_L2.aestronglyMeasurable.comp_fst
  have hu2_meas : AEStronglyMeasurable (fun p : Plane × Plane => u (p.1 + p.2))
      (volume.restrict (Ω ×ˢ ball (0 : Plane) δ)) :=
    aestronglyMeasurable_u_add hu_meas
  have hφ_meas : AEStronglyMeasurable (fun p : Plane × Plane => φ p.1 - φ (p.1 + p.2))
      (volume.restrict (Ω ×ˢ ball (0 : Plane) δ)) :=
    ((hφ_sm.continuous.comp continuous_fst).sub
      (hφ_sm.continuous.comp (continuous_fst.add continuous_snd))).aestronglyMeasurable
  have hrpow_meas : AEStronglyMeasurable (fun p : Plane × Plane => ‖p.2‖ ^ (-β))
      (volume.restrict (Ω ×ˢ ball (0 : Plane) δ)) :=
    ((continuous_norm.comp continuous_snd).aemeasurable.pow_const _).aestronglyMeasurable
  have hdom : IntegrableOn (fun p : Plane × Plane =>
      (L / 2) * ((u (p.1 + p.2) - u p.1) ^ 2 * ‖p.2‖ ^ (-β) + ‖p.2‖ ^ (2 - β)))
      (Ω ×ˢ ball (0 : Plane) δ) volume := (h_en.add h_rpow).const_mul (L / 2)
  refine hdom.mono' (((hu2_meas.sub hu1_meas).mul hφ_meas).mul hrpow_meas) ?_
  filter_upwards with ⟨x, h⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
  by_cases hh : h = 0
  · subst hh
    simp only [add_zero, sub_self, abs_zero, mul_zero, zero_mul, norm_zero]
    exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg le_rfl _)) (Real.rpow_nonneg le_rfl _))
  · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have hlip_h : |φ x - φ (x + h)| ≤ L * ‖h‖ := by
      have := hlip x (x + h)
      have heq : x - (x + h) = -h := by abel
      rwa [heq, norm_neg] at this
    set a := |u (x + h) - u x| * ‖h‖ ^ (-β / 2)
    set b := ‖h‖ ^ ((2 - β) / 2)
    have hab : |u (x + h) - u x| * (L * ‖h‖) * ‖h‖ ^ (-β) = L * (a * b) := by
      have hrp : ‖h‖ * ‖h‖ ^ (-β) = ‖h‖ ^ (-β / 2) * ‖h‖ ^ ((2 - β) / 2) := by
        nth_rw 1 [← Real.rpow_one ‖h‖]
        rw [← Real.rpow_add hnp, ← Real.rpow_add hnp]
        congr 1; ring
      dsimp only [a, b]
      calc |u (x + h) - u x| * (L * ‖h‖) * ‖h‖ ^ (-β)
          = L * (|u (x + h) - u x| * (‖h‖ * ‖h‖ ^ (-β))) := by ring
        _ = L * (|u (x + h) - u x| * (‖h‖ ^ (-β / 2) * ‖h‖ ^ ((2 - β) / 2))) := by rw [hrp]
        _ = L * (|u (x + h) - u x| * ‖h‖ ^ (-β / 2) * ‖h‖ ^ ((2 - β) / 2)) := by ring
    have ha2 : a ^ 2 = (u (x + h) - u x) ^ 2 * ‖h‖ ^ (-β) := by
      dsimp only [a]
      rw [mul_pow, sq_abs, ← Real.rpow_natCast (‖h‖ ^ (-β / 2)) 2,
        ← Real.rpow_mul hnp.le]
      congr 2; push_cast; ring
    have hb2 : b ^ 2 = ‖h‖ ^ (2 - β) := by
      dsimp only [b]
      rw [← Real.rpow_natCast (‖h‖ ^ ((2 - β) / 2)) 2, ← Real.rpow_mul hnp.le]
      congr 1; push_cast; ring
    calc |u (x + h) - u x| * |φ x - φ (x + h)| * ‖h‖ ^ (-β)
        ≤ |u (x + h) - u x| * (L * ‖h‖) * ‖h‖ ^ (-β) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlip_h (abs_nonneg _)) (Real.rpow_nonneg hnp.le _)
      _ = L * (a * b) := hab
      _ ≤ (L / 2) * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b), hL]
      _ = (L / 2) * ((u (x + h) - u x) ^ 2 * ‖h‖ ^ (-β) + ‖h‖ ^ (2 - β)) := by rw [ha2, hb2]

lemma locG2A_memLp_and_integrable {Ω : Set Plane} {δ β : ℝ} {u φ : Plane → ℝ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hβ4 : β < 4)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Ω ∪ collar Ω δ)))
    (hu_L2 : MemLp u 2 (volume.restrict Ω))
    (hen : Integrable (fun p : Plane × Plane => (u p.1 - u p.2) ^ 2 * ‖p.1 - p.2‖ ^ (-β))
      (volume.restrict (interactionPairs Ω δ))) :
    MemLp (locG2A Ω δ β u φ) 2 volume ∧
    Integrable (locG2A Ω δ β u φ) volume := by
  have hF2A := integrableOn_F2A_prod hΩ_meas hΩ_bdd hβ4 hφ_sm hφ_cpt hu_meas hu_L2 hen
  have hF2A_prod : Integrable (fun p : Plane × Plane =>
      (u (p.1 + p.2) - u p.1) * (φ p.1 - φ (p.1 + p.2)) * ‖p.2‖ ^ (-β))
      ((volume.restrict Ω).prod (volume.restrict (ball (0 : Plane) δ))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hint_Ω : IntegrableOn (fun x : Plane => ∫ h in ball (0 : Plane) δ,
      (u (x + h) - u x) * (φ x - φ (x + h)) * ‖h‖ ^ (-β)) Ω volume :=
    hF2A_prod.integral_prod_left
  have hint : Integrable (locG2A Ω δ β u φ) volume :=
    (integrable_indicator_iff hΩ_meas).mpr hint_Ω
  refine ⟨?_, hint⟩
  rw [memLp_two_iff_integrable_sq hint.aestronglyMeasurable]
  have hsq_eq : (fun x => locG2A Ω δ β u φ x ^ 2) =
      Ω.indicator (fun x => (∫ h in ball (0 : Plane) δ,
        (u (x + h) - u x) * (φ x - φ (x + h)) * ‖h‖ ^ (-β)) ^ 2) := by
    ext x; by_cases hx : x ∈ Ω <;> simp [locG2A, hx]
  rw [hsq_eq, integrable_indicator_iff hΩ_meas]
  rcases exists_lipschitz_of_contDiff_hasCompactSupport hφ_sm hφ_cpt with ⟨L, hL, hlip⟩
  have h_en_prod : Integrable (fun p : Plane × Plane =>
      (u (p.1 + p.2) - u p.1) ^ 2 * ‖p.2‖ ^ (-β))
      ((volume.restrict Ω).prod (volume.restrict (ball (0 : Plane) δ))) := by
    have := integrableOn_energy_shear hΩ_meas hen
    unfold IntegrableOn at this
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at this
  have h_en_right : Integrable (fun x : Plane => ∫ h in ball (0 : Plane) δ,
      (u (x + h) - u x) ^ 2 * ‖h‖ ^ (-β)) (volume.restrict Ω) :=
    h_en_prod.integral_prod_left
  have hK_int : IntegrableOn (fun h : Plane => ‖h‖ ^ (2 - β)) (ball (0 : Plane) δ) volume :=
    integrableOn_norm_rpow_ball hβ4
  let K : ℝ := ∫ h in ball (0 : Plane) δ, ‖h‖ ^ (2 - β)
  refine (h_en_right.const_mul (L ^ 2 * K)).mono' (hint_Ω.aestronglyMeasurable.pow 2) ?_
  filter_upwards [h_en_prod.prod_right_ae, hF2A_prod.prod_right_ae] with x h_en_x h_F2A_x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  let fa : Plane → ℝ := fun h => Real.sqrt ((u (x + h) - u x) ^ 2 * ‖h‖ ^ (-β))
  let gb : Plane → ℝ := fun h => L * ‖h‖ ^ ((2 - β) / 2)
  have hfa_sq : (fun h => fa h ^ 2) = fun h => (u (x + h) - u x) ^ 2 * ‖h‖ ^ (-β) := by
    ext h; exact Real.sq_sqrt (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg h) _))
  have hgb_sq : (fun h => gb h ^ 2) = fun h => L ^ 2 * ‖h‖ ^ (2 - β) := by
    ext h
    dsimp only [gb]
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast (‖h‖ ^ ((2 - β) / 2)) 2, ← Real.rpow_mul (norm_nonneg h)]
    congr 1; push_cast; ring
  have hfa_meas : AEStronglyMeasurable fa (volume.restrict (ball (0 : Plane) δ)) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable h_en_x.aestronglyMeasurable
  have hgb_meas : AEStronglyMeasurable gb (volume.restrict (ball (0 : Plane) δ)) :=
    (continuous_const.aestronglyMeasurable.mul
      (continuous_norm.aemeasurable.pow_const _).aestronglyMeasurable).restrict
  have hcs := cauchy_schwarz_integral hfa_meas hgb_meas (by rwa [hfa_sq]) (by
    rw [hgb_sq]; exact hK_int.const_mul (L ^ 2))
  have hle_abs : |∫ h in ball (0 : Plane) δ, (u (x + h) - u x) * (φ x - φ (x + h)) * ‖h‖ ^ (-β)| ≤
      ∫ h in ball (0 : Plane) δ, fa h * gb h := by
    calc |∫ h in ball (0 : Plane) δ, (u (x + h) - u x) * (φ x - φ (x + h)) * ‖h‖ ^ (-β)|
        = ‖∫ h in ball (0 : Plane) δ, (u (x + h) - u x) * (φ x - φ (x + h)) * ‖h‖ ^ (-β)‖ := rfl
      _ ≤ ∫ h in ball (0 : Plane) δ, ‖(u (x + h) - u x) * (φ x - φ (x + h)) * ‖h‖ ^ (-β)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ h in ball (0 : Plane) δ, fa h * gb h := by
          apply integral_mono h_F2A_x.norm hcs.1
          intro h
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
          by_cases hh : h = 0
          · subst hh
            simp only [add_zero, sub_self, abs_zero, mul_zero, zero_mul]
            exact mul_nonneg (Real.sqrt_nonneg _)
              (mul_nonneg hL (Real.rpow_nonneg (norm_nonneg 0) _))
          · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr hh
            have hlip_h : |φ x - φ (x + h)| ≤ L * ‖h‖ := by
              have := hlip x (x + h)
              have heq : x - (x + h) = -h := by abel
              rwa [heq, norm_neg] at this
            have hfa_eq : fa h = |u (x + h) - u x| * ‖h‖ ^ (-β / 2) := by
              dsimp only [fa]
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
                Real.sqrt_eq_rpow, ← Real.rpow_mul hnp.le]
              congr 2; ring
            have hrp : ‖h‖ * ‖h‖ ^ (-β) = ‖h‖ ^ (-β / 2) * ‖h‖ ^ ((2 - β) / 2) := by
              nth_rw 1 [← Real.rpow_one ‖h‖]
              rw [← Real.rpow_add hnp, ← Real.rpow_add hnp]
              congr 1; ring
            calc |u (x + h) - u x| * |φ x - φ (x + h)| * ‖h‖ ^ (-β)
                ≤ |u (x + h) - u x| * (L * ‖h‖) * ‖h‖ ^ (-β) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hlip_h (abs_nonneg _)) (Real.rpow_nonneg hnp.le _)
              _ = (|u (x + h) - u x| * (‖h‖ * ‖h‖ ^ (-β))) * L := by ring
              _ = (|u (x + h) - u x| * (‖h‖ ^ (-β / 2) * ‖h‖ ^ ((2 - β) / 2))) * L := by rw [hrp]
              _ = (|u (x + h) - u x| * ‖h‖ ^ (-β / 2)) * (L * ‖h‖ ^ ((2 - β) / 2)) := by ring
              _ = fa h * gb h := by rw [hfa_eq]
  have hsq_le : (∫ h in ball (0 : Plane) δ, (u (x + h) - u x) * (φ x - φ (x + h)) * ‖h‖ ^ (-β)) ^ 2 ≤
      (∫ h in ball (0 : Plane) δ, fa h * gb h) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hle_abs 2
  have hcs2 := hcs.2
  rw [hfa_sq, hgb_sq, integral_const_mul] at hcs2
  calc (∫ h in ball (0 : Plane) δ, (u (x + h) - u x) * (φ x - φ (x + h)) * ‖h‖ ^ (-β)) ^ 2
      ≤ (∫ h in ball (0 : Plane) δ, fa h * gb h) ^ 2 := hsq_le
    _ ≤ (∫ h in ball (0 : Plane) δ, (u (x + h) - u x) ^ 2 * ‖h‖ ^ (-β)) * (L ^ 2 * K) := hcs2
    _ = L ^ 2 * K * ∫ h in ball (0 : Plane) δ, (u (x + h) - u x) ^ 2 * ‖h‖ ^ (-β) := by ring

lemma integrableOn_F2C_prod {Ω : Set Plane} {x₀ : Plane} {r δ β : ℝ} (hr : 0 < r) (hβ0 : 0 ≤ β)
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) {u : Plane → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) :
    IntegrableOn (fun p : Plane × Plane =>
        (-(locW (localBump x₀ hr) u (p.1 + p.2))) * ‖p.2‖ ^ (-β))
      (Ωᶜ ×ˢ ball (0 : Plane) δ) volume := by
  have hW_int : Integrable (locW (localBump x₀ hr) u) volume :=
    (locW_memLp_and_integrable hr hΩ_meas hΩ_bdd hball3 hu).2
  let eAdd : Plane × Plane ≃ᵐ Plane × Plane :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun ⟨x, h⟩ => by simp
      right_inv := fun ⟨x, h⟩ => by simp
      measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd }
  have hmp_add : MeasurePreserving eAdd (volume : Measure (Plane × Plane)) volume := by
    rw [Measure.volume_eq_prod]
    exact measurePreserving_add_prod volume volume
  have hpre_ball : eAdd ⁻¹' (univ ×ˢ ball (0 : Plane) δ) = univ ×ˢ ball (0 : Plane) δ := by
    ext ⟨x, h⟩; simp [eAdd]
  have hW_prod : IntegrableOn (fun p : Plane × Plane => |locW (localBump x₀ hr) u p.1|)
      (univ ×ˢ ball (0 : Plane) δ) volume := by
    have h2 : IntegrableOn (fun _ : Plane => (1 : ℝ)) (ball (0 : Plane) δ) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hmul : Integrable (fun p : Plane × Plane => |locW (localBump x₀ hr) u p.1| * (1 : ℝ))
        ((volume.restrict univ).prod (volume.restrict (ball (0 : Plane) δ))) :=
      (by simpa using hW_int.norm : Integrable (fun x => |locW (localBump x₀ hr) u x|)
        (volume.restrict univ)).mul_prod h2
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hmul
    simpa [IntegrableOn] using hmul
  have hW_shift : IntegrableOn (fun p : Plane × Plane => |locW (localBump x₀ hr) u (p.1 + p.2)|)
      (univ ×ˢ ball (0 : Plane) δ) volume := by
    have hcomp := (hmp_add.integrableOn_comp_preimage eAdd.measurableEmbedding).mpr hW_prod
    rwa [hpre_ball] at hcomp
  have hW_shift_sub : IntegrableOn (fun p : Plane × Plane =>
      r ^ (-β) * |locW (localBump x₀ hr) u (p.1 + p.2)|)
      (Ωᶜ ×ˢ ball (0 : Plane) δ) volume :=
    IntegrableOn.mono_set (hW_shift.const_mul (r ^ (-β))) (prod_mono (subset_univ _) Subset.rfl)
  have hmeas_W : AEStronglyMeasurable (fun p : Plane × Plane => locW (localBump x₀ hr) u (p.1 + p.2))
      (volume.restrict (Ωᶜ ×ˢ ball (0 : Plane) δ)) := by
    have hcomp := (hmp_add.integrableOn_comp_preimage eAdd.measurableEmbedding).mpr (by
      have h2 : IntegrableOn (fun _ : Plane => (1 : ℝ)) (ball (0 : Plane) δ) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have hmul : Integrable (fun p : Plane × Plane => locW (localBump x₀ hr) u p.1 * (1 : ℝ))
          ((volume.restrict univ).prod (volume.restrict (ball (0 : Plane) δ))) :=
        (by simpa using hW_int : Integrable (locW (localBump x₀ hr) u)
          (volume.restrict univ)).mul_prod h2
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hmul
      simpa [IntegrableOn] using hmul)
    rw [hpre_ball] at hcomp
    exact (IntegrableOn.mono_set hcomp (prod_mono (subset_univ _) Subset.rfl)).aestronglyMeasurable
  refine hW_shift_sub.mono' (hmeas_W.neg.mul
    ((continuous_norm.comp continuous_snd).aemeasurable.pow_const _).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (hΩ_meas.compl.prod measurableSet_ball)] with ⟨x, h⟩ ⟨hx, _⟩
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
  by_cases hy : x + h ∈ closedBall x₀ (2 * r)
  · have hdist : r ≤ ‖h‖ := by
      have := dist_ge_of_notMem_of_mem_closedBall hball3 hx hy
      have heq : x - (x + h) = -h := by abel
      rwa [heq, norm_neg] at this
    have hpow : ‖h‖ ^ (-β) ≤ r ^ (-β) := by
      rw [Real.rpow_neg (norm_nonneg h), Real.rpow_neg hr.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hr β) (Real.rpow_le_rpow hr.le hdist hβ0)
    rw [mul_comm (r ^ (-β))]
    exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
  · have hnot : x + h ∉ tsupport (localBump x₀ hr : Plane → ℝ) := by
      rwa [(localBump x₀ hr).tsupport_eq]
    have hz : (localBump x₀ hr : Plane → ℝ) (x + h) = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp only [locW, hz, zero_mul, abs_zero, zero_mul, mul_zero, le_refl]

lemma locG2C_memLp_and_integrable {Ω : Set Plane} {x₀ : Plane} {r δ β : ℝ} (hr : 0 < r) (hβ0 : 0 ≤ β)
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) {u : Plane → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) :
    MemLp (locG2C Ω δ β u (localBump x₀ hr)) 2 volume ∧
    Integrable (locG2C Ω δ β u (localBump x₀ hr)) volume := by
  have hF2C := integrableOn_F2C_prod (δ := δ) hr hβ0 hΩ_meas hΩ_bdd hball3 hu
  have hF2C_prod : Integrable (fun p : Plane × Plane =>
      (-(locW (localBump x₀ hr) u (p.1 + p.2))) * ‖p.2‖ ^ (-β))
      ((volume.restrict Ωᶜ).prod (volume.restrict (ball (0 : Plane) δ))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hint_Ωc : IntegrableOn (fun x : Plane => ∫ h in ball (0 : Plane) δ,
      (-(locW (localBump x₀ hr) u (x + h))) * ‖h‖ ^ (-β)) Ωᶜ volume :=
    hF2C_prod.integral_prod_left
  have hint : Integrable (locG2C Ω δ β u (localBump x₀ hr)) volume :=
    (integrable_indicator_iff hΩ_meas.compl).mpr hint_Ωc
  refine ⟨?_, hint⟩
  rw [memLp_two_iff_integrable_sq hint.aestronglyMeasurable]
  have hW_int : Integrable (locW (localBump x₀ hr) u) volume :=
    (locW_memLp_and_integrable hr hΩ_meas hΩ_bdd hball3 hu).2
  let M : ℝ := r ^ (-β) * ∫ y : Plane, |locW (localBump x₀ hr) u y|
  have hM_nn : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hr.le _)
    (integral_nonneg fun y => abs_nonneg _)
  let Kset : Set Plane := closedBall x₀ (2 * r + δ)
  have hK_int : Integrable (Kset.indicator (fun _ : Plane => M ^ 2)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  refine hK_int.mono' (hint.aestronglyMeasurable.pow 2) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hxK : x ∈ Kset
  · rw [indicator_of_mem hxK]
    by_cases hxΩ : x ∈ Ω
    · simp [locG2C, hxΩ, sq_nonneg]
    · have hval : |locG2C Ω δ β u (localBump x₀ hr) x| ≤ M := by
        simp only [locG2C, indicator_of_mem (mem_compl hxΩ)]
        have h1 : |∫ h in ball (0 : Plane) δ, (-(locW (localBump x₀ hr) u (x + h))) * ‖h‖ ^ (-β)| ≤
            ∫ h in ball (0 : Plane) δ, r ^ (-β) * |locW (localBump x₀ hr) u (x + h)| := by
          have hshift_int : Integrable (fun h : Plane => |locW (localBump x₀ hr) u (x + h)|) volume :=
            hW_int.norm.comp_add_left x
          have hsub_int : IntegrableOn (fun h : Plane =>
              (-(locW (localBump x₀ hr) u (x + h))) * ‖h‖ ^ (-β)) (ball (0 : Plane) δ) volume := by
            refine (hshift_int.integrableOn.const_mul (r ^ (-β))).mono' ?_ ?_
            · exact ((hW_int.comp_add_left x).aestronglyMeasurable.neg.mul
                (continuous_norm.aemeasurable.pow_const _).aestronglyMeasurable).restrict
            · filter_upwards with h
              rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
              by_cases hy : x + h ∈ closedBall x₀ (2 * r)
              · have hdist : r ≤ ‖h‖ := by
                  have := dist_ge_of_notMem_of_mem_closedBall hball3 hxΩ hy
                  have heq : x - (x + h) = -h := by abel
                  rwa [heq, norm_neg] at this
                have hpow : ‖h‖ ^ (-β) ≤ r ^ (-β) := by
                  rw [Real.rpow_neg (norm_nonneg h), Real.rpow_neg hr.le]
                  exact inv_anti₀ (Real.rpow_pos_of_pos hr β) (Real.rpow_le_rpow hr.le hdist hβ0)
                rw [mul_comm (r ^ (-β))]
                exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
              · have hnot : x + h ∉ tsupport (localBump x₀ hr : Plane → ℝ) := by
                  rwa [(localBump x₀ hr).tsupport_eq]
                have hz : (localBump x₀ hr : Plane → ℝ) (x + h) = 0 :=
                  image_eq_zero_of_notMem_tsupport hnot
                simp only [locW, hz, zero_mul, abs_zero, zero_mul, mul_zero, le_refl]
          calc |∫ h in ball (0 : Plane) δ, (-(locW (localBump x₀ hr) u (x + h))) * ‖h‖ ^ (-β)|
              = ‖∫ h in ball (0 : Plane) δ, (-(locW (localBump x₀ hr) u (x + h))) * ‖h‖ ^ (-β)‖ := rfl
            _ ≤ ∫ h in ball (0 : Plane) δ, ‖(-(locW (localBump x₀ hr) u (x + h))) * ‖h‖ ^ (-β)‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ h in ball (0 : Plane) δ, r ^ (-β) * |locW (localBump x₀ hr) u (x + h)| := by
                apply integral_mono hsub_int.norm (hshift_int.integrableOn.const_mul (r ^ (-β)))
                intro h
                dsimp only
                rw [Real.norm_eq_abs, abs_mul, abs_neg,
                  abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
                by_cases hy : x + h ∈ closedBall x₀ (2 * r)
                · have hdist : r ≤ ‖h‖ := by
                    have := dist_ge_of_notMem_of_mem_closedBall hball3 hxΩ hy
                    have heq : x - (x + h) = -h := by abel
                    rwa [heq, norm_neg] at this
                  have hpow : ‖h‖ ^ (-β) ≤ r ^ (-β) := by
                    rw [Real.rpow_neg (norm_nonneg h), Real.rpow_neg hr.le]
                    exact inv_anti₀ (Real.rpow_pos_of_pos hr β) (Real.rpow_le_rpow hr.le hdist hβ0)
                  rw [mul_comm (r ^ (-β))]
                  exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
                · have hnot : x + h ∉ tsupport (localBump x₀ hr : Plane → ℝ) := by
                    rwa [(localBump x₀ hr).tsupport_eq]
                  have hz : (localBump x₀ hr : Plane → ℝ) (x + h) = 0 :=
                    image_eq_zero_of_notMem_tsupport hnot
                  simp only [locW, hz, zero_mul, abs_zero, zero_mul, mul_zero, le_refl]
        have h2 : ∫ h in ball (0 : Plane) δ, r ^ (-β) * |locW (localBump x₀ hr) u (x + h)| ≤ M := by
          rw [integral_const_mul]
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
          have hshift_int : Integrable (fun h : Plane => |locW (localBump x₀ hr) u (x + h)|) volume :=
            hW_int.norm.comp_add_left x
          calc ∫ h in ball (0 : Plane) δ, |locW (localBump x₀ hr) u (x + h)|
              ≤ ∫ h : Plane, |locW (localBump x₀ hr) u (x + h)| :=
                setIntegral_le_integral hshift_int (ae_of_all _ fun _ => abs_nonneg _)
            _ = ∫ y : Plane, |locW (localBump x₀ hr) u y| :=
                integral_add_left_eq_self (fun y => |locW (localBump x₀ hr) u y|) x
        exact h1.trans h2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hval 2
  · rw [indicator_of_notMem hxK]
    have hz : locG2C Ω δ β u (localBump x₀ hr) x = 0 := by
      by_cases hxΩ : x ∈ Ω
      · simp [locG2C, hxΩ]
      · simp only [locG2C, indicator_of_mem (mem_compl hxΩ)]
        have hzero_on : ∀ h ∈ ball (0 : Plane) δ,
            (-(locW (localBump x₀ hr) u (x + h))) * ‖h‖ ^ (-β) = 0 := by
          intro h hh
          have hnot : x + h ∉ tsupport (localBump x₀ hr : Plane → ℝ) := by
            rw [(localBump x₀ hr).tsupport_eq]
            intro hmem
            apply hxK
            rw [mem_closedBall] at hmem ⊢
            change dist (x + h) x₀ ≤ 2 * r at hmem
            rw [mem_ball_zero_iff] at hh
            have htri := dist_triangle x (x + h) x₀
            have hd : dist x (x + h) = ‖h‖ := by
              rw [dist_eq_norm, show x - (x + h) = -h by abel, norm_neg]
            linarith
          have hφ0 : (localBump x₀ hr : Plane → ℝ) (x + h) = 0 :=
            image_eq_zero_of_notMem_tsupport hnot
          simp [locW, hφ0]
        rw [setIntegral_congr_fun measurableSet_ball hzero_on, integral_zero]
    rw [hz, zero_pow two_ne_zero]

lemma locG_memLp_and_integrable {Ω : Set Plane} {x₀ : Plane} {r δ β : ℝ}
    (hr : 0 < r) (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) {f b u : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hsol : IsSolution Ω δ β f b u) :
    MemLp (locG Ω δ β f u (localBump x₀ hr)) 2 volume ∧
    Integrable (locG Ω δ β f u (localBump x₀ hr)) volume := by
  have h1 := locG1_memLp_and_integrable (x₀ := x₀) hr hΩ_meas hΩ_bdd hf
  have h2A := locG2A_memLp_and_integrable hΩ_meas hΩ_bdd hβ4
    ((localBump x₀ hr).contDiff (n := (⊤ : ℕ∞))) (localBump x₀ hr).hasCompactSupport
    hsol.2.1 hsol.2.2.1 hsol.2.2.2.1
  have h2B := locG2B_memLp_and_integrable (δ := δ) hΩ_meas hΩ_bdd
    ((localBump x₀ hr).contDiff (n := (⊤ : ℕ∞))) (localBump x₀ hr).hasCompactSupport
    hβ4 hsol.2.2.1
  have h2C := locG2C_memLp_and_integrable (δ := δ) hr hβ0 hΩ_meas hΩ_bdd hball3 hsol.2.2.1
  refine ⟨?_, ?_⟩
  · exact h1.1.add (((h2A.1.add h2B.1).add h2C.1).const_mul (scalingConst δ β))
  · exact h1.2.add (((h2A.2.add h2B.2).add h2C.2).const_mul (scalingConst δ β))

/-! ### Section 4C: Annulus commutator identity and limit `m(ξ) ∫ w ψ = ∫ G ψ` -/

def annPairs (ε δ : ℝ) : Set (Plane × Plane) :=
  {p : Plane × Plane | p.2 - p.1 ∈ ann ε δ}

lemma measurableSet_annPairs (ε δ : ℝ) : MeasurableSet (annPairs ε δ) :=
  (measurableSet_ann ε δ).preimage (measurable_snd.sub measurable_fst)

lemma shearAdd_preimage_annPairs (ε δ : ℝ) :
    shearAdd ⁻¹' annPairs ε δ = univ ×ˢ ann ε δ := by
  ext ⟨x, h⟩
  simp [annPairs, shearAdd, MeasurableEquiv.shearAddRight]

lemma swap_preimage_annPairs (ε δ : ℝ) :
    (Prod.swap : Plane × Plane → Plane × Plane) ⁻¹' annPairs ε δ = annPairs ε δ := by
  ext ⟨x, y⟩
  simp [annPairs, ann, norm_sub_rev]

lemma integrableOn_and_eq_I1 {Ω : Set Plane} {x₀ : Plane} {r ε δ β : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hβ0 : 0 ≤ β)
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) {u ψ : Plane → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω))
    (hψ_cont : Continuous ψ) (hψ_bd : ∀ x : Plane, |ψ x| ≤ 1)
    {ξ : Plane} (hψ_avg : ∀ x h : Plane, ψ (x + h) + ψ (x - h) =
      2 * ψ x * Real.cos (2 * Real.pi * ⟪ξ, h⟫)) :
    IntegrableOn (fun p : Plane × Plane =>
        (locW (localBump x₀ hr) u p.1 - locW (localBump x₀ hr) u p.2) *
          (ψ p.1 - ψ p.2) * ‖p.1 - p.2‖ ^ (-β)) (annPairs ε δ) volume ∧
    ∫ p in annPairs ε δ,
        (locW (localBump x₀ hr) u p.1 - locW (localBump x₀ hr) u p.2) *
          (ψ p.1 - ψ p.2) * ‖p.1 - p.2‖ ^ (-β) =
      2 * (∫ h in ann ε δ, (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β)) *
        (∫ x : Plane, locW (localBump x₀ hr) u x * ψ x) := by
  let w := locW (localBump x₀ hr) u
  have hw_int : Integrable w volume := (locW_memLp_and_integrable hr hΩ_meas hΩ_bdd hball3 hu).2
  have hvol : volume (ann ε δ) < (⊤ : ENNReal) :=
    lt_of_le_of_lt (measure_mono ann_subset_ball) measure_ball_lt_top
  let F1 : Plane × Plane → ℝ := fun p => w p.1 * (ψ p.1 - ψ p.2) * ‖p.1 - p.2‖ ^ (-β)
  let G1p : Plane × Plane → ℝ := fun p => w p.1 * (ψ p.1 - ψ (p.1 + p.2)) * ‖p.2‖ ^ (-β)
  have hG1p_int : IntegrableOn G1p (univ ×ˢ ann ε δ) volume := by
    have hdom_prod : Integrable (fun p : Plane × Plane => (2 * ε ^ (-β)) * (|w p.1| * (1 : ℝ)))
        ((volume.restrict univ).prod (volume.restrict (ann ε δ))) := by
      have h1 : Integrable (fun x : Plane => |w x|) (volume.restrict univ) := by
        simpa using hw_int.norm
      have h2 : Integrable (fun _ : Plane => (1 : ℝ)) (volume.restrict (ann ε δ)) :=
        integrableOn_const (hs := hvol.ne)
      exact (h1.mul_prod h2).const_mul (2 * ε ^ (-β))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hdom_prod
    have hw_meas : AEStronglyMeasurable (fun p : Plane × Plane => w p.1)
        (volume.restrict (univ ×ˢ ann ε δ)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (by simpa using hw_int.aestronglyMeasurable :
        AEStronglyMeasurable w (volume.restrict univ)).comp_fst
    have hψ_meas : AEStronglyMeasurable (fun p : Plane × Plane => ψ p.1 - ψ (p.1 + p.2))
        (volume.restrict (univ ×ˢ ann ε δ)) :=
      ((hψ_cont.comp continuous_fst).sub (hψ_cont.comp (continuous_fst.add continuous_snd))).aestronglyMeasurable
    have hrp_meas : AEStronglyMeasurable (fun p : Plane × Plane => ‖p.2‖ ^ (-β))
        (volume.restrict (univ ×ˢ ann ε δ)) :=
      ((continuous_norm.comp continuous_snd).aemeasurable.pow_const _).aestronglyMeasurable
    refine hdom_prod.mono' ((hw_meas.mul hψ_meas).mul hrp_meas) ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod (measurableSet_ann ε δ))] with ⟨x, h⟩ ⟨_, hh⟩
    dsimp only [G1p]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _), mul_one]
    have hψsub : |ψ x - ψ (x + h)| ≤ 2 := by
      linarith [abs_sub (ψ x) (ψ (x + h)), hψ_bd x, hψ_bd (x + h)]
    have hpow : ‖h‖ ^ (-β) ≤ ε ^ (-β) := by
      rw [Real.rpow_neg (norm_nonneg h), Real.rpow_neg hε.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hε β) (Real.rpow_le_rpow hε.le hh.1.le hβ0)
    calc |w x| * |ψ x - ψ (x + h)| * ‖h‖ ^ (-β)
        ≤ |w x| * 2 * ε ^ (-β) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hψsub (abs_nonneg _)) hpow
            (Real.rpow_nonneg (norm_nonneg h) _) (by positivity)
      _ = 2 * ε ^ (-β) * |w x| := by ring
  have hF1_eq_comp : EqOn (F1 ∘ shearAdd) G1p (univ ×ˢ ann ε δ) := by
    rintro ⟨x, h⟩ _
    simp only [Function.comp_apply, F1, G1p, shearAdd, MeasurableEquiv.shearAddRight]
    change w x * (ψ x - ψ (x + h)) * ‖x - (x + h)‖ ^ (-β) = _
    rw [show x - (x + h) = -h by abel, norm_neg]
  have hF1_int : IntegrableOn F1 (annPairs ε δ) volume := by
    rw [← (measurePreserving_shearAdd.integrableOn_comp_preimage shearAdd.measurableEmbedding),
      shearAdd_preimage_annPairs]
    exact hG1p_int.congr_fun hF1_eq_comp.symm (MeasurableSet.univ.prod (measurableSet_ann ε δ))
  have hmp_swap : MeasurePreserving (Prod.swap : Plane × Plane → Plane × Plane) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have hF1_swap_int : IntegrableOn (F1 ∘ Prod.swap) (annPairs ε δ) volume := by
    have := (hmp_swap.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding).mpr hF1_int
    rwa [swap_preimage_annPairs] at this
  have hF1_swap_eq : ∫ p in annPairs ε δ, (F1 ∘ Prod.swap) p = ∫ p in annPairs ε δ, F1 p := by
    have h1 := hmp_swap.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
      F1 (annPairs ε δ)
    rwa [swap_preimage_annPairs] at h1
  have hsum_eq : (fun p : Plane × Plane => (w p.1 - w p.2) * (ψ p.1 - ψ p.2) * ‖p.1 - p.2‖ ^ (-β)) =
      fun p => F1 p + (F1 ∘ Prod.swap) p := by
    ext ⟨x, y⟩
    simp only [F1, Function.comp_apply, Prod.swap, norm_sub_rev y x]
    ring
  refine ⟨?_, ?_⟩
  · rw [hsum_eq]; exact hF1_int.add hF1_swap_int
  · rw [hsum_eq, integral_add hF1_int hF1_swap_int, hF1_swap_eq]
    have hF1_shear : ∫ p in annPairs ε δ, F1 p = ∫ p in univ ×ˢ ann ε δ, G1p p := by
      have h1 := measurePreserving_shearAdd.setIntegral_preimage_emb shearAdd.measurableEmbedding
        F1 (annPairs ε δ)
      rw [shearAdd_preimage_annPairs] at h1
      rw [← h1]
      exact setIntegral_congr_fun (MeasurableSet.univ.prod (measurableSet_ann ε δ)) hF1_eq_comp
    rw [hF1_shear]
    have hG1p_prod : Integrable G1p ((volume.restrict univ).prod (volume.restrict (ann ε δ))) := by
      unfold IntegrableOn at hG1p_int
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hG1p_int
    have hfub : ∫ p in univ ×ˢ ann ε δ, G1p p =
        ∫ x : Plane, w x * ∫ h in ann ε δ, (ψ x - ψ (x + h)) * ‖h‖ ^ (-β) := by
      have h1 : ∫ p in univ ×ˢ ann ε δ, G1p p =
          ∫ x in (univ : Set Plane), ∫ h in ann ε δ, G1p (x, h) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hG1p_prod]
      rw [h1, Measure.restrict_univ]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [G1p, mul_assoc, integral_const_mul]
    rw [hfub]
    have hinner : ∀ x : Plane,
        ∫ h in ann ε δ, (ψ x - ψ (x + h)) * ‖h‖ ^ (-β) =
          ψ x * ∫ h in ann ε δ, (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β) := by
      intro x
      have hint_s : ∀ s : ℝ, IntegrableOn (fun h : Plane => (ψ x - ψ (x + s • h)) * ‖h‖ ^ (-β))
          (ann ε δ) volume := by
        intro s
        refine (integrableOn_const (C := 2 * ε ^ (-β)) (hs := hvol.ne)).mono' ?_ ?_
        · exact ((continuous_const.sub (hψ_cont.comp (continuous_const.add
            (continuous_id.const_smul s)))).aestronglyMeasurable.mul
            (continuous_norm.aemeasurable.pow_const _).aestronglyMeasurable).restrict
        · filter_upwards [ae_restrict_mem (measurableSet_ann ε δ)] with h hh
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
          have h1 : |ψ x - ψ (x + s • h)| ≤ 2 := by
            linarith [abs_sub (ψ x) (ψ (x + s • h)), hψ_bd x, hψ_bd (x + s • h)]
          have h2 : ‖h‖ ^ (-β) ≤ ε ^ (-β) := by
            rw [Real.rpow_neg (norm_nonneg h), Real.rpow_neg hε.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hε β) (Real.rpow_le_rpow hε.le hh.1.le hβ0)
          exact mul_le_mul h1 h2 (Real.rpow_nonneg (norm_nonneg h) _) (by norm_num)
      have hp : IntegrableOn (fun h : Plane => (ψ x - ψ (x + h)) * ‖h‖ ^ (-β)) (ann ε δ) volume := by
        simpa using hint_s 1
      have hm : IntegrableOn (fun h : Plane => (ψ x - ψ (x - h)) * ‖h‖ ^ (-β)) (ann ε δ) volume := by
        simpa [sub_eq_add_neg] using hint_s (-1)
      have hsym : ∫ h in ann ε δ, (ψ x - ψ (x + h)) * ‖h‖ ^ (-β) =
          ∫ h in ann ε δ, (ψ x - ψ (x - h)) * ‖h‖ ^ (-β) := by
        have hmp := Measure.measurePreserving_neg (volume : Measure Plane)
        have hcomp := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg Plane).measurableEmbedding
          (fun h : Plane => (ψ x - ψ (x + h)) * ‖h‖ ^ (-β)) (ann ε δ)
        rw [neg_preimage_ann] at hcomp
        simpa [sub_eq_add_neg, norm_neg] using hcomp.symm
      have h2 : 2 * ∫ h in ann ε δ, (ψ x - ψ (x + h)) * ‖h‖ ^ (-β) =
          ∫ h in ann ε δ, (2 * ψ x - (ψ (x + h) + ψ (x - h))) * ‖h‖ ^ (-β) := by
        have hadd := integral_add hp hm
        rw [← hsym] at hadd
        rw [two_mul, ← hadd]
        refine setIntegral_congr_fun (measurableSet_ann ε δ) fun h _ => ?_
        ring
      have havg_eq : ∫ h in ann ε δ, (2 * ψ x - (ψ (x + h) + ψ (x - h))) * ‖h‖ ^ (-β) =
          2 * (ψ x * ∫ h in ann ε δ, (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β)) := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_ann ε δ) fun h _ => ?_
        rw [hψ_avg x h]; ring
      linarith
    simp_rw [hinner, ← mul_assoc]
    rw [integral_mul_const]
    ring

lemma tendsto_I1 {Ω : Set Plane} {x₀ : Plane} {r δ β : ℝ}
    (hr : 0 < r) (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) {u ψ : Plane → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω))
    (hψ_cont : Continuous ψ) (hψ_bd : ∀ x : Plane, |ψ x| ≤ 1)
    {ξ : Plane} (hψ_avg : ∀ x h : Plane, ψ (x + h) + ψ (x - h) =
      2 * ψ x * Real.cos (2 * Real.pi * ⟪ξ, h⟫)) :
    Tendsto (fun ε : ℝ => (scalingConst δ β / 2) * ∫ p in annPairs ε δ,
        (locW (localBump x₀ hr) u p.1 - locW (localBump x₀ hr) u p.2) *
          (ψ p.1 - ψ p.2) * ‖p.1 - p.2‖ ^ (-β))
      (𝓝[>] 0) (𝓝 (multiplier δ β ξ * ∫ x : Plane, locW (localBump x₀ hr) u x * ψ x)) := by
  have hmult : Tendsto (fun ε : ℝ => ∫ h in ann ε δ,
      (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β))
      (𝓝[>] 0) (𝓝 (∫ h in ball (0 : Plane) δ, (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β))) := by
    have hEq : (fun ε : ℝ => ∫ h in ann ε δ, (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β)) =
        (fun ε : ℝ => ∫ h in ball (0 : Plane) δ,
          (ann ε δ).indicator (fun h => (1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β)) h) := by
      ext ε
      rw [setIntegral_indicator (measurableSet_ann ε δ), inter_eq_right.mpr ann_subset_ball]
    rw [hEq]
    have hint := integrableOn_multiplier_integrand (δ := δ) hβ4 ξ
    refine tendsto_integral_filter_of_dominated_convergence
      (fun h => ‖(1 - Real.cos (2 * Real.pi * ⟪ξ, h⟫)) * ‖h‖ ^ (-β)‖) ?_ ?_ hint.norm ?_
    · exact Eventually.of_forall fun ε =>
        hint.aestronglyMeasurable.indicator (measurableSet_ann ε δ)
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun h => by
        by_cases hh : h ∈ ann ε δ
        · rw [indicator_of_mem hh]
        · rw [indicator_of_notMem hh, norm_zero]; exact norm_nonneg _
    · have hne0 : ∀ᵐ h : Plane ∂volume.restrict (ball (0 : Plane) δ), h ≠ 0 := by
        rw [ae_iff]
        have hsub : {h : Plane | ¬h ≠ 0} = {(0 : Plane)} := by ext h; simp
        rw [hsub]
        exact le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans (by simp))
      filter_upwards [ae_restrict_mem measurableSet_ball, hne0] with h hball h0
      have hnp : 0 < ‖h‖ := norm_pos_iff.mpr h0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hnp] with ε hε
      rw [indicator_of_mem (show h ∈ ann ε δ from ⟨hε.2, mem_ball_zero_iff.mp hball⟩)]
  have htarget := (hmult.const_mul (scalingConst δ β)).mul_const
    (∫ x : Plane, locW (localBump x₀ hr) u x * ψ x)
  refine htarget.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [(integrableOn_and_eq_I1 hr hε hβ0 hΩ_meas hΩ_bdd hball3 hu hψ_cont hψ_bd hψ_avg).2]
  ring

lemma tendsto_I2 {Ω : Set Plane} {x₀ : Plane} {r δ β : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hβ4 : β < 4)
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) {f b u ψ : Plane → ℝ}
    (hsol : IsSolution Ω δ β f b u)
    (hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Tendsto (fun ε : ℝ => (scalingConst δ β / 2) * ∫ p in annPairs ε δ,
        (u p.1 - u p.2) *
          (localBump x₀ hr p.1 * ψ p.1 - localBump x₀ hr p.2 * ψ p.2) * ‖p.1 - p.2‖ ^ (-β))
      (𝓝[>] 0) (𝓝 (∫ x : Plane, locG1 Ω f (localBump x₀ hr) x * ψ x)) := by
  let φ : Plane → ℝ := localBump x₀ hr
  let v : Plane → ℝ := fun x => φ x * ψ x
  have hv_sm : ContDiff ℝ (⊤ : ℕ∞) v := ((localBump x₀ hr).contDiff (n := (⊤ : ℕ∞))).mul hψ_sm
  have hv_cpt : HasCompactSupport v := (localBump x₀ hr).hasCompactSupport.mul_right
  have hv_tsupp : tsupport v ⊆ Ω := by
    refine tsupport_mul_subset_left.trans ?_
    rw [(localBump x₀ hr).tsupport_eq]
    exact (closedBall_subset_closedBall (show (localBump x₀ hr).rOut ≤ 3 * r by
      change 2 * r ≤ 3 * r; linarith)).trans hball3
  rcases exists_lipschitz_of_contDiff_hasCompactSupport hv_sm hv_cpt with ⟨Lv, hLv, hlip⟩
  let F2 : Plane × Plane → ℝ := fun p => (u p.1 - u p.2) * (v p.1 - v p.2) * ‖p.1 - p.2‖ ^ (-β)
  have hF2_int : IntegrableOn F2 (interactionPairs Ω δ) volume := by
    have hmeas_u := aestronglyMeasurable_u_fst_snd_interactionPairs hΩ_bdd hδ hsol.2.1
    have hmeas_v : AEStronglyMeasurable (fun p : Plane × Plane => v p.1 - v p.2)
        (volume.restrict (interactionPairs Ω δ)) :=
      ((hv_sm.continuous.comp continuous_fst).sub (hv_sm.continuous.comp continuous_snd)).aestronglyMeasurable
    have hmeas_rp : AEStronglyMeasurable (fun p : Plane × Plane => ‖p.1 - p.2‖ ^ (-β))
        (volume.restrict (interactionPairs Ω δ)) :=
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).aemeasurable.pow_const _).aestronglyMeasurable
    have hrpow := integrableOn_norm_rpow_interactionPairs (δ := δ) hΩ_meas hΩ_bdd hβ4
    have hdom : IntegrableOn (fun p : Plane × Plane =>
        (Lv / 2) * ((u p.1 - u p.2) ^ 2 * ‖p.1 - p.2‖ ^ (-β) + ‖p.1 - p.2‖ ^ (2 - β)))
        (interactionPairs Ω δ) volume := (hsol.2.2.2.1.add hrpow).const_mul (Lv / 2)
    refine hdom.mono' (((hmeas_u.1.sub hmeas_u.2).mul hmeas_v).mul hmeas_rp) ?_
    filter_upwards with ⟨x, y⟩
    dsimp only [F2]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hxy : x = y
    · subst hxy
      simp only [sub_self, abs_zero, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg le_rfl _)) (Real.rpow_nonneg le_rfl _))
    · have hnp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      set a := |u x - u y| * ‖x - y‖ ^ (-β / 2)
      set b := ‖x - y‖ ^ ((2 - β) / 2)
      have hab : |u x - u y| * (Lv * ‖x - y‖) * ‖x - y‖ ^ (-β) = Lv * (a * b) := by
        have hrp : ‖x - y‖ * ‖x - y‖ ^ (-β) = ‖x - y‖ ^ (-β / 2) * ‖x - y‖ ^ ((2 - β) / 2) := by
          nth_rw 1 [← Real.rpow_one ‖x - y‖]
          rw [← Real.rpow_add hnp, ← Real.rpow_add hnp]
          congr 1; ring
        dsimp only [a, b]
        calc |u x - u y| * (Lv * ‖x - y‖) * ‖x - y‖ ^ (-β)
            = Lv * (|u x - u y| * (‖x - y‖ * ‖x - y‖ ^ (-β))) := by ring
          _ = Lv * (|u x - u y| * (‖x - y‖ ^ (-β / 2) * ‖x - y‖ ^ ((2 - β) / 2))) := by rw [hrp]
          _ = Lv * (|u x - u y| * ‖x - y‖ ^ (-β / 2) * ‖x - y‖ ^ ((2 - β) / 2)) := by ring
      have ha2 : a ^ 2 = (u x - u y) ^ 2 * ‖x - y‖ ^ (-β) := by
        dsimp only [a]
        rw [mul_pow, sq_abs, ← Real.rpow_natCast (‖x - y‖ ^ (-β / 2)) 2, ← Real.rpow_mul hnp.le]
        congr 2; push_cast; ring
      have hb2 : b ^ 2 = ‖x - y‖ ^ (2 - β) := by
        dsimp only [b]
        rw [← Real.rpow_natCast (‖x - y‖ ^ ((2 - β) / 2)) 2, ← Real.rpow_mul hnp.le]
        congr 1; push_cast; ring
      calc |u x - u y| * |v x - v y| * ‖x - y‖ ^ (-β)
          ≤ |u x - u y| * (Lv * ‖x - y‖) * ‖x - y‖ ^ (-β) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hlip x y) (abs_nonneg _)) (Real.rpow_nonneg hnp.le _)
        _ = Lv * (a * b) := hab
        _ ≤ (Lv / 2) * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b), hLv]
        _ = (Lv / 2) * ((u x - u y) ^ 2 * ‖x - y‖ ^ (-β) + ‖x - y‖ ^ (2 - β)) := by rw [ha2, hb2]
  have hsol_eq : (scalingConst δ β / 2) * ∫ p in interactionPairs Ω δ, F2 p =
      ∫ x : Plane, locG1 Ω f (localBump x₀ hr) x * ψ x := by
    have hs := hsol.2.2.2.2 v hv_sm hv_cpt hv_tsupp
    have hrhs : ∫ x : Plane, locG1 Ω f (localBump x₀ hr) x * ψ x = -(∫ x in Ω, f x * v x) := by
      have heq : (fun x : Plane => locG1 Ω f (localBump x₀ hr) x * ψ x) =
          Ω.indicator (fun x => -(f x * v x)) := by
        ext x; by_cases hx : x ∈ Ω <;> simp [locG1, v, φ, hx]; ring
      rw [heq, integral_indicator hΩ_meas, integral_neg]
    linarith
  rw [← hsol_eq]
  apply Tendsto.const_mul
  have hEq : ∀ ε : ℝ, ∫ p in annPairs ε δ, F2 p =
      ∫ p in interactionPairs Ω δ, (annPairs ε δ).indicator F2 p := by
    intro ε
    rw [setIntegral_indicator (measurableSet_annPairs ε δ)]
    have hsub : {p : Plane × Plane | F2 p ≠ 0} ∩ annPairs ε δ ⊆
        interactionPairs Ω δ ∩ annPairs ε δ := by
      rintro ⟨x, y⟩ ⟨hne, hann⟩
      refine ⟨⟨?_, ?_⟩, hann⟩
      · rw [dist_eq_norm, norm_sub_rev]; exact hann.2
      · by_contra hnor
        push Not at hnor
        have hx0 : v x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnor.1 (hv_tsupp h))
        have hy0 : v y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnor.2 (hv_tsupp h))
        apply hne
        simp only [F2, hx0, hy0, sub_self, mul_zero, zero_mul]
    have h1 : ∫ p in annPairs ε δ, F2 p =
        ∫ p in annPairs ε δ, (interactionPairs Ω δ).indicator F2 p := by
      refine setIntegral_congr_fun (measurableSet_annPairs ε δ) fun p hp => ?_
      by_cases hmem : p ∈ interactionPairs Ω δ
      · rw [indicator_of_mem hmem]
      · rw [indicator_of_notMem hmem]
        by_contra hne
        exact hmem (hsub ⟨hne, hp⟩).1
    rw [h1, setIntegral_indicator (measurableSet_interactionPairs hΩ_meas δ), inter_comm]
  change Tendsto (fun ε : ℝ => ∫ p in annPairs ε δ, F2 p) (𝓝[>] 0)
    (𝓝 (∫ p in interactionPairs Ω δ, F2 p))
  simp_rw [hEq]
  refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖F2 p‖) ?_ ?_ hF2_int.norm ?_
  · exact Eventually.of_forall fun ε =>
      hF2_int.aestronglyMeasurable.indicator (measurableSet_annPairs ε δ)
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun p => by
      by_cases hp : p ∈ annPairs ε δ
      · rw [indicator_of_mem hp]
      · rw [indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
  · have hne : ∀ᵐ p : Plane × Plane ∂volume.restrict (interactionPairs Ω δ), p.1 ≠ p.2 := by
      rw [ae_iff]
      have hsub : {p : Plane × Plane | ¬p.1 ≠ p.2} = {p : Plane × Plane | p.1 = p.2} := by
        ext p; simp
      rw [hsub]
      exact le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans (by rw [measure_diagonal_zero]))
    filter_upwards [ae_restrict_mem (measurableSet_interactionPairs hΩ_meas δ), hne] with p hp hne_p
    have hnp : 0 < ‖p.2 - p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_p.symm)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hnp] with ε hε
    have hmem : p ∈ annPairs ε δ := by
      refine ⟨hε.2, ?_⟩
      rw [norm_sub_rev, ← dist_eq_norm]
      exact hp.1
    rw [indicator_of_mem hmem]

lemma integrableOn_and_tendsto_I3 {Ω : Set Plane} {x₀ : Plane} {r δ β : ℝ}
    (hr : 0 < r) (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) {f b u ψ : Plane → ℝ}
    (hsol : IsSolution Ω δ β f b u)
    (hψ_cont : Continuous ψ) (hψ_bd : ∀ x : Plane, |ψ x| ≤ 1) :
    (∀ ε : ℝ, 0 < ε →
      IntegrableOn (fun p : Plane × Plane =>
          (u p.2 * ψ p.1 - u p.1 * ψ p.2) *
            (localBump x₀ hr p.1 - localBump x₀ hr p.2) * ‖p.1 - p.2‖ ^ (-β))
        (annPairs ε δ) volume) ∧
    Tendsto (fun ε : ℝ => (scalingConst δ β / 2) * ∫ p in annPairs ε δ,
        (u p.2 * ψ p.1 - u p.1 * ψ p.2) *
          (localBump x₀ hr p.1 - localBump x₀ hr p.2) * ‖p.1 - p.2‖ ^ (-β))
      (𝓝[>] 0) (𝓝 (scalingConst δ β *
        ((∫ x : Plane, locG2A Ω δ β u (localBump x₀ hr) x * ψ x) +
         (∫ x : Plane, locG2B Ω δ β u (localBump x₀ hr) x * ψ x) +
         (∫ x : Plane, locG2C Ω δ β u (localBump x₀ hr) x * ψ x)))) := by
  let φ : Plane → ℝ := localBump x₀ hr
  have hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ := (localBump x₀ hr).contDiff (n := (⊤ : ℕ∞))
  have hφ_cpt : HasCompactSupport φ := (localBump x₀ hr).hasCompactSupport
  have hφ_zero : ∀ x : Plane, x ∉ Ω → φ x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    rw [(localBump x₀ hr).tsupport_eq]
    intro hmem
    exact hx (hball3 (closedBall_subset_closedBall (show (localBump x₀ hr).rOut ≤ 3 * r by
      change 2 * r ≤ 3 * r; linarith) hmem))
  -- Define the 3 pieces in `(x, h)` coordinates
  let G3A : Plane × Plane → ℝ := fun p =>
    (u (p.1 + p.2) - u p.1) * (φ p.1 - φ (p.1 + p.2)) * ‖p.2‖ ^ (-β) * ψ p.1
  let G3B : Plane × Plane → ℝ := fun p =>
    u p.1 * ψ p.1 * (φ p.1 - φ (p.1 + p.2)) * ‖p.2‖ ^ (-β)
  let G3C : Plane × Plane → ℝ := fun p =>
    (-(locW φ u (p.1 + p.2))) * ‖p.2‖ ^ (-β) * ψ p.1
  let G3 : Plane × Plane → ℝ := fun p =>
    u (p.1 + p.2) * ψ p.1 * (φ p.1 - φ (p.1 + p.2)) * ‖p.2‖ ^ (-β)
  let F3 : Plane × Plane → ℝ := fun p =>
    u p.2 * ψ p.1 * (φ p.1 - φ p.2) * ‖p.1 - p.2‖ ^ (-β)
  -- Piece A: integrable on `Ω ×ˢ ball 0 δ`
  have hF2A := integrableOn_F2A_prod hΩ_meas hΩ_bdd hβ4 hφ_sm hφ_cpt hsol.2.1 hsol.2.2.1 hsol.2.2.2.1
  have hG3A_ball : IntegrableOn G3A (Ω ×ˢ ball (0 : Plane) δ) volume := by
    refine hF2A.norm.mono' (hF2A.aestronglyMeasurable.mul
      (hψ_cont.comp continuous_fst).aestronglyMeasurable) ?_
    filter_upwards with p
    dsimp only [G3A]
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |(u (p.1 + p.2) - u p.1) * (φ p.1 - φ (p.1 + p.2)) * ‖p.2‖ ^ (-β)| * |ψ p.1|
        ≤ |(u (p.1 + p.2) - u p.1) * (φ p.1 - φ (p.1 + p.2)) * ‖p.2‖ ^ (-β)| * 1 :=
          mul_le_mul_of_nonneg_left (hψ_bd p.1) (abs_nonneg _)
      _ = _ := mul_one _
  -- Piece C: integrable on `Ωᶜ ×ˢ ball 0 δ`
  have hF2C := integrableOn_F2C_prod (δ := δ) hr hβ0 hΩ_meas hΩ_bdd hball3 hsol.2.2.1
  have hG3C_ball : IntegrableOn G3C (Ωᶜ ×ˢ ball (0 : Plane) δ) volume := by
    refine hF2C.norm.mono' (hF2C.aestronglyMeasurable.mul
      (hψ_cont.comp continuous_fst).aestronglyMeasurable) ?_
    filter_upwards with p
    dsimp only [G3C]
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |(-(locW φ u (p.1 + p.2))) * ‖p.2‖ ^ (-β)| * |ψ p.1|
        ≤ |(-(locW φ u (p.1 + p.2))) * ‖p.2‖ ^ (-β)| * 1 :=
          mul_le_mul_of_nonneg_left (hψ_bd p.1) (abs_nonneg _)
      _ = _ := mul_one _
  -- `u` is integrable on `Ω`
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_bdd.measure_lt_top⟩
  have hu_int_Ω : IntegrableOn u Ω volume := hsol.2.2.1.integrable one_le_two
  -- Helper: for any `ε > 0`, `G3B` is integrable on `Ω ×ˢ ann ε δ`, and `F3` is integrable on `annPairs ε δ`
  have hG3B_ann : ∀ ε : ℝ, 0 < ε → IntegrableOn G3B (Ω ×ˢ ann ε δ) volume := by
    intro ε hε
    have hvol : volume (ann ε δ) < (⊤ : ENNReal) :=
      lt_of_le_of_lt (measure_mono ann_subset_ball) measure_ball_lt_top
    have hdom : Integrable (fun p : Plane × Plane => (2 * ε ^ (-β)) * (|u p.1| * (1 : ℝ)))
        ((volume.restrict Ω).prod (volume.restrict (ann ε δ))) :=
      (hu_int_Ω.norm.mul_prod (integrableOn_const (hs := hvol.ne))).const_mul (2 * ε ^ (-β))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hdom
    have hu_meas : AEStronglyMeasurable (fun p : Plane × Plane => u p.1)
        (volume.restrict (Ω ×ˢ ann ε δ)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hu_int_Ω.aestronglyMeasurable.comp_fst
    have hrest_meas : AEStronglyMeasurable (fun p : Plane × Plane =>
        ψ p.1 * (φ p.1 - φ (p.1 + p.2)) * ‖p.2‖ ^ (-β))
        (volume.restrict (Ω ×ˢ ann ε δ)) :=
      (((hψ_cont.comp continuous_fst).mul ((hφ_sm.continuous.comp continuous_fst).sub
        (hφ_sm.continuous.comp (continuous_fst.add continuous_snd)))).aestronglyMeasurable.mul
        ((continuous_norm.comp continuous_snd).aemeasurable.pow_const _).aestronglyMeasurable)
    have hG3B_meas : AEStronglyMeasurable G3B (volume.restrict (Ω ×ˢ ann ε δ)) := by
      have heq : G3B = fun p => u p.1 * (ψ p.1 * (φ p.1 - φ (p.1 + p.2)) * ‖p.2‖ ^ (-β)) := by
        ext p; dsimp only [G3B]; ring
      rw [heq]; exact hu_meas.mul hrest_meas
    refine hdom.mono' hG3B_meas ?_
    filter_upwards [ae_restrict_mem (hΩ_meas.prod (measurableSet_ann ε δ))] with ⟨x, h⟩ ⟨_, hh⟩
    dsimp only [G3B]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _), mul_one]
    have hφsub : |φ x - φ (x + h)| ≤ 2 := by
      have h1 : |φ x| ≤ 1 := by rw [abs_of_nonneg (localBump x₀ hr).nonneg]; exact (localBump x₀ hr).le_one
      have h2 : |φ (x + h)| ≤ 1 := by rw [abs_of_nonneg (localBump x₀ hr).nonneg]; exact (localBump x₀ hr).le_one
      linarith [abs_sub (φ x) (φ (x + h))]
    have hpow : ‖h‖ ^ (-β) ≤ ε ^ (-β) := by
      rw [Real.rpow_neg (norm_nonneg h), Real.rpow_neg hε.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hε β) (Real.rpow_le_rpow hε.le hh.1.le hβ0)
    calc |u x| * |ψ x| * |φ x - φ (x + h)| * ‖h‖ ^ (-β)
        ≤ |u x| * 1 * 2 * ε ^ (-β) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hψ_bd x) (abs_nonneg _)) hφsub
            (abs_nonneg _) (by positivity)) hpow (Real.rpow_nonneg (norm_nonneg h) _) (by positivity)
      _ = 2 * ε ^ (-β) * |u x| := by ring
  have hG3_on_Ω : ∀ ε : ℝ, EqOn G3 (fun p => G3A p + G3B p) (Ω ×ˢ ann ε δ) := by
    intro ε p _; dsimp only [G3, G3A, G3B]; ring
  have hG3_on_Ωc : ∀ ε : ℝ, EqOn G3 G3C (Ωᶜ ×ˢ ann ε δ) := by
    intro ε ⟨x, h⟩ ⟨hx, _⟩
    dsimp only [G3, G3C, locW]
    rw [hφ_zero x hx]; ring
  have hF3_eq_comp : ∀ ε : ℝ, EqOn (F3 ∘ shearAdd) G3 (univ ×ˢ ann ε δ) := by
    intro ε ⟨x, h⟩ _
    simp only [Function.comp_apply, F3, G3, shearAdd, MeasurableEquiv.shearAddRight]
    change u (x + h) * ψ x * (φ x - φ (x + h)) * ‖x - (x + h)‖ ^ (-β) = _
    rw [show x - (x + h) = -h by abel, norm_neg]
  have hsplit : ∀ ε : ℝ, (univ ×ˢ ann ε δ : Set (Plane × Plane)) =
      (Ω ×ˢ ann ε δ) ∪ (Ωᶜ ×ˢ ann ε δ) := by
    intro ε; ext ⟨x, h⟩; simp only [mem_prod, mem_univ, true_and, mem_union, mem_compl_iff]; tauto
  have hdisj : ∀ ε : ℝ, Disjoint (Ω ×ˢ ann ε δ) (Ωᶜ ×ˢ ann ε δ) := by
    intro ε
    rw [Set.disjoint_iff]
    rintro ⟨x, h⟩ ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩
    exact hx2 hx1
  have hF3_int_and_eq : ∀ ε : ℝ, 0 < ε →
      IntegrableOn F3 (annPairs ε δ) volume ∧
      ∫ p in annPairs ε δ, F3 p =
        (∫ p in Ω ×ˢ ann ε δ, G3A p) + (∫ p in Ω ×ˢ ann ε δ, G3B p) +
        (∫ p in Ωᶜ ×ˢ ann ε δ, G3C p) := by
    intro ε hε
    have hA_ann : IntegrableOn G3A (Ω ×ˢ ann ε δ) volume :=
      hG3A_ball.mono_set (prod_mono Subset.rfl ann_subset_ball)
    have hB_ann : IntegrableOn G3B (Ω ×ˢ ann ε δ) volume := hG3B_ann ε hε
    have hC_ann : IntegrableOn G3C (Ωᶜ ×ˢ ann ε δ) volume :=
      hG3C_ball.mono_set (prod_mono Subset.rfl ann_subset_ball)
    have hG3_Ω : IntegrableOn G3 (Ω ×ˢ ann ε δ) volume :=
      (hA_ann.add hB_ann).congr_fun (hG3_on_Ω ε).symm (hΩ_meas.prod (measurableSet_ann ε δ))
    have hG3_Ωc : IntegrableOn G3 (Ωᶜ ×ˢ ann ε δ) volume :=
      hC_ann.congr_fun (hG3_on_Ωc ε).symm (hΩ_meas.compl.prod (measurableSet_ann ε δ))
    have hG3_univ : IntegrableOn G3 (univ ×ˢ ann ε δ) volume := by
      rw [hsplit ε]; exact hG3_Ω.union hG3_Ωc
    have hF3_int : IntegrableOn F3 (annPairs ε δ) volume := by
      rw [← (measurePreserving_shearAdd.integrableOn_comp_preimage shearAdd.measurableEmbedding),
        shearAdd_preimage_annPairs]
      exact hG3_univ.congr_fun (hF3_eq_comp ε).symm (MeasurableSet.univ.prod (measurableSet_ann ε δ))
    refine ⟨hF3_int, ?_⟩
    have h1 := measurePreserving_shearAdd.setIntegral_preimage_emb shearAdd.measurableEmbedding
      F3 (annPairs ε δ)
    rw [shearAdd_preimage_annPairs] at h1
    have hG3_eq : ∫ x in univ ×ˢ ann ε δ, F3 (shearAdd x) = ∫ x in univ ×ˢ ann ε δ, G3 x :=
      setIntegral_congr_fun (MeasurableSet.univ.prod (measurableSet_ann ε δ))
        (fun p hp => hF3_eq_comp ε hp)
    rw [← h1, hG3_eq,
      hsplit ε, setIntegral_union (hdisj ε) (hΩ_meas.compl.prod (measurableSet_ann ε δ)) hG3_Ω hG3_Ωc,
      setIntegral_congr_fun (hΩ_meas.prod (measurableSet_ann ε δ)) (hG3_on_Ω ε),
      integral_add hA_ann hB_ann,
      setIntegral_congr_fun (hΩ_meas.compl.prod (measurableSet_ann ε δ)) (hG3_on_Ωc ε)]
  have hmp_swap : MeasurePreserving (Prod.swap : Plane × Plane → Plane × Plane) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have hsym_eq : (fun p : Plane × Plane =>
      (u p.2 * ψ p.1 - u p.1 * ψ p.2) * (φ p.1 - φ p.2) * ‖p.1 - p.2‖ ^ (-β)) =
      fun p => F3 p + (F3 ∘ Prod.swap) p := by
    ext ⟨x, y⟩
    simp only [F3, Function.comp_apply, Prod.swap, norm_sub_rev y x]
    ring
  constructor
  · intro ε hε
    have hF3_int := (hF3_int_and_eq ε hε).1
    have hF3_swap_int : IntegrableOn (F3 ∘ Prod.swap) (annPairs ε δ) volume := by
      have := (hmp_swap.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding).mpr hF3_int
      rwa [swap_preimage_annPairs] at this
    rw [hsym_eq]
    exact hF3_int.add hF3_swap_int
  · -- Prove limit of each of the 3 pieces!
    -- Limit A:
    have hlimA : Tendsto (fun ε : ℝ => ∫ p in Ω ×ˢ ann ε δ, G3A p)
        (𝓝[>] 0) (𝓝 (∫ x : Plane, locG2A Ω δ β u φ x * ψ x)) := by
      have hG3A_prod : Integrable G3A ((volume.restrict Ω).prod (volume.restrict (ball (0 : Plane) δ))) := by
        unfold IntegrableOn at hG3A_ball
        rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hG3A_ball
      have hlim_eq : ∫ p in Ω ×ˢ ball (0 : Plane) δ, G3A p =
          ∫ x : Plane, locG2A Ω δ β u φ x * ψ x := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hG3A_prod]
        have hind : (fun x : Plane => locG2A Ω δ β u φ x * ψ x) =
            Ω.indicator (fun x => (∫ h in ball (0 : Plane) δ,
              (u (x + h) - u x) * (φ x - φ (x + h)) * ‖h‖ ^ (-β)) * ψ x) := by
          ext x; by_cases hx : x ∈ Ω <;> simp [locG2A, hx]
        rw [hind, integral_indicator hΩ_meas]
        refine setIntegral_congr_fun hΩ_meas fun x _ => ?_
        dsimp only [G3A]
        rw [integral_mul_const]
      rw [← hlim_eq]
      have hEqA : ∀ ε : ℝ, ∫ p in Ω ×ˢ ann ε δ, G3A p =
          ∫ p in Ω ×ˢ ball (0 : Plane) δ, (Ω ×ˢ ann ε δ).indicator G3A p := by
        intro ε
        rw [setIntegral_indicator (hΩ_meas.prod (measurableSet_ann ε δ)),
          inter_eq_right.mpr (prod_mono Subset.rfl ann_subset_ball)]
      simp_rw [hEqA]
      refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖G3A p‖) ?_ ?_ hG3A_ball.norm ?_
      · exact Eventually.of_forall fun ε =>
          hG3A_ball.aestronglyMeasurable.indicator (hΩ_meas.prod (measurableSet_ann ε δ))
      · exact Eventually.of_forall fun ε => Eventually.of_forall fun p => by
          by_cases hp : p ∈ Ω ×ˢ ann ε δ
          · rw [indicator_of_mem hp]
          · rw [indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
      · have hne0 : ∀ᵐ p : Plane × Plane ∂volume.restrict (Ω ×ˢ ball (0 : Plane) δ), p.2 ≠ 0 := by
          rw [ae_iff]
          have heq : {p : Plane × Plane | ¬p.2 ≠ 0} = {p : Plane × Plane | p.2 = 0} := by
            ext p; simp
          rw [heq, Measure.restrict_apply (isClosed_eq continuous_snd continuous_const).measurableSet]
          have hsub : {p : Plane × Plane | p.2 = 0} ∩ (Ω ×ˢ ball (0 : Plane) δ) ⊆
              Ω ×ˢ {(0 : Plane)} := by rintro ⟨x, h⟩ ⟨hh, hx, _⟩; exact ⟨hx, hh⟩
          refine measure_mono_null hsub ?_
          rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
        filter_upwards [ae_restrict_mem (hΩ_meas.prod measurableSet_ball), hne0] with ⟨x, h⟩ ⟨hx, hh⟩ h0
        have hnp : 0 < ‖h‖ := norm_pos_iff.mpr h0
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hnp] with ε hε
        rw [indicator_of_mem (show (x, h) ∈ Ω ×ˢ ann ε δ from ⟨hx, hε.2, mem_ball_zero_iff.mp hh⟩)]
    -- Limit B:
    have hlimB : Tendsto (fun ε : ℝ => ∫ p in Ω ×ˢ ann ε δ, G3B p)
        (𝓝[>] 0) (𝓝 (∫ x : Plane, locG2B Ω δ β u φ x * ψ x)) := by
      rcases ann_diff_bound_and_tendsto (δ := δ) hφ_sm hφ_cpt hβ0 hβ4 with ⟨⟨MB, hMB, hBbd⟩, hBtend⟩
      have hB_fub : (fun ε : ℝ => ∫ p in Ω ×ˢ ann ε δ, G3B p) =ᶠ[𝓝[>] 0]
          (fun ε : ℝ => ∫ x in Ω, u x * ψ x * ∫ h in ann ε δ, (φ x - φ (x + h)) * ‖h‖ ^ (-β)) := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hB_prod : Integrable G3B ((volume.restrict Ω).prod (volume.restrict (ann ε δ))) := by
          have := hG3B_ann ε hε
          unfold IntegrableOn at this
          rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at this
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hB_prod]
        refine setIntegral_congr_fun hΩ_meas fun x _ => ?_
        simp only [G3B, mul_assoc, integral_const_mul]
      have hlim_eq : ∫ x : Plane, locG2B Ω δ β u φ x * ψ x =
          ∫ x in Ω, u x * ψ x * Hphi φ δ β x := by
        have hind : (fun x : Plane => locG2B Ω δ β u φ x * ψ x) =
            Ω.indicator (fun x => u x * ψ x * Hphi φ δ β x) := by
          ext x; by_cases hx : x ∈ Ω <;> simp [locG2B, hx]; ring
        rw [hind, integral_indicator hΩ_meas]
      rw [hlim_eq]
      refine Tendsto.congr' hB_fub.symm ?_
      refine tendsto_integral_filter_of_dominated_convergence (fun x => MB * |u x|) ?_ ?_
        (hu_int_Ω.norm.const_mul MB) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hB_prod : Integrable G3B ((volume.restrict Ω).prod (volume.restrict (ann ε δ))) := by
          have := hG3B_ann ε hε
          unfold IntegrableOn at this
          rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at this
        have hmeas := hB_prod.integral_prod_left.aestronglyMeasurable
        refine hmeas.congr (ae_of_all _ fun x => ?_)
        simp only [G3B, mul_assoc, integral_const_mul]
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |u x| * |ψ x| * |∫ h in ann ε δ, (φ x - φ (x + h)) * ‖h‖ ^ (-β)|
            ≤ |u x| * 1 * MB :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hψ_bd x) (abs_nonneg _)) (hBbd ε hε x)
                (abs_nonneg _) (by positivity)
          _ = MB * |u x| := by ring
      · filter_upwards with x
        exact (hBtend x).const_mul (u x * ψ x)
    -- Limit C: constant for `0 < ε < r`!
    have hlimC : Tendsto (fun ε : ℝ => ∫ p in Ωᶜ ×ˢ ann ε δ, G3C p)
        (𝓝[>] 0) (𝓝 (∫ x : Plane, locG2C Ω δ β u φ x * ψ x)) := by
      have hG3C_prod : Integrable G3C ((volume.restrict Ωᶜ).prod (volume.restrict (ball (0 : Plane) δ))) := by
        unfold IntegrableOn at hG3C_ball
        rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hG3C_ball
      have hC_eq : ∫ p in Ωᶜ ×ˢ ball (0 : Plane) δ, G3C p =
          ∫ x : Plane, locG2C Ω δ β u φ x * ψ x := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hG3C_prod]
        have hind : (fun x : Plane => locG2C Ω δ β u φ x * ψ x) =
            Ωᶜ.indicator (fun x => (∫ h in ball (0 : Plane) δ,
              (-(locW φ u (x + h))) * ‖h‖ ^ (-β)) * ψ x) := by
          ext x; by_cases hx : x ∈ Ω <;> simp [locG2C, hx]
        rw [hind, integral_indicator hΩ_meas.compl]
        refine setIntegral_congr_fun hΩ_meas.compl fun x _ => ?_
        dsimp only [G3C]
        rw [integral_mul_const]
      rw [← hC_eq]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
      have hEq_ind : ∫ p in Ωᶜ ×ˢ ball (0 : Plane) δ, G3C p =
          ∫ p in Ωᶜ ×ˢ ball (0 : Plane) δ, (Ωᶜ ×ˢ ann ε δ).indicator G3C p := by
        refine setIntegral_congr_fun (hΩ_meas.compl.prod measurableSet_ball) fun ⟨x, h⟩ ⟨hx, hh⟩ => ?_
        by_cases hmem : (x, h) ∈ Ωᶜ ×ˢ ann ε δ
        · rw [indicator_of_mem hmem]
        · rw [indicator_of_notMem hmem]
          have hle : ‖h‖ ≤ ε := by
            by_contra hgt
            push Not at hgt
            exact hmem ⟨hx, hgt, mem_ball_zero_iff.mp hh⟩
          have hnot : x + h ∉ tsupport φ := by
            rw [(localBump x₀ hr).tsupport_eq]
            intro hcl
            have hge := dist_ge_of_notMem_of_mem_closedBall hball3 hx hcl
            have heq : x - (x + h) = -h := by abel
            rw [heq, norm_neg] at hge
            linarith [hε.2]
          have hφ0 : φ (x + h) = 0 := image_eq_zero_of_notMem_tsupport hnot
          simp [G3C, locW, hφ0]
      rw [hEq_ind, setIntegral_indicator (hΩ_meas.compl.prod (measurableSet_ann ε δ)),
        inter_eq_right.mpr (prod_mono Subset.rfl ann_subset_ball)]
    have hcomb := ((hlimA.add hlimB).add hlimC).const_mul (scalingConst δ β)
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hF3 := hF3_int_and_eq ε hε
    have hF3_swap_int : IntegrableOn (F3 ∘ Prod.swap) (annPairs ε δ) volume := by
      have := (hmp_swap.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding).mpr hF3.1
      rwa [swap_preimage_annPairs] at this
    have hF3_swap_eq : ∫ p in annPairs ε δ, (F3 ∘ Prod.swap) p = ∫ p in annPairs ε δ, F3 p := by
      have h1 := hmp_swap.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
        F3 (annPairs ε δ)
      rwa [swap_preimage_annPairs] at h1
    rw [hsym_eq, integral_add hF3.1 hF3_swap_int, hF3_swap_eq, hF3.2]
    ring

lemma multiplier_mul_integral_eq {Ω : Set Plane} {x₀ : Plane} {r δ β : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) {f b u ψ : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hsol : IsSolution Ω δ β f b u)
    (hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_bd : ∀ x : Plane, |ψ x| ≤ 1)
    {ξ : Plane} (hψ_avg : ∀ x h : Plane, ψ (x + h) + ψ (x - h) =
      2 * ψ x * Real.cos (2 * Real.pi * ⟪ξ, h⟫)) :
    multiplier δ β ξ * (∫ x : Plane, locW (localBump x₀ hr) u x * ψ x) =
      ∫ x : Plane, locG Ω δ β f u (localBump x₀ hr) x * ψ x := by
  let φ : Plane → ℝ := localBump x₀ hr
  have h1 := tendsto_I1 (δ := δ) hr hβ0 hβ4 hΩ_meas hΩ_bdd hball3 hsol.2.2.1 hψ_sm.continuous hψ_bd hψ_avg
  have h2 := tendsto_I2 hr hδ hβ4 hΩ_meas hΩ_bdd hball3 hsol hψ_sm
  have h3 := (integrableOn_and_tendsto_I3 hr hβ0 hβ4 hΩ_meas hΩ_bdd hball3 hsol
    hψ_sm.continuous hψ_bd)
  have h23 : Tendsto (fun ε : ℝ => (scalingConst δ β / 2) * ∫ p in annPairs ε δ,
      (locW φ u p.1 - locW φ u p.2) * (ψ p.1 - ψ p.2) * ‖p.1 - p.2‖ ^ (-β))
      (𝓝[>] 0) (𝓝 ((∫ x : Plane, locG1 Ω f φ x * ψ x) + scalingConst δ β *
        ((∫ x : Plane, locG2A Ω δ β u φ x * ψ x) +
         (∫ x : Plane, locG2B Ω δ β u φ x * ψ x) +
         (∫ x : Plane, locG2C Ω δ β u φ x * ψ x)))) := by
    refine (h2.add h3.2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hI1_int := (integrableOn_and_eq_I1 (δ := δ) hr hε hβ0 hΩ_meas hΩ_bdd hball3 hsol.2.2.1
      hψ_sm.continuous hψ_bd hψ_avg).1
    have hI3_int := h3.1 ε hε
    have hsub_int : (∫ p in annPairs ε δ,
        (u p.1 - u p.2) * (φ p.1 * ψ p.1 - φ p.2 * ψ p.2) * ‖p.1 - p.2‖ ^ (-β)) =
        ∫ p in annPairs ε δ,
          ((locW φ u p.1 - locW φ u p.2) * (ψ p.1 - ψ p.2) * ‖p.1 - p.2‖ ^ (-β) -
           (u p.2 * ψ p.1 - u p.1 * ψ p.2) * (φ p.1 - φ p.2) * ‖p.1 - p.2‖ ^ (-β)) := by
      congr 1; ext p; simp only [locW]; ring
    have hadd : (∫ p in annPairs ε δ,
          (u p.1 - u p.2) * (φ p.1 * ψ p.1 - φ p.2 * ψ p.2) * ‖p.1 - p.2‖ ^ (-β)) +
        (∫ p in annPairs ε δ,
          (u p.2 * ψ p.1 - u p.1 * ψ p.2) * (φ p.1 - φ p.2) * ‖p.1 - p.2‖ ^ (-β)) =
        ∫ p in annPairs ε δ,
          (locW φ u p.1 - locW φ u p.2) * (ψ p.1 - ψ p.2) * ‖p.1 - p.2‖ ^ (-β) := by
      rw [hsub_int, integral_sub hI1_int hI3_int]; ring
    change ((scalingConst δ β / 2) * ∫ p in annPairs ε δ,
          (u p.1 - u p.2) * (φ p.1 * ψ p.1 - φ p.2 * ψ p.2) * ‖p.1 - p.2‖ ^ (-β)) +
        ((scalingConst δ β / 2) * ∫ p in annPairs ε δ,
          (u p.2 * ψ p.1 - u p.1 * ψ p.2) * (φ p.1 - φ p.2) * ‖p.1 - p.2‖ ^ (-β)) =
        (scalingConst δ β / 2) * ∫ p in annPairs ε δ,
          (locW φ u p.1 - locW φ u p.2) * (ψ p.1 - ψ p.2) * ‖p.1 - p.2‖ ^ (-β)
    rw [← mul_add, hadd]
  have heq := tendsto_nhds_unique h1 h23
  rw [heq]
  have hmul_int : ∀ g : Plane → ℝ, Integrable g volume → Integrable (fun x => g x * ψ x) volume := by
    intro g hg
    refine hg.norm.mono' (hg.aestronglyMeasurable.mul hψ_sm.continuous.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |g x| * |ψ x| ≤ |g x| * 1 := mul_le_mul_of_nonneg_left (hψ_bd x) (abs_nonneg _)
      _ = |g x| := mul_one _
  have h1i := hmul_int _ (locG1_memLp_and_integrable (x₀ := x₀) hr hΩ_meas hΩ_bdd hf).2
  have h2Ai := hmul_int _ (locG2A_memLp_and_integrable hΩ_meas hΩ_bdd hβ4
    ((localBump x₀ hr).contDiff (n := (⊤ : ℕ∞))) (localBump x₀ hr).hasCompactSupport
    hsol.2.1 hsol.2.2.1 hsol.2.2.2.1).2
  have h2Bi := hmul_int _ (locG2B_memLp_and_integrable (δ := δ) hΩ_meas hΩ_bdd
    ((localBump x₀ hr).contDiff (n := (⊤ : ℕ∞))) (localBump x₀ hr).hasCompactSupport
    hβ4 hsol.2.2.1).2
  have h2Ci := hmul_int _ (locG2C_memLp_and_integrable (δ := δ) hr hβ0 hΩ_meas hΩ_bdd hball3 hsol.2.2.1).2
  have h2AB : Integrable (fun x : Plane =>
      locG2A Ω δ β u φ x * ψ x + locG2B Ω δ β u φ x * ψ x) volume := h2Ai.add h2Bi
  have h2ABC : Integrable (fun x : Plane =>
      (locG2A Ω δ β u φ x * ψ x + locG2B Ω δ β u φ x * ψ x) + locG2C Ω δ β u φ x * ψ x) volume :=
    h2AB.add h2Ci
  have h2ABCc : Integrable (fun x : Plane => scalingConst δ β *
      ((locG2A Ω δ β u φ x * ψ x + locG2B Ω δ β u φ x * ψ x) + locG2C Ω δ β u φ x * ψ x)) volume :=
    h2ABC.const_mul (scalingConst δ β)
  have hG_exp : ∫ x : Plane, locG Ω δ β f u φ x * ψ x =
      ∫ x : Plane, (locG1 Ω f φ x * ψ x + scalingConst δ β *
        ((locG2A Ω δ β u φ x * ψ x + locG2B Ω δ β u φ x * ψ x) + locG2C Ω δ β u φ x * ψ x)) := by
    congr 1; ext x; unfold locG; ring
  rw [hG_exp, integral_add h1i h2ABCc, integral_const_mul, integral_add h2AB h2Ci,
    integral_add h2Ai h2Bi]

/-! ### Section 5: Local continuous representative via Fourier inversion -/

lemma local_continuous_representative {Ω : Set Plane} {x₀ : Plane} {r δ β : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hβ3 : 3 < β) (hβ4 : β < 4)
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) {f b u : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hsol : IsSolution Ω δ β f b u) :
    ∃ g : Plane → ℝ, Continuous g ∧ u =ᵐ[volume.restrict (ball x₀ r)] g := by
  have hβ0 : 0 ≤ β := by linarith
  let φ : Plane → ℝ := localBump x₀ hr
  let w : Plane → ℝ := locW φ u
  let G : Plane → ℝ := locG Ω δ β f u φ
  have hw := locW_memLp_and_integrable hr hΩ_meas hΩ_bdd hball3 hsol.2.2.1
  have hG := locG_memLp_and_integrable hr hβ0 hβ4 hΩ_meas hΩ_bdd hball3 hf hsol
  let wC : Plane → ℂ := fun x => (w x : ℂ)
  let GC : Plane → ℂ := fun x => (G x : ℂ)
  have hwC_int : Integrable wC volume := hw.2.ofReal
  have hGC_int : Integrable GC volume := hG.2.ofReal
  have hwC_L2 : MemLp wC 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hwC_int.aestronglyMeasurable]
    have hsq := (memLp_two_iff_integrable_sq hw.1.aestronglyMeasurable).mp hw.1
    refine hsq.congr (ae_of_all _ fun x => ?_)
    simp [wC, w, φ, Complex.norm_real, sq_abs]
  have hGC_L2 : MemLp GC 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hGC_int.aestronglyMeasurable]
    have hsq := (memLp_two_iff_integrable_sq hG.1.aestronglyMeasurable).mp hG.1
    refine hsq.congr (ae_of_all _ fun x => ?_)
    simp [GC, G, φ, Complex.norm_real, sq_abs]
  -- Fourier identity: `(multiplier δ β ξ : ℂ) * 𝓕 wC ξ = 𝓕 GC ξ` for all `ξ : Plane`
  have hFEq : ∀ ξ : Plane, (multiplier δ β ξ : ℂ) * 𝓕 wC ξ = 𝓕 GC ξ := by
    intro ξ
    have hlin_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane => 2 * Real.pi * ⟪x, ξ⟫) := by
      have heq : (fun x : Plane => 2 * Real.pi * ⟪x, ξ⟫) = fun x => 2 * Real.pi * innerSL ℝ ξ x := by
        ext x; simp [real_inner_comm]
      rw [heq]
      exact contDiff_const.mul (innerSL ℝ ξ).contDiff
    have hcos_eq := multiplier_mul_integral_eq hr hδ hβ0 hβ4 hΩ_meas hΩ_bdd hball3 hf hsol
      (ψ := fun x => Real.cos (2 * Real.pi * ⟪x, ξ⟫))
      (Real.contDiff_cos.comp hlin_sm) (fun x => Real.abs_cos_le_one _)
      (ξ := ξ) (fun x h => by
        rw [inner_add_left, inner_sub_left, mul_add, mul_sub, Real.cos_add, Real.cos_sub,
          real_inner_comm h ξ]
        ring)
    have hsin_eq := multiplier_mul_integral_eq hr hδ hβ0 hβ4 hΩ_meas hΩ_bdd hball3 hf hsol
      (ψ := fun x => -Real.sin (2 * Real.pi * ⟪x, ξ⟫))
      (Real.contDiff_sin.comp hlin_sm).neg (fun x => by rw [abs_neg]; exact Real.abs_sin_le_one _)
      (ξ := ξ) (fun x h => by
        rw [inner_add_left, inner_sub_left, mul_add, mul_sub, Real.sin_add, Real.sin_sub,
          real_inner_comm h ξ]
        ring)
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        fourier_ofReal_re hw.2 ξ, fourier_ofReal_re hG.2 ξ]
      exact hcos_eq
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        fourier_ofReal_im hw.2 ξ, fourier_ofReal_im hG.2 ξ]
      exact hsin_eq
  -- Plancherel + `(1 + m(ξ))⁻¹ ∈ L²` ⇒ `Integrable (𝓕 wC)`
  have hFw_L2 : MemLp (𝓕 wC) 2 volume := memLp_fourier_of_integrable_memLp hwC_int hwC_L2
  have hFG_L2 : MemLp (𝓕 GC) 2 volume := memLp_fourier_of_integrable_memLp hGC_int hGC_L2
  have hFw_sq : Integrable (fun ξ : Plane => ‖𝓕 wC ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hFw_L2.aestronglyMeasurable).mp hFw_L2
  have hFG_sq : Integrable (fun ξ : Plane => ‖𝓕 GC ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hFG_L2.aestronglyMeasurable).mp hFG_L2
  have hinv_sq : Integrable (fun ξ : Plane => (1 + multiplier δ β ξ)⁻¹ ^ 2) volume :=
    integrable_inv_one_add_multiplier_sq hδ hβ3 hβ4
  have hFw_int : Integrable (𝓕 wC) volume := by
    have hdom : Integrable (fun ξ : Plane =>
        (1 + multiplier δ β ξ)⁻¹ ^ 2 / 2 + ‖𝓕 wC ξ‖ ^ 2 + ‖𝓕 GC ξ‖ ^ 2) volume :=
      ((hinv_sq.div_const 2).add hFw_sq).add hFG_sq
    refine hdom.mono' hFw_L2.aestronglyMeasurable ?_
    filter_upwards with ξ
    have hm : 0 ≤ multiplier δ β ξ := multiplier_nonneg hδ hβ4 ξ
    have hden : 0 < 1 + multiplier δ β ξ := by linarith
    have hmul_norm : multiplier δ β ξ * ‖𝓕 wC ξ‖ = ‖𝓕 GC ξ‖ := by
      rw [← hFEq ξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm]
    have hfact : ‖𝓕 wC ξ‖ = (1 + multiplier δ β ξ)⁻¹ * (‖𝓕 wC ξ‖ + ‖𝓕 GC ξ‖) := by
      rw [← hmul_norm]
      have : ‖𝓕 wC ξ‖ + multiplier δ β ξ * ‖𝓕 wC ξ‖ = (1 + multiplier δ β ξ) * ‖𝓕 wC ξ‖ := by ring
      rw [this, inv_mul_cancel_left₀ hden.ne']
    set a := (1 + multiplier δ β ξ)⁻¹
    set b := ‖𝓕 wC ξ‖
    set c := ‖𝓕 GC ξ‖
    have h1 : a * (b + c) ≤ (a ^ 2 + (b + c) ^ 2) / 2 := by nlinarith [sq_nonneg (a - (b + c))]
    have h2 : (b + c) ^ 2 / 2 ≤ b ^ 2 + c ^ 2 := by nlinarith [sq_nonneg (b - c)]
    calc b = a * (b + c) := hfact
      _ ≤ (a ^ 2 + (b + c) ^ 2) / 2 := h1
      _ ≤ a ^ 2 / 2 + b ^ 2 + c ^ 2 := by linarith [h2]
  -- Fourier inversion gives continuous representative `g_loc = Re (𝓕⁻ (𝓕 wC))`
  rcases continuous_fourierInv_and_ae_eq hwC_int hFw_int with ⟨hcont_inv, hae_inv⟩
  let g_loc : Plane → ℝ := fun x => (𝓕⁻ (𝓕 wC) x).re
  refine ⟨g_loc, Complex.continuous_re.comp hcont_inv, ?_⟩
  have hae_res : 𝓕⁻ (𝓕 wC) =ᵐ[volume.restrict (ball x₀ r)] wC :=
    ae_restrict_of_ae hae_inv
  filter_upwards [hae_res, ae_restrict_mem measurableSet_ball] with x hx hxb
  have hre : (𝓕⁻ (𝓕 wC) x).re = (wC x).re := congrArg Complex.re hx
  have hφ1 : φ x = 1 :=
    (localBump x₀ hr).one_of_mem_closedBall (ball_subset_closedBall hxb)
  change u x = (𝓕⁻ (𝓕 wC) x).re
  rw [hre]
  simp [wC, w, locW, hφ1]

/-! ### Section 6: Gluing local continuous representatives over open `Ω` -/

lemma isOpen_of_hasSmoothBoundary {Ω : Set Plane} (hsm : HasSmoothBoundary Ω) : IsOpen Ω := by
  rcases hsm with ⟨φ, hφ_sm, hΩ_eq, _⟩
  rw [hΩ_eq]
  exact isOpen_lt hφ_sm.continuous continuous_const

lemma continuous_eq_on_inter_of_ae_eq {U : Set Plane} {u g₁ g₂ : Plane → ℝ}
    (hU : IsOpen U) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (h1 : u =ᵐ[volume.restrict U] g₁) (h2 : u =ᵐ[volume.restrict U] g₂) :
    EqOn g₁ g₂ U := by
  intro x hx
  by_contra hne
  let V : Set Plane := U ∩ {y : Plane | g₁ y ≠ g₂ y}
  have hV_open : IsOpen V := hU.inter (isOpen_ne_fun hg₁ hg₂)
  have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨x, hx, hne⟩
  have hae : g₁ =ᵐ[volume.restrict U] g₂ := h1.symm.trans h2
  have hzero : volume V = 0 := by
    rw [EventuallyEq, ae_restrict_iff' hU.measurableSet] at hae
    rw [ae_iff] at hae
    have heq : {y : Plane | ¬(y ∈ U → g₁ y = g₂ y)} = V := by
      ext y; simp [V, Classical.not_imp]
    rwa [heq] at hae
  exact hV_pos.ne' hzero

lemma main_proof :
    ∀ (Ω : Set Plane) (δ β : ℝ) (f b u : Plane → ℝ),
      IsConnected Ω → Bornology.IsBounded Ω → HasSmoothBoundary Ω →
      0 < δ → 3 < β → β < 4 →
      MemLp f 2 (volume.restrict Ω) →
      IsSolution Ω δ β f b u →
      ∃ g : Plane → ℝ, ContinuousOn g Ω ∧ u =ᵐ[volume.restrict Ω] g := by
  classical
  intro Ω δ β f b u _hΩ_conn hΩ_bdd hΩ_sm hδ hβ3 hβ4 hf hsol
  have hΩ_open : IsOpen Ω := isOpen_of_hasSmoothBoundary hΩ_sm
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  -- For each `x : Ω`, choose a small ball `ball x.1 (r x)` and continuous local representative `g x`
  have hloc : ∀ x : Ω, ∃ (r : ℝ) (g : Plane → ℝ),
      0 < r ∧ ball x.1 r ⊆ Ω ∧ Continuous g ∧ u =ᵐ[volume.restrict (ball x.1 r)] g := by
    intro x
    rcases Metric.isOpen_iff.mp hΩ_open x.1 x.2 with ⟨ε, hε, hball⟩
    let r : ℝ := ε / 4
    have hr : 0 < r := by positivity
    have hball3 : closedBall x.1 (3 * r) ⊆ Ω := by
      refine (closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
    rcases local_continuous_representative hr hδ hβ3 hβ4 hΩ_meas hΩ_bdd hball3 hf hsol with ⟨g, hg, hae⟩
    exact ⟨r, g, hr, (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hball3,
      hg, hae⟩
  choose r g hr hsub hg hae using hloc
  -- Second-countable Lindelöf subcover of `Ω`
  have hcover : (⋃ x : Ω, ball x.1 (r x)) = Ω := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨x, hx⟩; exact hsub x hx
    · intro hy; exact ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩
  rcases TopologicalSpace.isOpen_iUnion_countable (fun x : Ω => ball x.1 (r x))
      (fun _ => isOpen_ball) with ⟨T, hT_count, hT_union⟩
  rw [hcover] at hT_union
  -- Pairwise agreement on overlaps
  have hagree : ∀ x₁ x₂ : Ω, EqOn (g x₁) (g x₂) (ball x₁.1 (r x₁) ∩ ball x₂.1 (r x₂)) := by
    intro x₁ x₂
    have h1 : u =ᵐ[volume.restrict (ball x₁.1 (r x₁) ∩ ball x₂.1 (r x₂))] g x₁ :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae x₁)
    have h2 : u =ᵐ[volume.restrict (ball x₁.1 (r x₁) ∩ ball x₂.1 (r x₂))] g x₂ :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae x₂)
    exact continuous_eq_on_inter_of_ae_eq (isOpen_ball.inter isOpen_ball) (hg x₁) (hg x₂) h1 h2
  -- Define glued function `G`
  let G : Plane → ℝ := fun y =>
    if hy : ∃ x ∈ T, y ∈ ball x.1 (r x) then g hy.choose y else 0
  have hG_eq : ∀ x ∈ T, EqOn G (g x) (ball x.1 (r x)) := by
    intro x hx y hy
    have hex : ∃ z ∈ T, y ∈ ball z.1 (r z) := ⟨x, hx, hy⟩
    simp only [G, dif_pos hex]
    exact hagree hex.choose x ⟨hex.choose_spec.2, hy⟩
  refine ⟨G, ?_, ?_⟩
  · -- `ContinuousOn G Ω`
    intro y hy
    have hyU : y ∈ ⋃ x ∈ T, ball x.1 (r x) := hT_union.symm ▸ hy
    simp only [mem_iUnion] at hyU
    rcases hyU with ⟨x, hx, hyb⟩
    have hcat : ContinuousAt G y := by
      have hev : G =ᶠ[𝓝 y] g x :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hyb) fun z hz => hG_eq x hx hz
      exact (hg x).continuousAt.congr hev.symm
    exact hcat.continuousWithinAt
  · -- `u =ᵐ[volume.restrict Ω] G`
    rw [EventuallyEq, ae_restrict_iff' hΩ_meas, ae_iff]
    have hbad_sub : {y : Plane | ¬(y ∈ Ω → u y = G y)} ⊆
        ⋃ x ∈ T, {y : Plane | y ∈ ball x.1 (r x) ∧ u y ≠ g x y} := by
      intro y hy
      simp only [mem_ofPred_eq, Classical.not_imp] at hy
      have hyU : y ∈ ⋃ x ∈ T, ball x.1 (r x) := hT_union.symm ▸ hy.1
      simp only [mem_iUnion] at hyU ⊢
      rcases hyU with ⟨x, hx, hyb⟩
      refine ⟨x, hx, hyb, ?_⟩
      rw [← hG_eq x hx hyb]
      exact hy.2
    refine measure_mono_null hbad_sub ((measure_biUnion_null_iff hT_count).mpr fun x _ => ?_)
    have hxae := hae x
    rw [EventuallyEq, ae_restrict_iff' measurableSet_ball, ae_iff] at hxae
    have heq : {y : Plane | y ∈ ball x.1 (r x) ∧ u y ≠ g x y} =
        {y : Plane | ¬(y ∈ ball x.1 (r x) → u y = g x y)} := by
      ext y; simp [Classical.not_imp]
    rwa [heq]

end Arxiv250705034Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_05034.main :=
  Arxiv250705034Proof.main_proof
