import OMAStatements.S_mo_375939

-- Adapted from the Apache-2.0 open batch PR #192093 by xor2k.

/-!
The angle of the ratio of the two scales has density $2/π$ on the first quadrant.
For each candidate edge, the direction of its supporting line determines this angle by the
ratio of the two unscaled projections. Changing variables to the direction of the normal
reduces the expected count to an integral of the angular derivative of this ratio.
Gaussian rotation invariance and the independence of the two projection maxima give a
uniform bound of $49/5$.
-/

namespace OMA.Proof_mo_375939

open OMA.S_mo_375939 MeasureTheory ProbabilityTheory Set Real Filter
open scoped Classical ENNReal NNReal Topology

noncomputable section

private abbrev γ : Measure ℝ := gaussianReal 0 1
private abbrev Γ : Measure (ℝ × ℝ) := gauss2

private def proj (p : ℝ × ℝ) (θ : ℝ) : ℝ := cos θ * p.1 + sin θ * p.2

private def perp (p : ℝ × ℝ) (θ : ℝ) : ℝ := -sin θ * p.1 + cos θ * p.2

private def wedge (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

private def directions : Set ℝ := Ioc (-π) π

private def wins {n : ℕ} (X : Fin n → ℝ × ℝ) (i : Fin n) (θ : ℝ) : Prop :=
  ∀ k, k ≠ i → proj (X k) θ < proj (X i) θ

/- The change of variables from support directions to angles of scale ratios. -/

private def angleRatio (p q : ℝ × ℝ) (θ : ℝ) : ℝ := arctan (proj p θ / proj q θ)

private def rate (p q : ℝ × ℝ) (θ : ℝ) : ℝ :=
  |wedge p q| / (proj p θ ^ 2 + proj q θ ^ 2)

private lemma hasDerivAt_proj (p : ℝ × ℝ) (θ : ℝ) :
    HasDerivAt (proj p) (perp p θ) θ :=
  ((hasDerivAt_cos θ).mul_const p.1).add ((hasDerivAt_sin θ).mul_const p.2)

private lemma wedge_rotate (p q : ℝ × ℝ) (θ : ℝ) :
    proj p θ * perp q θ - perp p θ * proj q θ = wedge p q := by
  have h := sin_sq_add_cos_sq θ
  unfold proj perp wedge
  linear_combination (p.1 * q.2 - p.2 * q.1) * h

private lemma derivative_ratio (p q : ℝ × ℝ) {θ : ℝ} (h : proj q θ ≠ 0) :
    HasDerivAt (angleRatio p q) (-wedge p q / (proj p θ ^ 2 + proj q θ ^ 2)) θ := by
  have hd := (hasDerivAt_arctan (proj p θ / proj q θ)).comp θ
    ((hasDerivAt_proj p θ).div (hasDerivAt_proj q θ) h)
  convert hd using 1 <;> try rfl
  have hs : proj p θ ^ 2 + proj q θ ^ 2 ≠ 0 := by positivity
  field_simp [h, hs]
  linear_combination (proj p θ ^ 2 + proj q θ ^ 2) * wedge_rotate p q θ

private lemma angleRatio_injOn (p q : ℝ × ℝ) (h : wedge p q ≠ 0) (e : ℝ) :
    InjOn (angleRatio p q) (directions ∩ {θ | 0 < e * proj q θ}) := by
  intro x hx y hy he
  have hxq : proj q x ≠ 0 := by intro H; simp [H] at hx
  have hyq : proj q y ≠ 0 := by intro H; simp [H] at hy
  have hv := (div_eq_div_iff hxq hyq).mp (arctan_injective he)
  let c := proj q y / proj q x
  have hc : 0 < c := by
    have hhx : 0 < e * proj q x := hx.2
    have hhy : 0 < e * proj q y := hy.2
    have H : 0 < (e * proj q y) / (e * proj q x) := div_pos hhy hhx
    rwa [mul_div_mul_left _ _ (left_ne_zero_of_mul hhx.ne')] at H
  have hq : proj q y = c * proj q x := by dsimp [c]; field_simp
  have hp : proj p y = c * proj p x := by
    dsimp [c]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hxq).2
    linear_combination -hv
  have hu : cos y = c * cos x := by
    apply (mul_left_cancel₀ h)
    unfold proj wedge at *
    linear_combination q.2 * hp - p.2 * hq
  have hw : sin y = c * sin x := by
    apply (mul_left_cancel₀ h)
    unfold proj wedge at *
    linear_combination p.1 * hq - q.1 * hp
  have hc2 : c ^ 2 = 1 := by
    have hh := sin_sq_add_cos_sq y
    rw [hu, hw] at hh
    linear_combination hh - c ^ 2 * sin_sq_add_cos_sq x
  have hc1 : c = 1 := by nlinarith
  have harg := congrArg Complex.arg (show (↑(cos y) + ↑(sin y) * Complex.I : ℂ) =
      ↑(cos x) + ↑(sin x) * Complex.I by rw [hu, hw, hc1, one_mul, one_mul])
  push_cast at harg
  rwa [Complex.arg_cos_add_sin_mul_I hy.1, Complex.arg_cos_add_sin_mul_I hx.1, eq_comm] at harg

private def chamber {n m : ℕ} (X : Fin n → ℝ × ℝ) (Y : Fin m → ℝ × ℝ)
    (i : Fin n) (j : Fin m) (e : ℝ) : Set ℝ :=
  {θ ∈ directions | wins X i θ ∧ wins Y j θ ∧
    0 < e * proj (X i) θ ∧ 0 < e * proj (Y j) θ}

private lemma measurable_chamber {n m : ℕ} (X : Fin n → ℝ × ℝ) (Y : Fin m → ℝ × ℝ)
    (i : Fin n) (j : Fin m) (e : ℝ) : MeasurableSet (chamber X Y i j e) := by
  unfold chamber wins
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine measurableSet_Ioc.inter
    ((MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_).inter
    ((MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_).inter
    ((measurableSet_lt measurable_const (by unfold proj; fun_prop)).inter
     (measurableSet_lt measurable_const (by unfold proj; fun_prop))))) <;>
  exact measurableSet_lt (by unfold proj; fun_prop) (by unfold proj; fun_prop)

private lemma volume_angleRatio {n m : ℕ} (X : Fin n → ℝ × ℝ) (Y : Fin m → ℝ × ℝ)
    (i : Fin n) (j : Fin m) (e : ℝ) (h : wedge (X i) (Y j) ≠ 0) :
    volume (angleRatio (X i) (Y j) '' chamber X Y i j e) =
      ∫⁻ θ in chamber X Y i j e, ENNReal.ofReal (rate (X i) (Y j) θ) := by
  have hn : ∀ θ ∈ chamber X Y i j e, proj (Y j) θ ≠ 0 := by
    intro θ hθ hz
    have := hθ.2.2.2.2
    simp [hz] at this
  have hsub : chamber X Y i j e ⊆ directions ∩ {θ | 0 < e * proj (Y j) θ} :=
    fun _ hθ => ⟨hθ.1, hθ.2.2.2.2⟩
  have hi := lintegral_image_eq_lintegral_abs_deriv_mul (measurable_chamber X Y i j e)
    (fun θ hθ => (derivative_ratio _ _ (hn θ hθ)).hasDerivWithinAt)
    ((angleRatio_injOn _ _ h e).mono hsub)
    (fun _ => 1)
  rw [← setLIntegral_one, hi]
  apply lintegral_congr
  intro θ
  simp [rate, abs_div, abs_of_nonneg (show 0 ≤ proj (X i) θ ^ 2 + proj (Y j) θ ^ 2 by positivity)]

private def scaleAngle (p : ℝ × ℝ) : ℝ := arctan (|p.2| / |p.1|)

private def edgeAt {n m : ℕ} (X : Fin n → ℝ × ℝ) (Y : Fin m → ℝ × ℝ)
    (i : Fin n) (j : Fin m) (p : ℝ × ℝ) : Prop :=
  IsNewEdge (fun k => scale |p.1| (X k)) (fun l => scale |p.2| (Y l)) i j

private lemma proj_pair_ne (p q : ℝ × ℝ) (hw : wedge p q ≠ 0) (θ : ℝ)
    (hp : proj p θ = 0) (hq : proj q θ = 0) : False := by
  apply hw
  rw [← wedge_rotate _ _ θ, hp, hq]
  ring

/- A strict cross-edge has an outer normal at which its endpoints are the two strict maxima. -/

private lemma edgeAt_mem_image {n m : ℕ} {X : Fin n → ℝ × ℝ} {Y : Fin m → ℝ × ℝ}
    {i : Fin n} {j : Fin m} {p : ℝ × ℝ} (h : edgeAt X Y i j p) (h₁ : p.1 ≠ 0)
    (h₂ : p.2 ≠ 0) (hw : wedge (X i) (Y j) ≠ 0) :
    scaleAngle p ∈ angleRatio (X i) (Y j) '' chamber X Y i j 1 ∪
      angleRatio (X i) (Y j) '' chamber X Y i j (-1) := by
  let a := |p.1|
  let b := |p.2|
  have ha : 0 < a := abs_pos.mpr h₁
  have hb : 0 < b := abs_pos.mpr h₂
  let u := scale a (X i)
  let v := scale b (Y j)
  have huv : u ≠ v := by
    intro H
    have H₁ := congrArg Prod.fst H
    have H₂ := congrArg Prod.snd H
    change a * (X i).1 = b * (Y j).1 at H₁
    change a * (X i).2 = b * (Y j).2 at H₂
    have H₃ : b * wedge (X i) (Y j) = 0 := by
      unfold wedge
      linear_combination -(X i).1 * H₂ + (X i).2 * H₁
    exact (mul_ne_zero hb.ne' hw) H₃
  obtain ⟨e, he, heX, heY⟩ : ∃ e : ℝ, e ≠ 0 ∧
      (∀ k, k ≠ i → e * cross u v (scale a (X k)) < 0) ∧
      (∀ l, l ≠ j → e * cross u v (scale b (Y l)) < 0) := by
    rcases h with h | h
    · exact ⟨-1, by norm_num, fun k hk => by linarith [h.1 k hk],
        fun l hl => by linarith [h.2 l hl]⟩
    · exact ⟨1, by norm_num, fun k hk => by simpa using h.1 k hk,
        fun l hl => by simpa using h.2 l hl⟩
  let z : ℂ := ⟨-e * (v.2 - u.2), e * (v.1 - u.1)⟩
  let θ := Complex.arg z
  have hz : z ≠ 0 := by
    intro H
    apply huv
    ext
    · have H' := congrArg Complex.im H
      change e * (v.1 - u.1) = 0 at H'
      linarith [(mul_eq_zero.mp H').resolve_left he]
    · have H' := congrArg Complex.re H
      change -e * (v.2 - u.2) = 0 at H'
      linarith [(mul_eq_zero.mp H').resolve_left (neg_ne_zero.mpr he)]
  have hh : ∀ w, ‖z‖ * (proj w θ - proj u θ) = e * cross u v w := by
    intro w
    have hc : ‖z‖ * cos θ = -e * (v.2 - u.2) := Complex.norm_mul_cos_arg z
    have hs : ‖z‖ * sin θ = e * (v.1 - u.1) := Complex.norm_mul_sin_arg z
    unfold proj cross
    linear_combination (w.1 - u.1) * hc + (w.2 - u.2) * hs
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have ht : proj v θ = proj u θ := by
    have heq : ‖z‖ * (proj v θ - proj u θ) = 0 := by rw [hh]; unfold cross; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hnorm.ne')
  have hs (c : ℝ) (w : ℝ × ℝ) : proj (scale c w) θ = c * proj w θ := by
    unfold proj scale
    dsimp
    ring
  have hX : wins X i θ := by
    intro k hk
    have H := hh (scale a (X k))
    have H' := heX k hk
    rw [← H, show u = scale a (X i) by rfl, hs, hs] at H'
    exact (mul_lt_mul_iff_right₀ ha).mp (sub_neg.mp ((smul_neg_iff_of_pos_left hnorm).mp H'))
  have hY : wins Y j θ := by
    intro l hl
    have H := hh (scale b (Y l))
    have H' := heY l hl
    rw [← H, ← ht, show v = scale b (Y j) by rfl, hs, hs] at H'
    exact (mul_lt_mul_iff_right₀ hb).mp (sub_neg.mp ((smul_neg_iff_of_pos_left hnorm).mp H'))
  change proj (scale b (Y j)) θ = proj (scale a (X i)) θ at ht
  rw [hs, hs] at ht
  have hu : proj (X i) θ ≠ 0 := by
    intro H
    have Hv : proj (Y j) θ = 0 := by
      rw [H, mul_zero] at ht
      exact (mul_eq_zero.mp ht).resolve_left hb.ne'
    exact proj_pair_ne _ _ hw θ H Hv
  have hq : proj (Y j) θ ≠ 0 := by
    intro H
    rw [H, mul_zero, eq_comm] at ht
    exact hu ((mul_eq_zero.mp ht).resolve_left ha.ne')
  have hratio : angleRatio (X i) (Y j) θ = scaleAngle p := by
    unfold angleRatio scaleAngle
    congr 1
    exact (div_eq_div_iff hq ha.ne').mpr (by linarith only [ht])
  have hθ : θ ∈ directions := Complex.arg_mem_Ioc z
  rcases hu.lt_or_gt with hneg | hpos
  · right
    refine ⟨θ, ⟨hθ, hX, hY, by simpa using hneg, ?_⟩, hratio⟩
    have H : b * proj (Y j) θ < 0 := ht ▸ mul_neg_of_pos_of_neg ha hneg
    simpa using (smul_neg_iff_of_pos_left hb).mp H
  · left
    refine ⟨θ, ⟨hθ, hX, hY, by simpa using hpos, ?_⟩, hratio⟩
    have H : 0 < b * proj (Y j) θ := ht ▸ mul_pos ha hpos
    simpa using (mul_pos_iff_of_pos_left hb).mp H

/- The planar normal is rotation invariant and has uniform polar angle. -/

private def radialDensity (r : ℝ) : ℝ := (2 * π)⁻¹ * exp (-r / 2)

private lemma gauss2_density :
    Γ = volume.withDensity (fun p : ℝ × ℝ => ENNReal.ofReal (radialDensity (p.1 ^ 2 + p.2 ^ 2))) := by
  rw [Γ, gauss2, gaussianReal_of_var_ne_zero _ one_ne_zero,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  congr 1
  ext p
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, radialDensity]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show -(p.1 ^ 2 + p.2 ^ 2) / 2 = -p.1 ^ 2 / 2 + -p.2 ^ 2 / 2 by ring, exp_add]
  have h := sq_sqrt (show 0 ≤ 2 * π by positivity)
  calc
    _ = (√(2 * π) ^ 2)⁻¹ * (exp (-p.1 ^ 2 / 2) * exp (-p.2 ^ 2 / 2)) := by ring
    _ = _ := by rw [h]

private lemma gauss2_measurePreserving_linear (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    (hd : L.det = 1) (hs : ∀ p, (L p).1 ^ 2 + (L p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2) :
    MeasurePreserving L Γ Γ := by
  have hm := L.continuous_of_finiteDimensional.measurable
  have hv : MeasurePreserving L volume volume := by
    refine ⟨hm, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by simp [hd]), hd]
    simp
  refine ⟨hm, ?_⟩
  ext s hsm
  rw [Measure.map_apply hm hsm, gauss2_density, withDensity_apply _ (hm hsm), withDensity_apply _ hsm,
    ← lintegral_indicator (hm hsm), ← lintegral_indicator hsm]
  rw [← hv.lintegral_comp (Measurable.indicator (by unfold radialDensity; fun_prop) hsm)]
  apply lintegral_congr
  intro p
  by_cases hp : L p ∈ s <;> simp [hp, hs, Set.mem_preimage]

private def rotation (c s : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![c, s; -s, c]

private lemma rotation_apply (c s : ℝ) (p : ℝ × ℝ) :
    rotation c s p = (c * p.1 + s * p.2, -s * p.1 + c * p.2) := by
  simp [rotation, Matrix.toLin_finTwoProd]

private lemma rotation_preserves (c s : ℝ) (hc : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (rotation c s) Γ Γ := by
  apply gauss2_measurePreserving_linear
  · simp only [rotation, LinearMap.det_toLin, Matrix.det_fin_two_of]
    linear_combination hc
  · intro p
    rw [rotation_apply]
    dsimp
    linear_combination (p.1 ^ 2 + p.2 ^ 2) * hc

private lemma projection_rotation_preserves (θ : ℝ) :
    MeasurePreserving (fun p => (proj p θ, perp p θ)) Γ Γ := by
  convert rotation_preserves (cos θ) (sin θ) (cos_sq_add_sin_sq θ) using 1
  ext p <;> simp [rotation_apply, proj, perp]

private local instance : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
private local instance : IsProbabilityMeasure Γ := by
  unfold Γ gauss2
  infer_instance

private lemma gamma_ae_ne (x : ℝ) : ∀ᵐ y ∂γ, y ≠ x := by
  rw [ae_iff]
  simp

private lemma gauss2_ae_axes : ∀ᵐ p ∂Γ, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  change ∀ᵐ p ∂(γ).prod γ, p.1 ≠ 0 ∧ p.2 ≠ 0
  rw [Measure.ae_prod_iff_ae_ae (by measurability)]
  filter_upwards [gamma_ae_ne 0] with x hx
  filter_upwards [gamma_ae_ne 0] with y hy
  exact ⟨hx, hy⟩

private lemma gauss2_ae_wedge (p : ℝ × ℝ) (hp : p.1 ≠ 0) :
    ∀ᵐ q ∂Γ, wedge p q ≠ 0 := by
  change ∀ᵐ q ∂(γ).prod γ, wedge p q ≠ 0
  rw [Measure.ae_prod_iff_ae_ae (by unfold wedge; measurability)]
  apply ae_of_all
  intro x
  filter_upwards [gamma_ae_ne (p.2 * x / p.1)] with y hy
  change p.1 * y - p.2 * x ≠ 0
  intro H
  apply hy
  field_simp
  linarith

private def planarSampleLaw (n : ℕ) : Measure (Fin n → ℝ × ℝ) := Measure.pi fun _ => Γ
private def realSampleLaw (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => γ

private local instance (n : ℕ) : IsProbabilityMeasure (planarSampleLaw n) := by unfold planarSampleLaw; infer_instance
private local instance (n : ℕ) : IsProbabilityMeasure (realSampleLaw n) := by unfold realSampleLaw; infer_instance

private lemma eval_planarSample (n : ℕ) (i : Fin n) :
    MeasurePreserving (fun X => X i) (planarSampleLaw n) Γ := measurePreserving_eval _ i

private lemma ae_wedge_pair {n m : ℕ} (i : Fin n) (j : Fin m) :
    ∀ᵐ (XY : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ)) ∂(planarSampleLaw n).prod (planarSampleLaw m),
      wedge (XY.1 i) (XY.2 j) ≠ 0 := by
  rw [Measure.ae_prod_iff_ae_ae (by unfold wedge; measurability)]
  filter_upwards [(eval_planarSample n i).quasiMeasurePreserving.ae (gauss2_ae_axes)] with X hX
  exact (eval_planarSample m j).quasiMeasurePreserving.ae (gauss2_ae_wedge (X i) hX.1)

private lemma image_chamber_measurable {n m : ℕ} (X : Fin n → ℝ × ℝ) (Y : Fin m → ℝ × ℝ)
    (i : Fin n) (j : Fin m) (e : ℝ) (h : wedge (X i) (Y j) ≠ 0) :
    MeasurableSet (angleRatio (X i) (Y j) '' chamber X Y i j e) := by
  apply (measurable_chamber X Y i j e).image_of_measurable_injOn
  · unfold angleRatio proj
    fun_prop
  · have hsub : chamber X Y i j e ⊆ directions ∩ {θ | 0 < e * proj (Y j) θ} :=
      fun _ hθ => ⟨hθ.1, hθ.2.2.2.2⟩
    exact (angleRatio_injOn _ _ h e).mono hsub

private def radialMass : ENNReal :=
  ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (radialDensity (r ^ 2))

private lemma polar_probability (f : ℝ × ℝ → ENNReal) (g : ℝ → ENNReal)
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ r > 0, ∀ θ ∈ Ioo (-π) π, f (r * cos θ, r * sin θ) = g θ) :
    ∫⁻ p, f p ∂Γ = radialMass * ∫⁻ θ in Ioo (-π) π, g θ := by
  rw [gauss2_density, lintegral_withDensity_eq_lintegral_mul _ (by unfold radialDensity; fun_prop) hf,
    ← lintegral_comp_polarCoord_symm]
  calc
    _ = ∫⁻ p in polarCoord.target,
        (ENNReal.ofReal p.1 * ENNReal.ofReal (radialDensity (p.1 ^ 2))) * g p.2 := by
      refine setLIntegral_congr_fun polarCoord.open_target.measurableSet ?_
      intro p hp
      have hp₁ : 0 < p.1 := hp.1
      have hp₂ : p.2 ∈ Ioo (-π) π := hp.2
      have hr : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
        linear_combination p.1 ^ 2 * cos_sq_add_sin_sq p.2
      simp only [polarCoord_symm_apply, smul_eq_mul, Pi.mul_apply, hr, h _ hp₁ _ hp₂, mul_assoc]
    _ = _ := by
      rw [polarCoord_target]
      change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        (ENNReal.ofReal p.1 * ENNReal.ofReal (radialDensity (p.1 ^ 2))) * g p.2
          ∂(volume : Measure ℝ).prod volume = _
      rw [← Measure.prod_restrict]
      have hf' : Measurable (fun r : ℝ => ENNReal.ofReal r * ENNReal.ofReal (radialDensity (r ^ 2))) := by
        unfold radialDensity
        fun_prop
      exact lintegral_prod_mul hf'.aemeasurable hg.aemeasurable

private lemma radialMass_eq : radialMass = (ENNReal.ofReal (2 * π))⁻¹ := by
  have h := polar_probability (fun _ => 1) (fun _ => 1) measurable_const measurable_const
    (fun _ _ _ _ => rfl)
  have hπ : 0 < 2 * π := by positivity
  rw [lintegral_const, measure_univ, mul_one, setLIntegral_one, Real.volume_Ioo,
    show π - -π = 2 * π by ring] at h
  rw [← one_div, ENNReal.eq_div_iff (by positivity) ENNReal.ofReal_ne_top]
  simpa [mul_comm, div_eq_mul_inv] using h.symm

private lemma scaleAngle_polar (r θ : ℝ) (hr : 0 < r) :
    scaleAngle (r * cos θ, r * sin θ) = arctan |tan θ| := by
  unfold scaleAngle
  dsimp only
  rw [abs_mul, abs_mul, abs_of_pos hr, mul_div_mul_left _ _ hr.ne', tan_eq_sin_div_cos, abs_div]

private lemma arctan_abs_tan (θ : ℝ) (h₁ : 0 ≤ θ) (h₂ : θ < π / 2) :
    arctan |tan θ| = θ := by
  rw [abs_of_nonneg (tan_nonneg_of_nonneg_of_le_pi_div_two h₁ h₂.le),
    arctan_tan (by linarith [pi_pos]) h₂]

private lemma angle_preimage_le (S : Set ℝ) (hS : MeasurableSet S) :
    volume (Ioo (-π) π ∩ (fun θ => arctan |tan θ|) ⁻¹' S) ≤ 4 * volume S := by
  let E : Set ℝ := {-(π / 2), π / 2}
  let A : Set ℝ := (fun x : ℝ => -x) ⁻¹' S
  let B : Set ℝ := (fun x : ℝ => π - x) ⁻¹' S
  let C : Set ℝ := (fun x : ℝ => x + π) ⁻¹' S
  have hsub : Ioo (-π) π ∩ (fun θ => arctan |tan θ|) ⁻¹' S ⊆
      (((S ∪ A) ∪ B) ∪ C) ∪ E := by
    rintro θ ⟨⟨hlo, hhi⟩, h⟩
    change arctan |tan θ| ∈ S at h
    rcases lt_trichotomy θ (-(π / 2)) with hl | rfl | hl
    · left; right
      change θ + π ∈ S
      rwa [← tan_add_pi, arctan_abs_tan _ (by linarith) (by linarith)] at h
    · right; simp [E]
    rcases lt_trichotomy θ (π / 2) with hh | rfl | hh
    · rcases le_or_gt 0 θ with hθ | hθ
      · left; left; left; left
        rwa [arctan_abs_tan _ hθ hh] at h
      · left; left; left; right
        change -θ ∈ S
        rwa [← abs_neg (tan θ), ← tan_neg, arctan_abs_tan _ (by linarith) (by linarith)] at h
    · right; simp [E]
    · left; left; right
      change π - θ ∈ S
      rwa [← abs_neg (tan θ), ← tan_pi_sub, arctan_abs_tan _ (by linarith) (by linarith)] at h
  have hA : volume A = volume S := (Measure.measurePreserving_neg volume).measure_preimage hS.nullMeasurableSet
  have hB : volume B = volume S := (volume.measurePreserving_sub_left π).measure_preimage hS.nullMeasurableSet
  have hC : volume C = volume S := (measurePreserving_add_right volume π).measure_preimage hS.nullMeasurableSet
  have hE : volume E = 0 := (Set.toFinite E).countable.measure_zero _
  calc
    _ ≤ volume ((((S ∪ A) ∪ B) ∪ C) ∪ E) := measure_mono hsub
    _ ≤ ((volume S + volume A) + volume B) + volume C + volume E := by
      exact (measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)) le_rfl)
    _ = _ := by rw [hA, hB, hC, hE, add_zero]; ring

private lemma scaleAngle_measure_le (S : Set ℝ) (hs : MeasurableSet S) :
    Γ (scaleAngle ⁻¹' S) ≤ (radialMass * 4) * volume S := by
  have hsm : MeasurableSet (scaleAngle ⁻¹' S) := (by unfold scaleAngle; fun_prop : Measurable scaleAngle) hs
  have ht : MeasurableSet ((fun θ => arctan |tan θ|) ⁻¹' S) := (by simp only [tan_eq_sin_div_cos]; fun_prop :
    Measurable (fun θ => arctan |tan θ|)) hs
  let f := (scaleAngle ⁻¹' S).indicator (fun _ => (1 : ENNReal))
  let g := ((fun θ => arctan |tan θ|) ⁻¹' S).indicator (fun _ => (1 : ENNReal))
  have heq : ∀ r > 0, ∀ θ ∈ Ioo (-π) π, f (r * cos θ, r * sin θ) = g θ := by
    intro r hr θ _
    by_cases h : arctan |tan θ| ∈ S <;> simp [f, g, h, scaleAngle_polar _ _ hr]
  have h := polar_probability f g (measurable_const.indicator hsm) (measurable_const.indicator ht) heq
  unfold f g at h
  rw [lintegral_indicator_const hsm, lintegral_indicator_const ht,
    Measure.restrict_apply ht, inter_comm, one_mul, one_mul] at h
  rw [h, mul_assoc]
  exact mul_le_mul_right (angle_preimage_le _ hs) _

private lemma measurable_strict_max {α : Type*} [MeasurableSpace α] {n : ℕ}
    (P : Fin n → α → ℝ) (hP : ∀ k, Measurable (P k)) (i : Fin n) :
    MeasurableSet {w | ∀ k, k ≠ i → P k w < P i w} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_lt (hP k) (hP i)

private def edgeWeight {n m : ℕ} (i : Fin n) (j : Fin m)
    (ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ) : ENNReal :=
  {ω | edgeAt ω.1 ω.2.1 i j ω.2.2}.indicator (fun _ => 1) ω

private lemma edgeWeight_measurable {n m : ℕ} (i : Fin n) (j : Fin m) :
    Measurable (edgeWeight i j) := by
  let A (ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ) (k : Fin n) := scale |ω.2.2.1| (ω.1 k)
  let B (ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ) (l : Fin m) := scale |ω.2.2.2| (ω.2.1 l)
  have hA (k : Fin n) : Measurable (fun ω => cross (A ω i) (B ω j) (A ω k)) := by
    unfold A B cross scale
    fun_prop
  have hB (l : Fin m) : Measurable (fun ω => cross (A ω i) (B ω j) (B ω l)) := by
    unfold A B cross scale
    fun_prop
  apply Measurable.indicator measurable_const
  simp only [edgeAt, Set.ofPred_or, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_lt measurable_const (hA k))
    (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => measurableSet_lt measurable_const (hB l))).union
    (MeasurableSet.inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_lt (hA k) measurable_const)
    (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => measurableSet_lt (hB l) measurable_const))

private lemma edgeWeight_sum {n m : ℕ}
    (ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ) :
    (newEdges ω : ENNReal) = ∑ ij : Fin n × Fin m, edgeWeight ij.1 ij.2 ω := by
  classical
  unfold newEdges
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  by_cases h : IsNewEdge (fun k => scale |ω.2.2.1| (ω.1 k))
      (fun l => scale |ω.2.2.2| (ω.2.1 l)) ij.1 ij.2
  · have hm : ω ∈ {ω | edgeAt ω.1 ω.2.1 ij.1 ij.2 ω.2.2} := h
    rw [edgeWeight, indicator_of_mem hm, if_pos h, Nat.cast_one]
  · have hm : ω ∉ {ω | edgeAt ω.1 ω.2.1 ij.1 ij.2 ω.2.2} := h
    rw [edgeWeight, indicator_of_notMem hm, if_neg h, Nat.cast_zero]

private def sameSign (x y : ℝ) : Prop := 0 < x ∧ 0 < y ∨ x < 0 ∧ y < 0

private def angularWeight {n m : ℕ} (i : Fin n) (j : Fin m)
    (X : Fin n → ℝ × ℝ) (Y : Fin m → ℝ × ℝ) (θ : ℝ) : ENNReal :=
  {θ | wins X i θ ∧ wins Y j θ ∧ sameSign (proj (X i) θ) (proj (Y j) θ)}.indicator
    (fun θ => ENNReal.ofReal (rate (X i) (Y j) θ)) θ

private lemma sameSign_measurable {α : Type*} [MeasurableSpace α] {u v : α → ℝ}
    (hu : Measurable u) (hv : Measurable v) : MeasurableSet {ω | sameSign (u ω) (v ω)} :=
  ((measurableSet_lt measurable_const hu).inter (measurableSet_lt measurable_const hv)).union
    ((measurableSet_lt hu measurable_const).inter (measurableSet_lt hv measurable_const))

private lemma angularWeight_measurable {n m : ℕ} (i : Fin n) (j : Fin m) :
    Measurable (fun (ω : ((Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ)) × ℝ) =>
      angularWeight i j ω.1.1 ω.1.2 ω.2) := by
  classical
  let E := ((Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ)) × ℝ
  let P (k : Fin n) (ω : E) := proj (ω.1.1 k) ω.2
  let Q (l : Fin m) (ω : E) := proj (ω.1.2 l) ω.2
  have hP (k : Fin n) : Measurable (P k) := by unfold P proj; fun_prop
  have hQ (l : Fin m) : Measurable (Q l) := by unfold Q proj; fun_prop
  have h := (measurable_strict_max P hP i).inter
    ((measurable_strict_max Q hQ j).inter (sameSign_measurable (hP i) (hQ j)))
  have hg : Measurable (fun (ω : E) => ENNReal.ofReal (rate (ω.1.1 i) (ω.1.2 j) ω.2)) := by
    unfold rate wedge proj
    fun_prop
  convert hg.indicator h using 1
  ext ω
  let S := {θ | wins ω.1.1 i θ ∧ wins ω.1.2 j θ ∧ sameSign (proj (ω.1.1 i) θ) (proj (ω.1.2 j) θ)}
  let T := {w | ∀ k, k ≠ i → P k w < P i w} ∩
    ({w | ∀ k, k ≠ j → Q k w < Q j w} ∩ {w | sameSign (P i w) (Q j w)})
  have he : ω.2 ∈ S ↔ ω ∈ T := Iff.rfl
  change S.indicator _ ω.2 = T.indicator _ ω
  by_cases hS : ω.2 ∈ S
  · rw [indicator_of_mem hS, indicator_of_mem (he.mp hS)]
  · rw [indicator_of_notMem hS, indicator_of_notMem (fun hT => hS (he.mpr hT))]

private lemma integral_angularWeight {n m : ℕ} (i : Fin n) (j : Fin m)
    (X : Fin n → ℝ × ℝ) (Y : Fin m → ℝ × ℝ) :
    (∫⁻ θ in directions, angularWeight i j X Y θ) =
      (∫⁻ θ in chamber X Y i j 1, ENNReal.ofReal (rate (X i) (Y j) θ)) +
      (∫⁻ θ in chamber X Y i j (-1), ENNReal.ofReal (rate (X i) (Y j) θ)) := by
  classical
  let f := fun θ => ENNReal.ofReal (rate (X i) (Y j) θ)
  let A := chamber X Y i j 1
  let B := chamber X Y i j (-1)
  have hA : MeasurableSet A := measurable_chamber X Y i j 1
  have hB : MeasurableSet B := measurable_chamber X Y i j (-1)
  have hd : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro θ h₁ h₂
    have H₁ := h₁.2.2.2.1
    have H₂ := h₂.2.2.2.1
    linarith
  have hab : A ∪ B ⊆ directions := union_subset (fun _ h => h.1) (fun _ h => h.1)
  change _ = (∫⁻ θ in A, f θ) + ∫⁻ θ in B, f θ
  rw [← lintegral_union hB hd, ← Measure.restrict_restrict_of_subset hab,
    ← lintegral_indicator (hA.union hB)]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro θ hθ
  rw [angularWeight, indicator_apply, indicator_apply]
  have hθ' : θ ∈ directions := hθ
  simp [A, B, f, chamber, hθ', sameSign, and_or_left]

/- With the point clouds fixed, integrate the edge indicator over the random scales. -/

private lemma integral_edge_for_points {n m : ℕ} (i : Fin n) (j : Fin m)
    (X : Fin n → ℝ × ℝ) (Y : Fin m → ℝ × ℝ) (h : wedge (X i) (Y j) ≠ 0) :
    (∫⁻ p, edgeWeight i j (X, Y, p) ∂Γ) ≤
      (radialMass * 4) * ∫⁻ θ in directions, angularWeight i j X Y θ := by
  let A := angleRatio (X i) (Y j) '' chamber X Y i j 1
  let B := angleRatio (X i) (Y j) '' chamber X Y i j (-1)
  have hA : MeasurableSet A := image_chamber_measurable X Y i j 1 h
  have hB : MeasurableSet B := image_chamber_measurable X Y i j (-1) h
  have hS : MeasurableSet (scaleAngle ⁻¹' (A ∪ B)) :=
    (by unfold scaleAngle; fun_prop : Measurable scaleAngle) (hA.union hB)
  calc
    _ ≤ ∫⁻ p, (scaleAngle ⁻¹' (A ∪ B)).indicator (fun _ => (1 : ENNReal)) p ∂Γ := by
      apply lintegral_mono_ae
      filter_upwards [gauss2_ae_axes] with p hp
      by_cases he : edgeAt X Y i j p
      · have ht := edgeAt_mem_image he hp.1 hp.2 h
        have hp' : p ∈ scaleAngle ⁻¹' (A ∪ B) := ht
        have hω : (X, Y, p) ∈ {ω | edgeAt ω.1 ω.2.1 i j ω.2.2} := he
        rw [edgeWeight, indicator_of_mem hp', indicator_of_mem hω]
      · simp [edgeWeight, he]
    _ ≤ (radialMass * 4) * (volume A + volume B) := by
      rw [lintegral_indicator_const hS, one_mul]
      exact (scaleAngle_measure_le _ (hA.union hB)).trans (mul_le_mul_right (measure_union_le _ _) _)
    _ = _ := by
      rw [integral_angularWeight]
      congr 1
      rw [volume_angleRatio _ _ _ _ _ h, volume_angleRatio _ _ _ _ _ h]

set_option maxHeartbeats 800000 in
private lemma integral_count_le {n m : ℕ} :
    (∫⁻ ω, (newEdges ω : ENNReal) ∂law n m) ≤
      (radialMass * 4) * ∫⁻ θ in directions,
        ∫⁻ XY, (∑ ij : Fin n × Fin m, angularWeight ij.1 ij.2 XY.1 XY.2 θ)
          ∂(planarSampleLaw n).prod (planarSampleLaw m) := by
  have hm (i : Fin n) (j : Fin m) : Measurable (fun ω :
      ((Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ)) × (ℝ × ℝ) =>
        edgeWeight i j (ω.1.1, ω.1.2, ω.2)) :=
    (edgeWeight_measurable i j).comp (by fun_prop)
  simp_rw [edgeWeight_sum]
  rw [lintegral_finsetSum' _ (fun ij _ => (edgeWeight_measurable ij.1 ij.2).aemeasurable)]
  have hb (i : Fin n) (j : Fin m) :
      (∫⁻ ω, edgeWeight i j ω ∂law n m) ≤ (radialMass * 4) *
        ∫⁻ θ in directions, ∫⁻ XY, angularWeight i j XY.1 XY.2 θ ∂(planarSampleLaw n).prod (planarSampleLaw m) := by
    change (∫⁻ ω, edgeWeight i j ω ∂(planarSampleLaw n).prod ((planarSampleLaw m).prod Γ)) ≤ _
    rw [← (measurePreserving_prodAssoc (planarSampleLaw n) (planarSampleLaw m) Γ).lintegral_comp (edgeWeight_measurable i j)]
    change (∫⁻ ω, edgeWeight i j (ω.1.1, ω.1.2, ω.2) ∂((planarSampleLaw n).prod (planarSampleLaw m)).prod Γ) ≤ _
    rw [lintegral_prod _ (hm i j).aemeasurable]
    calc
      _ ≤ ∫⁻ XY, ((radialMass * 4) * (∫⁻ θ in directions, angularWeight i j XY.1 XY.2 θ))
          ∂(planarSampleLaw n).prod (planarSampleLaw m) := by
        apply lintegral_mono_ae
        filter_upwards [ae_wedge_pair i j] with XY hXY
        exact integral_edge_for_points _ _ _ _ hXY
      _ = _ := by
        rw [lintegral_const_mul _ (angularWeight_measurable i j).lintegral_prod_right']
        congr 1
        exact lintegral_lintegral_swap (angularWeight_measurable i j).aemeasurable
  calc
    _ ≤ ∑ ij : Fin n × Fin m, (radialMass * 4) *
          ∫⁻ θ in directions, ∫⁻ XY, angularWeight ij.1 ij.2 XY.1 XY.2 θ ∂(planarSampleLaw n).prod (planarSampleLaw m) :=
      Finset.sum_le_sum fun ij _ => hb ij.1 ij.2
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      rw [← lintegral_finsetSum' _ (fun ij _ =>
        (angularWeight_measurable ij.1 ij.2).lintegral_prod_left'.aemeasurable)]
      apply lintegral_congr
      intro θ
      have hθ (ij : Fin n × Fin m) : Measurable (fun XY : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
          angularWeight ij.1 ij.2 XY.1 XY.2 θ) := by
        have hs : Measurable (fun XY : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) => (XY, θ)) :=
          measurable_prodMk_right
        simpa only [Function.comp_def] using (angularWeight_measurable ij.1 ij.2).comp hs
      exact (lintegral_finsetSum _ (fun ij _ => hθ ij)).symm

/- Bounds on the probability that a sample maximum lies in a short interval near zero. -/

private def normalCDF (x : ℝ) : ℝ := (γ (Iic x)).toReal

private lemma normalCDF_mono : Monotone normalCDF := by
  intro a b hab
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.mpr hab))

private lemma normalCDF_zero : normalCDF 0 = 1 / 2 := by
  have hneg : MeasurePreserving (fun x : ℝ => -x) γ γ :=
    ⟨by fun_prop, by rw [gaussianReal_map_neg, neg_zero]⟩
  have heq : γ (Ioi 0) = γ (Iio 0) := by
    rw [← hneg.measure_preimage measurableSet_Iio.nullMeasurableSet]
    congr 1
    ext x
    simp
  have hnull : γ (Iic 0) = γ (Iio 0) := by
    rw [← Iio_union_right]
    apply le_antisymm
    · simpa only [measure_singleton, add_zero] using
        (measure_union_le (μ := γ) (Iio (0 : ℝ)) ({0} : Set ℝ))
    · exact measure_mono subset_union_left
  have h := measure_add_measure_compl (μ := γ) (measurableSet_Iic (a := (0 : ℝ)))
  rw [compl_Iic, heq, ← hnull, measure_univ] at h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h'
  unfold normalCDF
  linarith

private lemma pdf_bound (x : ℝ) : gaussianPDFReal 0 1 x ≤ 5 / 12 := by
  have hπ : 3 < π := pi_gt_three
  have hr : 0 < √(2 * π) := sqrt_pos.2 (by positivity)
  have hr' : (12 : ℝ) / 5 ≤ √(2 * π) := by
    rw [← sqrt_sq (show 0 ≤ (12 : ℝ) / 5 by norm_num)]
    apply sqrt_le_sqrt
    nlinarith
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  calc
    _ ≤ (√(2 * π))⁻¹ * 1 := by
      gcongr
      exact exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    _ ≤ _ := by
      rw [mul_one, inv_eq_one_div, div_le_iff₀ hr]
      linarith

private lemma gauss_Ioc_le {a b : ℝ} : γ (Ioc a b) ≤ ENNReal.ofReal ((5 / 12) * (b - a)) := by
  rw [gaussianReal_apply _ one_ne_zero]
  calc
    _ ≤ ∫⁻ x in Ioc a b, ENNReal.ofReal (5 / 12) := by
      apply lintegral_mono
      intro x
      exact ENNReal.ofReal_le_ofReal (pdf_bound x)
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
        ← ENNReal.ofReal_mul (by norm_num)]

private lemma normalCDF_sub {a b : ℝ} (h : a ≤ b) :
    normalCDF b - normalCDF a = (γ (Ioc a b)).toReal := by
  have heq : Ioc a b = Iic b \ Iic a := by ext x; simp [and_comm]
  rw [heq, measure_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono (Iic_subset_Iic.mpr h)) (measure_ne_top _ _)]
  rfl

private lemma normalCDF_lipschitz {a b : ℝ} (h : a ≤ b) :
    normalCDF b - normalCDF a ≤ (5 / 12) * (b - a) := by
  rw [normalCDF_sub h]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (gauss_Ioc_le (a := a) (b := b))).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma normalCDF_small {b : ℝ} (hb : b ≤ 1 / 2) : normalCDF b ≤ 3 / 4 := by
  have h := normalCDF_lipschitz (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [normalCDF_zero] at h
  linarith [normalCDF_mono hb]

private lemma power_weight_half (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) ≤ 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.cast_succ, Nat.add_sub_cancel]
    have he : n = (n - 1) + 1 := by omega
    conv_lhs => arg 2; rw [he, pow_succ]
    have H : (n : ℝ) + 1 ≤ 2 * n := by exact_mod_cast (show n + 1 ≤ 2 * n by omega)
    calc
      _ = ((n : ℝ) + 1) / 2 * (1 / 2 : ℝ) ^ (n - 1) := by ring
      _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := by
        gcongr
        linarith
      _ ≤ _ := ih

private lemma power_weight_threequarters (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * (3 / 4 : ℝ) ^ (n - 1) ≤ 2 := by
  by_cases hn' : 3 ≤ n
  · induction n, hn' using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [Nat.cast_succ, Nat.add_sub_cancel]
      have he : n = (n - 1) + 1 := by omega
      conv_lhs => arg 2; rw [he, pow_succ]
      have H : 3 * ((n : ℝ) + 1) ≤ 4 * n := by
        exact_mod_cast (show 3 * (n + 1) ≤ 4 * n by omega)
      calc
        _ = ((n : ℝ) + 1) * (3 / 4) * (3 / 4 : ℝ) ^ (n - 1) := by ring
        _ ≤ (n : ℝ) * (3 / 4 : ℝ) ^ (n - 1) := by
          gcongr
          linarith
        _ ≤ _ := ih (by omega)
  · have : n = 2 := by omega
    subst n
    norm_num

private def peak {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

private lemma peak_measurable {n : ℕ} [Nonempty (Fin n)] : Measurable (@peak n _) := by
  convert Finset.measurable_sup' (s := Finset.univ) Finset.univ_nonempty
    (fun (k : Fin n) _ => measurable_pi_apply (X := fun _ => ℝ) k) using 1
  ext x
  exact (Finset.sup'_apply (C := fun _ : Fin n → ℝ => ℝ) Finset.univ_nonempty
    (fun (k : Fin n) (f : Fin n → ℝ) => f k) x).symm

private lemma peak_of_strict {n : ℕ} [Nonempty (Fin n)] {x : Fin n → ℝ} {i : Fin n}
    (h : ∀ k, k ≠ i → x k < x i) : peak x = x i := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro k _
    by_cases hk : k = i
    · simp [hk]
    · exact (h k hk).le
  · exact Finset.le_sup' x (Finset.mem_univ _)

private lemma peak_cdf {n : ℕ} [Nonempty (Fin n)] (r : ℝ) :
    (realSampleLaw n) (peak ⁻¹' Iic r) = (γ (Iic r)) ^ n := by
  have h : (peak : (Fin n → ℝ) → ℝ) ⁻¹' Iic r = univ.pi (fun _ => Iic r) := by
    ext x
    simp only [mem_preimage, mem_Iic, peak, Finset.sup'_le_iff, Finset.mem_univ, true_implies,
      Set.mem_pi, mem_univ]
  rw [h, realSampleLaw, Measure.pi_pi]
  simp

private lemma peak_interval_le {n : ℕ} [Nonempty (Fin n)] {a b q B : ℝ} (hab : a ≤ b)
    (hq : normalCDF b ≤ q) (hB : (n : ℝ) * q ^ (n - 1) ≤ B) :
    (realSampleLaw n) (peak ⁻¹' Ioc a b) ≤ ENNReal.ofReal ((5 / 12) * (b - a) * B) := by
  have heq : (peak : (Fin n → ℝ) → ℝ) ⁻¹' Ioc a b =
      peak ⁻¹' Iic b \ peak ⁻¹' Iic a := by ext x; simp [and_comm]
  have hd : (realSampleLaw n) (peak ⁻¹' Iic a) ≤ (realSampleLaw n) (peak ⁻¹' Iic b) :=
    measure_mono (preimage_mono (Iic_subset_Iic.mpr hab))
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [heq, measure_sdiff (preimage_mono (Iic_subset_Iic.mpr hab))
    (peak_measurable measurableSet_Iic).nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le hd (measure_ne_top _ _), peak_cdf, peak_cdf,
    ENNReal.toReal_pow, ENNReal.toReal_pow]
  change normalCDF b ^ n - normalCDF a ^ n ≤ (ENNReal.ofReal _).toReal
  have hq₀ : 0 ≤ q := ENNReal.toReal_nonneg.trans hq
  have hB₀ : 0 ≤ B := (by positivity : 0 ≤ (n : ℝ) * q ^ (n - 1)).trans hB
  rw [ENNReal.toReal_ofReal (by positivity)]
  have h₀ : 0 ≤ normalCDF a := ENNReal.toReal_nonneg
  have h₁ : 0 ≤ normalCDF b := ENNReal.toReal_nonneg
  have hm := normalCDF_mono hab
  have h := abs_pow_sub_pow_le (a := normalCDF b) (b := normalCDF a) (n := n)
  rw [abs_of_nonneg h₀, abs_of_nonneg h₁, max_eq_left hm,
    abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ h₀ hm _)),
    mul_assoc] at h
  calc
    _ ≤ _ := h
    _ ≤ _ := by
      gcongr
      · exact normalCDF_lipschitz hab
      · exact le_trans (by gcongr) hB

private lemma small_positive_peak {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
    (realSampleLaw n) (peak ⁻¹' Ioo 0 r) ≤ ENNReal.ofReal ((5 / 6) * r) := by
  refine (measure_mono (preimage_mono Ioo_subset_Ioc_self)).trans ?_
  simpa only [sub_zero, show (5 / 12 : ℝ) * r * 2 = (5 / 6) * r by ring] using
    peak_interval_le (n := n) hr (normalCDF_small hr') (power_weight_threequarters n hn)

private lemma small_negative_peak {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) :
    (realSampleLaw n) (peak ⁻¹' Ioo (-r) 0) ≤ ENNReal.ofReal ((5 / 12) * r) := by
  refine (measure_mono (preimage_mono Ioo_subset_Ioc_self)).trans ?_
  simpa only [zero_sub, neg_neg, mul_one] using
    peak_interval_le (n := n) (neg_nonpos.mpr hr) normalCDF_zero.le (power_weight_half n (by omega))

private def radius (u v : ℝ) : ℝ := √(u ^ 2 + v ^ 2)

private lemma radius_pos {u v : ℝ} (hu : u ≠ 0) : 0 < radius u v := by
  unfold radius
  positivity

private lemma abs_le_radius (u v : ℝ) : |u| ≤ radius u v := by
  rw [← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  nlinarith [sq_nonneg v]

private def inverseRadius (u v : ℝ) : ℝ :=
  if sameSign u v then (radius u v)⁻¹ else 0

private lemma inverseRadius_measurable {α : Type*} [MeasurableSpace α] {u v : α → ℝ}
    (hu : Measurable u) (hv : Measurable v) : Measurable (fun z => inverseRadius (u z) (v z)) := by
  refine Measurable.ite (sameSign_measurable hu hv) ?_ measurable_const
  unfold radius
  fun_prop

/- A large reciprocal radius requires both maxima to lie in the same short interval. -/

private lemma inverseRadius_tail {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]
    (hn : 2 ≤ n) (hm : 2 ≤ m) {t : ℝ} (ht : 2 < t) :
    ((realSampleLaw n).prod (realSampleLaw m)) {xy | t < inverseRadius (peak xy.1) (peak xy.2)} ≤
      ENNReal.ofReal ((9 / 10) * (t⁻¹) ^ 2) := by
  let r := t⁻¹
  have htp : 0 < t := by linarith
  have hr : 0 ≤ r := inv_nonneg.mpr htp.le
  have hr' : r ≤ 1 / 2 := by
    change t⁻¹ ≤ 1 / 2
    rw [← inv_eq_one_div]
    exact inv_anti₀ (by norm_num) ht.le
  let ap : Set (Fin n → ℝ) := peak ⁻¹' Ioo 0 r
  let an : Set (Fin n → ℝ) := peak ⁻¹' Ioo (-r) 0
  let bp : Set (Fin m → ℝ) := peak ⁻¹' Ioo 0 r
  let bn : Set (Fin m → ℝ) := peak ⁻¹' Ioo (-r) 0
  have hsub : {xy | t < inverseRadius (peak xy.1) (peak xy.2)} ⊆ (ap ×ˢ bp) ∪ (an ×ˢ bn) := by
    intro xy hxy
    change t < inverseRadius (peak xy.1) (peak xy.2) at hxy
    unfold inverseRadius at hxy
    split_ifs at hxy with hs
    · have hne : peak xy.1 ≠ 0 := by rcases hs with ⟨hp, _⟩ | ⟨hp, _⟩ <;> linarith
      have hR := (lt_inv_comm₀ htp (radius_pos (v := peak xy.2) hne)).mp hxy
      have hA := (abs_le_radius (peak xy.1) (peak xy.2)).trans_lt hR
      have hB := (abs_le_radius (peak xy.2) (peak xy.1)).trans_lt
        (by simpa only [radius, add_comm] using hR : radius (peak xy.2) (peak xy.1) < r)
      rcases hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · left
        exact ⟨⟨hx, (abs_lt.mp hA).2⟩, ⟨hy, (abs_lt.mp hB).2⟩⟩
      · right
        exact ⟨⟨(abs_lt.mp hA).1, hx⟩, ⟨(abs_lt.mp hB).1, hy⟩⟩
    · linarith
  calc
    _ ≤ ((realSampleLaw n).prod (realSampleLaw m)) ((ap ×ˢ bp) ∪ (an ×ˢ bn)) := measure_mono hsub
    _ ≤ (realSampleLaw n) ap * (realSampleLaw m) bp + (realSampleLaw n) an * (realSampleLaw m) bn := by
      simpa only [Measure.prod_prod] using
        (measure_union_le (μ := (realSampleLaw n).prod (realSampleLaw m)) (ap ×ˢ bp) (an ×ˢ bn))
    _ ≤ ENNReal.ofReal ((5 / 6) * r) * ENNReal.ofReal ((5 / 6) * r) +
        ENNReal.ofReal ((5 / 12) * r) * ENNReal.ofReal ((5 / 12) * r) :=
      add_le_add (mul_le_mul' (small_positive_peak hn hr hr') (small_positive_peak hm hr hr'))
        (mul_le_mul' (small_negative_peak hn hr) (small_negative_peak hm hr))
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_nonneg r]

private lemma reciprocal_tail_integral :
    (∫⁻ t in Ioi (2 : ℝ), ENNReal.ofReal ((9 / 10) * (t⁻¹) ^ 2)) = ENNReal.ofReal (9 / 20) := by
  have h (t : ℝ) (ht : 0 ≤ t) : (t⁻¹) ^ 2 = t ^ (-2 : ℝ) := by
    rw [rpow_neg ht, rpow_two, inv_pow]
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun t => ENNReal.ofReal ((9 / 10) * t ^ (-2 : ℝ)))
    (fun t ht => by rw [h t (by have := mem_Ioi.mp ht; linarith)])]
  have hi : IntegrableOn (fun t : ℝ => (9 / 10) * t ^ (-2 : ℝ)) (Ioi 2) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 2)).const_mul _
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioi (2 : ℝ))] (fun t => (9 / 10) * t ^ (-2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := by have := mem_Ioi.mp ht; linarith
    dsimp
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
  congr 1
  norm_num [rpow_neg, rpow_one]

set_option maxHeartbeats 800000 in
private lemma inverseRadius_bound {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (∫⁻ xy, ENNReal.ofReal (inverseRadius (peak xy.1) (peak xy.2)) ∂(realSampleLaw n).prod (realSampleLaw m)) ≤
      ENNReal.ofReal (49 / 20) := by
  have hnn : ∀ u v, 0 ≤ inverseRadius u v := by
    intro u v
    unfold inverseRadius radius
    split_ifs <;> positivity
  let F (xy : (Fin n → ℝ) × (Fin m → ℝ)) := inverseRadius (peak xy.1) (peak xy.2)
  let ρ := (realSampleLaw n).prod (realSampleLaw m)
  have hmeas : Measurable F := inverseRadius_measurable
    (peak_measurable (n := n).comp measurable_fst) (peak_measurable (n := m).comp measurable_snd)
  have hF : 0 ≤ᵐ[ρ] F := ae_of_all _ (fun xy => hnn (peak xy.1) (peak xy.2))
  change (∫⁻ xy, ENNReal.ofReal (F xy) ∂ρ) ≤ _
  rw [lintegral_eq_lintegral_meas_lt ρ hF hmeas.aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2),
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  calc
    _ ≤ (∫⁻ _ in Ioc (0 : ℝ) 2, (1 : ENNReal)) +
        ∫⁻ t in Ioi (2 : ℝ), ENNReal.ofReal ((9 / 10) * (t⁻¹) ^ 2) := by
      apply add_le_add
      · exact lintegral_mono (fun _ => prob_le_one (μ := (realSampleLaw n).prod (realSampleLaw m)))
      · exact setLIntegral_mono' measurableSet_Ioi (fun _ ht => inverseRadius_tail hn hm ht)
    _ = _ := by
      rw [setLIntegral_one, Real.volume_Ioc, reciprocal_tail_integral, ← ENNReal.ofReal_add]
      all_goals norm_num

private lemma normal_abs_moment : (∫⁻ x, ENNReal.ofReal |x| ∂γ) ≤ 1 := by
  have hsq : (∫ x, x ^ 2 ∂γ) = 1 := by
    have hv := variance_eq_integral (μ := γ) (X := fun x : ℝ => x)
      (measurable_id.aemeasurable : AEMeasurable (fun x : ℝ => x) γ)
    simpa [integral_id_gaussianReal] using hv.symm
  have hInt : Integrable (fun x : ℝ => x ^ 2) γ :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal ((x ^ 2 + 1) / 2) ∂γ := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    _ = _ := by
      have hi : Integrable (fun x : ℝ => (x ^ 2 + 1) / 2) γ :=
        (hInt.add (integrable_const 1)).div_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by dsimp; positivity),
        integral_div]
      have ha : (∫ x, x ^ 2 + 1 ∂γ) = 2 := by
        rw [integral_add hInt (integrable_const 1), hsq, integral_const]
        norm_num
      rw [ha]
      norm_num

private lemma normal_wedge_moment (u v : ℝ) (hu : u ≠ 0) :
    (∫⁻ p, ENNReal.ofReal |u * p.2 - v * p.1| ∂Γ) ≤ ENNReal.ofReal (radius u v) := by
  let r := radius u v
  have hr : 0 < r := radius_pos hu
  have hr₂ : r ^ 2 = u ^ 2 + v ^ 2 := sq_sqrt (by positivity)
  let c := -v / r
  let s := u / r
  have hunit : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hr.ne']
    linarith
  have hp := rotation_preserves c s hunit
  have hf : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal |p.1|) := by fun_prop
  have hv : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) Γ γ :=
    measurePreserving_fst (μ := γ) (ν := γ)
  have he (p : ℝ × ℝ) : u * p.2 - v * p.1 = r * (rotation c s p).1 := by
    rw [rotation_apply]
    dsimp [c, s]
    field_simp [hr.ne']
    ring
  calc
    _ = ENNReal.ofReal r * ∫⁻ p, ENNReal.ofReal |(rotation c s p).1| ∂Γ := by
      have hg : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal |(rotation c s p).1|) :=
        hf.comp hp.measurable
      rw [← lintegral_const_mul _ hg]
      apply lintegral_congr
      intro p
      rw [he p, abs_mul, abs_of_pos hr, ENNReal.ofReal_mul hr.le]
    _ = ENNReal.ofReal r * ∫⁻ x, ENNReal.ofReal |x| ∂γ := by
      rw [hp.lintegral_comp hf, hv.lintegral_comp (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal |x|)]
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_right normal_abs_moment (ENNReal.ofReal r)

private lemma selected_rate_bound (u v : ℝ) (hu : u ≠ 0) :
    (∫⁻ p, ENNReal.ofReal (|u * p.2 - v * p.1| / (u ^ 2 + v ^ 2)) ∂Γ) ≤
      ENNReal.ofReal ((radius u v)⁻¹) := by
  let d := u ^ 2 + v ^ 2
  have hd : 0 ≤ d⁻¹ := by dsimp [d]; positivity
  have hR : 0 < radius u v := radius_pos hu
  have hR2 : radius u v ^ 2 = d := sq_sqrt (by positivity)
  have hcalc : d⁻¹ * radius u v = (radius u v)⁻¹ := by
    rw [← hR2, pow_two, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hR.ne', mul_one]
  calc
    _ = ENNReal.ofReal (d⁻¹) * ∫⁻ p, ENNReal.ofReal |u * p.2 - v * p.1| ∂Γ := by
      have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal |u * p.2 - v * p.1|) := by fun_prop
      rw [← lintegral_const_mul _ hm]
      apply lintegral_congr
      intro p
      rw [div_eq_inv_mul, ENNReal.ofReal_mul hd]
    _ ≤ ENNReal.ofReal (d⁻¹) * ENNReal.ofReal (radius u v) :=
      mul_le_mul_right (normal_wedge_moment u v hu) _
    _ = _ := by rw [← ENNReal.ofReal_mul hd, hcalc]

private abbrev Reals (n : ℕ) := Fin n → ℝ
private abbrev Points (n : ℕ) := Fin n → ℝ × ℝ

private lemma lintegral_planarSample (n : ℕ) (f : Points n → ENNReal) (hf : Measurable f) :
    (∫⁻ Z, f Z ∂planarSampleLaw n) = ∫⁻ x, ∫⁻ y, f (fun i => (x i, y i)) ∂realSampleLaw n ∂realSampleLaw n := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have he : MeasurePreserving e (planarSampleLaw n) ((realSampleLaw n).prod (realSampleLaw n)) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ => γ) (fun _ => γ)
  rw [← he.symm.lintegral_comp hf]
  have he' : Measurable (fun a => f (e.symm a)) := hf.comp e.symm.measurable
  rw [lintegral_prod _ he'.aemeasurable]
  rfl

private lemma rotate_rows (n : ℕ) (θ : ℝ) :
    MeasurePreserving (fun (X : Points n) k => (proj (X k) θ, perp (X k) θ)) (planarSampleLaw n) (planarSampleLaw n) :=
  measurePreserving_pi (fun _ => Γ) (fun _ => Γ) (fun _ => projection_rotation_preserves θ)

private def jointIntegrand {n m : ℕ} (X : Points n) (Y : Points m) (θ : ℝ) : ENNReal :=
  ∑ ij : Fin n × Fin m, angularWeight ij.1 ij.2 X Y θ

private lemma jointIntegrand_measurable {n m : ℕ} :
    Measurable (fun (p : (Points n × Points m) × ℝ) => jointIntegrand p.1.1 p.1.2 p.2) :=
  Finset.measurable_sum _ fun ij _ => angularWeight_measurable ij.1 ij.2

private lemma rot_integrand {n m : ℕ} (X : Points n) (Y : Points m) (θ : ℝ) :
    jointIntegrand X Y θ = jointIntegrand
      (fun i => (proj (X i) θ, perp (X i) θ)) (fun j => (proj (Y j) θ, perp (Y j) θ)) 0 := by
  classical
  unfold jointIntegrand
  refine Finset.sum_congr rfl fun ij _ => ?_
  simp only [angularWeight, indicator_apply, wins, mem_ofPred_eq, rate]
  simp only [show ∀ x y, proj (x, y) 0 = x by simp [proj], wedge, wedge_rotate]

private lemma expected_integrand_rotation {n m : ℕ} (θ : ℝ) :
    (∫⁻ XY, jointIntegrand XY.1 XY.2 θ ∂(planarSampleLaw n).prod (planarSampleLaw m)) =
      ∫⁻ XY, jointIntegrand XY.1 XY.2 0 ∂(planarSampleLaw n).prod (planarSampleLaw m) := by
  have h₀ : Measurable (fun XY : Points n × Points m => jointIntegrand XY.1 XY.2 0) := by
    have hs : Measurable (fun XY : Points n × Points m => (XY, (0 : ℝ))) := measurable_prodMk_right
    simpa only [Function.comp_def] using (jointIntegrand_measurable (n := n) (m := m)).comp hs
  have hmap : MeasurePreserving
      (fun XY : Points n × Points m =>
        ((fun i => (proj (XY.1 i) θ, perp (XY.1 i) θ)),
         (fun j => (proj (XY.2 j) θ, perp (XY.2 j) θ))))
      ((planarSampleLaw n).prod (planarSampleLaw m)) ((planarSampleLaw n).prod (planarSampleLaw m)) := by
    let f := fun (X : Points n) i => (proj (X i) θ, perp (X i) θ)
    let g := fun (Y : Points m) j => (proj (Y j) θ, perp (Y j) θ)
    have hf : MeasurePreserving f (planarSampleLaw n) (planarSampleLaw n) := rotate_rows n θ
    have hg : MeasurePreserving g (planarSampleLaw m) (planarSampleLaw m) := rotate_rows m θ
    refine ⟨hf.measurable.prodMap hg.measurable, ?_⟩
    change ((planarSampleLaw n).prod (planarSampleLaw m)).map (Prod.map f g) = _
    rw [← Measure.map_prod_map _ _ hf.measurable hg.measurable, hf.map_eq, hg.map_eq]
  rw [← hmap.lintegral_comp h₀]
  exact lintegral_congr fun XY => rot_integrand XY.1 XY.2 θ

private def zipPoints {n : ℕ} (x z : Reals n) : Points n := fun i => (x i, z i)

private lemma zipPoints_measurable {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f g : α → Reals n} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => zipPoints (f a) (g a)) :=
  measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp hf).prodMk ((measurable_pi_apply i).comp hg)

private lemma regroup_projections {n m : ℕ} (F : Points n × Points m → ENNReal) (hF : Measurable F) :
    (∫⁻ XY, F XY ∂(planarSampleLaw n).prod (planarSampleLaw m)) =
      ∫⁻ xy, ∫⁻ zw, F (zipPoints xy.1 zw.1, zipPoints xy.2 zw.2)
        ∂(realSampleLaw n).prod (realSampleLaw m) ∂(realSampleLaw n).prod (realSampleLaw m) := by
  have hRight (X : Points n) : (∫⁻ Y, F (X, Y) ∂planarSampleLaw m) =
      ∫⁻ y, ∫⁻ w, F (X, zipPoints y w) ∂realSampleLaw m ∂realSampleLaw m :=
    lintegral_planarSample m _ (hF.comp (by fun_prop))
  have hSwap (x : Reals n) : Measurable (fun p : (Reals n × Reals m) × Reals m =>
      F (zipPoints x p.1.1, zipPoints p.1.2 p.2)) :=
    hF.comp ((zipPoints_measurable measurable_const (by fun_prop)).prodMk
      (zipPoints_measurable (by fun_prop) (by fun_prop)))
  have hZip : Measurable (fun p : (Reals n × Reals m) × (Reals n × Reals m) =>
      F (zipPoints p.1.1 p.2.1, zipPoints p.1.2 p.2.2)) :=
    hF.comp ((zipPoints_measurable (by fun_prop) (by fun_prop)).prodMk
      (zipPoints_measurable (by fun_prop) (by fun_prop)))
  calc
    _ = ∫⁻ x, ∫⁻ z, ∫⁻ y, ∫⁻ w, F (zipPoints x z, zipPoints y w)
        ∂realSampleLaw m ∂realSampleLaw m ∂realSampleLaw n ∂realSampleLaw n := by
      rw [lintegral_prod F hF.aemeasurable, lintegral_planarSample n _ hF.lintegral_prod_right']
      simp_rw [hRight]
      rfl
    _ = ∫⁻ x, ∫⁻ y, ∫⁻ z, ∫⁻ w, F (zipPoints x z, zipPoints y w)
        ∂realSampleLaw m ∂realSampleLaw n ∂realSampleLaw m ∂realSampleLaw n := by
      apply lintegral_congr
      intro x
      exact lintegral_lintegral_swap ((hSwap x).lintegral_prod_right').aemeasurable
    _ = _ := by
      have hInner (x : Reals n) (y : Reals m) := lintegral_prod (μ := realSampleLaw n) (ν := realSampleLaw m)
        (fun zw : Reals n × Reals m => F (zipPoints x zw.1, zipPoints y zw.2))
        (hZip.comp (measurable_prodMk_left (x := (x, y)))).aemeasurable
      rw [lintegral_prod _ hZip.lintegral_prod_right'.aemeasurable]
      apply lintegral_congr
      intro x
      apply lintegral_congr
      intro y
      exact (hInner x y).symm

private def strictTop {n : ℕ} (x : Reals n) (i : Fin n) : Prop :=
  ∀ k, k ≠ i → x k < x i

private lemma angularWeight_zero {n m : ℕ} (x z : Reals n) (y w : Reals m) (i : Fin n) (j : Fin m) :
    angularWeight i j (zipPoints x z) (zipPoints y w) 0 =
      if strictTop x i ∧ strictTop y j ∧ sameSign (x i) (y j) then
        ENNReal.ofReal (|x i * w j - z i * y j| / (x i ^ 2 + y j ^ 2)) else 0 := by
  classical
  let X := zipPoints x z
  let Y := zipPoints y w
  let S := {θ | wins X i θ ∧ wins Y j θ ∧ sameSign (proj (X i) θ) (proj (Y j) θ)}
  have hS : (0 : ℝ) ∈ S ↔ strictTop x i ∧ strictTop y j ∧ sameSign (x i) (y j) := by
    change wins X i 0 ∧ wins Y j 0 ∧ sameSign (proj (X i) 0) (proj (Y j) 0) ↔ _
    simp [X, Y, zipPoints, proj, wins, strictTop]
  change S.indicator (fun θ => ENNReal.ofReal (rate (X i) (Y j) θ)) 0 = _
  by_cases h : strictTop x i ∧ strictTop y j ∧ sameSign (x i) (y j)
  · rw [indicator_of_mem (hS.mpr h), if_pos h]
    simp [X, Y, zipPoints, proj, rate, wedge]
  · rw [indicator_of_notMem (fun h' : (0 : ℝ) ∈ S => h (hS.mp h')), if_neg h]

private lemma strictTop_unique {n : ℕ} {x : Reals n} {i j : Fin n}
    (hi : strictTop x i) (hj : strictTop x j) : i = j := by
  by_contra h
  exact (hi j (Ne.symm h)).not_gt (hj i h)

private lemma eval_second_coords {n m : ℕ} (i : Fin n) (j : Fin m) :
    MeasurePreserving (fun zw : Reals n × Reals m => (zw.1 i, zw.2 j)) ((realSampleLaw n).prod (realSampleLaw m)) Γ := by
  let f := fun z : Reals n => z i
  let g := fun w : Reals m => w j
  have hf : MeasurePreserving f (realSampleLaw n) γ := measurePreserving_eval _ i
  have hg : MeasurePreserving g (realSampleLaw m) γ := measurePreserving_eval _ j
  refine ⟨hf.measurable.prodMap hg.measurable, ?_⟩
  change ((realSampleLaw n).prod (realSampleLaw m)).map (Prod.map f g) = Γ
  rw [← Measure.map_prod_map _ _ hf.measurable hg.measurable, hf.map_eq, hg.map_eq]
  rfl

/- Condition on the projections. At most one pair of strict maxima contributes. -/

private lemma conditional_bound {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]
    (x : Reals n) (y : Reals m) :
    (∫⁻ zw, jointIntegrand (zipPoints x zw.1) (zipPoints y zw.2) 0 ∂(realSampleLaw n).prod (realSampleLaw m)) ≤
      ENNReal.ofReal (inverseRadius (peak x) (peak y)) := by
  classical
  let eligible (ij : Fin n × Fin m) := strictTop x ij.1 ∧ strictTop y ij.2 ∧ sameSign (x ij.1) (y ij.2)
  by_cases H : ∃ ij, eligible ij
  · obtain ⟨ij, hij⟩ := H
    have hi : peak x = x ij.1 := peak_of_strict hij.1
    have hj : peak y = y ij.2 := peak_of_strict hij.2.1
    have hne : x ij.1 ≠ 0 := by rcases hij.2.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have he (z : Reals n) (w : Reals m) : jointIntegrand (zipPoints x z) (zipPoints y w) 0 =
        ENNReal.ofReal (|x ij.1 * w ij.2 - z ij.1 * y ij.2| / (x ij.1 ^ 2 + y ij.2 ^ 2)) := by
      unfold jointIntegrand
      rw [Finset.sum_eq_single ij]
      · rw [angularWeight_zero, if_pos hij]
      · intro kl _ hkl
        rw [angularWeight_zero, if_neg]
        intro hk
        exact hkl (Prod.ext (strictTop_unique hk.1 hij.1) (strictTop_unique hk.2.1 hij.2.1))
      · simp
    simp_rw [he]
    rw [hi, hj, inverseRadius, if_pos hij.2.2]
    let F (p : ℝ × ℝ) := ENNReal.ofReal (|x ij.1 * p.2 - p.1 * y ij.2| / (x ij.1 ^ 2 + y ij.2 ^ 2))
    have hf : Measurable F := by unfold F; fun_prop
    change (∫⁻ zw, F (zw.1 ij.1, zw.2 ij.2) ∂(realSampleLaw n).prod (realSampleLaw m)) ≤ _
    rw [(eval_second_coords ij.1 ij.2).lintegral_comp hf]
    simpa only [F, mul_comm (y ij.2)] using selected_rate_bound (x ij.1) (y ij.2) hne
  · have he (z : Reals n) (w : Reals m) : jointIntegrand (zipPoints x z) (zipPoints y w) 0 = 0 := by
      unfold jointIntegrand
      apply Finset.sum_eq_zero
      intro ij _
      rw [angularWeight_zero, if_neg (show ¬ eligible ij from fun h => H ⟨ij, h⟩)]
    simp [he]

set_option maxHeartbeats 800000 in
private lemma expected_integrand_bound {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (θ : ℝ) :
    (∫⁻ XY, jointIntegrand XY.1 XY.2 θ ∂(planarSampleLaw n).prod (planarSampleLaw m)) ≤ ENNReal.ofReal (49 / 20) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have h₀ : Measurable (fun XY : Points n × Points m => jointIntegrand XY.1 XY.2 0) := by
    have hs : Measurable (fun XY : Points n × Points m => (XY, (0 : ℝ))) := measurable_prodMk_right
    simpa only [Function.comp_def] using (jointIntegrand_measurable (n := n) (m := m)).comp hs
  rw [expected_integrand_rotation (n := n) (m := m) θ,
    regroup_projections (fun XY : Points n × Points m => jointIntegrand XY.1 XY.2 0) h₀]
  refine le_trans (lintegral_mono (μ := (realSampleLaw n).prod (realSampleLaw m)) ?_) (inverseRadius_bound hn hm)
  intro xy
  exact conditional_bound xy.1 xy.2

private theorem main_bound (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∫⁻ ω, (newEdges ω : ENNReal) ∂law n m < 10 := by
  apply lt_of_le_of_lt integral_count_le
  change (radialMass * 4) * ∫⁻ θ in directions,
    ∫⁻ XY, jointIntegrand XY.1 XY.2 θ ∂(planarSampleLaw n).prod (planarSampleLaw m) < _
  apply lt_of_le_of_lt (mul_le_mul_right (lintegral_mono (expected_integrand_bound hn hm)) _)
  have hlen : volume directions = ENNReal.ofReal (2 * π) := by
    rw [directions, Real.volume_Ioc]
    congr 1
    ring
  have hπ : 0 < 2 * π := by positivity
  rw [lintegral_const, Measure.restrict_apply_univ, hlen, radialMass_eq]
  have hc : (ENNReal.ofReal (2 * π))⁻¹ * 4 * (ENNReal.ofReal (49 / 20) * ENNReal.ofReal (2 * π)) =
      4 * ENNReal.ofReal (49 / 20) := by
    rw [mul_comm (ENNReal.ofReal (49 / 20)), ← mul_assoc, mul_right_comm (ENNReal.ofReal (2 * π))⁻¹,
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
  rw [hc, ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_ofNat (n := 10),
    ← ENNReal.ofReal_mul (by norm_num)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

end
end OMA.Proof_mo_375939

theorem OMA.solution : type_of% @OMA.S_mo_375939.main :=
  OMA.Proof_mo_375939.main_bound
