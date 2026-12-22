/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement: Sudharsan Rajendiran (@SudharsanAnimations, 4e10109f0a836f887c81f1d7becd03d00bf5cb78).
Original problem: Dongyang Chen, https://mathoverflow.net/questions/409173.
Proof adapted from @bufoproover, lefttosolve2/open-math-agents PR #225914.
PR commit credit: @bufoproover.
Source: https://github.com/bufoproover/open-math-agents/blob/77d77a8e4025569847c5797e8737ded360295b6f/proofs/mo-409173.lean
Source commit: 77d77a8e4025569847c5797e8737ded360295b6f
Changes: added attribution and normalized line endings.
-/

import OMAStatements.S_mo_409173

open MeasureTheory Set ContinuousLinearMap
open scoped CompactlySupported ENNReal

namespace Counter409

abbrev C0 := C(unitInterval, ℝ)
noncomputable abbrev L := Lp ℝ 1 (volume : Measure unitInterval)
noncomputable abbrev vol : Measure unitInterval := volume

def dom : Submodule ℝ (C0 × C0) where
  carrier := {v | ∀ t, v.1 t + v.2 t = v.1 0 + v.2 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy t
    change (x.1 t + y.1 t) + (x.2 t + y.2 t) = (x.1 0 + y.1 0) + (x.2 0 + y.2 0)
    linarith [hx t, hy t]
  smul_mem' := by
    intro c x hx t
    change c * x.1 t + c * x.2 t = c * x.1 0 + c * x.2 0
    rw [← mul_add, ← mul_add, hx t]

noncomputable def partialForm (f : StrongDual ℝ C0) : (C0 × C0) →ₗ[ℝ] ℝ where
  toFun x := (f x.1 - f x.2 + ‖f‖ * (x.1 0 + x.2 0)) / 2
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

lemma positive_split (f : StrongDual ℝ C0) :
    ∃ p q : C0 →ₚ[ℝ] ℝ, (∀ x, p x - q x = f x) ∧ p 1 + q 1 = ‖f‖ := by
  let P := (partialForm f).toPMap dom
  let S := PointedCone.positive ℝ (C0 × C0)
  have hn : ∀ x : P.domain, (x : C0 × C0) ∈ S → 0 ≤ P x := by
    rintro ⟨⟨a,b⟩, hab⟩ hpos
    change 0 ≤ (f a - f b + ‖f‖ * (a 0 + b 0)) / 2
    have hpos' : (0 ≤ a) ∧ (0 ≤ b) := hpos
    have hnorm : ‖a - b‖ ≤ a 0 + b 0 := by
      apply ((a-b).norm_le (add_nonneg (hpos'.1 0) (hpos'.2 0))).mpr
      intro t
      change |a t - b t| ≤ a 0 + b 0
      have ht : a t + b t = a 0 + b 0 := hab t
      have ha : 0 ≤ a t := hpos'.1 t
      have hb : 0 ≤ b t := hpos'.2 t
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hf := (f.le_opNorm (a-b)).trans (mul_le_mul_of_nonneg_left hnorm f.opNorm_nonneg)
    rw [map_sub, Real.norm_eq_abs, abs_le] at hf
    linarith [hf.1]
  have hd : ∀ y : C0 × C0, ∃ x : P.domain, (x : C0 × C0) + y ∈ S := by
    rintro ⟨a,b⟩
    let c := max ‖a‖ ‖b‖
    let d : C0 := ContinuousMap.const unitInterval c
    refine ⟨⟨(d,d), fun _ => rfl⟩, ?_⟩
    change (0 ≤ d + a) ∧ (0 ≤ d + b)
    constructor <;> intro t <;> change 0 ≤ c + _
    · linarith [a.neg_norm_le_apply t, show ‖a‖ ≤ c from le_max_left _ _]
    · linarith [b.neg_norm_le_apply t, show ‖b‖ ≤ c from le_max_right _ _]
  obtain ⟨g, he, hp⟩ := riesz_extension S P hn hd
  let p := PositiveLinearMap.mk₀ (g.comp (LinearMap.inl ℝ C0 C0))
    (fun x hx => hp (x,0) (show (0 ≤ x) ∧ (0 ≤ (0 : C0)) from ⟨hx, le_rfl⟩))
  let q := PositiveLinearMap.mk₀ (g.comp (LinearMap.inr ℝ C0 C0))
    (fun x hx => hp (0,x) (show (0 ≤ (0 : C0)) ∧ (0 ≤ x) from ⟨le_rfl, hx⟩))
  refine ⟨p,q,?_,?_⟩
  · intro x
    have hmem : (x,-x) ∈ dom := fun t => by simp
    have h := he ⟨(x,-x),hmem⟩
    change g (x,-x) = (f x - f (-x) + ‖f‖ * (x 0 + (-x) 0)) / 2 at h
    change g (x,0) - g (0,x) = f x
    rw [← map_sub]
    simpa [sub_eq_add_neg] using h
  · have h := he ⟨((1 : C0),1), fun _ => rfl⟩
    change g (1,1) = (f 1 - f 1 + ‖f‖ * (1 + 1)) / 2 at h
    change g (1,0) + g (0,1) = ‖f‖
    rw [← map_add]
    simpa using h.trans (by ring)

noncomputable def p (f : StrongDual ℝ C0) := Classical.choose (positive_split f)
noncomputable def q (f : StrongDual ℝ C0) := Classical.choose (Classical.choose_spec (positive_split f))
lemma pq_spec (f : StrongDual ℝ C0) : (∀ x, p f x - q f x = f x) ∧ p f 1 + q f 1 = ‖f‖ :=
  Classical.choose_spec (Classical.choose_spec (positive_split f))

noncomputable def asCompact (p : C0 →ₚ[ℝ] ℝ) : C_c(unitInterval,ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun x => p x.toContinuousMap
      map_add' := fun _ _ => map_add p _ _
      map_smul' := fun _ _ => map_smul p _ _ }
    (fun _ hx => p.map_nonneg hx)

noncomputable abbrev positiveM (p : C0 →ₚ[ℝ] ℝ) := RealRMK.rieszMeasure (asCompact p)

lemma pos_rep (p : C0 →ₚ[ℝ] ℝ) (x : C0) : ∫ t, x t ∂positiveM p = p x :=
  RealRMK.integral_rieszMeasure (asCompact p) (CompactlySupportedContinuousMap.continuousMapEquiv x)

lemma signed_unique {a b c d : Measure unitInterval}
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] [IsFiniteMeasure d]
    (h : ∀ f : C0, (∫ x, f x ∂a) - (∫ x, f x ∂b) = (∫ x, f x ∂c) - (∫ x, f x ∂d)) :
    a.toSignedMeasure - b.toSignedMeasure = c.toSignedMeasure - d.toSignedMeasure := by
  have e : a + d = c + b := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    have hi (μ : Measure unitInterval) [IsFiniteMeasure μ] : Integrable f μ :=
      f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    rw [integral_add_measure (hi a) (hi d), integral_add_measure (hi c) (hi b)]
    have h' := h f.toContinuousMap
    change (∫ x, f x ∂a) - (∫ x, f x ∂b) = (∫ x, f x ∂c) - (∫ x, f x ∂d) at h'
    linarith
  ext1 s hs
  simp only [sub_apply, Measure.toSignedMeasure_apply_measurable hs]
  have e' := congrArg (fun m : Measure unitInterval => m.real s) e
  change (a+d).real s = (c+b).real s at e'
  rw [measureReal_add_apply, measureReal_add_apply] at e'
  linarith

noncomputable abbrev mp (f : StrongDual ℝ C0) := positiveM (p f)
noncomputable abbrev mq (f : StrongDual ℝ C0) := positiveM (q f)
noncomputable def sigma (f : StrongDual ℝ C0) : SignedMeasure unitInterval :=
  (mp f).toSignedMeasure - (mq f).toSignedMeasure

lemma sigma_rep (f : StrongDual ℝ C0) (g : C0) :
    (∫ x, g x ∂mp f) - (∫ x, g x ∂mq f) = f g := by
  rw [pos_rep, pos_rep, (pq_spec f).1]

lemma sigma_add (f g : StrongDual ℝ C0) : sigma (f+g) = sigma f + sigma g := by
  have h := signed_unique (a := mp (f+g)) (b := mq (f+g)) (c := mp f + mp g) (d := mq f + mq g) (by
    intro v
    have hi (μ : Measure unitInterval) [IsFiniteMeasure μ] : Integrable v μ :=
      v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
    rw [sigma_rep, integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _)]
    change f v + g v = _
    linarith [sigma_rep f v, sigma_rep g v])
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add] at h
  rw [sigma, sigma, sigma, sub_add_sub_comm]
  exact h

lemma sigma_budget (f : StrongDual ℝ C0) : (mp f).real univ + (mq f).real univ = ‖f‖ := by
  have h (p : C0 →ₚ[ℝ] ℝ) : (positiveM p).real univ = p 1 := by
    simpa using pos_rep p (1 : C0)
  rw [h, h, (pq_spec f).2]

lemma mulInt (f : unitInterval → ℝ) (hf : Integrable f vol) (g : C0) :
    Integrable (fun x ↦ f x * g x) vol := by
  simpa only [mul_comm] using hf.bdd_mul g.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (ContinuousMap.norm_coe_le_norm g))

lemma density_rep (f : L) :
    ∃ (a b : Measure unitInterval) (_ : IsFiniteMeasure a) (_ : IsFiniteMeasure b),
      a.toSignedMeasure - b.toSignedMeasure = vol.withDensityᵥ f ∧
      ∀ g : C0, (∫ x, g x ∂a) - (∫ x, g x ∂b) = ∫ x, f x * g x ∂vol := by
  let a := vol.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let b := vol.withDensity (fun x ↦ ENNReal.ofReal (-f x))
  have hf := L1.integrable_coeFn f
  let : IsFiniteMeasure a := isFiniteMeasure_withDensity_ofReal hf.2
  let : IsFiniteMeasure b := isFiniteMeasure_withDensity_ofReal hf.neg.2
  refine ⟨a,b,inferInstance,inferInstance,?_,?_⟩
  · exact (withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hf).symm
  · intro g
    have hm := L1.measurable_coeFn f
    change (∫ x, g x ∂vol.withDensity (fun x ↦ ENNReal.ofReal (f x))) -
      (∫ x, g x ∂vol.withDensity (fun x ↦ ENNReal.ofReal (-f x))) = _
    have hm' : Measurable (fun x ↦ ENNReal.ofReal (-f x)) := hm.neg.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (Filter.Eventually.of_forall (by simp)),
        integral_withDensity_eq_integral_toReal_smul hm' (Filter.Eventually.of_forall (by simp))]
    have ha : Integrable (fun x ↦ max (f x) 0) vol := hf.sup (integrable_zero _ _ vol)
    have hb : Integrable (fun x ↦ max (-f x) 0) vol := hf.neg.sup (integrable_zero _ _ vol)
    change (∫ x, max (f x) 0 * g x ∂vol) - (∫ x, max (-f x) 0 * g x ∂vol) = _
    rw [← integral_sub (mulInt _ ha g) (mulInt _ hb g)]
    apply integral_congr_ae
    filter_upwards [] with x
    change max (f x) 0 * g x - max (-f x) 0 * g x = _
    rw [← sub_mul]
    congr 1
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

noncomputable def density : SignedMeasure unitInterval →ₗ[ℝ] L where
  toFun s := (s.integrable_rnDeriv vol).toL1 _
  map_add' s t := by
    apply Lp.ext
    calc
      _ =ᵐ[vol] (s+t).rnDeriv vol := Integrable.coeFn_toL1 _
      _ =ᵐ[vol] s.rnDeriv vol + t.rnDeriv vol := SignedMeasure.rnDeriv_add _ _ _
      _ =ᵐ[vol] _ := ((Integrable.coeFn_toL1 (s.integrable_rnDeriv vol)).add
        (Integrable.coeFn_toL1 (t.integrable_rnDeriv vol))).symm.trans (Lp.coeFn_add _ _).symm
  map_smul' r s := by
    apply Lp.ext
    calc
      _ =ᵐ[vol] (r • s).rnDeriv vol := Integrable.coeFn_toL1 _
      _ =ᵐ[vol] r • s.rnDeriv vol := SignedMeasure.rnDeriv_smul _ _ _
      _ =ᵐ[vol] _ := ((Integrable.coeFn_toL1 (s.integrable_rnDeriv vol)).const_smul r).symm.trans (Lp.coeFn_smul _ _).symm

lemma density_bound (μ : Measure unitInterval) [IsFiniteMeasure μ] :
    ‖density μ.toSignedMeasure‖ ≤ μ.real univ := by
  let j : JordanDecomposition unitInterval := ⟨μ, 0, Measure.MutuallySingular.zero_right⟩
  have hj : μ.toSignedMeasure.toJordanDecomposition = j := by
    apply SignedMeasure.toJordanDecomposition_eq
    simp [j, JordanDecomposition.toSignedMeasure]
  rw [L1.norm_eq_integral_norm]
  have h : (density μ.toSignedMeasure : unitInterval → ℝ) =ᵐ[vol] fun x ↦ (μ.rnDeriv vol x).toReal := by
    refine (Integrable.coeFn_toL1 (μ.toSignedMeasure.integrable_rnDeriv vol)).trans ?_
    rw [SignedMeasure.rnDeriv_def, hj]
    filter_upwards [Measure.rnDeriv_zero vol] with x hx
    change (μ.rnDeriv vol x).toReal - (Measure.rnDeriv 0 vol x).toReal = _
    simp [hx]
  have h' : (fun x ↦ ‖density μ.toSignedMeasure x‖) =ᵐ[vol] fun x ↦ (μ.rnDeriv vol x).toReal := by
    filter_upwards [h] with x hx
    rw [hx, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [integral_congr_ae h', Measure.integral_toReal_rnDeriv']
  exact sub_le_self _ ENNReal.toReal_nonneg

lemma density_withDensity (f : L) : density (vol.withDensityᵥ f) = f := by
  apply Lp.ext
  refine (Integrable.coeFn_toL1 (SignedMeasure.integrable_rnDeriv (vol.withDensityᵥ f) vol)).trans ?_
  apply Integrable.ae_eq_of_withDensityᵥ_eq (SignedMeasure.integrable_rnDeriv _ _) (L1.integrable_coeFn f)
  exact SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ (Measure.withDensityᵥ_absolutelyContinuous _ _)

noncomputable def emb0 (f : L) : StrongDual ℝ C0 :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ x, f x * g x ∂vol
      map_add' := by
        intro g h
        change (∫ x, f x * (g x + h x) ∂vol) = _
        simp_rw [mul_add]
        exact integral_add (mulInt _ (L1.integrable_coeFn f) g) (mulInt _ (L1.integrable_coeFn f) h)
      map_smul' := by
        intro a g
        change (∫ x, f x * (a * g x) ∂vol) = a * _
        simp_rw [mul_left_comm (f _) a]
        exact integral_const_mul a _ } ‖f‖ (by
    intro g
    change ‖∫ x, f x * g x ∂vol‖ ≤ _
    rw [L1.norm_eq_integral_norm]
    calc
      _ ≤ ∫ x, ‖f x * g x‖ ∂vol := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖f x‖ * ‖g‖ ∂vol := by
        apply integral_mono ((mulInt _ (L1.integrable_coeFn f) g).norm)
          ((L1.integrable_coeFn f).norm.mul_const _)
        intro x
        change ‖f x * g x‖ ≤ ‖f x‖ * ‖g‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm g x) (norm_nonneg _)
      _ = _ := integral_mul_const _ _)

lemma emb0_bound (f : L) : ‖emb0 f‖ ≤ ‖f‖ := by
  unfold emb0
  apply LinearMap.mkContinuous_norm_le
  exact norm_nonneg f

noncomputable def emb : L →L[ℝ] StrongDual ℝ C0 :=
  LinearMap.mkContinuous
    { toFun := emb0
      map_add' := by
        intro f g
        ext h
        change (∫ x, (f + g) x * h x ∂vol) = (∫ x, f x * h x ∂vol) + ∫ x, g x * h x ∂vol
        rw [← integral_add (mulInt _ (L1.integrable_coeFn f) h) (mulInt _ (L1.integrable_coeFn g) h)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with x hx
        change (f + g) x = f x + g x at hx
        rw [hx, add_mul]
      map_smul' := by
        intro a f
        ext h
        change (∫ x, (a • f) x * h x ∂vol) = a * ∫ x, f x * h x ∂vol
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul a f] with x hx
        change (a • f) x = a * f x at hx
        rw [hx, mul_assoc] } 1 (by simpa using emb0_bound)

noncomputable def ret0 : StrongDual ℝ C0 →+ L := AddMonoidHom.mk'
  (fun f => density (sigma f)) (fun f g => by rw [sigma_add, map_add])

lemma ret0_bound (f : StrongDual ℝ C0) : ‖ret0 f‖ ≤ ‖f‖ := by
  change ‖density (sigma f)‖ ≤ _
  rw [sigma, map_sub, ← sigma_budget f]
  exact (norm_sub_le _ _).trans (add_le_add (density_bound _) (density_bound _))

lemma ret0_cont : Continuous ret0 := by
  have hh : LipschitzWith 1 ret0 := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ← ret0.map_sub] using ret0_bound (x-y)
  exact hh.continuous

noncomputable def ret : StrongDual ℝ C0 →L[ℝ] L := ret0.toRealLinearMap ret0_cont

lemma ret_emb (f : L) : ret (emb f) = f := by
  obtain ⟨a,b,ha,hb,he,hi⟩ := density_rep f
  have hs : sigma (emb f) = vol.withDensityᵥ f := by
    rw [← he]
    exact signed_unique (fun g => (sigma_rep (emb f) g).trans (hi g).symm)
  change density (sigma (emb f)) = f
  rw [hs, density_withDensity]

lemma unit_flat : ∃ f g : L, f ≠ 0 ∧ g ≠ 0 ∧ ‖f+g‖ = ‖f‖ + ‖g‖ ∧ ‖f-g‖ = ‖f‖ + ‖g‖ := by
  let a : C0 := ⟨fun x => max (1/2 - (x : ℝ)) 0, (continuous_const.sub continuous_subtype_val).max continuous_const⟩
  let b : C0 := ⟨fun x => max ((x : ℝ) - 1/2) 0, (continuous_subtype_val.sub continuous_const).max continuous_const⟩
  let C := ContinuousMap.toLp (E := ℝ) 1 vol ℝ
  let f : L := C a
  let g : L := C b
  have hc (v : C0) : (C v : unitInterval → ℝ) =ᵐ[vol] v := by
    rw [ContinuousMap.coe_toLp]
    exact ContinuousMap.coeFn_toAEEqFun _ _
  have hz (v : C0) (hv : C v = 0) : vol {x | v x ≠ 0} = 0 := by
    have he := (hc v).symm
    rw [hv] at he
    exact ae_iff.mp (he.trans (Lp.coeFn_zero ℝ 1 vol))
  let m : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  refine ⟨f,g,?_,?_,?_,?_⟩
  · intro hf
    have hs : Iio m ⊆ {x | a x ≠ 0} := by
      intro x hx
      change (x : ℝ) < 1/2 at hx
      exact ne_of_gt ((sub_pos.mpr hx).trans_le (le_max_left _ _))
    have h := measure_mono (μ := vol) hs
    rw [hz a hf, unitInterval.volume_Iio] at h
    norm_num [m] at h
  · intro hg
    have hs : Ioi m ⊆ {x | b x ≠ 0} := by
      intro x hx
      change 1/2 < (x : ℝ) at hx
      exact ne_of_gt ((sub_pos.mpr hx).trans_le (le_max_left _ _))
    have h := measure_mono (μ := vol) hs
    rw [hz b hg, unitInterval.volume_Ioi] at h
    norm_num [m] at h
  all_goals
    have hf := hc a
    have hg := hc b
    change (f : unitInterval → ℝ) =ᵐ[vol] a at hf
    change (g : unitInterval → ℝ) =ᵐ[vol] b at hg
    simp only [L1.norm_eq_integral_norm]
    rw [← integral_add (L1.integrable_coeFn f).norm (L1.integrable_coeFn g).norm]
    apply integral_congr_ae
  · filter_upwards [hf,hg,Lp.coeFn_add f g] with x h₁ h₂ h₃
    change (f+g) x = f x + g x at h₃
    simp only [h₃,h₁,h₂,a,b, ContinuousMap.coe_mk,Real.norm_eq_abs]
    have ha : 0 ≤ max (1/2 - (x : ℝ)) 0 := le_max_right _ _
    have hb : 0 ≤ max ((x : ℝ) - 1/2) 0 := le_max_right _ _
    rw [abs_of_nonneg (add_nonneg ha hb), abs_of_nonneg ha, abs_of_nonneg hb]
  · filter_upwards [hf,hg,Lp.coeFn_sub f g] with x h₁ h₂ h₃
    change (f-g) x = f x - g x at h₃
    simp only [h₃,h₁,h₂,a,b, ContinuousMap.coe_mk, Real.norm_eq_abs]
    rcases le_total (x : ℝ) (1/2) with hx | hx
    · rw [max_eq_right (sub_nonpos.mpr hx), sub_zero, abs_zero, add_zero]
    · rw [max_eq_right (sub_nonpos.mpr hx), zero_sub, abs_neg, abs_zero, zero_add]

section Geometry
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] (T : H →L[ℝ] E)

noncomputable abbrev quS := (fst ℝ E H + T.comp (snd ℝ E H)).ker
instance : IsClosed ((quS T : Submodule ℝ (E × H)) : Set (E × H)) := isClosed_ker _
noncomputable abbrev X := (E × H) ⧸ quS T
noncomputable abbrev Q : (E × H) →L[ℝ] X T := (quS T).mkQL
noncomputable abbrev J : E →L[ℝ] X T := (Q T).comp (inl ℝ E H)
noncomputable abbrev K : H →L[ℝ] X T := (Q T).comp (inr ℝ E H)

lemma q_bound (z : E × H) : ‖Q T z‖ ≤ ‖z‖ := Submodule.Quotient.norm_mk_le _ _
lemma j_bound (x : E) : ‖J T x‖ ≤ ‖x‖ := by
  change ‖Q T (x,0)‖ ≤ ‖x‖
  simpa [Prod.norm_def] using q_bound T (x,0)

lemma k_eq (h : H) : K T h = J T (T h) := by
  change Submodule.Quotient.mk (0,h) = Submodule.Quotient.mk (T h,0)
  rw [Submodule.Quotient.eq]
  change (fst ℝ E H + T.comp (snd ℝ E H)) _ = 0
  simp

lemma q_norm (f : StrongDual ℝ (X T)) : ‖f.comp (Q T)‖ = ‖f‖ := by
  apply le_antisymm
  · apply opNorm_le_bound _ (norm_nonneg f)
    intro z
    exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (q_bound T z) (norm_nonneg f))
  · apply opNorm_le_bound _ (norm_nonneg (f.comp (Q T)))
    intro x
    apply le_of_forall_pos_le_add
    intro ε hε
    have hp : 0 < ‖f.comp (Q T)‖ + 1 := by positivity
    obtain ⟨z, hz, hz'⟩ := Submodule.Quotient.norm_mk_lt x (div_pos hε hp)
    change Q T z = x at hz
    calc
      ‖f x‖ = ‖(f.comp (Q T)) z‖ := by rw [comp_apply,hz]
      _ ≤ ‖f.comp (Q T)‖ * ‖z‖ := (f.comp (Q T)).le_opNorm _
      _ ≤ ‖f.comp (Q T)‖ * (‖x‖ + ε / (‖f.comp (Q T)‖ + 1)) :=
        mul_le_mul_of_nonneg_left hz'.le (norm_nonneg (f.comp (Q T)))
      _ ≤ ‖f.comp (Q T)‖ * ‖x‖ + ε := by
        rw [mul_add]
        apply add_le_add_right
        calc
          _ ≤ (‖f.comp (Q T)‖ + 1) * (ε / (‖f.comp (Q T)‖ + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le hp.le)
          _ = ε := by field_simp

lemma near_eval {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (f : StrongDual ℝ D) (a : ℝ) (ha : a < ‖f‖) : ∃ x, ‖x‖ ≤ 1 ∧ a < f x := by
  by_contra! h
  have hn (x : D) (hx : ‖x‖ ≤ 1) : ‖f x‖ ≤ a := by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_,h x hx⟩
    have he := h (-x) (by simpa using hx)
    simpa [map_neg, neg_le] using he
  apply ha.not_ge
  rw [← f.sSup_unitClosedBall_eq_norm]
  refine csSup_le ((Metric.nonempty_closedBall.2 zero_le_one).image _) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact hn x (mem_closedBall_zero_iff.mp hx)

lemma prod_dual_norm (f : StrongDual ℝ (E × H)) :
    ‖f‖ = ‖f.comp (inl ℝ E H)‖ + ‖f.comp (inr ℝ E H)‖ := by
  let a := f.comp (inl ℝ E H)
  let b := f.comp (inr ℝ E H)
  have he (x : E) (y : H) : f (x,y) = a x + b y := by
    change f (x,y) = f (x,0) + f (0,y)
    rw [← map_add]; simp
  apply le_antisymm
  · apply opNorm_le_bound f (by change 0 ≤ ‖a‖ + ‖b‖; positivity)
    rintro ⟨x,y⟩
    change ‖f (x,y)‖ ≤ (‖a‖ + ‖b‖) * ‖(x,y)‖
    rw [he,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (a.le_opNorm x).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg a))
    · exact (b.le_opNorm y).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg b))
  · change ‖a‖ + ‖b‖ ≤ ‖f‖
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨x,hx,hx'⟩ := near_eval a (‖a‖ - ε / 2) (by linarith)
    obtain ⟨y,hy,hy'⟩ := near_eval b (‖b‖ - ε / 2) (by linarith)
    have hxy : ‖(x,y)‖ ≤ 1 := max_le hx hy
    have hf := (le_abs_self (f (x,y))).trans ((f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg f)))
    rw [he,mul_one] at hf
    linarith

lemma decom_norm (f : StrongDual ℝ (X T)) : ‖f‖ = ‖f.comp (J T)‖ + ‖(f.comp (J T)).comp T‖ := by
  conv_lhs => rw [← q_norm T f, prod_dual_norm]
  have h : (f.comp (Q T)).comp (inr ℝ E H) = (f.comp (J T)).comp T := by
    ext x
    change f (K T x) = f (J T (T x))
    rw [k_eq]
  rw [h, comp_assoc]

noncomputable def A : X T →L[ℝ] E := (quS T).liftQL (fst ℝ E H + T.comp (snd ℝ E H)) le_rfl
lemma A_j (x : E) : A T (J T x) = x := by
  change x + T 0 = x
  rw [map_zero,add_zero]

noncomputable def pre {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : V →L[ℝ] U) : StrongDual ℝ U →L[ℝ] StrongDual ℝ V :=
  (compL ℝ V U ℝ).flip m

lemma pull_j (f : StrongDual ℝ E) : (pre (A T) f).comp (J T) = f := by
  ext x
  change f (A T (J T x)) = f x
  rw [A_j]

lemma dz (f : StrongDual ℝ (X T)) (h0 : ‖f‖ = 0) : f = 0 := by
  ext x
  change f x = 0
  have h := f.le_opNorm x
  rw [h0, zero_mul] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg (f x)))

lemma no_flat
    (par : ∀ c d : StrongDual ℝ H, ‖c+d‖^2 + ‖c-d‖^2 = 2*(‖c‖^2 + ‖d‖^2))
    (ht : ∀ f : StrongDual ℝ E, f.comp T = 0 → f = 0)
    {f g : StrongDual ℝ (X T)} (hf : f ≠ 0) (hg : g ≠ 0)
    (hadd : ‖f+g‖ = ‖f‖ + ‖g‖) (hsub : ‖f-g‖ = ‖f‖ + ‖g‖) : False := by
  let a := f.comp (J T)
  let b := g.comp (J T)
  let c := a.comp T
  let d := b.comp T
  have he : ‖f‖ = ‖a‖ + ‖c‖ := decom_norm _ _
  have he' : ‖g‖ = ‖b‖ + ‖d‖ := decom_norm _ _
  have he₁ : ‖f+g‖ = ‖a+b‖ + ‖c+d‖ := by rw [decom_norm T, add_comp, add_comp]
  have he₂ : ‖f-g‖ = ‖a-b‖ + ‖c-d‖ := by rw [decom_norm T, sub_comp, sub_comp]
  have hc : 0 < ‖c‖ := by
    apply norm_pos_iff.mpr
    intro hc
    rw [ht a hc,hc] at he
    have h0 : ‖f‖ = 0 := by simpa only [norm_zero, add_zero] using he
    exact hf (dz T f h0)
  have hd : 0 < ‖d‖ := by
    apply norm_pos_iff.mpr
    intro hd
    rw [ht b hd,hd] at he'
    have h0 : ‖g‖ = 0 := by simpa only [norm_zero, add_zero] using he'
    exact hg (dz T g h0)
  have hp : ‖c+d‖ = ‖c‖ + ‖d‖ := by linarith [norm_add_le a b, norm_add_le c d]
  have hm : ‖c-d‖ = ‖c‖ + ‖d‖ := by linarith [norm_sub_le a b, norm_sub_le c d]
  have hh := par c d
  rw [hp,hm] at hh
  nlinarith [mul_pos hc hd]

end Geometry

noncomputable abbrev E := lp (fun _ : ℕ => C0) 1
noncomputable abbrev H := lp (fun _ : ℕ => ℝ) 2
instance hp2 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

lemma dual_par (c d : StrongDual ℝ H) : ‖c+d‖^2 + ‖c-d‖^2 = 2*(‖c‖^2 + ‖d‖^2) := by
  let e := (InnerProductSpace.toDual ℝ H).symm
  have he := parallelogram_law_with_norm ℝ (e c) (e d)
  rw [← e.map_add, ← e.map_sub, e.norm_map, e.norm_map, e.norm_map, e.norm_map] at he
  exact he

noncomputable def mon (k : ℕ) : C0 := ⟨fun x => (x : ℝ)^k, continuous_subtype_val.pow k⟩
lemma mon_bound (k : ℕ) : ‖mon k‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro x
  change ‖(x : ℝ)^k‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg x.2.1 _)]
  exact pow_le_one₀ x.2.1 x.2.2

lemma mon_total (f : StrongDual ℝ C0) (hf : ∀ k, f (mon k) = 0) : f = 0 := by
  have hp (p : Polynomial ℝ) : f (p.toContinuousMapOn unitInterval) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      change f (Polynomial.toContinuousMapOnAlgHom unitInterval (p+q)) = 0
      rw [map_add, map_add]
      change f (p.toContinuousMapOn unitInterval) + f (q.toContinuousMapOn unitInterval) = _
      simp [hp,hq]
    | monomial k a =>
      have he : (Polynomial.monomial k a).toContinuousMapOn unitInterval = a • mon k := by
        ext x
        simp [mon, smul_eq_mul]
      rw [he, map_smul, hf, smul_zero]
  ext g
  have hc : IsClosed {g : C0 | f g = 0} := isClosed_eq f.continuous continuous_const
  have hg := continuousMap_mem_polynomialFunctions_closure 0 1 g
  change g ∈ closure ((polynomialFunctions unitInterval : Set C0)) at hg
  have hh : (polynomialFunctions unitInterval : Set C0) ⊆ {g : C0 | f g = 0} := by
    rintro _ ⟨p,_,rfl⟩
    exact hp p
  exact closure_minimal hh hc hg

noncomputable abbrev ev (n : ℕ) : E →L[ℝ] C0 := lp.evalCLM ℝ (fun _ : ℕ => C0) 1 n
noncomputable abbrev ins (n : ℕ) : C0 →L[ℝ] E := lp.singleContinuousLinearMap ℝ (fun _ : ℕ => C0) 1 n
noncomputable abbrev evH (j : ℕ) : H →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 j
noncomputable def weight (j : ℕ) : ℝ := (1 / 2 : ℝ)^j / ((j.unpair.1 : ℝ) + 1)
noncomputable def chunk (j : ℕ) : H →L[ℝ] E :=
  (evH j).smulRight (weight j • ins j.unpair.1 (mon j.unpair.2))

lemma ev_bound (n : ℕ) (x : E) : ‖ev n x‖ ≤ ‖x‖ := lp.norm_apply_le_norm one_ne_zero x n
lemma ins_norm (n : ℕ) (f : C0) : ‖ins n f‖ = ‖f‖ := lp.norm_single (E := fun _ : ℕ => C0) zero_lt_one n f
lemma ev_ins (n m : ℕ) (f : C0) : ev n (ins m f) = if n = m then f else 0 := by
  change (lp.single (E := fun _ : ℕ => C0) 1 m f) n = _
  rw [lp.single_apply]; split_ifs <;> simp_all

lemma weight_pos (j : ℕ) : 0 < weight j := by unfold weight; positivity
lemma chunk_bound (j : ℕ) (x : H) : ‖chunk j x‖ ≤ weight j * ‖x‖ := by
  have hw := (weight_pos j).le
  change ‖evH j x • (weight j • ins j.unpair.1 (mon j.unpair.2))‖ ≤ _
  rw [norm_smul, norm_smul, ins_norm, Real.norm_eq_abs (weight j), abs_of_nonneg hw]
  have he : ‖evH j x‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x j
  calc
    _ ≤ ‖x‖ * (weight j * 1) := mul_le_mul he (mul_le_mul_of_nonneg_left (mon_bound _) hw) (mul_nonneg hw (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

lemma geoSum : Summable (fun j : ℕ => (1 / 2 : ℝ)^j) := summable_geometric_of_norm_lt_one (by norm_num)
set_option maxHeartbeats 1000000 in
lemma chunk_sum : Summable chunk := by
  refine Summable.of_norm_bounded (f := chunk) geoSum (fun j => ?_)
  exact (opNorm_le_bound (chunk j) (weight_pos j).le (chunk_bound j)).trans
    (div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _)))

noncomputable def T : H →L[ℝ] E := ∑' j, chunk j

lemma T_bound (n : ℕ) (h : H) : ‖ev n (T h)‖ ≤ (2 / ((n : ℝ) + 1)) * ‖h‖ := by
  have hs := (chunk_sum.hasSum.map (ContinuousLinearMap.apply ℝ _ h) (ContinuousLinearMap.apply ℝ _ h).continuous).map (ev n) (ev n).continuous
  change HasSum (fun j => ev n (chunk j h)) (ev n (T h)) at hs
  have hb (j : ℕ) : ‖ev n (chunk j h)‖ ≤ (1 / 2 : ℝ)^j * (‖h‖ / ((n : ℝ) + 1)) := by
    change ‖ev n (evH j h • (weight j • ins j.unpair.1 (mon j.unpair.2)))‖ ≤ _
    rw [map_smul, map_smul, ev_ins]
    split_ifs with he
    · rw [norm_smul, norm_smul, Real.norm_eq_abs (weight j), abs_of_nonneg (weight_pos j).le, he]
      have hx : ‖evH j h‖ ≤ ‖h‖ := lp.norm_apply_le_norm (by norm_num) h j
      have hw := (weight_pos j).le
      calc
        _ ≤ ‖h‖ * (weight j * 1) := mul_le_mul hx (mul_le_mul_of_nonneg_left (mon_bound _) hw) (mul_nonneg hw (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by simp [weight]; ring
    · simp only [smul_zero, norm_zero]; positivity
  have hbS := geoSum.mul_right (‖h‖ / ((n : ℝ) + 1))
  calc
    _ ≤ ∑' j : ℕ, (1 / 2 : ℝ)^j * (‖h‖ / ((n : ℝ) + 1)) := hs.norm_le_of_bounded hbS.hasSum hb
    _ = _ := by rw [tsum_mul_right, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]; norm_num; ring

lemma T_total (f : StrongDual ℝ E) (hf : f.comp T = 0) : f = 0 := by
  apply lp.ext_continuousLinearMap (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
  intro n
  have hn (k : ℕ) : (f.comp (ins n)) (mon k) = 0 := by
    let j := Nat.pair n k
    let h : H := lp.single 2 j (1 : ℝ)
    have hj : j.unpair = (n,k) := Nat.unpair_pair _ _
    have hs := chunk_sum.hasSum.map (ContinuousLinearMap.apply ℝ _ h) (ContinuousLinearMap.apply ℝ _ h).continuous
    change HasSum (fun i => chunk i h) (T h : E) at hs
    have he (i : ℕ) : evH i h = if i = j then 1 else 0 := by
      change (lp.single (E := fun _ : ℕ => ℝ) 2 j 1) i = _
      rw [lp.single_apply]; split_ifs <;> simp_all
    have hT : T h = weight j • ins n (mon k) := by
      rw [← hs.tsum_eq, tsum_eq_single j]
      · change evH j h • (weight j • ins j.unpair.1 (mon j.unpair.2)) = _
        rw [he, if_pos rfl, one_smul, hj]
      · intro i hi
        change evH i h • (weight i • ins i.unpair.1 (mon i.unpair.2)) = 0
        rw [he, if_neg hi, zero_smul]
    have hz := congrArg (fun g : StrongDual ℝ H => g h) hf
    change f (T h) = 0 at hz
    rw [hT, map_smul, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (weight_pos j).ne'
  simpa using mon_total (f.comp (ins n)) hn

noncomputable def clamp : ℝ → unitInterval := projIcc 0 1 zero_le_one

lemma clamp_preserving : MeasurePreserving clamp (volume.restrict unitInterval) vol := by
  have hm : Measurable clamp := continuous_projIcc.measurable
  constructor
  · exact hm
  · rw [← unitInterval.measurePreserving_coe.map_eq, Measure.map_map hm measurable_subtype_coe]
    have h : clamp ∘ (Subtype.val : unitInterval → ℝ) = id := by
      funext x
      exact projIcc_val zero_le_one x
    rw [h, Measure.map_id]

noncomputable def onInterval : OMA.S_mo_409173.L1unit →ₗᵢ[ℝ] L :=
  Lp.compMeasurePreservingₗᵢ ℝ Subtype.val unitInterval.measurePreserving_coe

noncomputable def onReal : L →ₗᵢ[ℝ] OMA.S_mo_409173.L1unit :=
  Lp.compMeasurePreservingₗᵢ ℝ clamp clamp_preserving

lemma onInterval_onReal (g : L) : onInterval (onReal g) = g := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ g) = g
  rw [← Lp.compMeasurePreserving_comp_apply]
  have h : clamp ∘ (Subtype.val : unitInterval → ℝ) = id := by
    funext x
    exact projIcc_val zero_le_one x
  simp [h]

noncomputable def equiv : OMA.S_mo_409173.L1unit ≃ₗᵢ[ℝ] L :=
  LinearIsometryEquiv.ofSurjective onInterval (fun g => ⟨onReal g, onInterval_onReal g⟩)

open OMA.S_mo_409173

lemma approx (ε : ℝ) (hε : 0 < ε) : AlmostComplCopy (StrongDual ℝ (X T)) ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/ε)
  have hδ : 2 / ((m : ℝ)+1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have hh := (div_lt_iff₀ hε).mp hm
    nlinarith
  let i := (pre (A T)).comp ((pre (ev m)).comp emb)
  let r := ret.comp ((pre (ins m)).comp (pre (J T)))
  have hij (f : L) : (i f).comp (J T) = (emb f).comp (ev m) := pull_j _ _
  have hri (f : L) : r (i f) = f := by
    change ret (((i f).comp (J T)).comp (ins m)) = f
    rw [hij]
    have hh : ((emb f).comp (ev m)).comp (ins m) = emb f := by
      ext g
      change emb f (ev m (ins m g)) = emb f g
      rw [ev_ins, if_pos rfl]
    rw [hh, ret_emb]
  have hi (f : L) : ‖i f‖ ≤ (1+ε) * ‖f‖ := by
    rw [decom_norm T, hij, add_mul, one_mul]
    have hf : ‖emb f‖ ≤ ‖f‖ := emb0_bound f
    apply add_le_add
    · apply opNorm_le_bound _ (norm_nonneg f)
      intro x
      exact ((emb f).le_opNorm _).trans (mul_le_mul hf (ev_bound m x) (norm_nonneg _) (norm_nonneg _))
    · apply opNorm_le_bound _ (mul_nonneg hε.le (norm_nonneg f))
      intro x
      calc
        _ ≤ ‖emb f‖ * ‖ev m (T x)‖ := (emb f).le_opNorm _
        _ ≤ ‖f‖ * (ε * ‖x‖) := mul_le_mul hf
          ((T_bound m x).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg x))) (norm_nonneg _) (norm_nonneg f)
        _ = _ := by ring
  have hr (f : StrongDual ℝ (X T)) : ‖r f‖ ≤ ‖f‖ := by
    change ‖ret ((f.comp (J T)).comp (ins m))‖ ≤ _
    refine (ret0_bound _).trans ?_
    apply opNorm_le_bound _ (norm_nonneg f)
    intro g
    change ‖f (J T (ins m g))‖ ≤ ‖f‖ * ‖g‖
    exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((j_bound _ _).trans_eq (ins_norm m g)) (norm_nonneg f))
  refine ⟨i.comp equiv.toLinearIsometry.toContinuousLinearMap, i.comp r, ?_, ?_, ?_, ?_⟩
  · intro f
    change ‖f‖ ≤ ‖i (equiv f)‖ ∧ ‖i (equiv f)‖ ≤ (1 + ε) * ‖f‖
    have hl := hr (i (equiv f))
    rw [hri] at hl
    rw [← equiv.norm_map f]
    exact ⟨hl, hi _⟩
  · intro x
    change i (r (i (r x))) = i (r x)
    rw [hri]
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨equiv.symm (r y), by change i (equiv (equiv.symm (r y))) = i (r y); rw [equiv.apply_symm_apply]⟩
    · rintro ⟨y,rfl⟩
      exact ⟨i (equiv y), by change i (r (i (equiv y))) = i (equiv y); rw [hri]⟩
  · apply opNorm_le_bound _ (by linarith)
    intro x
    exact (hi (r x)).trans (mul_le_mul_of_nonneg_left (hr x) (by linarith))

lemma not_isom : ¬ IsomComplCopy (StrongDual ℝ (X T)) := by
  rintro ⟨e, P, -⟩
  obtain ⟨a,b,ha,hb,hp,hm⟩ := unit_flat
  let k := e.comp equiv.symm.toLinearIsometry
  let j := k.toLinearMap
  have hj (f : L) : ‖j f‖ = ‖f‖ := k.norm_map f
  have hne (f : L) (hf : f ≠ 0) : j f ≠ 0 := by
    intro h0
    apply hf
    exact k.injective (h0.trans j.map_zero.symm)
  refine no_flat T dual_par T_total (hne a ha) (hne b hb) ?_ ?_
  · rw [← j.map_add, hj, hj, hj, hp]
  · rw [← j.map_sub, hj, hj, hj, hm]

end Counter409

theorem OMA.solution : type_of% @OMA.S_mo_409173.main := by
  exact ⟨Counter409.X Counter409.T, inferInstance, inferInstance, inferInstance,
    Counter409.approx, Counter409.not_isom⟩
