import OMAStatements.S_mo_363229

/-!
# Proof of the infinite-time modified heat variational classification

The key step is testing the residual against increasingly stretched temporal
cutoffs. After integrating by parts and normalizing, finite energy forces
every spatial test pairing with the Laplacian of the datum to vanish.
-/

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology ContDiff

namespace OMA.S_mo_363229

noncomputable section

private theorem open_positiveTime (n : ℕ) : IsOpen (positiveTime n) :=
  isOpen_lt continuous_const continuous_fst

private theorem contDiff_D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {k l : WithTop ℕ∞} (hg : ContDiff ℝ k g) (hkl : l + 1 ≤ k) (v : E) :
    ContDiff ℝ l (D v g) := by
  have hd : ∀ x, D v g x = fderiv ℝ g x v :=
    fun x => (hg.differentiable (by
      exact ne_of_gt ((by positivity : 0 < l + 1).trans_le hkl)) x).lineDeriv_eq_fderiv
  simpa only [show D v g = fun x => fderiv ℝ g x v from funext hd, comp_def, id_eq] using
    (hg.contDiff_fderiv_apply hkl).comp (contDiff_id.prodMk contDiff_const)

private theorem D_stationary_space {n : ℕ} (f : Space n → ℝ) (i : Fin n) :
    D (spaceDir i) (stationary f) = stationary (D (e i) f) := by
  funext p
  rfl

private theorem D_stationary_time {n : ℕ} (f : Space n → ℝ) (p : Spacetime n) :
    HasLineDerivAt ℝ (stationary f) 0 p timeDir := by
  simpa [HasLineDerivAt, stationary, timeDir] using (hasDerivAt_const (0 : ℝ) (f p.2))

private theorem classical_stationary {n : ℕ} {f : Space n → ℝ}
    (hf : ContDiff ℝ 2 f) : ClassicalHeat (stationary f) := by
  have hF : ContDiff ℝ 2 (stationary f) := hf.comp contDiff_snd
  have hD (v : Spacetime n) : ContDiff ℝ 1 (D v (stationary f)) :=
    contDiff_D hF (by norm_num) v
  refine ⟨hF.continuous.continuousOn, fun p _ => (D_stationary_time f p).lineDifferentiableAt,
    (hD _).continuous.continuousOn, ?_, fun i => (hD _).continuous.continuousOn,
    ?_, fun i j => (contDiff_D (hD (spaceDir i)) (l := 0) (by norm_num)
      (spaceDir j)).continuous.continuousOn⟩
  · exact fun p _ i => ((hF.differentiable (by norm_num) p).hasFDerivAt.hasLineDerivAt
      (spaceDir i)).lineDifferentiableAt
  · exact fun p _ i j => (((hD (spaceDir i)).differentiable (by norm_num) p).hasFDerivAt
      |>.hasLineDerivAt (spaceDir j)).lineDifferentiableAt

private theorem residual_stationary {n : ℕ} (f : Space n → ℝ) (p : Spacetime n) :
    residual (stationary f) p = - lap f p.2 := by
  have ht : D timeDir (stationary f) p = 0 := (D_stationary_time f p).lineDeriv
  simp only [residual, spatialLap, ht, zero_sub, D_stationary_space, stationary, lap]

private theorem compact_mul {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {U : Set E} (hU : IsOpen U) {a b : E → ℝ}
    (ha : ContinuousOn a U) (hb : Continuous b) (hc : HasCompactSupport b)
    (hs : tsupport b ⊆ U) : Integrable (fun x => a x * b x) μ := by
  apply Continuous.integrable_of_hasCompactSupport
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (ha.continuousAt (hU.mem_nhds hx)).mul hb.continuousAt
    · have hz : ∀ᶠ y in 𝓝 x, y ∈ (tsupport b)ᶜ :=
        (isClosed_tsupport b).isOpen_compl.mem_nhds (fun h => hx (hs h))
      apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [hz] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  · exact hc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right

private theorem ibp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsAddHaarMeasure μ] {U : Set E} (hU : IsOpen U)
    {a a' b b' : E → ℝ} {v : E}
    (ha : ContinuousOn a U) (ha' : ContinuousOn a' U)
    (hb : Continuous b) (hb' : Continuous b')
    (hc : HasCompactSupport b) (hc' : HasCompactSupport b')
    (hs : tsupport b ⊆ U) (hs' : tsupport b' ⊆ U)
    (hda : ∀ x ∈ U, HasLineDerivAt ℝ a (a' x) x v)
    (hdb : ∀ x, HasLineDerivAt ℝ b (b' x) x v) :
    (∫ x, a' x * b x ∂μ) = -(∫ x, a x * b' x ∂μ) := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (compact_mul (μ := μ) hU ha' hb hc hs) (compact_mul (μ := μ) hU ha hb' hc' hs')
    (compact_mul (μ := μ) hU ha hb hc hs) (fun x hx => hda x (hs hx)) (fun x _ => hdb x)
  simpa [neg_neg] using (congrArg Neg.neg h).symm

private theorem support_D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {v : E} (hg : Differentiable ℝ g) : tsupport (D v g) ⊆ tsupport g := by
  have h : D v g = fun x => fderiv ℝ g x v :=
    funext fun x => (hg x).lineDeriv_eq_fderiv
  rw [h]
  exact tsupport_fderiv_apply_subset ℝ v

private theorem line_from_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {p v : E} (h : DifferentiableAt ℝ g p) :
    HasLineDerivAt ℝ g (D v g p) p v :=
  (h.hasFDerivAt.hasLineDerivAt v).lineDifferentiableAt.hasLineDerivAt

private theorem continuous_residual {n : ℕ} {u : Spacetime n → ℝ} (hu : ClassicalHeat u) :
    ContinuousOn (residual u) (positiveTime n) := by
  exact hu.timeContinuous.sub (continuousOn_finsetSum _ fun i _ => hu.secondContinuous i i)

private instance haarSpace (n : ℕ) : IsAddHaarMeasure (volume : Measure (Space n)) :=
  isAddHaarMeasure_volume_pi (Fin n)

private instance haarSpacetime (n : ℕ) : IsAddHaarMeasure (volume : Measure (Spacetime n)) := by
  rw [volume_eq_prod]
  infer_instance

private theorem weak {n : ℕ} {u φ : Spacetime n → ℝ}
    (hu : ClassicalHeat u) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ positiveTime n) :
    (∫ p, residual u p * φ p) =
      -(∫ p, u p * D timeDir φ p) - ∫ p, u p * spatialLap φ p := by
  have ho := open_positiveTime n
  have hd (v : Spacetime n) : ContDiff ℝ 1 (D v φ) := contDiff_D hφ (by norm_num) v
  have hdd (v : Spacetime n) : Differentiable ℝ (D v φ) := (hd v).differentiable (by norm_num)
  have hs₁ (v : Spacetime n) : tsupport (D v φ) ⊆ tsupport φ :=
    support_D (hφ.differentiable (by norm_num))
  have hc₁ (v : Spacetime n) : HasCompactSupport (D v φ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (hs₁ v)
  have hs₂ (v : Spacetime n) : tsupport (D v (D v φ)) ⊆ tsupport (D v φ) := support_D (hdd v)
  have hc₂ (v : Spacetime n) : HasCompactSupport (D v (D v φ)) :=
    (hc₁ v).of_isClosed_subset (isClosed_tsupport _) (hs₂ v)
  have hcont₂ (v : Spacetime n) : Continuous (D v (D v φ)) :=
    (contDiff_D (hd v) (l := 0) (by norm_num) v).continuous
  have ht := ibp (μ := (volume : Measure (Spacetime n))) ho hu.continuousOn hu.timeContinuous
    hφ.continuous (hd timeDir).continuous hc (hc₁ timeDir) hs ((hs₁ timeDir).trans hs)
    (fun p hp => (hu.timeDifferentiable p hp).hasLineDerivAt)
    (fun p => line_from_diff (hφ.differentiable (by norm_num) p))
  have hx (i : Fin n) :
      (∫ p, D (spaceDir i) (D (spaceDir i) u) p * φ p) =
        ∫ p, u p * D (spaceDir i) (D (spaceDir i) φ) p := by
    let v := spaceDir i
    have h₁ := ibp (μ := (volume : Measure (Spacetime n))) ho
      (hu.spaceContinuous i) (hu.secondContinuous i i) hφ.continuous (hd v).continuous
      hc (hc₁ v) hs ((hs₁ v).trans hs)
      (fun p hp => (hu.secondDifferentiable p hp i i).hasLineDerivAt)
      (fun p => line_from_diff (hφ.differentiable (by norm_num) p))
    have h₂ := ibp (μ := (volume : Measure (Spacetime n))) ho hu.continuousOn
      (hu.spaceContinuous i) (hd v).continuous (hcont₂ v) (hc₁ v) (hc₂ v)
      ((hs₁ v).trans hs) ((hs₂ v).trans ((hs₁ v).trans hs))
      (fun p hp => (hu.spaceDifferentiable p hp i).hasLineDerivAt)
      (fun p => line_from_diff (hdd v p))
    simpa [h₂] using h₁
  have ha (i : Fin n) := compact_mul (μ := (volume : Measure (Spacetime n))) ho
    (hu.secondContinuous i i) hφ.continuous hc hs
  have hb (i : Fin n) := compact_mul (μ := (volume : Measure (Spacetime n))) ho
    hu.continuousOn (hcont₂ (spaceDir i)) (hc₂ _) ((hs₂ _).trans ((hs₁ _).trans hs))
  simp only [residual, spatialLap, sub_mul, Finset.sum_mul, Finset.mul_sum]
  rw [integral_sub (compact_mul ho hu.timeContinuous hφ.continuous hc hs)
    (integrable_finsetSum _ fun i _ => ha i), integral_finsetSum _ (fun i _ => ha i),
    integral_finsetSum _ (fun i _ => hb i), ht]
  congr 1
  exact Finset.sum_congr rfl fun i _ => hx i

private def tensor {n : ℕ} (b : ℝ → ℝ) (g : Space n → ℝ) (p : Spacetime n) : ℝ :=
  b p.1 * g p.2

private theorem tensor_support {n : ℕ} (b : ℝ → ℝ) (g : Space n → ℝ) :
    tsupport (tensor b g) ⊆ tsupport b ×ˢ tsupport g := by
  apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro p hp
  have hn : b p.1 * g p.2 ≠ 0 := hp
  exact ⟨subset_closure (left_ne_zero_of_mul hn), subset_closure (right_ne_zero_of_mul hn)⟩

private theorem tensor_compact {n : ℕ} {b : ℝ → ℝ} {g : Space n → ℝ}
    (hb : HasCompactSupport b) (hg : HasCompactSupport g) : HasCompactSupport (tensor b g) :=
  (hb.prod hg).of_isClosed_subset (isClosed_tsupport _) (tensor_support b g)

private theorem tensor_time {n : ℕ} {b : ℝ → ℝ} {g : Space n → ℝ}
    (hb : Differentiable ℝ b) : D timeDir (tensor b g) = tensor (deriv b) g := by
  funext p
  apply HasLineDerivAt.lineDeriv
  have h₁ : HasDerivAt (fun t : ℝ => p.1 + t) 1 0 := by
    simpa only [zero_add, Pi.add_def, id_eq] using
      (hasDerivAt_const (0 : ℝ) p.1).add (hasDerivAt_id 0)
  have h₂ : HasDerivAt b (deriv b p.1) ((fun t : ℝ => p.1 + t) 0) := by
    simpa using (hb p.1).hasDerivAt
  have h := (h₂.scomp (0 : ℝ) h₁).mul_const (g p.2)
  simpa [HasLineDerivAt, tensor, timeDir, comp_def] using h

private theorem tensor_space {n : ℕ} {b : ℝ → ℝ} {g : Space n → ℝ}
    (hg : Differentiable ℝ g) (i : Fin n) :
    D (spaceDir i) (tensor b g) = tensor b (D (e i) g) := by
  funext p
  apply HasLineDerivAt.lineDeriv
  have h := line_from_diff (v := e i) (hg p.2)
  unfold HasLineDerivAt at h
  simpa [HasLineDerivAt, tensor, spaceDir] using h.const_mul (b p.1)

private theorem tensor_lap {n : ℕ} {b : ℝ → ℝ} {g : Space n → ℝ}
    (hg : ContDiff ℝ 2 g) : spatialLap (tensor b g) = tensor b (lap g) := by
  funext p
  simp only [spatialLap, tensor_space (hg.differentiable (by norm_num)),
    tensor_space ((contDiff_D hg (l := 1) (by norm_num) _).differentiable (by norm_num))]
  simp [tensor, lap, Finset.mul_sum]

private theorem lap_continuous {n : ℕ} {g : Space n → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (lap g) :=
  continuous_finsetSum _ fun i _ =>
    (contDiff_D (contDiff_D hg (l := 1) (by norm_num) (e i)) (l := 0)
      (by norm_num) (e i)).continuous

private theorem lap_compact {n : ℕ} {g : Space n → ℝ}
    (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) : HasCompactSupport (lap g) := by
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport g)
  intro x hx
  by_contra h
  apply hx
  apply Finset.sum_eq_zero
  intro i _
  apply image_eq_zero_of_notMem_tsupport
  exact fun h₂ => h (support_D (hg.differentiable (by norm_num))
    (support_D ((contDiff_D hg (l := 1) (by norm_num) (e i)).differentiable (by norm_num)) h₂))

private def cutoff : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
private def b : ℝ → ℝ := cutoff
private def b' : ℝ → ℝ := deriv b
private def scale (s : ℝ) (a : ℝ → ℝ) (t : ℝ) := a (s * t)

private theorem b_diff : ContDiff ℝ 2 b := cutoff.contDiff

private theorem b'_eq : b' = D (1 : ℝ) b := by
  funext t
  rw [D, (b_diff.differentiable (by norm_num) t).lineDeriv_eq_fderiv]
  rfl

private theorem b'_diff : ContDiff ℝ 1 b' := by
  rw [b'_eq]
  exact contDiff_D b_diff (by norm_num) 1

private theorem b'_support : tsupport b' ⊆ tsupport b := by
  rw [b'_eq]
  exact support_D (b_diff.differentiable (by norm_num))

private theorem b_support : tsupport b ⊆ Ici 1 := by
  intro t ht
  have ht' := (show t ∈ tsupport cutoff from ht)
  rw [cutoff.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at ht'
  have := (abs_le.mp ht').1
  change -(1 : ℝ) ≤ t - 2 at this
  change 1 ≤ t
  linarith

private theorem b_integral_pos : 0 < ∫ t, b t := by
  have hi : Integrable b := b_diff.continuous.integrable_of_hasCompactSupport cutoff.hasCompactSupport
  by_contra! hn
  have hz : (∫ t, b t) = 0 := le_antisymm hn (integral_nonneg cutoff.nonneg')
  have ha := (integral_eq_zero_iff_of_nonneg cutoff.nonneg' hi).mp hz
  have hh : b = fun _ => 0 := eq_of_ae_eq ha b_diff.continuous continuous_const
  have h2 := congrFun hh (2 : ℝ)
  have hone : b 2 = 1 := cutoff.one_of_mem_closedBall (Metric.mem_closedBall_self (by
    change (0 : ℝ) ≤ 1 / 2; norm_num))
  linarith

private theorem scale_support {s : ℝ} {a : ℝ → ℝ} (hs : 0 < s)
    (ha : tsupport a ⊆ Ici 1) : tsupport (scale s a) ⊆ Ioi 0 := by
  have hsub : tsupport (scale s a) ⊆ (fun t => s * t) ⁻¹' tsupport a := by
    apply closure_minimal _ ((isClosed_tsupport a).preimage (by fun_prop))
    intro t ht
    exact subset_closure (show s * t ∈ (fun t => a t).support from ht)
  refine hsub.trans ?_
  intro t ht
  have h := ha ht
  change 1 ≤ s * t at h
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h) hs.le

private theorem scale_compact {s : ℝ} {a : ℝ → ℝ} (hs : s ≠ 0)
    (ha : HasCompactSupport a) : HasCompactSupport (scale s a) :=
  ha.comp_homeomorph (Homeomorph.mulLeft₀ s hs)

private theorem deriv_scale (s : ℝ) : deriv (scale s b) = fun t => s * scale s b' t := by
  funext t
  have hd := ((b_diff.differentiable (by norm_num) (s * t)).hasDerivAt.scomp t
    ((hasDerivAt_id t).const_mul s)).deriv
  change deriv (fun y => b (s * y)) t = _
  simpa [scale, b', id, comp_def, mul_comm] using hd

private theorem quad_bound {E : Type*} [MeasurableSpace E] {μ : Measure E} {a g : E → ℝ}
    (ha : Integrable (fun x => a x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (ε : ℝ) (he : 0 < ε) :
    |∫ x, a x * g x ∂μ| ≤
      (2 * ε)⁻¹ * (∫ x, a x ^ 2 ∂μ) + (ε / 2) * ∫ x, g x ^ 2 ∂μ := by
  have hp (x : E) : |a x * g x| ≤ (2 * ε)⁻¹ * a x ^ 2 + (ε / 2) * g x ^ 2 := by
    rw [abs_mul]
    have hh : (2 * ε)⁻¹ * a x ^ 2 + (ε / 2) * g x ^ 2 =
        (a x ^ 2 + ε ^ 2 * g x ^ 2) / (2 * ε) := by field_simp
    rw [hh, le_div_iff₀ (show 0 < 2 * ε by positivity)]
    nlinarith [sq_nonneg (|a x| - ε * |g x|), sq_abs (a x), sq_abs (g x)]
  have hi := (ha.const_mul (2 * ε)⁻¹).add (hg.const_mul (ε / 2))
  by_cases h : Integrable (fun x => a x * g x) μ
  · calc
      _ ≤ ∫ x, |a x * g x| ∂μ := by simpa [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ) (fun x => a x * g x))
      _ ≤ ∫ x, ((2 * ε)⁻¹ * a x ^ 2 + (ε / 2) * g x ^ 2) ∂μ :=
        integral_mono h.abs hi hp
      _ = _ := by rw [integral_add (ha.const_mul _) (hg.const_mul _), integral_const_mul,
          integral_const_mul]
  · rw [integral_undef h, abs_zero]
    exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))

private theorem tensor_sq {n : ℕ} (s : ℝ) (hs : 0 < s) (a : ℝ → ℝ) (g : Space n → ℝ) :
    (∫ p, tensor (scale s a) g p ^ 2) =
      s⁻¹ * ((∫ t, a t ^ 2) * ∫ x, g x ^ 2) := by
  simp_rw [tensor, mul_pow]
  rw [volume_eq_prod, integral_prod_mul (fun t => scale s a t ^ 2) (fun x => g x ^ 2)]
  change (∫ t, (fun y => a y ^ 2) (s * t)) * _ = _
  rw [integral_comp_mul_left (fun y => a y ^ 2) s, abs_of_pos (inv_pos.mpr hs)]
  simp [mul_assoc]

private theorem energy_sq {n : ℕ} {a : Spacetime n → ℝ} {K : ℝ≥0∞}
    (ha : ContinuousOn a (positiveTime n)) (hK : K < ⊤)
    (hle : (∫⁻ p in positiveTime n, ENNReal.ofReal (a p ^ 2)) ≤ K) :
    Integrable (fun p => (positiveTime n).indicator a p ^ 2) := by
  classical
  have hm := (open_positiveTime n).measurableSet
  have hi : Integrable (fun p => a p ^ 2) (volume.restrict (positiveTime n)) :=
    ⟨((ha.pow 2).aemeasurable hm).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr
        (hle.trans_lt hK)⟩
  have heq : (fun p => (positiveTime n).indicator a p ^ 2) =
      (positiveTime n).indicator (fun p => a p ^ 2) := by
    funext p
    by_cases hp : p ∈ positiveTime n <;> simp [hp]
  rw [heq]
  exact (integrable_indicator_iff hm).mpr hi

private theorem mul_zeroExt {n : ℕ} {a ψ : Spacetime n → ℝ}
    (hψ : tsupport ψ ⊆ positiveTime n) :
    (fun p => (positiveTime n).indicator a p * ψ p) = fun p => a p * ψ p := by
  funext p
  by_cases hp : p ∈ positiveTime n
  · simp [hp]
  · simp [image_eq_zero_of_notMem_tsupport (fun h => hp (hψ h))]

private theorem weak_difference {n : ℕ} {f : Space n → ℝ} {u φ : Spacetime n → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ClassicalHeat u) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ positiveTime n)
    (hL : Continuous (spatialLap φ)) (hcL : HasCompactSupport (spatialLap φ))
    (hsL : tsupport (spatialLap φ) ⊆ positiveTime n) :
    (∫ p, lap f p.2 * φ p) =
      -(∫ p, (positiveTime n).indicator (residual u) p * φ p) -
      (∫ p, (positiveTime n).indicator (u - stationary f) p * D timeDir φ p) -
      ∫ p, (positiveTime n).indicator (u - stationary f) p * spatialLap φ p := by
  have ht : ContDiff ℝ 1 (D timeDir φ) := contDiff_D hφ (by norm_num) _
  have hts : tsupport (D timeDir φ) ⊆ tsupport φ :=
    support_D (hφ.differentiable (by norm_num))
  have htc := hc.of_isClosed_subset (isClosed_tsupport _) hts
  simp only [mul_zeroExt hs, mul_zeroExt (hts.trans hs), mul_zeroExt hsL]
  have hF := classical_stationary hf
  have hwo := weak hu hφ hc hs
  have hwf := weak hF hφ hc hs
  simp only [residual_stationary, neg_mul, integral_neg] at hwf
  have split {w : Spacetime n → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
      (hws : tsupport w ⊆ positiveTime n) :
      (∫ p, (u - stationary f) p * w p) = (∫ p, u p * w p) - ∫ p, stationary f p * w p := by
    simp only [Pi.sub_apply, sub_mul]
    exact integral_sub (compact_mul (open_positiveTime n) hu.continuousOn hw hwc hws)
      (compact_mul (open_positiveTime n) hF.continuousOn hw hwc hws)
  rw [split ht.continuous htc (hts.trans hs), split hL hcL hsL]
  linarith

private theorem scaled_bound {n : ℕ} {v : Spacetime n → ℝ} {a : ℝ → ℝ} {g : Space n → ℝ}
    (hv : Integrable (fun p => v p ^ 2)) (ha : Continuous a) (hac : HasCompactSupport a)
    (hg : Continuous g) (hgc : HasCompactSupport g) {ε : ℝ} (he : 0 < ε) :
    |ε ^ 2 * (∫ p, v p * tensor (scale (ε ^ 2) a) g p)| ≤
      ε / 2 * ((∫ p, v p ^ 2) + (∫ t, a t ^ 2) * ∫ x, g x ^ 2) := by
  have he₂ : 0 < ε ^ 2 := by positivity
  have hsc : Continuous (scale (ε ^ 2) a) := ha.comp (by fun_prop)
  have ht : Continuous (tensor (scale (ε ^ 2) a) g) :=
    (hsc.comp continuous_fst).mul (hg.comp continuous_snd)
  have hc := tensor_compact (scale_compact he₂.ne' hac) hgc
  have hsq : Integrable (fun p => tensor (scale (ε ^ 2) a) g p ^ 2) :=
    (ht.pow 2).integrable_of_hasCompactSupport (by simpa [pow_two] using hc.mul_right)
  have h := mul_le_mul_of_nonneg_left (quad_bound hv hsq ε he) he₂.le
  rw [tensor_sq _ he₂] at h
  rw [abs_mul, abs_of_pos he₂]
  refine h.trans_eq ?_
  have h₁ : ε ^ 2 * (2 * ε)⁻¹ = ε / 2 := by field_simp
  have h₂ : ε ^ 2 * (ε ^ 2)⁻¹ = 1 := mul_inv_cancel₀ he₂.ne'
  calc
    _ = (ε ^ 2 * (2 * ε)⁻¹) * (∫ p, v p ^ 2) +
        (ε / 2) * (ε ^ 2 * (ε ^ 2)⁻¹) * ((∫ t, a t ^ 2) * ∫ x, g x ^ 2) := by ring
    _ = _ := by rw [h₁, h₂]; ring

/-- Stretching the temporal cutoff makes the normalized error terms tend to
zero, while the pairing of the stationary Laplacian with a spatial test
function is unchanged. -/
private theorem lap_eq_zero_of_finite {n : ℕ} {f : Space n → ℝ} {u : Spacetime n → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ClassicalHeat u) (hfin : cost f u < ⊤) : ∀ x, lap f x = 0 := by
  classical
  let U := positiveTime n
  let r := U.indicator (residual u)
  let v := U.indicator (u - stationary f)
  have hvcont := hu.continuousOn.sub (classical_stationary hf).continuousOn
  have hr : Integrable (fun p => r p ^ 2) := energy_sq (continuous_residual hu) hfin
    (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _)))
  have hv : Integrable (fun p => v p ^ 2) := energy_sq hvcont hfin
    (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _)))
  have hLap := lap_continuous hf
  apply congrFun (eq_of_ae_eq (μ := (volume : Measure (Space n))) ?_ hLap continuous_const)
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hLap.locallyIntegrable
  intro g hgTop hgc
  have hg : ContDiff ℝ 2 g := hgTop.of_le (by
    change (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)
  have hLg := lap_continuous hg
  have hLgc := lap_compact hg hgc
  have hb'c : HasCompactSupport b' :=
    cutoff.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) b'_support
  let Q : ℝ := (∫ t, b t) * ∫ x, g x * lap f x
  let K₁ : ℝ := (∫ p, r p ^ 2) + (∫ t, b t ^ 2) * ∫ x, g x ^ 2
  let K₂ : ℝ := (∫ p, v p ^ 2) + (∫ t, b' t ^ 2) * ∫ x, g x ^ 2
  let K₃ : ℝ := (∫ p, v p ^ 2) + (∫ t, b t ^ 2) * ∫ x, lap g x ^ 2
  have small (ε : ℝ) (he : 0 < ε) (hle : ε ≤ 1) : |Q| ≤ ε / 2 * (K₁ + K₂ + K₃) := by
    let s := ε ^ 2
    have hs : 0 < s := by dsimp [s]; positivity
    let φ := tensor (scale s b) g
    have hd : ContDiff ℝ 2 (scale s b) := b_diff.comp (by fun_prop)
    have hφ : ContDiff ℝ 2 φ := (hd.comp contDiff_fst).mul (hg.comp contDiff_snd)
    have hbsc := scale_compact hs.ne' (show HasCompactSupport b from cutoff.hasCompactSupport)
    have hc := tensor_compact hbsc hgc
    have supp (w : Space n → ℝ) : tsupport (tensor (scale s b) w) ⊆ U :=
      fun _ hp => scale_support hs b_support ((tensor_support _ _ hp).1)
    have hLs : spatialLap φ = tensor (scale s b) (lap g) := tensor_lap hg
    have ht : D timeDir φ = tensor (fun t => s * scale s b' t) g := by
      rw [show φ = tensor (scale s b) g from rfl, tensor_time (hd.differentiable (by norm_num)),
        deriv_scale]
    have H := weak_difference hf hu hφ hc (supp g)
      (hLs ▸ (hd.continuous.comp continuous_fst).mul (hLg.comp continuous_snd))
      (hLs ▸ tensor_compact hbsc hLgc) (hLs ▸ supp (lap g))
    let A := ∫ p, r p * φ p
    let B := ∫ p, v p * tensor (scale s b') g p
    let C := ∫ p, v p * tensor (scale s b) (lap g) p
    have hleft : (∫ p, lap f p.2 * φ p) = s⁻¹ * Q := by
      calc
        _ = ∫ p, tensor (scale s b) (fun x => g x * lap f x) p := by
          apply integral_congr_ae
          apply Eventually.of_forall
          intro p
          dsimp [φ, tensor]
          ring
        _ = _ := by
          change (∫ p : Spacetime n, scale s b p.1 * (g p.2 * lap f p.2)) = _
          rw [volume_eq_prod, integral_prod_mul (scale s b) (fun x => g x * lap f x)]
          change (∫ t, b (s * t)) * _ = _
          rw [integral_comp_mul_left b s, abs_of_pos (inv_pos.mpr hs)]
          simp [Q, mul_assoc]
    have htime : (∫ p, v p * D timeDir φ p) = s * B := by
      rw [ht, ← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro p
      unfold tensor
      ring
    change (∫ p, lap f p.2 * φ p) =
      -(∫ p, r p * φ p) - (∫ p, v p * D timeDir φ p) - ∫ p, v p * spatialLap φ p at H
    rw [hleft, htime, hLs] at H
    change s⁻¹ * Q = -A - s * B - C at H
    have heq : Q = - (s * A + s * (s * B) + s * C) := by
      field_simp [hs.ne'] at H
      linarith
    have hA : |s * A| ≤ ε / 2 * K₁ :=
      scaled_bound hr b_diff.continuous cutoff.hasCompactSupport hg.continuous hgc he
    have hB : |s * B| ≤ ε / 2 * K₂ :=
      scaled_bound hv b'_diff.continuous hb'c hg.continuous hgc he
    have hC : |s * C| ≤ ε / 2 * K₃ :=
      scaled_bound hv b_diff.continuous cutoff.hasCompactSupport hLg hLgc he
    have hB' : |s * (s * B)| ≤ ε / 2 * K₂ := calc
      _ = s * |s * B| := by rw [abs_mul, abs_of_pos hs]
      _ ≤ |s * B| := mul_le_of_le_one_left (abs_nonneg _) (by dsimp [s]; nlinarith)
      _ ≤ _ := hB
    rw [heq, abs_neg]
    have htri := (abs_add_le (s * A + s * (s * B)) (s * C)).trans
      (add_le_add_left (abs_add_le (s * A) (s * (s * B))) _)
    linarith
  have hQ : Q = 0 := by
    by_contra h
    have hq : 0 < |Q| := abs_pos.mpr h
    let K := K₁ + K₂ + K₃
    have hK : 0 ≤ K := by dsimp [K, K₁, K₂, K₃]; positivity
    let ε := min 1 (|Q| / (K + 1))
    have hε : 0 < ε := lt_min zero_lt_one (div_pos hq (by positivity))
    have hεK : ε * (K + 1) ≤ |Q| :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have H := small ε hε (min_le_left _ _)
    change |Q| ≤ ε / 2 * K at H
    nlinarith
  simpa [smul_eq_mul] using (mul_eq_zero.mp hQ).resolve_left b_integral_pos.ne'

private theorem eqOn_D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {U : Set E} (hU : IsOpen U) (h : EqOn a b U) (v : E) :
    EqOn (D v a) (D v b) U := by
  intro x hx
  unfold D
  rw [← lineDerivWithin_of_isOpen hU hx (f := a), ← lineDerivWithin_of_isOpen hU hx (f := b)]
  exact lineDerivWithin_congr' h hx

private theorem eqOn_residual {n : ℕ} {a b : Spacetime n → ℝ}
    (h : EqOn a b (positiveTime n)) : EqOn (residual a) (residual b) (positiveTime n) := by
  intro p hp
  have ht := eqOn_D (open_positiveTime n) h timeDir hp
  have hs (i : Fin n) := eqOn_D (open_positiveTime n)
    (eqOn_D (open_positiveTime n) h (spaceDir i)) (spaceDir i) hp
  simp only [residual, spatialLap, ht, hs]

private theorem cost_zero_of_stationary {n : ℕ} {f : Space n → ℝ} {u : Spacetime n → ℝ}
    (hh : ∀ x, lap f x = 0) (he : EqOn u (stationary f) (positiveTime n)) : cost f u = 0 := by
  have hz : ∀ᵐ p ∂volume.restrict (positiveTime n),
      ENNReal.ofReal ((residual u p) ^ 2 + (u p - f p.2) ^ 2) = 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Spacetime n)))
      (open_positiveTime n).measurableSet] with p hp
    simp [eqOn_residual he hp, residual_stationary, hh, he hp, stationary]
  exact (lintegral_congr_ae hz).trans lintegral_zero

private theorem stationary_of_cost_zero {n : ℕ} {f : Space n → ℝ} {u : Spacetime n → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ClassicalHeat u) (hzero : cost f u = 0) :
    EqOn u (stationary f) (positiveTime n) := by
  have hF := (classical_stationary hf).continuousOn
  have hv := hu.continuousOn.sub hF
  have ha := ((continuous_residual hu).pow 2).add (hv.pow 2)
  have ham := (ha.aemeasurable (μ := volume) (open_positiveTime n).measurableSet).ennreal_ofReal
  have hz := (lintegral_eq_zero_iff' ham).mp hzero
  apply eqOn_open_of_ae_eq (μ := volume) _ (open_positiveTime n) hu.continuousOn hF
  filter_upwards [hz] with p hp
  change ENNReal.ofReal ((residual u p) ^ 2 + (u p - f p.2) ^ 2) = 0 at hp
  have hle := ENNReal.ofReal_eq_zero.mp hp
  change u p = f p.2
  have hsq : (u p - f p.2) ^ 2 ≤ 0 := by linarith [sq_nonneg (residual u p)]
  exact sub_eq_zero.mp ((sq_nonpos_iff _).mp hsq)

/-- The displayed problem on the whole positive time axis has a finite
minimizer if and only if the datum is harmonic. In that case the stationary
datum is the unique minimizer on the positive-time domain and has energy zero.
Otherwise every competitor has infinite energy. -/
private theorem solved {n : ℕ} (f : Space n → ℝ) (hf : ContDiff ℝ 2 f) :
    ((∃ u : Spacetime n → ℝ, ClassicalHeat u ∧ cost f u < ⊤) ↔ ∀ x, lap f x = 0) ∧
    (∀ u : Spacetime n → ℝ, ClassicalHeat u →
      (cost f u = 0 ↔ (∀ x, lap f x = 0) ∧ EqOn u (stationary f) (positiveTime n))) ∧
    (∀ u : Spacetime n → ℝ, ClassicalHeat u →
      ((∀ w : Spacetime n → ℝ, ClassicalHeat w → cost f u ≤ cost f w) ↔
        (¬ ∀ x, lap f x = 0) ∨ EqOn u (stationary f) (positiveTime n))) := by
  have hF := classical_stationary hf
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨u, hu, hfin⟩
    exact lap_eq_zero_of_finite hf hu hfin
  · intro hh
    refine ⟨stationary f, hF, ?_⟩
    rw [cost_zero_of_stationary hh (fun _ _ => rfl)]
    exact ENNReal.zero_lt_top
  · intro u hu
    exact ⟨fun h => ⟨lap_eq_zero_of_finite hf hu (by rw [h]; exact ENNReal.zero_lt_top),
      stationary_of_cost_zero hf hu h⟩, fun ⟨hh, he⟩ => cost_zero_of_stationary hh he⟩
  · intro u hu
    by_cases hh : ∀ x, lap f x = 0
    · rw [show (¬ ∀ x, lap f x = 0) ↔ False from ⟨fun h => h hh, False.elim⟩, false_or]
      constructor
      · intro hm
        have h := hm (stationary f) hF
        rw [cost_zero_of_stationary hh (fun _ _ => rfl)] at h
        exact stationary_of_cost_zero hf hu (le_antisymm h bot_le)
      · intro he w _
        rw [cost_zero_of_stationary hh he]
        exact bot_le
    · have ht (w : Spacetime n → ℝ) (hw : ClassicalHeat w) : cost f w = ⊤ :=
        top_unique (not_lt.mp (fun h => hh (lap_eq_zero_of_finite hf hw h)))
      exact ⟨fun _ => Or.inl hh, fun _ w hw => (ht w hw).symm ▸ le_top⟩

end

end OMA.S_mo_363229

theorem OMA.solution : type_of% @OMA.S_mo_363229.main :=
  @OMA.S_mo_363229.solved
