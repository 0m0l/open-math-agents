import OMAStatements.S_mo_347959

open OMA.S_mo_347959 Filter MeasureTheory Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise
namespace Mo347959

lemma diskComp : IsCompact disk := isCompact_closedBall _ _
lemma diskMeas : MeasurableSet disk := measurableSet_closedBall
lemma finTwo (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
noncomputable def flat : MetricField := fun _ => 1
lemma flatSmooth : SmoothOnDisk flat := ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
lemma flatPos (x : Plane) : (flat x).PosDef := Matrix.PosDef.one
@[simp] lemma flatDensity (x : Plane) : volumeDensity flat x = 1 := by simp [volumeDensity, flat]
@[simp] lemma flatRaise (x : Plane) (a : Fin 2 → ℝ) : raiseIndex flat x a = a := by simp [raiseIndex, flat]
noncomputable def pick (i : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
noncomputable def radialCLM : Plane →L[ℝ] Plane →L[ℝ] ℝ := (pick 0).smulRight (pick 0) + (pick 1).smulRight (pick 1)
noncomputable def radial : Form 1 := fun x => ContinuousAlternatingMap.ofSubsingleton ℝ Plane ℝ (0 : Fin 1) (radialCLM x)
lemma radialSmooth : SmoothOnDisk radial := by
  refine ⟨univ, isOpen_univ, subset_univ _, ?_⟩
  exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Plane) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp radialCLM.contDiff).contDiffOn
noncomputable def coeff (w : Form 1) (i : Fin 2) := fun x => formCoords w x i
lemma radialCoords (x : Plane) (i : Fin 2) : coeff radial i x = pick i x := by
  fin_cases i <;> simp [coeff, formCoords, radial, radialCLM, pick, coordVector]
noncomputable def ev (i : Fin 2) : (Plane [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ Plane ℝ (fun _ => coordVector i)
lemma coordInjective (T : Plane [⋀^Fin 1]→L[ℝ] ℝ) (h : ∀ i, ev i T = 0) : T = 0 := by
  let e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Plane) (F := ℝ) (0 : Fin 1)
  apply e.symm.injective
  rw [map_zero]
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
  intro i
  change e.symm T (EuclideanSpace.basisFun (Fin 2) ℝ i) = 0
  rw [EuclideanSpace.basisFun_apply]
  exact h i
lemma coeffDiff {w : Form 1} {x : Plane} {m : WithTop ℕ∞} (h : ContDiffAt ℝ m w x) (i : Fin 2) :
    ContDiffAt ℝ m (coeff w i) x := (ev i).contDiff.contDiffAt.comp x h
lemma partDiff {f : Plane → ℝ} {x : Plane} (h : ContDiffAt ℝ 2 f x) (i : Fin 2) :
    ContDiffAt ℝ 1 (fun y => partialCoord f i y) x := by
  have hm : ContDiffAt ℝ 1 (fderiv ℝ f) x := h.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (coordVector i)).contDiff.contDiffAt.comp x hm
lemma partCont {f : Plane → ℝ} {s : Set Plane} (h : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (i : Fin 2) :
    ContinuousOn (fun x => partialCoord f i x) s := by
  intro x hx
  have hm : ContDiffAt ℝ 0 (fderiv ℝ f) x := (h x hx).fderiv_right (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℝ (coordVector i)).continuous.continuousAt.comp hm.continuousAt).continuousWithinAt
lemma partAdd {f g : Plane → ℝ} {x : Plane} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    partialCoord (fun y => f y + g y) i x = partialCoord f i x + partialCoord g i x := by
  change (fderiv ℝ (f+g) x) (coordVector i) = _
  rw [fderiv_add hf hg]
  rfl
lemma partSub {f g : Plane → ℝ} {x : Plane} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    partialCoord (fun y => f y - g y) i x = partialCoord f i x - partialCoord g i x := by
  change (fderiv ℝ (f-g) x) (coordVector i) = _
  rw [fderiv_sub hf hg]
  rfl
lemma partSymm {f : Plane → ℝ} {x : Plane} (h : ContDiffAt ℝ 2 f x) (i j : Fin 2) :
    partialCoord (fun y => partialCoord f i y) j x = partialCoord (fun y => partialCoord f j y) i x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hh (v u : Plane) : fderiv ℝ (fun y => fderiv ℝ f y u) x v = fderiv ℝ (fderiv ℝ f) x v u := by
    exact congrArg (fun T : Plane →L[ℝ] ℝ => T v) (((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x hd.hasFDerivAt).fderiv)
  unfold partialCoord
  rw [hh, hh]
  exact h.isSymmSndFDerivAt (by norm_num) _ _
noncomputable def lap (f : Plane → ℝ) (x : Plane) : ℝ :=
  partialCoord (fun y => partialCoord f 0 y) 0 x + partialCoord (fun y => partialCoord f 1 y) 1 x
noncomputable def divW (w : Form 1) (x : Plane) : ℝ := partialCoord (coeff w 0) 0 x + partialCoord (coeff w 1) 1 x
noncomputable def curlW (w : Form 1) (x : Plane) : ℝ := partialCoord (coeff w 1) 0 x - partialCoord (coeff w 0) 1 x
lemma deltaFlat (w : Form 1) : deltaOne flat w = fun x => -divW w x := by
  funext x
  simp [deltaOne, divW, Fin.sum_univ_two]
  rfl
lemma extFlat {w : Form 1} {x : Plane} (h : DifferentiableAt ℝ w x) : extDeriv w x coordVector = curlW w x := by
  rw [extDeriv_apply h]
  change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ (fun y => w y (i.removeNth coordVector)) x (coordVector i)) = _
  rw [Fin.sum_univ_two]
  have e0 : (0 : Fin 2).removeNth coordVector = (fun _ : Fin 1 => coordVector 1) := by funext j; fin_cases j; rfl
  have e1 : (1 : Fin 2).removeNth coordVector = (fun _ : Fin 1 => coordVector 0) := by funext j; fin_cases j; rfl
  simp [e0, e1, curlW, sub_eq_add_neg]
  rfl
lemma lapZero {w : Form 1} {x : Plane} (h : ContDiffAt ℝ 2 w x) :
    lap (coeff w 0) x = partialCoord (divW w) 0 x - partialCoord (curlW w) 1 x := by
  unfold lap divW curlW
  have hd (i j : Fin 2) := (partDiff (coeffDiff h i) j).differentiableAt one_ne_zero
  rw [partAdd (hd _ _) (hd _ _), partSub (hd _ _) (hd _ _), partSymm (coeffDiff h 1) 1 0]
  ring
lemma lapOne {w : Form 1} {x : Plane} (h : ContDiffAt ℝ 2 w x) :
    lap (coeff w 1) x = partialCoord (divW w) 1 x + partialCoord (curlW w) 0 x := by
  unfold lap divW curlW
  have hd (i j : Fin 2) := (partDiff (coeffDiff h i) j).differentiableAt one_ne_zero
  rw [partAdd (hd _ _) (hd _ _), partSub (hd _ _) (hd _ _), partSymm (coeffDiff h 0) 0 1]
  ring
lemma divDiff {w : Form 1} {x : Plane} (h : ContDiffAt ℝ 2 w x) : ContDiffAt ℝ 1 (divW w) x :=
  (partDiff (coeffDiff h 0) 0).add (partDiff (coeffDiff h 1) 1)
lemma curlDiff {w : Form 1} {x : Plane} (h : ContDiffAt ℝ 2 w x) : ContDiffAt ℝ 1 (curlW w) x :=
  (partDiff (coeffDiff h 1) 0).sub (partDiff (coeffDiff h 0) 1)
lemma partCongr {f g : Plane → ℝ} {x : Plane} (h : f =ᶠ[nhds x] g) (i : Fin 2) : partialCoord f i x = partialCoord g i x := by
  unfold partialCoord
  rw [h.fderiv_eq]
lemma smoothAtDisk {w : Form 1} (h : SmoothOnDisk w) {x : Plane} (hx : x ∈ disk) : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 w y := by
  obtain ⟨U, hU, hsub, hs⟩ := h
  filter_upwards [hU.mem_nhds (hsub hx)] with y hy
  exact ((hs y hy).contDiffAt (hU.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top)
noncomputable def err (w : Form 1) (i : Fin 2) (x : Plane) := coeff w i x - pick i x
lemma errDiff {w : Form 1} {x : Plane} (h : ContDiffAt ℝ 2 w x) (i : Fin 2) : ContDiffAt ℝ 2 (err w i) x :=
  (coeffDiff h i).sub (pick i).contDiff.contDiffAt
lemma lapErr {w : Form 1} {x : Plane} (h : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 w y) (i : Fin 2) : lap (err w i) x = lap (coeff w i) x := by
  have hh (j : Fin 2) : partialCoord (fun y => partialCoord (err w i) j y) j x = partialCoord (fun y => partialCoord (coeff w i) j y) j x := by
    have he : (fun y => partialCoord (err w i) j y) =ᶠ[nhds x] (fun y => partialCoord (coeff w i) j y - pick i (coordVector j)) := by
      filter_upwards [h] with y hy
      unfold err
      rw [partSub ((coeffDiff hy i).differentiableAt (by norm_num)) (pick i).differentiableAt]
      simp [partialCoord]
    rw [partCongr he j, partSub ((partDiff (coeffDiff h.self_of_nhds i) j).differentiableAt one_ne_zero) (differentiableAt_const (pick i (coordVector j)))]
    simp [partialCoord]
  simp only [lap, hh]
lemma dirBounds {w : Form 1} {x : Plane} (h : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 w y) (i : Fin 2) :
    |partialCoord (divW w) i x| = |partialCoord (deltaOne flat w) i x| ∧
    |partialCoord (curlW w) i x| = |deltaTwoCoords flat (extDeriv w) x (1-i)| := by
  constructor
  · rw [deltaFlat]
    change _ = |(fderiv ℝ (-divW w) x) (coordVector i)|
    rw [fderiv_neg]
    simp [partialCoord]
  · have he : (fun y => extDeriv w y coordVector) =ᶠ[nhds x] curlW w := by
      filter_upwards [h] with y hy
      exact extFlat (hy.differentiableAt (by norm_num))
    rcases finTwo i with rfl | rfl <;> simp [deltaTwoCoords, partCongr he]
lemma flatLp (p : ℝ) (a : Plane → Fin 2 → ℝ) :
    covectorLp flat p a = eLpNorm (fun x => Real.sqrt (a x 0 ^ 2 + a x 1 ^ 2)) (ENNReal.ofReal p) (volume.restrict disk) := by
  simp [covectorLp, Fin.sum_univ_two, pow_two]
lemma absPair {a b : ℝ} : |a| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs a]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
lemma selectLp {a : Plane → Fin 2 → ℝ} (i : Fin 2) (p : ℝ) :
    eLpNorm (fun x => a x i) (ENNReal.ofReal p) (volume.restrict disk) ≤ covectorLp flat p a := by
  rw [flatLp]
  apply eLpNorm_mono (fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rcases finTwo i with rfl | rfl
  · exact absPair
  · rw [add_comm]; exact absPair
lemma eqLp {a b : Plane → ℝ} (h : ∀ x ∈ disk, |a x| = |b x|) (p : ℝ) :
    eLpNorm a (ENNReal.ofReal p) (volume.restrict disk) = eLpNorm b (ENNReal.ofReal p) (volume.restrict disk) := by
  apply eLpNorm_congr_norm_ae
  apply (ae_restrict_mem diskMeas).mono
  intro x hx
  simpa only [Real.norm_eq_abs] using h x hx
lemma toL1 {a : ℕ → Plane → ℝ} (ha : ∀ n, ContinuousOn (a n) disk) {p : ℝ} (hp : 1 ≤ p)
    (hb : (⨆ n, eLpNorm (a n) (ENNReal.ofReal p) (volume.restrict disk)) < ⊤) :
    ∃ C : ℝ, ∀ n, (∫ x in disk, |a n x|) ≤ C := by
  let μ : Measure Plane := volume.restrict disk
  have : IsFiniteMeasure μ := ⟨by rw [show μ univ = volume disk by simp [μ]]; exact diskComp.measure_lt_top⟩
  let K := (⨆ n, eLpNorm (a n) (ENNReal.ofReal p) μ) * μ univ ^ (1 / (1 : ℝ) - 1 / (ENNReal.ofReal p).toReal)
  have hK : K < ⊤ := ENNReal.mul_lt_top hb (ENNReal.rpow_lt_top_of_nonneg (by rw [ENNReal.toReal_ofReal (by linarith)]; simp; exact (inv_le_one₀ (by linarith)).mpr hp) (measure_ne_top _ _))
  refine ⟨K.toReal, fun n => ?_⟩
  have hle : eLpNorm (a n) 1 μ ≤ K := by
    have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp' ((ha n).aestronglyMeasurable diskMeas)).trans ?_
    simp only [ENNReal.toReal_one, K]
    gcongr
    exact le_iSup (fun n => eLpNorm (a n) (ENNReal.ofReal p) μ) n
  have hi : Integrable (fun x => |a n x|) μ := (ha n).abs.integrableOn_compact diskComp
  have he : ENNReal.ofReal (∫ x, |a n x| ∂μ) = eLpNorm (a n) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => abs_nonneg _)]
    simp [Real.enorm_eq_ofReal_abs]
  have hr := ENNReal.toReal_mono hK.ne hle
  rwa [← he, ENNReal.toReal_ofReal (integral_nonneg (fun x => abs_nonneg _))] at hr
lemma L2sq {a : Plane → ℝ} (ha : ContinuousOn a disk) :
    (∫ x in disk, a x ^ 2) = (eLpNorm a 2 (volume.restrict disk)).toReal ^ 2 := by
  let μ : Measure Plane := volume.restrict disk
  have he := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := (2 : NNReal)) (f := a) (by norm_num)
  have hi : Integrable (fun x => a x ^ 2) μ := (ha.pow 2).integrableOn_compact diskComp
  have hl := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg (a x))
  have hp (x : Plane) : ENNReal.ofReal (a x ^ 2) = ‖a x‖ₑ ^ (2 : ℕ) := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]; simp
  simp_rw [hp] at hl
  norm_num at he
  rw [← he] at hl
  have hh := congrArg ENNReal.toReal hl
  rw [ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _), ENNReal.toReal_pow] at hh
  exact hh
lemma l2Errors {s : ℕ → Form 1} (hs : ∀ n, SmoothOnDisk (s n))
    (hlim : Tendsto (fun n => covectorLp flat 2 (formCoords (fun x => s n x - radial x))) atTop (nhds 0)) (i : Fin 2) :
    Tendsto (fun n => ∫ x in disk, err (s n) i x ^ 2) atTop (nhds 0) := by
  have hc (n : ℕ) : ContinuousOn (err (s n) i) disk := fun x hx => (errDiff (smoothAtDisk (hs n) hx).self_of_nhds i).continuousAt.continuousWithinAt
  simp_rw [fun n => L2sq (hc n)]
  have h : Tendsto (fun n => eLpNorm (err (s n) i) 2 (volume.restrict disk)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => bot_le) (fun n => ?_)
    have he : (fun x => formCoords (fun x => s n x - radial x) x i) = err (s n) i := by
      funext x
      change coeff (s n) i x - coeff radial i x = _
      rw [radialCoords]
      rfl
    have hs' := selectLp (a := formCoords (fun x => s n x - radial x)) i 2
    rw [he, show ENNReal.ofReal (2:ℝ) = 2 by norm_num] at hs'
    exact hs'
  have e := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  simpa only [Function.comp_def, ENNReal.toReal_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using e.pow 2
set_option maxHeartbeats 2000000 in
lemma lapBounds {s : ℕ → Form 1} (hs : ∀ n, SmoothOnDisk (s n)) {p : ℝ} (hp : 1 < p)
    (hc : (⨆ n, covectorLp flat p (deltaTwoCoords flat (extDeriv (s n)))) < ⊤)
    (hd : (⨆ n, covectorLp flat p (fun x i => partialCoord (deltaOne flat (s n)) i x)) < ⊤) (i : Fin 2) :
    ∃ C : ℝ, ∀ n, (∫ x in disk, |lap (err (s n) i) x|) ≤ C := by
  let d (n : ℕ) (x : Plane) := partialCoord (divW (s n)) i x
  let c (n : ℕ) (x : Plane) := partialCoord (curlW (s n)) (1-i) x
  have dc (n : ℕ) : ContinuousOn (d n) disk := partCont (fun x hx => divDiff (smoothAtDisk (hs n) hx).self_of_nhds) i
  have cc (n : ℕ) : ContinuousOn (c n) disk := partCont (fun x hx => curlDiff (smoothAtDisk (hs n) hx).self_of_nhds) (1-i)
  have db (n : ℕ) : eLpNorm (d n) (ENNReal.ofReal p) (volume.restrict disk) ≤ covectorLp flat p (fun x i => partialCoord (deltaOne flat (s n)) i x) := by
    let a : Plane → Fin 2 → ℝ := fun x i => partialCoord (deltaOne flat (s n)) i x
    change _ ≤ covectorLp flat p a
    have e := eqLp (a := d n) (b := fun x => a x i) (fun x hx => (dirBounds (smoothAtDisk (hs n) hx) i).1) p
    exact e.le.trans (selectLp (a := a) i p)
  have cb (n : ℕ) : eLpNorm (c n) (ENNReal.ofReal p) (volume.restrict disk) ≤ covectorLp flat p (deltaTwoCoords flat (extDeriv (s n))) := by
    let a := deltaTwoCoords flat (extDeriv (s n))
    have e₀ : (1 : Fin 2) - (1-i) = i := by fin_cases i <;> decide
    have e := eqLp (a := c n) (b := fun x => a x (1-(1-i))) (fun x hx => (dirBounds (smoothAtDisk (hs n) hx) (1-i)).2) p
    rw [e₀] at e
    exact e.le.trans (selectLp (a := a) i p)
  obtain ⟨D, hD⟩ := toL1 dc hp.le ((iSup_mono db).trans_lt hd)
  obtain ⟨C, hC⟩ := toL1 cc hp.le ((iSup_mono cb).trans_lt hc)
  refine ⟨D+C, fun n => ?_⟩
  have di : IntegrableOn (fun x => |d n x|) disk := (dc n).abs.integrableOn_compact diskComp
  have ci : IntegrableOn (fun x => |c n x|) disk := (cc n).abs.integrableOn_compact diskComp
  have kl : ContinuousOn (fun x => lap (err (s n) i) x) disk :=
    (partCont (fun x hx => partDiff (errDiff (smoothAtDisk (hs n) hx).self_of_nhds i) 0) 0).add
      (partCont (fun x hx => partDiff (errDiff (smoothAtDisk (hs n) hx).self_of_nhds i) 1) 1)
  calc
    _ ≤ ∫ x in disk, |d n x| + |c n x| := by
      apply setIntegral_mono_on (kl.abs.integrableOn_compact diskComp) (di.add ci) diskMeas
      intro x hx
      change |lap (err (s n) i) x| ≤ |d n x| + |c n x|
      have h := smoothAtDisk (hs n) hx
      rw [lapErr h]
      rcases finTwo i with rfl | rfl
      · rw [lapZero h.self_of_nhds]
        exact abs_sub _ _
      · rw [lapOne h.self_of_nhds]
        exact abs_add_le _ _
    _ ≤ D+C := by rw [integral_add di ci]; exact add_le_add (hD n) (hC n)

noncomputable def bump : ContDiffBump (0 : Plane) := ⟨1/2, 3/4, by norm_num, by norm_num⟩
noncomputable def chi (x : Plane) : ℝ := bump x
lemma chiSupport : tsupport chi ⊆ disk := by
  change tsupport (bump : Plane → ℝ) ⊆ _
  rw [bump.tsupport_eq]
  exact Metric.closedBall_subset_closedBall (by norm_num [bump])
lemma chiC1 : ContDiff ℝ 1 chi := bump.contDiff
lemma chiIcc (x : Plane) : chi x ∈ Icc (0 : ℝ) 1 := ⟨bump.nonneg, bump.le_one⟩
lemma chiOne {x : Plane} (hx : ‖x‖ ≤ 1/2) : chi x = 1 := bump.one_of_mem_closedBall (by simpa [bump, Metric.mem_closedBall, dist_zero_right] using hx)
lemma noSupport {f : Plane → ℝ} (hs : tsupport f ⊆ disk) {x : Plane} (hx : x ∉ disk) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)
lemma intSupport {f : Plane → ℝ} (hc : Continuous f) (hs : tsupport f ⊆ disk) : Integrable f :=
  hc.integrable_of_hasCompactSupport (diskComp.of_isClosed_subset (isClosed_tsupport f) hs)
lemma supportMul {a b : Plane → ℝ} : tsupport (fun x => a x * b x) ⊆ tsupport a := by
  apply closure_mono
  intro x hx h
  exact hx (by change a x * b x = 0; change a x = 0 at h; rw [h, zero_mul])
lemma supportPow {a : Plane → ℝ} : tsupport (fun x => a x ^ 2) ⊆ tsupport a := by
  simpa only [pow_two] using (supportMul (a := a) (b := a))
lemma partSupport {f : Plane → ℝ} (i : Fin 2) : tsupport (fun x => partialCoord f i x) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (coordVector i)
lemma partContGlobal {f : Plane → ℝ} (h : ContDiff ℝ 1 f) (i : Fin 2) : Continuous (fun x => partialCoord f i x) :=
  (ContinuousLinearMap.apply ℝ ℝ (coordVector i)).continuous.comp (h.continuous_fderiv one_ne_zero)
lemma partAbsInt {f : Plane → ℝ} (h : ContDiff ℝ 1 f) (hs : tsupport f ⊆ disk) (i : Fin 2) : Integrable (fun x => |partialCoord f i x|) :=
  ((intSupport (partContGlobal h i) ((partSupport i).trans hs)).norm) |>.congr (ae_of_all _ fun _ => Real.norm_eq_abs _)
lemma chiBound : ∃ B : ℝ, ∀ x i, |partialCoord chi i x| ≤ B := by
  have hc (i : Fin 2) : Continuous (fun x => partialCoord chi i x) := partContGlobal chiC1 i
  have hb (i : Fin 2) : HasCompactSupport (fun x => partialCoord chi i x) := bump.hasCompactSupport.fderiv_apply ℝ _
  obtain ⟨a, ha⟩ := (hc 0).bounded_above_of_compact_support (hb 0)
  obtain ⟨b, hb'⟩ := (hc 1).bounded_above_of_compact_support (hb 1)
  refine ⟨max a b, fun x i => ?_⟩
  rcases finTwo i with rfl | rfl
  · simpa [Real.norm_eq_abs] using (ha x).trans (le_max_left a b)
  · simpa [Real.norm_eq_abs] using (hb' x).trans (le_max_right a b)
lemma supportDiffAt {f : Plane → ℝ} {x : Plane} (hx : x ∉ tsupport f) {n : WithTop ℕ∞} : ContDiffAt ℝ n f x := by
  have h : (fun _ : Plane => (0 : ℝ)) =ᶠ[nhds x] f := by
    filter_upwards [isClosed_tsupport f |>.isOpen_compl.mem_nhds hx] with y hy
    exact (image_eq_zero_of_notMem_tsupport hy).symm
  exact contDiffAt_const.congr_of_eventuallyEq h.symm
noncomputable def clip (t : ℝ) := t / (1 + |t|)
lemma hasDerivClip (t : ℝ) : HasDerivAt clip (1 / (1 + |t|)^2) t := by
  have hp (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun u : ℝ => u / (1 + u)) (1 / (1 + s)^2) s := by
    have h := (hasDerivAt_id s).div ((hasDerivAt_id s).const_add 1) (by dsimp; positivity)
    change HasDerivAt (fun u : ℝ => u / (1 + u)) ((1*(1+s)-s*1)/(1+s)^2) s at h
    have e : (1*(1+s)-s*1)/(1+s)^2 = 1 / (1 + s)^2 := by ring
    rwa [e] at h
  have hn (s : ℝ) (hs : s ≤ 0) : HasDerivAt (fun u : ℝ => u / (1 - u)) (1 / (1 - s)^2) s := by
    have h := (hasDerivAt_id s).div ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)) (by dsimp; linarith)
    change HasDerivAt (fun u : ℝ => u / (1 - u)) ((1*(1-s)-s*(0-1))/(1-s)^2) s at h
    have e : (1*(1-s)-s*(0-1))/(1-s)^2 = 1 / (1 - s)^2 := by ring
    rwa [e] at h
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [abs_of_neg ht, ← sub_eq_add_neg]
    apply (hn t ht.le).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    simp [clip, abs_of_neg hs, sub_eq_add_neg]
  · have hl : HasDerivWithinAt clip (1 : ℝ) (Iic 0) 0 := by
      have h := (hn 0 le_rfl).hasDerivWithinAt (s := Iic 0)
      norm_num at h
      apply h.congr
      · intro y hy
        simp [clip, abs_of_nonpos (show y ≤ 0 from hy), sub_eq_add_neg]
      · simp [clip]
    have hr : HasDerivWithinAt clip (1 : ℝ) (Ici 0) 0 := by
      have h := (hp 0 le_rfl).hasDerivWithinAt (s := Ici 0)
      norm_num at h
      apply h.congr
      · intro y hy
        simp [clip, abs_of_nonneg (show 0 ≤ y from hy)]
      · simp [clip]
    simpa using (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [abs_of_pos ht]
    apply (hp t ht.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [clip, abs_of_pos hs]
lemma clipC1 : ContDiff ℝ 1 clip := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivClip t).differentiableAt, ?_⟩
  have hh : deriv clip = fun t => 1 / (1 + |t|)^2 := funext (fun t => (hasDerivClip t).deriv)
  rw [hh]
  exact continuous_const.div ((continuous_const.add continuous_id.abs).pow 2) (fun t => by positivity)
lemma clip_le (t : ℝ) : |clip t| ≤ |t| := by
  rw [clip, abs_div, abs_of_nonneg (by positivity : 0 ≤ 1+|t|)]
  exact div_le_self (abs_nonneg _) (by linarith [abs_nonneg t])
lemma clip_le_one (t : ℝ) : |clip t| ≤ 1 := by
  rw [clip, abs_div, abs_of_nonneg (by positivity : 0 ≤ 1+|t|)]
  apply (div_le_one (by positivity)).mpr
  linarith
lemma clip_rec {t : ℝ} (ht : clip t ^ 2 < 1/81) : |t| < 1/8 := by
  by_contra! h
  have h' : 1/9 ≤ |clip t| := by
    rw [clip, abs_div, abs_of_nonneg (by positivity : 0 ≤ 1+|t|)]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)/9) h' 2
  rw [sq_abs] at h2
  linarith
noncomputable def clipped (χ f : Plane → ℝ) (x : Plane) := χ x * clip (f x)
noncomputable def multiplier (χ f : Plane → ℝ) (x : Plane) := χ x ^ 2 * clip (f x)
lemma energyPoint (χ f : Plane → ℝ) {x : Plane} (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x) (i : Fin 2) :
    (partialCoord (clipped χ f) i x)^2 ≤ partialCoord (multiplier χ f) i x * partialCoord f i x + (partialCoord χ i x * f x)^2 := by
  have hD := (hasDerivClip (f x)).comp_hasFDerivAt x hf.hasFDerivAt
  have hC := (hχ.hasFDerivAt.mul hD).fderiv
  have hM := ((hχ.hasFDerivAt.pow 2).mul hD).fderiv
  change fderiv ℝ (clipped χ f) x = _ at hC
  change fderiv ℝ (multiplier χ f) x = _ at hM
  simp only [partialCoord, hC, hM, add_apply, smul_apply, smul_eq_mul, Function.comp_apply, nsmul_eq_mul, Nat.cast_ofNat]
  let d := 1 + |f x|
  let a := χ x * (fderiv ℝ f x) (coordVector i) / d + (fderiv ℝ χ x) (coordVector i) * f x
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hlarge : 1 ≤ d^2 := by dsimp [d]; nlinarith [abs_nonneg (f x), sq_nonneg |f x|]
  calc
    _ = a^2 / d^2 := by dsimp [a, d, clip]; field_simp
    _ ≤ a^2 := div_le_self (sq_nonneg _) hlarge
    _ = _ := by simp only [a, d, clip, show (2 : ℕ) - 1 = 1 by decide, pow_one]; field_simp; ring
lemma iOn {f : Plane → ℝ} (h : ContinuousOn f disk) : IntegrableOn f disk := h.integrableOn_compact diskComp
lemma clipEnergy {f v m χ : Plane → ℝ}
    (hf : ∀ x ∈ disk, ContDiffAt ℝ 2 f x)
    (hv : ContDiff ℝ 1 v) (hm : ContDiff ℝ 1 m) (hχ : ContDiff ℝ 1 χ)
    (sv : tsupport v ⊆ disk) (sm : tsupport m ⊆ disk)
    {B : ℝ} (hB : ∀ x i, |partialCoord χ i x| ≤ B) (hM : ∀ x, |m x| ≤ 1)
    (hpoint : ∀ x ∈ disk, ∀ i, (partialCoord v i x)^2 ≤ partialCoord m i x * partialCoord f i x + (partialCoord χ i x * f x)^2) (i : Fin 2) :
    (∫ x, (partialCoord v i x)^2) ≤ (∫ x in disk, |lap f x|) + (2 * B^2) * (∫ x in disk, f x^2) := by
  have f0 : ContinuousOn f disk := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have f1 (j : Fin 2) := partCont (fun x hx => (hf x hx).of_le (by norm_num)) j
  have f2 (j : Fin 2) := partCont (fun x hx => partDiff (hf x hx) j) j
  have cv := (partContGlobal hv i).continuousOn (s := disk)
  have cm (j : Fin 2) := (partContGlobal hm j).continuousOn (s := disk)
  have cχ (j : Fin 2) := (partContGlobal hχ j).continuousOn (s := disk)
  let A (j : Fin 2) (x : Plane) := partialCoord m j x * partialCoord f j x
  let C (j : Fin 2) (x : Plane) := m x * partialCoord (fun y => partialCoord f j y) j x
  let R (j : Fin 2) (x : Plane) := (partialCoord χ j x * f x)^2
  have ai (j : Fin 2) : IntegrableOn (A j) disk := iOn ((cm j).mul (f1 j))
  have ci (j : Fin 2) : IntegrableOn (C j) disk := iOn (hm.continuous.continuousOn.mul (f2 j))
  have ri (j : Fin 2) : IntegrableOn (R j) disk := iOn (((cχ j).mul f0).pow 2)
  have vi : IntegrableOn (fun x => (partialCoord v i x)^2) disk := iOn (cv.pow 2)
  have azi (j : Fin 2) (x) (hx : x ∉ disk) : A j x = 0 := by simp [A, noSupport ((partSupport j).trans sm) hx]
  have czi (j : Fin 2) (x) (hx : x ∉ disk) : C j x = 0 := by simp [C, noSupport sm hx]
  have e (j : Fin 2) : (∫ x in disk, A j x) = -(∫ x in disk, C j x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (azi j), setIntegral_eq_integral_of_forall_compl_eq_zero (czi j)]
    have hmf : Integrable (fun x => m x * partialCoord f j x) :=
      (iOn (hm.continuous.continuousOn.mul (f1 j))).integrable_of_forall_notMem_eq_zero (fun x hx => by simp [noSupport sm hx])
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := coordVector j)
      ((ai j).integrable_of_forall_notMem_eq_zero (azi j)) ((ci j).integrable_of_forall_notMem_eq_zero (czi j)) hmf
      (fun x _ => hm.differentiable one_ne_zero x) (fun x hx => (partDiff (hf x (sm hx)) j).differentiableAt one_ne_zero)
    change (∫ x, C j x) = -(∫ x, A j x) at h
    linarith only [h]
  have en (j : Fin 2) : 0 ≤ (∫ x in disk, A j x) + (∫ x in disk, R j x) := by
    rw [← integral_add (ai j) (ri j)]
    exact setIntegral_nonneg diskMeas (fun x hx => (sq_nonneg _).trans (hpoint x hx j))
  have vi' : (∫ x, (partialCoord v i x)^2) ≤ (∫ x in disk, A i x) + (∫ x in disk, R i x) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := disk)
      (show ∀ x ∉ disk, (partialCoord v i x)^2 = 0 from fun x hx => by simp [noSupport ((partSupport i).trans sv) hx]), ← integral_add (ai i) (ri i)]
    exact setIntegral_mono_on vi ((ai i).add (ri i)) diskMeas (fun x hx => hpoint x hx i)
  have ds : (∫ x in disk, A 0 x) + (∫ x in disk, A 1 x) = -(∫ x in disk, m x * lap f x) := by
    rw [e 0, e 1, ← neg_add, ← integral_add (ci 0) (ci 1)]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by simp only [lap, C, mul_add])
  have db : -(∫ x in disk, m x * lap f x) ≤ (∫ x in disk, |lap f x|) := by
    rw [← integral_neg]
    apply setIntegral_mono_on (iOn (hm.continuous.continuousOn.mul ((f2 0).add (f2 1)))).neg (iOn ((f2 0).add (f2 1)).abs) diskMeas
    intro x _
    change -(m x * lap f x) ≤ |lap f x|
    calc
      -(m x * lap f x) ≤ |m x * lap f x| := neg_le_abs _
      _ = |m x| * |lap f x| := abs_mul ..
      _ ≤ _ := by nlinarith [hM x, abs_nonneg (lap f x)]
  have rb (j : Fin 2) : (∫ x in disk, R j x) ≤ B^2 * (∫ x in disk, f x^2) := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (ri j) ((iOn (f0.pow 2)).const_mul _) diskMeas
    intro x _
    unfold R
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [hB x j, abs_nonneg (partialCoord χ j x), sq_abs (partialCoord χ j x)]
  rcases finTwo i with rfl | rfl <;> linarith [en 0, en 1, rb 0, rb 1]
lemma appended {v : Plane → ℝ} (hv : ContDiff ℝ 1 v) (sv : tsupport v ⊆ disk) (i : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    (∫ x, |partialCoord (fun x => v x^2) i x|) ≤ ε * (∫ x, (partialCoord v i x)^2) + ε⁻¹ * (∫ x, v x^2) := by
  have hp := partContGlobal hv i
  have ip : Integrable (fun x => (partialCoord v i x)^2) := intSupport (hp.pow 2) (supportPow.trans ((partSupport i).trans sv))
  have iv : Integrable (fun x => v x ^ 2) := intSupport (hv.continuous.pow 2) (supportPow.trans sv)
  have hd (x : Plane) : partialCoord (fun x => v x^2) i x = 2 * v x * partialCoord v i x := by
    unfold partialCoord
    rw [((hv.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv]
    norm_num [smul_apply, smul_eq_mul]
  have il := partAbsInt (hv.pow 2) (supportPow.trans sv) i
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ip.const_mul _) (iv.const_mul _)]
  refine integral_mono il ((ip.const_mul _).add (iv.const_mul _)) (fun x => ?_)
  change |partialCoord (fun x => v x^2) i x| ≤ ε * (partialCoord v i x)^2 + ε⁻¹ * (v x)^2
  rw [hd, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h : 0 ≤ (ε * |partialCoord v i x| - |v x|)^2 := sq_nonneg _
  rw [← sq_abs (partialCoord v i x), ← sq_abs (v x)]
  apply (mul_le_mul_iff_of_pos_left hε).mp
  have e : ε * (ε * |partialCoord v i x|^2 + ε⁻¹ * |v x|^2) = ε^2 * |partialCoord v i x|^2 + |v x|^2 := by field_simp
  rw [e]
  nlinarith
lemma integLim {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : Tendsto b atTop (nhds 0))
    {K : ℝ} (hk : ∀ᶠ n in atTop, ∀ ε > 0, a n ≤ ε * K + ε⁻¹ * b n) : Tendsto a atTop (nhds 0) := by
  refine tendsto_order.2 ⟨fun q hq => Eventually.of_forall (fun n => hq.trans_le (ha n)), fun q hq => ?_⟩
  let ε := q / (2 * (|K| + 1))
  have he : 0 < ε := by dsimp [ε]; positivity
  have hu : ε * K < q / 2 := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (|K|+1))]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self K) hq.le]
  filter_upwards [hk, hb.eventually (gt_mem_nhds (show 0 < q * ε / 2 by positivity))] with n hn hbn
  have hbb : ε⁻¹ * b n < q / 2 := by
    rw [← div_eq_inv_mul, div_lt_iff₀ he]
    linarith
  linarith [hn ε he]
lemma clippedSupport (f : Plane → ℝ) : tsupport (clipped chi f) ⊆ disk := supportMul.trans chiSupport
lemma clippedC1 {f : Plane → ℝ} (hf : ∀ x ∈ disk, ContDiffAt ℝ 2 f x) : ContDiff ℝ 1 (clipped chi f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ disk
  · exact chiC1.contDiffAt.mul (clipC1.contDiffAt.comp x ((hf x hx).of_le (by norm_num)))
  · exact supportDiffAt (mt (@clippedSupport f x) hx)
lemma clippedNorm {f : Plane → ℝ} (hf : ∀ x ∈ disk, ContDiffAt ℝ 2 f x) :
    (∫ x, (clipped chi f x)^2) ≤ ∫ x in disk, f x^2 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := disk) (show ∀ x ∉ disk, (clipped chi f x)^2 = 0 from fun x hx => by simp [noSupport (clippedSupport f) hx])]
  apply setIntegral_mono_on (iOn ((clippedC1 hf).continuous.pow 2).continuousOn) (iOn ((show ContinuousOn f disk from fun x hx => (hf x hx).continuousAt.continuousWithinAt).pow 2)) diskMeas
  intro x _
  change clipped chi f x ^ 2 ≤ f x ^ 2
  have h := chiIcc x
  have h' : |clipped chi f x| ≤ |f x| := by
    rw [clipped, abs_mul, abs_of_nonneg h.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans (clip_le _)
  nlinarith [sq_abs (clipped chi f x), sq_abs (f x), abs_nonneg (clipped chi f x)]
lemma truncatedSmall {f : ℕ → Plane → ℝ} (hf : ∀ n x, x ∈ disk → ContDiffAt ℝ 2 (f n) x)
    (hl : Tendsto (fun n => ∫ x in disk, f n x ^ 2) atTop (nhds 0))
    (hb : ∃ C : ℝ, ∀ n, (∫ x in disk, |lap (f n) x|) ≤ C) (i : Fin 2) :
    Tendsto (fun n => ∫ x, |partialCoord (fun y => (clipped chi (f n) y)^2) i x|) atTop (nhds 0) := by
  obtain ⟨B,hB⟩ := chiBound
  obtain ⟨C,hC⟩ := hb
  let v : ℕ → Plane → ℝ := fun n => clipped chi (f n)
  have vv (n) : ContDiff ℝ 1 (v n) := clippedC1 (hf n)
  have hs (n) : tsupport (v n) ⊆ disk := clippedSupport (f n)
  have hlim : Tendsto (fun n => ∫ x, v n x ^ 2) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => clippedNorm (hf n))
  refine integLim (fun n => integral_nonneg fun x => abs_nonneg _) hlim (K := C + 2*B^2) ?_
  filter_upwards [hl.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn ε hε
  have sm : tsupport (multiplier chi (f n)) ⊆ disk := supportMul.trans (supportPow.trans chiSupport)
  have hm : ContDiff ℝ 1 (multiplier chi (f n)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ disk
    · exact (chiC1.contDiffAt.pow 2).mul (clipC1.contDiffAt.comp x ((hf n x hx).of_le (by norm_num)))
    · exact supportDiffAt (mt (@sm x) hx)
  have hM (x) : |multiplier chi (f n) x| ≤ 1 := by
    rw [multiplier, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h := chiIcc x
    exact (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [h.1, h.2])).trans (clip_le_one _)
  have hE := clipEnergy (hf n) (vv n) hm chiC1 (hs n) sm hB hM
    (fun x hx j => energyPoint chi (f n) (chiC1.differentiable one_ne_zero x) ((hf n x hx).differentiableAt (by norm_num)) j) i
  have hn' : (∫ x, (partialCoord (v n) i x)^2) ≤ C+2*B^2 := by
    have hpp := mul_le_mul_of_nonneg_left hn.le (show 0 ≤ 2*B^2 by positivity)
    linarith [hC n]
  exact (appended (vv n) (hs n) i hε).trans (add_le_add (mul_le_mul_of_nonneg_left hn' hε.le) le_rfl)

open Complex
lemma exp_constant {f : ℝ → ℂ} (hf : Continuous f) (he : ∀ t, Complex.exp (f t) = 1) : f (2 * Real.pi) = f 0 := by
  classical
  let c : ℂ := 2 * Real.pi * I
  let v : ℝ → ℂ := fun t => f t / c
  have vc : Continuous v := hf.div_const c
  have hv : ∀ t, ∃ k : ℤ, (k : ℂ) = v t := by
    intro t
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (he t)
    use k
    dsimp [v]
    rw [hk]
    exact (mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero).symm
  choose w hw using hv
  have wc : Continuous w := Complex.isClosedEmbedding_intCast.isEmbedding.continuous_iff.mpr (by simpa only [Function.comp_def, hw] using vc)
  have hconst : w (2 * Real.pi) = w 0 := (isPreconnected_range wc).subsingleton (mem_range_self _) (mem_range_self _)
  have hvc : v (2 * Real.pi) = v 0 := by rw [← hw, ← hw, hconst]
  exact (div_left_inj' Complex.two_pi_I_ne_zero).mp hvc
lemma squareObstruction (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/3)
    (hf : ContinuousOn f (Metric.ball 0 1)) (hn : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hc : ∀ z : ℂ, max |z.re| |z.im| = r → ‖f z - z‖ < r) : False := by
  have : ContractibleSpace ↑(Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hs : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
    show SimplyConnectedSpace ↑(Metric.ball (0 : ℂ) 1) from inferInstance
  obtain ⟨F, hF, hFe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs Metric.isOpen_ball hf (by rintro ⟨z, hz, hz'⟩; exact hn z hz hz')
  let w : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * I)
  have wc : Continuous w := by fun_prop
  have wn (t : ℝ) : ‖w t‖ = 1 := by simp [w, Complex.norm_exp]
  let d : ℝ → ℝ := fun t => max |(w t).re| |(w t).im|
  have dc : Continuous d := by fun_prop
  have dlo (t : ℝ) : 1/2 ≤ d t := by
    have hh : ‖w t‖ ≤ |(w t).re| + |(w t).im| := Complex.norm_le_abs_re_add_abs_im _
    rw [wn] at hh
    have h₁ : |(w t).re| ≤ d t := le_max_left _ _
    have h₂ : |(w t).im| ≤ d t := le_max_right _ _
    linarith
  have dhi (t : ℝ) : d t ≤ 1 := max_le (wn t ▸ Complex.abs_re_le_norm _) (wn t ▸ Complex.abs_im_le_norm _)
  let b : ℝ → ℝ := fun t => r / d t
  have bp (t : ℝ) : 0 < b t := div_pos hr (by linarith [dlo t])
  have bc : Continuous b := continuous_const.div dc (fun t => by linarith [dlo t])
  have b₁ (t : ℝ) : r ≤ b t := (le_div_iff₀ (by linarith [dlo t])).mpr (by nlinarith [dhi t])
  have b₂ (t : ℝ) : b t < 1 := (div_lt_one (by linarith [dlo t])).mpr (by linarith [dlo t])
  let z : ℝ → ℂ := fun t => (b t : ℂ) * w t
  have zc : Continuous z := (Complex.continuous_ofReal.comp bc).mul wc
  have zn (t : ℝ) : ‖z t‖ = b t := by simp [z, wn, abs_of_pos (bp t)]
  have zs (t : ℝ) : max |(z t).re| |(z t).im| = r := by
    simp only [z, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, abs_mul, abs_of_pos (bp t)]
    rw [← mul_max_of_nonneg _ _ (bp t).le]
    change b t * d t = r
    exact div_mul_cancel₀ _ (by linarith [dlo t])
  have zb (t : ℝ) : z t ∈ Metric.ball 0 1 := by simpa [Metric.mem_ball, dist_zero_right, zn] using b₂ t
  have zz (t : ℝ) : z t ≠ 0 := norm_pos_iff.mp (by rw [zn]; exact bp t)
  let g : ℝ → ℂ := fun t => f (z t) / z t
  have gc : Continuous g := (hf.comp_continuous zc zb).div zc zz
  have gs (t : ℝ) : g t ∈ slitPlane := by
    have ht : ‖(f (z t) - z t) / z t‖ < 1 := by
      rw [norm_div, zn]
      exact (div_lt_one (bp t)).mpr ((hc (z t) (zs t)).trans_le (b₁ t))
    convert Complex.mem_slitPlane_of_norm_lt_one ht using 1
    dsimp [g]
    field_simp [zz t]
    ring
  let A : ℝ → ℂ := fun t => F (z t) - Complex.log (g t) - (Real.log (b t) : ℂ) - (t : ℂ) * I
  have Ac : Continuous A := ((hF.comp_continuous zc zb).sub (gc.clog gs)).sub
    (Complex.continuous_ofReal.comp (bc.log (fun t => (bp t).ne'))) |>.sub (Complex.continuous_ofReal.mul continuous_const)
  have Ae (t : ℝ) : Complex.exp (A t) = 1 := by
    have hg : g t ≠ 0 := div_ne_zero (hn _ (zb t)) (zz t)
    simp only [A, Complex.exp_sub, Complex.exp_log hg, ← Complex.ofReal_exp, Real.exp_log (bp t)]
    have e := hFe (zb t)
    change Complex.exp (F (z t)) = _ at e
    rw [e]
    dsimp [g]
    have hrt : (b t : ℂ) ≠ 0 := by exact_mod_cast (bp t).ne'
    field_simp [zz t, hn _ (zb t), hrt, Complex.exp_ne_zero]
    simp [z, w]
  have hh := exp_constant Ac Ae
  have hw0 : w (2 * Real.pi) = w 0 := by simp [w, Complex.exp_two_pi_mul_I]
  have hb0 : b (2 * Real.pi) = b 0 := by simp only [b, d, hw0]
  have hz0 : z (2 * Real.pi) = z 0 := by simp only [z, hb0, hw0]
  have hg0 : g (2 * Real.pi) = g 0 := by simp only [g, hz0]
  dsimp [A] at hh
  rw [hz0, hg0, hb0] at hh
  have hzero : (↑(2 * Real.pi) : ℂ) * I = 0 := by linear_combination -hh
  exact Complex.two_pi_I_ne_zero (by push_cast at hzero; exact hzero)
noncomputable def planeEquiv : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr
noncomputable def pairPlaneCL : (ℝ × ℝ) ≃L[ℝ] Plane := Complex.equivRealProdCLM.symm.trans planeEquiv.toContinuousLinearEquiv
lemma pairPlaneMP : MeasurePreserving pairPlaneCL (volume : Measure (ℝ × ℝ)) volume := by
  exact planeEquiv.measurePreserving.comp (Complex.volume_preserving_equiv_real_prod.symm (e := Complex.measurableEquivRealProd))
@[simp] lemma pairPlaneNorm (q : ℝ × ℝ) : ‖pairPlaneCL q‖ = ‖(⟨q.1, q.2⟩ : ℂ)‖ := planeEquiv.norm_map _
@[simp] lemma pairPlaneX : pairPlaneCL (1,0) = coordVector 0 := by
  apply planeEquiv.symm.injective
  change planeEquiv.symm (planeEquiv (Complex.equivRealProdCLM.symm (1,0))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  have e : Complex.equivRealProdCLM.symm (1,0) = 1 := by apply Complex.ext <;> rfl
  simp [e, planeEquiv, coordVector]
@[simp] lemma pairPlaneY : pairPlaneCL (0,1) = coordVector 1 := by
  apply planeEquiv.symm.injective
  change planeEquiv.symm (planeEquiv (Complex.equivRealProdCLM.symm (0,1))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  have e : Complex.equivRealProdCLM.symm (0,1) = I := by apply Complex.ext <;> rfl
  simp [e, planeEquiv, coordVector]
lemma lineBound {f : ℝ → ℝ} {a t : ℝ} (h : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (ha : f a = 0) (hat : a ≤ t) : f t ≤ ∫ x, |deriv f x| := by
  have hd := h.continuous_deriv le_rfl
  have hi : Integrable (fun x => |deriv f x|) := hd.abs.integrable_of_hasCompactSupport hs.deriv.abs
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (h.differentiable one_ne_zero x).hasDerivAt) (hd.intervalIntegrable a t)
  rw [ha, sub_zero] at e
  rw [← e, intervalIntegral.integral_of_le hat]
  exact (integral_mono (hd.integrableOn_uIoc.mono_set Ioc_subset_uIoc) hi.integrableOn (fun x => le_abs_self _)).trans
    (setIntegral_le_integral hi (ae_of_all _ (fun x => abs_nonneg _)))
noncomputable def lineX (u : Plane → ℝ) (y : ℝ) : ℝ := ∫ t, |partialCoord u 0 (pairPlaneCL (t,y))|
noncomputable def lineY (u : Plane → ℝ) (x : ℝ) : ℝ := ∫ t, |partialCoord u 1 (pairPlaneCL (x,t))|
lemma traceLines {u : Plane → ℝ} (hc : ContDiff ℝ 1 u) (hs : tsupport u ⊆ disk) :
    (∀ x y : ℝ, -1 ≤ x → u (pairPlaneCL (x,y)) ≤ lineX u y) ∧
    (∀ x y : ℝ, -1 ≤ y → u (pairPlaneCL (x,y)) ≤ lineY u x) := by
  have hX (t y : ℝ) : HasDerivAt (fun v : ℝ => pairPlaneCL (v,y)) (coordVector 0) t := by
    have e := pairPlaneCL.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    simpa [Function.comp_def] using e
  have hY (x t : ℝ) : HasDerivAt (fun v : ℝ => pairPlaneCL (x,v)) (coordVector 1) t := by
    have e := pairPlaneCL.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    simpa [Function.comp_def] using e
  have h₁ (t y : ℝ) : |t| ≤ ‖pairPlaneCL (t,y)‖ := by rw [pairPlaneNorm]; exact abs_re_le_norm ⟨t,y⟩
  have h₂ (x t : ℝ) : |t| ≤ ‖pairPlaneCL (x,t)‖ := by rw [pairPlaneNorm]; exact abs_im_le_norm ⟨x,t⟩
  constructor
  · intro x y hx
    have hzero (t : ℝ) (ht : t ∉ Icc (-1 : ℝ) 1) : u (pairPlaneCL (t,y)) = 0 := by
      apply noSupport hs
      rw [disk, Metric.mem_closedBall, dist_zero_right]
      exact fun h => ht (abs_le.mp ((h₁ t y).trans h))
    have hcompact : HasCompactSupport (fun t => u (pairPlaneCL (t,y))) := by
      apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      intro t ht
      by_contra hn
      exact ht (hzero _ hn)
    have h := lineBound (t := x) (a := -2) (hc.comp (by fun_prop)) hcompact (hzero _ (by norm_num)) (by linarith)
    have e (t : ℝ) : deriv (fun v => u (pairPlaneCL (v,y))) t = partialCoord u 0 (pairPlaneCL (t,y)) :=
      ((hc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hX t y)).deriv
    simpa only [Function.comp_def, e, lineX] using h
  · intro x y hy
    have hzero (t : ℝ) (ht : t ∉ Icc (-1 : ℝ) 1) : u (pairPlaneCL (x,t)) = 0 := by
      apply noSupport hs
      rw [disk, Metric.mem_closedBall, dist_zero_right]
      exact fun h => ht (abs_le.mp ((h₂ x t).trans h))
    have hcompact : HasCompactSupport (fun t => u (pairPlaneCL (x,t))) := by
      apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      intro t ht
      by_contra hn
      exact ht (hzero _ hn)
    have h := lineBound (t := y) (a := -2) (hc.comp (by fun_prop)) hcompact (hzero _ (by norm_num)) (by linarith)
    have e (t : ℝ) : deriv (fun v => u (pairPlaneCL (x,v))) t = partialCoord u 1 (pairPlaneCL (x,t)) :=
      ((hc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hY x t)).deriv
    simpa only [Function.comp_def, e, lineY] using h
lemma negInt (a : ℝ → ℝ) (ha : Integrable a) : (∫ r, a (-r)) = ∫ r, a r := by
  have mp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have ha' : AEStronglyMeasurable a (Measure.map (fun r : ℝ => -r) volume) := by rw [mp.map_eq]; exact ha.aestronglyMeasurable
  have hh := integral_map mp.measurable.aemeasurable ha'
  rw [mp.map_eq] at hh
  exact hh.symm
lemma traceSum (a b : ℝ → ℝ) (ha : Integrable a) (hb : Integrable b) :
    (∫ r, a r + b r + (a (-r) + b (-r))) = 2 * ((∫ r, a r) + ∫ r, b r) := by
  let X : ℝ → ℝ := fun r => a (-r)
  let Y : ℝ → ℝ := fun r => b (-r)
  have hx : Integrable X := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable ha
  have hy : Integrable Y := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hb
  change (∫ r, (a r + b r) + (X r + Y r)) = _
  have E₀ : (∫ r, (a r + b r) + (X r + Y r)) = (∫ r, a r + b r) + ∫ r, X r + Y r := integral_add (ha.add hb) (hx.add hy)
  rw [E₀, integral_add ha hb, integral_add hx hy]
  have ex : (∫ r, X r) = ∫ r, a r := negInt a ha
  have ey : (∫ r, Y r) = ∫ r, b r := negInt b hb
  rw [ex, ey]
  ring
lemma squareTrace {u : Plane → ℝ} (hc : ContDiff ℝ 1 u) (hs : tsupport u ⊆ disk)
    {ε : ℝ} (he : 2 * ((∫ z, |partialCoord u 0 z|) + (∫ z, |partialCoord u 1 z|)) < ε / 12) :
    ∃ r ∈ Icc (1/4 : ℝ) (1/3), ∀ z : ℂ, max |z.re| |z.im| = r → u (planeEquiv z) < ε := by
  let e := pairPlaneCL.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := pairPlaneMP
  have D' (i : Fin 2) : Integrable (fun q : ℝ × ℝ => |partialCoord u i (pairPlaneCL q)|) :=
    pairPlaneMP.integrable_comp_of_integrable (partAbsInt hc hs i)
  have eq (i : Fin 2) : (∫ q : ℝ × ℝ, |partialCoord u i (pairPlaneCL q)|) = ∫ z, |partialCoord u i z| :=
    hmp.integral_comp e.measurableEmbedding (fun z : Plane => |partialCoord u i z|)
  have hx : Integrable (lineX u) := (D' 0).integral_prod_right
  have hy : Integrable (lineY u) := (D' 1).integral_prod_left
  have ex : (∫ r, lineX u r) = ∫ z, |partialCoord u 0 z| := (integral_prod_symm _ (D' 0)).symm.trans (eq 0)
  have ey : (∫ r, lineY u r) = ∫ z, |partialCoord u 1 z| := (integral_prod _ (D' 1)).symm.trans (eq 1)
  let X : ℝ → ℝ := fun r => lineX u (-r)
  let Y : ℝ → ℝ := fun r => lineY u (-r)
  let S := (lineX u + lineY u) + (X + Y)
  have hx' : Integrable X := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hx
  have hy' : Integrable Y := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hy
  have hi : Integrable S := (hx.add hy).add (hx'.add hy')
  have xnn (r) : 0 ≤ lineX u r := integral_nonneg (fun t => abs_nonneg _)
  have ynn (r) : 0 ≤ lineY u r := integral_nonneg (fun t => abs_nonneg _)
  have es : (∫ r, S r) = 2 * ((∫ z, |partialCoord u 0 z|) + (∫ z, |partialCoord u 1 z|)) := by
    rw [← ex, ← ey]
    exact traceSum _ _ hx hy
  obtain ⟨r, hr, hS⟩ : ∃ r ∈ Icc (1/4 : ℝ) (1/3), S r < ε := by
    by_contra! nh
    have H := setIntegral_mono_on (integrableOn_const (C := ε) (by simp)) hi.integrableOn measurableSet_Icc nh
    rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)] at H
    have hsec := setIntegral_le_integral hi (ae_of_all _ fun t => by
      change 0 ≤ lineX u t + lineY u t + (lineX u (-t) + lineY u (-t))
      linarith [xnn t, ynn t, xnn (-t), ynn (-t)]) (s := Icc (1/4 : ℝ) (1/3))
    rw [es] at hsec
    change (1/3 - 1/4) * ε ≤ (∫ x in Icc (1/4 : ℝ) (1/3), S x) at H
    linarith
  refine ⟨r, hr, fun z hz => ?_⟩
  have zEq : planeEquiv z = pairPlaneCL (z.re,z.im) := by
    change planeEquiv z = planeEquiv (Complex.equivRealProdCLM.symm (z.re,z.im))
    exact congrArg planeEquiv (Complex.ext rfl rfl)
  rw [zEq]
  have hrx : |z.re| ≤ r := hz ▸ le_max_left _ _
  have hry : |z.im| ≤ r := hz ▸ le_max_right _ _
  have ex' : -1 ≤ z.re := by linarith [(abs_le.mp hrx).1, hr.2]
  have ey' : -1 ≤ z.im := by linarith [(abs_le.mp hry).1, hr.2]
  change lineX u r + lineY u r + (lineX u (-r) + lineY u (-r)) < ε at hS
  rcases max_cases |z.re| |z.im| with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at hz
    apply ((traceLines hc hs).2 z.re z.im ey').trans_lt
    rcases le_total 0 z.re with hzpos | hzneg
    · rw [abs_of_nonneg hzpos] at hz
      rw [hz]
      linarith [xnn r, xnn (-r), ynn (-r)]
    · rw [abs_of_nonpos hzneg] at hz
      have hz' : z.re = -r := by linarith
      rw [hz']
      linarith [xnn r, xnn (-r), ynn r]
  · rw [h] at hz
    apply ((traceLines hc hs).1 z.re z.im ex').trans_lt
    rcases le_total 0 z.im with hzpos | hzneg
    · rw [abs_of_nonneg hzpos] at hz
      rw [hz]
      linarith [ynn r, xnn (-r), ynn (-r)]
    · rw [abs_of_nonpos hzneg] at hz
      have hz' : z.im = -r := by linarith
      rw [hz']
      linarith [xnn r, ynn (-r), ynn r]
lemma complexCoords (z : ℂ) : pick 0 (planeEquiv z) = z.re ∧ pick 1 (planeEquiv z) = z.im := by
  simp [pick, planeEquiv]
end Mo347959

open Mo347959
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_347959.main := by
  intro h
  obtain ⟨s, hs, hlim, hne, p, hp, hc, hd⟩ := h flat flatSmooth (fun x _ => flatPos x) radial radialSmooth
  let v (n : ℕ) (i : Fin 2) := clipped chi (err (s n) i)
  let u (n : ℕ) (x : Plane) := v n 0 x ^ 2 + v n 1 x ^ 2
  have h2 (n : ℕ) (i : Fin 2) (x : Plane) (hx : x ∈ disk) : ContDiffAt ℝ 2 (err (s n) i) x := errDiff (smoothAtDisk (hs n) hx).self_of_nhds i
  have vs (n i) : tsupport (v n i) ⊆ disk := clippedSupport _
  have vc (n i) : ContDiff ℝ 1 (v n i) := clippedC1 (h2 n i)
  have us (n) : tsupport (u n) ⊆ disk := by
    apply (tsupport_add (f := fun x => v n 0 x ^ 2) (g := fun x => v n 1 x ^ 2)).trans
    exact union_subset (supportPow.trans (vs n 0)) (supportPow.trans (vs n 1))
  have uc (n) : ContDiff ℝ 1 (u n) := ((vc n 0).pow 2).add ((vc n 1).pow 2)
  have vlim (i j : Fin 2) : Tendsto (fun n => ∫ x, |partialCoord (fun y => v n i y ^ 2) j x|) atTop (nhds 0) :=
    truncatedSmall (fun n => h2 n i) (l2Errors hs hlim i) (lapBounds hs hp hc hd i) j
  have ulim (j : Fin 2) : Tendsto (fun n => ∫ x, |partialCoord (u n) j x|) atTop (nhds 0) := by
    have hh := (vlim 0 j).add (vlim 1 j)
    rw [add_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun n => integral_nonneg fun x => abs_nonneg _) (fun n => ?_)
    have h0 := partAbsInt ((vc n 0).pow 2) (supportPow.trans (vs n 0)) j
    have h1 := partAbsInt ((vc n 1).pow 2) (supportPow.trans (vs n 1)) j
    rw [← integral_add h0 h1]
    apply integral_mono (partAbsInt (uc n) (us n) j) (h0.add h1)
    intro x
    change |partialCoord (u n) j x| ≤ |partialCoord (fun y => v n 0 y ^ 2) j x| + |partialCoord (fun y => v n 1 y ^ 2) j x|
    rw [show partialCoord (u n) j x = partialCoord (fun y => v n 0 y ^ 2) j x + partialCoord (fun y => v n 1 y ^ 2) j x from
      partAdd (((vc n 0).pow 2).differentiable one_ne_zero x) (((vc n 1).pow 2).differentiable one_ne_zero x) j]
    exact abs_add_le _ _
  have hsmall : ∀ᶠ n in atTop, 2 * ((∫ x, |partialCoord (u n) 0 x|) + (∫ x, |partialCoord (u n) 1 x|)) < (1/81 : ℝ) / 12 := by
    have ht := (tendsto_const_nhds (x := (2:ℝ))).mul ((ulim 0).add (ulim 1))
    rw [add_zero, mul_zero] at ht
    exact ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨n, hn⟩ := hsmall.exists
  obtain ⟨r, hr, htrace⟩ := squareTrace (uc n) (us n) hn
  let f : ℂ → ℂ := fun z => ⟨coeff (s n) 0 (planeEquiv z), coeff (s n) 1 (planeEquiv z)⟩
  have hdisk {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : planeEquiv z ∈ disk := by
    rw [disk, Metric.mem_closedBall, dist_zero_right, planeEquiv.norm_map]
    exact (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < 1).le
  have hcoeff (i : Fin 2) : ContinuousOn (coeff (s n) i) disk := fun x hx =>
    (coeffDiff (smoothAtDisk (hs n) hx).self_of_nhds i).continuousAt.continuousWithinAt
  have fc : ContinuousOn f (Metric.ball 0 1) :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (((hcoeff 0).comp planeEquiv.continuous.continuousOn (fun z hz => hdisk hz)).prodMk
        ((hcoeff 1).comp planeEquiv.continuous.continuousOn (fun z hz => hdisk hz)))
  have fnz (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) : f z ≠ 0 := by
    intro hz0
    apply hne n _ (hdisk hz)
    apply coordInjective
    intro i
    rcases finTwo i with rfl | rfl
    · exact congrArg Complex.re hz0
    · exact congrArg Complex.im hz0
  apply squareObstruction f (by linarith [hr.1]) hr.2 fc fnz
  intro z hz
  have hzR : |z.re| ≤ r := hz ▸ le_max_left _ _
  have hzI : |z.im| ≤ r := hz ▸ le_max_right _ _
  have hzN : ‖planeEquiv z‖ ≤ 1/2 := by
    rw [planeEquiv.norm_map, Complex.norm_def, Complex.normSq_apply]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num, ?_⟩
    nlinarith [mul_le_mul (hzR.trans hr.2) (hzR.trans hr.2) (abs_nonneg z.re) (by norm_num : (0:ℝ) ≤ 1/3),
      mul_le_mul (hzI.trans hr.2) (hzI.trans hr.2) (abs_nonneg z.im) (by norm_num : (0:ℝ) ≤ 1/3), sq_abs z.re, sq_abs z.im]
  have ht := htrace z hz
  change clipped chi (err (s n) 0) (planeEquiv z) ^ 2 + clipped chi (err (s n) 1) (planeEquiv z) ^ 2 < 1/81 at ht
  simp only [clipped, chiOne hzN, one_mul] at ht
  have h0 := clip_rec (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) ht)
  have h1 := clip_rec (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) ht)
  have hN := Complex.norm_le_abs_re_add_abs_im (f z - z)
  have hRe : (f z - z).re = err (s n) 0 (planeEquiv z) := by simp [f, err, (complexCoords z).1]
  have hIm : (f z - z).im = err (s n) 1 (planeEquiv z) := by simp [f, err, (complexCoords z).2]
  rw [hRe, hIm] at hN
  linarith [hr.1]
