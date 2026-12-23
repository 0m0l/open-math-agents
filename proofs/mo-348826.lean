import OMAStatements.S_mo_348826

namespace Mo348826Proof

open MeasureTheory Filter Topology OMA.S_mo_348826

section Coordinates

private noncomputable def coord (s t : ℝ) : Plane :=
  s • axis 0 + t • axis 1

private lemma axis_apply (i j : Fin 2) : axis i j = if j = i then 1 else 0 := by
  simp [axis]

private lemma coord_apply_zero (s t : ℝ) : coord s t 0 = s := by
  simp [coord, axis_apply]

private lemma coord_apply_one (s t : ℝ) : coord s t 1 = t := by
  simp [coord, axis_apply]

private lemma coord_zero_zero : coord 0 0 = 0 := by
  simp [coord]

private lemma plane_decomp (v : Plane) : v = ∑ i : Fin 2, (v i) • axis i := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_two, axis_apply]

private lemma coord_eq_toLp (p : ℝ × ℝ) :
    coord p.1 p.2 = WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p) := by
  ext j
  fin_cases j
  · simp [coord_apply_zero, MeasurableEquiv.finTwoArrow]
  · simp [coord_apply_one, MeasurableEquiv.finTwoArrow]

private lemma norm_coord_sq (s t : ℝ) : ‖coord s t‖ ^ 2 = s ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, coord_apply_zero, coord_apply_one]

private lemma continuous_coord : Continuous (fun p : ℝ × ℝ => coord p.1 p.2) := by
  refine Continuous.add ?_ ?_
  · exact continuous_fst.smul continuous_const
  · exact continuous_snd.smul continuous_const

private lemma coord_mem_ball {s t r R : ℝ} (hs : s ∈ Set.Icc (-r) r) (ht : t ∈ Set.Icc (-r) r)
    (hR0 : 0 ≤ R) (hR : 2 * r ^ 2 < R ^ 2) :
    coord s t ∈ Metric.ball (0 : Plane) R := by
  rw [Metric.mem_ball, dist_zero_right]
  have hs2 : s ^ 2 ≤ r ^ 2 := by nlinarith [hs.1, hs.2]
  have ht2 : t ^ 2 ≤ r ^ 2 := by nlinarith [ht.1, ht.2]
  have hnorm2 : ‖coord s t‖ ^ 2 < R ^ 2 := by
    rw [norm_coord_sq]
    linarith
  nlinarith [norm_nonneg (coord s t)]

private lemma measurePreserving_coord :
    MeasurePreserving (fun p : ℝ × ℝ => coord p.1 p.2) volume volume := by
  have h1 : MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have heq : (fun p : ℝ × ℝ => coord p.1 p.2) =
      (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm := by
    funext p
    exact coord_eq_toLp p
  rw [heq]
  exact h1.comp h2

private lemma measurableEmbedding_coord :
    MeasurableEmbedding (fun p : ℝ × ℝ => coord p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => coord p.1 p.2) =
      (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm := by
    funext p
    exact coord_eq_toLp p
  rw [heq]
  exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding.comp
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding

private def sqSet (r : ℝ) : Set Plane :=
  (fun p : ℝ × ℝ => coord p.1 p.2) '' (Set.Icc (-r) r ×ˢ Set.Icc (-r) r)

private lemma coord_mem_sqSet {s t r : ℝ} (hs : s ∈ Set.Icc (-r) r) (ht : t ∈ Set.Icc (-r) r) :
    coord s t ∈ sqSet r :=
  ⟨(s, t), ⟨hs, ht⟩, rfl⟩

private lemma sqSet_subset_ball {r R : ℝ} (hR0 : 0 ≤ R) (hR : 2 * r ^ 2 < R ^ 2) :
    sqSet r ⊆ Metric.ball (0 : Plane) R := by
  rintro x ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
  exact coord_mem_ball hs ht hR0 hR

private noncomputable def sqInt (r : ℝ) (g : Plane → ℝ) : ℝ :=
  ∫ s in (-r)..r, ∫ t in (-r)..r, g (coord s t)

private lemma continuousOn_coord_of_sqSet {r : ℝ} {g : Plane → ℝ}
    (hg : ContinuousOn g (sqSet r)) :
    ContinuousOn (fun p : ℝ × ℝ => g (coord p.1 p.2)) (Set.Icc (-r) r ×ˢ Set.Icc (-r) r) :=
  hg.comp continuous_coord.continuousOn (fun p hp => ⟨p, hp, rfl⟩)

private lemma integrableOn_coord_Ioc {r : ℝ} {g : Plane → ℝ}
    (hg : ContinuousOn g (sqSet r)) :
    IntegrableOn (fun p : ℝ × ℝ => g (coord p.1 p.2)) (Set.Ioc (-r) r ×ˢ Set.Ioc (-r) r)
      (volume.prod volume) := by
  have hcomp : IsCompact (Set.Icc (-r) r ×ˢ Set.Icc (-r) r) :=
    isCompact_Icc.prod isCompact_Icc
  have hint := (continuousOn_coord_of_sqSet hg).integrableOn_compact (μ := volume.prod volume) hcomp
  exact hint.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma sqInt_eq_setIntegral_prod {r : ℝ} (hr : 0 ≤ r) {g : Plane → ℝ}
    (hg : ContinuousOn g (sqSet r)) :
    sqInt r g = ∫ p in Set.Ioc (-r) r ×ˢ Set.Ioc (-r) r, g (coord p.1 p.2) ∂(volume.prod volume) := by
  have hle : -r ≤ r := by linarith
  have hprod := setIntegral_prod (fun p : ℝ × ℝ => g (coord p.1 p.2)) (integrableOn_coord_Ioc hg)
  rw [hprod]
  unfold sqInt
  rw [intervalIntegral.integral_of_le hle]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  rw [intervalIntegral.integral_of_le hle]

private lemma sqInt_swap {r : ℝ} (hr : 0 ≤ r) {g : Plane → ℝ}
    (hg : ContinuousOn g (sqSet r)) :
    (∫ t in (-r)..r, ∫ s in (-r)..r, g (coord s t)) = sqInt r g := by
  have hle : -r ≤ r := by linarith
  have hint : Integrable (Function.uncurry fun s t : ℝ => g (coord s t))
      ((volume.restrict (Set.Ioc (-r) r)).prod (volume.restrict (Set.Ioc (-r) r))) := by
    rw [Measure.prod_restrict]
    exact integrableOn_coord_Ioc hg
  have hswap := integral_integral_swap hint
  unfold sqInt
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  have hL : (∫ t in Set.Ioc (-r) r, ∫ s in (-r)..r, g (coord s t)) =
      ∫ t in Set.Ioc (-r) r, ∫ s in Set.Ioc (-r) r, g (coord s t) :=
    setIntegral_congr_fun measurableSet_Ioc fun t _ => intervalIntegral.integral_of_le hle
  have hR : (∫ s in Set.Ioc (-r) r, ∫ t in (-r)..r, g (coord s t)) =
      ∫ s in Set.Ioc (-r) r, ∫ t in Set.Ioc (-r) r, g (coord s t) :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ => intervalIntegral.integral_of_le hle
  rw [hL, hR]
  exact hswap.symm

private lemma sqInt_add {r : ℝ} (hr : 0 ≤ r) {g h : Plane → ℝ}
    (hg : ContinuousOn g (sqSet r)) (hh : ContinuousOn h (sqSet r)) :
    sqInt r (fun x => g x + h x) = sqInt r g + sqInt r h := by
  have hadd : ContinuousOn (fun x => g x + h x) (sqSet r) := hg.add hh
  rw [sqInt_eq_setIntegral_prod hr hadd, sqInt_eq_setIntegral_prod hr hg,
    sqInt_eq_setIntegral_prod hr hh]
  exact integral_add (integrableOn_coord_Ioc hg) (integrableOn_coord_Ioc hh)

private lemma sqInt_const_mul {r : ℝ} (hr : 0 ≤ r) (c : ℝ) {g : Plane → ℝ}
    (hg : ContinuousOn g (sqSet r)) :
    sqInt r (fun x => c * g x) = c * sqInt r g := by
  have hmul : ContinuousOn (fun x => c * g x) (sqSet r) := continuousOn_const.mul hg
  rw [sqInt_eq_setIntegral_prod hr hmul, sqInt_eq_setIntegral_prod hr hg]
  exact integral_const_mul c _

private lemma sqInt_sum {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 0 ≤ r)
    {g : ι → Plane → ℝ} (hg : ∀ i ∈ s, ContinuousOn (g i) (sqSet r)) :
    sqInt r (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, sqInt r (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sqInt]
  | insert a s ha ih =>
    have hga : ContinuousOn (g a) (sqSet r) := hg a (Finset.mem_insert_self a s)
    have hgs : ContinuousOn (fun x => ∑ i ∈ s, g i x) (sqSet r) :=
      continuousOn_finsetSum s fun i hi => hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [sqInt_add hr hga hgs, ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

private lemma sqInt_nonneg {r : ℝ} (hr : 0 ≤ r) {g : Plane → ℝ}
    (hg : ContinuousOn g (sqSet r)) (hnn : ∀ x ∈ sqSet r, 0 ≤ g x) :
    0 ≤ sqInt r g := by
  rw [sqInt_eq_setIntegral_prod hr hg]
  refine setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp => ?_
  exact hnn _ (coord_mem_sqSet (Set.Ioc_subset_Icc_self hp.1) (Set.Ioc_subset_Icc_self hp.2))

private lemma sqInt_mono {r : ℝ} (hr : 0 ≤ r) {g h : Plane → ℝ}
    (hg : ContinuousOn g (sqSet r)) (hh : ContinuousOn h (sqSet r))
    (hle : ∀ x ∈ sqSet r, g x ≤ h x) :
    sqInt r g ≤ sqInt r h := by
  rw [sqInt_eq_setIntegral_prod hr hg, sqInt_eq_setIntegral_prod hr hh]
  refine setIntegral_mono_on (integrableOn_coord_Ioc hg) (integrableOn_coord_Ioc hh)
    (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp => ?_
  exact hle _ (coord_mem_sqSet (Set.Ioc_subset_Icc_self hp.1) (Set.Ioc_subset_Icc_self hp.2))

private lemma sqInt_congr {r : ℝ} (hr : 0 ≤ r) {g h : Plane → ℝ}
    (hg : ContinuousOn g (sqSet r)) (hh : ContinuousOn h (sqSet r))
    (heq : ∀ x ∈ sqSet r, g x = h x) :
    sqInt r g = sqInt r h := by
  apply le_antisymm
  · exact sqInt_mono hr hg hh fun x hx => (heq x hx).le
  · exact sqInt_mono hr hh hg fun x hx => (heq x hx).ge

private lemma sqSet_mono {r₂ r₁ : ℝ} (h : r₂ ≤ r₁) : sqSet r₂ ⊆ sqSet r₁ := by
  rintro x ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
  exact coord_mem_sqSet ⟨by linarith [hs.1], by linarith [hs.2]⟩
    ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma sqInt_mono_radius {r₂ r₁ : ℝ} (hr₂ : 0 ≤ r₂) (hle : r₂ ≤ r₁) {g : Plane → ℝ}
    (hg : ContinuousOn g (sqSet r₁)) (hnn : ∀ x ∈ sqSet r₁, 0 ≤ g x) :
    sqInt r₂ g ≤ sqInt r₁ g := by
  have hr₁ : 0 ≤ r₁ := le_trans hr₂ hle
  rw [sqInt_eq_setIntegral_prod hr₂ (hg.mono (sqSet_mono hle)), sqInt_eq_setIntegral_prod hr₁ hg]
  refine setIntegral_mono_set (integrableOn_coord_Ioc hg) ?_ ?_
  · refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp => ?_
    exact hnn _ (coord_mem_sqSet (Set.Ioc_subset_Icc_self hp.1) (Set.Ioc_subset_Icc_self hp.2))
  · exact Filter.Eventually.of_forall fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
       ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩

private lemma sqInt_le_setIntegral_ball {r R : ℝ} (hr : 0 ≤ r) (hR0 : 0 ≤ R)
    (hR : 2 * r ^ 2 < R ^ 2) {g : Plane → ℝ}
    (hg : ContinuousOn g (Metric.ball 0 R))
    (hint : IntegrableOn g (Metric.ball 0 R) volume)
    (hnn : ∀ x ∈ Metric.ball 0 R, 0 ≤ g x) :
    sqInt r g ≤ ∫ x in Metric.ball (0 : Plane) R, g x := by
  have hsub : sqSet r ⊆ Metric.ball 0 R := sqSet_subset_ball hR0 hR
  rw [sqInt_eq_setIntegral_prod hr (hg.mono hsub)]
  set S : Set (ℝ × ℝ) := Set.Ioc (-r) r ×ˢ Set.Ioc (-r) r
  have hmap : (∫ p in S, g (coord p.1 p.2) ∂(volume.prod volume)) =
      ∫ x in (fun p : ℝ × ℝ => coord p.1 p.2) '' S, g x := by
    have hpre : (fun p : ℝ × ℝ => coord p.1 p.2) ⁻¹'
        ((fun p : ℝ × ℝ => coord p.1 p.2) '' S) = S :=
      Set.preimage_image_eq S measurableEmbedding_coord.injective
    have hmp := measurePreserving_coord.setIntegral_preimage_emb measurableEmbedding_coord g
      ((fun p : ℝ × ℝ => coord p.1 p.2) '' S)
    rw [hpre] at hmp
    simpa [Measure.volume_eq_prod] using hmp
  rw [hmap]
  refine setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_ball hnn) ?_
  refine Filter.Eventually.of_forall ?_
  rintro x ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
  exact coord_mem_ball (Set.Ioc_subset_Icc_self hs) (Set.Ioc_subset_Icc_self ht) hR0 hR

private lemma setIntegral_ball_smul {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) (g : Plane → ℝ) :
    (∫ x in Metric.ball (0 : Plane) (σ * R), g x) =
      σ ^ 2 * ∫ y in Metric.ball (0 : Plane) R, g (σ • y) := by
  have himg : (fun y : Plane => σ • y) '' Metric.ball (0 : Plane) R =
      Metric.ball (0 : Plane) (σ * R) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      rw [norm_smul, Real.norm_of_nonneg hσ.le]
      exact mul_lt_mul_of_pos_left hy hσ
    · intro hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      refine ⟨σ⁻¹ • x, ?_, by simp [smul_smul, mul_inv_cancel₀ hσ.ne']⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
      calc σ⁻¹ * ‖x‖ < σ⁻¹ * (σ * R) := mul_lt_mul_of_pos_left hx (inv_pos.mpr hσ)
        _ = R := by field_simp [hσ.ne']
  rw [← himg]
  have hfderiv : ∀ y ∈ Metric.ball (0 : Plane) R,
      HasFDerivWithinAt (fun z : Plane => σ • z) (σ • ContinuousLinearMap.id ℝ Plane)
        (Metric.ball 0 R) y :=
    fun y _ => ((hasFDerivAt_id y).const_smul σ).hasFDerivWithinAt
  have hinj : Set.InjOn (fun z : Plane => σ • z) (Metric.ball 0 R) :=
    fun x _ y _ h => smul_right_injective Plane hσ.ne' h
  have hdet : |(σ • ContinuousLinearMap.id ℝ Plane).det| = σ ^ 2 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_nonneg (sq_nonneg σ)]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball hfderiv hinj g]
  simp_rw [hdet, smul_eq_mul]
  exact integral_const_mul (σ ^ 2) _

end Coordinates

section Derivatives

private noncomputable def D (i : Fin 2) (u : Plane → ℝ) : Plane → ℝ :=
  fun x => fderiv ℝ u x (axis i)

private noncomputable def Dpq (p q : ℕ) (u : Plane → ℝ) : Plane → ℝ :=
  (D 0)^[p] ((D 1)^[q] u)

private lemma lap_eq_D (u : Plane → ℝ) (x : Plane) :
    lap u x = D 0 (D 0 u) x + D 1 (D 1 u) x := by
  unfold lap D
  simp [Fin.sum_univ_two]

private lemma D_congr_of_eqOn {U : Set Plane} (hU : IsOpen U) {u v : Plane → ℝ}
    (huv : Set.EqOn u v U) {x : Plane} (hx : x ∈ U) (i : Fin 2) :
    D i u x = D i v x := by
  unfold D
  have hev : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, huv⟩
  rw [hev.fderiv_eq]

private lemma D_iter_congr_of_eqOn {U : Set Plane} (hU : IsOpen U) {u v : Plane → ℝ}
    (huv : Set.EqOn u v U) (i : Fin 2) (n : ℕ) :
    Set.EqOn ((D i)^[n] u) ((D i)^[n] v) U := by
  induction n with
  | zero => exact huv
  | succ n ih =>
    intro x hx
    simp only [Function.iterate_succ_apply']
    exact D_congr_of_eqOn hU ih hx i

private lemma Dpq_congr_of_eqOn {U : Set Plane} (hU : IsOpen U) {u v : Plane → ℝ}
    (huv : Set.EqOn u v U) (p q : ℕ) :
    Set.EqOn (Dpq p q u) (Dpq p q v) U := by
  unfold Dpq
  exact D_iter_congr_of_eqOn hU (D_iter_congr_of_eqOn hU huv 1 q) 0 p

private lemma contDiffOn_D {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) (i : Fin 2) :
    ContDiffOn ℝ ⊤ (D i u) U := by
  have hf : ContDiffOn ℝ ⊤ (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (axis i)).contDiff.comp_contDiffOn hf

private lemma contDiffOn_D_iter {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) (i : Fin 2) (n : ℕ) :
    ContDiffOn ℝ ⊤ ((D i)^[n] u) U := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    simp only [Function.iterate_succ']
    exact contDiffOn_D hU ih i

private lemma contDiffOn_Dpq {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) (p q : ℕ) :
    ContDiffOn ℝ ⊤ (Dpq p q u) U :=
  contDiffOn_D_iter hU (contDiffOn_D_iter hU hu 1 q) 0 p

private lemma differentiableAt_of_contDiffOn {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) {x : Plane} (hx : x ∈ U) :
    DifferentiableAt ℝ u x :=
  (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

private lemma D_add {U : Set Plane} (hU : IsOpen U) {u v : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) (hv : ContDiffOn ℝ ⊤ v U) {x : Plane} (hx : x ∈ U) (i : Fin 2) :
    D i (fun y => u y + v y) x = D i u x + D i v x := by
  unfold D
  have h1 := differentiableAt_of_contDiffOn hU hu hx
  have h2 := differentiableAt_of_contDiffOn hU hv hx
  change fderiv ℝ (u + v) x (axis i) = fderiv ℝ u x (axis i) + fderiv ℝ v x (axis i)
  rw [fderiv_add h1 h2]
  rfl

private lemma D_neg {u : Plane → ℝ} {x : Plane} (i : Fin 2) :
    D i (fun y => -u y) x = -D i u x := by
  unfold D
  change fderiv ℝ (-u) x (axis i) = -fderiv ℝ u x (axis i)
  rw [fderiv_neg]
  rfl

private lemma D_const_mul {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) (c : ℝ) {x : Plane} (hx : x ∈ U) (i : Fin 2) :
    D i (fun y => c * u y) x = c * D i u x := by
  unfold D
  have h1 := differentiableAt_of_contDiffOn hU hu hx
  change fderiv ℝ (c • u) x (axis i) = c * fderiv ℝ u x (axis i)
  rw [fderiv_const_smul h1]
  rfl

private lemma D_mul {U : Set Plane} (hU : IsOpen U) {u v : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) (hv : ContDiffOn ℝ ⊤ v U) {x : Plane} (hx : x ∈ U) (i : Fin 2) :
    D i (fun y => u y * v y) x = D i u x * v x + u x * D i v x := by
  unfold D
  have h1 := differentiableAt_of_contDiffOn hU hu hx
  have h2 := differentiableAt_of_contDiffOn hU hv hx
  have h := (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv
  change fderiv ℝ (u * v) x (axis i) = fderiv ℝ u x (axis i) * v x + u x * fderiv ℝ v x (axis i)
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma D_sum {ι : Type*} (s : Finset ι) {U : Set Plane} (hU : IsOpen U)
    {u : ι → Plane → ℝ} (hu : ∀ k ∈ s, ContDiffOn ℝ ⊤ (u k) U) {x : Plane} (hx : x ∈ U)
    (i : Fin 2) :
    D i (fun y => ∑ k ∈ s, u k y) x = ∑ k ∈ s, D i (u k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [D]
  | insert a s ha ih =>
    have hua := hu a (Finset.mem_insert_self a s)
    have hus : ContDiffOn ℝ ⊤ (fun y => ∑ k ∈ s, u k y) U :=
      ContDiffOn.sum fun k hk => hu k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert ha]
    rw [D_add hU hua hus hx i, ih fun k hk => hu k (Finset.mem_insert_of_mem hk)]

private lemma D_iter_neg {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (i : Fin 2) (n : ℕ) :
    Set.EqOn ((D i)^[n] (fun y => -u y)) (fun y => -((D i)^[n] u y)) U := by
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    simp only [Function.iterate_succ_apply']
    rw [D_congr_of_eqOn hU ih hx i, D_neg i]

private lemma Dpq_neg {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (p q : ℕ) {x : Plane} (hx : x ∈ U) :
    Dpq p q (fun y => -u y) x = -Dpq p q u x := by
  unfold Dpq
  rw [D_iter_congr_of_eqOn hU (D_iter_neg hU 1 q) 0 p hx, D_iter_neg hU 0 p hx]

private lemma D_iter_const_mul {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) (c : ℝ) (i : Fin 2) (n : ℕ) :
    Set.EqOn ((D i)^[n] (fun y => c * u y)) (fun y => c * ((D i)^[n] u y)) U := by
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    simp only [Function.iterate_succ_apply']
    rw [D_congr_of_eqOn hU ih hx i, D_const_mul hU (contDiffOn_D_iter hU hu i n) c hx i]

private lemma D_iter_sum {ι : Type*} (s : Finset ι) {U : Set Plane} (hU : IsOpen U)
    {u : ι → Plane → ℝ} (hu : ∀ k ∈ s, ContDiffOn ℝ ⊤ (u k) U) (i : Fin 2) (n : ℕ) :
    Set.EqOn ((D i)^[n] (fun y => ∑ k ∈ s, u k y)) (fun y => ∑ k ∈ s, (D i)^[n] (u k) y) U := by
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    simp only [Function.iterate_succ_apply']
    rw [D_congr_of_eqOn hU ih hx i,
      D_sum s hU (fun k hk => contDiffOn_D_iter hU (hu k hk) i n) hx i]

private lemma D_comm {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) {x : Plane} (hx : x ∈ U) :
    D 0 (D 1 u) x = D 1 (D 0 u) x := by
  have hca : ContDiffAt ℝ ⊤ u x := hu.contDiffAt (hU.mem_nhds hx)
  have hsymm := hca.isSymmSndFDerivAt (by simp)
  have hfd : ContDiffOn ℝ ⊤ (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hfd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hstep : ∀ i k : Fin 2, D i (D k u) x = fderiv ℝ (fderiv ℝ u) x (axis i) (axis k) := by
    intro i k
    unfold D
    have hcomp : HasFDerivAt (fun y => fderiv ℝ u y (axis k))
        ((ContinuousLinearMap.apply ℝ ℝ (axis k)).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (axis k)).hasFDerivAt.comp x hdiff.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  rw [hstep 0 1, hstep 1 0]
  exact hsymm.eq (axis 0) (axis 1)

private lemma D_comm_D_iter {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) (p : ℕ) :
    Set.EqOn (D 1 ((D 0)^[p] u)) ((D 0)^[p] (D 1 u)) U := by
  induction p with
  | zero => intro x _; rfl
  | succ p ih =>
    intro x hx
    simp only [Function.iterate_succ_apply']
    rw [← D_comm hU (contDiffOn_D_iter hU hu 0 p) hx]
    exact D_congr_of_eqOn hU ih hx 0

private lemma D0_Dpq (p q : ℕ) (u : Plane → ℝ) (x : Plane) :
    D 0 (Dpq p q u) x = Dpq (p + 1) q u x := by
  simp [Dpq, Function.iterate_succ_apply']

private lemma D1_Dpq {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) (p q : ℕ) {x : Plane} (hx : x ∈ U) :
    D 1 (Dpq p q u) x = Dpq p (q + 1) u x := by
  unfold Dpq
  rw [D_comm_D_iter hU (contDiffOn_D_iter hU hu 1 q) p hx]
  simp [Function.iterate_succ_apply']

private lemma D_lap_comm {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) (i : Fin 2) :
    Set.EqOn (D i (lap u)) (lap (D i u)) U := by
  intro x hx
  have heq : Set.EqOn (lap u) (fun y => D 0 (D 0 u) y + D 1 (D 1 u) y) U :=
    fun y _ => lap_eq_D u y
  rw [D_congr_of_eqOn hU heq hx i,
    D_add hU (contDiffOn_D hU (contDiffOn_D hU hu 0) 0)
      (contDiffOn_D hU (contDiffOn_D hU hu 1) 1) hx i, lap_eq_D]
  fin_cases i
  · dsimp only [Fin.zero_eta]
    congr 1
    rw [D_comm hU (contDiffOn_D hU hu 1) hx]
    exact D_congr_of_eqOn hU (fun y hy => D_comm hU hu hy) hx 1
  · dsimp only [Fin.mk_one]
    congr 1
    rw [← D_comm hU (contDiffOn_D hU hu 0) hx]
    exact D_congr_of_eqOn hU (fun y hy => (D_comm hU hu hy).symm) hx 0

private lemma D_iter_lap_comm {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) (i : Fin 2) (n : ℕ) :
    Set.EqOn ((D i)^[n] (lap u)) (lap ((D i)^[n] u)) U := by
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    simp only [Function.iterate_succ_apply']
    rw [D_congr_of_eqOn hU ih hx i, D_lap_comm hU (contDiffOn_D_iter hU hu i n) i hx]

private lemma Dpq_lap_comm {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) (p q : ℕ) {x : Plane} (hx : x ∈ U) :
    Dpq p q (lap u) x = lap (Dpq p q u) x := by
  unfold Dpq
  rw [D_iter_congr_of_eqOn hU (D_iter_lap_comm hU hu 1 q) 0 p hx,
    D_iter_lap_comm hU (contDiffOn_D_iter hU hu 1 q) 0 p hx]

private lemma D_iter_mul {U : Set Plane} (hU : IsOpen U) {u v : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) (hv : ContDiffOn ℝ ⊤ v U) (i : Fin 2) (n : ℕ) :
    Set.EqOn ((D i)^[n] (fun y => u y * v y))
      (fun y => ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * ((D i)^[k] u y) * ((D i)^[n - k] v y)) U := by
  induction n with
  | zero =>
    intro x _
    simp
  | succ n ih =>
    intro x hx
    simp only [Function.iterate_succ_apply']
    rw [D_congr_of_eqOn hU ih hx i]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ContDiffOn ℝ ⊤ (fun y => (Nat.choose n k : ℝ) * ((D i)^[k] u y) * ((D i)^[n - k] v y)) U :=
      fun k _ => (contDiffOn_const.mul (contDiffOn_D_iter hU hu i k)).mul
        (contDiffOn_D_iter hU hv i (n - k))
    rw [D_sum _ hU hterm hx i]
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        D i (fun y => (Nat.choose n k : ℝ) * ((D i)^[k] u y) * ((D i)^[n - k] v y)) x =
        (Nat.choose n k : ℝ) * ((D i)^[k + 1] u x) * ((D i)^[n - k] v x) +
        (Nat.choose n k : ℝ) * ((D i)^[k] u x) * ((D i)^[n - k + 1] v x) := by
      intro k _
      have hre : (fun y => (Nat.choose n k : ℝ) * ((D i)^[k] u y) * ((D i)^[n - k] v y)) =
          fun y => (Nat.choose n k : ℝ) * (((D i)^[k] u y) * ((D i)^[n - k] v y)) := by
        funext y; ring
      rw [hre, D_const_mul hU
          ((contDiffOn_D_iter hU hu i k).mul (contDiffOn_D_iter hU hv i (n - k))) _ hx i,
        D_mul hU (contDiffOn_D_iter hU hu i k) (contDiffOn_D_iter hU hv i (n - k)) hx i]
      simp only [Function.iterate_succ_apply']
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have h1 : (∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * ((D i)^[k + 1] u x) * ((D i)^[n - k] v x)) =
        ∑ k ∈ Finset.range (n + 2),
          (if k = 0 then (0 : ℝ) else (Nat.choose n (k - 1) : ℝ)) *
            ((D i)^[k] u x) * ((D i)^[n + 1 - k] v x) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub]
    have h2 : (∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * ((D i)^[k] u x) * ((D i)^[n - k + 1] v x)) =
        ∑ k ∈ Finset.range (n + 2),
          (if k = n + 1 then (0 : ℝ) else (Nat.choose n k : ℝ)) *
            ((D i)^[k] u x) * ((D i)^[n + 1 - k] v x) := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [if_neg (by omega)]
      have hsub : n + 1 - k = n - k + 1 := by omega
      rw [hsub]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, if_neg (Nat.succ_ne_zero n).symm]
      simp
    · by_cases hkn : k = n + 1
      · subst hkn
        rw [if_neg (Nat.succ_ne_zero n), if_pos rfl]
        simp
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [if_neg hk0, if_neg hkn]
        have hsub : m.succ - 1 = m := Nat.succ_sub_one m
        rw [hsub]
        have hch : (Nat.choose (n + 1) m.succ : ℝ) =
            (Nat.choose n m : ℝ) + (Nat.choose n m.succ : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ n m
        rw [hch]
        ring

private lemma Dpq_mul {U : Set Plane} (hU : IsOpen U) {u v : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) (hv : ContDiffOn ℝ ⊤ v U) (p q : ℕ) {x : Plane} (hx : x ∈ U) :
    Dpq p q (fun y => u y * v y) x =
      ∑ p₁ ∈ Finset.range (p + 1), ∑ q₁ ∈ Finset.range (q + 1),
        (Nat.choose p p₁ : ℝ) * (Nat.choose q q₁ : ℝ) *
          Dpq p₁ q₁ u x * Dpq (p - p₁) (q - q₁) v x := by
  unfold Dpq
  rw [D_iter_congr_of_eqOn hU (D_iter_mul hU hu hv 1 q) 0 p hx]
  have hterm : ∀ q₁ ∈ Finset.range (q + 1),
      ContDiffOn ℝ ⊤ (fun y => (Nat.choose q q₁ : ℝ) * ((D 1)^[q₁] u y) * ((D 1)^[q - q₁] v y)) U :=
    fun q₁ _ => (contDiffOn_const.mul (contDiffOn_D_iter hU hu 1 q₁)).mul
      (contDiffOn_D_iter hU hv 1 (q - q₁))
  have hsum := D_iter_sum (Finset.range (q + 1)) hU hterm 0 p hx
  dsimp only at hsum
  rw [hsum]
  have hinner : ∀ q₁ ∈ Finset.range (q + 1),
      (D 0)^[p] (fun y => (Nat.choose q q₁ : ℝ) * ((D 1)^[q₁] u y) * ((D 1)^[q - q₁] v y)) x =
      ∑ p₁ ∈ Finset.range (p + 1),
        (Nat.choose p p₁ : ℝ) * (Nat.choose q q₁ : ℝ) *
          ((D 0)^[p₁] ((D 1)^[q₁] u) x) * ((D 0)^[p - p₁] ((D 1)^[q - q₁] v) x) := by
    intro q₁ _
    have hre : (fun y => (Nat.choose q q₁ : ℝ) * ((D 1)^[q₁] u y) * ((D 1)^[q - q₁] v y)) =
        fun y => (Nat.choose q q₁ : ℝ) * (((D 1)^[q₁] u y) * ((D 1)^[q - q₁] v y)) := by
      funext y; ring
    have hcm := D_iter_const_mul hU
      ((contDiffOn_D_iter hU hu 1 q₁).mul (contDiffOn_D_iter hU hv 1 (q - q₁)))
      (Nat.choose q q₁ : ℝ) 0 p hx
    dsimp only at hcm
    have hm := D_iter_mul hU (contDiffOn_D_iter hU hu 1 q₁)
      (contDiffOn_D_iter hU hv 1 (q - q₁)) 0 p hx
    dsimp only at hm
    rw [hre, hcm, hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => by ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]

private lemma D_comp_smul {U V : Set Plane} (hU : IsOpen U) {σ : ℝ}
    (hmap : ∀ y ∈ V, σ • y ∈ U) {u : Plane → ℝ} (hu : ContDiffOn ℝ ⊤ u U)
    {x : Plane} (hx : x ∈ V) (i : Fin 2) :
    D i (fun y => u (σ • y)) x = σ * D i u (σ • x) := by
  unfold D
  have h1 : HasFDerivAt u (fderiv ℝ u (σ • x)) (σ • x) :=
    (differentiableAt_of_contDiffOn hU hu (hmap x hx)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Plane => σ • y) (σ • ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id x).const_smul σ
  have hcomp : HasFDerivAt (fun y : Plane => u (σ • y))
      ((fderiv ℝ u (σ • x)).comp (σ • ContinuousLinearMap.id ℝ Plane)) x :=
    h1.comp x h2
  rw [hcomp.fderiv]
  simp [smul_eq_mul]

private lemma D_iter_comp_smul {U V : Set Plane} (hU : IsOpen U) (hV : IsOpen V) {σ : ℝ}
    (hmap : ∀ y ∈ V, σ • y ∈ U) {u : Plane → ℝ} (hu : ContDiffOn ℝ ⊤ u U)
    (i : Fin 2) (n : ℕ) :
    Set.EqOn ((D i)^[n] (fun y => u (σ • y))) (fun y => σ ^ n * ((D i)^[n] u (σ • y))) V := by
  have hsmul_cd : ContDiffOn ℝ ⊤ (fun y : Plane => σ • y) V :=
    (contDiff_const (c := σ)).smul contDiff_id |>.contDiffOn
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    simp only [Function.iterate_succ_apply']
    rw [D_congr_of_eqOn hV ih hx i]
    have hcomp_smooth : ContDiffOn ℝ ⊤ (fun y => ((D i)^[n] u) (σ • y)) V :=
      (contDiffOn_D_iter hU hu i n).comp hsmul_cd hmap
    rw [D_const_mul hV hcomp_smooth (σ ^ n) hx i,
      D_comp_smul hU hmap (contDiffOn_D_iter hU hu i n) hx i]
    ring

private lemma Dpq_comp_smul {U V : Set Plane} (hU : IsOpen U) (hV : IsOpen V) {σ : ℝ}
    (hmap : ∀ y ∈ V, σ • y ∈ U) {u : Plane → ℝ} (hu : ContDiffOn ℝ ⊤ u U)
    (p q : ℕ) {x : Plane} (hx : x ∈ V) :
    Dpq p q (fun y => u (σ • y)) x = σ ^ (p + q) * Dpq p q u (σ • x) := by
  unfold Dpq
  have hsmul_cd : ContDiffOn ℝ ⊤ (fun y : Plane => σ • y) V :=
    (contDiff_const (c := σ)).smul contDiff_id |>.contDiffOn
  rw [D_iter_congr_of_eqOn hV (D_iter_comp_smul hU hV hmap hu 1 q) 0 p hx]
  have hcomp_smooth : ContDiffOn ℝ ⊤ (fun y => ((D 1)^[q] u) (σ • y)) V :=
    (contDiffOn_D_iter hU hu 1 q).comp hsmul_cd hmap
  have hcm := D_iter_const_mul hV hcomp_smooth (σ ^ q) 0 p hx
  dsimp only at hcm
  have hsm := D_iter_comp_smul hU hV hmap (contDiffOn_D_iter hU hu 1 q) 0 p hx
  dsimp only at hsm
  rw [hcm, hsm]
  ring

private lemma lap_comp_smul {U V : Set Plane} (hU : IsOpen U) (hV : IsOpen V) {σ : ℝ}
    (hmap : ∀ y ∈ V, σ • y ∈ U) {u : Plane → ℝ} (hu : ContDiffOn ℝ ⊤ u U)
    {x : Plane} (hx : x ∈ V) :
    lap (fun y => u (σ • y)) x = σ ^ 2 * lap u (σ • x) := by
  rw [lap_eq_D, lap_eq_D]
  have h0 : D 0 (D 0 (fun y => u (σ • y))) x = σ ^ 2 * D 0 (D 0 u) (σ • x) := by
    simpa [Function.iterate_succ_apply'] using D_iter_comp_smul hU hV hmap hu 0 2 hx
  have h1 : D 1 (D 1 (fun y => u (σ • y))) x = σ ^ 2 * D 1 (D 1 u) (σ • x) := by
    simpa [Function.iterate_succ_apply'] using D_iter_comp_smul hU hV hmap hu 1 2 hx
  rw [h0, h1]
  ring

private lemma hasDerivAt_coord_fst {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) {s t : ℝ} (hmem : coord s t ∈ U) :
    HasDerivAt (fun s' => u (coord s' t)) (D 0 u (coord s t)) s := by
  have h1 : HasFDerivAt u (fderiv ℝ u (coord s t)) (coord s t) :=
    (differentiableAt_of_contDiffOn hU hu hmem).hasFDerivAt
  have h2 : HasDerivAt (fun s' : ℝ => coord s' t) (axis 0) s := by
    unfold coord
    simpa using ((hasDerivAt_id s).smul_const (axis 0)).add_const (t • axis 1)
  exact h1.comp_hasDerivAt s h2

private lemma hasDerivAt_coord_snd {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) {s t : ℝ} (hmem : coord s t ∈ U) :
    HasDerivAt (fun t' => u (coord s t')) (D 1 u (coord s t)) t := by
  have h1 : HasFDerivAt u (fderiv ℝ u (coord s t)) (coord s t) :=
    (differentiableAt_of_contDiffOn hU hu hmem).hasFDerivAt
  have h2 : HasDerivAt (fun t' : ℝ => coord s t') (axis 1) t := by
    unfold coord
    simpa using ((hasDerivAt_id t).smul_const (axis 1)).const_add (s • axis 0)
  exact h1.comp_hasDerivAt t h2

private lemma iteratedFDeriv_axis {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u U) :
    ∀ (j : ℕ) (idx : Fin j → Fin 2), ∃ p q : ℕ, p + q = j ∧
      ∀ x ∈ U, iteratedFDeriv ℝ j u x (fun k => axis (idx k)) = Dpq p q u x := by
  intro j
  induction j with
  | zero =>
    intro idx
    refine ⟨0, 0, rfl, fun x _ => ?_⟩
    simp [Dpq]
  | succ j ih =>
    intro idx
    obtain ⟨p, q, hpq, hfun⟩ := ih (fun k : Fin j => idx k.succ)
    have hstep : ∀ x ∈ U,
        iteratedFDeriv ℝ (j + 1) u x (fun k => axis (idx k)) =
          D (idx 0) (Dpq p q u) x := by
      intro x hx
      rw [iteratedFDeriv_succ_apply_left]
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ j u) x :=
        (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv (by simp)
      set v : Fin j → Plane := Fin.tail (fun k => axis (idx k))
      have heval : HasFDerivAt (fun y => iteratedFDeriv ℝ j u y v)
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Plane) ℝ v).comp
            (fderiv ℝ (iteratedFDeriv ℝ j u) x)) x :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Plane) ℝ v).hasFDerivAt.comp x
          hdiff.hasFDerivAt
      have heq1 : ((fderiv ℝ (iteratedFDeriv ℝ j u) x) (axis (idx 0))) v =
          D (idx 0) (fun y => iteratedFDeriv ℝ j u y v) x := by
        unfold D
        rw [heval.fderiv]
        rfl
      rw [heq1]
      exact D_congr_of_eqOn hU (fun y hy => hfun y hy) hx (idx 0)
    have h0_cases : idx 0 = 0 ∨ idx 0 = 1 := by
      have hlt := (idx 0).isLt
      rcases idx 0 with ⟨val, hval⟩
      interval_cases val
      · left; rfl
      · right; rfl
    rcases h0_cases with h0 | h0
    · refine ⟨p + 1, q, by omega, fun x hx => ?_⟩
      rw [hstep x hx, h0, D0_Dpq]
    · refine ⟨p, q + 1, by omega, fun x hx => ?_⟩
      rw [hstep x hx, h0, D1_Dpq hU hu p q hx]

private lemma norm_sq_multilinear_le {j : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => Plane) ℝ) :
    ‖L‖ ^ 2 ≤ (2 : ℝ) ^ j * ∑ idx : Fin j → Fin 2, (L (fun k => axis (idx k))) ^ 2 := by
  have hnorm_le : ‖L‖ ≤ ∑ idx : Fin j → Fin 2, |L (fun k => axis (idx k))| := by
    refine ContinuousMultilinearMap.opNorm_le_bound
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
    have hv : v = fun k => ∑ i ∈ (Finset.univ : Finset (Fin 2)), (v k i) • axis i := by
      funext k
      exact plane_decomp (v k)
    have hexp : L v = ∑ idx : Fin j → Fin 2,
        (∏ k : Fin j, v k (idx k)) * L (fun k => axis (idx k)) := by
      conv_lhs => rw [hv]
      rw [ContinuousMultilinearMap.map_sum_finset]
      have hpi : Fintype.piFinset (fun _ : Fin j => (Finset.univ : Finset (Fin 2))) = Finset.univ := by
        ext idx; simp
      rw [hpi]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [ContinuousMultilinearMap.map_smul_univ]
      simp [smul_eq_mul]
    rw [hexp, Real.norm_eq_abs]
    calc |∑ idx : Fin j → Fin 2, (∏ k : Fin j, v k (idx k)) * L (fun k => axis (idx k))|
        ≤ ∑ idx : Fin j → Fin 2, |(∏ k : Fin j, v k (idx k)) * L (fun k => axis (idx k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ idx : Fin j → Fin 2, (∏ k : Fin j, |v k (idx k)|) * |L (fun k => axis (idx k))| := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [abs_mul, Finset.abs_prod]
      _ ≤ ∑ idx : Fin j → Fin 2, (∏ k : Fin j, ‖v k‖) * |L (fun k => axis (idx k))| := by
          refine Finset.sum_le_sum fun idx _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          refine Finset.prod_le_prod (fun k _ => abs_nonneg _) fun k _ => ?_
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v k) (idx k)
      _ = (∑ idx : Fin j → Fin 2, |L (fun k => axis (idx k))|) * ∏ k : Fin j, ‖v k‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun idx _ => mul_comm _ _
  have hsq : ‖L‖ ^ 2 ≤ (∑ idx : Fin j → Fin 2, |L (fun k => axis (idx k))|) ^ 2 := by
    nlinarith [norm_nonneg L]
  have hcs : (∑ idx : Fin j → Fin 2, |L (fun k => axis (idx k))|) ^ 2 ≤
      ((Finset.univ : Finset (Fin j → Fin 2)).card : ℝ) *
        ∑ idx : Fin j → Fin 2, (|L (fun k => axis (idx k))|) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : ((Finset.univ : Finset (Fin j → Fin 2)).card : ℝ) = (2 : ℝ) ^ j := by
    simp
  rw [hcard] at hcs
  calc ‖L‖ ^ 2 ≤ (∑ idx : Fin j → Fin 2, |L (fun k => axis (idx k))|) ^ 2 := hsq
    _ ≤ (2 : ℝ) ^ j * ∑ idx : Fin j → Fin 2, (|L (fun k => axis (idx k))|) ^ 2 := hcs
    _ = (2 : ℝ) ^ j * ∑ idx : Fin j → Fin 2, (L (fun k => axis (idx k))) ^ 2 := by
        simp [sq_abs]

end Derivatives

section Caccioppoli

private noncomputable def coordProj (i : Fin 2) : Plane →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

private lemma coordProj_apply (i : Fin 2) (x : Plane) : coordProj i x = x i := rfl

private lemma contDiff_coord_proj (i : Fin 2) : ContDiff ℝ ⊤ (fun x : Plane => x i) :=
  (coordProj i).contDiff

private noncomputable def polyCutoff (r : ℝ) (x : Plane) : ℝ :=
  (r ^ 2 - (x 0) ^ 2) * (r ^ 2 - (x 1) ^ 2)

private lemma contDiff_polyCutoff (r : ℝ) : ContDiff ℝ ⊤ (polyCutoff r) := by
  unfold polyCutoff
  exact (contDiff_const.sub ((contDiff_coord_proj 0).pow 2)).mul
    (contDiff_const.sub ((contDiff_coord_proj 1).pow 2))

private lemma D0_polyCutoff (r : ℝ) (x : Plane) :
    D 0 (polyCutoff r) x = -2 * x 0 * (r ^ 2 - (x 1) ^ 2) := by
  have h0 : HasFDerivAt (fun y : Plane => y 0) (coordProj 0) x := (coordProj 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Plane => y 1) (coordProj 1) x := (coordProj 1).hasFDerivAt
  have hf := ((hasFDerivAt_const (r ^ 2) x).sub (h0.pow 2)).mul
    ((hasFDerivAt_const (r ^ 2) x).sub (h1.pow 2))
  have hfeq : polyCutoff r =
      ((fun _ : Plane => r ^ 2) - fun y : Plane => (y 0) ^ 2) *
      ((fun _ : Plane => r ^ 2) - fun y : Plane => (y 1) ^ 2) := rfl
  unfold D
  rw [hfeq, hf.fderiv]
  simp [coordProj_apply, axis_apply]
  ring

private lemma D1_polyCutoff (r : ℝ) (x : Plane) :
    D 1 (polyCutoff r) x = (r ^ 2 - (x 0) ^ 2) * (-2 * x 1) := by
  have h0 : HasFDerivAt (fun y : Plane => y 0) (coordProj 0) x := (coordProj 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Plane => y 1) (coordProj 1) x := (coordProj 1).hasFDerivAt
  have hf := ((hasFDerivAt_const (r ^ 2) x).sub (h0.pow 2)).mul
    ((hasFDerivAt_const (r ^ 2) x).sub (h1.pow 2))
  have hfeq : polyCutoff r =
      ((fun _ : Plane => r ^ 2) - fun y : Plane => (y 0) ^ 2) *
      ((fun _ : Plane => r ^ 2) - fun y : Plane => (y 1) ^ 2) := rfl
  unfold D
  rw [hfeq, hf.fderiv]
  simp [coordProj_apply, axis_apply]

private noncomputable def caccioppoliConst (r₁ r₂ : ℝ) : ℝ :=
  (r₁ ^ 8 + 32 * r₁ ^ 6) / (r₁ ^ 2 - r₂ ^ 2) ^ 4

private lemma caccioppoliConst_pos {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hlt : r₂ < r₁) :
    0 < caccioppoliConst r₁ r₂ := by
  unfold caccioppoliConst
  have hr₁ : 0 < r₁ := lt_trans hr₂ hlt
  have hdiff : 0 < r₁ ^ 2 - r₂ ^ 2 := by nlinarith
  positivity

private lemma caccioppoli_sq {r₁ r₂ R : ℝ} (hr₂ : 0 < r₂) (hlt : r₂ < r₁)
    (hR0 : 0 < R) (hR : 2 * r₁ ^ 2 < R ^ 2) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ ⊤ u (Metric.ball 0 R)) :
    sqInt r₂ (fun x => (D 0 u x) ^ 2 + (D 1 u x) ^ 2) ≤
      caccioppoliConst r₁ r₂ *
        (sqInt r₁ (fun x => (u x) ^ 2) + sqInt r₁ (fun x => (lap u x) ^ 2)) := by
  have hr₁ : 0 < r₁ := lt_trans hr₂ hlt
  have hU : IsOpen (Metric.ball (0 : Plane) R) := Metric.isOpen_ball
  have hsub₁ : sqSet r₁ ⊆ Metric.ball (0 : Plane) R := sqSet_subset_ball hR0.le hR
  set η : Plane → ℝ := polyCutoff r₁
  have hη_cd : ContDiffOn ℝ ⊤ η (Metric.ball 0 R) := (contDiff_polyCutoff r₁).contDiffOn
  have hu0 : ContDiffOn ℝ ⊤ (D 0 u) (Metric.ball 0 R) := contDiffOn_D hU hu 0
  have hu1 : ContDiffOn ℝ ⊤ (D 1 u) (Metric.ball 0 R) := contDiffOn_D hU hu 1
  have hu00 : ContDiffOn ℝ ⊤ (D 0 (D 0 u)) (Metric.ball 0 R) := contDiffOn_D hU hu0 0
  have hu11 : ContDiffOn ℝ ⊤ (D 1 (D 1 u)) (Metric.ball 0 R) := contDiffOn_D hU hu1 1
  have hη0 : ContDiffOn ℝ ⊤ (D 0 η) (Metric.ball 0 R) := contDiffOn_D hU hη_cd 0
  have hη1 : ContDiffOn ℝ ⊤ (D 1 η) (Metric.ball 0 R) := contDiffOn_D hU hη_cd 1
  -- Integration by parts in the first variable s
  have hibp0 : sqInt r₁ (fun x =>
      2 * η x * D 0 η x * u x * D 0 u x +
      (η x) ^ 2 * (D 0 u x) ^ 2 +
      (η x) ^ 2 * u x * D 0 (D 0 u) x) = 0 := by
    have hline : ∀ t ∈ Set.Icc (-r₁) r₁,
        (∫ s in (-r₁)..r₁,
          (2 * η (coord s t) * D 0 η (coord s t) * u (coord s t) * D 0 u (coord s t) +
           (η (coord s t)) ^ 2 * (D 0 u (coord s t)) ^ 2 +
           (η (coord s t)) ^ 2 * u (coord s t) * D 0 (D 0 u) (coord s t))) = 0 := by
      intro t ht
      let F : ℝ → ℝ := fun s => (η (coord s t)) ^ 2 * u (coord s t) * D 0 u (coord s t)
      let F' : ℝ → ℝ := fun s =>
        2 * η (coord s t) * D 0 η (coord s t) * u (coord s t) * D 0 u (coord s t) +
        (η (coord s t)) ^ 2 * (D 0 u (coord s t)) ^ 2 +
        (η (coord s t)) ^ 2 * u (coord s t) * D 0 (D 0 u) (coord s t)
      have hderiv : ∀ s ∈ Set.uIcc (-r₁) r₁, HasDerivAt F (F' s) s := by
        intro s hs
        rw [Set.uIcc_of_le (by linarith)] at hs
        have hmem : coord s t ∈ Metric.ball (0 : Plane) R := hsub₁ (coord_mem_sqSet hs ht)
        have hdη := hasDerivAt_coord_fst hU hη_cd hmem
        have hdu := hasDerivAt_coord_fst hU hu hmem
        have hdu0 := hasDerivAt_coord_fst hU hu0 hmem
        have hd : HasDerivAt F _ s := ((hdη.pow 2).mul hdu).mul hdu0
        refine hd.congr_deriv ?_
        dsimp only [F']
        simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
        ring
      have hintF' : IntervalIntegrable F' volume (-r₁) r₁ := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith)]
        have hcd : ContDiffOn ℝ ⊤ (fun x =>
            2 * η x * D 0 η x * u x * D 0 u x +
            (η x) ^ 2 * (D 0 u x) ^ 2 +
            (η x) ^ 2 * u x * D 0 (D 0 u) x) (Metric.ball 0 R) :=
          (((((contDiffOn_const.mul hη_cd).mul hη0).mul hu).mul hu0).add
            ((hη_cd.pow 2).mul (hu0.pow 2))).add (((hη_cd.pow 2).mul hu).mul hu00)
        exact hcd.continuousOn.comp
          (continuous_id.smul continuous_const |>.add continuous_const).continuousOn
          fun s hs => hsub₁ (coord_mem_sqSet hs ht)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintF']
      have hF1 : F r₁ = 0 := by
        change ((r₁ ^ 2 - (coord r₁ t 0) ^ 2) * (r₁ ^ 2 - (coord r₁ t 1) ^ 2)) ^ 2 *
          u (coord r₁ t) * D 0 u (coord r₁ t) = 0
        rw [coord_apply_zero]; ring
      have hF2 : F (-r₁) = 0 := by
        change ((r₁ ^ 2 - (coord (-r₁) t 0) ^ 2) * (r₁ ^ 2 - (coord (-r₁) t 1) ^ 2)) ^ 2 *
          u (coord (-r₁) t) * D 0 u (coord (-r₁) t) = 0
        rw [coord_apply_zero]; ring
      rw [hF1, hF2, sub_self]
    have hcont : ContinuousOn (fun x =>
        2 * η x * D 0 η x * u x * D 0 u x +
        (η x) ^ 2 * (D 0 u x) ^ 2 +
        (η x) ^ 2 * u x * D 0 (D 0 u) x) (sqSet r₁) :=
      ((((((contDiffOn_const.mul hη_cd).mul hη0).mul hu).mul hu0).add
        ((hη_cd.pow 2).mul (hu0.pow 2))).add (((hη_cd.pow 2).mul hu).mul hu00)).continuousOn.mono hsub₁
    rw [← sqInt_swap hr₁.le hcont]
    rw [intervalIntegral.integral_of_le (by linarith)]
    calc (∫ t in Set.Ioc (-r₁) r₁, ∫ s in (-r₁)..r₁,
            (2 * η (coord s t) * D 0 η (coord s t) * u (coord s t) * D 0 u (coord s t) +
             (η (coord s t)) ^ 2 * (D 0 u (coord s t)) ^ 2 +
             (η (coord s t)) ^ 2 * u (coord s t) * D 0 (D 0 u) (coord s t)))
        = ∫ t in Set.Ioc (-r₁) r₁, (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioc fun t ht => hline t (Set.Ioc_subset_Icc_self ht)
      _ = 0 := by simp
  -- Integration by parts in the second variable t
  have hibp1 : sqInt r₁ (fun x =>
      2 * η x * D 1 η x * u x * D 1 u x +
      (η x) ^ 2 * (D 1 u x) ^ 2 +
      (η x) ^ 2 * u x * D 1 (D 1 u) x) = 0 := by
    have hline : ∀ s ∈ Set.Icc (-r₁) r₁,
        (∫ t in (-r₁)..r₁,
          (2 * η (coord s t) * D 1 η (coord s t) * u (coord s t) * D 1 u (coord s t) +
           (η (coord s t)) ^ 2 * (D 1 u (coord s t)) ^ 2 +
           (η (coord s t)) ^ 2 * u (coord s t) * D 1 (D 1 u) (coord s t))) = 0 := by
      intro s hs
      let F : ℝ → ℝ := fun t => (η (coord s t)) ^ 2 * u (coord s t) * D 1 u (coord s t)
      let F' : ℝ → ℝ := fun t =>
        2 * η (coord s t) * D 1 η (coord s t) * u (coord s t) * D 1 u (coord s t) +
        (η (coord s t)) ^ 2 * (D 1 u (coord s t)) ^ 2 +
        (η (coord s t)) ^ 2 * u (coord s t) * D 1 (D 1 u) (coord s t)
      have hderiv : ∀ t ∈ Set.uIcc (-r₁) r₁, HasDerivAt F (F' t) t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have hmem : coord s t ∈ Metric.ball (0 : Plane) R := hsub₁ (coord_mem_sqSet hs ht)
        have hdη := hasDerivAt_coord_snd hU hη_cd hmem
        have hdu := hasDerivAt_coord_snd hU hu hmem
        have hdu1 := hasDerivAt_coord_snd hU hu1 hmem
        have hd : HasDerivAt F _ t := ((hdη.pow 2).mul hdu).mul hdu1
        refine hd.congr_deriv ?_
        dsimp only [F']
        simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
        ring
      have hintF' : IntervalIntegrable F' volume (-r₁) r₁ := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith)]
        have hcd : ContDiffOn ℝ ⊤ (fun x =>
            2 * η x * D 1 η x * u x * D 1 u x +
            (η x) ^ 2 * (D 1 u x) ^ 2 +
            (η x) ^ 2 * u x * D 1 (D 1 u) x) (Metric.ball 0 R) :=
          (((((contDiffOn_const.mul hη_cd).mul hη1).mul hu).mul hu1).add
            ((hη_cd.pow 2).mul (hu1.pow 2))).add (((hη_cd.pow 2).mul hu).mul hu11)
        exact hcd.continuousOn.comp
          (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
          fun t ht => hsub₁ (coord_mem_sqSet hs ht)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintF']
      have hF1 : F r₁ = 0 := by
        change ((r₁ ^ 2 - (coord s r₁ 0) ^ 2) * (r₁ ^ 2 - (coord s r₁ 1) ^ 2)) ^ 2 *
          u (coord s r₁) * D 1 u (coord s r₁) = 0
        rw [coord_apply_one]; ring
      have hF2 : F (-r₁) = 0 := by
        change ((r₁ ^ 2 - (coord s (-r₁) 0) ^ 2) * (r₁ ^ 2 - (coord s (-r₁) 1) ^ 2)) ^ 2 *
          u (coord s (-r₁)) * D 1 u (coord s (-r₁)) = 0
        rw [coord_apply_one]; ring
      rw [hF1, hF2, sub_self]
    unfold sqInt
    rw [intervalIntegral.integral_of_le (by linarith)]
    calc (∫ s in Set.Ioc (-r₁) r₁, ∫ t in (-r₁)..r₁,
            (2 * η (coord s t) * D 1 η (coord s t) * u (coord s t) * D 1 u (coord s t) +
             (η (coord s t)) ^ 2 * (D 1 u (coord s t)) ^ 2 +
             (η (coord s t)) ^ 2 * u (coord s t) * D 1 (D 1 u) (coord s t)))
        = ∫ s in Set.Ioc (-r₁) r₁, (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs => hline s (Set.Ioc_subset_Icc_self hs)
      _ = 0 := by simp
  -- Combine both IBP identities and apply pointwise Cauchy-Schwarz / Young
  have hc0 : ContinuousOn (fun x =>
      2 * η x * D 0 η x * u x * D 0 u x +
      (η x) ^ 2 * (D 0 u x) ^ 2 +
      (η x) ^ 2 * u x * D 0 (D 0 u) x) (sqSet r₁) :=
    ((((((contDiffOn_const.mul hη_cd).mul hη0).mul hu).mul hu0).add
      ((hη_cd.pow 2).mul (hu0.pow 2))).add (((hη_cd.pow 2).mul hu).mul hu00)).continuousOn.mono hsub₁
  have hc1 : ContinuousOn (fun x =>
      2 * η x * D 1 η x * u x * D 1 u x +
      (η x) ^ 2 * (D 1 u x) ^ 2 +
      (η x) ^ 2 * u x * D 1 (D 1 u) x) (sqSet r₁) :=
    ((((((contDiffOn_const.mul hη_cd).mul hη1).mul hu).mul hu1).add
      ((hη_cd.pow 2).mul (hu1.pow 2))).add (((hη_cd.pow 2).mul hu).mul hu11)).continuousOn.mono hsub₁
  have hsum0 : sqInt r₁ (fun x =>
      (2 * η x * D 0 η x * u x * D 0 u x + (η x) ^ 2 * (D 0 u x) ^ 2 + (η x) ^ 2 * u x * D 0 (D 0 u) x) +
      (2 * η x * D 1 η x * u x * D 1 u x + (η x) ^ 2 * (D 1 u x) ^ 2 + (η x) ^ 2 * u x * D 1 (D 1 u) x)) = 0 := by
    rw [sqInt_add hr₁.le hc0 hc1, hibp0, hibp1, add_zero]
  have hcu2 : ContinuousOn (fun x => (u x) ^ 2) (sqSet r₁) := (hu.pow 2).continuousOn.mono hsub₁
  have hclap : ContinuousOn (lap u) (sqSet r₁) := by
    have hcd : ContDiffOn ℝ ⊤ (fun x => D 0 (D 0 u) x + D 1 (D 1 u) x) (Metric.ball 0 R) :=
      hu00.add hu11
    have hcongr : lap u = fun x => D 0 (D 0 u) x + D 1 (D 1 u) x := by
      funext x; exact lap_eq_D u x
    rw [hcongr]
    exact hcd.continuousOn.mono hsub₁
  have hclap2 : ContinuousOn (fun x => (lap u x) ^ 2) (sqSet r₁) := hclap.pow 2
  have hcgrad : ContinuousOn (fun x => (D 0 u x) ^ 2 + (D 1 u x) ^ 2) (sqSet r₁) :=
    ((hu0.pow 2).add (hu1.pow 2)).continuousOn.mono hsub₁
  have hcηgrad : ContinuousOn (fun x => (η x) ^ 2 * ((D 0 u x) ^ 2 + (D 1 u x) ^ 2)) (sqSet r₁) :=
    ((hη_cd.pow 2).continuousOn.mono hsub₁).mul hcgrad
  have hcrhs : ContinuousOn (fun x =>
      (r₁ ^ 8 + 32 * r₁ ^ 6) * (u x) ^ 2 + r₁ ^ 8 * (lap u x) ^ 2) (sqSet r₁) :=
    (continuousOn_const.mul hcu2).add (continuousOn_const.mul hclap2)
  have hptwise : ∀ x ∈ sqSet r₁,
      (η x) ^ 2 * ((D 0 u x) ^ 2 + (D 1 u x) ^ 2) ≤
        ((r₁ ^ 8 + 32 * r₁ ^ 6) * (u x) ^ 2 + r₁ ^ 8 * (lap u x) ^ 2) +
        2 * ((2 * η x * D 0 η x * u x * D 0 u x + (η x) ^ 2 * (D 0 u x) ^ 2 +
              (η x) ^ 2 * u x * D 0 (D 0 u) x) +
             (2 * η x * D 1 η x * u x * D 1 u x + (η x) ^ 2 * (D 1 u x) ^ 2 +
              (η x) ^ 2 * u x * D 1 (D 1 u) x)) := by
    rintro x ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    have hs2 : s ^ 2 ≤ r₁ ^ 2 := by nlinarith [hs.1, hs.2]
    have ht2 : t ^ 2 ≤ r₁ ^ 2 := by nlinarith [ht.1, ht.2]
    have hη_val : η (coord s t) = (r₁ ^ 2 - s ^ 2) * (r₁ ^ 2 - t ^ 2) := by
      simp [η, polyCutoff, coord_apply_zero, coord_apply_one]
    have hη0_val : D 0 η (coord s t) = -2 * s * (r₁ ^ 2 - t ^ 2) := by
      simp [η, D0_polyCutoff, coord_apply_zero, coord_apply_one]
    have hη1_val : D 1 η (coord s t) = (r₁ ^ 2 - s ^ 2) * (-2 * t) := by
      simp [η, D1_polyCutoff, coord_apply_zero, coord_apply_one]
    have hη_nonneg : 0 ≤ η (coord s t) := by
      rw [hη_val]; nlinarith
    have hη_le : η (coord s t) ≤ r₁ ^ 4 := by
      rw [hη_val]; nlinarith [sq_nonneg s, sq_nonneg t]
    have hη2_le : (η (coord s t)) ^ 2 ≤ r₁ ^ 8 := by
      nlinarith [hη_nonneg, hη_le]
    have hη0_sq : (D 0 η (coord s t)) ^ 2 ≤ 4 * r₁ ^ 6 := by
      rw [hη0_val]
      have h1 : (r₁ ^ 2 - t ^ 2) ^ 2 ≤ r₁ ^ 4 := by nlinarith [sq_nonneg t]
      have h2 : (-2 * s * (r₁ ^ 2 - t ^ 2)) ^ 2 = 4 * s ^ 2 * (r₁ ^ 2 - t ^ 2) ^ 2 := by ring
      rw [h2]
      nlinarith [sq_nonneg s, sq_nonneg (r₁ ^ 2 - t ^ 2)]
    have hη1_sq : (D 1 η (coord s t)) ^ 2 ≤ 4 * r₁ ^ 6 := by
      rw [hη1_val]
      have h1 : (r₁ ^ 2 - s ^ 2) ^ 2 ≤ r₁ ^ 4 := by nlinarith [sq_nonneg s]
      have h2 : ((r₁ ^ 2 - s ^ 2) * (-2 * t)) ^ 2 = 4 * t ^ 2 * (r₁ ^ 2 - s ^ 2) ^ 2 := by ring
      rw [h2]
      nlinarith [sq_nonneg t, sq_nonneg (r₁ ^ 2 - s ^ 2)]
    have hlap : lap u (coord s t) = D 0 (D 0 u) (coord s t) + D 1 (D 1 u) (coord s t) :=
      lap_eq_D u (coord s t)
    set E := η (coord s t)
    set E0 := D 0 η (coord s t)
    set E1 := D 1 η (coord s t)
    set U := u (coord s t)
    set U0 := D 0 u (coord s t)
    set U1 := D 1 u (coord s t)
    set L0 := D 0 (D 0 u) (coord s t)
    set L1 := D 1 (D 1 u) (coord s t)
    have h1 : 0 ≤ (E * U0 + 2 * E0 * U) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (E * U1 + 2 * E1 * U) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ E ^ 2 * (U + (L0 + L1)) ^ 2 := mul_nonneg (sq_nonneg E) (sq_nonneg _)
    have h4 : E ^ 2 * U ^ 2 ≤ r₁ ^ 8 * U ^ 2 := mul_le_mul_of_nonneg_right hη2_le (sq_nonneg U)
    have h5 : E ^ 2 * (L0 + L1) ^ 2 ≤ r₁ ^ 8 * (L0 + L1) ^ 2 :=
      mul_le_mul_of_nonneg_right hη2_le (sq_nonneg _)
    have h6 : 4 * (E0 ^ 2 + E1 ^ 2) * U ^ 2 ≤ 32 * r₁ ^ 6 * U ^ 2 := by
      nlinarith only [hη0_sq, hη1_sq, sq_nonneg U]
    have h_alg :
        (r₁ ^ 8 + 32 * r₁ ^ 6) * U ^ 2 + r₁ ^ 8 * (L0 + L1) ^ 2 +
        2 * ((2 * E * E0 * U * U0 + E ^ 2 * U0 ^ 2 + E ^ 2 * U * L0) +
             (2 * E * E1 * U * U1 + E ^ 2 * U1 ^ 2 + E ^ 2 * U * L1)) -
        E ^ 2 * (U0 ^ 2 + U1 ^ 2) =
        (E * U0 + 2 * E0 * U) ^ 2 + (E * U1 + 2 * E1 * U) ^ 2 +
        E ^ 2 * (U + (L0 + L1)) ^ 2 +
        (r₁ ^ 8 * U ^ 2 - E ^ 2 * U ^ 2) +
        (r₁ ^ 8 * (L0 + L1) ^ 2 - E ^ 2 * (L0 + L1) ^ 2) +
        (32 * r₁ ^ 6 * U ^ 2 - 4 * (E0 ^ 2 + E1 ^ 2) * U ^ 2) := by ring
    rw [hlap]
    linarith only [h1, h2, h3, h4, h5, h6, h_alg]
  have hint_bound : sqInt r₁ (fun x => (η x) ^ 2 * ((D 0 u x) ^ 2 + (D 1 u x) ^ 2)) ≤
      (r₁ ^ 8 + 32 * r₁ ^ 6) * sqInt r₁ (fun x => (u x) ^ 2) +
      r₁ ^ 8 * sqInt r₁ (fun x => (lap u x) ^ 2) := by
    have hc_sum : ContinuousOn (fun x =>
        (2 * η x * D 0 η x * u x * D 0 u x + (η x) ^ 2 * (D 0 u x) ^ 2 + (η x) ^ 2 * u x * D 0 (D 0 u) x) +
        (2 * η x * D 1 η x * u x * D 1 u x + (η x) ^ 2 * (D 1 u x) ^ 2 + (η x) ^ 2 * u x * D 1 (D 1 u) x))
        (sqSet r₁) := hc0.add hc1
    have hc_2sum : ContinuousOn (fun x =>
        2 * ((2 * η x * D 0 η x * u x * D 0 u x + (η x) ^ 2 * (D 0 u x) ^ 2 + (η x) ^ 2 * u x * D 0 (D 0 u) x) +
             (2 * η x * D 1 η x * u x * D 1 u x + (η x) ^ 2 * (D 1 u x) ^ 2 + (η x) ^ 2 * u x * D 1 (D 1 u) x)))
        (sqSet r₁) := continuousOn_const.mul hc_sum
    have hc_rhs_add : ContinuousOn (fun x =>
        ((r₁ ^ 8 + 32 * r₁ ^ 6) * (u x) ^ 2 + r₁ ^ 8 * (lap u x) ^ 2) +
        2 * ((2 * η x * D 0 η x * u x * D 0 u x + (η x) ^ 2 * (D 0 u x) ^ 2 + (η x) ^ 2 * u x * D 0 (D 0 u) x) +
             (2 * η x * D 1 η x * u x * D 1 u x + (η x) ^ 2 * (D 1 u x) ^ 2 + (η x) ^ 2 * u x * D 1 (D 1 u) x)))
        (sqSet r₁) := hcrhs.add hc_2sum
    have hle := sqInt_mono hr₁.le hcηgrad hc_rhs_add hptwise
    have hc_u2_m : ContinuousOn (fun x => (r₁ ^ 8 + 32 * r₁ ^ 6) * (u x) ^ 2) (sqSet r₁) :=
      continuousOn_const.mul hcu2
    have hc_lap2_m : ContinuousOn (fun x => r₁ ^ 8 * (lap u x) ^ 2) (sqSet r₁) :=
      continuousOn_const.mul hclap2
    rw [sqInt_add hr₁.le hcrhs hc_2sum,
      sqInt_const_mul hr₁.le 2 hc_sum, hsum0, mul_zero, add_zero,
      sqInt_add hr₁.le hc_u2_m hc_lap2_m,
      sqInt_const_mul hr₁.le _ hcu2, sqInt_const_mul hr₁.le _ hclap2] at hle
    exact hle
  -- Lower bound η^2 on sqSet r₂
  have hlow : (r₁ ^ 2 - r₂ ^ 2) ^ 4 * sqInt r₂ (fun x => (D 0 u x) ^ 2 + (D 1 u x) ^ 2) ≤
      sqInt r₁ (fun x => (η x) ^ 2 * ((D 0 u x) ^ 2 + (D 1 u x) ^ 2)) := by
    have hmono1 : sqInt r₂ (fun x => (r₁ ^ 2 - r₂ ^ 2) ^ 4 * ((D 0 u x) ^ 2 + (D 1 u x) ^ 2)) ≤
        sqInt r₂ (fun x => (η x) ^ 2 * ((D 0 u x) ^ 2 + (D 1 u x) ^ 2)) := by
      refine sqInt_mono hr₂.le
        (continuousOn_const.mul (hcgrad.mono (sqSet_mono hlt.le)))
        (hcηgrad.mono (sqSet_mono hlt.le)) ?_
      rintro x ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      have hs2 : s ^ 2 ≤ r₂ ^ 2 := by nlinarith [hs.1, hs.2]
      have ht2 : t ^ 2 ≤ r₂ ^ 2 := by nlinarith [ht.1, ht.2]
      have hdiff : 0 ≤ r₁ ^ 2 - r₂ ^ 2 := by nlinarith
      have hη_ge : (r₁ ^ 2 - r₂ ^ 2) ^ 2 ≤ η (coord s t) := by
        simp only [η, polyCutoff, coord_apply_zero, coord_apply_one]
        nlinarith
      have hη2_ge : (r₁ ^ 2 - r₂ ^ 2) ^ 4 ≤ (η (coord s t)) ^ 2 := by
        nlinarith [sq_nonneg (r₁ ^ 2 - r₂ ^ 2)]
      exact mul_le_mul_of_nonneg_right hη2_ge (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hmono2 : sqInt r₂ (fun x => (η x) ^ 2 * ((D 0 u x) ^ 2 + (D 1 u x) ^ 2)) ≤
        sqInt r₁ (fun x => (η x) ^ 2 * ((D 0 u x) ^ 2 + (D 1 u x) ^ 2)) :=
      sqInt_mono_radius hr₂.le hlt.le hcηgrad fun x _ =>
        mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [← sqInt_const_mul hr₂.le _ (hcgrad.mono (sqSet_mono hlt.le))]
    exact le_trans hmono1 hmono2
  have hlap_nn : 0 ≤ sqInt r₁ (fun x => (lap u x) ^ 2) :=
    sqInt_nonneg hr₁.le hclap2 fun _ _ => sq_nonneg _
  have hden_pos : 0 < (r₁ ^ 2 - r₂ ^ 2) ^ 4 := by
    have : 0 < r₁ ^ 2 - r₂ ^ 2 := by nlinarith
    positivity
  have hcomb : (r₁ ^ 2 - r₂ ^ 2) ^ 4 * sqInt r₂ (fun x => (D 0 u x) ^ 2 + (D 1 u x) ^ 2) ≤
      (r₁ ^ 8 + 32 * r₁ ^ 6) *
        (sqInt r₁ (fun x => (u x) ^ 2) + sqInt r₁ (fun x => (lap u x) ^ 2)) := by
    have h32 : 0 ≤ 32 * r₁ ^ 6 := by positivity
    nlinarith only [hlow, hint_bound, hlap_nn, h32]
  unfold caccioppoliConst
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos, mul_comm]
  exact hcomb

end Caccioppoli

section EnergyInduction

private noncomputable def energyLevel (m : ℕ) (r : ℝ) (G : Plane → ℝ) : ℝ :=
  ∑ p ∈ Finset.range (m + 1), sqInt r (fun x => (Dpq p (m - p) G x) ^ 2)

private noncomputable def energyTotal (m : ℕ) (r : ℝ) (G : Plane → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), energyLevel k r G

private lemma energyLevel_nonneg {m : ℕ} {r R : ℝ} (hr : 0 ≤ r) (hR0 : 0 < R)
    (hR : 2 * r ^ 2 < R ^ 2) {G : Plane → ℝ}
    (hG : ContDiffOn ℝ ⊤ G (Metric.ball 0 R)) :
    0 ≤ energyLevel m r G := by
  refine Finset.sum_nonneg fun p _ => ?_
  have hc : ContinuousOn (fun x => (Dpq p (m - p) G x) ^ 2) (sqSet r) :=
    ((contDiffOn_Dpq Metric.isOpen_ball hG p (m - p)).pow 2).continuousOn.mono
      (sqSet_subset_ball hR0.le hR)
  exact sqInt_nonneg hr hc fun _ _ => sq_nonneg _

private lemma energyTotal_mono_radius {m : ℕ} {r₂ r₁ R : ℝ} (hr₂ : 0 ≤ r₂) (hle : r₂ ≤ r₁)
    (hR0 : 0 < R) (hR : 2 * r₁ ^ 2 < R ^ 2) {G : Plane → ℝ}
    (hG : ContDiffOn ℝ ⊤ G (Metric.ball 0 R)) :
    energyTotal m r₂ G ≤ energyTotal m r₁ G := by
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun p _ => ?_
  have hc : ContinuousOn (fun x => (Dpq p (k - p) G x) ^ 2) (sqSet r₁) :=
    ((contDiffOn_Dpq Metric.isOpen_ball hG p (k - p)).pow 2).continuousOn.mono
      (sqSet_subset_ball hR0.le hR)
  exact sqInt_mono_radius hr₂ hle hc fun _ _ => sq_nonneg _

private lemma Dpq_sq_le_sum_total {m p q : ℕ} (hpq : p + q ≤ m) (G : Plane → ℝ) (x : Plane) :
    (Dpq p q G x) ^ 2 ≤
      ∑ k ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (k + 1), (Dpq a (k - a) G x) ^ 2 := by
  have hk_mem : p + q ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have ha_mem : p ∈ Finset.range (p + q + 1) := Finset.mem_range.mpr (by omega)
  have h1 : (Dpq p q G x) ^ 2 ≤ ∑ a ∈ Finset.range (p + q + 1), (Dpq a (p + q - a) G x) ^ 2 := by
    have hsub : p + q - p = q := by omega
    calc (Dpq p q G x) ^ 2 = (Dpq p (p + q - p) G x) ^ 2 := by rw [hsub]
      _ ≤ ∑ a ∈ Finset.range (p + q + 1), (Dpq a (p + q - a) G x) ^ 2 :=
        Finset.single_le_sum (f := fun a => (Dpq a (p + q - a) G x) ^ 2)
          (fun _ _ => sq_nonneg _) ha_mem
  have h2 : (∑ a ∈ Finset.range (p + q + 1), (Dpq a (p + q - a) G x) ^ 2) ≤
      ∑ k ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (k + 1), (Dpq a (k - a) G x) ^ 2 :=
    Finset.single_le_sum
      (f := fun k => ∑ a ∈ Finset.range (k + 1), (Dpq a (k - a) G x) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hk_mem
  exact le_trans h1 h2

private lemma sqInt_Dpq_le_energyTotal {m p q : ℕ} (hpq : p + q ≤ m)
    {r R : ℝ} (hr : 0 ≤ r) (hR0 : 0 < R) (hR : 2 * r ^ 2 < R ^ 2)
    {G : Plane → ℝ} (hG : ContDiffOn ℝ ⊤ G (Metric.ball 0 R)) :
    sqInt r (fun x => (Dpq p q G x) ^ 2) ≤ energyTotal m r G := by
  have hU := Metric.isOpen_ball (x := (0 : Plane)) (ε := R)
  have hsub := sqSet_subset_ball hR0.le hR
  have hk_mem : p + q ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have ha_mem : p ∈ Finset.range (p + q + 1) := Finset.mem_range.mpr (by omega)
  have hsub_pq : p + q - p = q := by omega
  have h1 : sqInt r (fun x => (Dpq p q G x) ^ 2) ≤ energyLevel (p + q) r G := by
    unfold energyLevel
    calc sqInt r (fun x => (Dpq p q G x) ^ 2)
        = sqInt r (fun x => (Dpq p (p + q - p) G x) ^ 2) := by rw [hsub_pq]
      _ ≤ ∑ a ∈ Finset.range (p + q + 1), sqInt r (fun x => (Dpq a (p + q - a) G x) ^ 2) :=
        Finset.single_le_sum
          (f := fun a => sqInt r (fun x => (Dpq a (p + q - a) G x) ^ 2))
          (fun a _ => sqInt_nonneg hr
            (((contDiffOn_Dpq hU hG a (p + q - a)).pow 2).continuousOn.mono hsub)
            fun _ _ => sq_nonneg _)
          ha_mem
  have h2 : energyLevel (p + q) r G ≤ energyTotal m r G :=
    Finset.single_le_sum (f := fun k => energyLevel k r G)
      (fun _ _ => energyLevel_nonneg hr hR0 hR hG) hk_mem
  exact le_trans h1 h2

private lemma leibniz_sq_bound {U : Set Plane} (hU : IsOpen U) {W G : Plane → ℝ}
    (hW : ContDiffOn ℝ ⊤ W U) (hG : ContDiffOn ℝ ⊤ G U)
    {m p q : ℕ} (hpq : p + q = m) {M : ℝ} (hM : 0 ≤ M)
    {x : Plane} (hx : x ∈ U)
    (hWbd : ∀ p₁ q₁ : ℕ, p₁ + q₁ ≤ m → |Dpq p₁ q₁ W x| ≤ M) :
    (Dpq p q (fun y => W y * G y) x) ^ 2 ≤
      ((m + 1 : ℝ) ^ 4 * (2 : ℝ) ^ (4 * m) * M ^ 2) *
        ∑ k ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (k + 1), (Dpq a (k - a) G x) ^ 2 := by
  rw [Dpq_mul hU hW hG p q hx]
  set S : ℝ := ∑ k ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (k + 1), (Dpq a (k - a) G x) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Finset.sum_product']
  set P := Finset.range (p + 1) ×ˢ Finset.range (q + 1)
  have hcs : (∑ ij ∈ P, (Nat.choose p ij.1 : ℝ) * (Nat.choose q ij.2 : ℝ) *
        Dpq ij.1 ij.2 W x * Dpq (p - ij.1) (q - ij.2) G x) ^ 2 ≤
      (P.card : ℝ) * ∑ ij ∈ P, ((Nat.choose p ij.1 : ℝ) * (Nat.choose q ij.2 : ℝ) *
        Dpq ij.1 ij.2 W x * Dpq (p - ij.1) (q - ij.2) G x) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard_le : (P.card : ℝ) ≤ (m + 1 : ℝ) ^ 2 := by
    simp only [P, Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hp : (p : ℝ) ≤ m := by exact_mod_cast (by omega : p ≤ m)
    have hq : (q : ℝ) ≤ m := by exact_mod_cast (by omega : q ≤ m)
    nlinarith
  have hterm_le : ∀ ij ∈ P,
      ((Nat.choose p ij.1 : ℝ) * (Nat.choose q ij.2 : ℝ) *
        Dpq ij.1 ij.2 W x * Dpq (p - ij.1) (q - ij.2) G x) ^ 2 ≤
      ((2 : ℝ) ^ (4 * m) * M ^ 2) * S := by
    intro ij hij
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    have hch1 : (Nat.choose p ij.1 : ℝ) ≤ (2 : ℝ) ^ m := by
      have h1 : Nat.choose p ij.1 ≤ 2 ^ p := Nat.choose_le_two_pow p ij.1
      have h2 : 2 ^ p ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast le_trans h1 h2
    have hch2 : (Nat.choose q ij.2 : ℝ) ≤ (2 : ℝ) ^ m := by
      have h1 : Nat.choose q ij.2 ≤ 2 ^ q := Nat.choose_le_two_pow q ij.2
      have h2 : 2 ^ q ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast le_trans h1 h2
    have hW1 : |Dpq ij.1 ij.2 W x| ≤ M := hWbd ij.1 ij.2 (by omega)
    have hcoeff : ((Nat.choose p ij.1 : ℝ) * (Nat.choose q ij.2 : ℝ) * Dpq ij.1 ij.2 W x) ^ 2 ≤
        (2 : ℝ) ^ (4 * m) * M ^ 2 := by
      have h1 : (Nat.choose p ij.1 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose p ij.1)]
      have h2 : (Nat.choose q ij.2 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose q ij.2)]
      have h3 : (Dpq ij.1 ij.2 W x) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (Dpq ij.1 ij.2 W x)]
      have hpow : ((2 : ℝ) ^ m) ^ 2 * ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (4 * m) := by
        rw [← pow_mul, ← pow_add]
        congr 1; omega
      calc ((Nat.choose p ij.1 : ℝ) * (Nat.choose q ij.2 : ℝ) * Dpq ij.1 ij.2 W x) ^ 2
          = (Nat.choose p ij.1 : ℝ) ^ 2 * (Nat.choose q ij.2 : ℝ) ^ 2 * (Dpq ij.1 ij.2 W x) ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ m) ^ 2 * ((2 : ℝ) ^ m) ^ 2 * M ^ 2 := by
            have h12 : (Nat.choose p ij.1 : ℝ) ^ 2 * (Nat.choose q ij.2 : ℝ) ^ 2 ≤
                ((2 : ℝ) ^ m) ^ 2 * ((2 : ℝ) ^ m) ^ 2 :=
              mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
            exact mul_le_mul h12 h3 (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = (2 : ℝ) ^ (4 * m) * M ^ 2 := by rw [hpow]
    have hG_le : (Dpq (p - ij.1) (q - ij.2) G x) ^ 2 ≤ S :=
      Dpq_sq_le_sum_total (by omega) G x
    calc ((Nat.choose p ij.1 : ℝ) * (Nat.choose q ij.2 : ℝ) *
            Dpq ij.1 ij.2 W x * Dpq (p - ij.1) (q - ij.2) G x) ^ 2
        = ((Nat.choose p ij.1 : ℝ) * (Nat.choose q ij.2 : ℝ) * Dpq ij.1 ij.2 W x) ^ 2 *
            (Dpq (p - ij.1) (q - ij.2) G x) ^ 2 := by ring
      _ ≤ ((2 : ℝ) ^ (4 * m) * M ^ 2) * S :=
          mul_le_mul hcoeff hG_le (sq_nonneg _) (by positivity)
  have hsum_le : (∑ ij ∈ P, ((Nat.choose p ij.1 : ℝ) * (Nat.choose q ij.2 : ℝ) *
        Dpq ij.1 ij.2 W x * Dpq (p - ij.1) (q - ij.2) G x) ^ 2) ≤
      (P.card : ℝ) * (((2 : ℝ) ^ (4 * m) * M ^ 2) * S) := by
    calc _ ≤ ∑ _ij ∈ P, (((2 : ℝ) ^ (4 * m) * M ^ 2) * S) := Finset.sum_le_sum hterm_le
      _ = (P.card : ℝ) * (((2 : ℝ) ^ (4 * m) * M ^ 2) * S) := by simp
  calc (∑ ij ∈ P, (Nat.choose p ij.1 : ℝ) * (Nat.choose q ij.2 : ℝ) *
          Dpq ij.1 ij.2 W x * Dpq (p - ij.1) (q - ij.2) G x) ^ 2
      ≤ (P.card : ℝ) * ((P.card : ℝ) * (((2 : ℝ) ^ (4 * m) * M ^ 2) * S)) :=
        le_trans hcs (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
    _ = ((P.card : ℝ) ^ 2) * ((2 : ℝ) ^ (4 * m) * M ^ 2) * S := by ring
    _ ≤ ((m + 1 : ℝ) ^ 2) ^ 2 * ((2 : ℝ) ^ (4 * m) * M ^ 2) * S := by
        have hsq : (P.card : ℝ) ^ 2 ≤ ((m + 1 : ℝ) ^ 2) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsq (by positivity)) hS_nn
    _ = ((m + 1 : ℝ) ^ 4 * (2 : ℝ) ^ (4 * m) * M ^ 2) * S := by ring

private lemma energyTotal_step {m : ℕ} {r₁ r₂ R M : ℝ} (hr₂ : 0 < r₂) (hlt : r₂ < r₁)
    (hR0 : 0 < R) (hR : 2 * r₁ ^ 2 < R ^ 2) (hM : 0 ≤ M)
    {W G : Plane → ℝ}
    (hW : ContDiffOn ℝ ⊤ W (Metric.ball 0 R)) (hG : ContDiffOn ℝ ⊤ G (Metric.ball 0 R))
    (hpde : ∀ x ∈ Metric.ball 0 R, lap G x + W x * G x = 0)
    (hWbd : ∀ p₁ q₁ : ℕ, p₁ + q₁ ≤ m → ∀ x ∈ sqSet r₁, |Dpq p₁ q₁ W x| ≤ M) :
    energyTotal (m + 1) r₂ G ≤
      (1 + caccioppoliConst r₁ r₂ * (1 + (m + 1 : ℝ) ^ 5 * (2 : ℝ) ^ (4 * m) * M ^ 2)) *
        energyTotal m r₁ G := by
  have hr₁ : 0 < r₁ := lt_trans hr₂ hlt
  have hU : IsOpen (Metric.ball (0 : Plane) R) := Metric.isOpen_ball
  have hsub₁ : sqSet r₁ ⊆ Metric.ball 0 R := sqSet_subset_ball hR0.le hR
  have hsub₂ : sqSet r₂ ⊆ Metric.ball 0 R := Set.Subset.trans (sqSet_mono hlt.le) hsub₁
  have hsplit_tot : energyTotal (m + 1) r₂ G = energyTotal m r₂ G + energyLevel (m + 1) r₂ G := by
    unfold energyTotal
    rw [Finset.sum_range_succ]
  rw [hsplit_tot]
  have htot_mono : energyTotal m r₂ G ≤ energyTotal m r₁ G :=
    energyTotal_mono_radius hr₂.le hlt.le hR0 hR hG
  have hgrad_le : energyLevel (m + 1) r₂ G ≤
      ∑ p ∈ Finset.range (m + 1),
        sqInt r₂ (fun x => (D 0 (Dpq p (m - p) G) x) ^ 2 + (D 1 (Dpq p (m - p) G) x) ^ 2) := by
    unfold energyLevel
    rw [Finset.sum_range_succ']
    have h0_eq : sqInt r₂ (fun x => (Dpq 0 (m + 1 - 0) G x) ^ 2) =
        sqInt r₂ (fun x => (D 1 (Dpq 0 (m - 0) G) x) ^ 2) := by
      refine sqInt_congr hr₂.le
        (((contDiffOn_Dpq hU hG 0 (m + 1)).pow 2).continuousOn.mono hsub₂)
        (((contDiffOn_D hU (contDiffOn_Dpq hU hG 0 m) 1).pow 2).continuousOn.mono hsub₂)
        fun x hx => ?_
      simp [D1_Dpq hU hG 0 m (hsub₂ hx)]
    have h0_le : sqInt r₂ (fun x => (Dpq 0 (m + 1 - 0) G x) ^ 2) ≤
        ∑ p ∈ Finset.range (m + 1), sqInt r₂ (fun x => (D 1 (Dpq p (m - p) G) x) ^ 2) := by
      rw [h0_eq]
      exact Finset.single_le_sum
        (f := fun p => sqInt r₂ (fun x => (D 1 (Dpq p (m - p) G) x) ^ 2))
        (fun p _ => sqInt_nonneg hr₂.le
          (((contDiffOn_D hU (contDiffOn_Dpq hU hG p (m - p)) 1).pow 2).continuousOn.mono hsub₂)
          fun _ _ => sq_nonneg _)
        (Finset.mem_range.mpr (Nat.zero_lt_succ m))
    have hsucc_eq : (∑ p ∈ Finset.range (m + 1), sqInt r₂ (fun x => (Dpq (p + 1) (m + 1 - (p + 1)) G x) ^ 2)) =
        ∑ p ∈ Finset.range (m + 1), sqInt r₂ (fun x => (D 0 (Dpq p (m - p) G) x) ^ 2) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Nat.succ_sub_succ_eq_sub, ← D0_Dpq]
    have hcomb_eq : (∑ p ∈ Finset.range (m + 1), sqInt r₂ (fun x => (D 0 (Dpq p (m - p) G) x) ^ 2)) +
        (∑ p ∈ Finset.range (m + 1), sqInt r₂ (fun x => (D 1 (Dpq p (m - p) G) x) ^ 2)) =
        ∑ p ∈ Finset.range (m + 1),
          sqInt r₂ (fun x => (D 0 (Dpq p (m - p) G) x) ^ 2 + (D 1 (Dpq p (m - p) G) x) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      exact (sqInt_add hr₂.le
        (((contDiffOn_D hU (contDiffOn_Dpq hU hG p (m - p)) 0).pow 2).continuousOn.mono hsub₂)
        (((contDiffOn_D hU (contDiffOn_Dpq hU hG p (m - p)) 1).pow 2).continuousOn.mono hsub₂)).symm
    linarith
  have hcac_sum : (∑ p ∈ Finset.range (m + 1),
        sqInt r₂ (fun x => (D 0 (Dpq p (m - p) G) x) ^ 2 + (D 1 (Dpq p (m - p) G) x) ^ 2)) ≤
      caccioppoliConst r₁ r₂ *
        (energyLevel m r₁ G + ∑ p ∈ Finset.range (m + 1),
          sqInt r₁ (fun x => (lap (Dpq p (m - p) G) x) ^ 2)) := by
    calc _ ≤ ∑ p ∈ Finset.range (m + 1),
          caccioppoliConst r₁ r₂ *
            (sqInt r₁ (fun x => (Dpq p (m - p) G x) ^ 2) +
             sqInt r₁ (fun x => (lap (Dpq p (m - p) G) x) ^ 2)) :=
          Finset.sum_le_sum fun p _ =>
            caccioppoli_sq hr₂ hlt hR0 hR (contDiffOn_Dpq hU hG p (m - p))
      _ = caccioppoliConst r₁ r₂ *
            (∑ p ∈ Finset.range (m + 1),
              (sqInt r₁ (fun x => (Dpq p (m - p) G x) ^ 2) +
               sqInt r₁ (fun x => (lap (Dpq p (m - p) G) x) ^ 2))) := by
          rw [Finset.mul_sum]
      _ = caccioppoliConst r₁ r₂ *
            (energyLevel m r₁ G + ∑ p ∈ Finset.range (m + 1),
              sqInt r₁ (fun x => (lap (Dpq p (m - p) G) x) ^ 2)) := by
          rw [Finset.sum_add_distrib]; rfl
  have hlap_eq : Set.EqOn (lap G) (fun y => -(W y * G y)) (Metric.ball 0 R) := by
    intro x hx; linarith [hpde x hx]
  have hlap_term : ∀ p ∈ Finset.range (m + 1),
      sqInt r₁ (fun x => (lap (Dpq p (m - p) G) x) ^ 2) ≤
        ((m + 1 : ℝ) ^ 4 * (2 : ℝ) ^ (4 * m) * M ^ 2) * energyTotal m r₁ G := by
    intro p hp
    rw [Finset.mem_range] at hp
    have hpm : p + (m - p) = m := by omega
    have hc_lap : ContinuousOn (fun x => (lap (Dpq p (m - p) G) x) ^ 2) (sqSet r₁) := by
      have hcd : ContDiffOn ℝ ⊤ (fun x => D 0 (D 0 (Dpq p (m - p) G)) x + D 1 (D 1 (Dpq p (m - p) G)) x)
          (Metric.ball 0 R) :=
        (contDiffOn_D hU (contDiffOn_D hU (contDiffOn_Dpq hU hG p (m - p)) 0) 0).add
          (contDiffOn_D hU (contDiffOn_D hU (contDiffOn_Dpq hU hG p (m - p)) 1) 1)
      have heq : (fun x => (lap (Dpq p (m - p) G) x) ^ 2) =
          fun x => (D 0 (D 0 (Dpq p (m - p) G)) x + D 1 (D 1 (Dpq p (m - p) G)) x) ^ 2 := by
        funext x; rw [lap_eq_D]
      rw [heq]
      exact (hcd.pow 2).continuousOn.mono hsub₁
    have hc_tot : ContinuousOn (fun x =>
        ∑ k ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (k + 1), (Dpq a (k - a) G x) ^ 2) (sqSet r₁) :=
      continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun a _ =>
        ((contDiffOn_Dpq hU hG a (k - a)).pow 2).continuousOn.mono hsub₁
    have hc_rhs : ContinuousOn (fun x =>
        ((m + 1 : ℝ) ^ 4 * (2 : ℝ) ^ (4 * m) * M ^ 2) *
          ∑ k ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (k + 1), (Dpq a (k - a) G x) ^ 2)
        (sqSet r₁) := continuousOn_const.mul hc_tot
    have hpt : ∀ x ∈ sqSet r₁,
        (lap (Dpq p (m - p) G) x) ^ 2 ≤
          ((m + 1 : ℝ) ^ 4 * (2 : ℝ) ^ (4 * m) * M ^ 2) *
            ∑ k ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (k + 1), (Dpq a (k - a) G x) ^ 2 := by
      intro x hx
      have hxB : x ∈ Metric.ball (0 : Plane) R := hsub₁ hx
      have heq1 : lap (Dpq p (m - p) G) x = -Dpq p (m - p) (fun y => W y * G y) x := by
        rw [← Dpq_lap_comm hU hG p (m - p) hxB,
          Dpq_congr_of_eqOn hU hlap_eq p (m - p) hxB, Dpq_neg hU p (m - p) hxB]
      rw [heq1, neg_sq]
      exact leibniz_sq_bound hU hW hG hpm hM hxB fun p₁ q₁ hle => hWbd p₁ q₁ hle x hx
    have hmon := sqInt_mono hr₁.le hc_lap hc_rhs hpt
    rw [sqInt_const_mul hr₁.le _ hc_tot] at hmon
    have htot_eq : sqInt r₁ (fun x =>
        ∑ k ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (k + 1), (Dpq a (k - a) G x) ^ 2) =
        energyTotal m r₁ G := by
      rw [sqInt_sum _ hr₁.le fun k _ => continuousOn_finsetSum _ fun a _ =>
        ((contDiffOn_Dpq hU hG a (k - a)).pow 2).continuousOn.mono hsub₁]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact sqInt_sum _ hr₁.le fun a _ =>
        ((contDiffOn_Dpq hU hG a (k - a)).pow 2).continuousOn.mono hsub₁
    rw [htot_eq] at hmon
    exact hmon
  have hlap_sum : (∑ p ∈ Finset.range (m + 1), sqInt r₁ (fun x => (lap (Dpq p (m - p) G) x) ^ 2)) ≤
      ((m + 1 : ℝ) ^ 5 * (2 : ℝ) ^ (4 * m) * M ^ 2) * energyTotal m r₁ G := by
    calc _ ≤ ∑ _p ∈ Finset.range (m + 1),
          (((m + 1 : ℝ) ^ 4 * (2 : ℝ) ^ (4 * m) * M ^ 2) * energyTotal m r₁ G) :=
        Finset.sum_le_sum hlap_term
      _ = ((m + 1 : ℝ) ^ 5 * (2 : ℝ) ^ (4 * m) * M ^ 2) * energyTotal m r₁ G := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
  have hlev_le : energyLevel m r₁ G ≤ energyTotal m r₁ G := by
    unfold energyTotal
    exact Finset.single_le_sum (f := fun k => energyLevel k r₁ G)
      (fun _ _ => energyLevel_nonneg hr₁.le hR0 hR hG)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hcac_pos : 0 < caccioppoliConst r₁ r₂ := caccioppoliConst_pos hr₂ hlt
  have hstep2 : energyLevel (m + 1) r₂ G ≤
      caccioppoliConst r₁ r₂ * (1 + (m + 1 : ℝ) ^ 5 * (2 : ℝ) ^ (4 * m) * M ^ 2) *
        energyTotal m r₁ G := by
    have h1 := le_trans hgrad_le hcac_sum
    have h2 : energyLevel m r₁ G +
        ∑ p ∈ Finset.range (m + 1), sqInt r₁ (fun x => (lap (Dpq p (m - p) G) x) ^ 2) ≤
        (1 + (m + 1 : ℝ) ^ 5 * (2 : ℝ) ^ (4 * m) * M ^ 2) * energyTotal m r₁ G := by
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hcac_pos.le
    linarith
  linarith

private lemma energyTotal_induction {R M : ℝ} (hR0 : 0 < R) (hM : 0 ≤ M) :
    ∀ (k : ℕ) (r₁ r₂ : ℝ), 0 < r₂ → r₂ < r₁ → 2 * r₁ ^ 2 < R ^ 2 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (W G : Plane → ℝ),
          ContDiffOn ℝ ⊤ W (Metric.ball 0 R) →
          ContDiffOn ℝ ⊤ G (Metric.ball 0 R) →
          (∀ x ∈ Metric.ball 0 R, lap G x + W x * G x = 0) →
          (∀ p₁ q₁ : ℕ, p₁ + q₁ ≤ k → ∀ x ∈ sqSet r₁, |Dpq p₁ q₁ W x| ≤ M) →
          energyTotal k r₂ G ≤ C * energyTotal 0 r₁ G := by
  intro k
  induction k with
  | zero =>
    intro r₁ r₂ hr₂ hlt hR
    refine ⟨1, one_pos, fun W G _ hG _ _ => ?_⟩
    rw [one_mul]
    exact energyTotal_mono_radius hr₂.le hlt.le hR0 hR hG
  | succ k ih =>
    intro r₁ r₂ hr₂ hlt hR
    let r_mid : ℝ := (r₁ + r₂) / 2
    have hrm_gt : r₂ < r_mid := by dsimp only [r_mid]; linarith
    have hrm_lt : r_mid < r₁ := by dsimp only [r_mid]; linarith
    have hrm_pos : 0 < r_mid := lt_trans hr₂ hrm_gt
    have hrm_R : 2 * r_mid ^ 2 < R ^ 2 := by nlinarith
    obtain ⟨C_prev, hC_prev_pos, hprev⟩ := ih r₁ r_mid hrm_pos hrm_lt hR
    set C_step : ℝ := 1 + caccioppoliConst r_mid r₂ *
      (1 + (k + 1 : ℝ) ^ 5 * (2 : ℝ) ^ (4 * k) * M ^ 2)
    have hC_step_pos : 0 < C_step := by
      have hc := caccioppoliConst_pos hr₂ hrm_gt
      positivity
    refine ⟨C_step * C_prev, mul_pos hC_step_pos hC_prev_pos, fun W G hW hG hpde hWbd => ?_⟩
    have h1 : energyTotal (k + 1) r₂ G ≤ C_step * energyTotal k r_mid G :=
      energyTotal_step hr₂ hrm_gt hR0 hrm_R hM hW hG hpde fun p₁ q₁ hle x hx =>
        hWbd p₁ q₁ (by omega) x (sqSet_mono hrm_lt.le hx)
    have h2 : energyTotal k r_mid G ≤ C_prev * energyTotal 0 r₁ G :=
      hprev W G hW hG hpde fun p₁ q₁ hle x hx => hWbd p₁ q₁ (by omega) x hx
    calc energyTotal (k + 1) r₂ G ≤ C_step * energyTotal k r_mid G := h1
      _ ≤ C_step * (C_prev * energyTotal 0 r₁ G) := mul_le_mul_of_nonneg_left h2 hC_step_pos.le
      _ = (C_step * C_prev) * energyTotal 0 r₁ G := by ring

end EnergyInduction

section PointwiseBound

private lemma intervalIntegral_sq_cauchy_schwarz {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-b) 0)) :
    (∫ s in (-b)..0, g s) ^ 2 ≤ b * ∫ s in (-b)..0, (g s) ^ 2 := by
  set I : ℝ := ∫ s in (-b)..0, g s
  have hle : -b ≤ (0 : ℝ) := by linarith
  have hg_int : IntervalIntegrable g volume (-b) 0 := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hle]
  have hg2_int : IntervalIntegrable (fun s => (g s) ^ 2) volume (-b) 0 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    exact hg.pow 2
  have hnn : 0 ≤ ∫ s in (-b)..0, (b * g s - I) ^ 2 :=
    intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
  have hexp : (fun s => (b * g s - I) ^ 2) =
      fun s => (b ^ 2 * (g s) ^ 2 - 2 * b * I * g s) + I ^ 2 := by
    funext s; ring
  rw [hexp, intervalIntegral.integral_add
        ((hg2_int.const_mul _).sub (hg_int.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub (hg2_int.const_mul _) (hg_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const] at hnn
  simp only [sub_neg_eq_add, zero_add, smul_eq_mul] at hnn
  have hI : (∫ s in (-b)..0, g s) = I := rfl
  rw [hI] at hnn
  nlinarith

private noncomputable def ftcCutoff (b : ℝ) (x : Plane) : ℝ :=
  (1 - (x 0) ^ 2 / b ^ 2) * (1 - (x 1) ^ 2 / b ^ 2)

private lemma contDiff_ftcCutoff (b : ℝ) : ContDiff ℝ ⊤ (ftcCutoff b) := by
  unfold ftcCutoff
  exact (contDiff_const.sub (((contDiff_coord_proj 0).pow 2).div_const _)).mul
    (contDiff_const.sub (((contDiff_coord_proj 1).pow 2).div_const _))

private lemma D0_ftcCutoff (b : ℝ) (x : Plane) :
    D 0 (ftcCutoff b) x = (-2 * x 0 / b ^ 2) * (1 - (x 1) ^ 2 / b ^ 2) := by
  have h0 : HasFDerivAt (fun y : Plane => y 0) (coordProj 0) x := (coordProj 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Plane => y 1) (coordProj 1) x := (coordProj 1).hasFDerivAt
  have hf := ((hasFDerivAt_const (1 : ℝ) x).sub ((h0.pow 2).mul_const (b ^ 2)⁻¹)).mul
    ((hasFDerivAt_const (1 : ℝ) x).sub ((h1.pow 2).mul_const (b ^ 2)⁻¹))
  have hfeq : ftcCutoff b =
      ((fun _ : Plane => (1 : ℝ)) - fun y : Plane => (y 0) ^ 2 * (b ^ 2)⁻¹) *
      ((fun _ : Plane => (1 : ℝ)) - fun y : Plane => (y 1) ^ 2 * (b ^ 2)⁻¹) := by
    funext y; simp [ftcCutoff, div_eq_mul_inv]
  unfold D
  rw [hfeq, hf.fderiv]
  simp only [add_apply, smul_apply, neg_apply, Pi.sub_apply, coordProj_apply,
    axis_apply, ↓reduceIte, one_ne_zero, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub, div_eq_mul_inv]
  ring

private lemma D1_ftcCutoff (b : ℝ) (x : Plane) :
    D 1 (ftcCutoff b) x = (1 - (x 0) ^ 2 / b ^ 2) * (-2 * x 1 / b ^ 2) := by
  have h0 : HasFDerivAt (fun y : Plane => y 0) (coordProj 0) x := (coordProj 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Plane => y 1) (coordProj 1) x := (coordProj 1).hasFDerivAt
  have hf := ((hasFDerivAt_const (1 : ℝ) x).sub ((h0.pow 2).mul_const (b ^ 2)⁻¹)).mul
    ((hasFDerivAt_const (1 : ℝ) x).sub ((h1.pow 2).mul_const (b ^ 2)⁻¹))
  have hfeq : ftcCutoff b =
      ((fun _ : Plane => (1 : ℝ)) - fun y : Plane => (y 0) ^ 2 * (b ^ 2)⁻¹) *
      ((fun _ : Plane => (1 : ℝ)) - fun y : Plane => (y 1) ^ 2 * (b ^ 2)⁻¹) := by
    funext y; simp [ftcCutoff, div_eq_mul_inv]
  unfold D
  rw [hfeq, hf.fderiv]
  simp only [add_apply, smul_apply, neg_apply, Pi.sub_apply, coordProj_apply,
    axis_apply, ↓reduceIte, zero_ne_one, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub, div_eq_mul_inv]
  ring

private lemma D01_ftcCutoff (b : ℝ) (x : Plane) :
    D 0 (D 1 (ftcCutoff b)) x = 4 * x 0 * x 1 / b ^ 4 := by
  have h0 : HasFDerivAt (fun y : Plane => y 0) (coordProj 0) x := (coordProj 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Plane => y 1) (coordProj 1) x := (coordProj 1).hasFDerivAt
  have hf := ((hasFDerivAt_const (1 : ℝ) x).sub ((h0.pow 2).mul_const (b ^ 2)⁻¹)).mul
    ((h1.const_mul (-2 : ℝ)).mul_const (b ^ 2)⁻¹)
  have hfeq : D 1 (ftcCutoff b) =
      ((fun _ : Plane => (1 : ℝ)) - fun y : Plane => (y 0) ^ 2 * (b ^ 2)⁻¹) *
      (fun y : Plane => (-2 * y 1) * (b ^ 2)⁻¹) := by
    funext y; rw [D1_ftcCutoff]; simp [div_eq_mul_inv]
  rw [hfeq]
  unfold D
  rw [hf.fderiv]
  simp only [add_apply, smul_apply, neg_apply, Pi.sub_apply, coordProj_apply,
    axis_apply, ↓reduceIte, one_ne_zero, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub, div_eq_mul_inv]
  ring

private lemma D01_ftcCutoff_mul_sq_le {b R : ℝ} (hb : 0 < b) (hR0 : 0 < R) (hR : 2 * b ^ 2 < R ^ 2)
    {u : Plane → ℝ} (hu : ContDiffOn ℝ ⊤ u (Metric.ball 0 R)) :
    ∀ x ∈ sqSet b,
      (D 0 (D 1 (fun y => ftcCutoff b y * u y)) x) ^ 2 ≤
        4 * ((16 / b ^ 4) * (u x) ^ 2 + (4 / b ^ 2) * (D 0 u x) ^ 2 +
             (4 / b ^ 2) * (D 1 u x) ^ 2 + (D 0 (D 1 u) x) ^ 2) := by
  have hU : IsOpen (Metric.ball (0 : Plane) R) := Metric.isOpen_ball
  have hsub : sqSet b ⊆ Metric.ball 0 R := sqSet_subset_ball hR0.le hR
  set ψ : Plane → ℝ := ftcCutoff b
  have hψ : ContDiffOn ℝ ⊤ ψ (Metric.ball 0 R) := (contDiff_ftcCutoff b).contDiffOn
  have hψ1 : ContDiffOn ℝ ⊤ (D 1 ψ) (Metric.ball 0 R) := contDiffOn_D hU hψ 1
  have hu1 : ContDiffOn ℝ ⊤ (D 1 u) (Metric.ball 0 R) := contDiffOn_D hU hu 1
  rintro x ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
  have hxB : coord s t ∈ Metric.ball 0 R := hsub (coord_mem_sqSet hs ht)
  have hD1v : Set.EqOn (D 1 (fun y => ψ y * u y)) (fun y => D 1 ψ y * u y + ψ y * D 1 u y)
      (Metric.ball 0 R) := fun y hy => D_mul hU hψ hu hy 1
  have hexp : D 0 (D 1 (fun y => ψ y * u y)) (coord s t) =
      D 0 (D 1 ψ) (coord s t) * u (coord s t) + D 1 ψ (coord s t) * D 0 u (coord s t) +
      D 0 ψ (coord s t) * D 1 u (coord s t) + ψ (coord s t) * D 0 (D 1 u) (coord s t) := by
    rw [D_congr_of_eqOn hU hD1v hxB 0,
      D_add hU (hψ1.mul hu) (hψ.mul hu1) hxB 0,
      D_mul hU hψ1 hu hxB 0, D_mul hU hψ hu1 hxB 0]
    ring
  rw [hexp]
  have hs2 : s ^ 2 ≤ b ^ 2 := by nlinarith [hs.1, hs.2]
  have ht2 : t ^ 2 ≤ b ^ 2 := by nlinarith [ht.1, ht.2]
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb
  have hb4_pos : 0 < b ^ 4 := by positivity
  have hs_div : s ^ 2 / b ^ 2 ≤ 1 := (div_le_one hb2_pos).mpr hs2
  have ht_div : t ^ 2 / b ^ 2 ≤ 1 := (div_le_one hb2_pos).mpr ht2
  have h1s_nn : 0 ≤ 1 - s ^ 2 / b ^ 2 := by linarith
  have h1s_le : 1 - s ^ 2 / b ^ 2 ≤ 1 := by linarith [div_nonneg (sq_nonneg s) hb2_pos.le]
  have h1t_nn : 0 ≤ 1 - t ^ 2 / b ^ 2 := by linarith
  have h1t_le : 1 - t ^ 2 / b ^ 2 ≤ 1 := by linarith [div_nonneg (sq_nonneg t) hb2_pos.le]
  have hψ_sq : (ψ (coord s t)) ^ 2 ≤ 1 := by
    have hval : ψ (coord s t) = (1 - s ^ 2 / b ^ 2) * (1 - t ^ 2 / b ^ 2) := by
      simp [ψ, ftcCutoff, coord_apply_zero, coord_apply_one]
    rw [hval]
    have h01 : 0 ≤ (1 - s ^ 2 / b ^ 2) * (1 - t ^ 2 / b ^ 2) := mul_nonneg h1s_nn h1t_nn
    have hle1 : (1 - s ^ 2 / b ^ 2) * (1 - t ^ 2 / b ^ 2) ≤ 1 := by nlinarith only [h1s_nn, h1s_le, h1t_nn, h1t_le]
    nlinarith only [h01, hle1]
  have hψ0_sq : (D 0 ψ (coord s t)) ^ 2 ≤ 4 / b ^ 2 := by
    have hval : D 0 ψ (coord s t) = (-2 * s / b ^ 2) * (1 - t ^ 2 / b ^ 2) := by
      simp [ψ, D0_ftcCutoff, coord_apply_zero, coord_apply_one]
    rw [hval]
    have h1 : (-2 * s / b ^ 2) ^ 2 ≤ 4 / b ^ 2 := by
      have : (-2 * s / b ^ 2) ^ 2 = 4 * s ^ 2 / b ^ 4 := by ring
      rw [this, div_le_div_iff₀ hb4_pos hb2_pos]
      have hb4_eq : b ^ 4 = b ^ 2 * b ^ 2 := by ring
      nlinarith only [hs2, hb2_pos, hb4_eq]
    have h2 : (1 - t ^ 2 / b ^ 2) ^ 2 ≤ 1 := by nlinarith only [h1t_nn, h1t_le]
    calc ((-2 * s / b ^ 2) * (1 - t ^ 2 / b ^ 2)) ^ 2
        = (-2 * s / b ^ 2) ^ 2 * (1 - t ^ 2 / b ^ 2) ^ 2 := by ring
      _ ≤ (4 / b ^ 2) * 1 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      _ = 4 / b ^ 2 := mul_one _
  have hψ1_sq : (D 1 ψ (coord s t)) ^ 2 ≤ 4 / b ^ 2 := by
    have hval : D 1 ψ (coord s t) = (1 - s ^ 2 / b ^ 2) * (-2 * t / b ^ 2) := by
      simp [ψ, D1_ftcCutoff, coord_apply_zero, coord_apply_one]
    rw [hval]
    have h1 : (-2 * t / b ^ 2) ^ 2 ≤ 4 / b ^ 2 := by
      have : (-2 * t / b ^ 2) ^ 2 = 4 * t ^ 2 / b ^ 4 := by ring
      rw [this, div_le_div_iff₀ hb4_pos hb2_pos]
      have hb4_eq : b ^ 4 = b ^ 2 * b ^ 2 := by ring
      nlinarith only [ht2, hb2_pos, hb4_eq]
    have h2 : (1 - s ^ 2 / b ^ 2) ^ 2 ≤ 1 := by nlinarith only [h1s_nn, h1s_le]
    calc ((1 - s ^ 2 / b ^ 2) * (-2 * t / b ^ 2)) ^ 2
        = (1 - s ^ 2 / b ^ 2) ^ 2 * (-2 * t / b ^ 2) ^ 2 := by ring
      _ ≤ 1 * (4 / b ^ 2) := mul_le_mul h2 h1 (sq_nonneg _) zero_le_one
      _ = 4 / b ^ 2 := one_mul _
  have hψ01_sq : (D 0 (D 1 ψ) (coord s t)) ^ 2 ≤ 16 / b ^ 4 := by
    have hval : D 0 (D 1 ψ) (coord s t) = 4 * s * t / b ^ 4 := by
      simp [ψ, D01_ftcCutoff, coord_apply_zero, coord_apply_one]
    rw [hval]
    have hrew : (4 * s * t / b ^ 4) ^ 2 = 16 * (s ^ 2 * t ^ 2) / b ^ 8 := by ring
    rw [hrew, div_le_div_iff₀ (by positivity : 0 < b ^ 8) hb4_pos]
    have hst : s ^ 2 * t ^ 2 ≤ b ^ 4 := by
      have hb4_eq : b ^ 2 * b ^ 2 = b ^ 4 := by ring
      have h1 := mul_le_mul hs2 ht2 (sq_nonneg t) hb2_pos.le
      linarith only [h1, hb4_eq]
    have hb8 : b ^ 4 * b ^ 4 = b ^ 8 := by ring
    nlinarith only [hst, hb4_pos, hb8]
  set A := D 0 (D 1 ψ) (coord s t) * u (coord s t)
  set B := D 1 ψ (coord s t) * D 0 u (coord s t)
  set C := D 0 ψ (coord s t) * D 1 u (coord s t)
  set E := ψ (coord s t) * D 0 (D 1 u) (coord s t)
  have h4sq : (A + B + C + E) ^ 2 ≤ 4 * (A ^ 2 + B ^ 2 + C ^ 2 + E ^ 2) := by
    have h1 := sq_nonneg (A - B)
    have h2 := sq_nonneg (A - C)
    have h3 := sq_nonneg (A - E)
    have h4 := sq_nonneg (B - C)
    have h5 := sq_nonneg (B - E)
    have h6 := sq_nonneg (C - E)
    have halg : 4 * (A ^ 2 + B ^ 2 + C ^ 2 + E ^ 2) - (A + B + C + E) ^ 2 =
        (A - B) ^ 2 + (A - C) ^ 2 + (A - E) ^ 2 + (B - C) ^ 2 + (B - E) ^ 2 + (C - E) ^ 2 := by
      ring
    linarith only [h1, h2, h3, h4, h5, h6, halg]
  have hA : A ^ 2 ≤ (16 / b ^ 4) * (u (coord s t)) ^ 2 := by
    dsimp only [A]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right hψ01_sq (sq_nonneg _)
  have hB : B ^ 2 ≤ (4 / b ^ 2) * (D 0 u (coord s t)) ^ 2 := by
    dsimp only [B]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right hψ1_sq (sq_nonneg _)
  have hC : C ^ 2 ≤ (4 / b ^ 2) * (D 1 u (coord s t)) ^ 2 := by
    dsimp only [C]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right hψ0_sq (sq_nonneg _)
  have hE : E ^ 2 ≤ (D 0 (D 1 u) (coord s t)) ^ 2 := by
    dsimp only [E]; rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_right hψ_sq (sq_nonneg (D 0 (D 1 u) (coord s t)))
  linarith only [h4sq, hA, hB, hC, hE]

private noncomputable def pointwiseConst (b : ℝ) : ℝ :=
  4 * b ^ 2 * (16 / b ^ 4 + 4 / b ^ 2 + 4 / b ^ 2 + 1)

private lemma pointwiseConst_pos {b : ℝ} (hb : 0 < b) : 0 < pointwiseConst b := by
  unfold pointwiseConst
  positivity

private lemma pointwise_zero_bound {b R : ℝ} (hb : 0 < b) (hR0 : 0 < R) (hR : 2 * b ^ 2 < R ^ 2)
    {u : Plane → ℝ} (hu : ContDiffOn ℝ ⊤ u (Metric.ball 0 R)) :
    (u 0) ^ 2 ≤
      pointwiseConst b *
        (sqInt b (fun x => (u x) ^ 2) +
         sqInt b (fun x => (D 0 u x) ^ 2) +
         sqInt b (fun x => (D 1 u x) ^ 2) +
         sqInt b (fun x => (D 0 (D 1 u) x) ^ 2)) := by
  have hU : IsOpen (Metric.ball (0 : Plane) R) := Metric.isOpen_ball
  have hsub : sqSet b ⊆ Metric.ball 0 R := sqSet_subset_ball hR0.le hR
  set ψ : Plane → ℝ := ftcCutoff b
  set v : Plane → ℝ := fun x => ψ x * u x
  have hψ : ContDiffOn ℝ ⊤ ψ (Metric.ball 0 R) := (contDiff_ftcCutoff b).contDiffOn
  have hv : ContDiffOn ℝ ⊤ v (Metric.ball 0 R) := hψ.mul hu
  have hv1 : ContDiffOn ℝ ⊤ (D 1 v) (Metric.ball 0 R) := contDiffOn_D hU hv 1
  have hv01 : ContDiffOn ℝ ⊤ (D 0 (D 1 v)) (Metric.ball 0 R) := contDiffOn_D hU hv1 0
  have hle0 : -b ≤ (0 : ℝ) := by linarith
  -- Step 1: FTC in t at s = 0
  have hftc1 : u 0 = ∫ t in (-b)..0, D 1 v (coord 0 t) := by
    have hderiv : ∀ t ∈ Set.uIcc (-b) 0, HasDerivAt (fun t' => v (coord 0 t')) (D 1 v (coord 0 t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hle0] at ht
      have hmem : coord 0 t ∈ Metric.ball 0 R :=
        hsub (coord_mem_sqSet ⟨by linarith, by linarith⟩ ⟨ht.1, by linarith [ht.2]⟩)
      exact hasDerivAt_coord_snd hU hv hmem
    have hint : IntervalIntegrable (fun t => D 1 v (coord 0 t)) volume (-b) 0 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hle0]
      exact hv1.continuousOn.comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun t ht => hsub (coord_mem_sqSet ⟨by linarith, by linarith⟩ ⟨ht.1, by linarith [ht.2]⟩)
    have hsub_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hv00 : v (coord 0 0) = u 0 := by
      simp [v, ψ, ftcCutoff, coord_zero_zero]
    have hv0b : v (coord 0 (-b)) = 0 := by
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
      simp [v, ψ, ftcCutoff, coord_apply_zero, coord_apply_one, div_self hb2]
    rw [hv00, hv0b, sub_zero] at hsub_eq
    exact hsub_eq.symm
  -- Step 2: FTC in s for each t ∈ [-b, 0]
  have hftc2 : ∀ t ∈ Set.Icc (-b) 0,
      D 1 v (coord 0 t) = ∫ s in (-b)..0, D 0 (D 1 v) (coord s t) := by
    intro t ht
    have hderiv : ∀ s ∈ Set.uIcc (-b) 0,
        HasDerivAt (fun s' => D 1 v (coord s' t)) (D 0 (D 1 v) (coord s t)) s := by
      intro s hs
      rw [Set.uIcc_of_le hle0] at hs
      have hmem : coord s t ∈ Metric.ball 0 R :=
        hsub (coord_mem_sqSet ⟨hs.1, by linarith [hs.2]⟩ ⟨ht.1, by linarith [ht.2]⟩)
      exact hasDerivAt_coord_fst hU hv1 hmem
    have hint : IntervalIntegrable (fun s => D 0 (D 1 v) (coord s t)) volume (-b) 0 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hle0]
      exact hv01.continuousOn.comp
        ((continuous_id.smul continuous_const).add continuous_const).continuousOn
        fun s hs => hsub (coord_mem_sqSet ⟨hs.1, by linarith [hs.2]⟩ ⟨ht.1, by linarith [ht.2]⟩)
    have hsub_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hmem_b : coord (-b) t ∈ Metric.ball 0 R :=
      hsub (coord_mem_sqSet ⟨le_rfl, by linarith⟩ ⟨ht.1, by linarith [ht.2]⟩)
    have hvb : D 1 v (coord (-b) t) = 0 := by
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
      rw [D_mul hU hψ hu hmem_b 1]
      simp [ψ, ftcCutoff, D1_ftcCutoff, coord_apply_zero, coord_apply_one, div_self hb2]
    rw [hvb, sub_zero] at hsub_eq
    exact hsub_eq.symm
  -- Step 3: Double Cauchy-Schwarz using setIntegral on Ioc (-b) 0 ×ˢ Ioc (-b) 0
  have hcont_v1 : ContinuousOn (fun t => D 1 v (coord 0 t)) (Set.Icc (-b) 0) :=
    hv1.continuousOn.comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun t ht => hsub (coord_mem_sqSet ⟨by linarith, by linarith⟩ ⟨ht.1, by linarith [ht.2]⟩)
  have hcs1 : (u 0) ^ 2 ≤ b * ∫ t in (-b)..0, (D 1 v (coord 0 t)) ^ 2 := by
    rw [hftc1]
    exact intervalIntegral_sq_cauchy_schwarz hb hcont_v1
  have hcv01_sq : ContinuousOn (fun x => (D 0 (D 1 v) x) ^ 2) (sqSet b) :=
    ((hv01.pow 2).continuousOn).mono hsub
  have hint_prod_full : IntegrableOn (fun p : ℝ × ℝ => (D 0 (D 1 v) (coord p.1 p.2)) ^ 2)
      (Set.Ioc (-b) b ×ˢ Set.Ioc (-b) b) (volume.prod volume) :=
    integrableOn_coord_Ioc hcv01_sq
  have hsub_prod : Set.Ioc (-b) 0 ×ˢ Set.Ioc (-b) 0 ⊆ Set.Ioc (-b) b ×ˢ Set.Ioc (-b) b :=
    Set.prod_mono (Set.Ioc_subset_Ioc_right hb.le) (Set.Ioc_subset_Ioc_right hb.le)
  have hint_prod_q : IntegrableOn (fun p : ℝ × ℝ => (D 0 (D 1 v) (coord p.1 p.2)) ^ 2)
      (Set.Ioc (-b) 0 ×ˢ Set.Ioc (-b) 0) (volume.prod volume) :=
    hint_prod_full.mono_set hsub_prod
  have hint_t : IntegrableOn (fun t => ∫ s in Set.Ioc (-b) 0, (D 0 (D 1 v) (coord s t)) ^ 2)
      (Set.Ioc (-b) 0) volume := by
    have h1 : Integrable (fun p : ℝ × ℝ => (D 0 (D 1 v) (coord p.1 p.2)) ^ 2)
        ((volume.restrict (Set.Ioc (-b) 0)).prod (volume.restrict (Set.Ioc (-b) 0))) := by
      rw [Measure.prod_restrict]
      exact hint_prod_q
    exact h1.integral_prod_right
  have hint_v1_sq : IntegrableOn (fun t => (D 1 v (coord 0 t)) ^ 2) (Set.Ioc (-b) 0) volume :=
    ((hcont_v1.pow 2).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hcs2 : (∫ t in (-b)..0, (D 1 v (coord 0 t)) ^ 2) ≤
      b * ∫ t in Set.Ioc (-b) 0, ∫ s in Set.Ioc (-b) 0, (D 0 (D 1 v) (coord s t)) ^ 2 := by
    rw [intervalIntegral.integral_of_le hle0, ← integral_const_mul]
    refine setIntegral_mono_on hint_v1_sq (hint_t.const_mul b) measurableSet_Ioc fun t ht => ?_
    have htIcc : t ∈ Set.Icc (-b) 0 := Set.Ioc_subset_Icc_self ht
    rw [hftc2 t htIcc]
    have hc_s : ContinuousOn (fun s => D 0 (D 1 v) (coord s t)) (Set.Icc (-b) 0) :=
      hv01.continuousOn.comp
        ((continuous_id.smul continuous_const).add continuous_const).continuousOn
        fun s hs => hsub (coord_mem_sqSet ⟨hs.1, by linarith [hs.2]⟩ ⟨htIcc.1, by linarith [htIcc.2]⟩)
    simpa [intervalIntegral.integral_of_le hle0] using intervalIntegral_sq_cauchy_schwarz hb hc_s
  have hq_le_full : (∫ t in Set.Ioc (-b) 0, ∫ s in Set.Ioc (-b) 0, (D 0 (D 1 v) (coord s t)) ^ 2) ≤
      sqInt b (fun x => (D 0 (D 1 v) x) ^ 2) := by
    have hswap : (∫ t in Set.Ioc (-b) 0, ∫ s in Set.Ioc (-b) 0, (D 0 (D 1 v) (coord s t)) ^ 2) =
        ∫ s in Set.Ioc (-b) 0, ∫ t in Set.Ioc (-b) 0, (D 0 (D 1 v) (coord s t)) ^ 2 := by
      have h1 : Integrable (Function.uncurry fun s t : ℝ => (D 0 (D 1 v) (coord s t)) ^ 2)
          ((volume.restrict (Set.Ioc (-b) 0)).prod (volume.restrict (Set.Ioc (-b) 0))) := by
        rw [Measure.prod_restrict]; exact hint_prod_q
      exact (integral_integral_swap h1).symm
    rw [hswap, ← setIntegral_prod (fun p : ℝ × ℝ => (D 0 (D 1 v) (coord p.1 p.2)) ^ 2) hint_prod_q,
      sqInt_eq_setIntegral_prod hb.le hcv01_sq]
    exact setIntegral_mono_set hint_prod_full
      (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun _ _ => sq_nonneg _)
      (Filter.Eventually.of_forall hsub_prod)
  have hu0_sq_le : (u 0) ^ 2 ≤ b ^ 2 * sqInt b (fun x => (D 0 (D 1 v) x) ^ 2) := by
    have h1 := le_trans hcs1 (mul_le_mul_of_nonneg_left hcs2 hb.le)
    have h2 : b * (b * ∫ t in Set.Ioc (-b) 0, ∫ s in Set.Ioc (-b) 0, (D 0 (D 1 v) (coord s t)) ^ 2) =
        b ^ 2 * ∫ t in Set.Ioc (-b) 0, ∫ s in Set.Ioc (-b) 0, (D 0 (D 1 v) (coord s t)) ^ 2 := by ring
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hq_le_full (sq_nonneg b))
  -- Step 4: Bound the mixed derivative square integral using the cutoff estimate
  have hu0 : ContDiffOn ℝ ⊤ (D 0 u) (Metric.ball 0 R) := contDiffOn_D hU hu 0
  have hu1 : ContDiffOn ℝ ⊤ (D 1 u) (Metric.ball 0 R) := contDiffOn_D hU hu 1
  have hu01 : ContDiffOn ℝ ⊤ (D 0 (D 1 u)) (Metric.ball 0 R) := contDiffOn_D hU hu1 0
  have hpt_v01 : ∀ x ∈ sqSet b,
      (D 0 (D 1 v) x) ^ 2 ≤
        4 * ((16 / b ^ 4) * (u x) ^ 2 + (4 / b ^ 2) * (D 0 u x) ^ 2 +
             (4 / b ^ 2) * (D 1 u x) ^ 2 + (D 0 (D 1 u) x) ^ 2) :=
    D01_ftcCutoff_mul_sq_le hb hR0 hR hu
  have hcu2 : ContinuousOn (fun x => (u x) ^ 2) (sqSet b) := (hu.pow 2).continuousOn.mono hsub
  have hcu0 : ContinuousOn (fun x => (D 0 u x) ^ 2) (sqSet b) := (hu0.pow 2).continuousOn.mono hsub
  have hcu1 : ContinuousOn (fun x => (D 1 u x) ^ 2) (sqSet b) := (hu1.pow 2).continuousOn.mono hsub
  have hcu01 : ContinuousOn (fun x => (D 0 (D 1 u) x) ^ 2) (sqSet b) :=
    (hu01.pow 2).continuousOn.mono hsub
  have hc_rhs_inner : ContinuousOn (fun x =>
      (16 / b ^ 4) * (u x) ^ 2 + (4 / b ^ 2) * (D 0 u x) ^ 2 +
      (4 / b ^ 2) * (D 1 u x) ^ 2 + (D 0 (D 1 u) x) ^ 2) (sqSet b) :=
    (((continuousOn_const.mul hcu2).add (continuousOn_const.mul hcu0)).add
      (continuousOn_const.mul hcu1)).add hcu01
  have hc_rhs_4 : ContinuousOn (fun x =>
      4 * ((16 / b ^ 4) * (u x) ^ 2 + (4 / b ^ 2) * (D 0 u x) ^ 2 +
           (4 / b ^ 2) * (D 1 u x) ^ 2 + (D 0 (D 1 u) x) ^ 2)) (sqSet b) :=
    continuousOn_const.mul hc_rhs_inner
  have hint_v01 : sqInt b (fun x => (D 0 (D 1 v) x) ^ 2) ≤
      4 * ((16 / b ^ 4) * sqInt b (fun x => (u x) ^ 2) +
           (4 / b ^ 2) * sqInt b (fun x => (D 0 u x) ^ 2) +
           (4 / b ^ 2) * sqInt b (fun x => (D 1 u x) ^ 2) +
           sqInt b (fun x => (D 0 (D 1 u) x) ^ 2)) := by
    have hmon := sqInt_mono hb.le hcv01_sq hc_rhs_4 hpt_v01
    have hc1 : ContinuousOn (fun x => (16 / b ^ 4) * (u x) ^ 2) (sqSet b) :=
      continuousOn_const.mul hcu2
    have hc2 : ContinuousOn (fun x => (4 / b ^ 2) * (D 0 u x) ^ 2) (sqSet b) :=
      continuousOn_const.mul hcu0
    have hc3 : ContinuousOn (fun x => (4 / b ^ 2) * (D 1 u x) ^ 2) (sqSet b) :=
      continuousOn_const.mul hcu1
    have hc12 : ContinuousOn (fun x => (16 / b ^ 4) * (u x) ^ 2 + (4 / b ^ 2) * (D 0 u x) ^ 2)
        (sqSet b) := hc1.add hc2
    have hc123 : ContinuousOn (fun x =>
        (16 / b ^ 4) * (u x) ^ 2 + (4 / b ^ 2) * (D 0 u x) ^ 2 + (4 / b ^ 2) * (D 1 u x) ^ 2)
        (sqSet b) := hc12.add hc3
    rw [sqInt_const_mul hb.le 4 hc_rhs_inner,
      sqInt_add hb.le hc123 hcu01, sqInt_add hb.le hc12 hc3, sqInt_add hb.le hc1 hc2,
      sqInt_const_mul hb.le _ hcu2, sqInt_const_mul hb.le _ hcu0,
      sqInt_const_mul hb.le _ hcu1] at hmon
    exact hmon
  have hnn0 : 0 ≤ sqInt b (fun x => (u x) ^ 2) := sqInt_nonneg hb.le hcu2 fun _ _ => sq_nonneg _
  have hnn1 : 0 ≤ sqInt b (fun x => (D 0 u x) ^ 2) := sqInt_nonneg hb.le hcu0 fun _ _ => sq_nonneg _
  have hnn2 : 0 ≤ sqInt b (fun x => (D 1 u x) ^ 2) := sqInt_nonneg hb.le hcu1 fun _ _ => sq_nonneg _
  have hnn3 : 0 ≤ sqInt b (fun x => (D 0 (D 1 u) x) ^ 2) :=
    sqInt_nonneg hb.le hcu01 fun _ _ => sq_nonneg _
  set K : ℝ := 16 / b ^ 4 + 4 / b ^ 2 + 4 / b ^ 2 + 1
  have hb4_nn : 0 ≤ 16 / b ^ 4 := by positivity
  have hb2_nn : 0 ≤ 4 / b ^ 2 := by positivity
  have hK1 : 16 / b ^ 4 ≤ K := by dsimp only [K]; linarith
  have hK2 : 4 / b ^ 2 ≤ K := by dsimp only [K]; linarith
  have hK3 : 1 ≤ K := by dsimp only [K]; linarith
  have hsum_K : (16 / b ^ 4) * sqInt b (fun x => (u x) ^ 2) +
      (4 / b ^ 2) * sqInt b (fun x => (D 0 u x) ^ 2) +
      (4 / b ^ 2) * sqInt b (fun x => (D 1 u x) ^ 2) +
      sqInt b (fun x => (D 0 (D 1 u) x) ^ 2) ≤
      K * (sqInt b (fun x => (u x) ^ 2) + sqInt b (fun x => (D 0 u x) ^ 2) +
           sqInt b (fun x => (D 1 u x) ^ 2) + sqInt b (fun x => (D 0 (D 1 u) x) ^ 2)) := by
    have t1 := mul_le_mul_of_nonneg_right hK1 hnn0
    have t2 := mul_le_mul_of_nonneg_right hK2 hnn1
    have t3 := mul_le_mul_of_nonneg_right hK2 hnn2
    have t4 := mul_le_mul_of_nonneg_right hK3 hnn3
    linarith
  have hfinal := le_trans hu0_sq_le
    (mul_le_mul_of_nonneg_left (le_trans hint_v01 (mul_le_mul_of_nonneg_left hsum_K (by norm_num)))
      (sq_nonneg b))
  unfold pointwiseConst
  linarith

end PointwiseBound

section MainConjuncts

private lemma conjunct1 :
    ∀ (w : Plane → ℝ) (r₀ R : ℝ), 0 < R → R < r₀ →
      ContDiffOn ℝ ⊤ w (Metric.ball 0 r₀) → (∀ x ∈ Metric.ball 0 r₀, 0 < w x) →
      ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ (eig : ℝ) (f : Plane → ℝ), 1 ≤ eig →
          ContDiffOn ℝ ⊤ f (Metric.ball 0 r₀) →
          (∀ x ∈ Metric.ball 0 r₀, lap f x + eig * w x * f x = 0) →
          ‖iteratedFDeriv ℝ j f 0‖^2 ≤ C * eig^(j+1) *
            (∫ x in Metric.ball 0 (R / Real.sqrt eig), f x ^ 2 * w x) := by
  intro w r₀ R hR hRr₀ hw hw_pos j
  have hU0 : IsOpen (Metric.ball (0 : Plane) r₀) := Metric.isOpen_ball
  have hUR : IsOpen (Metric.ball (0 : Plane) R) := Metric.isOpen_ball
  set K : Set Plane := Metric.closedBall (0 : Plane) (R / 2)
  have hK_comp : IsCompact K := isCompact_closedBall 0 (R / 2)
  have hK_ne : K.Nonempty := Metric.nonempty_closedBall.mpr (by linarith)
  have hK_sub : K ⊆ Metric.ball (0 : Plane) r₀ := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  -- Uniform strictly positive lower bound on w over K
  obtain ⟨x_min, hx_min_K, hx_min⟩ := hK_comp.exists_isMinOn hK_ne (hw.continuousOn.mono hK_sub)
  set w_min : ℝ := w x_min
  have hw_min_pos : 0 < w_min := hw_pos x_min (hK_sub hx_min_K)
  have hw_min_le : ∀ x ∈ K, w_min ≤ w x := fun x hx => hx_min hx
  -- Uniform derivative bound M on Dpq p₁ q₁ w over K for p₁ + q₁ ≤ j + 2
  have hexists_M : ∃ M : ℝ, 0 ≤ M ∧
      ∀ p₁ q₁ : ℕ, p₁ + q₁ ≤ j + 2 → ∀ x ∈ K, |Dpq p₁ q₁ w x| ≤ M := by
    have hbd_each : ∀ pq : ℕ × ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, |Dpq pq.1 pq.2 w x| ≤ B := by
      intro pq
      have hc : ContinuousOn (Dpq pq.1 pq.2 w) K :=
        (contDiffOn_Dpq hU0 hw pq.1 pq.2).continuousOn.mono hK_sub
      obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hc
      refine ⟨max B 0, le_max_right _ _, fun x hx => ?_⟩
      exact le_trans (by simpa [Real.norm_eq_abs] using hB x hx) (le_max_left _ _)
    choose B hB_nn hB_le using hbd_each
    set S_idx : Finset (ℕ × ℕ) := Finset.range (j + 3) ×ˢ Finset.range (j + 3)
    refine ⟨∑ pq ∈ S_idx, B pq, Finset.sum_nonneg fun pq _ => hB_nn pq, fun p₁ q₁ hle x hx => ?_⟩
    have hmem : (p₁, q₁) ∈ S_idx := by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    exact le_trans (hB_le (p₁, q₁) x hx)
      (Finset.single_le_sum (fun pq _ => hB_nn pq) hmem)
  obtain ⟨M, hM_nn, hM_le⟩ := hexists_M
  -- Set radii r₁ = R / 4 and r₂ = R / 8
  set r₁ : ℝ := R / 4
  set r₂ : ℝ := R / 8
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; linarith
  have hr₂_lt_r₁ : r₂ < r₁ := by dsimp only [r₁, r₂]; linarith
  have hr₁_pos : 0 < r₁ := lt_trans hr₂_pos hr₂_lt_r₁
  have hr₁_R : 2 * r₁ ^ 2 < R ^ 2 := by dsimp only [r₁]; nlinarith
  have hr₂_R : 2 * r₂ ^ 2 < R ^ 2 := by dsimp only [r₂]; nlinarith
  have hsq1_K : sqSet r₁ ⊆ K := by
    rintro x ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hs2 : s ^ 2 ≤ r₁ ^ 2 := by nlinarith [hs.1, hs.2]
    have ht2 : t ^ 2 ≤ r₁ ^ 2 := by nlinarith [ht.1, ht.2]
    have hnorm2 : ‖coord s t‖ ^ 2 ≤ (R / 2) ^ 2 := by
      rw [norm_coord_sq]
      dsimp only [r₁] at hs2 ht2
      nlinarith
    nlinarith [norm_nonneg (coord s t)]
  obtain ⟨C_ind, hC_ind_pos, hind⟩ :=
    energyTotal_induction (R := R) (M := M) hR hM_nn (j + 2) r₁ r₂ hr₂_pos hr₂_lt_r₁ hr₁_R
  set C_pt : ℝ := pointwiseConst r₂
  have hC_pt_pos : 0 < C_pt := pointwiseConst_pos hr₂_pos
  set C : ℝ := (2 : ℝ) ^ (2 * j) * (4 * C_pt) * C_ind * w_min⁻¹
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun eig f heig hf hpde => ?_⟩
  have heig_pos : 0 < eig := by linarith
  have hsq_pos : 0 < Real.sqrt eig := Real.sqrt_pos.mpr heig_pos
  have hsq_ge1 : 1 ≤ Real.sqrt eig := by
    rw [Real.le_sqrt zero_le_one heig_pos.le]; linarith
  set σ : ℝ := (Real.sqrt eig)⁻¹
  have hσ_pos : 0 < σ := inv_pos.mpr hsq_pos
  have hσ_le1 : σ ≤ 1 := inv_le_one_of_one_le₀ hsq_ge1
  have hσ_sq : σ ^ 2 * eig = 1 := by
    dsimp only [σ]
    rw [inv_pow, Real.sq_sqrt heig_pos.le, inv_mul_cancel₀ heig_pos.ne']
  -- Map y ↦ σ • y sends Metric.ball 0 R into Metric.ball 0 r₀ and Metric.closedBall 0 R into Metric.ball 0 r₀
  have hmap_closed : ∀ y ∈ Metric.closedBall (0 : Plane) R, σ • y ∈ Metric.ball (0 : Plane) r₀ := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hσ_pos.le]
    have : σ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hσ_le1 (norm_nonneg y)
    linarith
  have hmap_ball : ∀ y ∈ Metric.ball (0 : Plane) R, σ • y ∈ Metric.ball (0 : Plane) r₀ :=
    fun y hy => hmap_closed y (Metric.ball_subset_closedBall hy)
  set W : Plane → ℝ := fun y => w (σ • y)
  set G : Plane → ℝ := fun y => f (σ • y)
  have hsmul_cd : ContDiffOn ℝ ⊤ (fun y : Plane => σ • y) (Metric.ball 0 R) :=
    ((contDiff_const (c := σ)).smul contDiff_id).contDiffOn
  have hW_cd : ContDiffOn ℝ ⊤ W (Metric.ball 0 R) := hw.comp hsmul_cd hmap_ball
  have hG_cd : ContDiffOn ℝ ⊤ G (Metric.ball 0 R) := hf.comp hsmul_cd hmap_ball
  have hG_pde : ∀ y ∈ Metric.ball (0 : Plane) R, lap G y + W y * G y = 0 := by
    intro y hy
    rw [lap_comp_smul hU0 hUR hmap_ball hf hy]
    have hp := hpde (σ • y) (hmap_ball y hy)
    have hmul : σ ^ 2 * (lap f (σ • y) + eig * w (σ • y) * f (σ • y)) = 0 := by rw [hp, mul_zero]
    have hre : σ ^ 2 * lap f (σ • y) + W y * G y =
        σ ^ 2 * (lap f (σ • y) + eig * w (σ • y) * f (σ • y)) := by
      dsimp only [W, G]
      calc σ ^ 2 * lap f (σ • y) + w (σ • y) * f (σ • y)
          = σ ^ 2 * lap f (σ • y) + (σ ^ 2 * eig) * w (σ • y) * f (σ • y) := by rw [hσ_sq, one_mul]
        _ = σ ^ 2 * (lap f (σ • y) + eig * w (σ • y) * f (σ • y)) := by ring
    rw [hre, hmul]
  have hW_bd : ∀ p₁ q₁ : ℕ, p₁ + q₁ ≤ j + 2 → ∀ y ∈ sqSet r₁, |Dpq p₁ q₁ W y| ≤ M := by
    intro p₁ q₁ hle y hy
    have hyB : y ∈ Metric.ball 0 R := sqSet_subset_ball hR.le hr₁_R hy
    rw [Dpq_comp_smul hU0 hUR hmap_ball hw p₁ q₁ hyB, abs_mul,
      abs_of_nonneg (pow_nonneg hσ_pos.le _)]
    have hσy_K : σ • y ∈ K := by
      have hyK : y ∈ K := hsq1_K hy
      rw [Metric.mem_closedBall, dist_zero_right] at hyK ⊢
      rw [norm_smul, Real.norm_of_nonneg hσ_pos.le]
      nlinarith [norm_nonneg y]
    have hpow_le : σ ^ (p₁ + q₁) ≤ 1 := pow_le_one₀ hσ_pos.le hσ_le1
    calc σ ^ (p₁ + q₁) * |Dpq p₁ q₁ w (σ • y)|
        ≤ 1 * M := mul_le_mul hpow_le (hM_le p₁ q₁ hle (σ • y) hσy_K) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  -- Energy bound from Caccioppoli induction
  have henergy : energyTotal (j + 2) r₂ G ≤ C_ind * energyTotal 0 r₁ G :=
    hind W G hW_cd hG_cd hG_pde hW_bd
  -- Bound each directional derivative of f at 0
  have hdir_bound : ∀ idx : Fin j → Fin 2,
      (iteratedFDeriv ℝ j f 0 (fun k => axis (idx k))) ^ 2 ≤
        eig ^ j * (4 * C_pt) * energyTotal (j + 2) r₂ G := by
    intro idx
    obtain ⟨p, q, hpq, hfun⟩ := iteratedFDeriv_axis hU0 hf j idx
    have h0_mem : (0 : Plane) ∈ Metric.ball (0 : Plane) r₀ := by
      rw [Metric.mem_ball, dist_self]; linarith
    have h0_memR : (0 : Plane) ∈ Metric.ball (0 : Plane) R := by
      rw [Metric.mem_ball, dist_self]; linarith
    rw [hfun 0 h0_mem]
    have hscale : Dpq p q G 0 = σ ^ j * Dpq p q f 0 := by
      have h := Dpq_comp_smul hU0 hUR hmap_ball hf p q h0_memR
      simpa [hpq, smul_zero] using h
    have hf_eq : (Dpq p q f 0) ^ 2 = eig ^ j * (Dpq p q G 0) ^ 2 := by
      rw [hscale, mul_pow, ← mul_assoc, ← pow_mul, mul_comm j 2, pow_mul, ← mul_pow,
        mul_comm eig (σ ^ 2), hσ_sq, one_pow, one_mul]
    rw [hf_eq]
    have hpt := pointwise_zero_bound hr₂_pos hR hr₂_R (contDiffOn_Dpq hUR hG_cd p q)
    have hsub₂ : sqSet r₂ ⊆ Metric.ball (0 : Plane) R := sqSet_subset_ball hR.le hr₂_R
    have h1 : sqInt r₂ (fun x => (Dpq p q G x) ^ 2) ≤ energyTotal (j + 2) r₂ G :=
      sqInt_Dpq_le_energyTotal (by omega) hr₂_pos.le hR hr₂_R hG_cd
    have h2 : sqInt r₂ (fun x => (D 0 (Dpq p q G) x) ^ 2) ≤ energyTotal (j + 2) r₂ G := by
      have heq : (fun x => (D 0 (Dpq p q G) x) ^ 2) = fun x => (Dpq (p + 1) q G x) ^ 2 := by
        funext x; rw [D0_Dpq]
      rw [heq]
      exact sqInt_Dpq_le_energyTotal (by omega) hr₂_pos.le hR hr₂_R hG_cd
    have h3 : sqInt r₂ (fun x => (D 1 (Dpq p q G) x) ^ 2) ≤ energyTotal (j + 2) r₂ G := by
      have hcongr : sqInt r₂ (fun x => (D 1 (Dpq p q G) x) ^ 2) =
          sqInt r₂ (fun x => (Dpq p (q + 1) G x) ^ 2) :=
        sqInt_congr hr₂_pos.le
          (((contDiffOn_D hUR (contDiffOn_Dpq hUR hG_cd p q) 1).pow 2).continuousOn.mono hsub₂)
          (((contDiffOn_Dpq hUR hG_cd p (q + 1)).pow 2).continuousOn.mono hsub₂)
          fun x hx => by rw [D1_Dpq hUR hG_cd p q (hsub₂ hx)]
      rw [hcongr]
      exact sqInt_Dpq_le_energyTotal (by omega) hr₂_pos.le hR hr₂_R hG_cd
    have h4 : sqInt r₂ (fun x => (D 0 (D 1 (Dpq p q G)) x) ^ 2) ≤ energyTotal (j + 2) r₂ G := by
      have hcongr : sqInt r₂ (fun x => (D 0 (D 1 (Dpq p q G)) x) ^ 2) =
          sqInt r₂ (fun x => (Dpq (p + 1) (q + 1) G x) ^ 2) :=
        sqInt_congr hr₂_pos.le
          (((contDiffOn_D hUR (contDiffOn_D hUR (contDiffOn_Dpq hUR hG_cd p q) 1) 0).pow 2).continuousOn.mono hsub₂)
          (((contDiffOn_Dpq hUR hG_cd (p + 1) (q + 1)).pow 2).continuousOn.mono hsub₂)
          fun x hx => by
            have heq1 : Set.EqOn (D 1 (Dpq p q G)) (Dpq p (q + 1) G) (Metric.ball 0 R) :=
              fun y hy => D1_Dpq hUR hG_cd p q hy
            rw [D_congr_of_eqOn hUR heq1 (hsub₂ hx) 0, D0_Dpq]
      rw [hcongr]
      exact sqInt_Dpq_le_energyTotal (by omega) hr₂_pos.le hR hr₂_R hG_cd
    have hpt_le : (Dpq p q G 0) ^ 2 ≤ (4 * C_pt) * energyTotal (j + 2) r₂ G := by
      have hsum4 : sqInt r₂ (fun x => (Dpq p q G x) ^ 2) +
          sqInt r₂ (fun x => (D 0 (Dpq p q G) x) ^ 2) +
          sqInt r₂ (fun x => (D 1 (Dpq p q G) x) ^ 2) +
          sqInt r₂ (fun x => (D 0 (D 1 (Dpq p q G)) x) ^ 2) ≤
          4 * energyTotal (j + 2) r₂ G := by linarith
      have := le_trans hpt (mul_le_mul_of_nonneg_left hsum4 hC_pt_pos.le)
      linarith
    calc eig ^ j * (Dpq p q G 0) ^ 2
        ≤ eig ^ j * ((4 * C_pt) * energyTotal (j + 2) r₂ G) :=
          mul_le_mul_of_nonneg_left hpt_le (pow_nonneg heig_pos.le j)
      _ = eig ^ j * (4 * C_pt) * energyTotal (j + 2) r₂ G := by ring
  -- Combine all 2^j directional derivatives into ‖iteratedFDeriv ℝ j f 0‖^2
  have hnorm_bound : ‖iteratedFDeriv ℝ j f 0‖ ^ 2 ≤
      (2 : ℝ) ^ (2 * j) * (4 * C_pt) * C_ind * eig ^ j * energyTotal 0 r₁ G := by
    have hml := norm_sq_multilinear_le (iteratedFDeriv ℝ j f 0)
    have hsum : (∑ idx : Fin j → Fin 2, (iteratedFDeriv ℝ j f 0 (fun k => axis (idx k))) ^ 2) ≤
        (2 : ℝ) ^ j * (eig ^ j * (4 * C_pt) * energyTotal (j + 2) r₂ G) := by
      calc _ ≤ ∑ _idx : Fin j → Fin 2, (eig ^ j * (4 * C_pt) * energyTotal (j + 2) r₂ G) :=
            Finset.sum_le_sum fun idx _ => hdir_bound idx
        _ = (2 : ℝ) ^ j * (eig ^ j * (4 * C_pt) * energyTotal (j + 2) r₂ G) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hpow2 : (2 : ℝ) ^ j * (2 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) := by
      rw [← pow_add]; congr 1; omega
    calc ‖iteratedFDeriv ℝ j f 0‖ ^ 2
        ≤ (2 : ℝ) ^ j * ((2 : ℝ) ^ j * (eig ^ j * (4 * C_pt) * energyTotal (j + 2) r₂ G)) :=
          le_trans hml (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = (2 : ℝ) ^ (2 * j) * (4 * C_pt) * eig ^ j * energyTotal (j + 2) r₂ G := by
          rw [← mul_assoc, hpow2]; ring
      _ ≤ (2 : ℝ) ^ (2 * j) * (4 * C_pt) * eig ^ j * (C_ind * energyTotal 0 r₁ G) :=
          mul_le_mul_of_nonneg_left henergy (by positivity)
      _ = (2 : ℝ) ^ (2 * j) * (4 * C_pt) * C_ind * eig ^ j * energyTotal 0 r₁ G := by ring
  -- Relate the base square energy to the rescaled weighted ball integral
  have hE0_bound : energyTotal 0 r₁ G ≤
      w_min⁻¹ * eig * ∫ x in Metric.ball (0 : Plane) (R / Real.sqrt eig), f x ^ 2 * w x := by
    have hE0_eq : energyTotal 0 r₁ G = sqInt r₁ (fun y => (G y) ^ 2) := by
      simp [energyTotal, energyLevel, Dpq]
    rw [hE0_eq]
    have hsub₁ : sqSet r₁ ⊆ Metric.ball (0 : Plane) R := sqSet_subset_ball hR.le hr₁_R
    have hcG2 : ContinuousOn (fun y => (G y) ^ 2) (sqSet r₁) :=
      (hG_cd.pow 2).continuousOn.mono hsub₁
    have hcG2W : ContinuousOn (fun y => (G y) ^ 2 * W y) (Metric.ball 0 R) :=
      ((hG_cd.pow 2).mul hW_cd).continuousOn
    have hpt_w : ∀ y ∈ sqSet r₁, (G y) ^ 2 ≤ w_min⁻¹ * ((G y) ^ 2 * W y) := by
      intro y hy
      have hσy_K : σ • y ∈ K := by
        have hyK : y ∈ K := hsq1_K hy
        rw [Metric.mem_closedBall, dist_zero_right] at hyK ⊢
        rw [norm_smul, Real.norm_of_nonneg hσ_pos.le]
        nlinarith [norm_nonneg y]
      have hw_le : w_min ≤ W y := hw_min_le (σ • y) hσy_K
      have h1 : w_min * (G y) ^ 2 ≤ W y * (G y) ^ 2 :=
        mul_le_mul_of_nonneg_right hw_le (sq_nonneg (G y))
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hw_min_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hw_min_pos.ne', one_mul] at h2
      linarith
    have hsq_le1 : sqInt r₁ (fun y => (G y) ^ 2) ≤
        w_min⁻¹ * sqInt r₁ (fun y => (G y) ^ 2 * W y) := by
      have hc_scaled : ContinuousOn (fun y => w_min⁻¹ * ((G y) ^ 2 * W y)) (sqSet r₁) :=
        continuousOn_const.mul (hcG2W.mono hsub₁)
      have hmon := sqInt_mono hr₁_pos.le hcG2 hc_scaled hpt_w
      rw [sqInt_const_mul hr₁_pos.le _ (hcG2W.mono hsub₁)] at hmon
      exact hmon
    have hint_ball : IntegrableOn (fun y => (G y) ^ 2 * W y) (Metric.ball (0 : Plane) R) volume := by
      have hc_closed : ContinuousOn (fun y => (G y) ^ 2 * W y) (Metric.closedBall (0 : Plane) R) := by
        have hsmul_cont : ContinuousOn (fun y : Plane => σ • y) (Metric.closedBall 0 R) :=
          ((continuous_const (y := σ)).smul continuous_id).continuousOn
        have hcomp_f : ContinuousOn G (Metric.closedBall 0 R) :=
          hf.continuousOn.comp hsmul_cont hmap_closed
        have hcomp_w : ContinuousOn W (Metric.closedBall 0 R) :=
          hw.continuousOn.comp hsmul_cont hmap_closed
        exact (hcomp_f.pow 2).mul hcomp_w
      exact (hc_closed.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        Metric.ball_subset_closedBall
    have hsq_le2 : sqInt r₁ (fun y => (G y) ^ 2 * W y) ≤
        ∫ y in Metric.ball (0 : Plane) R, (G y) ^ 2 * W y :=
      sqInt_le_setIntegral_ball hr₁_pos.le hR.le hr₁_R hcG2W hint_ball fun y hy =>
        mul_nonneg (sq_nonneg _) (hw_pos (σ • y) (hmap_ball y hy)).le
    have hscale_int : (∫ y in Metric.ball (0 : Plane) R, (G y) ^ 2 * W y) =
        eig * ∫ x in Metric.ball (0 : Plane) (R / Real.sqrt eig), f x ^ 2 * w x := by
      have hsm := setIntegral_ball_smul hσ_pos hR (fun x => f x ^ 2 * w x)
      have hrad : σ * R = R / Real.sqrt eig := by
        dsimp only [σ]; rw [div_eq_mul_inv, mul_comm]
      rw [hrad] at hsm
      have hmul := congrArg (eig * ·) hsm
      rw [← mul_assoc, mul_comm eig (σ ^ 2), hσ_sq, one_mul] at hmul
      exact hmul.symm
    calc sqInt r₁ (fun y => (G y) ^ 2)
        ≤ w_min⁻¹ * sqInt r₁ (fun y => (G y) ^ 2 * W y) := hsq_le1
      _ ≤ w_min⁻¹ * ∫ y in Metric.ball (0 : Plane) R, (G y) ^ 2 * W y :=
          mul_le_mul_of_nonneg_left hsq_le2 (inv_nonneg.mpr hw_min_pos.le)
      _ = w_min⁻¹ * (eig * ∫ x in Metric.ball (0 : Plane) (R / Real.sqrt eig), f x ^ 2 * w x) := by
          rw [hscale_int]
      _ = w_min⁻¹ * eig * ∫ x in Metric.ball (0 : Plane) (R / Real.sqrt eig), f x ^ 2 * w x := by
          ring
  calc ‖iteratedFDeriv ℝ j f 0‖ ^ 2
      ≤ (2 : ℝ) ^ (2 * j) * (4 * C_pt) * C_ind * eig ^ j * energyTotal 0 r₁ G := hnorm_bound
    _ ≤ (2 : ℝ) ^ (2 * j) * (4 * C_pt) * C_ind * eig ^ j *
          (w_min⁻¹ * eig * ∫ x in Metric.ball (0 : Plane) (R / Real.sqrt eig), f x ^ 2 * w x) :=
        mul_le_mul_of_nonneg_left hE0_bound (by positivity)
    _ = C * eig ^ (j + 1) *
          ∫ x in Metric.ball (0 : Plane) (R / Real.sqrt eig), f x ^ 2 * w x := by
        have hC_eq : C = (2 : ℝ) ^ (2 * j) * (4 * C_pt) * C_ind * w_min⁻¹ := rfl
        rw [hC_eq, pow_succ]
        ring

private lemma contDiff_sphereDensity : ContDiff ℝ ⊤ sphereDensity := by
  have hnorm2 : ContDiff ℝ ⊤ (fun x : Plane => ‖x‖ ^ 2) := by
    have heq : (fun x : Plane => ‖x‖ ^ 2) = fun x : Plane => inner ℝ x x := by
      funext x; exact (real_inner_self_eq_norm_sq x).symm
    rw [heq]
    exact contDiff_id.inner ℝ contDiff_id
  have hbase : ContDiff ℝ ⊤ (fun x : Plane => (1 + ‖x‖ ^ 2 / 4) ^ 2) :=
    (contDiff_const.add (hnorm2.div_const 4)).pow 2
  have hne : ∀ x : Plane, (1 + ‖x‖ ^ 2 / 4) ^ 2 ≠ 0 := fun x => by
    have : 0 < 1 + ‖x‖ ^ 2 / 4 := by positivity
    positivity
  exact hbase.inv hne

private lemma sphereDensity_pos (x : Plane) : 0 < sphereDensity x := by
  unfold sphereDensity
  have : 0 < 1 + ‖x‖ ^ 2 / 4 := by positivity
  positivity

private lemma arctan_le_self {u : ℝ} (hu : 0 ≤ u) : Real.arctan u ≤ u := by
  let h : ℝ → ℝ := fun t => t - Real.arctan t
  have hderiv : ∀ t : ℝ, HasDerivAt h (1 - 1 / (1 + t ^ 2)) t :=
    fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
  have hmono : Monotone h := by
    refine monotone_of_deriv_nonneg (fun t => (hderiv t).differentiableAt) fun t => ?_
    rw [(hderiv t).deriv]
    have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
    have h2 : 1 / (1 + t ^ 2) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact h1
    linarith
  have h0u := hmono hu
  simp only [h, Real.arctan_zero, sub_zero] at h0u
  linarith

private lemma conjunct2 :
    ∀ (R : ℝ), 0 < R → ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 0 < n → ∀ f : Plane → ℝ, ContDiff ℝ ⊤ f →
        let eig : ℝ := (n : ℝ) * (n + 1)
        (∀ x, lap f x + eig * sphereDensity x * f x = 0) →
        Integrable (fun x => f x^2 * sphereDensity x) volume →
        ‖iteratedFDeriv ℝ j f 0‖^2 ≤ C * eig^(j+1) *
          (∫ x in sphereBall (R / Real.sqrt eig), f x ^ 2 * sphereDensity x) := by
  intro R hR j
  set R₁ : ℝ := min 1 R
  have hR₁_pos : 0 < R₁ := lt_min zero_lt_one hR
  have hR₁_lt2 : R₁ < 2 := lt_of_le_of_lt (min_le_left 1 R) (by norm_num)
  have hR₁_leR : R₁ ≤ R := min_le_right 1 R
  obtain ⟨C, hC_pos, hC⟩ := conjunct1 sphereDensity 2 R₁ hR₁_pos hR₁_lt2
    contDiff_sphereDensity.contDiffOn (fun x _ => sphereDensity_pos x) j
  refine ⟨C, hC_pos, fun n hn f hf hpde hint => ?_⟩
  set eig : ℝ := (n : ℝ) * (n + 1)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have heig_ge1 : (1 : ℝ) ≤ eig := by dsimp only [eig]; nlinarith
  have heig_pos : 0 < eig := by linarith
  have hsq_pos : 0 < Real.sqrt eig := Real.sqrt_pos.mpr heig_pos
  have h1 := hC eig f heig_ge1 hf.contDiffOn (fun x _ => hpde x)
  have hsub : Metric.ball (0 : Plane) (R₁ / Real.sqrt eig) ⊆ sphereBall (R / Real.sqrt eig) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    show 2 * Real.arctan (‖x‖ / 2) < R / Real.sqrt eig
    have harctan : Real.arctan (‖x‖ / 2) ≤ ‖x‖ / 2 :=
      arctan_le_self (div_nonneg (norm_nonneg x) (by norm_num))
    have hdiv : R₁ / Real.sqrt eig ≤ R / Real.sqrt eig :=
      div_le_div_of_nonneg_right hR₁_leR hsq_pos.le
    linarith
  have hint_le : (∫ x in Metric.ball (0 : Plane) (R₁ / Real.sqrt eig), f x ^ 2 * sphereDensity x) ≤
      ∫ x in sphereBall (R / Real.sqrt eig), f x ^ 2 * sphereDensity x :=
    setIntegral_mono_set hint.integrableOn
      (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (sphereDensity_pos x).le)
      (Filter.Eventually.of_forall hsub)
  exact le_trans h1 (mul_le_mul_of_nonneg_left hint_le (by positivity))

theorem main_proof :
    (∀ (w : Plane → ℝ) (r₀ R : ℝ), 0 < R → R < r₀ →
      ContDiffOn ℝ ⊤ w (Metric.ball 0 r₀) → (∀ x ∈ Metric.ball 0 r₀, 0 < w x) →
      ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ (eig : ℝ) (f : Plane → ℝ), 1 ≤ eig →
          ContDiffOn ℝ ⊤ f (Metric.ball 0 r₀) →
          (∀ x ∈ Metric.ball 0 r₀, lap f x + eig * w x * f x = 0) →
          ‖iteratedFDeriv ℝ j f 0‖^2 ≤ C * eig^(j+1) *
            (∫ x in Metric.ball 0 (R / Real.sqrt eig), f x ^ 2 * w x)) ∧
    (∀ (R : ℝ), 0 < R → ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 0 < n → ∀ f : Plane → ℝ, ContDiff ℝ ⊤ f →
        let eig : ℝ := (n : ℝ) * (n + 1)
        (∀ x, lap f x + eig * sphereDensity x * f x = 0) →
        Integrable (fun x => f x^2 * sphereDensity x) volume →
        ‖iteratedFDeriv ℝ j f 0‖^2 ≤ C * eig^(j+1) *
          (∫ x in sphereBall (R / Real.sqrt eig), f x ^ 2 * sphereDensity x)) :=
  ⟨conjunct1, conjunct2⟩

end MainConjuncts

end Mo348826Proof

theorem OMA.solution : type_of% @OMA.S_mo_348826.main :=
  Mo348826Proof.main_proof
