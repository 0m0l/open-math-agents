import OMAStatements.S_mo_178127

open MeasureTheory Set Metric Filter Function
open scoped Topology ENNReal Interval Pointwise RealInnerProductSpace
namespace NP
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := sphere (0 : E n) 1
noncomputable abbrev σ (n : ℕ) := OMA.S_mo_178127.unitSphereMeasure n
@[simp] theorem sn {n : ℕ} (ω : S n) : ‖ω.val‖ = 1 := by simpa [mem_sphere, dist_zero_right] using ω.property
instance (n : ℕ) : CompactSpace (S n) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E n) 1)
instance (n : ℕ) : IsFiniteMeasure (σ n) := by unfold σ OMA.S_mo_178127.unitSphereMeasure; infer_instance
noncomputable def K₀ {n : ℕ} (p : ℝ) (z : E n) : ℝ := (‖z‖ ^ (2 : ℕ)) ^ p
noncomputable def K₁ {n : ℕ} (p : ℝ) (z d : E n) : ℝ := 2 * p * K₀ (p-1) z * ⟪z,d⟫
noncomputable def K₂ {n : ℕ} (p : ℝ) (z d : E n) : ℝ :=
  2 * p * (2 * (p-1) * K₀ (p-2) z * ⟪z,d⟫ ^ 2 + K₀ (p-1) z * ‖d‖ ^ 2)
abbrev V {n : ℕ} (z d : E n) (t : ℝ) (ω : S n) := z + t • d - ω.val
noncomputable def U {n : ℕ} (p : ℝ) (x : E n) : ℝ := ∫ ω, K₀ p (x - ω.val) ∂σ n

noncomputable def sphereL {n : ℕ} (L : E n ≃ₗᵢ[ℝ] E n) : S n ≃ᵐ S n :=
  { toFun := fun ω => ⟨L ω.val, by simp⟩
    invFun := fun ω => ⟨L.symm ω.val, by simp⟩
    left_inv := fun ω => Subtype.ext (L.symm_apply_apply _)
    right_inv := fun ω => Subtype.ext (L.apply_symm_apply _)
    measurable_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
    measurable_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable }

theorem sphere_pres {n : ℕ} (L : E n ≃ₗᵢ[ℝ] E n) : MeasurePreserving (sphereL L) (σ n) (σ n) := by
  let A := sphereL L
  have hA := A.measurable
  refine ⟨hA, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hA hs]
  change (volume : Measure (E n)).toSphere (A ⁻¹' s) = (volume : Measure (E n)).toSphere s
  rw [Measure.toSphere_apply' _ (hA hs), Measure.toSphere_apply' _ hs]
  congr 1
  have hL : MeasurableEmbedding (⇑L) := L.toMeasurableEquiv.measurableEmbedding
  have hp : (volume : Measure (E n)) (L ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s))) = volume (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    rw [← hL.map_apply, L.measurePreserving.map_eq]
  rw [← hp]
  congr 1
  ext z
  simp only [Set.mem_smul, mem_image, mem_preimage]
  constructor
  · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨A ω, hω, rfl⟩, by simp [A, sphereL]⟩
  · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, he⟩
    refine ⟨r, hr, _, ⟨A.symm ω, by simpa using hω, rfl⟩, L.injective ?_⟩
    simpa [A, sphereL] using he

theorem U_radial {n : ℕ} (p : ℝ) {x y : E n} (h : ‖x‖ = ‖y‖) : U p x = U p y := by
  let L := (Submodule.span ℝ {x-y})ᗮ.reflection
  have hL : L x = y := Submodule.reflection_sub h
  rw [U, U, ← (sphere_pres L).integral_comp (sphereL L).measurableEmbedding (fun ω => K₀ p (y-ω.val))]
  congr 1
  funext ω
  rw [← hL]
  change K₀ p (x - ω.val) = K₀ p (L x - L ω.val)
  rw [← map_sub]
  simp only [K₀, L.norm_map]

theorem DK₀ {n : ℕ} (p : ℝ) (z d : E n) (t : ℝ) (ω : S n) (h : V z d t ω ≠ 0) :
    HasDerivAt (fun s => K₀ p (V z d s ω)) (K₁ p (V z d t ω) d) t := by
  have H : HasDerivAt (fun s => V z d s ω) d t := by
    simpa using (((hasDerivAt_id t).smul_const d).const_add z).sub_const ω.val
  have H' := H.norm_sq.rpow_const (p := p) (Or.inl (pow_ne_zero _ (norm_ne_zero_iff.mpr h)))
  rw [show 2 * ⟪V z d t ω,d⟫ * p * (‖V z d t ω‖ ^ (2 : ℕ)) ^ (p - 1) = K₁ p (V z d t ω) d by unfold K₁ K₀; ring] at H'
  exact H'

theorem DK₁ {n : ℕ} (p : ℝ) (z d : E n) (t : ℝ) (ω : S n) (h : V z d t ω ≠ 0) :
    HasDerivAt (fun s => K₁ p (V z d s ω) d) (K₂ p (V z d t ω) d) t := by
  have H : HasDerivAt (fun s => V z d s ω) d t := by
    simpa using (((hasDerivAt_id t).smul_const d).const_add z).sub_const ω.val
  have J : HasDerivAt (fun s => ⟪V z d s ω,d⟫) (‖d‖ ^ 2) t := by
    simpa [real_inner_self_eq_norm_sq] using H.inner ℝ (hasDerivAt_const t d)
  have T := ((DK₀ (p-1) z d t ω h).mul J).const_mul (2*p)
  have he : 2*p*(K₁ (p-1) (V z d t ω) d * ⟪V z d t ω,d⟫ + K₀ (p-1) (V z d t ω) * ‖d‖^2) = K₂ p (V z d t ω) d := by
    simp only [K₁, K₂, show p - 1 - 1 = p - 2 by ring]
    ring
  rw [he] at T
  simpa only [K₁, Pi.mul_apply, mul_assoc] using T

theorem lapK {n : ℕ} (z : E n) (e : OrthonormalBasis (Fin n) ℝ (E n)) (h : z ≠ 0) :
    ∑ i, K₂ (1 - (n : ℝ)/2) z (e i) = 0 := by
  have H : ∑ i, ⟪z,e i⟫ ^ 2 = ‖z‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using e.sum_sq_norm_inner_right z
  simp only [K₂, e.orthonormal.norm_eq_one, one_pow, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, H, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have P : K₀ (1 - (n : ℝ)/2 - 2) z * ‖z‖ ^ 2 = K₀ (1 - (n : ℝ)/2 - 1) z := by
    unfold K₀
    nth_rw 2 [← Real.rpow_one (‖z‖ ^ (2 : ℕ))]
    rw [← Real.rpow_add (pow_pos (norm_pos_iff.mpr h) _)]
    congr 1
    ring
  rw [mul_assoc (2 * (1 - (n : ℝ)/2 - 1)), P]
  ring

theorem cK {n : ℕ} {T : Type*} [TopologicalSpace T] {s : Set T} {v : T → E n} (hv : Continuous v)
    (hn : ∀ t ∈ s, v t ≠ 0) (p : ℝ) : ContinuousOn (fun t => K₀ p (v t)) s := by
  intro t ht
  exact (hv.norm.pow 2).continuousAt.rpow_const (Or.inl (pow_ne_zero _ (norm_ne_zero_iff.mpr (hn t ht)))) |>.continuousWithinAt

set_option maxHeartbeats 1000000 in
theorem U_cont {n : ℕ} (p b : ℝ) (hb : b < 1) : ContinuousOn (U p : E n → ℝ) (closedBall 0 b) := by
  let F := fun (x : E n) (ω : S n) => K₀ p (x - ω.val)
  have nz (x : E n) (hx : x ∈ closedBall (0:E n) b) (ω : S n) : x - ω.val ≠ 0 := by
    intro h
    have hh : ‖x‖ ≤ b := by simpa [mem_closedBall, dist_zero_right] using hx
    rw [sub_eq_zero.mp h, sn] at hh
    exact (not_le.mpr hb) hh
  have C : ContinuousOn (uncurry F) (closedBall 0 b ×ˢ univ) :=
    cK (continuous_fst.sub (continuous_subtype_val.comp continuous_snd)) (fun q hq => nz q.1 hq.1 q.2) p
  have FC (x : E n) (hx : x ∈ closedBall 0 b) : Continuous (F x) := by
    rw [← continuousOn_univ]
    exact cK (continuous_const.sub continuous_subtype_val) (fun ω _ => nz x hx ω) p
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:E n) b).prod (isCompact_univ (X := S n))).exists_bound_of_continuousOn C
  change ContinuousOn (fun x => ∫ ω, F x ω ∂σ n) _
  apply continuousOn_of_dominated (F := F) (μ := σ n) (bound := fun _ => B)
  · exact fun x hx => (FC x hx).aestronglyMeasurable
  · exact fun x hx => Eventually.of_forall (fun ω => hB (x,ω) ⟨hx, mem_univ _⟩)
  · exact integrable_const B
  · exact Eventually.of_forall (fun ω => cK (continuous_id.sub continuous_const) (fun x hx => nz x hx ω) p)

set_option maxHeartbeats 1000000 in
theorem diff_int {n : ℕ} {F G : ℝ → S n → ℝ} {d : ℝ}
    (hF : ContinuousOn (uncurry F) (Icc (-d) d ×ˢ univ))
    (hG : ContinuousOn (uncurry G) (Icc (-d) d ×ˢ univ))
    (hD : ∀ t ∈ Icc (-d) d, ∀ ω, HasDerivAt (fun s => F s ω) (G t ω) t)
    {t : ℝ} (ht : t ∈ Ioo (-d) d) :
    HasDerivAt (fun s => ∫ ω, F s ω ∂σ n) (∫ ω, G t ω ∂σ n) t := by
  have slice (Q : ℝ → S n → ℝ) (hq : ContinuousOn (uncurry Q) (Icc (-d) d ×ˢ univ)) (a : ℝ) (ha : a ∈ Icc (-d) d) : Continuous (Q a) := by
    have hc : Continuous (fun ω : S n => (a, ω)) := continuous_const.prodMk continuous_id
    exact continuousOn_univ.mp (hq.comp hc.continuousOn (fun _ _ => ⟨ha, mem_univ _⟩))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_univ (X := S n))).exists_bound_of_continuousOn hG
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) (μ := σ n) (bound := fun _ => C)
    (Icc_mem_nhds ht.1 ht.2) ?_ ((slice F hF _ (Ioo_subset_Icc_self ht)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ((slice G hG _ (Ioo_subset_Icc_self ht)).aestronglyMeasurable) ?_ (integrable_const C) ?_).2
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with a ha using (slice F hF a ha).aestronglyMeasurable
  · exact Eventually.of_forall (fun ω a ha => hC (a,ω) ⟨ha, mem_univ _⟩)
  · exact Eventually.of_forall (fun ω a ha => hD a ha ω)

set_option maxHeartbeats 1000000 in
theorem U_line {n : ℕ} (p : ℝ) (z d : E n) (hz : ‖z‖ < 1) :
    (∀ᶠ t in 𝓝 0, HasDerivAt (fun s => U p (z + s • d)) (∫ ω, K₁ p (V z d t ω) d ∂σ n) t) ∧
      HasDerivAt (fun t => ∫ ω, K₁ p (V z d t ω) d ∂σ n) (∫ ω, K₂ p (z - ω.val) d ∂σ n) 0 := by
  have H : Continuous fun t : ℝ => z + t • d := continuous_const.add (continuous_id.smul continuous_const)
  have hz' : ball (0 : E n) 1 ∈ 𝓝 ((fun t : ℝ => z + t • d) 0) := by
    apply isOpen_ball.mem_nhds
    simpa [mem_ball, dist_zero_right] using hz
  have h : ∀ᶠ t : ℝ in 𝓝 0, z + t • d ∈ ball (0 : E n) 1 := H.continuousAt.preimage_mem_nhds hz'
  obtain ⟨a,ha,hA⟩ := Metric.mem_nhds_iff.mp h
  let b := a/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hv (t : ℝ) (ht : t ∈ Icc (-b) b) (ω : S n) : V z d t ω ≠ 0 := by
    have ht' : t ∈ ball 0 a := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1, show b = a/2 from rfl], by linarith [ht.2, show b = a/2 from rfl]⟩
    have hh : z + t • d ∈ ball (0 : E n) 1 := hA ht'
    intro he
    exact (by simpa [sub_eq_zero.mp he, mem_ball, dist_zero_right] using hh : False)
  have HC : Continuous fun q : ℝ × S n => V z d q.1 q.2 := (H.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)
  have H0 (p' : ℝ) : ContinuousOn (fun q : ℝ × S n => K₀ p' (V z d q.1 q.2)) (Icc (-b) b ×ˢ univ) := cK HC (fun q hq => hv q.1 hq.1 q.2) p'
  have HI : Continuous fun q : ℝ × S n => ⟪V z d q.1 q.2,d⟫ := HC.inner continuous_const
  have H1 : ContinuousOn (fun q : ℝ × S n => K₁ p (V z d q.1 q.2) d) (Icc (-b) b ×ˢ univ) :=
    (continuousOn_const.mul (H0 (p-1))).mul HI.continuousOn
  have H2 : ContinuousOn (fun q : ℝ × S n => K₂ p (V z d q.1 q.2) d) (Icc (-b) b ×ˢ univ) :=
    continuousOn_const.mul (((continuousOn_const.mul (H0 (p-2))).mul (HI.pow 2).continuousOn).add ((H0 (p-1)).mul continuousOn_const))
  have t0 : (0:ℝ) ∈ Ioo (-b) b := ⟨neg_lt_zero.mpr hb, hb⟩
  constructor
  · filter_upwards [Ioo_mem_nhds t0.1 t0.2] with t ht
    exact diff_int (H0 p) H1 (fun s hs ω => DK₀ p z d s ω (hv s hs ω)) ht
  · simpa [V] using diff_int H1 H2 (fun s hs ω => DK₁ p z d s ω (hv s hs ω)) t0

theorem nonpos_d2 {f g : ℝ → ℝ} {a : ℝ} (hm : IsLocalMax f 0)
    (hf : ∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t) (hg : HasDerivAt g a 0) : a ≤ 0 := by
  by_contra! ha
  have H0 : HasDerivAt f (g 0) 0 := mem_of_mem_nhds (s := {t : ℝ | HasDerivAt f (g t) t}) hf
  have h0 : g 0 = 0 := hm.hasDerivAt_eq_zero H0
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t := by
    have hp := hg.tendsto_slope_zero_right.eventually (lt_mem_nhds ha)
    filter_upwards [hp, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht'
    have ht0 : 0 < t := ht'
    have hh' : 0 < g t / t := by simpa [h0, div_eq_mul_inv, mul_comm] using ht
    exact (div_pos_iff_of_pos_right ht0).mp hh'
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 (hh.and ((hf.and hm).filter_mono nhdsWithin_le_nhds))
  have h' (t : ℝ) (ht : 0 < t) (htδ : t < δ) : 0 < g t ∧ HasDerivAt f (g t) t ∧ f t ≤ f 0 :=
    h ⟨by simpa [Real.dist_eq, abs_of_pos ht] using htδ, ht⟩
  have mon : StrictMonoOn f (Icc 0 (δ/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · intro t ht
      have hT : HasDerivAt f (g t) t := by
        by_cases hz : t = 0
        · subst t; exact H0
        · exact (h' t (lt_of_le_of_ne ht.1 (Ne.symm hz)) (by linarith [ht.2])).2.1
      exact hT.continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨h1,h2,_⟩ := h' t ht.1 (by linarith [ht.2])
      rwa [h2.deriv]
  have hp : 0 < δ/2 := by positivity
  have Hlt := mon (left_mem_Icc.mpr hp.le) (right_mem_Icc.mpr hp.le) hp
  exact Hlt.not_ge (h' _ hp (by linarith)).2.2

set_option maxHeartbeats 1000000 in
theorem U_le {n : ℕ} (hn : 3 ≤ n) (s : ℝ) (z y : E n) (b : ℝ) (hb : b < 1) (hz : ‖z‖ ≤ b) (hy : ‖y‖ = b) :
    s * U (1-(n:ℝ)/2) z ≤ s * U (1-(n:ℝ)/2) y := by
  let p := 1-(n:ℝ)/2
  by_contra! hh
  let δ := (s * U p z - s * U p y) / (b^2 + 1)
  have hd : 0 < δ := div_pos (sub_pos.mpr hh) (by positivity)
  let W := fun w : E n => s * U p w + δ * ‖w‖^2
  have Z : z ∈ closedBall (0 : E n) b := by simpa [mem_closedBall, dist_zero_right] using hz
  have hW : ContinuousOn W (closedBall 0 b) := ((U_cont p b hb).const_mul s).add ((continuous_norm.pow 2).continuousOn.const_mul δ)
  obtain ⟨w, hw, hm⟩ := (isCompact_closedBall (0:E n) b).exists_isMaxOn ⟨z,Z⟩ hW
  have hw' : ‖w‖ ≤ b := by simpa [mem_closedBall, dist_zero_right] using hw
  have hwi : ‖w‖ < b := by
    refine lt_of_le_of_ne hw' fun he => ?_
    have HH : W z ≤ W w := hm Z
    have hh' : s * U p z - s * U p y = δ * (b^2 + 1) := by
      dsimp [δ]
      field_simp
    dsimp [W] at HH
    rw [U_radial p (he.trans hy.symm), he] at HH
    linarith [mul_nonneg hd.le (sq_nonneg ‖z‖)]
  have hwm : IsLocalMax W w := hm.isLocalMax (mem_of_superset (ball_mem_nhds w (sub_pos.mpr hwi)) (by
    intro v hv
    rw [mem_closedBall, dist_zero_right]
    have hv' : ‖v-w‖ < b - ‖w‖ := by simpa [mem_ball, dist_eq_norm] using hv
    have h := norm_add_le (v-w) w
    rw [sub_add_cancel] at h
    linarith))
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have htrace : ∀ i, s * (∫ ω, K₂ p (w - ω.val) (e i) ∂σ n) + 2 * δ * ‖e i‖^2 ≤ 0 := by
    intro i
    let d := e i
    have H : Continuous fun t : ℝ => w + t • d := continuous_const.add (continuous_id.smul continuous_const)
    have hm' : IsLocalMax (fun t : ℝ => W (w + t • d)) 0 := by
      have ht : Tendsto (fun t : ℝ => w + t • d) (𝓝 0) (𝓝 w) := by
        simpa only [zero_smul, add_zero] using (H.continuousAt (x := (0:ℝ))).tendsto
      have hM : ∀ᶠ v in 𝓝 w, W v ≤ W w := hwm
      change ∀ᶠ t : ℝ in 𝓝 0, W (w + t • d) ≤ W (w + (0:ℝ) • d)
      simpa only [zero_smul, add_zero] using ht.eventually hM
    obtain ⟨J,J'⟩ := U_line p w d (hwi.trans hb)
    have L (t : ℝ) : HasDerivAt (fun t : ℝ => w + t • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add w
    refine nonpos_d2 hm' (g := fun t => s * (∫ ω, K₁ p (V w d t ω) d ∂σ n) + δ * (2 * ⟪w + t • d,d⟫)) ?_ ?_
    · filter_upwards [J] with t ht
      exact (ht.const_mul s).add ((L t).norm_sq.const_mul δ)
    · have H' : HasDerivAt (fun t : ℝ => ⟪w + t • d,d⟫) (‖d‖^2) 0 := by
        simpa [real_inner_self_eq_norm_sq] using (L 0).inner ℝ (hasDerivAt_const 0 d)
      have Q := (J'.const_mul s).add ((H'.const_mul 2).const_mul δ)
      rw [show δ * (2 * ‖d‖^2) = 2 * δ * ‖d‖^2 by ring] at Q
      exact Q
  have hz' (ω : S n) : w - ω.val ≠ 0 := by
    intro he
    have H := hwi.trans hb
    rw [sub_eq_zero.mp he, sn] at H
    exact lt_irrefl _ H
  have int2 (i : Fin n) : Integrable (fun ω : S n => K₂ p (w - ω.val) (e i)) (σ n) := by
    have v : Continuous (fun ω : S n => w - ω.val) := continuous_const.sub continuous_subtype_val
    have hk (a : ℝ) : Continuous (fun ω : S n => K₀ a (w - ω.val)) := continuousOn_univ.mp (cK v (fun ω _ => hz' ω) a)
    have hi : Continuous (fun ω : S n => ⟪w - ω.val,e i⟫) := v.inner continuous_const
    have hc : Continuous (fun ω : S n => K₂ p (w - ω.val) (e i)) :=
      (((((hk (p-2)).const_mul (2*(p-1))).mul (hi.pow 2)).add ((hk (p-1)).mul continuous_const)).const_mul (2*p))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have Q := Finset.sum_nonpos (s := Finset.univ) (fun i _ => htrace i)
  simp only [e.orthonormal.norm_eq_one, one_pow, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at Q
  rw [← integral_finsetSum _ (fun i _ => int2 i), integral_congr_ae (Eventually.of_forall fun ω => lapK _ e (hz' ω)), integral_zero, mul_zero, zero_add] at Q
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact (not_lt_of_ge Q) (by positivity)

noncomputable def k {n : ℕ} (z : E n) : ℝ := (‖z‖ ^ (n-2))⁻¹
@[simp] theorem k_neg {n : ℕ} (z : E n) : k (-z) = k z := by simp [k]
noncomputable def weight {n : ℕ} (r : ℝ) (z : E n) := k z - (r ^ (n-2))⁻¹
noncomputable def cn (n : ℕ) : ℝ := 1 / (((n : ℝ) - 2) * (σ n).real univ)
theorem finrankE (n : ℕ) : Module.finrank ℝ (E n) = n := by simp [E]

theorem K_eq {n : ℕ} (hn : 3 ≤ n) (x : E n) :
    (‖x‖ ^ (2 : ℕ)) ^ (1 - (n : ℝ)/2) = k x := by
  have hcast : ((n-2 : ℕ) : ℝ) = (n : ℝ)-2 := by rw [Nat.cast_sub (by omega)]; norm_num
  calc
    _ = ‖x‖ ^ ((2:ℝ) * (1 - (n:ℝ)/2)) := by rw [Real.rpow_mul (norm_nonneg x)]; norm_num [Real.rpow_natCast]
    _ = k x := by
      rw [show (2:ℝ) * (1 - (n:ℝ)/2) = -((n-2 : ℕ):ℝ) by rw [hcast]; ring, Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]
      rfl

theorem inside {n : ℕ} (hn : 3 ≤ n) (z : E n) (hz : ‖z‖ < 1) :
    (∫ ω : S n, k (z-ω.val) ∂σ n) = (σ n).real univ := by
  let b := (‖z‖ + 1)/2
  have h0 : 0 ≤ b := by dsimp [b]; positivity
  have hb : b < 1 := by dsimp [b]; linarith
  have hz' : ‖z‖ ≤ b := by dsimp [b]; linarith
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let i : Fin n := ⟨0, by omega⟩
  let y := b • e i
  have hy : ‖y‖ = b := by simp [y, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0, e.orthonormal.norm_eq_one]
  have H (w : E n) (hw : ‖w‖ ≤ b) : U (1-(n:ℝ)/2) w = U (1-(n:ℝ)/2) y := by
    have A := U_le hn 1 w y b hb hw hy
    have B := U_le hn (-1) w y b hb hw hy
    linarith
  have Q := (H z hz').trans (H 0 (by simpa using h0)).symm
  simpa [U, K₀, K_eq hn, k, measureReal_def] using Q

set_option maxHeartbeats 1000000 in
theorem shell {n : ℕ} (hn : 3 ≤ n) (z : E n) {r : ℝ} (hr : 0 < r) (he : ‖z‖ ≠ r) :
    (∫ ω : S n, k (r • ω.val - z) ∂σ n) = (σ n).real univ * ((max r ‖z‖) ^ (n-2))⁻¹ := by
  rcases lt_or_gt_of_ne he with hi | ho
  · have hz : ‖r⁻¹ • z‖ < 1 := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, ← div_eq_inv_mul, div_lt_iff₀ hr, hi]
    have H (ω : S n) : r • ω.val - z = -(r • (r⁻¹ • z - ω.val)) := by simp [smul_sub, smul_smul, hr.ne']
    simp only [H, k, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, mul_inv, integral_const_mul, max_eq_left hi.le]
    rw [show (∫ ω : S n, (‖r⁻¹ • z - ω.val‖ ^ (n-2))⁻¹ ∂σ n) = _ from inside hn _ hz, mul_comm]
  · let a := ‖z‖
    have ha : 0 < a := hr.trans ho
    let w := a⁻¹ • z
    have hw : ‖w‖ = 1 := by simp [w, norm_smul, Real.norm_eq_abs, abs_of_pos ha, show ‖z‖ = a from rfl, ha.ne']
    let ρ := r/a
    have hρ' : ‖ρ • w‖ < 1 := by simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos ha, hw, ρ, div_lt_iff₀ ha, show r < a from ho]
    have H (ω : S n) : ‖r • ω.val - z‖ = a * ‖ρ • w - ω.val‖ := by
      have H1 : r • ω.val - z = a • (ρ • ω.val - w) := by
        simp [w, ρ, smul_sub, smul_smul, ha.ne', div_eq_mul_inv, mul_left_comm]
      rw [H1, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      congr 1
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [norm_sub_sq_real, norm_smul, hw, sn, mul_one, real_inner_smul_left]
      rw [real_inner_comm ω.val w]
    simp only [k, H, mul_pow, mul_inv, integral_const_mul, max_eq_right ho.le]
    rw [show (∫ ω : S n, (‖ρ • w - ω.val‖ ^ (n-2))⁻¹ ∂σ n) = _ from inside hn _ hρ', mul_comm]

theorem int_kernel {n : ℕ} (hn : 3 ≤ n) (R : ℝ) : IntegrableOn (k : E n → ℝ) (ball 0 R) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply (integrableOn_fun_norm_addHaar (volume : Measure (E n)) (f := fun t : ℝ => (t ^ (n-2))⁻¹)).2
  rw [finrankE]
  refine ((continuous_id.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := 0) (b := R))).mono_set Ioo_subset_Icc_self).congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) R))] with t ht
  rw [id_eq, smul_eq_mul, show n - 1 = n - 2 + 1 by omega, pow_succ]
  field_simp [(show 0 < t from ht.1).ne']

theorem radial_mass {n : ℕ} (hn : 3 ≤ n) (r : ℝ) (hr : 0 < r) :
    (∫ z : E n in ball 0 r, weight r z) = (σ n).real univ * ((n : ℝ) - 2) * r^2 / (2 * n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let φ : ℝ → ℝ := fun t => (Iio r).indicator (fun s => (s ^ (n-2))⁻¹ - (r ^ (n-2))⁻¹) t
  have h1 : (∫ z : E n in ball 0 r, weight r z) = ∫ z : E n, φ ‖z‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    ext z
    simp [φ, indicator, mem_ball, dist_zero_right, weight, k]
  rw [h1, integral_fun_norm_addHaar volume φ]
  have hσ : (σ n).real univ = (n : ℝ) * (volume : Measure (E n)).real (ball 0 1) := by
    exact ((volume : Measure (E n)).toSphere_real_apply_univ).trans (by rw [finrankE])
  simp only [nsmul_eq_mul, smul_eq_mul, finrankE]
  rw [← mul_assoc, ← hσ]
  have hw : ∀ t ∈ Ioi (0:ℝ), t^(n-1) * φ t = (Ioc 0 r).indicator (fun t => t - (r^(n-2))⁻¹ * t^(n-1)) t := by
    intro t ht
    have ht' : 0 < t := ht
    have he : n - 1 = n - 2 + 1 := by omega
    by_cases htr : t < r
    · simp [φ, htr, htr.le, ht', mul_sub, mul_comm ((r ^ (n-2))⁻¹)]
      rw [he, pow_succ]
      field_simp [ht'.ne']
    · rcases (le_of_not_gt htr).eq_or_lt with rr | rr
      · subst t
        have h : (r ^ (n-2))⁻¹ * r ^ (n-1) = r := by
          rw [he, pow_succ]
          field_simp [hr.ne']
        simp [φ, hr, h]
      · simp [φ, htr, not_le.mpr rr]
  rw [setIntegral_congr_fun measurableSet_Ioi hw, ← integral_indicator measurableSet_Ioi, indicator_indicator,
    inter_eq_right.mpr (show Ioc 0 r ⊆ Ioi (0 : ℝ) from fun _ h => h.1), integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hr.le]
  have hi : IntervalIntegrable (fun t : ℝ => t) volume 0 r := continuous_id.intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t : ℝ => (r^(n-2))⁻¹ * t^(n-1)) volume 0 r :=
    (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul, integral_pow, integral_id]
  have hN : n - 1 + 1 = n := by omega
  have hn2 : n - 2 + 2 = n := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [hN, zero_pow (show n ≠ 0 by omega), sub_zero]
  have hR : r^n = r^(n-2)*r^2 := by rw [← pow_add, hn2]
  rw [hR]
  norm_num
  simp only [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, sub_add_cancel]
  field_simp [hr.ne', hnR]

theorem sig_pos {n : ℕ} (hn : 3 ≤ n) : 0 < (σ n).real univ := by
  change 0 < (volume : Measure (E n)).toSphere.real univ
  rw [Measure.toSphere_real_apply_univ, finrankE]
  apply mul_pos (by exact_mod_cast (show 0 < n by omega))
  exact ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

theorem k_meas {n : ℕ} : Measurable (k : E n → ℝ) := (continuous_norm.pow _).measurable.inv
set_option maxHeartbeats 1500000 in
theorem prod_int {n : ℕ} (hn : 3 ≤ n) {f : E n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (r : ℝ) (x : E n) :
    Integrable (fun q : S n × E n => k (x + r • q.1.val - q.2) * f q.2) ((σ n).prod volume) := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (continuous_norm : Continuous (fun z : E n => ‖z‖)).continuousOn
  let R := M + ‖x‖ + |r| + 1
  let D : E n → ℝ := fun z => B * (ball 0 R).indicator k z
  have hD : Integrable D := ((int_kernel hn R).integrable_indicator measurableSet_ball).const_mul B
  let F := fun (ω : S n) (y : E n) => k (x + r • ω.val - y) * f y
  have HV : Continuous (fun q : S n × E n => x + r • q.1.val - q.2) := by fun_prop
  have hm : Measurable (uncurry F) := (k_meas.comp HV.measurable).mul (hf.measurable.comp measurable_snd)
  have bound (ω : S n) (y : E n) : ‖F ω y‖ ≤ D (y - (x + r • ω.val)) := by
    by_cases hy : f y = 0
    · simp only [F, hy, mul_zero, norm_zero]
      apply mul_nonneg ((norm_nonneg _).trans (hB y))
      unfold indicator
      split_ifs
      · unfold k; positivity
      · exact le_rfl
    · have hY : ‖y‖ ≤ M := by simpa using hM y (subset_tsupport _ hy)
      have hb : y - (x + r • ω.val) ∈ ball 0 R := by
        rw [mem_ball, dist_zero_right]
        have h1 := norm_sub_le y (x + r • ω.val)
        have h2 := norm_add_le x (r • ω.val)
        simp [norm_smul, Real.norm_eq_abs] at h2
        dsimp [R]
        linarith
      have hK : k (x + r • ω.val - y) = k (y - (x + r • ω.val)) := by
        calc
          _ = k (-(y - (x + r • ω.val))) := by rw [neg_sub]
          _ = _ := k_neg _
      simp only [F, D, indicator_of_mem hb, norm_mul, hK]
      rw [Real.norm_of_nonneg (by unfold k; positivity)]
      exact (mul_le_mul_of_nonneg_left (hB y) (by unfold k; positivity)).trans_eq (mul_comm _ _)
  have intD (ω : S n) : Integrable (fun y => D (y - (x + r • ω.val))) :=
    (measurePreserving_sub_right volume _).integrable_comp_of_integrable hD
  have Fi (ω : S n) : Integrable (F ω) := (intD ω).mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (Eventually.of_forall (bound ω))
  change Integrable (uncurry F) _
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨Eventually.of_forall Fi, (integrable_const (∫ z, D z)).mono' ?_ ?_⟩
  · exact hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · filter_upwards with ω
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (integral_mono (Fi ω).norm (intD ω) (bound ω)).trans_eq (integral_sub_right_eq_self D _)

set_option maxHeartbeats 1000000 in
theorem difference {n : ℕ} (hn : 3 ≤ n) {f : E n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (x : E n) {r : ℝ} (hr : 0 < r) :
    OMA.S_mo_178127.newtonianPotential f x - OMA.S_mo_178127.sphericalMean (OMA.S_mo_178127.newtonianPotential f) x r = cn n * (∫ z in ball 0 r, weight r z * f (x+z)) := by
  let D := (σ n).real univ
  have hD : 0 < D := sig_pos hn
  have hσ : σ n ≠ 0 := by intro he; simp [D, he] at hD
  let F := fun (ω : S n) (y : E n) => k (x + r • ω.val - y) * f y
  let J := fun y : E n => ((max r ‖y-x‖) ^ (n-2))⁻¹ * f y
  have hI : Integrable (uncurry F) ((σ n).prod volume) := prod_int hn hf hc r x
  have h0 : Integrable (fun y : E n => k (x-y) * f y) := by
    apply Integrable.of_comp_snd (μ := σ n) _ hσ
    simpa using prod_int hn hf hc 0 x
  have hs : {y : E n | ¬ y ∉ sphere x r} = sphere x r := by
    ext y
    simp only [Set.mem_ofPred_eq, not_not]
  have ha : ∀ᵐ y : E n ∂volume, y ∉ sphere x r := ae_iff.mpr (by
    rw [hs]
    exact (volume : Measure (E n)).addHaar_sphere_of_ne_zero x hr.ne')
  have hAE : (fun y => ∫ ω, F ω y ∂σ n) =ᵐ[volume] (fun y => D * J y) := by
    filter_upwards [ha] with y hy
    have hy' : ‖y-x‖ ≠ r := by simpa [mem_sphere, dist_eq_norm] using hy
    have H (ω : S n) : x + r • ω.val - y = r • ω.val - (y-x) := by abel
    simp only [F, H, integral_mul_const, shell hn _ hr hy', J, D, mul_assoc]
  have hJi : Integrable J := by
    refine (((hI.swap.integral_prod_left).congr hAE).const_mul D⁻¹).congr (Eventually.of_forall fun y => ?_)
    change D⁻¹ * (D * J y) = J y
    rw [← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul]
  have P (a : E n) : OMA.S_mo_178127.newtonianPotential f a = cn n * (∫ y, k (a-y) * f y) := by
    simp only [OMA.S_mo_178127.newtonianPotential, k, cn, measureReal_def, div_eq_mul_inv, integral_const_mul, mul_assoc]
  unfold OMA.S_mo_178127.sphericalMean
  rw [average_eq, smul_eq_mul, P x]
  have H : (fun ω : S n => OMA.S_mo_178127.newtonianPotential f (x+r • ω.val)) = (fun ω => cn n * ∫ y, F ω y) := funext fun ω => P _
  rw [H, integral_const_mul, integral_integral_swap hI, integral_congr_ae hAE, integral_const_mul]
  change cn n * (∫ y, k (x-y) * f y) - D⁻¹ * (cn n * (D * ∫ y, J y)) = _
  rw [show ∀ t : ℝ, D⁻¹ * (cn n * (D * t)) = cn n * t by intro t; field_simp]
  rw [← mul_sub, ← integral_sub h0 hJi]
  congr 1
  rw [← integral_add_left_eq_self (fun y : E n => k (x-y) * f y - J y) x, ← integral_indicator measurableSet_ball]
  congr 1
  funext z
  by_cases hz : ‖z‖ < r
  · rw [indicator_of_mem (by simpa [mem_ball, dist_zero_right] using hz : z ∈ ball 0 r)]
    simp [J, max_eq_left hz.le, weight, sub_mul]
  · rw [indicator_of_notMem (by simpa [mem_ball, dist_zero_right] using hz : z ∉ ball 0 r)]
    simp [J, max_eq_right (le_of_not_gt hz), k]

set_option maxHeartbeats 1000000 in
theorem approx {n : ℕ} (hn : 3 ≤ n) {f : E n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (x : E n) :
    Tendsto (fun r : ℝ => 2 * (n : ℝ) * (cn n * ∫ z in ball 0 r, weight r z * f (x+z)) / r^2) (𝓝[>] 0) (𝓝 (f x)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hσ := sig_pos hn
  have hC : 0 < cn n := by unfold cn; exact div_pos one_pos (mul_pos (by linarith) hσ)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hx : ContinuousAt (fun z : E n => f (x+z)) 0 := hf.continuousAt.comp (continuous_const.add continuous_id).continuousAt
  have hx' : Tendsto (fun z : E n => f (x+z)) (𝓝 0) (𝓝 (f x)) := by simpa using hx.tendsto
  obtain ⟨δ,hδ,Hδ⟩ := Metric.mem_nhds_iff.mp ((Metric.tendsto_nhds.1 hx') (ε/2) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  let μ := (volume : Measure (E n)).restrict (ball 0 r)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let W := weight (n := n) r
  have hWi : Integrable W μ := (int_kernel hn r).sub (integrable_const _)
  have hc' : Continuous (fun z : E n => f (x+z)) := hf.comp (continuous_const.add continuous_id)
  have hF : Integrable (fun z => W z * f (x+z)) μ := by
    simpa only [mul_comm] using hWi.bdd_mul hc'.aestronglyMeasurable (Eventually.of_forall fun z => hB (x+z))
  have hNon : ∀ᵐ z ∂μ, 0 ≤ W z := by
    have hv : ∀ᵐ z : E n ∂volume, z ≠ 0 := ae_iff.mpr (by simpa using (measure_singleton (μ := volume) (0 : E n)))
    have h0 : ∀ᵐ z : E n ∂μ, z ≠ 0 := ae_restrict_le hv
    filter_upwards [h0, ae_restrict_mem (μ := volume) (measurableSet_ball : MeasurableSet (ball (0 : E n) r))] with z hz hz'
    have hz0 := norm_pos_iff.mpr hz
    have hz1 : ‖z‖ ≤ r := le_of_lt (by simpa [mem_ball, dist_zero_right] using hz')
    exact sub_nonneg.mpr ((inv_le_inv₀ (pow_pos hr.1 _) (pow_pos hz0 _)).2 (pow_le_pow_left₀ hz0.le hz1 _))
  have hE : ∀ᵐ z ∂μ, ‖W z * (f (x+z) - f x)‖ ≤ (ε/2) * W z := by
    filter_upwards [hNon, ae_restrict_mem (μ := volume) (measurableSet_ball : MeasurableSet (ball (0 : E n) r))] with z hZ hz
    have hz' : z ∈ ball (0 : E n) δ := ball_subset_ball hr.2.le hz
    have hz'' : ‖f (x+z) - f x‖ < ε/2 := by simpa [Real.dist_eq, Real.norm_eq_abs] using Hδ hz'
    rw [norm_mul, Real.norm_of_nonneg hZ, mul_comm (ε/2)]
    exact mul_le_mul_of_nonneg_left hz''.le hZ
  have hFI : Integrable (fun z => W z * (f (x+z) - f x)) μ := by
    have he : (fun z => W z * (f (x+z) - f x)) = ((fun z => W z * f (x+z)) - (fun z => W z * f x)) := by
      funext z
      change W z * (f (x+z) - f x) = W z * f (x+z) - W z * f x
      exact mul_sub _ _ _
    rw [he]
    exact hF.sub (hWi.mul_const (f x))
  let I := ∫ z, W z * f (x+z) ∂μ
  let M := ∫ z, W z ∂μ
  have H : ‖I - M * f x‖ ≤ (ε/2) * M := by
    dsimp [I,M]
    rw [← integral_mul_const, ← integral_sub hF (hWi.mul_const (f x)), ← integral_const_mul]
    simp_rw [← mul_sub]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hFI.norm (hWi.const_mul _) hE)
  let A := 2 * (n : ℝ) * cn n / r^2
  have hr' : 0 < r := hr.1
  have hN' : 0 < (n:ℝ) := by linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hAM : A * M = 1 := by
    change A * (∫ z : E n in ball 0 r, weight r z) = 1
    rw [radial_mass hn r hr.1]
    unfold A cn
    field_simp [hσ.ne', hr.1.ne', show (n : ℝ) ≠ 0 by linarith, show (n:ℝ) - 2 ≠ 0 by linarith]
  have H' := mul_le_mul_of_nonneg_left H hA.le
  have hL : A * ‖I - M * f x‖ = ‖A * I - f x‖ := by
    calc
      _ = ‖A * (I - M * f x)‖ := by rw [norm_mul, Real.norm_of_nonneg hA.le]
      _ = _ := by rw [mul_sub, ← mul_assoc A, hAM, one_mul]
  rw [hL, mul_left_comm A, hAM, mul_one] at H'
  change dist (2 * (n : ℝ) * (cn n * I) / r^2) (f x) < ε
  rw [Real.dist_eq, ← Real.norm_eq_abs, show 2 * (n:ℝ) * (cn n * I) / r^2 = A * I by dsimp [A]; ring]
  exact H'.trans_lt (by linarith)
end NP

theorem OMA.solution : type_of% @OMA.S_mo_178127.main := by
  intro n hn f hf hc x
  dsimp only
  refine (NP.approx hn hf hc x).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  rw [NP.difference hn hf hc x hr]
