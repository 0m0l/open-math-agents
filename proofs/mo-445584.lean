import OMAStatements.S_mo_445584

/-!
Proof that `f ^ (-a)` is locally integrable on the open unit ball `B`.

* `quad_growth`: there are `δ, c > 0` with `f x ≥ f 0 + c ‖x‖²` for `‖x‖ < δ`. The Hessian
  `H = D²f(0)` is coercive (`H x x ≥ l ‖x‖²`, compactness of the unit sphere), `∇f(0) = 0`, and
  `∇f(y) = H y + o(‖y‖)`. So along a ray, `s ↦ f (s • x) - (l/4) s² ‖x‖²` has nonnegative
  derivative on `[0, 1]` and is therefore monotone.
* Away from the origin `f > 0` on `B`: a zero of `f ≥ 0` would be a local minimum, hence a
  stationary point. So on a compact `K ⊆ B`, `f ≥ m > 0` outside the ball of radius `δ`.
* Hence on `K`, `f ^ (-a) ≤ c ^ (-a) ‖x‖ ^ (-2a) + m ^ (-a) + f 0 ^ (-a)`, and `‖x‖ ^ (-2a)` is
  integrable on the unit ball because `2a < d`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

namespace OMA.P445584

/-- Quadratic growth at a minimum with positive definite second derivative. -/
lemma quad_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f (ball 0 1)) (hmin : ∀ x ∈ ball (0 : E) 1, f 0 ≤ f x)
    (hH : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) 0 v v) :
    ∃ δ > 0, ∃ c > 0, ∀ x : E, ‖x‖ < δ → f 0 + c * ‖x‖ ^ 2 ≤ f x := by
  set H := fderiv ℝ (fderiv ℝ f) 0 with hHdef
  -- coercivity of the Hessian
  obtain ⟨l, hl, hHl⟩ : ∃ l > 0, ∀ x : E, l * ‖x‖ ^ 2 ≤ H x x := by
    by_cases hne : (sphere (0 : E) 1).Nonempty
    · have hcont : ContinuousOn (fun v : E => H v v) (sphere (0 : E) 1) :=
        (H.continuous.clm_apply continuous_id).continuousOn
      obtain ⟨u, hu, humin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hcont
      refine ⟨H u u, hH u (ne_zero_of_mem_unit_sphere ⟨u, hu⟩), fun x => ?_⟩
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        have hmem : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
          simp [norm_smul, hx']
        have h1 : H u u ≤ H (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) := humin hmem
        have h2 : H (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) = (‖x‖⁻¹) ^ 2 * H x x := by
          simp [map_smul, smul_eq_mul]; ring
        rw [h2] at h1
        have h3 : (‖x‖⁻¹) ^ 2 * H x x * ‖x‖ ^ 2 = H x x := by field_simp
        nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)]
    · refine ⟨1, one_pos, fun x => ?_⟩
      have hx : x = 0 := by
        by_contra hx
        exact hne ⟨‖x‖⁻¹ • x, by simp [norm_smul, norm_ne_zero_iff.mpr hx]⟩
      simp [hx]
  have h0 : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self one_pos
  have hdiff : ∀ y ∈ ball (0 : E) 1, DifferentiableAt ℝ f y := fun y hy =>
    (hf.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have hf0 : fderiv ℝ f 0 = 0 :=
    IsLocalMin.fderiv_eq_zero (Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hmin)
  have hH' : HasFDerivAt (fderiv ℝ f) H 0 :=
    (((hf.contDiffAt (isOpen_ball.mem_nhds h0)).fderiv_right (m := 1)
      (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨δ0, hδ0, hball⟩ := Metric.eventually_nhds_iff.mp (hH'.isLittleO.bound (half_pos hl))
  refine ⟨min δ0 1, lt_min hδ0 one_pos, l / 4, by positivity, fun x hx => ?_⟩
  have hxδ : ‖x‖ < δ0 := hx.trans_le (min_le_left _ _)
  have hx1 : ‖x‖ < 1 := hx.trans_le (min_le_right _ _)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ‖t • x‖ ≤ ‖x‖ := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (s • x) - l / 4 * s ^ 2 * ‖x‖ ^ 2)
      (fderiv ℝ f (t • x) x - l / 4 * (2 * t) * ‖x‖ ^ 2) t := by
    intro t ht
    have hy : t • x ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr ((hmem t ht).trans_lt hx1)
    have h1 : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have h2 := (hdiff _ hy).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun s : ℝ => l / 4 * s ^ 2 * ‖x‖ ^ 2) (l / 4 * (2 * t) * ‖x‖ ^ 2) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (l / 4)).mul_const (‖x‖ ^ 2)
    exact h2.sub h3
  have hmono : MonotoneOn (fun s : ℝ => f (s • x) - l / 4 * s ^ 2 * ‖x‖ ^ 2) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht' := interior_subset ht
    rw [(hder t ht').deriv]
    have hb := hball (y := t • x)
      (by simpa [dist_zero_right] using (hmem t ht').trans_lt hxδ)
    simp only [hf0, sub_zero] at hb
    have hb2 := (fderiv ℝ f (t • x) - H (t • x)).le_opNorm x
    have hb3 : (fderiv ℝ f (t • x) - H (t • x)) x = fderiv ℝ f (t • x) x - t * H x x := by
      simp [map_smul]
    have hb5 : ‖t • x‖ = t * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg ht'.1]
    rw [hb3, Real.norm_eq_abs] at hb2
    rw [hb5] at hb
    have hb6 := (abs_le.mp hb2).1
    have hb7 := mul_le_mul_of_nonneg_right hb (norm_nonneg x)
    have hb8 := mul_le_mul_of_nonneg_left (hHl x) ht'.1
    nlinarith
  have := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [zero_smul, one_smul] at this
  linarith

end OMA.P445584

open OMA.P445584 in
theorem OMA.solution : type_of% @OMA.S_mo_445584.main := by
  intro d a f ha had hf hnn hmin hgrad hH
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · norm_num at had; linarith
    · exact h
  obtain ⟨δ, hδ, c, hc, hq⟩ := quad_growth f hf hmin hH
  have hB : IsOpen (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := isOpen_ball
  have h0B : (0 : EuclideanSpace ℝ (Fin d)) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    mem_ball_self one_pos
  rw [locallyIntegrableOn_iff hB.isLocallyClosed]
  intro K hKB hK
  -- `f > 0` away from the origin
  have hpos : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, x ≠ 0 → 0 < f x := by
    intro x hx hx0
    refine lt_of_le_of_ne (hnn x hx) fun h0 => hgrad x hx hx0 ?_
    exact IsLocalMin.fderiv_eq_zero (Filter.mem_of_superset (hB.mem_nhds hx) fun y hy => by
      show f x ≤ f y
      rw [← h0]; exact hnn y hy)
  -- `f` is bounded below on `K` away from the origin
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ x ∈ K \ ball (0 : EuclideanSpace ℝ (Fin d)) δ, m ≤ f x := by
    have hK' : IsCompact (K \ ball (0 : EuclideanSpace ℝ (Fin d)) δ) := hK.diff isOpen_ball
    rcases (K \ ball (0 : EuclideanSpace ℝ (Fin d)) δ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨x0, hx0, hmin0⟩ :=
        hK'.exists_isMinOn hne (hf.continuousOn.mono (sdiff_subset.trans hKB))
      refine ⟨f x0, hpos x0 (hKB hx0.1) ?_, fun x hx => hmin0 hx⟩
      rintro rfl
      exact hx0.2 (mem_ball_self hδ)
  have hg1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ (-(2 * a)))
      (ball 0 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2 * a) (by simpa using hd)
      (by rw [finrank_euclideanSpace_fin]; linarith) (Eventually.of_forall fun x => ?_)
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul]
  have hg : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) =>
      c ^ (-a) * ‖x‖ ^ (-(2 * a)) + (m ^ (-a) + f 0 ^ (-a))) K volume :=
    ((hg1.mono_set hKB).const_mul _).add (integrableOn_const hK.measure_lt_top.ne)
  have hmeas : AEStronglyMeasurable (fun x => f x ^ (-a)) (volume.restrict K) := by
    have := (hf.continuousOn.aestronglyMeasurable (μ := volume) measurableSet_ball).aemeasurable
    exact ((this.pow_const (-a)).aestronglyMeasurable).mono_measure
      (Measure.restrict_mono hKB le_rfl)
  refine Integrable.mono' hg hmeas ?_
  refine (ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall fun x hxK => ?_)
  have hxB := hKB hxK
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnn x hxB) _)]
  have hA : 0 ≤ c ^ (-a) * ‖x‖ ^ (-(2 * a)) := by positivity
  have hM : 0 ≤ m ^ (-a) := by positivity
  have hF : 0 ≤ f 0 ^ (-a) := Real.rpow_nonneg (hnn 0 h0B) _
  rcases eq_or_ne x 0 with rfl | hx0
  · linarith
  by_cases hxδ : ‖x‖ < δ
  · have h1 : c * ‖x‖ ^ 2 ≤ f x := by linarith [hq x hxδ, hnn 0 h0B]
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h2 : f x ^ (-a) ≤ (c * ‖x‖ ^ 2) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    have h3 : (c * ‖x‖ ^ 2) ^ (-a) = c ^ (-a) * ‖x‖ ^ (-(2 * a)) := by
      rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hxn.le]
      congr 2
      push_cast; ring
    linarith
  · have h1 : m ≤ f x := hmK x ⟨hxK, fun h => hxδ (mem_ball_zero_iff.mp h)⟩
    have h2 : f x ^ (-a) ≤ m ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos hm h1 (by linarith)
    linarith
