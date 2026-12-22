import OMAStatements.S_mo_319082

open Filter Set OMA.S_mo_319082
open scoped Topology NNReal ContDiff

namespace OMA.P_mo_319082

private noncomputable def initialCurve (x : ℝ) := x ^ 2 * |x|

private noncomputable def firstDerivative (x : ℝ) := 3 * x * |x|

private noncomputable def secondDerivative (x : ℝ) := 6 * |x|

private lemma initialCurve_hasDerivAt (x : ℝ) :
    HasDerivAt initialCurve (firstDerivative x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := ((hasDerivAt_id x).pow 2).mul (hasDerivAt_abs_neg hx)
    convert h using 1 <;> first | rfl | (simp [firstDerivative, abs_of_neg hx] <;> ring)
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun t : ℝ => t * |t|) (𝓝[≠] (0 : ℝ))
        (𝓝 (firstDerivative 0)) := by
      have hc : Continuous (fun t : ℝ => t * |t|) := continuous_id.mul continuous_abs
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
      simpa [firstDerivative] using ht
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp [initialCurve]
    field_simp [ht'] <;> ring
  · have h := ((hasDerivAt_id x).pow 2).mul (hasDerivAt_abs_pos hx)
    convert h using 1 <;> first | rfl | (simp [firstDerivative, abs_of_pos hx] <;> ring)

private lemma firstDerivative_hasDerivAt (x : ℝ) :
    HasDerivAt firstDerivative (secondDerivative x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := (((hasDerivAt_id x).const_mul 3).mul (hasDerivAt_abs_neg hx))
    convert h using 1 <;> first | rfl | (simp [secondDerivative, abs_of_neg hx] <;> ring)
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun t : ℝ => 3 * |t|) (𝓝[≠] (0 : ℝ))
        (𝓝 (secondDerivative 0)) := by
      have hc : Continuous (fun t : ℝ => 3 * |t|) := continuous_const.mul continuous_abs
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
      simpa [secondDerivative] using ht
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp [firstDerivative]
    field_simp [ht'] <;> ring
  · have h := (((hasDerivAt_id x).const_mul 3).mul (hasDerivAt_abs_pos hx))
    convert h using 1 <;> first | rfl | (simp [secondDerivative, abs_of_pos hx] <;> ring)

private lemma deriv_initialCurve : deriv initialCurve = firstDerivative :=
  funext fun x => (initialCurve_hasDerivAt x).deriv

private lemma deriv_firstDerivative : deriv firstDerivative = secondDerivative :=
  funext fun x => (firstDerivative_hasDerivAt x).deriv

private lemma initialCurve_contDiff : ContDiff ℝ 2 initialCurve := by
  change ContDiff ℝ (1 + 1) initialCurve
  rw [contDiff_succ_iff_deriv, deriv_initialCurve]
  refine ⟨fun x => (initialCurve_hasDerivAt x).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv, deriv_firstDerivative]
  exact ⟨fun x => (firstDerivative_hasDerivAt x).differentiableAt,
    continuous_const.mul continuous_abs⟩

private lemma initialCurve_not_smooth : ¬ ContDiff ℝ ∞ initialCurve := by
  intro h
  have h₁ := (contDiff_infty_iff_deriv.mp h).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  rw [deriv_initialCurve, deriv_firstDerivative] at h₂
  apply not_differentiableAt_abs_zero
  have hd := ((contDiff_infty_iff_deriv.mp h₂).1 (0 : ℝ)).const_mul ((6 : ℝ)⁻¹)
  simpa [secondDerivative, ← mul_assoc] using hd

private noncomputable def coordinate : Space 1 →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 1)

private noncomputable def initialHeight : Space 1 → ℝ :=
  initialCurve ∘ coordinate

private lemma spatialPartial_comp_coordinate {g : ℝ → ℝ} {g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (i : Fin 1) :
    spatialPartial i (g ∘ coordinate) = g' ∘ coordinate := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  funext x
  have h := (hg (coordinate x)).hasFDerivAt.comp x coordinate.hasFDerivAt
  rw [spatialPartial, h.fderiv]
  simp [coordinate]

private lemma initialHeight_regularity :
    HasInitialRegularity (1 / 2 : ℝ≥0) initialHeight := by
  refine ⟨initialCurve_contDiff.comp coordinate.contDiff, fun x => ⟨1, one_pos, ?_⟩⟩
  intro i j
  rw [initialHeight, spatialPartial_comp_coordinate initialCurve_hasDerivAt,
    spatialPartial_comp_coordinate firstDerivative_hasDerivAt]
  have hreal : LipschitzWith 6 secondDerivative := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    change dist (6 * |a|) (6 * |b|) ≤ 6 * dist a b
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (by norm_num)
  have hLip := (hreal.comp coordinate.lipschitz).lipschitzOnWith (s := Metric.ball x 1)
  have hdiam : ∀ a ∈ Metric.ball x 1, ∀ b ∈ Metric.ball x 1, edist a b ≤ (2 : ℝ≥0) := by
    intro a ha b hb
    have hab : dist a b ≤ 2 := by
      calc
        dist a b ≤ dist a x + dist b x := dist_triangle_right a b x
        _ ≤ 2 := by
          have ha' := Metric.mem_ball.mp ha
          have hb' := Metric.mem_ball.mp hb
          linarith
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hab
  exact ⟨_, hLip.holderOnWith.of_le hdiam (by norm_num)⟩

private lemma smooth_initial_trace {w : SpaceTime 1 → ℝ}
    (hw : ContDiffOn ℝ ∞ w (nonnegativeTime 1))
    (hi : ∀ x, w (x, 0) = initialHeight x) :
    ContDiff ℝ ∞ initialCurve := by
  let line : ℝ → SpaceTime 1 :=
    fun x => (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), 0)
  have hline : ContDiff ℝ ∞ line := by
    dsimp [line]
    fun_prop
  have hmap : MapsTo line univ (nonnegativeTime 1) := by
    intro x hx
    simp [line, nonnegativeTime]
  have hc : ContDiff ℝ ∞ (w ∘ line) := contDiffOn_univ.mp (hw.comp hline.contDiffOn hmap)
  have heq : w ∘ line = initialCurve := by
    funext x
    change w (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), 0) = initialCurve x
    rw [hi]
    simp [initialHeight, coordinate]
  rwa [heq] at hc

end OMA.P_mo_319082

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319082.main) := by
  open OMA.P_mo_319082 in
  intro h
  obtain ⟨_, _, w, _, _, _, _, hw, hi, _, _⟩ :=
    h 1 (by norm_num) (1 / 2) (by norm_num) (by norm_num)
      initialHeight initialHeight_regularity
  exact initialCurve_not_smooth (smooth_initial_trace hw hi)
