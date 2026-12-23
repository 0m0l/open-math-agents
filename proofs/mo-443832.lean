import OMAStatements.S_mo_443832

open OMA.S_mo_443832
open Filter MeasureTheory
open scoped Topology Interval ContDiff

namespace OMA.P_mo_443832

def xx : DifferentiableCoordinates where
  value x _ := x
  dx _ _ := 1
  dy _ _ := 0
  continuous_value := continuous_fst
  continuous_dx := continuous_const
  continuous_dy := continuous_const
  hasDerivAt_x _ _ := hasDerivAt_id _
  hasDerivAt_y _ _ := hasDerivAt_const _ _

def yy : DifferentiableCoordinates where
  value _ y := y
  dx _ _ := 0
  dy _ _ := 1
  continuous_value := continuous_snd
  continuous_dx := continuous_const
  continuous_dy := continuous_const
  hasDerivAt_x _ _ := hasDerivAt_const _ _
  hasDerivAt_y _ _ := hasDerivAt_id _

noncomputable def wave (a t : ℝ) : DifferentiableCoordinates where
  value x _ := t * Real.exp (a*x)
  dx x _ := t * (Real.exp (a*x)*a)
  dy _ _ := 0
  continuous_value := by change Continuous (fun p : ℝ × ℝ => t * Real.exp (a*p.1)); fun_prop
  continuous_dx := by change Continuous (fun p : ℝ × ℝ => t * (Real.exp (a*p.1)*a)); fun_prop
  continuous_dy := continuous_const
  hasDerivAt_x x y := by
    simpa using (((hasDerivAt_id x).const_mul a).exp.const_mul t)
  hasDerivAt_y _ _ := hasDerivAt_const _ _

@[simp] lemma os_apply (f : PlaneFunction) (h : Continuous (Function.uncurry f)) (z : Square) :
    onSquare f h z = f z.1 z.2 := rfl

lemma near {F : ℝ → C(Square, ℝ)} {G : C(Square, ℝ)}
    (h : Tendsto F (𝓝[≠] 0) (𝓝 G)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ z, |F t z - G z| < e := by
  filter_upwards [(Metric.tendsto_nhds.mp h) e he] with t ht z
  have hh := ContinuousMap.norm_coe_le_norm (F t - G) z
  rw [dist_eq_norm] at ht
  exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hh) ht

noncomputable def graph (a : ℝ) : CylinderVariation where
  X _ := xx
  Y _ := yy
  normal t := wave a t
  mixedY _ _ _ := 0
  mixedY_continuous _ := continuous_const
  hasDerivAt_Yy_x _ _ _ := hasDerivAt_const _ _
  hasDerivAt_Yx_y _ _ _ := hasDerivAt_const _ _
  leftBoundary _ _ := rfl
  rightBoundary _ _ := rfl
  periodicX _ _ := rfl
  periodicY _ _ := by simp [yy]
  periodicYx _ _ := rfl
  periodicNormal _ _ := rfl
  initialX _ _ := rfl
  initialY _ _ := rfl
  initialNormal _ _ := by simp [wave]
  smallNormal := by
    have h : Tendsto (fun t : ℝ => t • onSquareValue (wave a 1)) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h0.smul
        (tendsto_const_nhds (x := onSquareValue (wave a 1)))
    filter_upwards [near h (e := 1/2) (by norm_num)] with t ht x hx y hy
    simpa [onSquareValue, wave, smul_eq_mul] using ht (⟨x,hx⟩,⟨y,hy⟩)
  Xx_limit := by convert tendsto_const_nhds (x := (1 : C(Square, ℝ))) using 1 <;> ext <;> rfl
  Xy_limit := by convert tendsto_const_nhds (x := (0 : C(Square, ℝ))) using 1 <;> ext <;> rfl
  Yx_limit := by convert tendsto_const_nhds (x := (0 : C(Square, ℝ))) using 1 <;> ext <;> rfl
  Yy_limit := by convert tendsto_const_nhds (x := (1 : C(Square, ℝ))) using 1 <;> ext <;> rfl

lemma waveAllowed (a : ℝ) (ha : a^2 = 1) :
    ContDiff ℝ ∞ (Function.uncurry (wave a 1).value) ∧
    ∃ V : CylinderVariation, IsSmoothGraph V ∧ HasNormalVelocity V (wave a 1) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), cylinderArea V t = cylinderArea V 0 := by
  refine ⟨?_, graph a, ⟨by intros; rfl, by intros; rfl, ?_⟩, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun p : ℝ × ℝ => 1 * Real.exp (a*p.1))
    fun_prop
  · change ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.1 * Real.exp (a*p.2.1))
    fun_prop
  · unfold HasNormalVelocity
    have hn : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [hn] with t ht
      ext z
      simp [graph, onSquareValue, onSquareX, onSquareY, wave, smul_eq_mul, ← mul_assoc, ht]
  · have h (t x y : ℝ) : gramDeterminant (graph a) t x y = 1 := by
      simp [gramDeterminant, projectedJacobian, graph, xx, yy, wave]
      linear_combination (t^2 * Real.exp (a*x)^2) * ha
    filter_upwards with t
    simp [cylinderArea, h]

lemma swapInt (f : PlaneFunction) (hf : Continuous (Function.uncurry f)) :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f x y) =
    (∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, f x y) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

lemma jacInt (V : CylinderVariation) (t : ℝ) :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, projectedJacobian V t x y) = 1 := by
  let X := V.X t
  let Y := V.Y t
  let A : PlaneFunction := fun x y => X.dx x y * Y.dy x y + X.value x y * V.mixedY t x y
  let B : PlaneFunction := fun x y => X.dy x y * Y.dx x y + X.value x y * V.mixedY t x y
  have cA : Continuous (Function.uncurry A) := (X.continuous_dx.mul Y.continuous_dy).add
    (X.continuous_value.mul (V.mixedY_continuous t))
  have cB : Continuous (Function.uncurry B) := (X.continuous_dy.mul Y.continuous_dx).add
    (X.continuous_value.mul (V.mixedY_continuous t))
  have hA (y : ℝ) : (∫ x in (0:ℝ)..1, A x y) = Y.dy 1 y := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => X.value x y * Y.dy x y)
      (fun x _ => (X.hasDerivAt_x x y).mul (V.hasDerivAt_Yy_x t x y))
      ((cA.uncurry_right y).intervalIntegrable _ _)]
    simp [X, Y, V.leftBoundary, V.rightBoundary]
  have hB (x : ℝ) : (∫ y in (0:ℝ)..1, B x y) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => X.value x y * Y.dx x y)
      (fun y _ => (X.hasDerivAt_y x y).mul (V.hasDerivAt_Yx_y t x y))
      ((cB.uncurry_left x).intervalIntegrable _ _)]
    simp [X, Y, V.periodicX, V.periodicYx]
  have hj (x y : ℝ) : projectedJacobian V t x y = A x y - B x y := by
    simp [A, B, X, Y, projectedJacobian]
  have hinner (x : ℝ) : (∫ y in (0:ℝ)..1, projectedJacobian V t x y) = ∫ y in (0:ℝ)..1, A x y := by
    simp_rw [hj]
    rw [intervalIntegral.integral_sub ((cA.uncurry_left x).intervalIntegrable 0 1)
      ((cB.uncurry_left x).intervalIntegrable 0 1), hB, sub_zero]
  simp_rw [hinner]
  rw [swapInt A cA]
  simp_rw [hA]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => Y.value 1 y)
    (fun y _ => Y.hasDerivAt_y 1 y) ((Y.continuous_dy.uncurry_left 1).intervalIntegrable _ _)]
  simp [Y, V.periodicY]

lemma initArea (V : CylinderVariation) : cylinderArea V 0 = 1 := by
  have hX : (V.X 0).value = fun x _ => x := funext fun x => funext fun y => V.initialX x y
  have hY : (V.Y 0).value = fun _ y => y := funext fun x => funext fun y => V.initialY x y
  have hR : (V.normal 0).value = fun _ _ => 0 := funext fun x => funext fun y => V.initialNormal x y
  have hx (x y : ℝ) : (V.X 0).dx x y = 1 := by
    have H := (V.X 0).hasDerivAt_x x y
    rw [hX] at H
    exact H.unique (hasDerivAt_id x)
  have hy (x y : ℝ) : (V.Y 0).dy x y = 1 := by
    have H := (V.Y 0).hasDerivAt_y x y
    rw [hY] at H
    exact H.unique (hasDerivAt_id y)
  have hxy (x y : ℝ) : (V.X 0).dy x y = 0 := by
    have H := (V.X 0).hasDerivAt_y x y
    rw [hX] at H
    exact H.unique (hasDerivAt_const y x)
  have hyx (x y : ℝ) : (V.Y 0).dx x y = 0 := by
    have H := (V.Y 0).hasDerivAt_x x y
    rw [hY] at H
    exact H.unique (hasDerivAt_const x y)
  have hrx (x y : ℝ) : (V.normal 0).dx x y = 0 := by
    have H := (V.normal 0).hasDerivAt_x x y
    rw [hR] at H
    exact H.unique (hasDerivAt_const x (0:ℝ))
  have hry (x y : ℝ) : (V.normal 0).dy x y = 0 := by
    have H := (V.normal 0).hasDerivAt_y x y
    rw [hR] at H
    exact H.unique (hasDerivAt_const y (0:ℝ))
  simp [cylinderArea, gramDeterminant, projectedJacobian, V.initialNormal, hx, hy, hxy, hyx, hrx, hry]

lemma impossible (V : CylinderVariation)
    (h : HasNormalVelocity V (coordinateSum (wave 1 1) (wave (-1) 1))) :
    ¬ ∀ᶠ t in 𝓝 (0 : ℝ), cylinderArea V t = cylinderArea V 0 := by
  let r := fun t => t⁻¹ • onSquareValue (V.normal t)
  let rx := fun t => t⁻¹ • onSquareX (V.normal t)
  let ry := fun t => t⁻¹ • onSquareY (V.normal t)
  let x := fun t => onSquareX (V.X t)
  let u := fun t => onSquareY (V.X t)
  let v := fun t => onSquareX (V.Y t)
  let y := fun t => onSquareY (V.Y t)
  let j := fun t => x t * y t - u t * v t
  have hj : Tendsto j (𝓝[≠] 0) (𝓝 1) := by
    simpa [j, x, y, u, v] using (V.Xx_limit.mul V.Yy_limit).sub (V.Xy_limit.mul V.Yx_limit)
  let q := fun t => -(r t)^2 * (j t)^2 + (x t * ry t - u t * rx t)^2 + (v t * ry t - y t * rx t)^2
  obtain ⟨hr, hrx, hry, _, _⟩ := h
  have hq : Tendsto q (𝓝[≠] 0) (𝓝 (-4)) := by
    have H := (((hr.pow 2).neg.mul (hj.pow 2)).add
      (((V.Xx_limit.mul hry).sub (V.Xy_limit.mul hrx)).pow 2)).add
      (((V.Yx_limit.mul hry).sub (V.Yy_limit.mul hrx)).pow 2)
    convert H using 1
    congr 1
    ext z
    simp [onSquareValue, onSquareX, onSquareY, coordinateSum, wave, ← Real.exp_add]
    ring_nf
    simp [← Real.exp_add]
    exact ContinuousMap.natCast_apply 4 z
  intro he
  have hn : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, ht, hjt, hqt, hea⟩ := (hn.and ((near hj (e := 1/2) (by norm_num)).and
    ((near hq (e := 1) (by norm_num)).and (he.filter_mono nhdsWithin_le_nhds)))).exists
  have hp (a b : ℝ) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
      Real.sqrt (gramDeterminant V t a b) < projectedJacobian V t a b := by
    let z : Square := (⟨a,ha⟩,⟨b,hb⟩)
    have hpos : 0 < projectedJacobian V t a b := by
      have H := abs_lt.mp (hjt z)
      change -(1/2:ℝ) < projectedJacobian V t a b - 1 ∧ _ at H
      linarith [H.1]
    have H := abs_lt.mp (hqt z)
    have hneg : q t z < 0 := by
      have hh := H.2
      change q t z - (-4) < 1 at hh
      linarith
    have heq : gramDeterminant V t a b =
        (projectedJacobian V t a b)^2 + t^2 * q t z -
          (V.normal t).value a b ^ 2 *
          ((V.X t).dx a b * (V.normal t).dy a b - (V.X t).dy a b * (V.normal t).dx a b)^2 := by
      simp [gramDeterminant, q, j, r, rx, ry, x, u, v, y, onSquareValue, onSquareX, onSquareY,
        projectedJacobian, z, smul_eq_mul]
      field_simp
      <;> ring
    apply (Real.sqrt_lt' hpos).2
    rw [heq]
    nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht) hneg,
      mul_nonneg (sq_nonneg ((V.normal t).value a b)) (sq_nonneg
        ((V.X t).dx a b * (V.normal t).dy a b - (V.X t).dy a b * (V.normal t).dx a b))]
  have cj : Continuous (Function.uncurry (projectedJacobian V t)) :=
    ((V.X t).continuous_dx.mul (V.Y t).continuous_dy).sub
      ((V.X t).continuous_dy.mul (V.Y t).continuous_dx)
  have cg : Continuous (Function.uncurry (gramDeterminant V t)) := by
    exact ((continuous_const.sub ((V.normal t).continuous_value.pow 2)).mul
      ((cj.pow 2).add ((((V.X t).continuous_dx.mul (V.normal t).continuous_dy).sub
        ((V.X t).continuous_dy.mul (V.normal t).continuous_dx)).pow 2))).add
      ((((V.Y t).continuous_dx.mul (V.normal t).continuous_dy).sub
        ((V.Y t).continuous_dy.mul (V.normal t).continuous_dx)).pow 2)
  have cs : Continuous (Function.uncurry (fun a b => Real.sqrt (gramDeterminant V t a b))) :=
    Real.continuous_sqrt.comp cg
  have hi (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
      (∫ b in (0:ℝ)..1, Real.sqrt (gramDeterminant V t a b)) <
      ∫ b in (0:ℝ)..1, projectedJacobian V t a b := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
      (cs.uncurry_left a).continuousOn (cj.uncurry_left a).continuousOn
    · exact fun b hb => (hp a b ha (Set.Ioc_subset_Icc_self hb)).le
    · exact ⟨0, by norm_num, hp a 0 ha (by norm_num)⟩
  have H : cylinderArea V t < ∫ a in (0:ℝ)..1, ∫ b in (0:ℝ)..1, projectedJacobian V t a b := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cs 0 1).continuousOn
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cj 0 1).continuousOn
    · exact fun a ha => (hi a (Set.Ioc_subset_Icc_self ha)).le
    · exact ⟨0, by norm_num, hi 0 (by norm_num)⟩
  rw [jacInt, hea, initArea] at H
  exact (lt_irrefl _ H)

end OMA.P_mo_443832

open OMA.P_mo_443832

theorem OMA.solution : type_of% @OMA.S_mo_443832.main := by
  obtain ⟨hf, hV⟩ := waveAllowed 1 (by norm_num)
  obtain ⟨hg, hW⟩ := waveAllowed (-1) (by norm_num)
  exact ⟨wave 1 1, wave (-1) 1, hf, hg, hV, hW, fun ⟨V,h,h'⟩ => impossible V h h'⟩
