import OMAStatements.S_mo_90847
import Mathlib

namespace OMA.S_mo_90847

open Set Filter
open scoped Topology unitInterval

private theorem develop_strictDeriv (z : ℂ) :
    HasStrictDerivAt develop (coefficient z) z := by
  have h := (hasStrictDerivAt_pow 2 z).div_const (2 : ℂ)
  have he : (↑(2 : ℕ) : ℂ) * z ^ (2 - 1) / 2 = coefficient z := by
    change (2 : ℂ) * z ^ (2 - 1) / 2 = z
    ring
  rw [he] at h
  exact h

private theorem develop_norm_fderiv (z v : ℂ) :
    ‖(fderiv ℂ develop z) v‖ = ‖coefficient z‖ * ‖v‖ := by
  rw [(develop_strictDeriv z).hasDerivAt.hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, norm_smul, mul_comm]

private theorem develop_chart (z : PuncturedPlane) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, z.val ∈ e.source ∧
      e.source ⊆ {w | coefficient w ≠ 0} ∧ (e : ℂ → ℂ) = develop := by
  have h := (develop_strictDeriv z.val).hasStrictFDerivAt_equiv z.property
  let e := h.toOpenPartialHomeomorph develop
  have hOpen : IsOpen {w : ℂ | coefficient w ≠ 0} := isOpen_ne
  refine ⟨e.restrOpen _ hOpen, ⟨h.mem_toOpenPartialHomeomorph_source, z.property⟩, ?_, ?_⟩
  · exact inter_subset_right
  · exact h.toOpenPartialHomeomorph_coe

private noncomputable def straightPathPoint (t : ℝ) : PuncturedPlane :=
  ⟨((1 - t : ℝ) : ℂ) + (t : ℂ) * Complex.I, by
    intro h
    change ((1 - t : ℝ) : ℂ) + (t : ℂ) * Complex.I = 0 at h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp [Complex.mul_re] at hr
    simp [Complex.mul_im] at hi
    linarith⟩

private theorem path_exists : Nonempty (Path onePoint iPoint) := by
  have h : Continuous straightPathPoint := by
    apply Continuous.subtype_mk
    fun_prop
  refine ⟨Path.ofLine h.continuousOn ?_ ?_⟩
  · apply Subtype.ext
    simp [straightPathPoint, onePoint]
  · apply Subtype.ext
    simp [straightPathPoint, iPoint]

/-- A distance-scaled parametrization on an interval is its affine interpolation. -/
private theorem scaled_dist_lineMap {w : ℝ → ℂ} {a b speed : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (w x) (w y) = speed * dist x y)
    {t : ℝ} (ht : t ∈ Icc a b) :
    w t = AffineMap.lineMap (w a) (w b) ((t - a) / (b - a)) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hd_le {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      dist (w x) (w y) = speed * (y - x) := by
    rw [hd x hx y hy, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  by_cases hspeed : speed = 0
  · have heq (x : ℝ) (hx : x ∈ Icc a b) : w x = w a :=
      dist_eq_zero.mp (by simp [hd x hx a ha, hspeed])
    rw [heq t ht, heq b hb]
    simp
  have hbetween : Wbtw ℝ (w a) (w t) (w b) := by
    apply dist_add_dist_eq_iff.mp
    rw [hd_le ha ht ht.1, hd_le ht hb ht.2, hd_le ha hb hab.le]
    ring
  have hsegment := hbetween.mem_segment
  rw [segment_eq_image_lineMap] at hsegment
  obtain ⟨r, hr, hrt⟩ := hsegment
  have hparameter : r = (t - a) / (b - a) := by
    apply (eq_div_iff (sub_ne_zero.mpr hab.ne')).mpr
    apply mul_left_cancel₀ hspeed
    have hdist : dist (w t) (w a) = r * dist (w a) (w b) := by
      rw [← hrt, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hr.1]
    rw [dist_comm (w t) (w a), hd_le ha ht ht.1, hd_le ha hb hab.le] at hdist
    linear_combination -hdist
  rw [hparameter] at hrt
  exact hrt.symm

/-- Local distance preservation forces a single affine parametrization on the interval. -/
private theorem affine_of_local_scaled_dist {w : ℝ → ℂ} (hw : Continuous w) {speed : ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ ε > 0,
      ∀ a ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t ε,
      ∀ b ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t ε,
        dist (w a) (w b) = speed * dist a b) :
    ∃ A B : ℂ, EqOn w (fun t : ℝ => t • A + B) (Icc 0 1) := by
  let data (t : ℝ) : ℂ × ℂ := (deriv w t, w t - t • deriv w t)
  have hconst : IsLocallyConstant (fun t : Ioo (0 : ℝ) 1 => data t.val) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨ε, hε, hd⟩ := h t.val t.property
    have hU : Ioo (0 : ℝ) 1 ∩ Metric.ball t.val ε ∈ 𝓝 t.val :=
      inter_mem (Ioo_mem_nhds t.property.1 t.property.2) (Metric.ball_mem_nhds _ hε)
    obtain ⟨l, u, ht, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    let a := (l + t.val) / 2
    let b := (t.val + u) / 2
    have hlat : l < a := by dsimp [a]; linarith [ht.1]
    have hat : a < t.val := by dsimp [a]; linarith [ht.1]
    have htb : t.val < b := by dsimp [b]; linarith [ht.2]
    have hbu : b < u := by dsimp [b]; linarith [ht.2]
    have hab := hat.trans htb
    have hmem : Icc a b ⊆ Icc (0 : ℝ) 1 ∩ Metric.ball t.val ε := by
      intro s hs
      obtain ⟨hs₁, hs₂⟩ := hsub ⟨hlat.trans_le hs.1, hs.2.trans_lt hbu⟩
      exact ⟨Ioo_subset_Icc_self hs₁, hs₂⟩
    let A := (b - a)⁻¹ • (w b - w a)
    let B := w a - a • A
    have hform : EqOn w (fun s : ℝ => s • A + B) (Icc a b) := by
      intro s hs
      rw [scaled_dist_lineMap hab (fun x hx y hy => hd x (hmem hx) y (hmem hy)) hs,
        AffineMap.lineMap_apply_module', div_eq_mul_inv, mul_smul]
      change (s - a) • A + w a = s • A + (w a - a • A)
      rw [sub_smul]
      abel
    have hdata (s : ℝ) (hs : s ∈ Ioo a b) : data s = (A, B) := by
      have hEq : w =ᶠ[𝓝 s] (fun r : ℝ => r • A + B) :=
        Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2)
          (fun _ hr => hform (Ioo_subset_Icc_self hr))
      have hDeriv : HasDerivAt (fun r : ℝ => r • A + B) A s := by
        simpa only [one_smul] using ((hasDerivAt_id' s).smul_const A).add_const B
      have hSlope := (hDeriv.congr_of_eventuallyEq hEq).deriv
      simp only [data, hSlope, hform (Ioo_subset_Icc_self hs), add_sub_cancel_left]
    have hNear : ∀ᶠ s : Ioo (0 : ℝ) 1 in 𝓝 t, s.val ∈ Ioo a b :=
      (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨hat, htb⟩
    filter_upwards [hNear] with s hs
    exact (hdata s.val hs).trans (hdata t.val ⟨hat, htb⟩).symm
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  obtain ⟨⟨A, B⟩, hAB⟩ := hconst.exists_eq_const
  have hInterior : EqOn w (fun t : ℝ => t • A + B) (Ioo 0 1) := by
    intro t ht
    have hAt : data t = (A, B) := congrFun hAB ⟨t, ht⟩
    have hA : deriv w t = A := congrArg Prod.fst hAt
    have hB : w t - t • deriv w t = B := congrArg Prod.snd hAt
    rw [hA] at hB
    exact (sub_eq_iff_eq_add.mp hB).trans (add_comm B _)
  have hClosed := hInterior.closure hw (by fun_prop)
  rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at hClosed
  exact ⟨A, B, hClosed⟩

private theorem affine_developed_path {x y : PuncturedPlane} {p : Path x y} (hp : IsGeodesic p) :
    ∃ A B : ℂ, EqOn (fun t => develop (p.extend t).val) (fun t : ℝ => t • A + B) (Icc 0 1) := by
  obtain ⟨speed, _, hd⟩ := hp
  have hDevelop : Continuous develop :=
    continuous_iff_continuousAt.mpr fun z => (develop_strictDeriv z).hasDerivAt.continuousAt
  exact affine_of_local_scaled_dist
    (hDevelop.comp (continuous_subtype_val.comp p.continuous_extend))
    (fun t ht => hd t (Ioo_subset_Icc_self ht))

private theorem no_geodesic (p : Path onePoint iPoint) : ¬ IsGeodesic p := by
  intro hp
  let w (t : ℝ) := develop (p.extend t).val
  obtain ⟨A, B, hAB⟩ := affine_developed_path hp
  change EqOn w (fun t : ℝ => t • A + B) (Icc 0 1) at hAB
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hhalf : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  have hw0 : w 0 = 1 / 2 := by
    dsimp only [w]
    rw [Path.extend_zero]
    norm_num [onePoint, develop]
  have hw1 : w 1 = -(1 / 2) := by
    dsimp only [w]
    rw [Path.extend_one]
    simp [iPoint, develop, Complex.I_sq, div_eq_mul_inv]
  have hzero : w (1 / 2) = 0 := by
    calc
      w (1 / 2) = (1 / 2 : ℝ) • (w 0 + w 1) := by
        rw [hAB hhalf, hAB h0, hAB h1]
        module
      _ = 0 := by rw [hw0, hw1, add_neg_cancel, smul_zero]
  change (p.extend (1 / 2)).val ^ 2 / 2 = 0 at hzero
  have hsquare : (p.extend (1 / 2)).val ^ 2 = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right (by norm_num)
  exact (p.extend (1 / 2)).property (sq_eq_zero_iff.mp hsquare)

private theorem closed_geodesic_constant {x : PuncturedPlane} {p : Path x x} (hp : IsGeodesic p) :
    ∀ t : I, p t = x := by
  obtain ⟨A, B, hAB⟩ := affine_developed_path hp
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hB : develop x.val = B := by simpa only [p.extend_zero, zero_smul, zero_add] using hAB h0
  have hEnd : develop x.val = A + B := by simpa only [p.extend_one, one_smul] using hAB h1
  have hA : A = 0 := by rw [hB] at hEnd; exact (add_eq_right.mp hEnd.symm)
  have hDev (t : I) : develop (p t).val = develop x.val := by
    simpa only [p.extend_extends', hA, smul_zero, zero_add, hB] using hAB t.property
  let square (z : PuncturedPlane) : PuncturedPlane := ⟨z.val ^ 2, pow_ne_zero _ z.property⟩
  have hCov : IsCoveringMap square := isCoveringMap_npow 2 (by norm_num : (2 : ℂ) ≠ 0)
  have hSquare (t : I) : square (p t) = square x := by
    apply Subtype.ext
    exact (div_left_inj' (by norm_num : (2 : ℂ) ≠ 0)).mp (hDev t)
  intro t
  exact (hCov.const_of_comp p.continuous (fun a b => (hSquare a).trans (hSquare b).symm) t 0).trans
    p.source

private theorem turn_surjective : Function.Surjective turn := by
  intro z
  have hImage : Circle.exp '' Icc (0 : ℝ) (2 * Real.pi) = univ := by
    simpa only [zero_add] using
      (Circle.periodic_exp.image_Icc Real.two_pi_pos 0).trans Circle.exp_surjective.range_eq
  obtain ⟨a, ha, haz⟩ := show z ∈ Circle.exp '' Icc (0 : ℝ) (2 * Real.pi) by rw [hImage]; trivial
  have hpos := Real.two_pi_pos
  refine ⟨⟨a / (2 * Real.pi), ⟨div_nonneg ha.1 hpos.le, (div_le_one hpos).mpr ha.2⟩⟩, ?_⟩
  change Circle.exp (2 * Real.pi * (a / (2 * Real.pi))) = z
  rw [mul_div_cancel₀ _ hpos.ne', haz]

private noncomputable def roundLoop : C(Circle, PuncturedPlane) :=
  ⟨fun z => ⟨z.val, z.coe_ne_zero⟩, continuous_subtype_val.subtype_mk fun z : Circle => z.coe_ne_zero⟩

private theorem roundLoop_not_null (x : PuncturedPlane) :
    ¬ roundLoop.Homotopic (ContinuousMap.const Circle x) := by
  rintro ⟨H⟩
  let coveringExp (z : ℂ) : PuncturedPlane := ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have hCov : IsCoveringMap coveringExp := Complex.isCoveringMap_exp
  let F : C(I × I, PuncturedPlane) :=
    H.toContinuousMap.comp ((ContinuousMap.id I).prodMap turn)
  let liftStart : C(I, ℂ) :=
    ⟨fun t => ((2 * Real.pi * t.val : ℝ) : ℂ) * Complex.I, by fun_prop⟩
  have hStart (t : I) : F (0, t) = coveringExp (liftStart t) := by
    change H (0, turn t) = _
    rw [H.apply_zero]
    apply Subtype.ext
    rfl
  let L := hCov.liftHomotopy F liftStart hStart
  have hLift (s t : I) : coveringExp (L (s, t)) = F (s, t) :=
    congrFun (hCov.liftHomotopy_lifts F liftStart hStart) (s, t)
  have hFirst (s : I) : F (s, 0) = F (s, 1) := by
    change H (s, turn 0) = H (s, turn 1)
    simp [turn]
  have hLast (t : I) : F (1, t) = x := H.apply_one (turn t)
  have hSameEnd : L (1, 0) = L (1, 1) :=
    hCov.const_of_comp (L.continuous.comp (by fun_prop : Continuous fun t : I => ((1 : I), t)))
      (fun a b => by
        change coveringExp (L (1, a)) = coveringExp (L (1, b))
        rw [hLift, hLift, hLast, hLast]) 0 1
  have hSameSides : (fun s : I => L (s, 0)) = fun s : I => L (s, 1) :=
    hCov.eq_of_comp_eq
      (L.continuous.comp (by fun_prop : Continuous fun s : I => (s, (0 : I))))
      (L.continuous.comp (by fun_prop : Continuous fun s : I => (s, (1 : I))))
      (funext fun s => by change coveringExp (L (s, 0)) = coveringExp (L (s, 1)); rw [hLift, hLift, hFirst])
      1 hSameEnd
  have hs : L (0, 0) = L (0, 1) := congrFun hSameSides 0
  change hCov.liftHomotopy F liftStart hStart (0, 0) =
    hCov.liftHomotopy F liftStart hStart (0, 1) at hs
  rw [hCov.liftHomotopy_zero, hCov.liftHomotopy_zero] at hs
  have him := congrArg Complex.im hs
  simp [liftStart, Complex.mul_im] at him

private theorem free_loop_without_geodesic :
    ∃ γ : C(Circle, PuncturedPlane), ∀ δ : C(Circle, PuncturedPlane),
      γ.Homotopic δ → ¬ IsGeodesic (loopPath δ) := by
  refine ⟨roundLoop, ?_⟩
  intro δ hδ hgeo
  have hConst : δ = ContinuousMap.const Circle (δ 1) := by
    ext z
    obtain ⟨t, rfl⟩ := turn_surjective z
    exact congrArg Subtype.val (closed_geodesic_constant hgeo t)
  exact roundLoop_not_null (δ 1) (hConst ▸ hδ)

theorem main_proof :
    (∀ z : ℂ, AnalyticAt ℂ coefficient z) ∧
    (∀ z : ℂ, HasDerivAt develop (coefficient z) z) ∧
    (∀ z v : ℂ, ‖(fderiv ℂ develop z) v‖ = ‖coefficient z‖ * ‖v‖) ∧
    (∀ z : PuncturedPlane, ∃ e : OpenPartialHomeomorph ℂ ℂ,
      z.val ∈ e.source ∧ e.source ⊆ {w | coefficient w ≠ 0} ∧
        (e : ℂ → ℂ) = develop) ∧
    Nonempty (Path onePoint iPoint) ∧
    (∀ p : Path onePoint iPoint, ¬ IsGeodesic p) ∧
    ∃ γ : C(Circle, PuncturedPlane), ∀ δ : C(Circle, PuncturedPlane),
      γ.Homotopic δ → ¬ IsGeodesic (loopPath δ) :=
  ⟨fun _ => analyticAt_id, fun z => (develop_strictDeriv z).hasDerivAt,
    develop_norm_fderiv, develop_chart, path_exists, no_geodesic, free_loop_without_geodesic⟩

end OMA.S_mo_90847

theorem OMA.solution : type_of% @OMA.S_mo_90847.main := OMA.S_mo_90847.main_proof
