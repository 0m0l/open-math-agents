import OMAStatements.S_mo_292986

namespace OMA.P_mo_292986

open OMA.S_mo_292986
open Set Filter
open scoped RealInnerProductSpace Topology

private noncomputable def crossL : Ambient →L[ℝ] Ambient →L[ℝ] Ambient :=
  (LinearMap.mk₂ ℝ sphereJ
    (by intro x y z; simp [sphereJ, map_add, LinearMap.add_apply])
    (by intro a x y; simp [sphereJ, map_smul, LinearMap.smul_apply])
    (by intro x y z; simp [sphereJ, map_add])
    (by intro a x y; simp [sphereJ, map_smul])).toContinuousBilinearMap

private lemma crossL_apply (x y : Ambient) : crossL x y = sphereJ x y := rfl

private lemma real_inner_eq_dot (x y : Ambient) : ⟪x, y⟫ = dotProduct x.ofLp y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

@[local simp] private lemma inner_left_cross (x y : Ambient) :
    ⟪x, sphereJ x y⟫ = 0 := by
  simpa only [real_inner_eq_dot, sphereJ, WithLp.ofLp_toLp] using dot_self_cross x.ofLp y.ofLp

@[local simp] private lemma inner_right_cross (x y : Ambient) :
    ⟪y, sphereJ x y⟫ = 0 := by
  simpa only [real_inner_eq_dot, sphereJ, WithLp.ofLp_toLp] using dot_cross_self x.ofLp y.ofLp

@[local simp] private lemma cross_self_eq_zero (x : Ambient) : sphereJ x x = 0 := by
  simp [sphereJ]

@[local simp] private lemma cross_zero_right (x : Ambient) : sphereJ x 0 = 0 := by
  rw [← crossL_apply, map_zero]

private lemma cross_cross_right (x y z : Ambient) :
    sphereJ x (sphereJ y z) = ⟪x, z⟫ • y - ⟪y, x⟫ • z := by
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  change crossProduct x.ofLp (crossProduct y.ofLp z.ofLp) = _
  simp only [cross_cross_eq_smul_sub_smul', real_inner_eq_dot]
  rfl

private lemma cross_cross_left (x y z : Ambient) :
    sphereJ (sphereJ x y) z = ⟪x, z⟫ • y - ⟪y, z⟫ • x := by
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  change crossProduct (crossProduct x.ofLp y.ofLp) z.ofLp = _
  simp only [cross_cross_eq_smul_sub_smul, real_inner_eq_dot]
  rfl

private lemma mem_roundSphere_iff_inner (x : Ambient) : x ∈ roundSphere ↔ ⟪x, x⟫ = 1 := by
  rw [roundSphere, Metric.mem_sphere, dist_zero_right, real_inner_self_eq_norm_sq]
  constructor
  · intro h
    simp [h]
  · intro h
    nlinarith [norm_nonneg x]

private lemma normalized_mem_roundSphere {x : Ambient} (hx : x ≠ 0) :
    (‖x‖⁻¹ : ℝ) • x ∈ roundSphere := by
  rw [roundSphere, Metric.mem_sphere, dist_zero_right]
  exact norm_smul_inv_norm (𝕜 := ℝ) hx

private def momentum (X : Ambient → Ambient) (x : Ambient) : Ambient :=
  sphereJ x (X x)

private lemma contDiffAt_momentum {X : Ambient → Ambient} {x : Ambient}
    (hX : ContDiffAt ℝ 1 X x) : ContDiffAt ℝ 1 (momentum X) x := by
  have hcross : ContDiff ℝ 1 (fun p : Ambient × Ambient => crossL p.1 p.2) :=
    crossL.isBoundedBilinearMap.contDiff
  exact hcross.contDiffAt.comp x (contDiffAt_id.prodMk hX)

private lemma momentum_cross {X : Ambient → Ambient} {x : Ambient}
    (hx : x ∈ roundSphere) (htan : ⟪x, X x⟫ = 0) : sphereJ (momentum X x) x = X x := by
  rw [momentum, cross_cross_left, mem_roundSphere_iff_inner x |>.mp hx, real_inner_comm x (X x),
    htan, one_smul, zero_smul, sub_zero]

/-- The ambient derivative of the angular momentum in the direction of the field vanishes
under either covariant derivative equation. -/
private lemma momentum_fderiv_apply {X : Ambient → Ambient} {x : Ambient}
    {D : Ambient →L[ℝ] Ambient} (hD : HasFDerivAt (momentum X) D x)
    (heq : HasRoundCovariantDerivativeAt X x (X x) 0 ∨
      HasRoundCovariantDerivativeAt (momentum X) x (X x) 0) : D (X x) = 0 := by
  rcases heq with ⟨E, hE, hproj⟩ | ⟨E, hE, hproj⟩
  · have hprod := crossL.hasFDerivAt_of_bilinear (hasFDerivAt_id x) hE
    rw [hD.unique (show HasFDerivAt (momentum X) _ x from hprod)]
    change crossL x (E (X x)) + crossL (X x) (X x) = 0
    rw [sub_eq_zero.mp hproj, map_smul]
    simp only [crossL_apply, cross_self_eq_zero, smul_zero, zero_add]
  · have hi := (hasFDerivAt_id x).inner ℝ hE
    have hfun : (fun y => ⟪id y, momentum X y⟫) = fun _ => (0 : ℝ) := by
      funext y
      exact inner_left_cross _ _
    rw [hfun] at hi
    have hinner := congrArg (fun F : Ambient →L[ℝ] ℝ => F (X x))
      (hi.unique (hasFDerivAt_const (0 : ℝ) x))
    change fderivInnerCLM ℝ (x, momentum X x) (X x, E (X x)) = 0 at hinner
    have horth : ⟪x, E (X x)⟫ = 0 := by simpa [momentum] using hinner
    rw [hD.unique hE]
    simpa [horth] using hproj

private noncomputable def circle (x u : Ambient) (a t : ℝ) : Ambient :=
  Real.cos (a * t) • x + Real.sin (a * t) • u

@[local simp] private lemma circle_zero (x u : Ambient) (a : ℝ) : circle x u a 0 = x := by
  simp [circle]

private lemma inner_self_combination (x u : Ambient) (hx : ⟪x, x⟫ = 1) (hu : ⟪u, u⟫ = 1)
    (hxu : ⟪x, u⟫ = 0) (a b : ℝ) :
    ⟪a • x + b • u, a • x + b • u⟫ = a ^ 2 + b ^ 2 := by
  simp only [inner_add_add_self, real_inner_smul_left, real_inner_smul_right,
    hx, hu, hxu, real_inner_comm x u, mul_zero, mul_one, add_zero, pow_two]

private lemma circle_mem (x u : Ambient) (hx : ⟪x, x⟫ = 1) (hu : ⟪u, u⟫ = 1)
    (hxu : ⟪x, u⟫ = 0) (a t : ℝ) : circle x u a t ∈ roundSphere := by
  rw [mem_roundSphere_iff_inner, circle, inner_self_combination x u hx hu hxu]
  exact Real.cos_sq_add_sin_sq _

private lemma circle_deriv (x u : Ambient) (a t : ℝ) :
    HasDerivAt (circle x u a)
      ((-Real.sin (a * t) * a) • x + (Real.cos (a * t) * a) • u) t := by
  have ha : HasDerivAt (fun s : ℝ => a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  exact (ha.cos.smul_const x).add (ha.sin.smul_const u)

private lemma inner_self_cross (x u : Ambient) :
    ⟪sphereJ x u, sphereJ x u⟫ = ⟪x, x⟫ * ⟪u, u⟫ - ⟪x, u⟫ * ⟪u, x⟫ := by
  simpa only [real_inner_eq_dot, sphereJ, WithLp.ofLp_toLp] using
    cross_dot_cross x.ofLp u.ofLp x.ofLp u.ofLp

/-- The circle of two orthonormal vectors covers the entire section perpendicular to their
cross product. -/
private lemma mem_range_circle {x u z : Ambient} (hx : ⟪x, x⟫ = 1) (hu : ⟪u, u⟫ = 1)
    (hxu : ⟪x, u⟫ = 0) (hz : z ∈ roundSphere) (horth : ⟪z, sphereJ x u⟫ = 0)
    {a : ℝ} (ha : a ≠ 0) : z ∈ range (circle x u a) := by
  let n := sphereJ x u
  let A := ⟪z, x⟫
  let B := ⟪z, u⟫
  let r := z - (A • x + B • u)
  have hux : ⟪u, x⟫ = 0 := by rwa [real_inner_comm]
  have hrx : ⟪r, x⟫ = 0 := by
    simp only [r, A, inner_sub_left, inner_add_left, real_inner_smul_left, hx, hux,
      mul_one, mul_zero, add_zero, sub_self]
  have hru : ⟪r, u⟫ = 0 := by
    simp only [r, B, inner_sub_left, inner_add_left, real_inner_smul_left, hu, hxu,
      mul_one, mul_zero, zero_add, sub_self]
  have hrn : ⟪r, n⟫ = 0 := by
    simp [r, n, inner_sub_left, inner_add_left, real_inner_smul_left, horth]
  have hnn : ⟪n, n⟫ = 1 := by
    change ⟪sphereJ x u, sphereJ x u⟫ = 1
    rw [inner_self_cross, hx, hu, hxu, one_mul, zero_mul, sub_zero]
  have hcross : sphereJ r n = 0 := by
    simp [n, cross_cross_right, hrx, hru, real_inner_comm r x]
  have hback := cross_cross_left r n n
  rw [hcross, ← crossL_apply, map_zero, zero_apply, hrn, hnn,
    zero_smul, one_smul, zero_sub] at hback
  have hdecomp : z = A • x + B • u := sub_eq_zero.mp (neg_eq_zero.mp hback.symm)
  have hsq : A ^ 2 + B ^ 2 = 1 := by
    simpa only [hdecomp, inner_self_combination x u hx hu hxu] using
      (mem_roundSphere_iff_inner z).mp hz
  let w : ℂ := ⟨A, B⟩
  have hw : ‖w‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, show w.re ^ 2 + w.im ^ 2 = 1 from hsq, Real.sqrt_one]
  have hcos : Real.cos (Complex.arg w) = A := by simpa [hw] using Complex.norm_mul_cos_arg w
  have hsin : Real.sin (Complex.arg w) = B := by simpa [hw] using Complex.norm_mul_sin_arg w
  refine ⟨Complex.arg w / a, ?_⟩
  have harg : a * (Complex.arg w / a) = Complex.arg w := by field_simp
  rw [circle, harg, hcos, hsin, ← hdecomp]

/-- The difference between the field's momentum and the circle's fixed normal satisfies a
homogeneous linear differential equation. -/
private lemma momentum_eq_on_greatCircle {X : Ambient → Ambient} (hX : IsAnalyticTangentField X)
    (heq : ∀ x ∈ roundSphere, HasRoundCovariantDerivativeAt X x (X x) 0 ∨
      HasRoundCovariantDerivativeAt (momentum X) x (X x) 0)
    {x : Ambient} (hx : x ∈ roundSphere) (hv : X x ≠ 0)
    {z : Ambient} (hz : z ∈ roundSphere) (hzorth : ⟪z, momentum X x⟫ = 0) :
    momentum X z = momentum X x := by
  let a := ‖X x‖
  let u := a⁻¹ • X x
  let c := circle x u a
  have ha : 0 < a := norm_pos_iff.mpr hv
  have hxx := (mem_roundSphere_iff_inner x).mp hx
  have huu : ⟪u, u⟫ = 1 := (mem_roundSphere_iff_inner u).mp (normalized_mem_roundSphere hv)
  have hxu : ⟪x, u⟫ = 0 := by simp [u, real_inner_smul_right, hX.2 x hx]
  have hcSphere (t : ℝ) : c t ∈ roundSphere := circle_mem x u hxx huu hxu a t
  have hrotateX : sphereJ (momentum X x) x = a • u := by
    rw [momentum_cross hx (hX.2 x hx)]
    simp [u, smul_smul, ha.ne']
  have hrotateU : sphereJ (momentum X x) u = (-a) • x := by
    have huX : ⟪X x, u⟫ = a := by
      change ⟪X x, a⁻¹ • X x⟫ = a
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      change a⁻¹ * a ^ 2 = a
      field_simp
    rw [momentum, cross_cross_left, hxu, huX, zero_smul, zero_sub, neg_smul]
  have hcDeriv (t : ℝ) : HasDerivAt c (sphereJ (momentum X x) (c t)) t := by
    convert circle_deriv x u a t using 1
    change sphereJ (momentum X x) (Real.cos (a * t) • x + Real.sin (a * t) • u) = _
    rw [← crossL_apply, map_add, map_smul, map_smul, crossL_apply,
      crossL_apply, hrotateX, hrotateU]
    simp only [smul_smul, mul_neg, neg_mul]
    exact add_comm _ _
  let D := fderiv ℝ (momentum X)
  let L : Ambient → Ambient →L[ℝ] Ambient := fun p => - (D p).comp (crossL.flip p)
  let B : ℝ → Ambient := fun t => momentum X (c t) - momentum X x
  have hC1 (p : Ambient) (hp : p ∈ roundSphere) : ContDiffAt ℝ 1 (momentum X) p :=
    contDiffAt_momentum (hX.1 p hp).contDiffAt
  have hDc : ContinuousOn D roundSphere := fun p hp =>
    ((hC1 p hp).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hLc : ContinuousOn L roundSphere :=
    (hDc.clm_comp crossL.flip.continuous.continuousOn).neg
  have hcompact : IsCompact roundSphere := isCompact_sphere _ _
  obtain ⟨K, hK⟩ := hcompact.exists_bound_of_continuousOn hLc
  have hKlip (t : ℝ) : LipschitzOnWith K.toNNReal (L (c t)) univ := by
    apply ((L (c t)).lipschitz.lipschitzOnWith).weaken
    exact_mod_cast (hK (c t) (hcSphere t)).trans (Real.le_coe_toNNReal _)
  have hB (t : ℝ) : HasDerivAt B (L (c t) (B t)) t := by
    have hD : HasFDerivAt (momentum X) (D (c t)) (c t) :=
      ((hC1 (c t) (hcSphere t)).differentiableAt one_ne_zero).hasFDerivAt
    have hDX : D (c t) (X (c t)) = 0 := momentum_fderiv_apply hD (heq (c t) (hcSphere t))
    have h := (hD.comp_hasDerivAt t (hcDeriv t)).sub_const (momentum X x)
    have hLB : L (c t) (B t) = D (c t) (sphereJ (momentum X x) (c t)) := by
      change -(D (c t) (crossL (momentum X (c t) - momentum X x) (c t))) = _
      rw [map_sub, sub_apply, map_sub, crossL_apply, crossL_apply,
        momentum_cross (hcSphere t) (hX.2 _ (hcSphere t)), hDX, zero_sub, neg_neg]
    rw [hLB]
    exact h
  have hglobal : B = fun _ => 0 :=
    ODE_solution_unique_univ (v := fun t v => L (c t) v) (s := fun _ => univ) (t₀ := 0)
      hKlip (fun t => ⟨hB t, mem_univ _⟩)
      (fun t => ⟨by simpa only [map_zero] using hasDerivAt_const t (0 : Ambient), mem_univ _⟩)
      (by simp [B, c])
  have horth : ⟪z, sphereJ x u⟫ = 0 := by
    change ⟪z, sphereJ x (a⁻¹ • X x)⟫ = 0
    rw [← crossL_apply, map_smul, crossL_apply, real_inner_smul_right]
    change a⁻¹ * ⟪z, momentum X x⟫ = 0
    rw [hzorth, mul_zero]
  obtain ⟨t, rfl⟩ := mem_range_circle hxx huu hxu hz horth ha.ne'
  exact sub_eq_zero.mp (congrFun hglobal t)

/-- Two distinct great circles through nonzero values would give different conserved vectors at
a point of intersection. -/
private lemma field_eq_zero {X : Ambient → Ambient} (hX : IsAnalyticTangentField X)
    (heq : ∀ x ∈ roundSphere, HasRoundCovariantDerivativeAt X x (X x) 0 ∨
      HasRoundCovariantDerivativeAt (momentum X) x (X x) 0)
    {x : Ambient} (hx : x ∈ roundSphere) : X x = 0 := by
  by_contra hv
  let n := momentum X x
  have hn : n ≠ 0 := by
    intro hn
    have hc := momentum_cross hx (hX.2 x hx)
    change sphereJ n x = X x at hc
    rw [hn, ← crossL_apply, map_zero, zero_apply] at hc
    exact hv hc.symm
  let u := (‖n‖⁻¹ : ℝ) • n
  let c := circle x u 1
  have hxn : ⟪x, n⟫ = 0 := inner_left_cross x (X x)
  have hu : ⟪u, u⟫ = 1 := (mem_roundSphere_iff_inner u).mp (normalized_mem_roundSphere hn)
  have hxu : ⟪x, u⟫ = 0 := by simp [u, real_inner_smul_right, hxn]
  have hc : ContinuousAt (fun t => momentum X (c t)) 0 := by
    have hc0 : c 0 = x := circle_zero x u 1
    have hm : ContinuousAt (momentum X) (c 0) :=
      (contDiffAt_momentum (hX.1 _ (hc0 ▸ hx)).contDiffAt).continuousAt
    exact hm.comp (circle_deriv x u 1 0).continuousAt
  have hnear : ∀ᶠ t in 𝓝 0, momentum X (c t) ≠ 0 :=
    hc.eventually_ne (by simpa only [c, circle_zero] using hn)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let t := min r Real.pi / 2
  have hm : 0 < min r Real.pi := lt_min hr Real.pi_pos
  have ht : 0 < t := half_pos hm
  have htr : t < r := (half_lt_self hm).trans_le (min_le_left _ _)
  have htp : t < Real.pi := (half_lt_self hm).trans_le (min_le_right _ _)
  let y := c t
  have hy : y ∈ roundSphere :=
    circle_mem x u ((mem_roundSphere_iff_inner x).mp hx) hu hxu 1 t
  have hym : momentum X y ≠ 0 := hball t (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact htr)
  have hvy : X y ≠ 0 := fun h => hym (by simp [momentum, h])
  have hyn : ⟪y, n⟫ ≠ 0 := by
    have hnn : ⟪n, n⟫ ≠ 0 := mt inner_self_eq_zero.mp hn
    simp only [y, c, circle, one_mul, inner_add_left, real_inner_smul_left, hxn, mul_zero,
      zero_add, u]
    exact mul_ne_zero (Real.sin_pos_of_pos_of_lt_pi ht htp).ne'
      (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hn)) hnn)
  let w := sphereJ n (momentum X y)
  have hw : w ≠ 0 := by
    intro hw
    have h := cross_cross_right y n (momentum X y)
    change sphereJ y w = _ at h
    rw [hw, cross_zero_right, show ⟪y, momentum X y⟫ = 0 from inner_left_cross _ _,
      zero_smul, zero_sub, real_inner_comm y n] at h
    exact smul_ne_zero hyn hym (neg_eq_zero.mp h.symm)
  let z := (‖w‖⁻¹ : ℝ) • w
  have hz : z ∈ roundSphere := normalized_mem_roundSphere hw
  have hzn : ⟪z, n⟫ = 0 := by
    rw [real_inner_comm n z]
    simp [z, w, real_inner_smul_right]
  have hzy : ⟪z, momentum X y⟫ = 0 := by
    rw [real_inner_comm (momentum X y) z]
    simp [z, w, real_inner_smul_right]
  have hzmx := momentum_eq_on_greatCircle hX heq hx hv hz hzn
  have hzmy := momentum_eq_on_greatCircle hX heq hy hvy hz hzy
  apply hyn
  change ⟪y, momentum X x⟫ = 0
  rw [← hzmx, hzmy]
  exact inner_left_cross _ _

end OMA.P_mo_292986

open Set OMA.S_mo_292986 OMA.P_mo_292986 in
/-- Either covariant derivative equation forces the tangent field to vanish on the sphere. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292986.main) := by
  rintro ⟨X, hX, ⟨γ, T, U, hγ, _, _, _⟩, hcov⟩
  have heq (x : Ambient) (hx : x ∈ roundSphere) :=
    hcov.imp (fun h => h x hx) (fun h => h x hx)
  rcases hγ with ⟨_, _, ⟨s, t, hst⟩, hrange, hcurve⟩
  have hzero (r : ℝ) : HasDerivAt γ 0 r := by
    have h : HasDerivAt γ (X (γ r)) r := hcurve r
    rw [field_eq_zero hX heq (hrange (mem_range_self r))] at h
    exact h
  exact hst (is_const_of_deriv_eq_zero (fun r => (hzero r).differentiableAt)
    (fun r => (hzero r).deriv) s t)
