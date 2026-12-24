import OMAStatements.S_mo_408356

open OMA.S_mo_408356
open UpperHalfPlane hiding I
open ModularForm MatrixGroups EisensteinSeries Filter Topology
open scoped Manifold Real
noncomputable section
namespace Counter

open Complex

def q (z : ℍ) := exp (2 * π * I * z)
def term (z : ℍ) (n : ℕ+) : ℂ :=
  (ArithmeticFunction.sigma 1 (n : ℕ) : ℂ) * q z ^ (n : ℕ)

set_option maxHeartbeats 800000 in
lemma limE : Tendsto E2 atImInfty (𝓝 1) := by
  have hq : Tendsto q atImInfty (𝓝 0) := by
    unfold q
    simpa [Function.Periodic.qParam, q, div_one, Function.comp_def] using
      (qParam_tendsto_atImInfty (h := 1) zero_lt_one)
  let w : ℍ := ⟨I, by simp⟩
  have hs : Summable (term w) := by
    exact (summable_sigma_mul_cexp_pow (k := 2) (by decide) w).comp_injective
      (show Function.Injective (fun n : ℕ+ => (n : ℕ)) from Subtype.val_injective)
  have ht : Tendsto (fun z => ∑' n, term z n) atImInfty (𝓝 (∑' _n : ℕ+, (0 : ℂ))) := by
    apply tendsto_tsum_of_dominated_convergence hs.norm
    · intro n
      simpa only [term, zero_pow n.ne_zero, mul_zero] using
        (hq.pow (n : ℕ)).const_mul (ArithmeticFunction.sigma 1 (n : ℕ) : ℂ)
    · have hp : 0 < ‖q w‖ := norm_pos_iff.mpr (exp_ne_zero _)
      filter_upwards [hq.norm.eventually (gt_mem_nhds (by simpa using hp : ‖(0 : ℂ)‖ < ‖q w‖))] with z hz n
      simp only [term, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (norm_nonneg _)
  rw [tsum_zero] at ht
  have H := (ht.const_mul (24 : ℂ)).const_sub (1 : ℂ)
  rw [mul_zero, sub_zero] at H
  exact H.congr (fun z => (E2_eq_tsum_cexp z).symm)

def a : ℂ := π * I / 6
def A (z : ℂ) := a * E2 (ofComplex z)
def U : Set ℂ := {z | 0 < z.im}

lemma op : IsOpen U := isOpen_lt continuous_const continuous_im

lemma holA : DifferentiableOn ℂ A U :=
  (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).const_mul a

lemma limA : Tendsto (fun z : ℍ => A z) atImInfty (𝓝 a) := by
  simpa [A, Function.comp_def] using limE.const_mul a

-- Apply the Cauchy estimate on unit discs high in the upper half-plane.
lemma limD {F : ℂ → ℂ} {b : ℂ} (h : DifferentiableOn ℂ F U)
    (ht : Tendsto (fun z : ℍ => F z) atImInfty (𝓝 b)) :
    Tendsto (fun z : ℍ => deriv F z) atImInfty (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨M, hM⟩ := (atImInfty_mem _).mp (Metric.tendsto_nhds.mp ht (ε/2) (by positivity))
  apply (atImInfty_mem _).mpr
  refine ⟨max M 0 + 2, fun z hz => ?_⟩
  have aux (w : ℂ) (hw : w ∈ Metric.closedBall (z : ℂ) 1) : 0 < w.im ∧ M ≤ w.im := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hw
    have hh := (im_le_norm ((z : ℂ) - w)).trans hw
    rw [sub_im] at hh
    change max M 0 + 2 ≤ (z : ℂ).im at hz
    constructor <;> linarith [le_max_left M (0 : ℝ), le_max_right M (0 : ℝ)]
  have he' : ‖deriv (fun w => F w - b) (z : ℂ)‖ ≤ (ε / 2) / 1 := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
    · exact (h.sub_const b).diffContOnCl_ball fun w hw => (aux w hw).1
    · intro w hw
      obtain ⟨hw1, hw2⟩ := aux w (Metric.sphere_subset_closedBall hw)
      have hh : dist (F w) b < ε / 2 := hM ⟨w, hw1⟩ hw2
      rw [← dist_eq_norm]
      exact hh.le
  change dist (deriv F (z : ℂ)) 0 < ε
  rw [dist_zero_right]
  rw [deriv_sub_const, div_one] at he'
  linarith

abbrev G := SL(2, ℤ)
abbrev gl (g : G) := Matrix.SpecialLinearGroup.mapGL ℝ g
def J (g : G) (z : ℂ) := denom (gl g) z
def c (g : G) : ℂ := g 1 0

lemma J_eq (g : G) (z : ℂ) : J g z = c g * z + (g 1 1 : ℂ) := by
  simp [J, denom, gl, c, Matrix.SpecialLinearGroup.mapGL]

lemma dJ (g : G) (z : ℂ) : HasDerivAt (J g) (c g) z := by
  simp_rw [funext (J_eq g)]
  simpa using ((hasDerivAt_id' z).const_mul (c g)).add_const (g 1 1 : ℂ)

lemma dact (g : G) (z : ℍ) :
    HasDerivAt (fun w : ℂ => ((g • ofComplex w : ℍ) : ℂ)) (1 / J g z ^ 2) (z : ℂ) := by
  have det : ((gl g).val.det) = 1 := by
    exact congrArg Units.val (Matrix.SpecialLinearGroup.det_mapGL (S := ℝ) g)
  have h := (hasStrictDerivAt_smul (g := gl g) (by rw [det]; norm_num) z).hasDerivAt
  rw [det, Complex.ofReal_one] at h
  exact h

lemma actA (g : G) (z : ℍ) :
    A ↑(g • z) = J g z ^ 2 * A z + c g * J g z := by
  have h := congrFun (E2_slash_action g) z
  rw [SL_slash_def, riemannZeta_two] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2, zpow_neg, zpow_ofNat] at h
  change E2 (g • z) * (J g z ^ 2)⁻¹ = E2 z -
    1 / (2 * ((π : ℂ) ^ 2 / 6)) * (2 * π * I * c g / J g z) at h
  simp only [A, ofComplex_apply, a]
  have hJ : J g z ≠ 0 := denom_ne_zero _ _
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp at h
  linear_combination I / 6 * h - c g * J g z * Complex.I_sq

-- The transformation law for A makes B and C modular of weights four and six.
-- The error R in the last differential equation has weight eight.
def B (z : ℂ) := A z ^ 2 - deriv A z
def C (z : ℂ) := A z * B z - deriv B z / 4
def R (z : ℂ) := A z * C z - deriv C z / 6 - B z ^ 2

lemma holB : DifferentiableOn ℂ B U := (holA.pow 2).sub (holA.deriv op)
lemma holC : DifferentiableOn ℂ C U := (holA.mul holB).sub ((holB.deriv op).div_const 4)
lemma holR : DifferentiableOn ℂ R U :=
  ((holA.mul holC).sub ((holC.deriv op).div_const 6)).sub (holB.pow 2)

lemma hd {F : ℂ → ℂ} (h : DifferentiableOn ℂ F U) (z : ℍ) :
    HasDerivAt F (deriv F z) (z : ℂ) := (h.differentiableAt (op.mem_nhds z.im_pos)).hasDerivAt

lemma actD {F H : ℂ → ℂ} {b : ℂ} (h : DifferentiableOn ℂ F U)
    (g : G) (z : ℍ) (e : ∀ w : ℍ, F ↑(g • w) = H w)
    (d : HasDerivAt H b (z : ℂ)) :
    deriv F ↑(g • z) = b * J g z ^ 2 := by
  have ha := dact g z
  have h' := hd h (g • ofComplex (z : ℂ))
  have hh := h'.comp (z : ℂ) ha
  have eq : H =ᶠ[𝓝 (z : ℂ)] F ∘ (fun w : ℂ => ((g • ofComplex w : ℍ) : ℂ)) := by
    filter_upwards [op.mem_nhds (show (z : ℂ) ∈ U from z.im_pos)] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos (show 0 < w.im from hw)]
    exact (e ⟨w, hw⟩).symm
  have t := (hh.congr_of_eventuallyEq eq).unique d
  rw [ofComplex_apply, ← mul_div_assoc, mul_one] at t
  exact (div_eq_iff (pow_ne_zero 2 (show J g z ≠ 0 from denom_ne_zero _ _))).mp t

lemma actB (g : G) (z : ℍ) : B ↑(g • z) = J g z ^ 4 * B z := by
  have t := actD holA g z (actA g)
    ((((dJ g z).pow 2).mul (hd holA z)).add ((dJ g z).const_mul (c g)))
  unfold B
  rw [actA, t]
  simp only [Pi.pow_apply]
  ring

lemma actC (g : G) (z : ℍ) : C ↑(g • z) = J g z ^ 6 * C z := by
  have t := actD holB g z (actB g) (((dJ g z).pow 4).mul (hd holB z))
  unfold C
  rw [actA, actB, t]
  simp only [Pi.pow_apply]
  ring

lemma actR (g : G) (z : ℍ) : R ↑(g • z) = J g z ^ 8 * R z := by
  have t := actD holC g z (actC g) (((dJ g z).pow 6).mul (hd holC z))
  unfold R
  rw [actA, actB, actC, t]
  simp only [Pi.pow_apply]
  ring

lemma limB : Tendsto (fun z : ℍ => B z) atImInfty (𝓝 (a ^ 2)) := by
  simpa only [sub_zero, B] using (limA.pow 2).sub (limD holA limA)

lemma limC : Tendsto (fun z : ℍ => C z) atImInfty (𝓝 (a * a ^ 2)) := by
  simpa only [zero_div, sub_zero, C] using
    (limA.mul limB).sub ((limD holB limB).div_const 4)

def r (z : ℍ) := R z

lemma limR : IsZeroAtImInfty r := by
  have t := ((limA.mul limC).sub ((limD holC limC).div_const 6)).sub (limB.pow 2)
  rw [show a * (a * a ^ 2) - 0 / 6 - (a ^ 2) ^ 2 = 0 by ring] at t
  exact t

lemma slashR (g : G) : r ∣[(8 : ℤ)] g = r := by
  funext z
  rw [SL_slash_def]
  change R ↑(g • z) * J g z ^ (-(8 : ℤ)) = R z
  rw [actR, zpow_neg, zpow_ofNat]
  have h : J g z ≠ 0 := denom_ne_zero _ _
  field_simp

def formR : CuspForm 𝒮ℒ 8 where
  toFun := r
  slash_action_eq' := by
    rintro _ ⟨g, rfl⟩
    exact slashR g
  holo' := by
    apply UpperHalfPlane.mdifferentiable_iff.mpr
    apply holR.congr
    intro w hw
    simp [r, ofComplex_apply_of_im_pos (show 0 < w.im from hw)]
  zero_at_cusps' := by
    intro p hp
    obtain ⟨g, hg⟩ := isCusp_SL2Z_iff'.mp hp
    apply (OnePoint.isZeroAt_iff_exists_SL2Z hp).mpr
    exact ⟨g, hg.symm, by rw [slashR]; exact limR⟩

-- Dividing by the discriminant gives a modular form of negative weight.
lemma zeroR (z : ℍ) : R z = 0 := by
  have h := ModularFormClass.levelOne_neg_weight_eq_zero (k := 8 - 12) (by decide)
    (CuspForm.discriminantEquiv formR)
  have he : CuspForm.discriminantEquiv formR = 0 := DFunLike.coe_injective h
  have he' : formR = 0 := CuspForm.discriminantEquiv.injective (he.trans (map_zero _).symm)
  exact DFunLike.congr_fun he' z

def P : OMA.S_mo_408356.Field :=
  let x : Fin 3 → MvPolynomial (Fin 3) ℚ := MvPolynomial.X
  ![x 0 ^ 2 - x 1, 4 * (x 0 * x 1 - x 2), 6 * (x 0 * x 2 - x 1 ^ 2)]

def f (z : ℂ) : Fin 3 → ℂ := ![A z, B z, C z]

lemma solve : Solves P U f := by
  intro z hz i
  have ha := hd holA ⟨z, hz⟩
  have hb := hd holB ⟨z, hz⟩
  have hc := hd holC ⟨z, hz⟩
  have hr : A z * C z - deriv C z / 6 - B z ^ 2 = 0 := zeroR ⟨z, hz⟩
  fin_cases i
  · have e : velocity P (f z) 0 = deriv A z := by
      simp [velocity, P, f, B]
    exact e.symm ▸ (show HasDerivAt A (deriv A z) z from ha)
  · have e : velocity P (f z) 1 = deriv B z := by
      simp [velocity, P, f, C]
      ring
    exact e.symm ▸ (show HasDerivAt B (deriv B z) z from hb)
  · have e : velocity P (f z) 2 = deriv C z := by
      simp [velocity, P, f]
      linear_combination 6 * hr
    exact e.symm ▸ (show HasDerivAt C (deriv C z) z from hc)

-- A matrix with bottom row given by the denominator and negative numerator
-- sends a vertical approach to a rational point to imaginary infinity.
def ray (x : ℚ) (t : ℝ) : ℍ := ofComplex ((x : ℂ) + t * I)

lemma ray_eq (x : ℚ) {t : ℝ} (ht : 0 < t) :
    (ray x t : ℂ) = (x : ℂ) + t * I := by
  simp [ray, ofComplex_apply_of_im_pos (show 0 < ((x : ℂ) + t * I).im by simpa using ht)]

lemma limRay (x : ℚ) : Tendsto (fun t => (ray x t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
  have ht : Tendsto (fun t : ℝ => (x : ℂ) + t * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    simpa using (show Continuous (fun t : ℝ => (x : ℂ) + t * I) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (ray_eq x ht).symm

lemma cusp (x : ℚ) : ∃ g : G, J g x = 0 ∧
    Tendsto (fun t => g • ray x t) (𝓝[>] (0 : ℝ)) atImInfty := by
  obtain ⟨g, hg, hg'⟩ := x.isCoprime_num_den.symm.neg_right.exists_SL2_row 1
  have hd : (x.den : ℂ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have eq (z : ℂ) : J g z = (x.den : ℂ) * z - x.num := by
    simp [J_eq, c, hg, hg', sub_eq_add_neg]
  have h0 : J g x = 0 := by
    rw [eq, Rat.cast_def]
    field_simp
    ring
  refine ⟨g, h0, ?_⟩
  apply tendsto_comap_iff.mpr
  have hd' : 0 < (x.den : ℝ) := by exact_mod_cast x.den_pos
  apply (tendsto_inv_nhdsGT_zero.atTop_mul_const
    (show 0 < ((x.den : ℝ) ^ 2)⁻¹ by positivity)).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change t⁻¹ * _ = (gl g • ray x t).im
  have hj : denom (gl g) (ray x t : ℂ) = x.den * t * I := by
    change J g (ray x t) = _
    rw [eq, ray_eq x ht]
    rw [eq] at h0
    linear_combination h0
  rw [im_smul_eq_div_normSq, hj]
  have hi : (ray x t).im = t := by
    change (ray x t : ℂ).im = _
    simp [ray_eq x ht]
  simp [hi, gl, normSq_mul, sq]
  field_simp

-- A continuous extension at a rational point would force the limit a to vanish.
lemma barrier {V : Set ℂ} (hv : IsOpen V) {b : ℂ → ℂ} (hb : ContinuousOn b V)
    (he : Set.EqOn A b (U ∩ V)) (x : ℚ) (hx : (x : ℂ) ∈ V) : False := by
  obtain ⟨g, hg, ht⟩ := cusp x
  have hj := ((dJ g x).continuousAt.tendsto.comp (limRay x))
  rw [hg] at hj
  have h := ((hj.pow 2).mul ((hb.continuousAt (hv.mem_nhds hx)).tendsto.comp
    (limRay x))).add (hj.const_mul (c g))
  rw [zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero] at h
  have ha : a = 0 := by
    refine tendsto_nhds_unique (limA.comp ht) (h.congr' ?_)
    filter_upwards [(limRay x).eventually (hv.eventually_mem hx)] with t htv
    simp only [Function.comp_apply, actA, he (show (ray x t : ℂ) ∈ U ∩ V from
      ⟨(ray x t).im_pos, htv⟩)]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact (div_ne_zero (mul_ne_zero hp I_ne_zero) (by norm_num : (6 : ℂ) ≠ 0)) ha

lemma cv : Convex ℝ U := convex_halfSpace_gt imLm.isLinear 0

lemma analytic {V : Set ℂ} {b : ℂ → Fin 3 → ℂ} (hv : IsOpen V) (hb : Solves P V b)
    (i : Fin 3) : AnalyticOnNhd ℂ (fun w => b w i) V :=
  DifferentiableOn.analyticOnNhd (fun w hw =>
    (hb w hw i).differentiableAt.differentiableWithinAt) hv

lemma leaf : IsGraphLeaf P U f := by
  refine ⟨op, ⟨⟨I, by simp [U]⟩, cv.isPreconnected⟩, solve, ?_⟩
  rintro p ρ b hb ⟨z, hz, he⟩
  have hd := (convex_ball p ρ).isPreconnected
  have eq (i : Fin 3) : Set.EqOn (fun w => f w i) (fun w => b w i) (U ∩ Metric.ball p ρ) := by
    apply ((analytic op solve i).mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((analytic Metric.isOpen_ball hb i).mono Set.inter_subset_right)
      (cv.inter (convex_ball p ρ)).isPreconnected hz
    filter_upwards [he] with w hw using congrFun hw i
  have sub : Metric.ball p ρ ⊆ U := by
    intro w hw
    by_contra hn
    have hw' : w.im ≤ 0 := le_of_not_gt hn
    obtain ⟨y, hy, hy'⟩ := hd.intermediate_value hw hz.2 continuous_im.continuousOn
      (show (0 : ℝ) ∈ Set.Icc w.im z.im from ⟨hw', le_of_lt hz.1⟩)
    have hy0 : (y.re : ℂ) = y := by simpa [hy'] using re_add_im y
    obtain ⟨x, hx⟩ := Rat.denseRange_cast.exists_mem_open
      (Metric.isOpen_ball.preimage continuous_ofReal)
      (show (Complex.ofReal ⁻¹' Metric.ball p ρ).Nonempty from ⟨y.re, by
        simpa [Set.mem_preimage, hy0] using hy⟩)
    apply barrier Metric.isOpen_ball (analytic Metric.isOpen_ball hb 0).continuousOn (eq 0) x
    simpa using hx
  exact ⟨sub, fun w hw => funext fun i => eq i ⟨sub hw, hw⟩⟩

def u (z : ℂ) : ℝ := -z.im

lemma subharm : Subharmonic U u := by
  refine ⟨continuous_im.neg.continuousOn.upperSemicontinuousOn, ?_⟩
  intro z ρ _ _
  have h : InnerProductSpace.HarmonicOnNhd u (Metric.closedBall z |ρ|) := by
    intro w _
    exact (analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_im.neg
  exact h.circleAverage_eq.ge

lemma bounded : BddAbove (u '' U) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact neg_nonpos.mpr (le_of_lt hz)

end Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408356.main) := by
  intro h
  obtain ⟨b, hb⟩ := h _ _ _ Counter.leaf _ Counter.subharm Counter.bounded
  have he := (hb Complex.I (by simp [Counter.U])).trans
    (hb (Complex.I + Complex.I) (by norm_num [Counter.U])).symm
  norm_num [Counter.u] at he
