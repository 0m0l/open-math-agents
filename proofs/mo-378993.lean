import OMAStatements.S_mo_378993

/-!
For the half-plane Dirichlet problem in MO 378993 the partial transform must
be taken on tempered distributions. Lebesgue measure represents the constant
function one. The Fourier convention in Mathlib uses a factor of two pi in
the exponential. The point mass at zero acts by evaluating a test function.
Source: https://mathoverflow.net/questions/378993
-/

namespace HalfPlaneFourier

open MeasureTheory FourierTransform SchwartzMap TemperedDistribution
open scoped FourierTransform SchwartzMap TemperedDistribution

theorem transform_horizontal_constant (c y : ℝ) :
    𝓕 (((c*y : ℝ) : ℂ) • (volume : Measure ℝ).toTemperedDistribution) =
      ((c*y : ℝ) : ℂ) • delta (0 : ℝ) := by
  rw [fourier_smul]
  congr 1
  ext g
  rw [TemperedDistribution.fourier_apply, TemperedDistribution.delta_apply]
  change (∫ x : ℝ, (𝓕 g) x) = g 0
  have inv := congrArg (fun h : 𝓢(ℝ, ℂ) ↦ h 0) (show (𝓕⁻ (𝓕 g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) = g by simp)
  change (𝓕⁻ (𝓕 g)) 0 = g 0 at inv
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq] at inv
  simpa using inv

theorem zero_frequency_ode (c : ℝ) (g : 𝓢(ℝ, ℂ)) :
    let a := fun y : ℝ ↦ (((c*y : ℝ) : ℂ) • delta (0 : ℝ)) g
    a 0 = 0 ∧ (∀ y, HasDerivAt a ((c : ℂ) * g 0) y) ∧
    (∀ y, deriv (deriv a) y = 0) ∧
    (g 0 = 0 → ∀ y, a y = 0) := by
  dsimp only
  have hv (y : ℝ) : (((c*y : ℝ) : ℂ) • delta (0 : ℝ)) g = (c:ℂ) * (y:ℂ) * g 0 := by
    simp [smul_eq_mul]
  have hd (y : ℝ) : HasDerivAt (fun v : ℝ ↦ (((c*v : ℝ) : ℂ) • delta (0 : ℝ)) g)
      ((c:ℂ)*g 0) y := by
    simp_rw [hv]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (c : ℂ)).mul_const (g 0)
  refine ⟨by simp,hd,?_,?_⟩
  · intro y
    have eq : deriv (fun v : ℝ ↦ (((c*v : ℝ) : ℂ) • delta (0 : ℝ)) g) =
        fun _ ↦ (c:ℂ)*g 0 := funext fun v ↦ (hd v).deriv
    rw [eq]
    exact deriv_const _ _
  · intro hg y
    simp [hg]

end HalfPlaneFourier


/-!
Bounded-gradient Liouville theorem for the half-plane in MO 378993. The
boundary value is understood as a continuous trace on the closed half-plane.
A scale-dependent harmonic polynomial compares values on a half disk with
values on its semicircle and diameter.
-/

namespace HalfPlaneLiouville

open Complex InnerProductSpace Set Metric Filter
open scoped Topology

private lemma flat_at_max {v : ℂ → ℝ} {a : ℂ}
    (hv : HarmonicAt v a) (hm : IsLocalMax v a) : ∀ᶠ z in 𝓝 a, v z = v a := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hv.eventually
  obtain ⟨F,hF,hre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (show HarmonicOnNhd v (ball a r) from fun z hz ↦ hball (mem_ball.mp hz))
  have ha : a ∈ ball a r := mem_ball_self hr
  have hnorm (z : ℂ) (hz : z ∈ ball a r) : ‖Complex.exp (F z)‖ = Real.exp (v z) := by
    rw [Complex.norm_exp]
    exact congrArg Real.exp (hre hz)
  have hmax : IsLocalMax (norm ∘ fun z ↦ Complex.exp (F z)) a := by
    filter_upwards [hm,ball_mem_nhds a hr] with z hzm hz
    simpa [Function.comp_def,hnorm z hz,hnorm a ha] using Real.exp_le_exp.mpr hzm
  have hd : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ (fun w ↦ Complex.exp (F w)) z := by
    filter_upwards [ball_mem_nhds a hr] with z hz using (hF z hz).differentiableAt.cexp
  filter_upwards [Complex.norm_eventually_eq_of_isLocalMax hd hmax,ball_mem_nhds a hr] with z he hz
  exact Real.exp_injective (by simpa only [hnorm z hz,hnorm a ha] using he)

private lemma maximum_on_compact {K : Set ℂ} (hk : IsCompact K) {u : ℂ → ℝ}
    (hc : ContinuousOn u K) (hh : HarmonicOnNhd u (interior K))
    (hb : ∀ z ∈ K, z ∉ interior K → u z ≤ 0) : ∀ z ∈ K, u z ≤ 0 := by
  intro z hz
  obtain ⟨a,ha,hm⟩ := hk.exists_isMaxOn ⟨z,hz⟩ hc
  let S := K ∩ u ⁻¹' ({u a} : Set ℝ)
  have hs : IsCompact S := hk.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hk.isClosed isClosed_singleton) inter_subset_left
  obtain ⟨b,hbS,hbmax⟩ := hs.exists_isMaxOn (show S.Nonempty from ⟨a,ha,rfl⟩)
    Complex.continuous_re.continuousOn
  have hba : u b = u a := hbS.2
  have hab : IsMaxOn u K b := fun t ht ↦ (hm ht).trans_eq hba.symm
  have hout : b ∉ interior K := by
    intro hi
    have hloc := flat_at_max (hh b hi) (hab.isLocalMax (mem_interior_iff_mem_nhds.mp hi))
    have ev : ∀ᶠ t in 𝓝 b, t ∈ S := by
      filter_upwards [hloc,mem_interior_iff_mem_nhds.mp hi] with t h₂ ht using ⟨ht,h₂.trans hba⟩
    obtain ⟨r,hr,hmem⟩ := Metric.eventually_nhds_iff.mp ev
    let c : ℂ := b + ((r/2 : ℝ) : ℂ)
    have hc' : dist c b < r := by
      simp only [c,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
      linarith
    have hle : c.re ≤ b.re := hbmax (hmem hc')
    simp only [c,Complex.add_re,Complex.ofReal_re] at hle
    linarith
  exact (hab hz).trans (hb b hbS.1 hout)

private noncomputable def barrier (a R : ℝ) (z : ℂ) : ℝ :=
  ((z - (a : ℂ)) ^ 2).re / R^2 + 2*z.im/R

private theorem harmonic_barrier (a R : ℝ) (z : ℂ) : HarmonicAt (barrier a R) z := by
  have hp : AnalyticAt ℂ (fun w : ℂ ↦ (w - (a : ℂ))^2) z := by fun_prop
  have hid : AnalyticAt ℂ (fun w : ℂ ↦ w) z := analyticAt_id
  convert (hp.harmonicAt_re.const_smul (c := 1/R^2)).add (hid.harmonicAt_im.const_smul (c := 2/R)) using 1
  ext w
  simp [barrier, smul_eq_mul]
  ring

/-- The semicircle and the diameter are controlled by an explicit harmonic
polynomial. This version only assumes the growth estimate in the source. -/
private theorem halfdisk_estimate {u : ℂ → ℝ} (q M : ℝ) (hq : 0 < q) (hM : 0 ≤ M)
    (hu : HarmonicOnNhd u {z | 0 < z.im})
    (hc : ContinuousOn u {z | 0 ≤ z.im}) (hb : ∀ a : ℝ, u (a : ℂ) = 0)
    (growth : ∀ z, 0 ≤ z.im → u z ≤ M * z.im ^ q)
    (a R y : ℝ) (hR : 0 < R) (hy : 0 ≤ y) (hyR : y ≤ R) :
    u ((a : ℂ) + y * I) ≤ M * R^q * (2*y/R) := by
  let K := closedBall (a : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}
  have compact : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  let m := M * R^q
  have hm : 0 ≤ m := mul_nonneg hM (Real.rpow_nonneg hR.le _)
  let H := fun z : ℂ ↦ u z - m * barrier a R z
  have hK : K ⊆ {z : ℂ | 0 ≤ z.im} := inter_subset_right
  have hv : ContinuousOn H K := (hc.mono hK).sub (continuousOn_const.mul (by
    unfold barrier
    fun_prop))
  have hi {z : ℂ} (hz : z ∈ interior K) : 0 < z.im := by
    have hz0 := (hK (interior_subset hz) : 0 ≤ z.im)
    by_contra! h
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    let w := z - (r/2 : ℝ) * I
    have hdist : w ∈ ball z r := by
      simp only [w,mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,Complex.norm_I,mul_one,abs_of_pos (half_pos hr)]
      linarith
    have hbad := (hK (hsub hdist) : 0 ≤ w.im)
    simp [w, Complex.mul_im] at hbad
    linarith
  have harmonic : HarmonicOnNhd H (interior K) := by
    intro z hz
    exact (hu z (hi hz)).sub ((harmonic_barrier a R z).const_smul (c := m))
  have hsphere (z : ℂ) (h : dist z (a : ℂ) = R) :
      (z.re-a)^2+z.im^2=R^2 := by
    rw [← h, dist_eq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply, sq]
  have hbdy : ∀ z ∈ K, z ∉ interior K → H z ≤ 0 := by
    intro z hz hnot
    have hyz : 0 ≤ z.im := hz.2
    have hrad : dist z (a : ℂ) ≤ R := hz.1
    have hbform : barrier a R z = ((z.re-a)^2-z.im^2)/R^2 + 2*z.im/R := by
      simp [barrier, sq,Complex.mul_re]
    by_cases hz0 : z.im = 0
    · have hreal : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hz0])
      have hu0 : u z = 0 := hreal ▸ hb z.re
      have hnon : 0 ≤ barrier a R z := by
        rw [hbform,hz0]
        simpa using div_nonneg (sq_nonneg (z.re-a)) (sq_nonneg R)
      exact sub_nonpos.mpr (hu0.trans_le (mul_nonneg hm hnon))
    · have hzy : 0 < z.im := lt_of_le_of_ne hyz (Ne.symm hz0)
      have hd : dist z (a : ℂ) = R := by
        apply hrad.eq_of_not_lt
        intro hlt
        apply hnot
        exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
          (inter_mem (isOpen_ball.mem_nhds (show z ∈ ball (a : ℂ) R from hlt))
            ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzy))
          (fun w hw ↦ ⟨ball_subset_closedBall hw.1, (show 0 ≤ w.im from (show 0 < w.im from hw.2).le)⟩))
      have hs := hsphere z hd
      have hle : z.im ≤ R := by nlinarith [sq_nonneg (z.re-a)]
      have hge : 1 ≤ barrier a R z := by
        rw [hbform]
        field_simp
        nlinarith [mul_nonneg hyz (sub_nonneg.mpr hle)]
      have huM : u z ≤ m := (growth z hyz).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hyz hle hq.le) hM)
      exact sub_nonpos.mpr (huM.trans (by simpa using mul_le_mul_of_nonneg_left hge hm))
  let p : ℂ := (a : ℂ) + y * I
  have hpr : p.re = a := by simp [p,Complex.mul_re]
  have hpi : p.im = y := by simp [p,Complex.mul_im]
  have hp : p ∈ K := by
    constructor
    · simpa [p,mem_closedBall,dist_eq_norm,Real.norm_eq_abs,abs_of_nonneg hy] using hyR
    · exact hpi.ge.trans' hy
  have est := sub_nonpos.mp (maximum_on_compact compact hv harmonic hbdy p hp)
  have he : barrier a R p ≤ 2*y/R := by
    simp [barrier,sq,Complex.mul_re,hpr,hpi]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_self_nonneg y)) (mul_self_nonneg R)
  exact est.trans (mul_le_mul_of_nonneg_left he hm)

private theorem vanishes_of_growth {u : ℂ → ℝ} {α M : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hM : 0 ≤ M) (hu : HarmonicOnNhd u {z | 0 < z.im})
    (hc : ContinuousOn u {z | 0 ≤ z.im}) (hb : ∀ a : ℝ, u (a : ℂ) = 0)
    (growth : ∀ z, 0 ≤ z.im → u z ≤ M * z.im ^ (1-α)) (z : ℂ) (hz : 0 ≤ z.im) :
    u z ≤ 0 := by
  let C := 2*M*z.im
  have limit : Tendsto (fun R : ℝ ↦ C * R^(-α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop ha).const_mul C
  apply le_of_tendsto_of_tendsto (g := fun R : ℝ ↦ C * R^(-α))
    (tendsto_const_nhds (x := u z)) limit
  filter_upwards [eventually_gt_atTop (max 0 z.im)] with R hR
  have hr := lt_of_le_of_lt (le_max_left 0 z.im) hR
  have hy := lt_of_le_of_lt (le_max_right 0 z.im) hR
  have h := halfdisk_estimate (1-α) M (by linarith) hM hu hc hb growth z.re R z.im hr hz hy.le
  rw [Complex.re_add_im] at h
  have hp : R^(1-α) = R * R^(-α) := by
    rw [sub_eq_add_neg,Real.rpow_add hr,Real.rpow_one]
  rw [hp] at h
  calc
    u z ≤ _ := h
    _ = C * R^(-α) := by
      dsimp [C]
      field_simp


private lemma one_sided_growth {u : ℂ → ℝ} {α C : ℝ}
    (ha : α < 1) (hc : ContinuousOn u {z | 0 ≤ z.im})
    (hb : ∀ a : ℝ, u (a : ℂ) = 0)
    (hd : ∀ a y : ℝ, 0 < y → ∃ d : ℝ, HasDerivAt (fun t : ℝ ↦ u ((a : ℂ) + t * I)) d y ∧
      d ≤ C * y^(-α)) (z : ℂ) (hz : 0 ≤ z.im) :
    u z ≤ C / (1-α) * z.im^(1-α) := by
  let m := C / (1-α)
  let f := fun y : ℝ ↦ m*y^(1-α) - u ((z.re : ℂ) + y * I)
  have hc' : ContinuousOn f (Ici 0) := by
    refine (continuousOn_const.mul (Real.continuous_rpow_const (by linarith : 0 ≤ 1-α)).continuousOn).sub ?_
    apply hc.comp (by fun_prop)
    intro y hy
    simpa [Complex.mul_im] using hy
  have local_deriv (y : ℝ) (hy : 0 < y) : ∃ d : ℝ, HasDerivAt f d y ∧ 0 ≤ d := by
    obtain ⟨d,hdy,hle⟩ := hd z.re y hy
    have hh := ((Real.hasDerivAt_rpow_const (p := 1-α) (Or.inl hy.ne')).const_mul m).sub hdy
    refine ⟨_,hh,?_⟩
    rw [show 1-α-1 = -α by ring]
    have hm : m*(1-α) = C := div_mul_cancel₀ _ (by linarith)
    rw [← mul_assoc,hm]
    linarith
  have mono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hc'
    · intro y hy
      rw [interior_Ici] at hy
      obtain ⟨d,hd,_⟩ := local_deriv y hy
      exact hd.differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      obtain ⟨d,hd,hle⟩ := local_deriv y hy
      rwa [hd.deriv]
  have h := mono (show (0:ℝ) ∈ Ici 0 by simp) (show z.im ∈ Ici 0 from hz) hz
  have hw : u ((z.re : ℂ) + z.im * I) = u z := congrArg u z.re_add_im
  simpa [f,m,hb,Real.zero_rpow (by linarith : 1-α≠0),sub_nonneg,hw] using h

/-- The sublinear gradient bound and zero boundary trace force the solution to
vanish throughout the closed upper half-plane. -/
theorem vanishes {u : ℂ → ℝ} {α C : ℝ} (ha : 0 < α) (ha1 : α < 1) (hC : 0 ≤ C)
    (hu : HarmonicOnNhd u {z | 0 < z.im}) (hc : ContinuousOn u {z | 0 ≤ z.im})
    (hb : ∀ a : ℝ, u (a : ℂ) = 0)
    (grad : ∀ z : ℂ, 0 < z.im → ‖fderiv ℝ u z‖ ≤ C * z.im ^ (-α)) :
    ∀ z : ℂ, 0 ≤ z.im → u z = 0 := by
  have hd (a y : ℝ) (hy : 0 < y) :
      ∃ d : ℝ, HasDerivAt (fun t : ℝ ↦ u ((a : ℂ) + t * I)) d y ∧ ‖d‖ ≤ C*y^(-α) := by
    let p : ℂ := (a : ℂ) + y * I
    have hp : p.im = y := by simp [p,Complex.mul_im]
    have hh := (hu p (hp.trans_gt hy)).1.differentiableAt (by norm_num)
    have hline : HasDerivAt (fun t : ℝ ↦ (a : ℂ) + t * I) I y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (a : ℂ)
    have hder := hh.hasFDerivAt.comp_hasDerivAt y hline
    refine ⟨_,hder,?_⟩
    calc
      ‖fderiv ℝ u p I‖ ≤ ‖fderiv ℝ u p‖ * ‖I‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C*y^(-α) := by simpa [hp] using grad p (hp.trans_gt hy)
  have hm : 0 ≤ C / (1-α) := div_nonneg hC (by linarith)
  intro z hz
  apply le_antisymm
  · apply vanishes_of_growth ha ha1 hm hu hc hb _ z hz
    exact one_sided_growth ha1 hc hb fun a y hy ↦ by
      obtain ⟨d,h,he⟩ := hd a y hy
      exact ⟨d,h,(le_abs_self d).trans he⟩
  · have hn : ∀ a : ℝ, (-u) (a : ℂ) = 0 := by simp [hb]
    have hgr : ∀ z, 0 ≤ z.im → (-u) z ≤ C / (1-α) * z.im^(1-α) :=
      one_sided_growth ha1 hc.neg hn fun a y hy ↦ by
        obtain ⟨d,h,he⟩ := hd a y hy
        exact ⟨-d,h.neg,(neg_le_abs d).trans he⟩
    simpa using vanishes_of_growth ha ha1 hm hu.neg hc.neg hn hgr z hz

end HalfPlaneLiouville

theorem OMA.solution : type_of% @OMA.S_mo_378993.main := by
  exact ⟨HalfPlaneFourier.transform_horizontal_constant, HalfPlaneFourier.zero_frequency_ode,
    fun _ _ _ ↦ HalfPlaneLiouville.vanishes⟩
