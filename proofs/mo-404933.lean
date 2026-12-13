import OMAStatements.S_mo_404933
import Mathlib

-- The rounding reduction follows the recovered Fable draft.
namespace OMA.P_mo_404933

open Set Filter Topology MeasureTheory

-- The trapezoid kernel on a unit interval, extended periodically via the fractional part.
noncomputable def poly (a u : ℝ) : ℝ := (u-a) * (1-(u-a)) / 2
noncomputable def weight (u : ℝ) : ℝ := poly 0 (Int.fract u)

lemma weight_bounds (u : ℝ) : 0 ≤ weight u ∧ weight u ≤ 1 / 8 := by
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  unfold weight poly
  simp only [sub_zero]
  constructor
  · positivity
  · nlinarith [sq_nonneg (Int.fract u - 1 / 2)]

lemma measurable_weight : Measurable weight := by
  unfold weight poly
  have hf : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  fun_prop

lemma weight_interval (n : ℕ) {u : ℝ} (hu : u ∈ Icc (n : ℝ) (n+1)) :
    weight u = poly n u := by
  rcases eq_or_lt_of_le hu.2 with he | he
  · rw [he, ← Nat.cast_succ, weight, Int.fract_natCast]
    push_cast
    simp [poly]
  · have hf : ⌊u⌋ = (n : ℤ) := Int.floor_eq_iff.mpr (by exact_mod_cast And.intro hu.1 he)
    simp [weight, poly, Int.fract, hf]

-- Integrate the centered first-order remainder by parts using the bounded kernel.
lemma term_split (n : ℕ) (hn : 0 < n) (s : ℝ) :
    ZetaAsymptotics.term n s =
      (1/2) * (∫ u : ℝ in (n : ℝ)..(n+1), u ^ (-s-1)) -
        (s+1) * (∫ u : ℝ in (n : ℝ)..(n+1), weight u * u ^ (-s-2)) := by
  have hle : (n : ℝ) ≤ n+1 := by linarith
  have hp : ∀ u ∈ (uIcc (n : ℝ) (n+1)), 0 < u := by
    rw [uIcc_of_le hle]
    exact fun u hu => (Nat.cast_pos.mpr hn).trans_le hu.1
  have hc : ∀ r : ℝ, ContinuousOn (fun u : ℝ => u ^ r) (uIcc (n : ℝ) (n+1)) :=
    fun r u hu => (Real.continuousAt_rpow_const _ _ (Or.inl (hp u hu).ne')).continuousWithinAt
  have hpoly : ∀ u : ℝ, HasDerivAt (poly n) (1/2-(u-n)) u := by
    intro u
    have hu := (hasDerivAt_id u).sub_const (n : ℝ)
    have h := (hu.mul (hu.const_sub 1)).div_const 2
    exact h.congr_deriv (by dsimp; ring)
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := poly n) (v := fun u : ℝ => u ^ (-s-1))
    (u' := fun u : ℝ => 1/2-(u-n)) (v' := fun u : ℝ => (-s-1) * u ^ (-s-2))
    (a := (n : ℝ)) (b := (n : ℝ)+1)
    (by unfold poly; fun_prop) (hc _)
    (fun u _ => hpoly u) (fun u hu => by
      have hh := Real.hasDerivAt_rpow_const (x := u) (p := -s-1) (Or.inl (hp u (Ioo_subset_Icc_self hu)).ne')
      simpa only [show (-s-1)-1 = -s-2 by ring] using hh)
    ((by fun_prop : Continuous (fun u : ℝ => 1/2-(u-(n : ℝ)))).intervalIntegrable _ _)
    (((continuousOn_const (c := -s-1)).mul (hc _)).intervalIntegrable)
  have hweight : (∫ u : ℝ in (n : ℝ)..(n+1), weight u * u ^ (-s-2)) =
      ∫ u : ℝ in (n : ℝ)..(n+1), poly n u * u ^ (-s-2) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hle]
    intro u hu
    exact congrArg (· * u ^ (-s-2)) (weight_interval n hu)
  rw [hweight]
  have hsplit :
      (∫ u : ℝ in (n : ℝ)..(n+1), (1/2-(u-n)) * u ^ (-s-1)) =
      (1/2) * (∫ u : ℝ in (n : ℝ)..(n+1), u ^ (-s-1)) - ZetaAsymptotics.term n s := by
    conv_lhs =>
      arg 1
      ext u
      rw [sub_mul]
    have hleft : IntervalIntegrable (fun u : ℝ => (1/2)*u ^ (-s-1)) volume n (n+1) :=
      (hc _).intervalIntegrable.const_mul _
    have hright : IntervalIntegrable (fun u : ℝ => (u-n)*u ^ (-s-1)) volume n (n+1) :=
      (((by fun_prop : Continuous (fun u : ℝ => u-(n : ℝ))).continuousOn.mul (hc _))).intervalIntegrable
    rw [intervalIntegral.integral_sub hleft hright, intervalIntegral.integral_const_mul]
    congr 1
    unfold ZetaAsymptotics.term
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [show -s-1 = -(s+1) by ring, Real.rpow_neg (hp u hu).le, div_eq_mul_inv]
  have hfac :
      (∫ u : ℝ in (n : ℝ)..(n+1), poly n u * ((-s-1) * u ^ (-s-2))) =
      (-s-1) * (∫ u : ℝ in (n : ℝ)..(n+1), poly n u * u ^ (-s-2)) := by
    simp_rw [mul_left_comm (poly (n : ℝ) _) (-s-1)]
    rw [intervalIntegral.integral_const_mul]
  rw [hfac, hsplit] at ibp
  have h0 : poly n n = 0 := by simp [poly]
  have h1 : poly n (n+1) = 0 := by unfold poly; ring
  rw [h0, h1] at ibp
  nlinarith

open Complex Real

lemma exp_moment_change (j : ℕ) (t v : ℝ) :
    Real.exp v * (Real.log (Real.exp v) ^ j * Real.exp v ^ (-t-1)) =
      v ^ j * Real.exp (-(t*v)) := by
  rw [Real.log_exp, ← Real.exp_mul]
  calc
    _ = v ^ j * (Real.exp v * Real.exp (v * (-t-1))) := by ring
    _ = _ := by rw [← Real.exp_add, show v + v * (-t-1) = -(t*v) by ring]

lemma moment_integrable (j : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => Real.log u ^ j * u ^ (-t-1)) (Ioi 1) := by
  have hc := (integrableOn_comp_exp_Ioi
    (fun u : ℝ => Real.log u ^ j * u ^ (-t-1)) 0)
  rw [Real.exp_zero] at hc
  apply hc.mp
  simp_rw [smul_eq_mul, exp_moment_change]
  have hg : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ j) (Ioi 0) := by
    have := Real.GammaIntegral_convergent (s := (j : ℝ)+1) (by positivity)
    simpa [sub_eq_add_neg, Real.rpow_natCast] using this
  have hm := (integrableOn_Ioi_comp_mul_left_iff _ (0 : ℝ) ht).mpr
    (by simpa only [mul_zero] using hg)
  refine (integrableOn_congr_fun (fun v _ => ?_) measurableSet_Ioi).mp (hm.const_mul (t ^ j)⁻¹)
  rw [mul_pow]
  field_simp
  <;> ring

lemma logMoment (j : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ u : ℝ in Ioi 1, Real.log u ^ j * u ^ (-t - 1)) =
      (1 / t) ^ (j + 1) * (j.factorial : ℝ) := by
  have he := integral_comp_exp_Ioi (fun u : ℝ ↦ Real.log u ^ j * u ^ (-t - 1)) 0
  rw [Real.exp_zero] at he
  rw [← he]
  simp_rw [smul_eq_mul, exp_moment_change]
  have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (j : ℝ) + 1) (by positivity) ht
  have hcast : ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, hcast] at hg
  simpa only [Real.rpow_natCast] using hg

noncomputable def integrand (j : ℕ) (s : ℂ) (u : ℝ) : ℂ :=
  ((weight u * (-Real.log u)^j : ℝ) : ℂ) * Complex.exp ((-s-2)*(Real.log u : ℂ))

noncomputable def moment (j : ℕ) (s : ℂ) : ℂ := ∫ u : ℝ in Ioi 1, integrand j s u

lemma measurable_integrand (j : ℕ) (s : ℂ) : Measurable (integrand j s) := by
  unfold integrand
  have := measurable_weight
  fun_prop

lemma norm_integrand (j : ℕ) (s : ℂ) {u : ℝ} (hu : 1 < u) :
    ‖integrand j s u‖ = weight u * (Real.log u ^ j * u ^ (-s.re-2)) := by
  unfold integrand
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
    abs_of_nonneg (weight_bounds u).1, abs_of_nonneg (Real.log_nonneg hu.le),
    Complex.norm_exp, Real.rpow_def_of_pos (zero_lt_one.trans hu)]
  simp [Complex.mul_re]
  ring

lemma norm_integrand_le (j : ℕ) (s : ℂ) {u a : ℝ} (hu : 1 < u) (ha : a ≤ s.re) :
    ‖integrand j s u‖ ≤ (1/8) * (Real.log u ^ j * u ^ (-(a+1)-1)) := by
  rw [norm_integrand j s hu]
  refine mul_le_mul (weight_bounds u).2
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu.le (by linarith))
      (pow_nonneg (Real.log_nonneg hu.le) _)) ?_ (by norm_num)
  exact mul_nonneg (pow_nonneg (Real.log_nonneg hu.le) _) (Real.rpow_nonneg (by linarith) _)

lemma integrable_integrand (j : ℕ) {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (integrand j s) (Ioi 1) := by
  refine ((moment_integrable j (show 0 < s.re+1 by linarith)).const_mul (1/8)).mono'
    (measurable_integrand j s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact norm_integrand_le j s hu le_rfl

lemma hasDerivAt_integrand (j : ℕ) (s : ℂ) (u : ℝ) :
    HasDerivAt (fun z : ℂ => integrand j z u) (integrand (j+1) s u) s := by
  have h := ((((hasDerivAt_id s).neg.sub_const 2).mul_const (Real.log u : ℂ)).cexp).const_mul
    (((weight u * (-Real.log u)^j : ℝ) : ℂ))
  apply h.congr_deriv
  simp only [integrand, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, pow_succ,
    Pi.neg_apply, id_eq, neg_mul, one_mul]
  ring

-- On a neighborhood in the half-plane, the next log moment dominates the integrand derivative.
lemma hasDerivAt_moment (j : ℕ) {s : ℂ} (hs : -1 < s.re) :
    HasDerivAt (moment j) (moment (j+1) s) s := by
  let a := (s.re-1)/2
  have ha : -1 < a := by dsimp [a]; linarith
  have has : a < s.re := by dsimp [a]; linarith
  have hN : {z : ℂ | a < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds has
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := integrand j) (F' := integrand (j+1)) hN
    (Eventually.of_forall fun z => (measurable_integrand j z).aestronglyMeasurable)
    (integrable_integrand j hs) (measurable_integrand _ _).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (1 : ℝ))]
        with u hu
        exact fun z hz => norm_integrand_le (j+1) z hu (le_of_lt hz))
    ((moment_integrable (j+1) (show 0 < a+1 by linarith)).const_mul (1/8))
    (Eventually.of_forall fun u z _ => hasDerivAt_integrand j z u)).2

lemma norm_moment (j : ℕ) {s : ℂ} (hs : -1 < s.re) :
    ‖moment j s‖ ≤ (1/8) * ((1/(s.re+1))^(j+1) * (j.factorial : ℝ)) := by
  have hb : ∀ᵐ u : ℝ ∂volume.restrict (Ioi 1),
      ‖integrand j s u‖ ≤ (1/8) * (Real.log u ^ j * u ^ (-(s.re+1)-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact norm_integrand_le j s hu le_rfl
  refine (norm_integral_le_of_norm_le
    ((moment_integrable j (show 0 < s.re+1 by linarith)).const_mul (1/8)) hb).trans_eq ?_
  rw [integral_const_mul, logMoment j (show 0 < s.re+1 by linarith)]

lemma partition_Ioi :
    (⋃ n : ℕ, Ioc ((n+1 : ℕ) : ℝ) (((n+1 : ℕ) : ℝ)+1)) = Ioi 1 := by
  ext u
  simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  constructor
  · intro ⟨n, hn, _⟩
    push_cast at hn
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro hu
    have hu0 : 0 ≤ u := by linarith
    have hceil : 2 ≤ ⌈u⌉₊ := by
      by_contra! h
      have hh := Nat.le_ceil u
      have h' : (⌈u⌉₊ : ℝ) ≤ 1 := by exact_mod_cast (show ⌈u⌉₊ ≤ 1 by omega)
      linarith
    obtain ⟨n, he⟩ := Nat.exists_eq_add_of_le hceil
    have he' : ⌈u⌉₊ = n+2 := by omega
    use n
    constructor
    · apply (Nat.lt_ceil).mp
      omega
    · have h := Nat.le_ceil u
      rw [he'] at h
      push_cast at h ⊢
      linarith

lemma hasSum_interval_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 1)) :
    HasSum (fun n : ℕ => ∫ u : ℝ in ((n+1 : ℕ) : ℝ)..(((n+1 : ℕ) : ℝ)+1), f u)
      (∫ u : ℝ in Ioi 1, f u) := by
  have hle (n : ℕ) : ((n+1 : ℕ) : ℝ) ≤ ((n+1 : ℕ) : ℝ)+1 := by linarith
  simp_rw [intervalIntegral.integral_of_le (hle _)]
  rw [← partition_Ioi] at hf ⊢
  apply hasSum_integral_iUnion (fun _ => measurableSet_Ioc) _ hf
  intro n m hnm
  wlog hlt : n < m generalizing n m
  · exact (this hnm.symm (by omega)).symm
  have hh : ((n+1 : ℕ) : ℝ)+1 ≤ ((m+1 : ℕ) : ℝ) := by
    exact_mod_cast (show n+1+1 ≤ m+1 by omega)
  exact Set.disjoint_left.mpr fun _ hu hv => (hv.1.not_ge (hu.2.trans hh))

lemma real_integrable_weight (s : ℝ) (hs : -1 < s) :
    IntegrableOn (fun u : ℝ => weight u * u ^ (-s-2)) (Ioi 1) := by
  refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -s-2 < -1) zero_lt_one).const_mul
      (1/8)).mono' ?_ ?_
  · exact (measurable_weight.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 ≤ u := (zero_lt_one.trans hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_bounds u).1 (Real.rpow_nonneg hu' _))]
    exact mul_le_mul_of_nonneg_right (weight_bounds u).2 (Real.rpow_nonneg hu' _)

lemma real_zeta_formula {s : ℝ} (hs : 1 < s) :
    riemannZeta₀ (s : ℂ) = 1/2 + (s : ℂ)*((s : ℂ)+1)*moment 0 (s : ℂ) := by
  have hsz : (s : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt hs)
  have hz : riemannZeta (s : ℂ) = ((∑' n : ℕ, 1 / (n+1 : ℝ)^s) : ℝ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs), Complex.ofReal_tsum]
    congr 1 with n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
    norm_cast
  have hz' : riemannZeta₀ (s : ℂ) = ((1 - s * ZetaAsymptotics.termTSum s : ℝ) : ℂ) := by
    calc
      _ = riemannZeta (s : ℂ) - ((s : ℂ)-1)⁻¹ := by
        rw [riemannZeta_eq_inv_sub_add hsz]
        ring
      _ = _ := by
        rw [hz, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
          ← Complex.ofReal_sub, ← one_div, ZetaAsymptotics.zeta_limit_aux1 hs]
  have hi := hasSum_interval_Ioi (integrableOn_Ioi_rpow_of_lt (by linarith : -s-1 < -1)
    (c := (1 : ℝ)) zero_lt_one)
  have hw := hasSum_interval_Ioi (real_integrable_weight s (by linarith))
  have hsum : ZetaAsymptotics.termTSum s =
      (1/2) * (∫ u : ℝ in Ioi 1, u ^ (-s-1)) -
        (s+1) * (∫ u : ℝ in Ioi 1, weight u * u ^ (-s-2)) := by
    apply HasSum.tsum_eq
    have H := (hi.mul_left (1/2)).sub (hw.mul_left (s+1))
    have he : (fun n : ℕ => ZetaAsymptotics.term (n+1) s) =
        (fun n : ℕ => (1/2) * (∫ u : ℝ in ((n+1 : ℕ) : ℝ)..(((n+1 : ℕ) : ℝ)+1), u ^ (-s-1)) -
        (s+1) * (∫ u : ℝ in ((n+1 : ℕ) : ℝ)..(((n+1 : ℕ) : ℝ)+1), weight u * u ^ (-s-2))) := by
      funext n
      exact term_split (n+1) (Nat.succ_pos n) s
    rw [he]
    exact H
  have hi' : (∫ u : ℝ in Ioi 1, u ^ (-s-1)) = 1 / s := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -s-1 < -1) zero_lt_one, Real.one_rpow]
    field_simp [show s ≠ 0 by linarith] <;> ring
  have hm : moment 0 (s : ℂ) =
      ((∫ u : ℝ in Ioi 1, weight u * u ^ (-s-2)) : ℝ) := by
    unfold moment
    rw [← integral_complex_ofReal (μ := volume.restrict (Ioi (1 : ℝ)))
      (f := fun u : ℝ => weight u * u ^ (-s-2))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    unfold integrand
    dsimp only
    rw [pow_zero, mul_one, Complex.ofReal_mul, Real.rpow_def_of_pos (zero_lt_one.trans hu),
      Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  rw [hz', hsum, hi', hm]
  push_cast
  have hne : (s : ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by linarith)
  field_simp
  <;> ring

noncomputable def regularFormula (s : ℂ) := 1/2 + s*(s+1)*moment 0 s

lemma formulaOpen : IsOpen {s : ℂ | -1 < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

lemma formula_connected : IsPreconnected {s : ℂ | -1 < s.re} :=
  (convex_halfSpace_gt (IsLinearMap.mk Complex.add_re Complex.smul_re) (-1)).isPreconnected

-- The Dirichlet series identifies the formula on the real axis above one. Holomorphic
-- uniqueness extends it across the removable singularity and to the whole half-plane.
lemma regular_eq : EqOn riemannZeta₀ regularFormula {s : ℂ | -1 < s.re} := by
  have hf : AnalyticOnNhd ℂ riemannZeta₀ {s : ℂ | -1 < s.re} :=
    differentiable_riemannZeta₀.differentiableOn.analyticOnNhd formulaOpen
  have hg : DifferentiableOn ℂ regularFormula {s : ℂ | -1 < s.re} := by
    intro s hs
    exact (((differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul
      (hasDerivAt_moment 0 hs).differentiableAt).const_add _).differentiableWithinAt
  have h2 : (2 : ℂ) ∈ {s : ℂ | -1 < s.re} := by norm_num
  apply hf.eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd formulaOpen) formula_connected h2
  have ht : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_ofReal.continuousAt (x := (2 : ℝ))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : x ≠ 2 := hx
      change (x : ℂ) ≠ 2
      exact_mod_cast hx'
  apply ht.frequently
  apply Filter.Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2))] with x hx
  exact real_zeta_formula hx
lemma hasDerivAt_quad (s : ℂ) : HasDerivAt (fun z : ℂ => z*(z+1)) (2*s+1) s := by
  apply ((hasDerivAt_id s).mul ((hasDerivAt_id s).add_const 1)).congr_deriv
  simp only [id_eq]
  ring

noncomputable def regularFirst (s : ℂ) :=
  (2*s+1)*moment 0 s + s*(s+1)*moment 1 s

lemma deriv_regular (s : ℂ) (hs : -1 < s.re) :
    deriv riemannZeta₀ s = regularFirst s := by
  have he : riemannZeta₀ =ᶠ[𝓝 s] regularFormula :=
    (show ∀ᶠ z : ℂ in 𝓝 s, -1 < z.re from formulaOpen.mem_nhds hs).mono fun _ hz => regular_eq hz
  rw [he.deriv_eq]
  have hd := ((hasDerivAt_quad s).mul (hasDerivAt_moment 0 hs)).const_add (1/2)
  have hh : HasDerivAt regularFormula (regularFirst s) s := by
    exact hd
  exact hh.deriv

lemma deriv2_regular (s : ℂ) (hs : -1 < s.re) :
    deriv (deriv riemannZeta₀) s =
      2 * moment 0 s + 2*(2*s+1)*moment 1 s + s*(s+1)*moment 2 s := by
  have he : deriv riemannZeta₀ =ᶠ[𝓝 s] regularFirst :=
    (show ∀ᶠ z : ℂ in 𝓝 s, -1 < z.re from formulaOpen.mem_nhds hs).mono fun z hz => deriv_regular z hz
  rw [he.deriv_eq]
  have hl := (((hasDerivAt_id s).const_mul 2).add_const 1).mul (hasDerivAt_moment 0 hs)
  have hr := (hasDerivAt_quad s).mul (hasDerivAt_moment 1 hs)
  have hd : HasDerivAt regularFirst _ s := hl.add hr
  rw [hd.deriv]
  simp only [id_eq, mul_one, zero_add]
  ring

lemma first_bound (t : ℝ) (ht : 3 / 2 ≤ t) :
    (2 * t - 1) / (8 * t) + (t ^ 2 - t) / (8 * t ^ 2) < 1 / 2 := by
  have hp : 0 < t := by linarith
  have he : (2 * t - 1) / (8 * t) + (t ^ 2 - t) / (8 * t ^ 2) =
      3 / 8 - 1 / (4 * t) := by
    field_simp
    <;> ring
  rw [he]
  have : 0 < 1 / (4 * t) := by positivity
  linarith

lemma second_bound (t : ℝ) (ht : 3 / 2 ≤ t) :
    2 / (8 * t) + 2 * (2 * t - 1) / (8 * t ^ 2) +
      2 * (t ^ 2 - t) / (8 * t ^ 3) ≤ 4 / 9 := by
  have hp : 0 < t := by linarith
  have he : 4 / 9 - (2 / (8 * t) + 2 * (2 * t - 1) / (8 * t ^ 2) +
      2 * (t ^ 2 - t) / (8 * t ^ 3)) =
      (2 * t - 3) * (4 * t - 3) / (18 * t ^ 2) := by
    field_simp
    <;> ring
  apply sub_nonneg.mp
  rw [he]
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

lemma key (x : ℝ) (h1 : 1 / 2 ≤ x) (_h2 : x ≤ 3 / 2) :
    ‖deriv riemannZeta₀ (x : ℂ)‖ < 1 / 2 ∧ ‖deriv (deriv riemannZeta₀) (x : ℂ)‖ < 1 / 2 := by
  let t := x+1
  have ht : 3 / 2 ≤ t := by dsimp [t]; linarith
  have htpos : 0 < t := by linarith
  have hx : 0 ≤ x := by linarith
  have hs : -1 < (x : ℂ).re := by simp; linarith
  have h0 := norm_moment 0 hs
  have h1' := norm_moment 1 hs
  have h2' := norm_moment 2 hs
  simp only [Complex.ofReal_re, Nat.zero_add, pow_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, mul_one] at h0 h1'
  norm_num [Complex.ofReal_re, Nat.factorial, ← show t = x+1 from rfl] at h2'
  have hn1 : ‖2*(x : ℂ)+1‖ = 2*t-1 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp [t]
    ring
  have hn2 : ‖(x : ℂ)*((x : ℂ)+1)‖ = t^2-t := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp [t]
    ring
  have hb0 : ‖moment 0 (x : ℂ)‖ ≤ 1/(8*t) := by
    convert h0 using 1
    change 1/(8*t) = (1/8)*(1/t)
    field_simp
  have hb1 : ‖moment 1 (x : ℂ)‖ ≤ 1/(8*t^2) := by
    convert h1' using 1
    change 1/(8*t^2) = (1/8)*(1/t)^2
    field_simp
  have hb2 : ‖moment 2 (x : ℂ)‖ ≤ 2/(8*t^3) := by
    convert h2' using 1
    ring
  have hq : 0 ≤ t^2-t := by nlinarith
  have hp : 0 ≤ 2*t-1 := by linarith
  constructor
  · rw [deriv_regular _ hs, regularFirst]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, hn1, hn2]
    calc
      _ ≤ (2*t-1)*(1/(8*t)) + (t^2-t)*(1/(8*t^2)) := by gcongr
      _ < _ := by convert first_bound t ht using 1 <;> ring
  · rw [deriv2_regular _ hs]
    refine (norm_add_le _ _).trans_lt ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans_lt ?_
    simp only [norm_mul, hn1, hn2]
    norm_num
    calc
      _ ≤ 2*(1/(8*t)) + 2*(2*t-1)*(1/(8*t^2)) + (t^2-t)*(2/(8*t^3)) := by gcongr
      _ ≤ 4/9 := by convert second_bound t ht using 1 <;> ring
      _ < _ := by norm_num
lemma ev_ne {z : ℂ} (hz : z ≠ 1) : ∀ᶠ s in 𝓝 z, s ≠ 1 :=
  isOpen_ne.mem_nhds hz

lemma d1 {z : ℂ} (hz : z ≠ 1) :
    deriv riemannZeta z = -((z - 1) ^ 2)⁻¹ + deriv riemannZeta₀ z := by
  have he : riemannZeta =ᶠ[𝓝 z] fun s => (s - 1)⁻¹ + riemannZeta₀ s := by
    filter_upwards [ev_ne hz] with s hs
    exact riemannZeta_eq_inv_sub_add hs
  rw [he.deriv_eq]
  have hz' : z - 1 ≠ 0 := sub_ne_zero.2 hz
  have ha : HasDerivAt (fun s : ℂ => (s - 1)⁻¹) (-((z - 1) ^ 2)⁻¹) z := by
    have h0 : HasDerivAt (fun s : ℂ => s - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have h1 : HasDerivAt (fun s : ℂ => (s - 1)⁻¹) (-1 / (z - 1) ^ 2) z := h0.inv hz'
    exact h1.congr_deriv (by field_simp)
  exact (ha.add (differentiable_riemannZeta₀ z).hasDerivAt).deriv

lemma d2 {z : ℂ} (hz : z ≠ 1) :
    deriv (deriv riemannZeta) z = 2 * ((z - 1) ^ 3)⁻¹ + deriv (deriv riemannZeta₀) z := by
  have he : deriv riemannZeta =ᶠ[𝓝 z] fun s => -((s - 1) ^ 2)⁻¹ + deriv riemannZeta₀ s := by
    filter_upwards [ev_ne hz] with s hs
    exact d1 hs
  rw [he.deriv_eq]
  have hz' : z - 1 ≠ 0 := sub_ne_zero.2 hz
  have ha : HasDerivAt (fun s : ℂ => -((s - 1) ^ 2)⁻¹) (2 * ((z - 1) ^ 3)⁻¹) z := by
    have h0 : HasDerivAt (fun s : ℂ => s - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have h1 : HasDerivAt (fun s : ℂ => (s - 1) ^ 2) (2 * (z - 1)) z := by
      have := h0.pow 2
      exact this.congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℂ => ((s - 1) ^ 2)⁻¹) (-(2 * (z - 1)) / ((z - 1) ^ 2) ^ 2) z :=
      h1.inv (pow_ne_zero 2 hz')
    have h3 : HasDerivAt (fun s : ℂ => -((s - 1) ^ 2)⁻¹) (-(-(2 * (z - 1)) / ((z - 1) ^ 2) ^ 2)) z :=
      h2.neg
    exact h3.congr_deriv (by field_simp)
  have hd : DifferentiableAt ℂ (deriv riemannZeta₀) z :=
    (differentiable_riemannZeta₀.differentiableOn.deriv isOpen_univ).differentiableAt
      (Filter.univ_mem)
  exact (ha.add hd.hasDerivAt).deriv

lemma round_of (y : ℝ) (n : ℤ) (h : |y - n| < 1 / 2) : round y = n := by
  rw [abs_lt] at h
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith [h.1, h.2]

lemma abs_re_lt {w : ℂ} (h : ‖w‖ < 1 / 2) : |w.re| < 1 / 2 :=
  lt_of_le_of_lt (Complex.abs_re_le_norm w) h

end OMA.P_mo_404933

open Complex OMA.S_mo_404933 OMA.P_mo_404933 in
theorem OMA.solution : type_of% @OMA.S_mo_404933.main := by
  have hB : ∀ B : ℕ, 2 ≤ B → (0 : ℝ) < 1 / (B : ℝ) ∧ 1 / (B : ℝ) ≤ 1 / 2 := by
    intro B hB
    have : (2 : ℝ) ≤ B := by exact_mod_cast hB
    constructor
    · positivity
    · exact one_div_le_one_div_of_le (by norm_num) this
  -- first derivative at 1 - 1/B and 1 + 1/B
  have r1 : ∀ B : ℕ, 2 ≤ B → ∀ e : ℝ, (e = 1 ∨ e = -1) →
      round (zetaDeriv 1 (1 + e / (B : ℝ))) = -((B : ℤ) ^ 2) := by
    intro B h2 e he
    obtain ⟨hpos, hle⟩ := hB B h2
    have hB0 : (B : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ B := by exact_mod_cast h2
      positivity
    have hx1 : (1 : ℝ) / 2 ≤ 1 + e / B ∧ 1 + e / (B : ℝ) ≤ 3 / 2 := by
      rcases he with rfl | rfl
      · constructor <;> linarith
      · rw [neg_div]; constructor <;> linarith
    have hzne : ((1 + e / (B : ℝ) : ℝ) : ℂ) ≠ 1 := by
      intro h
      have h' : (1 + e / (B : ℝ) : ℝ) = 1 := by exact_mod_cast h
      rcases he with rfl | rfl
      · linarith
      · rw [neg_div] at h'; linarith
    have hk := (key _ hx1.1 hx1.2).1
    unfold zetaDeriv
    rw [iteratedDeriv_one, d1 hzne]
    have hval : (-(((((1 + e / (B : ℝ) : ℝ) : ℂ)) - 1) ^ 2)⁻¹) = ((-(B : ℝ) ^ 2 : ℝ) : ℂ) := by
      have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB0
      rcases he with rfl | rfl
      · push_cast
        field_simp
        ring
      · push_cast
        field_simp
        ring
    rw [hval, Complex.add_re, Complex.ofReal_re]
    apply round_of
    push_cast
    have := abs_re_lt hk
    push_cast at this ⊢
    rw [abs_lt] at this ⊢
    constructor <;> linarith [this.1, this.2]
  have r2 : ∀ B : ℕ, 2 ≤ B →
      round (zetaDeriv 2 (1 + (-1) / (B : ℝ))) = -((B : ℤ) ^ 3 * 2) := by
    intro B h2
    obtain ⟨hpos, hle⟩ := hB B h2
    have hB0 : (B : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ B := by exact_mod_cast h2
      positivity
    have hx1 : (1 : ℝ) / 2 ≤ 1 + (-1) / B ∧ 1 + (-1) / (B : ℝ) ≤ 3 / 2 := by
      rw [neg_div]; constructor <;> linarith
    have hzne : ((1 + (-1) / (B : ℝ) : ℝ) : ℂ) ≠ 1 := by
      intro h
      have h' : (1 + (-1) / (B : ℝ) : ℝ) = 1 := by exact_mod_cast h
      rw [neg_div] at h'; linarith
    have hk := (key _ hx1.1 hx1.2).2
    unfold zetaDeriv
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, d2 hzne]
    have hval : (2 * (((((1 + (-1) / (B : ℝ) : ℝ) : ℂ)) - 1) ^ 3)⁻¹) =
        ((-((B : ℝ) ^ 3 * 2) : ℝ) : ℂ) := by
      push_cast
      have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB0
      field_simp
      ring
    rw [hval, Complex.add_re, Complex.ofReal_re]
    apply round_of
    push_cast
    have := abs_re_lt hk
    push_cast at this ⊢
    rw [abs_lt] at this ⊢
    constructor <;> linarith [this.1, this.2]
  have e1 : ∀ B : ℕ, (1 : ℝ) - 1 / (B : ℝ) = 1 + (-1) / (B : ℝ) := by intro B; ring
  refine ⟨?_, ?_⟩
  · intro B h2
    rw [e1, r1 B h2 (-1) (Or.inr rfl), r1 B h2 1 (Or.inl rfl)]
  · intro k hk B h2
    rcases hk with rfl | rfl
    · rw [e1, r1 B h2 (-1) (Or.inr rfl)]
      simp
    · rw [e1, r2 B h2]
      simp
