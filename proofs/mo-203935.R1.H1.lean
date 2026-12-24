import OMAReductions.R_mo_203935_R1

/-! A complete proof of the four-dimensional Fourier identity in MO 203935.
The calculation includes absolute integrability on the joint product, all
one-site complex moments and the normalization at every positive frequency.
Source: https://mathoverflow.net/questions/203935
Credit: @seionwon
-/

/-!
# The one-sided polynomial Laplace integral

Integration by parts on a half-line, including complex parameters.
-/

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open scoped Topology FourierTransform Real

noncomputable def lapFun (a : ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ)^k * Complex.exp (-a * (x : ℂ))

theorem lap_integrable (a : ℂ) (ha : 0 < a.re) (k : ℕ) :
    IntegrableOn (lapFun a k) (Ioi 0) := by
  have hpos : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) hpos zero_lt_one ha
  refine (integrable_norm_iff (by unfold lapFun; fun_prop)).mp ?_
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  change 0 < x at hx
  simp [lapFun, Real.rpow_natCast, Complex.norm_exp, Complex.mul_re, abs_of_pos hx]

theorem lap_tendsto (a : ℂ) (ha : 0 < a.re) (k : ℕ) :
    Tendsto (lapFun a k) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) a.re ha).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp [lapFun, Real.rpow_natCast, Complex.norm_exp, Complex.mul_re, abs_of_pos hx]

theorem lap_integral (a : ℂ) (ha : 0 < a.re) (k : ℕ) :
    ∫ x : ℝ in Ioi 0, lapFun a k x = (k.factorial : ℂ) / a^(k+1) := by
  have hne : a ≠ 0 := by intro e; simp [e] at ha
  induction k with
  | zero =>
    simpa [lapFun] using (integral_exp_mul_complex_Ioi (a := -a) (by simpa) 0)
  | succ k ih =>
    have der : ∀ x : ℝ, HasDerivAt (lapFun a (k+1))
        (((k+1 : ℕ) : ℂ) * lapFun a k x - a * lapFun a (k+1) x) x := by
      intro x
      have h₁ := ((hasDerivAt_id (x : ℂ)).pow (k+1))
      have h₂ := ((hasDerivAt_id (x : ℂ)).const_mul (-a)).cexp
      convert ((h₁.mul h₂).comp_ofReal) using 1
      · funext y; simp [lapFun]
      · simp [lapFun, Nat.cast_add]; ring
    have v := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := lapFun a (k+1)) (fun x _ => der x)
      (((lap_integrable a ha k).const_mul ((k+1 : ℕ) : ℂ)).sub
        ((lap_integrable a ha (k+1)).const_mul a)) (lap_tendsto a ha (k+1))
    rw [integral_sub ((lap_integrable a ha k).const_mul _) ((lap_integrable a ha (k+1)).const_mul _),
      integral_const_mul, integral_const_mul, ih] at v
    have hz : lapFun a (k+1) 0 = 0 := by simp [lapFun]
    rw [hz, sub_self] at v
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ a (k+1)]
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hne) hne)).mpr
    have hv := sub_eq_zero.mp v
    field_simp [hne] at hv
    linear_combination -hv

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open scoped Topology FourierTransform Real

noncomputable def vertical (c x : ℝ) : ℂ := (c : ℂ) + (x : ℂ)*I

@[simp] theorem vertical_re (c x : ℝ) : (vertical c x).re = c := by simp [vertical]
@[simp] theorem vertical_im (c x : ℝ) : (vertical c x).im = x := by simp [vertical]

theorem vertical_ne {c : ℝ} (hc : 0<c) (x : ℝ) : vertical c x ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hc.ne' this

theorem vertical_sq (c x : ℝ) : ‖vertical c x‖^2 = x^2+c^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, vertical_re, vertical_im]; ring

theorem integrable_inverse_line {c : ℝ} (hc : 0<c) (k : ℕ) :
    Integrable (fun x : ℝ => (vertical c x)⁻¹ ^ (k+2)) := by
  have hcauchy := (ProbabilityTheory.integrable_cauchyPDFReal 0 (γ := ⟨c,hc.le⟩)).const_mul
    (Real.pi / c)
  have hbase : Integrable (fun x : ℝ => (x^2+c^2)⁻¹) := by
    refine hcauchy.congr (Filter.Eventually.of_forall fun x => ?_)
    change Real.pi / c * (Real.pi⁻¹ * c * ((x-0)^2+c^2)⁻¹) = (x^2+c^2)⁻¹
    rw [sub_zero, ← mul_assoc, show Real.pi/c*(Real.pi⁻¹*c)=1 by field_simp [Real.pi_ne_zero,hc.ne'], one_mul]
  refine (hbase.const_mul (c⁻¹^k)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · apply Continuous.aestronglyMeasurable
    exact ((show Continuous (vertical c) by unfold vertical; fun_prop).inv₀ (vertical_ne hc)).pow _
  · have hl : c ≤ ‖vertical c x‖ := by simpa using Complex.re_le_norm (vertical c x)
    have hi := (inv_le_inv₀ (hc.trans_le hl) hc).mpr hl
    change ‖(vertical c x)⁻¹ ^ (k+2)‖ ≤ c⁻¹^k*(x^2+c^2)⁻¹
    rw [norm_pow,norm_inv,pow_add,← vertical_sq, ← inv_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi k) (by positivity)

noncomputable def halfWave (c : ℝ) (k : ℕ) : ℝ → ℂ :=
  (Ioi 0).indicator (lapFun ((2*Real.pi*c : ℝ) : ℂ) k)

theorem halfWave_integrable {c : ℝ} (hc : 0<c) (k : ℕ) : Integrable (halfWave c k) := by
  apply (integrable_indicator_iff measurableSet_Ioi).2
  exact lap_integrable _ (by simpa using (show 0<2*Real.pi*c by positivity)) _

theorem halfWave_continuousAt {c t : ℝ} (ht : 0<t) (k : ℕ) : ContinuousAt (halfWave c k) t := by
  apply (show ContinuousAt (lapFun ((2*Real.pi*c : ℝ) : ℂ) k) t by unfold lapFun; fun_prop).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with x hx
  simp [halfWave, hx]

theorem halfWave_transform {c : ℝ} (hc : 0<c) (k : ℕ) (x : ℝ) :
    𝓕 (halfWave c k) x =
      (k.factorial : ℂ) / (((2*Real.pi : ℝ) : ℂ) * vertical c x)^(k+1) := by
  have ha : 0 < (((2*Real.pi : ℝ) : ℂ) * vertical c x).re := by
    simp [Complex.mul_re]; positivity
  rw [Real.fourier_real_eq_integral_exp_smul, ← lap_integral _ ha k, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t ∈ Ioi (0 : ℝ)
  · simp only [halfWave, Set.indicator_of_mem h, smul_eq_mul, lapFun]
    rw [mul_left_comm, ← Complex.exp_add]
    push_cast
    congr 2
    unfold vertical
    ring
  · simp [halfWave, h]

theorem halfWave_transform_integrable {c : ℝ} (hc : 0<c) (k : ℕ) :
    Integrable (𝓕 (halfWave c (k+1))) := by
  refine ((integrable_inverse_line hc k).const_mul
    ((((k+1).factorial : ℕ) : ℂ) / ((2*Real.pi : ℝ) : ℂ)^(k+2))).congr ?_
  filter_upwards with x
  rw [halfWave_transform hc, mul_pow, inv_pow]
  ring

/-- Fourier inversion computes the complex contour moment at every positive frequency. -/
theorem vertical_moment {c ε : ℝ} (hc : 0<c) (hε : 0<ε) (k : ℕ) :
    (∫ x : ℝ, Complex.exp (I * (ε : ℂ) * (x : ℂ)) * (vertical c x)⁻¹ ^ (k+2)) =
    ((2*Real.pi : ℝ) : ℂ) * (ε : ℂ)^(k+1) * Complex.exp (-(c : ℂ)*(ε : ℂ)) /
      ((k+1).factorial : ℂ) := by
  let q : ℝ := 2*Real.pi
  have hq : 0<q := by dsimp [q]; positivity
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hk : ((k+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k+1)
  have ht : 0<ε/q := div_pos hε hq
  have h := (halfWave_integrable hc (k+1)).fourierInv_fourier_eq
    (halfWave_transform_integrable hc k) (halfWave_continuousAt ht _)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
  let A : ℂ := ((k+1).factorial : ℂ)/(q : ℂ)^(k+2)
  have eqint : (fun x : ℝ =>
      Complex.exp (((-2 * Real.pi * x * -(ε/q) : ℝ) : ℂ) * I) • 𝓕 (halfWave c (k+1)) x) =
      fun x : ℝ => A * (Complex.exp (I * (ε : ℂ) * (x : ℂ)) * (vertical c x)⁻¹ ^ (k+2)) := by
    funext x
    have he : -2 * Real.pi * x * -(ε/q) = ε*x := by
      dsimp [q]; field_simp [Real.pi_ne_zero]
    simp only [he, Complex.ofReal_mul, smul_eq_mul, halfWave_transform hc, mul_pow, inv_pow]
    dsimp only [A,q]
    push_cast
    ring
  rw [eqint, integral_const_mul] at h
  have ht' : ε/q ∈ Ioi (0 : ℝ) := ht
  simp only [halfWave, Set.indicator_of_mem ht',lapFun] at h
  have ee : -((2*Real.pi*c : ℝ) : ℂ) * ((ε/q : ℝ) : ℂ) = -(c : ℂ)*(ε : ℂ) := by
    change -((q*c : ℝ) : ℂ) * _ = _
    push_cast
    field_simp [hq']
  rw [ee, Complex.ofReal_div] at h
  change _ = (q : ℂ) * _ * _ / _
  have hA : A ≠ 0 := div_ne_zero hk (pow_ne_zero _ hq')
  rw [mul_comm A] at h
  rw [(eq_div_iff hA).mpr h]
  dsimp only [A]
  rw [div_pow, div_div_eq_mul_div, pow_succ (q : ℂ) (k+1)]
  field_simp [hq',hk]

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open OMA.S_mo_203935
open scoped Topology Real

theorem point_vertical (c x : ℝ) : point c x = -I * vertical c x := by
  unfold point vertical
  linear_combination (x : ℂ) * Complex.I_mul_I

theorem point_inv (c x : ℝ) : (point c x)⁻¹ = I * (vertical c x)⁻¹ := by
  rw [point_vertical,mul_inv_rev]; simp [mul_comm]

theorem weight_vertical (c ε x : ℝ) :
    weight ε c x = -Complex.exp ((ε : ℂ)*(c : ℂ)) *
      (Complex.exp (I*(ε : ℂ)*(x : ℂ)) * (vertical c x)⁻¹^2) := by
  have he : I*(ε : ℂ)*point c x = (ε : ℂ)*(c : ℂ)+I*(ε : ℂ)*(x : ℂ) := by
    unfold point
    linear_combination -((ε : ℂ)*(c : ℂ))*Complex.I_mul_I
  rw [weight,point_inv,he,Complex.exp_add,mul_pow,Complex.I_sq]; ring

/-- Every unnormalized moment of a single summand, including its mass. -/
theorem one_site_moment {c ε : ℝ} (hc : 0<c) (he : 0<ε) (k : ℕ) :
    (∫ x : ℝ, weight ε c x * ((-I)*(ε : ℂ)*(point c x)⁻¹)^k) =
      -((2*Real.pi : ℝ) : ℂ) * (ε : ℂ)^(2*k+1) / ((k+1).factorial : ℂ) := by
  have e : (fun x : ℝ => weight ε c x * ((-I)*(ε : ℂ)*(point c x)⁻¹)^k) =
      fun x : ℝ => (-Complex.exp ((ε : ℂ)*(c : ℂ))*(ε : ℂ)^k) *
          (Complex.exp (I*(ε : ℂ)*(x : ℂ))*(vertical c x)⁻¹^(k+2)) := by
    funext x
    rw [weight_vertical,point_inv]
    have ei : -I*(ε : ℂ)*(I*(vertical c x)⁻¹) = (ε : ℂ)*(vertical c x)⁻¹ := by
      linear_combination -((ε : ℂ)*(vertical c x)⁻¹)*Complex.I_mul_I
    rw [ei, mul_pow, pow_add]
    ring
  rw [e,integral_const_mul,vertical_moment hc he]
  have ec : Complex.exp (-(c : ℂ)*(ε : ℂ)) = (Complex.exp ((ε : ℂ)*(c : ℂ)))⁻¹ := by
    rw [neg_mul,mul_comm (c : ℂ),Complex.exp_neg]
  rw [ec,show 2*k+1=k+(k+1) by omega,pow_add]
  field_simp [Complex.exp_ne_zero] <;> ring

theorem mass_eq {c ε : ℝ} (hc : 0<c) (he : 0<ε) :
    mass ε c = -2 * (Real.pi : ℂ) * (ε : ℂ) := by
  simpa [mass] using one_site_moment hc he 0

theorem mean_eq {T c : ℝ} (hT : 0<T) (hc : 0<c) {N : ℕ} (hN : 0<N) :
    meanTime N T c = (T : ℂ)^2/(2*(N : ℂ)) := by
  let ε := T/(N : ℝ)
  have hn : (0 : ℝ)<N := by exact_mod_cast hN
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : 0<ε := div_pos hT hn
  have ep : (ε : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have m := one_site_moment hc he 1
  have eqfun : (fun x : ℝ => weight ε c x * ((-I)*(ε : ℂ)*(point c x)⁻¹)^1) =
      fun x : ℝ => ((-I)*(ε : ℂ))*(weight ε c x*(point c x)⁻¹) := by
    funext x; ring
  rw [eqfun,integral_const_mul] at m
  change (-I)*(ε : ℂ)*(N : ℂ)*(_ / mass ε c) = _
  rw [mass_eq hc he]
  have h : (ε : ℂ)=(T : ℂ)/(N : ℂ) := by simp [ε]
  norm_num at m
  field_simp [hp,ep,hn'] at m ⊢
  have heq : (ε : ℂ)*(N : ℂ) = (T : ℂ) := by rw [h]; field_simp [hn']
  rw [← heq]
  linear_combination -(N : ℂ)^2*m

end OMA.Polyakov

/-! Absolute convergence for the test integral in dimension at least five. -/
namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open OMA.S_mo_203935
open scoped BigOperators Topology Real

noncomputable def lineQ (c x : ℝ) := (x^2+c^2)⁻¹

theorem lineQ_pos {c : ℝ} (hc : 0<c) (x : ℝ) : 0<lineQ c x := by
  unfold lineQ; positivity

theorem lineQ_integrable {c b : ℝ} (hc : 0<c) (hb : 1/2<b) :
    Integrable (fun x : ℝ => (lineQ c x)^b) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E:=ℝ) (μ:=volume) (r:=2*b)
    (by simpa using (show 1<2*b by linarith))
  have h₁ := (h.comp_mul_left' (inv_ne_zero hc.ne')).const_mul ((c^2)^(-b))
  refine h₁.congr (Eventually.of_forall fun x => ?_)
  have he : c^2 * (1+(c⁻¹*x)^2) = x^2+c^2 := by field_simp [hc.ne'] <;> ring
  have hi : -(2*b)/2 = -b := by ring
  dsimp only
  rw [hi,Real.norm_eq_abs,sq_abs, ← Real.mul_rpow (sq_nonneg c) (by positivity),he,
    lineQ,Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

theorem timeSum_re {N : ℕ} (c ε : ℝ) (x : Fin N → ℝ) :
    (timeSum ε c x).re = ε*c*∑ j, lineQ c (x j) := by
  have h : timeSum ε c x = (ε : ℂ) * ∑ j, (vertical c (x j))⁻¹ := by
    simp only [timeSum,point_inv,← Finset.mul_sum]
    linear_combination -((ε : ℂ)*∑ j, (vertical c (x j))⁻¹)*Complex.I_mul_I
  rw [h, Complex.re_ofReal_mul, Complex.re_sum, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.inv_re,← Complex.sq_norm,vertical_sq,lineQ,div_eq_mul_inv]

theorem weight_norm (c ε x : ℝ) :
    ‖weight ε c x‖ = Real.exp (ε*c)*lineQ c x := by
  rw [weight_vertical]
  simp [Complex.norm_exp, Complex.mul_re, inv_pow, vertical_sq, lineQ]

theorem phi_bound {s : ℂ} (hs : 0<s.re) (R : ℝ) :
    ‖phi R s‖ ≤ (s.re⁻¹)^2 := by
  have hi : 0≤(s⁻¹).re := by
    rw [Complex.inv_re]; exact div_nonneg hs.le (Complex.normSq_nonneg _)
  have hneg : (-((R : ℂ)^2)/s).re ≤ 0 := by
    rw [div_eq_mul_inv,← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hi
  have he := Real.exp_le_one_iff.mpr hneg
  have hn : s.re ≤ ‖s‖ := Complex.re_le_norm _
  rw [phi,norm_mul,norm_pow,norm_inv,Complex.norm_exp]
  apply (mul_le_of_le_one_right (by positivity) he).trans
  exact pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (hs.trans_le hn) hs).mpr hn) _

theorem product_bound {N : ℕ} (hN : 5≤N) (u : Fin N → ℝ) (hu : ∀j,0<u j) :
    (∏ j, u j) ≤ (∏ j, (u j)^(1-2/(N : ℝ))) * (∑ j, u j)^2 := by
  have hn : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let b := 2/(N : ℝ)
  have hb : 0≤b := by dsimp [b]; positivity
  have hs : 0 < ∑ j, u j := Finset.sum_pos (fun j _ => hu j)
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have e (j) : u j = (u j)^(1-b) * (u j)^b := by
    rw [← Real.rpow_add (hu j), sub_add_cancel, Real.rpow_one]
  calc
    _ = (∏ j, (u j)^(1-b)) * ∏ j, (u j)^b := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun j _ => e j)
    _ ≤ (∏ j, (u j)^(1-b)) * ∏ _j : Fin N, (∑ i, u i)^b := by
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu j).le _)
      apply Finset.prod_le_prod (fun j _ => Real.rpow_nonneg (hu j).le _)
      intro j _
      apply Real.rpow_le_rpow (hu j).le _ hb
      exact Finset.single_le_sum (fun i _ => (hu i).le) (Finset.mem_univ j)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast ((∑ i, u i)^b),
        ← Real.rpow_mul hs.le, show b*(N : ℝ)=2 by dsimp [b]; field_simp [hn.ne']]
      norm_num [b]

theorem time_pos {N : ℕ} (hN : 0<N) {ε c : ℝ} (he : 0<ε) (hc : 0<c) (x : Fin N → ℝ) :
    0 < (timeSum ε c x).re := by
  rw [timeSum_re]
  apply mul_pos (mul_pos he hc) (Finset.sum_pos (fun i _ => lineQ_pos hc (x i)) _)
  exact ⟨⟨0,hN⟩,Finset.mem_univ _⟩

/-- This stronger bound also justifies Fubini with four additional Fourier variables. -/
theorem kernel_majorant {ε c : ℝ} (he : 0<ε) (hc : 0<c) {N : ℕ} (hN : 5≤N) :
    Integrable (fun x : Fin N → ℝ => (∏ j, ‖weight ε c (x j)‖) * ((timeSum ε c x).re⁻¹)^2) := by
  let b := 1-2/(N : ℝ)
  have hn : (5 : ℝ)≤N := by exact_mod_cast hN
  have hn' : (0 : ℝ)<N := by linarith
  have hb : 1/2 < b := by
    dsimp [b]; rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hn']; linarith
  have hprod : Integrable (fun x : Fin N → ℝ => ∏ j, (lineQ c (x j))^b) :=
    Integrable.fin_nat_prod (μ := fun _ => (volume : Measure ℝ)) (fun _ => lineQ_integrable hc hb)
  refine (hprod.const_mul ((Real.exp (ε*c))^N*(ε*c)⁻¹^2)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    simp only [timeSum,weight,point]
    fun_prop
  · filter_upwards with x
    let s := ∑ j, lineQ c (x j)
    have hs : 0<s := Finset.sum_pos (fun j _ => lineQ_pos hc (x j)) ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
    have h2 := product_bound hN (fun j => lineQ c (x j)) (fun j => lineQ_pos hc (x j))
    change (∏ j, lineQ c (x j)) ≤ (∏ j, (lineQ c (x j))^b)*s^2 at h2
    change ‖(∏ j, ‖weight ε c (x j)‖) * ((timeSum ε c x).re⁻¹)^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) (sq_nonneg _)),timeSum_re]
    simp only [weight_norm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hs' : s^2 * ((ε*c*s)⁻¹)^2 = (ε*c)⁻¹^2 := by field_simp [hs.ne',he.ne',hc.ne']
    calc
      _ = Real.exp (ε*c)^N * ((∏ j, lineQ c (x j)) * ((ε*c*s)⁻¹)^2) := by dsimp [s]; ring
      _ ≤ Real.exp (ε*c)^N * (((∏ j, (lineQ c (x j))^b)*s^2) * ((ε*c*s)⁻¹)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) (by positivity)
      _ = _ := by rw [mul_assoc (∏ j, (lineQ c (x j))^b),hs']; ring

theorem absolute_integral {T c : ℝ} (hT : 0<T) (hc : 0<c) {N : ℕ} (hN : 5≤N) (R : ℝ) :
    Integrable (integrand N T c R) := by
  let ε := T/(N : ℝ)
  have hn : 0<N := by omega
  have he : 0<ε := div_pos hT (by exact_mod_cast hn)
  refine (kernel_majorant he hc hN).mono' ?_ (Eventually.of_forall fun x => ?_)
  · apply Measurable.aestronglyMeasurable
    change Measurable (fun x : Fin N → ℝ => integrand N T c R x)
    simp only [integrand,phi,timeSum,weight,point]
    fun_prop
  · change ‖(∏ j, weight ε c (x j))*phi R (timeSum ε c x)‖ ≤ _
    rw [norm_mul, norm_prod]
    apply mul_le_mul_of_nonneg_left (phi_bound (time_pos hn he hc x) R)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open OMA.S_mo_203935
open scoped BigOperators Topology Real

noncomputable def summand (ε c x : ℝ) : ℂ := (-I)*(ε : ℂ)*(point c x)⁻¹

noncomputable def diskSeries (v : ℂ) : ℂ :=
  ∑' k : ℕ, v^k / ((k.factorial : ℂ)*((k+1).factorial : ℂ))

theorem summand_bound {ε c : ℝ} (hc : 0<c) (he : 0<ε) (x : ℝ) :
    ‖summand ε c x‖ ≤ ε/c := by
  have hl : c≤‖vertical c x‖ := by simpa using Complex.re_le_norm (vertical c x)
  have hi := (inv_le_inv₀ (hc.trans_le hl) hc).mpr hl
  simp only [summand,point_inv,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hi he.le

/-- Laplace multiplier of the normalized one-site complex weight, at every complex argument. -/
theorem integrated_multiplier {ε c : ℝ} (hc : 0<c) (he : 0<ε) (z : ℂ) :
    (∫ x : ℝ, weight ε c x * Complex.exp (z*summand ε c x)) =
      mass ε c * diskSeries (z*(ε : ℂ)^2) := by
  let F (k : ℕ) (x : ℝ) := weight ε c x * ((z*summand ε c x)^k/(k.factorial : ℂ))
  let B := ‖z‖*(ε/c)
  let G (k : ℕ) (x : ℝ) := ‖weight ε c x‖ * (B^k/(k.factorial : ℝ))
  have hb (x : ℝ) : ‖z*summand ε c x‖ ≤ B := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (summand_bound hc he x) (norm_nonneg _)
  have hw : Integrable (weight ε c) := by
    apply Integrable.of_integral_ne_zero
    change mass ε c ≠ 0
    rw [mass_eq hc he]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      (by exact_mod_cast he.ne')
  have hB := NormedSpace.expSeries_div_hasSum_exp B
  have hp : HasSum (fun k => ∫ x : ℝ, F k x)
      (∫ x : ℝ, weight ε c x * Complex.exp (z*summand ε c x)) := by
    apply hasSum_integral_of_dominated_convergence G
    · intro k; dsimp [F,summand,weight,point]; fun_prop
    · intro k; filter_upwards with x
      change ‖weight ε c x * ((z*summand ε c x)^k/(k.factorial : ℂ))‖ ≤ _
      rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb x) k) (by positivity))
        (norm_nonneg _)
    · filter_upwards with x; exact (hB.mul_left ‖weight ε c x‖).summable
    · refine (hw.norm.mul_const (NormedSpace.exp B)).congr (Eventually.of_forall fun x => ?_)
      exact (hB.mul_left ‖weight ε c x‖).tsum_eq.symm
    · filter_upwards with x
      simpa only [F,Complex.exp_eq_exp_ℂ] using
        (NormedSpace.expSeries_div_hasSum_exp (z*summand ε c x)).mul_left (weight ε c x)
  have ht (k : ℕ) : (∫ x : ℝ, F k x) = mass ε c *
      ((z*(ε : ℂ)^2)^k / ((k.factorial : ℂ)*((k+1).factorial : ℂ))) := by
    have eq : F k = fun x : ℝ => (z^k/(k.factorial : ℂ)) *
        (weight ε c x * ((-I)*(ε : ℂ)*(point c x)⁻¹)^k) := by
      funext x; simp only [F,summand,mul_pow]; ring
    rw [eq,integral_const_mul,one_site_moment hc he,mass_eq hc he]
    push_cast
    rw [pow_succ (ε : ℂ) (2*k),mul_pow z, pow_mul]
    ring
  rw [← hp.tsum_eq, diskSeries, ← tsum_mul_left]
  exact tsum_congr ht

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open OMA.S_mo_203935
open scoped BigOperators Topology Real

noncomputable def energy (t : Fin 4 → ℝ) : ℝ := ∑ i, (t i)^2
noncomputable def phase (R : ℝ) (t : Fin 4 → ℝ) : ℂ :=
  Complex.exp (I*(2*(R : ℂ))*(t 0 : ℂ))
noncomputable def heat (s : ℂ) (R : ℝ) (t : Fin 4 → ℝ) : ℂ :=
  Complex.exp (-s*(energy t : ℂ) + I*(2*(R : ℂ))*(t 0 : ℂ))

theorem heat_factor (s : ℂ) (R : ℝ) (t : Fin 4 → ℝ) :
    heat s R t = phase R t * Complex.exp (-s*(energy t : ℂ)) := by
  simp [heat,phase,Complex.exp_add,mul_comm]

private theorem heat_form (s : ℂ) (R : ℝ) :
    heat s R = fun t : Fin 4 → ℝ =>
      Complex.exp (-s*∑ i, (t i : ℂ)^2 +
        ∑ i : Fin 4, (if i=0 then I*(2*(R : ℂ)) else 0)*(t i : ℂ)) := by
  funext t
  simp [heat,energy,ite_mul]

theorem heat_integrable {s : ℂ} (hs : 0<s.re) (R : ℝ) : Integrable (heat s R) := by
  rw [heat_form]
  exact GaussianFourier.integrable_cexp_neg_mul_sum_add hs _

theorem heat_integral {s : ℂ} (hs : 0<s.re) (R : ℝ) :
    (∫ t : Fin 4 → ℝ, heat s R t) = (Real.pi : ℂ)^2*phi R s := by
  rw [heat_form, GaussianFourier.integral_cexp_neg_mul_sum_add hs]
  have hsq : (I*(2*(R : ℂ)))^2 = -4*(R : ℂ)^2 := by
    rw [mul_pow,Complex.I_sq]; ring
  simp only [Fintype.card_fin, Nat.cast_ofNat, ite_pow, zero_pow (by norm_num : 2 ≠ 0),
    Finset.sum_ite_eq', Finset.mem_univ, if_true,hsq]
  rw [show (4 : ℂ)/2=2 by norm_num,Complex.cpow_ofNat,div_pow]
  have hh : -4*(R : ℂ)^2/(4*s) = -((R : ℂ)^2)/s := by ring
  rw [hh,phi]; ring

theorem heat_norm (s : ℂ) (R : ℝ) (t : Fin 4 → ℝ) :
    ‖heat s R t‖=Real.exp (-s.re*energy t) := by
  simp [heat,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem heat_norm_integral {s : ℂ} (hs : 0<s.re) (R : ℝ) :
    (∫ t : Fin 4 → ℝ, ‖heat s R t‖) = Real.pi^2*(s.re⁻¹)^2 := by
  simp only [heat_norm]
  have eq : (fun t : Fin 4 → ℝ => Real.exp (-s.re*energy t)) =
      fun t => ∏ i, Real.exp (-s.re*(t i)^2) := by
    funext t; rw [energy, Finset.mul_sum, Real.exp_sum]
  rw [eq,integral_fintype_prod_volume_eq_pow (ι:=Fin 4) (fun u : ℝ => Real.exp (-s.re*u^2)),
    Fintype.card_fin, integral_gaussian, show (4:ℕ)=2*2 by decide, pow_mul,
    Real.sq_sqrt (div_nonneg Real.pi_pos.le hs.le)]
  ring

end OMA.Polyakov

namespace OMA.Polyakov
open MeasureTheory Filter Set Complex
open OMA.S_mo_203935
open scoped BigOperators Topology Real

noncomputable def joint {N : ℕ} (ε c R : ℝ) (x : Fin N → ℝ) (t : Fin 4 → ℝ) : ℂ :=
  (∏ j, weight ε c (x j)) * heat (timeSum ε c x) R t

theorem joint_integrable {ε c : ℝ} (he : 0<ε) (hc : 0<c) {N : ℕ} (hN : 5≤N) (R : ℝ) :
    Integrable (Function.uncurry (joint (N:=N) ε c R)) (volume.prod volume) := by
  apply (integrable_prod_iff ?_).mpr
  · refine ⟨Eventually.of_forall (fun x => ?_),?_⟩
    · change Integrable (fun t : Fin 4 → ℝ => (∏ j, weight ε c (x j)) * heat (timeSum ε c x) R t)
      exact (heat_integrable (time_pos (by omega : 0<N) he hc x) R).const_mul _
    · refine ((kernel_majorant he hc hN).const_mul (Real.pi^2)).congr
        (Eventually.of_forall fun x => ?_)
      change Real.pi^2*((∏ j, ‖weight ε c (x j)‖)*_) = ∫ t : Fin 4 → ℝ, ‖joint ε c R x t‖
      simp only [joint,norm_mul,norm_prod,integral_const_mul,
        heat_norm_integral (time_pos (by omega : 0<N) he hc x)]
      ring
  · apply Measurable.aestronglyMeasurable
    change Measurable (fun xt : (Fin N → ℝ) × (Fin 4 → ℝ) => joint ε c R xt.1 xt.2)
    simp only [joint,heat,timeSum,energy,weight,point]
    fun_prop

theorem joint_time_integral {ε c : ℝ} (he : 0<ε) (hc : 0<c) {N : ℕ} (hn : 0<N)
    (R : ℝ) (x : Fin N → ℝ) :
    (∫ t, joint ε c R x t) = (Real.pi : ℂ)^2*((∏ j, weight ε c (x j))*phi R (timeSum ε c x)) := by
  simp only [joint,integral_const_mul,heat_integral (time_pos hn he hc x)]
  ring

theorem joint_site_integral {ε c : ℝ} (he : 0<ε) (hc : 0<c) (N : ℕ) (R : ℝ) (t : Fin 4 → ℝ) :
    (∫ x : Fin N → ℝ, joint ε c R x t) =
      mass ε c ^ N * (phase R t * diskSeries (-(energy t : ℂ)*(ε : ℂ)^2)^N) := by
  let u : ℂ := energy t
  have elem (x : Fin N → ℝ) :
      -(timeSum ε c x)*u = ∑ j, (-u)*summand ε c (x j) := by
    simp only [timeSum,summand,← Finset.mul_sum]
    ring
  have eq : (fun x : Fin N → ℝ => joint ε c R x t) = fun x =>
      phase R t * ∏ j, (weight ε c (x j)*Complex.exp ((-u)*summand ε c (x j))) := by
    funext x
    rw [joint,heat_factor,show -(timeSum ε c x)*(energy t : ℂ) = _ from elem x,
      Complex.exp_sum,Finset.prod_mul_distrib]
    ring
  rw [eq, integral_const_mul, integral_fintype_prod_volume_eq_pow (ι:=Fin N)
    (fun v : ℝ => weight ε c v*Complex.exp ((-u)*summand ε c v)),Fintype.card_fin,
    integrated_multiplier hc he, mul_pow]
  dsimp [u]
  ring

theorem normalized_fourier {T c : ℝ} (hT : 0<T) (hc : 0<c) {N : ℕ} (hN : 5≤N) (R : ℝ) :
    normalized N T c R = ((Real.pi : ℂ)^2)⁻¹ *
      ∫ t : Fin 4 → ℝ, phase R t * diskSeries (-(energy t : ℂ)*((T/(N : ℝ) : ℝ) : ℂ)^2)^N := by
  let ε := T/(N : ℝ)
  have hn : 0<N := by omega
  have he : 0<ε := div_pos hT (by exact_mod_cast hn)
  have hm : mass ε c ≠ 0 := by
    rw [mass_eq hc he]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      (by exact_mod_cast he.ne')
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs := integral_integral_swap (joint_integrable he hc hN R)
  simp only [joint_time_integral he hc hn, joint_site_integral he hc,
    integral_const_mul] at hs
  change (∫ x : Fin N → ℝ, (∏ j, weight ε c (x j))*phi R (timeSum ε c x)) / mass ε c^N =
    ((Real.pi : ℂ)^2)⁻¹ * ∫ t : Fin 4 → ℝ, phase R t * diskSeries (-(energy t : ℂ)*(ε : ℂ)^2)^N
  apply (div_eq_iff (pow_ne_zero _ hm)).mpr
  calc
    _ = ((Real.pi : ℂ)^2)⁻¹ * ((Real.pi : ℂ)^2 *
      ∫ x : Fin N → ℝ, (∏ j, weight ε c (x j))*phi R (timeSum ε c x)) := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hp),one_mul]
    _ = _ := by rw [hs]; ring

/-- The Fourier profile in diffusive coordinates, divided by the Gaussian height at zero. -/
noncomputable def profile (N : ℕ) (a : ℝ) : ℂ :=
  (4*(Real.pi : ℂ)^2)⁻¹ *
    ∫ t : Fin 4 → ℝ, phase a t * diskSeries (-(energy t : ℂ)/(N : ℂ))^N

theorem normalized_profile {T c : ℝ} (hT : 0<T) (hc : 0<c) {N : ℕ} (hN : 5≤N) (R : ℝ) :
    normalized N T c R = (4*(N : ℂ)^2/(T : ℂ)^4) * profile N (Real.sqrt N*R/T) := by
  let d := Real.sqrt N/T
  let ε := T/(N : ℝ)
  let F := fun t : Fin 4 → ℝ => phase R t * diskSeries (-(energy t : ℂ)*(ε : ℂ)^2)^N
  have hn : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hd : 0<d := div_pos (Real.sqrt_pos.mpr hn) hT
  have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq : Real.sqrt (N : ℝ)^2 = N := Real.sq_sqrt hn.le
  have hd2 : d^2*ε^2 = (N : ℝ)⁻¹ := by
    dsimp [d,ε]; rw [div_pow,div_pow,hq]; field_simp [hT.ne',hn.ne']
  have hd4 : d^4 = (N : ℝ)^2/T^4 := by
    dsimp [d]; rw [div_pow, show (4:ℕ)=2*2 by decide, pow_mul,hq,pow_mul]
  have eng (t : Fin 4 → ℝ) : energy (d • t) = d^2*energy t := by
    simp [energy, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have es (t : Fin 4 → ℝ) : F (d • t) = phase (Real.sqrt N*R/T) t *
      diskSeries (-(energy t : ℂ)/(N : ℂ))^N := by
    have hphase : phase R (d • t) = phase (Real.sqrt N*R/T) t := by
      simp only [phase,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
      dsimp [d]; push_cast; congr 1; ring
    dsimp only [F]
    rw [hphase,eng,Complex.ofReal_mul]
    congr 3
    have hcast := congrArg (fun z : ℝ => (z : ℂ)) hd2
    push_cast at hcast
    rw [div_eq_mul_inv, ← hcast,Complex.ofReal_pow]
    ring
  have sub := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin 4 → ℝ)) F d (hR:=hd.le)
  simp only [Module.finrank_pi,Fintype.card_fin] at sub
  rw [normalized_fourier hT hc hN R]
  change ((Real.pi : ℂ)^2)⁻¹*(∫ t, F t) = _
  unfold profile
  simp_rw [← es]
  rw [sub]
  simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv]
  have h4 := congrArg (fun z : ℝ => (z : ℂ)) hd4
  push_cast at h4
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [h4]
  field_simp [ht,hn',hp] <;> ring

end OMA.Polyakov

open OMA.Polyakov OMA.S_mo_203935
open scoped BigOperators

theorem OMA.solution : OMA.R_mo_203935_R1.H1 := by
  intro T c hT hc
  refine ⟨?_,?_,?_⟩
  · intro N hN
    exact ⟨mass_eq hc (div_pos hT (by exact_mod_cast hN)),mean_eq hT hc hN⟩
  · intro N hN R; exact absolute_integral hT hc hN R
  · intro N hN R; exact normalized_profile hT hc hN R
