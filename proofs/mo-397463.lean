import OMAStatements.S_mo_397463

namespace Counter397463

open OMA.S_mo_397463 Complex MeasureTheory Set Filter
open scoped Topology FourierTransform

private noncomputable def power (k : ℕ) (z : ℂ) (s : ℝ) : ℂ := (s:ℂ)^k * exp (-z*s)

private lemma pnorm (k : ℕ) (z : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ‖power k z s‖ = s^k*Real.exp (-z.re*s) := by
  simp [power,norm_mul,norm_pow,Complex.norm_exp,abs_of_nonneg hs]

private lemma ipow (k : ℕ) (z : ℂ) (h : 0 < z.re) : IntegrableOn (power k z) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k:ℝ)) (p := 1) (by have := Nat.cast_nonneg (α := ℝ) k; linarith) zero_lt_one h
  simp only [Real.rpow_one,Real.rpow_natCast] at hi
  apply hi.mono' (by unfold power; fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  exact (pnorm k z (le_of_lt hs)).le

private lemma moment (k : ℕ) (z : ℂ) (hz : 0 < z.re) :
    (∫ s : ℝ in Ioi 0, power k z s) = k.factorial / z^(k+1) := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  induction k with
  | zero =>
    simpa [power,div_eq_mul_inv] using integral_exp_mul_complex_Ioi (a := -z) (by simpa) 0
  | succ k ih =>
    let d := fun s : ℝ => ((k+1:ℕ):ℂ)*power k z s - z*power (k+1) z s
    have hd (s : ℝ) : HasDerivAt (power (k+1) z) (d s) s := by
      have hx := Complex.ofRealCLM.hasDerivAt (x := s)
      apply ((hx.pow (k+1)).mul ((hx.const_mul (-z)).cexp)).congr_deriv
      simp [power,d,Nat.cast_add]
      <;> ring
    have ht : Tendsto (power (k+1) z) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k+1:ℕ):ℝ) z.re hz).congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
      rw [pnorm _ _ hs,Real.rpow_natCast]
    have hi := ((ipow k z hz).const_mul ((k+1:ℕ):ℂ)).sub ((ipow (k+1) z hz).const_mul z)
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun s _ => hd s) hi ht
    change (∫ s : ℝ in Ioi 0, ((k+1:ℕ):ℂ)*power k z s - z*power (k+1) z s) = _ at h
    rw [integral_sub ((ipow k z hz).const_mul _) ((ipow (k+1) z hz).const_mul _),
      integral_const_mul,integral_const_mul,ih] at h
    rw [show power (k+1) z 0 = 0 by simp [power],sub_zero] at h
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ z (k+1)]
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hn) hn)).mpr
    field_simp [hn] at h
    push_cast
    push_cast at h
    linear_combination -h

private noncomputable def coef (a : ℝ) (k : ℕ) : ℝ :=
  a^(k+1)/((k.factorial:ℝ)*(k+1).factorial)

private noncomputable def kernel (a s : ℝ) : ℂ := a*series (a*s)

private lemma expansion (a s : ℝ) (z : ℂ) : kernel a s*exp (-z*s) =
    ∑' k : ℕ, (coef a k:ℂ)*power k z s := by
  unfold kernel series
  rw [← tsum_mul_left,← tsum_mul_right]
  apply tsum_congr
  intro k
  simp [coef,power,mul_pow,pow_succ,div_eq_mul_inv]
  <;> ring

private lemma term_integral (a : ℝ) (z : ℂ) (hz : 0 < z.re) (k : ℕ) :
    (∫ s : ℝ in Ioi 0, (coef a k:ℂ)*power k z s) =
      ((a:ℂ)/z)^(k+1)/(k+1).factorial := by
  rw [integral_const_mul,moment k z hz]
  simp only [coef,ofReal_div,ofReal_mul,ofReal_pow,ofReal_natCast,div_pow]
  field_simp [show z ≠ 0 by rintro rfl; simp at hz, Nat.factorial_ne_zero]
  <;> ring

private lemma term_norm (a : ℝ) (ha : 0 ≤ a) (z : ℂ) (hz : 0 < z.re) (k : ℕ) :
    (∫ s : ℝ in Ioi 0, ‖(coef a k:ℂ)*power k z s‖) =
      (a/z.re)^(k+1)/(k+1).factorial := by
  have hcoef : 0 ≤ coef a k := by unfold coef; positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((k+1:ℕ):ℝ)) (by positivity) hz
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Real.rpow_natCast,
    Real.Gamma_nat_eq_factorial] at h
  calc _ = ∫ s : ℝ in Ioi 0, coef a k*(s^k*Real.exp (-(z.re*s))) := by
             apply setIntegral_congr_fun measurableSet_Ioi; intro s hs
             dsimp only
             rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hcoef,pnorm k z (le_of_lt hs),neg_mul]
       _ = _ := by
             rw [integral_const_mul,h]
             rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,Real.rpow_natCast]
             unfold coef
             rw [div_pow,div_pow]
             field_simp [hz.ne',Nat.factorial_ne_zero]
             <;> ring

private lemma laplace (a : ℝ) (ha : 0 ≤ a) (z : ℂ) (hz : 0 < z.re) :
    (∫ s : ℝ in Ioi 0, kernel a s * exp (-z*s)) = exp (a/z)-1 := by
  simp_rw [expansion]
  have hi (k : ℕ) : IntegrableOn (fun s => (coef a k:ℂ)*power k z s) (Ioi 0) :=
    (ipow k z hz).const_mul _
  have hs : Summable (fun k : ℕ => ∫ s : ℝ in Ioi 0, ‖(coef a k:ℂ)*power k z s‖) := by
    simp_rw [term_norm a ha z hz]
    exact (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial _)
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  simp_rw [term_integral a z hz]
  have hex := NormedSpace.expSeries_div_hasSum_exp ((a:ℂ)/z)
  rw [Complex.exp_eq_exp_ℂ]
  have hh := hex.summable.tsum_eq_zero_add
  rw [hex.tsum_eq] at hh
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at hh
  linear_combination -hh

private noncomputable def F (a δ : ℝ) : ℝ → ℂ := (Ioi (0:ℝ)).indicator fun s =>
  kernel a s * exp (-(δ:ℂ)*s)

private lemma iF (a δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) : Integrable (F a δ) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
  apply Integrable.of_integral_ne_zero
  rw [laplace a ha.le _ (by simpa)]
  have h : 1 < Real.exp (a/δ) := Real.one_lt_exp_iff.mpr (div_pos ha hδ)
  rw [← ofReal_div,← ofReal_exp,sub_ne_zero]
  exact_mod_cast h.ne'

private noncomputable def freq (t : ℝ) : ℝ := 2*Real.pi*t

private lemma transformF (a δ t : ℝ) (ha : 0 < a) (hδ : 0 < δ) :
    𝓕 (F a δ) t = exp ((a:ℂ)/(δ+I*freq t))-1 := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold F
  simp only [smul_eq_mul]
  rw [show (fun s : ℝ => exp (↑(-2*Real.pi*s*t)*I) * (Ioi (0:ℝ)).indicator (fun u => kernel a u*exp (-(δ:ℂ)*u)) s) = _ from funext fun s => (indicator_mul_right _ (fun u : ℝ => exp (↑(-2*Real.pi*u*t)*I)) _).symm,integral_indicator measurableSet_Ioi]
  rw [← laplace a ha.le (δ+I*freq t) (by simpa)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp only
  rw [mul_left_comm,← Complex.exp_add]
  congr 2
  push_cast
  unfold freq
  push_cast
  ring

private noncomputable def G (D : ℝ) : ℝ → ℂ := (Ioi (0:ℝ)).indicator (power 1 (D:ℂ))

private lemma iG {D : ℝ} (hD : 0 < D) : Integrable (G D) :=
  (ipow 1 (D:ℂ) hD).integrable_indicator measurableSet_Ioi

private lemma cG (D : ℝ) : Continuous (G D) := by
  unfold G
  apply continuous_indicator _ (by unfold power; fun_prop)
  intro x hx
  have hx0 : x = 0 := by simpa using hx
  simp [hx0,power]

private lemma four_half (f : ℝ → ℂ) (t : ℝ) :
    𝓕 ((Ioi (0:ℝ)).indicator f) t = ∫ s : ℝ in Ioi 0, exp (-I*freq t*s)*f s := by
  rw [Real.fourier_real_eq_integral_exp_smul,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with s
  rw [smul_eq_mul,indicator_mul_right _ (fun x : ℝ => exp (-I*freq t*x)) f]
  congr 2
  unfold freq
  push_cast
  ring

private lemma transformG (D t : ℝ) (hD : 0 < D) :
    𝓕 (G D) t = (1:ℂ)/(D+I*freq t)^2 := by
  rw [G,four_half,← show (∫ s : ℝ in Ioi 0, power 1 (D+I*freq t) s) = (1:ℂ)/(D+I*freq t)^2 from
    (by simpa using moment 1 (D+I*freq t) (by simpa))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp [power]
  rw [mul_left_comm,← Complex.exp_add]
  congr 2
  ring

private lemma norm_recip (D t : ℝ) (hD : 0 < D) :
    ‖(1:ℂ)/(D+I*freq t)^2‖ = 1/(D^2+(freq t)^2) := by
  rw [norm_div,norm_one,norm_pow,Complex.sq_norm]
  congr 2
  simp [Complex.normSq_apply,pow_two]

private lemma iTG (D : ℝ) (hD : 0 < D) : Integrable (𝓕 (G D)) := by
  have hτ : 0 < 2*Real.pi/D := by positivity
  have h := (integrable_inv_one_add_sq.comp_mul_left' hτ.ne').const_mul ((D^2)⁻¹)
  apply h.mono' (VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner (iG hD)).aestronglyMeasurable
  apply ae_of_all
  intro t
  change ‖𝓕 (G D) t‖ ≤ _
  rw [transformG D t hD,norm_recip D t hD]
  change _ ≤ (D^2)⁻¹ * (1+((2*Real.pi/D)*t)^2)⁻¹
  apply le_of_eq
  unfold freq
  field_simp
  <;> ring

private lemma four_shift (f : ℝ → ℂ) (b t : ℝ) :
    𝓕 (fun x : ℝ => f (x+b)) t = exp (I*b*freq t)*𝓕 f t := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (innerₗ ℝ) f b) t
  change 𝓕 (fun x : ℝ => f (x+b)) t = _ at h
  rw [h]
  change (Real.fourierChar ((innerₗ ℝ) b t) : ℂ) * 𝓕 f t = _
  rw [show (innerₗ ℝ) b t = t*b from rfl]
  simp only [Real.fourierChar_apply]
  congr 2
  unfold freq
  push_cast
  ring

private lemma duality (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) :
    (∫ t, 𝓕 f t*g t) = ∫ s, f s*𝓕 g s := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hg
  simpa using! h

private lemma transformInvG (D t : ℝ) (hD : 0 < D) :
    𝓕⁻ (G D) t = (1:ℂ)/(D-I*freq t)^2 := by
  rw [Real.fourierInv_eq_fourier_neg,transformG D (-t) hD]
  simp [freq,sub_eq_add_neg]

private lemma pair_eq (a b D δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (hδ : 0 < δ) :
    (∫ t : ℝ, exp (I*b*freq t)*(exp ((a:ℂ)/(δ+I*freq t))-1)*((1:ℂ)/(D-I*freq t)^2)) =
    ∫ s : ℝ in Ioi 0, kernel a (s+b) * exp (-(δ:ℂ)*(s+b)) * power 1 (D:ℂ) s := by
  let f := fun s : ℝ => F a δ (s+b)
  let g := G D
  have hi : Integrable (𝓕⁻ g) := by
    rw [show 𝓕⁻ g = fun t : ℝ => 𝓕 g (-t) by funext t; exact Real.fourierInv_eq_fourier_neg ..]
    exact (iTG D hD).comp_neg
  have dual := duality f (𝓕⁻ g) ((iF a δ ha hδ).comp_add_right b) hi
  rw [(cG D).fourier_fourierInv_eq (iG hD) (iTG D hD)] at dual
  calc _ = ∫ t : ℝ, 𝓕 f t*𝓕⁻ g t := by
             apply integral_congr_ae; filter_upwards with t
             dsimp only [f,g]
             rw [four_shift,transformF a δ t ha hδ,transformInvG D t hD]
       _ = ∫ s : ℝ, f s*g s := dual
       _ = _ := by
             unfold g G
             rw [← integral_indicator measurableSet_Ioi]
             apply integral_congr_ae
             filter_upwards with s
             by_cases hs : 0 < s
             · simp [f,F,hs,show 0 < s+b by linarith,Set.indicator_of_mem]
             · simp [hs]

private noncomputable def raw (a b p δ D y : ℝ) : ℂ :=
  exp (I*b*((y:ℂ)-I*δ))*(exp (-I*a/((y:ℂ)-I*δ))-1)/
    (4*(Real.pi:ℂ)*p*((y:ℂ)+I*D)^2)

private lemma rearrange (a b p δ D t : ℝ) (hδ : 0 < δ) (hD : 0 < D) :
    raw a b p δ D (freq t) = (-exp ((δ:ℂ)*b)/(4*(Real.pi:ℂ)*p))*
    (exp (I*b*freq t)*(exp ((a:ℂ)/(δ+I*freq t))-1)*((1:ℂ)/(D-I*freq t)^2)) := by
  let y : ℂ := freq t
  have z1 : y-I*δ ≠ 0 := by
    intro h; have hh := congrArg Complex.im h; simp [y] at hh; linarith
  have z2 : (δ:ℂ)+I*y ≠ 0 := by
    intro h; have hh := congrArg Complex.re h; simp [y] at hh; linarith
  have id1 : -I*a/(y-I*δ) = (a:ℂ)/(δ+I*y) := by
    field_simp
    linear_combination -(a:ℂ)*y*I_sq
  have id2 : (y+I*D)^2 = -((D:ℂ)-I*y)^2 := by
    linear_combination ((D:ℂ)^2+y^2)*I_sq
  unfold raw
  change exp (I*b*(y-I*δ))*(exp (-I*a/(y-I*δ))-1)/(4*(Real.pi:ℂ)*p*(y+I*D)^2) = _
  rw [id1,id2,show I*b*(y-I*δ) = (δ:ℂ)*b+I*b*y by linear_combination -(b:ℂ)*δ*I_sq,Complex.exp_add]
  change _ = (-exp ((δ:ℂ)*b)/(4*(Real.pi:ℂ)*p))*
    (exp (I*b*y)*(exp ((a:ℂ)/(δ+I*y))-1)*(1/(D-I*y)^2))
  simp [div_eq_mul_inv]
  <;> ring

private lemma bessel_value (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    kernel a (b*t+b) = ((Real.sqrt (a/b):ℝ):ℂ)/Real.sqrt (t+1) *
      Ione (2*Real.sqrt (a*b*(t+1))) := by
  have hj : 0 < t+1 := by linarith
  have r : Real.sqrt (a/b)*Real.sqrt (a*b*(t+1)) = a*Real.sqrt (t+1) := by
    rw [← Real.sqrt_mul (by positivity),show a/b*(a*b*(t+1)) = a^2*(t+1) by field_simp,
      Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le]
  unfold Ione kernel
  rw [show (2*(Real.sqrt (a*b*(t+1)):ℂ))/2 = Real.sqrt (a*b*(t+1)) by ring]
  rw [← ofReal_pow,Real.sq_sqrt (by positivity)]
  push_cast
  rw [show (a:ℂ)*((b:ℂ)*t+b) = a*(b:ℂ)*(t+1) by ring]
  have hcast := congrArg ((↑) : ℝ → ℂ) r
  push_cast at hcast
  have hx : (Real.sqrt (t+1):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hj).ne'
  field_simp
  linear_combination -series ((a:ℂ)*b*(t+1))*hcast

private lemma final_value (a b p l δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hD : δ < l^2*b/4) :
    (1/(2*(Real.pi:ℂ)))*(∫ y : ℝ, raw a b p δ (l^2*b/4-δ) y) =
    -(b:ℂ)^2/(4*(Real.pi:ℂ)*p)*Real.sqrt (a/b)*
      ∫ t : ℝ in Ioi 0, (t:ℂ)/Real.sqrt (t+1) *
        Ione (2*Real.sqrt (a*b*(t+1)))*Real.exp (-t*(b^2*l^2/4)) := by
  let D := l^2*b/4-δ
  have hp : 0 < D := sub_pos.mpr hD
  let K := fun s : ℝ => kernel a (s+b)*exp (-(δ:ℂ)*(s+b))*power 1 (D:ℂ) s
  let C := -exp ((δ:ℂ)*b)/(4*(Real.pi:ℂ)*p)
  have trans : (1/(2*(Real.pi:ℂ)))*(∫ y : ℝ, raw a b p δ D y) = C*∫ s : ℝ in Ioi 0,K s := by
    calc _ = ∫ t : ℝ, raw a b p δ D (freq t) := by
               unfold freq
               rw [Measure.integral_comp_mul_left,abs_of_pos (by positivity),Complex.real_smul]
               push_cast
               ring
         _ = _ := by
               simp_rw [rearrange a b p δ D _ hδ hp]
               rw [integral_const_mul,pair_eq a b D δ ha hb hp hδ]
  rw [trans]
  have scale := integral_comp_mul_left_Ioi' K 0 hb
  rw [mul_zero,Complex.real_smul] at scale
  rw [← scale,← mul_assoc,← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  dsimp only [K,C,power]
  rw [bessel_value a b t ha hb ht']
  have e : exp ((δ:ℂ)*b)*exp (-(δ:ℂ)*((b:ℂ)*t+b))*exp (-(D:ℂ)*((b:ℂ)*t)) =
      (Real.exp (-t*(b^2*l^2/4)):ℂ) := by
    rw [← Complex.exp_add,← Complex.exp_add,ofReal_exp]
    congr 1
    unfold D
    push_cast
    ring
  push_cast at e ⊢
  simp only [pow_one]
  linear_combination -((b:ℂ)^2/(4*(Real.pi:ℂ)*p)*Real.sqrt (a/b)*
    ((t:ℂ)/Real.sqrt (t+1))*Ione (2*Real.sqrt (a*b*(t+1))))*e

end Counter397463

open OMA.S_mo_397463 in
theorem OMA.solution : type_of% @OMA.S_mo_397463.main := by
  intro a b p l δ ha hb _ hδ hD
  convert Counter397463.final_value a b p l δ ha hb hδ hD using 1
  unfold Counter397463.raw
  push_cast
  rfl

