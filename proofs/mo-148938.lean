import OMAStatements.S_mo_148938

open OMA.S_mo_148938
open MeasureTheory Set
open scoped Interval

namespace OMA.P_mo_148938

lemma hp : 0 ≤ period := by unfold period; positivity

lemma rect_int (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    IntegrableOn f (Ioc 0 1 ×ˢ Ioc 0 period) := by
  apply (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
  exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

lemma rect_eq (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    integral period f = ∫ z in Ioc 0 1 ×ˢ Ioc 0 period, f z := by
  unfold OMA.S_mo_148938.integral
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le hp]
  rw [Measure.volume_eq_prod, setIntegral_prod f]
  rw [← Measure.volume_eq_prod]
  exact rect_int f hf

lemma rect_add (f g : ℝ × ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    integral period (fun z => f z + g z) = integral period f + integral period g := by
  rw [rect_eq (fun z => f z + g z) (by fun_prop), rect_eq f hf, rect_eq g hg,
    integral_add (rect_int f hf) (rect_int g hg)]

lemma rect_mul (a : ℝ) (f : ℝ × ℝ → ℝ) :
    integral period (fun z => a * f z) = a * integral period f := by
  unfold OMA.S_mo_148938.integral
  simp_rw [intervalIntegral.integral_const_mul]

lemma orthog (P : Perturbation) (A B C : ℝ × ℝ → ℝ)
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C)
    (hA : ∀ t x, HasDerivAt (fun s => A (s,x)) (C (t,x)) t)
    (hB : ∀ t x, HasDerivAt (fun y => B (t,y)) (-C (t,x)) x)
    (hper : ∀ t, B (t,period) = B (t,0)) :
    integral period (fun z => A z * P.time z) +
      integral period (fun z => B z * P.angle z) = 0 := by
  have swap (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      integral period f = ∫ x in (0 : ℝ)..period, ∫ t in (0 : ℝ)..1, f (t,x) := by
    apply intervalIntegral_intervalIntegral_swap
    simp only [Function.uncurry, uIoc_of_le hp, uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact rect_int f hf
  have h1 (x : ℝ) :
      (∫ t in (0 : ℝ)..1, A (t,x) * P.time (t,x)) =
        -(∫ t in (0 : ℝ)..1, C (t,x) * P.val (t,x)) := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by fun_prop) (by have := P.continuous_val; fun_prop)
      (fun t _ => hA t x) (fun t _ => P.time_deriv t x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by have := P.continuous_time; fun_prop) _ _)]
    simp [P.zero_initial, P.zero_final]
  have h2 (t : ℝ) :
      (∫ x in (0 : ℝ)..period, B (t,x) * P.angle (t,x)) =
        ∫ x in (0 : ℝ)..period, C (t,x) * P.val (t,x) := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by fun_prop) (by have := P.continuous_val; fun_prop)
      (fun x _ => hB t x) (fun x _ => P.angle_deriv t x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by have := P.continuous_angle; fun_prop) _ _)]
    simp [hper, P.periodic, neg_mul, intervalIntegral.integral_neg]
  rw [swap (fun z => A z * P.time z) (by have := P.continuous_time; fun_prop)]
  simp_rw [h1, intervalIntegral.integral_neg]
  rw [← swap (fun z => C z * P.val z) (by have := P.continuous_val; fun_prop)]
  unfold OMA.S_mo_148938.integral
  simp_rw [h2]
  ring

lemma minimize (P : Perturbation) (A B C : ℝ × ℝ → ℝ)
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C)
    (hA : ∀ t x, HasDerivAt (fun s => A (s,x)) (C (t,x)) t)
    (hB : ∀ t x, HasDerivAt (fun y => B (t,y)) (-C (t,x)) x)
    (hper : ∀ t, B (t,period) = B (t,0)) :
    integral period (fun z => A z ^ 2 + B z ^ 2) ≤
      integral period (fun z => (A z + P.time z)^2 + (B z + P.angle z)^2) := by
  have ht := P.continuous_time
  have hx := P.continuous_angle
  rw [show (fun z => (A z + P.time z)^2 + (B z + P.angle z)^2) =
    (fun z => (A z ^ 2 + B z ^ 2) + 2 * (A z * P.time z + B z * P.angle z) +
      (P.time z ^ 2 + P.angle z ^ 2)) by funext z; ring]
  rw [rect_add (fun z => (A z ^ 2 + B z ^ 2) + 2 * (A z * P.time z + B z * P.angle z))
      (fun z => P.time z ^ 2 + P.angle z ^ 2) (by fun_prop) (by fun_prop),
      rect_add (fun z => A z ^ 2 + B z ^ 2) (fun z => 2 * (A z * P.time z + B z * P.angle z)) (by fun_prop) (by fun_prop),
      rect_mul 2 (fun z => A z * P.time z + B z * P.angle z),
      rect_add (fun z => A z * P.time z) (fun z => B z * P.angle z) (by fun_prop) (by fun_prop),
      orthog P A B C ha hb hc hA hB hper]
  have hn : 0 ≤ integral period (fun z => P.time z ^ 2 + P.angle z ^ 2) := by
    apply intervalIntegral.integral_nonneg_of_forall (by norm_num)
    intro t
    apply intervalIntegral.integral_nonneg_of_forall hp
    intro x
    positivity
  linarith

lemma speed_deriv (η t : ℝ) : HasDerivAt (speed η) (radius η t) t := by
  unfold speed radius
  have h : HasDerivAt (fun s : ℝ => s - 1/2) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (1/2)
  simpa using (h.sinh.const_mul ((1+η/2)/Real.cosh (1/2))).fun_add
    (h.cosh.const_mul ((η/2)/Real.sinh (1/2)))

lemma energy (η : ℝ) (U V : Perturbation) :
    dirichlet η 0 0 0 0 ≤ dirichlet η U.time U.angle V.time V.angle := by
  have hs : Continuous (speed η) := by unfold speed; fun_prop
  have hr : Continuous (radius η) := by unfold radius; fun_prop
  have h1 := minimize U (fun z => speed η z.1 * Real.cos z.2)
    (fun z => -radius η z.1 * Real.sin z.2) (fun z => radius η z.1 * Real.cos z.2)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun t x => (speed_deriv η t).mul_const (Real.cos x))
    (fun t x => by simpa [neg_mul] using (Real.hasDerivAt_sin x).const_mul (-radius η t))
    (fun t => by simp [period, Real.sin_two_pi])
  have h2 := minimize V (fun z => speed η z.1 * Real.sin z.2)
    (fun z => radius η z.1 * Real.cos z.2) (fun z => radius η z.1 * Real.sin z.2)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun t x => (speed_deriv η t).mul_const (Real.sin x))
    (fun t x => by simpa [mul_neg] using (Real.hasDerivAt_cos x).const_mul (radius η t))
    (fun t => by simp [period, Real.cos_two_pi])
  simpa [dirichlet] using add_le_add h1 h2

end OMA.P_mo_148938

open OMA.P_mo_148938

theorem OMA.solution : type_of% @OMA.S_mo_148938.main := by
  have hc : 1 < Real.cosh (1/2) := Real.one_lt_cosh.mpr (by norm_num)
  have hs : 0 < Real.sinh (1/2) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨(Real.cosh (1/2)-1)/(2*Real.cosh (1/2)), by positivity, ?_⟩
  intro ε he hd
  let η := ε/2
  have hη : 0 < η := by dsimp [η]; positivity
  have h0 : radius η 0 = 1 := by
    unfold radius
    rw [show (0 : ℝ)-1/2 = -(1/2) by ring, Real.cosh_neg, Real.sinh_neg]
    field_simp
    <;> ring
  have h1 : radius η 1 = 1+η := by
    unfold radius
    rw [show (1 : ℝ)-1/2 = 1/2 by ring]
    field_simp
    <;> ring
  refine ⟨η, hη, h0, h1, ?_, energy η, ?_⟩
  · intro x
    simp only [map, distanceSq, h0, h1, Prod.fst, Prod.snd]
    rw [show (1 * Real.cos x - (1+η)*Real.cos x)^2 +
      (1 * Real.sin x - (1+η)*Real.sin x)^2 =
      η^2 * (Real.sin x ^ 2 + Real.cos x ^ 2) by ring, Real.sin_sq_add_cos_sq]
    dsimp [η]
    nlinarith
  · intro x
    have hr : radius η (1/2) = (1+η/2)/Real.cosh (1/2) := by simp [radius]
    have hpos : 0 < radius η (1/2) := by rw [hr]; positivity
    have hd' := (lt_div_iff₀ (by positivity : 0 < 2 * Real.cosh (1/2))).mp hd
    have hm : ε ≤ ε * Real.cosh (1/2) := by nlinarith [mul_pos he (sub_pos.mpr hc)]
    have hlt : radius η (1/2) < 1-ε := by
      rw [hr, div_lt_iff₀ (by positivity)]
      dsimp [η]
      nlinarith
    simp only [map, distanceSq, h0, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, one_mul]
    have hbound := mul_nonneg hpos.le (sub_nonneg.mpr (Real.cos_le_one x))
    nlinarith [Real.sin_sq_add_cos_sq x,
      mul_pos (show 0 < 1 - radius η (1/2) - ε by linarith)
        (show 0 < 1 - radius η (1/2) + ε by linarith)]
