import OMAStatements.S_mo_375398

open OMA.S_mo_375398
open Complex Filter Finset MeasureTheory Set
open scoped Real Interval ENNReal Topology

namespace OMA.P_mo_375398

lemma cauchy (p k : ℕ) (a c : ℂ) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
      (∮ z in C(0,1), (1 / z ^ (k+1)) • (c * (z+a)^p)) =
      c * ((p.descFactorial k : ℂ) / k.factorial) * a^(p-k) := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => c * (z+a)^p) (Metric.closedBall 0 1) := by fun_prop
  have h := hd.circleIntegral_one_div_sub_center_pow_smul (by norm_num : (0:ℝ)<1) k
  simp only [sub_zero] at h
  rw [h, iteratedDeriv_const_mul_field, iteratedDeriv_comp_add_const k (fun z : ℂ => z^p)]
  simp only [zero_add, iteratedDeriv_pow, smul_eq_mul]
  field_simp [Complex.two_pi_I_ne_zero, Nat.factorial_ne_zero]
  <;> ring

lemma ic (n p : ℕ) (a : ℂ) (hp : n ≤ p) :
    iteratedCircle n (fun w => (∑ j, w j + a)^p) =
      ((p.factorial : ℂ) / (p-n).factorial) * a^(p-n) := by
  induction n generalizing a p with
  | zero => simp [iteratedCircle, Nat.factorial_ne_zero]
  | succ n ih =>
    have hn : n ≤ p := by omega
    have he : p-n = (p-(n+1))+1 := by omega
    rw [iteratedCircle]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hfun : ∀ z : ℂ, iteratedCircle n (fun w => (z + ∑ j, w j + a)^p) =
        ((p.factorial : ℂ) / (p-n).factorial) * (z+a)^(p-n) := by
      intro z
      have hfun' : (fun w : Fin n → ℂ => (z + ∑ j, w j + a)^p) =
          (fun w : Fin n → ℂ => (∑ j, w j + (z+a))^p) := by
        funext w
        ring
      rw [hfun', ih p (z+a) hn]
    simp_rw [hfun, smul_eq_mul]
    have hh : (fun z : ℂ => z⁻¹ * (z⁻¹ * (((p.factorial : ℂ) / (p-n).factorial) * (z+a)^(p-n)))) =
        (fun z => (1 / z^(1+1)) • (((p.factorial : ℂ) / (p-n).factorial) * (z+a)^(p-n))) := by
      funext z
      simp [div_eq_mul_inv, pow_two, mul_assoc]
    rw [hh, cauchy]
    simp only [Nat.descFactorial_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [he, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    have hnz : (↑(p-(n+1)) + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (p-(n+1))
    field_simp [Nat.factorial_ne_zero, hnz]
    <;> ring

lemma ic_fact (n : ℕ) : iteratedCircle n (fun w => (∑ j, w j)^n) = n.factorial := by
  simpa using ic n n 0 (le_refl n)

lemma angularCoeff (p k : ℕ) (a c : ℂ) :
    (∫ t, c * (q t + a)^p / (q t)^k ∂angular) =
      c * ((p.descFactorial k : ℂ) / k.factorial) * a^(p-k) := by
  rw [← cauchy p k a c, circleIntegral, angular, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * Real.pi)⁻¹),
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hq (t : ℝ) : q t ≠ 0 := by
    simpa [q] using (circleMap_ne_center (c := (0:ℂ)) (θ := t) (by norm_num : (1:ℝ) ≠ 0))
  simp only [deriv_circleMap, smul_eq_mul]
  change (2*Real.pi)⁻¹ • (∫ t in Ioc 0 (2*Real.pi), c * (q t + a)^p / q t^k) =
    (2*(Real.pi:ℂ)*I)⁻¹ * (∫ t in Ioc 0 (2*Real.pi), q t * I * ((1 / q t ^ (k+1)) * (c * (q t+a)^p)))
  have hh : (fun t : ℝ => q t * I * ((1 / q t ^ (k + 1)) * (c * (q t + a)^p))) =
      fun t => I * (c * (q t + a)^p / q t^k) := by
    funext t
    rw [pow_succ]
    field_simp [hq t]
    <;> ring
  rw [hh, integral_const_mul, Complex.real_smul]
  push_cast
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  <;> ring

lemma coef (p k : ℕ) (h : k ≤ p) :
    ((p.descFactorial k : ℂ) / k.factorial) =
      (p.factorial : ℂ) / ((p-k).factorial * k.factorial) := by
  have hh := congrArg (fun n : ℕ => (n : ℂ)) (Nat.factorial_mul_descFactorial h)
  push_cast at hh
  field_simp [Nat.factorial_ne_zero]
  linear_combination hh

lemma bal (m : ℕ) :
    balanced m = ( (3*m).factorial : ℂ) / ((3:ℂ)^(3*m) * (m.factorial : ℂ)^3) := by
  have h1 : 3*m-m = 2*m := by omega
  have h2 : 2*m-m = m := by omega
  have hm : m ≤ 3*m := by omega
  have hm' : m ≤ 2*m := by omega
  have he (u v : ℝ) : balanceKernel m u v =
      ((3:ℂ)^(3*m))⁻¹ / (q v)^m * (q u + (q v+1))^(3*m) / (q u)^m := by
    simp only [balanceKernel, div_pow, mul_pow, div_eq_mul_inv]
    rw [← inv_pow]
    rw [show q u + q v + 1 = q u + (q v+1) by ring]
    rw [mul_inv_rev]
    ac_rfl
  simp_rw [balanced, he, angularCoeff, coef _ _ hm, h1]
  have he' (v : ℝ) :
      ((3:ℂ)^(3*m))⁻¹ / (q v)^m * (( (3*m).factorial : ℂ) / ((2*m).factorial * m.factorial)) *
        (q v+1)^(2*m) =
      (((3:ℂ)^(3*m))⁻¹ * (( (3*m).factorial : ℂ) / ((2*m).factorial * m.factorial))) *
        (q v+1)^(2*m) / (q v)^m := by ring
  simp_rw [he', angularCoeff, coef _ _ hm', h2, one_pow, mul_one]
  field_simp [Nat.factorial_ne_zero]
  <;> ring

lemma stir : Tendsto (fun n : ℕ => (n.factorial : ℝ) / stirlingTerm n) atTop (𝓝 1) := by
  have h := Stirling.factorial_isEquivalent_stirling
  rw [Asymptotics.isEquivalent_iff_tendsto_one] at h
  · convert h using 1
    ext n
    simp only [Pi.div_apply, stirlingTerm]
    congr 2
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity

lemma scale (m : ℕ) (hm : 0 < m) :
    (m : ℝ) * stirlingTerm (3*m) / (3^(3*m) * stirlingTerm m ^ 3) =
      Real.sqrt 3 / (2*Real.pi) := by
  have hp := Real.pi_pos
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hs : 0 < Real.sqrt (2*Real.pi*m) := by positivity
  have hsq := Real.sq_sqrt (show 0 ≤ 2*Real.pi*m by positivity)
  unfold stirlingTerm
  push_cast
  rw [show 2*Real.pi*(3*m:ℝ) = 3*(2*Real.pi*m) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),
    show (3*(m:ℝ))/Real.exp 1 = 3*((m:ℝ)/Real.exp 1) by ring,
    mul_pow, pow_mul]
  have hpow : ((m:ℝ)/Real.exp 1)^(3*m) = (((m:ℝ)/Real.exp 1)^m)^3 := by
    rw [Nat.mul_comm 3 m, pow_mul]
  rw [hpow]
  field_simp
  <;> rw [Real.sq_sqrt (by positivity)] <;> ring

lemma limit_bal : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℂ) * balanced (n+1)) atTop
      (𝓝 ((Real.sqrt 3 / (2*Real.pi) : ℝ) : ℂ)) := by
  have h₁ := stir.comp (tendsto_add_atTop_nat 1)
  have h₃ := stir.comp ((tendsto_id.const_mul_atTop' (by norm_num : 0 < (3:ℕ))).comp (tendsto_add_atTop_nat 1))
  have h := (h₃.div (h₁.pow 3) (by norm_num)).const_mul (Real.sqrt 3 / (2*Real.pi))
  simp only [Function.comp_def, id_eq, one_pow, div_one, mul_one] at h
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  apply hc.congr'
  filter_upwards with n
  rw [bal]
  simp only [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hm : 0 < n+1 := by omega
  have hs : stirlingTerm (n+1) ≠ 0 := by unfold stirlingTerm; positivity
  have ht : stirlingTerm (3*(n+1)) ≠ 0 := by unfold stirlingTerm; positivity
  have hsc := congrArg (fun x : ℝ => (x : ℂ)) (scale (n+1) hm)
  push_cast at hsc
  simp only [Pi.div_apply, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  norm_num at hsc ⊢
  rw [← hsc]
  field_simp [hs, ht, Nat.factorial_ne_zero]
  <;> ring

end OMA.P_mo_375398

open OMA.P_mo_375398

theorem OMA.solution : type_of% @OMA.S_mo_375398.main := by
  refine ⟨?_, limit_bal, ?_⟩
  · intro m
    rw [ic_fact, ic_fact, bal]
    field_simp [Nat.factorial_ne_zero]
  · have h := Complex.continuous_ofReal.continuousAt.tendsto.comp stir
    simpa [Function.comp_def, ic_fact] using h
