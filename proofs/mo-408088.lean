import OMAStatements.S_mo_408088
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_408088 Filter Topology

lemma D1 (g : ℝ → ℂ) (c b t : ℝ) :
    deriv (fun s => g (c * s + b)) t = (c : ℂ) * deriv g (c * t + b) := by
  have h := deriv_comp_mul_left c (fun y => g (y + b)) t
  rw [deriv_comp_add_const] at h
  rw [h, Complex.real_smul]

lemma D2 (g : ℝ → ℂ) (c b t : ℝ) :
    deriv (fun t => deriv (fun s => g (c * s + b)) t) t
      = (c : ℂ) ^ 2 * deriv (fun t => deriv (fun s => g s) t) (c * t + b) := by
  simp_rw [D1]
  rw [deriv_const_mul_field, D1 (fun t => deriv g t)]
  ring

lemma lap_aff (d : ℕ) (u v : (Fin d → ℝ) → ℂ) (x X c b : Fin d → ℝ) (C : ℝ)
    (hC : ∀ i, c i ^ 2 = C) (hX : ∀ i, X i = c i * x i + b i)
    (h : ∀ i s, v (Function.update x i s) = u (Function.update X i (c i * s + b i))) :
    laplC d v x = (C : ℂ) * laplC d u X ∧ gradSqC d v x = C * gradSqC d u X := by
  unfold laplC gradSqC
  simp_rw [h, Finset.mul_sum]
  constructor
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [D2 (fun s => u (Function.update X i s)), hX, ← hC i]
    push_cast; rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [D1 (fun s => u (Function.update X i s)), hX, ← hC i, norm_mul, mul_pow]
    simp

lemma part1 (d : ℕ) (ε θ : ℝ) (u : (Fin d → ℝ) → ℂ) (a : Fin d → ℝ) (k : Fin d) (x : Fin d → ℝ) : glLHS d ε (fun y => Complex.exp (Complex.I * θ) * u y) x = Complex.exp (Complex.I * θ) * glLHS d ε u x ∧ energyDensity d ε (fun y => Complex.exp (Complex.I * θ) * u y) x = energyDensity d ε u x ∧ glLHS d ε (fun y => u (y + a)) x = glLHS d ε u (x + a) ∧ energyDensity d ε (fun y => u (y + a)) x = energyDensity d ε u (x + a) ∧ glLHS d ε (fun y => u (fun i => if i = k then -y i else y i)) x = glLHS d ε u (fun i => if i = k then -x i else x i) ∧ (0 < ε → glLHS d ε (fun y => u (ε⁻¹ • y)) x = (ε⁻¹ : ℂ) * glLHS d 1 u (ε⁻¹ • x)) := by
  have hn : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hT := lap_aff d u (fun y => u (y + a)) x (x + a) (fun _ => 1) a 1 (by simp) (by simp)
    (by
      intro i s
      congr 1; ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj])
  have hR := lap_aff d u (fun y => u (fun i => if i = k then -y i else y i)) x
    (fun i => if i = k then -x i else x i) (fun i => if i = k then -1 else 1) 0 1
    (by intro i; split_ifs <;> simp) (by intro i; split_ifs <;> simp)
    (by
      intro i s
      congr 1; ext j
      by_cases hj : j = i
      · subst hj; by_cases h : j = k <;> simp [h]
      · simp [hj])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold glLHS laplC
    simp only [deriv_const_mul_field, norm_mul, hn, one_mul, ← Finset.mul_sum]
    ring
  · unfold energyDensity gradSqC
    simp only [deriv_const_mul_field, norm_mul, hn, one_mul]
  · unfold glLHS; rw [hT.1]; simp
  · unfold energyDensity; rw [hT.2]; simp
  · unfold glLHS; rw [hR.1]; simp
  · intro hε
    have hS := lap_aff d u (fun y => u (ε⁻¹ • y)) x (ε⁻¹ • x) (fun _ => ε⁻¹) 0 (ε⁻¹ ^ 2) (by simp)
      (by simp)
      (by
        intro i s
        congr 1; ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj])
    unfold glLHS; rw [hS.1]
    have : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    push_cast
    field_simp

lemma tanh_hd (t : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  have e : Real.tanh = Real.sinh / Real.cosh := by
    ext x; simp [Real.tanh_eq_sinh_div_cosh]
  rw [Real.tanh_eq_sinh_div_cosh t, e]
  refine h.congr_deriv ?_
  have := (Real.cosh_pos t).ne'
  field_simp

lemma tanh_abs (t : ℝ) : |Real.tanh t| < 1 := by
  have := Real.cosh_pos t
  rw [← sq_lt_one_iff_abs_lt_one, Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_one (by positivity)]
  rw [Real.cosh_sq]; linarith

lemma tanh_top : Tendsto Real.tanh atTop (𝓝 1) := by
  have e : Real.tanh = fun x => (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
    ext x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have p1 := Real.exp_pos x
    have p2 := Real.exp_pos (-x)
    rw [this, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (Real.exp (-x)) * h2
  have h0 : Tendsto (fun x : ℝ => Real.exp (-(2 * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  rw [e]
  have := (h0.const_sub 1).div (h0.const_add 1) (by norm_num)
  have h1 : ((1 : ℝ) - 0) / (1 + 0) = 1 := by norm_num
  rw [h1] at this
  exact this

lemma tanh_bot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have := (tanh_top.comp tendsto_neg_atBot_atTop).neg
  refine this.congr fun x => by simp

lemma T_hd (ε t : ℝ) : HasDerivAt (fun t => Real.tanh (t / (Real.sqrt 2 * ε)))
    ((Real.sqrt 2 * ε)⁻¹ * (1 - Real.tanh (t / (Real.sqrt 2 * ε)) ^ 2)) t := by
  have := (tanh_hd (t / (Real.sqrt 2 * ε))).comp t ((hasDerivAt_id t).div_const (Real.sqrt 2 * ε))
  refine this.congr_deriv ?_
  rw [one_div, mul_comm]

lemma ksq (ε : ℝ) : (Real.sqrt 2 * ε)⁻¹ ^ 2 = ε⁻¹ ^ 2 / 2 := by
  rw [mul_inv, mul_pow, inv_pow (Real.sqrt 2), Real.sq_sqrt (by norm_num)]; ring

lemma kink_d (ε : ℝ) : deriv (kink ε) = fun t => (((Real.sqrt 2 * ε)⁻¹ * (1 - Real.tanh (t / (Real.sqrt 2 * ε)) ^ 2) : ℝ) : ℂ) := by
  ext t
  exact (T_hd ε t).ofReal_comp.deriv

lemma kink_dd (ε t : ℝ) : deriv (deriv (kink ε)) t = ((- ε⁻¹ ^ 2 * Real.tanh (t / (Real.sqrt 2 * ε)) * (1 - Real.tanh (t / (Real.sqrt 2 * ε)) ^ 2) : ℝ) : ℂ) := by
  rw [kink_d]
  have := (((T_hd ε t).pow 2).const_sub 1).const_mul (Real.sqrt 2 * ε)⁻¹
  refine (HasDerivAt.ofReal_comp (this.congr_deriv ?_)).deriv
  have k := ksq ε
  push_cast
  linear_combination (-2 * Real.tanh (t / (Real.sqrt 2 * ε)) * (1 - Real.tanh (t / (Real.sqrt 2 * ε)) ^ 2)) * k

lemma part2 (ε : ℝ) (hε : 0 < ε) : (∀ (x : Fin 1 → ℝ), glLHS 1 ε (fun y => kink ε (y 0)) x = 0) ∧ (∀ (t : ℝ), ‖kink ε t‖ < 1 ∧ kink ε (-t) = -kink ε t) ∧ Tendsto (fun t => kink ε t) atTop (nhds (1 : ℂ)) ∧ Tendsto (fun t => kink ε t) atBot (nhds (-1 : ℂ)) := by
  have hk : 0 < Real.sqrt 2 * ε := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have h := kink_dd ε (x 0)
    unfold glLHS laplC
    simp only [Fin.sum_univ_one, Function.update_self]
    change (ε : ℂ) * deriv (deriv (kink ε)) (x 0) + _ = 0
    rw [h]
    unfold kink
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    generalize Real.tanh (x 0 / (Real.sqrt 2 * ε)) = T
    push_cast
    field_simp
    ring
  · intro t
    unfold kink
    rw [Complex.norm_real, neg_div, Real.tanh_neg]
    exact ⟨tanh_abs _, by push_cast; rfl⟩
  · have := (Complex.continuous_ofReal.tendsto 1).comp (tanh_top.comp (tendsto_id.atTop_div_const hk))
    simpa [kink, Function.comp_def] using this
  · have := (Complex.continuous_ofReal.tendsto (-1)).comp (tanh_bot.comp (tendsto_id.atBot_div_const hk))
    simpa [kink, Function.comp_def] using this

lemma part3 (ε : ℝ) (f : ℝ → ℝ) (_hε : 0 < ε) (hf : ContDiff ℝ 2 f)
    (h : ∀ (x : ℝ), ε * deriv (deriv f) x + ε⁻¹ * f x * (1 - (f x) ^ 2) = 0) (x y : ℝ) :
    (ε / 2) * (deriv f x) ^ 2 - (4 * ε)⁻¹ * (1 - (f x) ^ 2) ^ 2 = (ε / 2) * (deriv f y) ^ 2 - (4 * ε)⁻¹ * (1 - (f y) ^ 2) ^ 2 := by
  have h1 : ∀ t, HasDerivAt f (deriv f t) t := fun t =>
    (hf.differentiable (by norm_num) t).hasDerivAt
  have h2' : ContDiff ℝ 1 (deriv f) := by
    have : ContDiff ℝ (1 + 1) f := by convert hf using 1; norm_num
    exact (contDiff_succ_iff_deriv.1 this).2.2
  have h2 : ∀ t, HasDerivAt (deriv f) (deriv (deriv f) t) t := fun t =>
    (h2'.differentiable (by norm_num) t).hasDerivAt
  have key : ∀ t, HasDerivAt (fun x => (ε / 2) * (deriv f x) ^ 2 - (4 * ε)⁻¹ * (1 - (f x) ^ 2) ^ 2) 0 t := by
    intro t
    have := (((h2 t).pow 2).const_mul (ε / 2)).sub
      (((((h1 t).pow 2).const_sub 1).pow 2).const_mul (4 * ε)⁻¹)
    refine this.congr_deriv ?_
    have e := h t
    have : (4 * ε)⁻¹ = ε⁻¹ / 4 := by rw [mul_inv]; ring
    rw [this]
    push_cast
    simp only [Pi.pow_apply]
    linear_combination (deriv f t) * e
  exact is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt) (fun t => (key t).deriv) x y

lemma G_hd {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => cubicG (f x)) ((1 - f x ^ 2) * f') x := by
  have := h.sub ((h.pow 3).div_const 3)
  refine this.congr_deriv ?_
  push_cast; ring

lemma s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma energy_kink (ε x : ℝ) (hε : 0 < ε) : energyDensity 1 ε (fun y => kink ε (y 0)) (fun _ => x)
    = Real.sqrt 2 / 2 * ((1 - Real.tanh (x / (Real.sqrt 2 * ε)) ^ 2) * ((Real.sqrt 2 * ε)⁻¹ * (1 - Real.tanh (x / (Real.sqrt 2 * ε)) ^ 2))) := by
  unfold energyDensity gradSqC
  simp only [Fin.sum_univ_one, Function.update_self]
  change ε / 2 * ‖deriv (kink ε) x‖ ^ 2 + _ = _
  rw [kink_d]
  unfold kink
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [mul_pow, ksq]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  generalize Real.tanh (x / (Real.sqrt 2 * ε)) = T
  field_simp
  ring

lemma sat (ε a b : ℝ) (hε : 0 < ε) : (∫ x in a..b, energyDensity 1 ε (fun y => kink ε (y 0)) (fun _ => x)) = (Real.sqrt 2 / 2) * (cubicG (Real.tanh (b / (Real.sqrt 2 * ε))) - cubicG (Real.tanh (a / (Real.sqrt 2 * ε)))) := by
  simp_rw [energy_kink ε _ hε]
  rw [mul_sub]
  have hc : Continuous (fun t => Real.tanh (t / (Real.sqrt 2 * ε))) :=
    continuous_iff_continuousAt.2 fun t => (T_hd ε t).continuousAt
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => Real.sqrt 2 / 2 * cubicG (Real.tanh (x / (Real.sqrt 2 * ε)))) (fun x _ => ?_) ?_
  · exact (G_hd (T_hd ε x)).const_mul _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma part4 (ε a b : ℝ) (hε : 0 < ε) (hab : a ≤ b) : (∀ (f f' : ℝ → ℝ), (∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) → ContinuousOn f' (Set.Icc a b) → (Real.sqrt 2 / 2) * |cubicG (f b) - cubicG (f a)| ≤ ∫ x in a..b, ((ε / 2) * (f' x) ^ 2 + (4 * ε)⁻¹ * (1 - (f x) ^ 2) ^ 2)) ∧ (∫ x in a..b, energyDensity 1 ε (fun y => kink ε (y 0)) (fun _ => x)) = (Real.sqrt 2 / 2) * (cubicG (Real.tanh (b / (Real.sqrt 2 * ε))) - cubicG (Real.tanh (a / (Real.sqrt 2 * ε)))) ∧ Tendsto (fun R : ℝ => ∫ x in (-R)..R, energyDensity 1 ε (fun y => kink ε (y 0)) (fun _ => x)) atTop (nhds (2 * Real.sqrt 2 / 3)) := by
  refine ⟨?_, sat ε a b hε, ?_⟩
  · intro f f' hf hf'
    have hfc : ContinuousOn f (Set.Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
    have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
    have c1 : ContinuousOn (fun x => (1 - f x ^ 2) * f' x) (Set.uIcc a b) := by
      rw [hu]; fun_prop
    have c2 : ContinuousOn (fun x => (ε / 2) * (f' x) ^ 2 + (4 * ε)⁻¹ * (1 - (f x) ^ 2) ^ 2) (Set.uIcc a b) := by
      rw [hu]; fun_prop
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => cubicG (f x)) (fun x hx => G_hd (hf x (hu ▸ hx))) c1.intervalIntegrable
    rw [← e]
    calc _ ≤ Real.sqrt 2 / 2 * ∫ x in a..b, |(1 - f x ^ 2) * f' x| := by
          gcongr
          exact intervalIntegral.abs_integral_le_integral_abs hab
      _ = ∫ x in a..b, Real.sqrt 2 / 2 * |(1 - f x ^ 2) * f' x| := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ _ := by
          refine intervalIntegral.integral_mono_on hab
            (continuousOn_const.mul c1.abs).intervalIntegrable c2.intervalIntegrable fun x _ => ?_
          rw [abs_mul, ← sq_abs (f' x), ← sq_abs (1 - f x ^ 2)]
          generalize |f' x| = p
          generalize |1 - f x ^ 2| = q
          have : (ε / 2) * p ^ 2 + (4 * ε)⁻¹ * q ^ 2 - Real.sqrt 2 / 2 * (q * p) = (4 * ε)⁻¹ * (Real.sqrt 2 * ε * p - q) ^ 2 := by
            have h4 : (4 * ε)⁻¹ * ε = 1 / 4 := by field_simp
            linear_combination (-(4 * ε)⁻¹ * ε ^ 2 * p ^ 2) * s2 + (2 * Real.sqrt 2 * p * q - 2 * ε * p ^ 2) * h4
          have h3 : 0 ≤ (4 * ε)⁻¹ * (Real.sqrt 2 * ε * p - q) ^ 2 := by positivity
          linarith
  · simp_rw [sat ε _ _ hε]
    have hk : 0 < Real.sqrt 2 * ε := by positivity
    have hG : Continuous cubicG := by unfold cubicG; fun_prop
    have h1 := (hG.tendsto 1).comp (tanh_top.comp (tendsto_id.atTop_div_const hk))
    have h2 := (hG.tendsto (-1)).comp (tanh_bot.comp (tendsto_neg_atTop_atBot.atBot_div_const hk))
    have := (h1.sub h2).const_mul (Real.sqrt 2 / 2)
    have h5 : Real.sqrt 2 / 2 * (cubicG 1 - cubicG (-1)) = 2 * Real.sqrt 2 / 3 := by
      unfold cubicG; ring
    rw [h5] at this
    exact this

lemma lm (g : ℝ → ℝ) (x : ℝ) (hc : ContinuousAt g x) (h : IsLocalMax g x) :
    deriv (deriv g) x ≤ 0 := by
  by_contra hn
  push Not at hn
  have hmin := isLocalMin_of_deriv_deriv_pos hn h.deriv_eq_zero hc
  have he : g =ᶠ[𝓝 x] fun _ => g x := by
    filter_upwards [h, hmin] with y h1 h2 using le_antisymm h1 h2
  have := he.deriv.deriv_eq
  simp at this
  linarith

lemma nsq (w : ℝ → ℂ) (hw : ContDiff ℝ 2 w) (x : ℝ) :
    deriv (fun t => deriv (fun s => ‖w s‖ ^ 2) t) x
      = 2 * ‖deriv w x‖ ^ 2 + 2 * inner ℝ (w x) (deriv (fun t => deriv w t) x) := by
  have h1 : ∀ t, HasDerivAt w (deriv w t) t := fun t =>
    (hw.differentiable (by norm_num) t).hasDerivAt
  have h2' : ContDiff ℝ 1 (deriv w) := by
    have : ContDiff ℝ (1 + 1) w := by convert hw using 1; norm_num
    exact (contDiff_succ_iff_deriv.1 this).2.2
  have h2 : ∀ t, HasDerivAt (deriv w) (deriv (deriv w) t) t := fun t =>
    (h2'.differentiable (by norm_num) t).hasDerivAt
  have e : (fun t => deriv (fun s => ‖w s‖ ^ 2) t) = fun t => 2 * inner ℝ (w t) (deriv w t) := by
    ext t; exact (h1 t).norm_sq.deriv
  rw [e, (((h1 x).inner ℝ (h2 x)).const_mul 2).deriv, real_inner_self_eq_norm_sq]
  ring

lemma part5 (d : ℕ) (ε : ℝ) (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) (hε : 0 < ε) (hu : ContDiff ℝ 2 u) (h : glLHS d ε u x = 0) : ε * (∑ i : Fin d, deriv (fun t => deriv (fun s => ‖u (Function.update x i s)‖ ^ 2) t) (x i)) = 2 * ε * gradSqC d u x - 2 * ε⁻¹ * ‖u x‖ ^ 2 * (1 - ‖u x‖ ^ 2) ∧ (IsLocalMax (fun y => ‖u y‖ ^ 2) x → ‖u x‖ ≤ 1) := by
  have hup : ∀ i, ContDiff ℝ 2 (fun s => Function.update x i s) := fun i => contDiff_update 2 x i
  have key : ε * (∑ i : Fin d, deriv (fun t => deriv (fun s => ‖u (Function.update x i s)‖ ^ 2) t) (x i)) = 2 * ε * gradSqC d u x - 2 * ε⁻¹ * ‖u x‖ ^ 2 * (1 - ‖u x‖ ^ 2) := by
    have e := fun i => nsq (fun s => u (Function.update x i s)) (hu.comp (hup i)) (x i)
    simp_rw [e, Function.update_eq_self]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← inner_sum]
    change ε * (2 * gradSqC d u x + 2 * inner ℝ (u x) (laplC d u x)) = _
    have h3 : inner ℝ (u x) ((ε : ℂ) * laplC d u x) = - (ε⁻¹ * (1 - ‖u x‖ ^ 2) * ‖u x‖ ^ 2) := by
      have : (ε : ℂ) * laplC d u x = (-(ε⁻¹ * (1 - ‖u x‖ ^ 2)) : ℝ) • u x := by
        unfold glLHS at h
        rw [Complex.real_smul]
        push_cast at h ⊢
        linear_combination h
      rw [this, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    rw [← Complex.real_smul, real_inner_smul_right] at h3
    linear_combination 2 * h3
  refine ⟨key, fun hm => ?_⟩
  by_contra hn
  push Not at hn
  have hs : (∑ i : Fin d, deriv (fun t => deriv (fun s => ‖u (Function.update x i s)‖ ^ 2) t) (x i)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    have hc : ContinuousAt (fun s => Function.update x i s) (x i) := (hup i).continuous.continuousAt
    refine lm (fun s => ‖u (Function.update x i s)‖ ^ 2) (x i) ?_ ?_
    · exact (((hu.continuous.comp (hup i).continuous).norm).pow 2).continuousAt
    · have ht : Tendsto (fun s => Function.update x i s) (𝓝 (x i)) (𝓝 x) := by
        simpa [ContinuousAt] using hc
      have := ht.eventually hm
      simpa [IsLocalMax, IsMaxFilter] using this
  have hg : 0 ≤ gradSqC d u x := Finset.sum_nonneg fun i _ => by positivity
  have h1 : ε * (∑ i : Fin d, deriv (fun t => deriv (fun s => ‖u (Function.update x i s)‖ ^ 2) t) (x i)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hε.le hs
  have h2 : 0 < 2 * ε⁻¹ * ‖u x‖ ^ 2 * (‖u x‖ ^ 2 - 1) := by
    have : 0 < ‖u x‖ ^ 2 - 1 := by nlinarith
    positivity
  have h3 : 0 ≤ 2 * ε * gradSqC d u x := by positivity
  linarith

lemma R1 (b s : ℝ) (hq : s ^ 2 + b ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.sqrt (s ^ 2 + b ^ 2)) (s / Real.sqrt (s ^ 2 + b ^ 2)) s := by
  have := (((hasDerivAt_id s).pow 2).add_const (b ^ 2)).sqrt hq
  refine this.congr_deriv ?_
  simp only [id, Pi.pow_apply]
  push_cast
  rw [mul_one, pow_one, mul_div_mul_left _ _ two_ne_zero]

lemma V1 (α β : ℂ) (b s : ℝ) (hq : s ^ 2 + b ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => (α + β * s) / ((Real.sqrt (s ^ 2 + b ^ 2) : ℝ) : ℂ))
      ((β * b ^ 2 - α * s) / ((Real.sqrt (s ^ 2 + b ^ 2) : ℝ) : ℂ) ^ 3) s := by
  have hp : 0 < s ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hq)
  have hρ : ((Real.sqrt (s ^ 2 + b ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hp).ne'
  have hsq : ((Real.sqrt (s ^ 2 + b ^ 2) : ℝ) : ℂ) ^ 2 = s ^ 2 + b ^ 2 := by
    exact_mod_cast Real.sq_sqrt hp.le
  have hn : HasDerivAt (fun s : ℝ => α + β * (s : ℂ)) β s := by
    simpa using ((hasDerivAt_id s).ofReal_comp.const_mul β).const_add α
  refine (hn.div (R1 b s hq).ofReal_comp hρ).congr_deriv ?_
  rw [Complex.ofReal_div]
  generalize ((Real.sqrt (s ^ 2 + b ^ 2) : ℝ) : ℂ) = r at *
  field_simp
  linear_combination β * hsq

lemma V2 (α β : ℂ) (b s : ℝ) (hq : s ^ 2 + b ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => (β * b ^ 2 - α * s) / ((Real.sqrt (s ^ 2 + b ^ 2) : ℝ) : ℂ) ^ 3)
      (-α / ((Real.sqrt (s ^ 2 + b ^ 2) : ℝ) : ℂ) ^ 3 - 3 * s * (β * b ^ 2 - α * s) / ((Real.sqrt (s ^ 2 + b ^ 2) : ℝ) : ℂ) ^ 5) s := by
  have hp : 0 < s ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hq)
  have hρ : ((Real.sqrt (s ^ 2 + b ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hp).ne'
  have hn : HasDerivAt (fun s : ℝ => β * b ^ 2 - α * (s : ℂ)) (-α) s := by
    simpa using ((hasDerivAt_id s).ofReal_comp.const_mul α).const_sub (β * b ^ 2)
  refine (hn.div ((R1 b s hq).ofReal_comp.pow 3) (pow_ne_zero 3 hρ)).congr_deriv ?_
  rw [Complex.ofReal_div]
  simp only [Pi.pow_apply]
  generalize ((Real.sqrt (s ^ 2 + b ^ 2) : ℝ) : ℂ) = r at *
  push_cast
  field_simp

lemma V3 (α β : ℂ) (b s : ℝ) (hq : s ^ 2 + b ^ 2 ≠ 0) :
    deriv (fun t => deriv (fun s : ℝ => (α + β * s) / ((Real.sqrt (s ^ 2 + b ^ 2) : ℝ) : ℂ)) t) s
     = -α / ((Real.sqrt (s ^ 2 + b ^ 2) : ℝ) : ℂ) ^ 3 - 3 * s * (β * b ^ 2 - α * s) / ((Real.sqrt (s ^ 2 + b ^ 2) : ℝ) : ℂ) ^ 5 := by
  rw [← (V2 α β b s hq).deriv]
  apply Filter.EventuallyEq.deriv_eq
  have : ∀ᶠ t : ℝ in 𝓝 s, t ^ 2 + b ^ 2 ≠ 0 :=
    (Continuous.continuousAt (by fun_prop)).eventually_ne hq
  filter_upwards [this] with t ht using (V1 α β b t ht).deriv

lemma part6 (ε : ℝ) (x : Fin 2 → ℝ) (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) : laplC 2 vortex1 x = -vortex1 x / ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : ℂ) ∧ gradSqC 2 vortex1 x = (x 0 ^ 2 + x 1 ^ 2)⁻¹ ∧ glLHS 2 ε vortex1 x = -((ε / (x 0 ^ 2 + x 1 ^ 2) : ℝ) : ℂ) * vortex1 x := by
  have hp : 0 < x 0 ^ 2 + x 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hx)
  have hx' : x 1 ^ 2 + x 0 ^ 2 ≠ 0 := by rwa [add_comm]
  have e0 : (fun s => vortex1 (Function.update x 0 s)) = fun s : ℝ => (Complex.I * x 1 + 1 * s) / ((Real.sqrt (s ^ 2 + x 1 ^ 2) : ℝ) : ℂ) := by
    ext s; simp [vortex1, add_comm]
  have e1 : (fun s => vortex1 (Function.update x 1 s)) = fun s : ℝ => (x 0 + Complex.I * s) / ((Real.sqrt (s ^ 2 + x 0 ^ 2) : ℝ) : ℂ) := by
    ext s; simp [vortex1, add_comm]
  have hρ' := Real.sqrt_pos.2 hp
  have hsq' := Real.sq_sqrt hp.le
  have hsq : ((Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℝ) : ℂ) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    exact_mod_cast hsq'
  have hρ : ((Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ'.ne'
  have L : laplC 2 vortex1 x = -vortex1 x / ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : ℂ) := by
    unfold laplC
    rw [Fin.sum_univ_two, e0, e1, V3 _ _ _ _ hx, V3 _ _ _ _ hx', add_comm (x 1 ^ 2)]
    unfold vortex1
    push_cast
    rw [← hsq]
    generalize ((Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℝ) : ℂ) = r at *
    field_simp
    ring
  have hv : ‖vortex1 x‖ = 1 := by
    unfold vortex1
    rw [mul_comm, norm_div, Complex.norm_add_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ', div_self hρ'.ne']
  refine ⟨L, ?_, ?_⟩
  · unfold gradSqC
    rw [Fin.sum_univ_two, e0, e1, (V1 _ _ _ _ hx).deriv, (V1 _ _ _ _ hx').deriv, add_comm (x 1 ^ 2)]
    simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ', div_pow]
    have n1 : ‖(1 * (x 1 : ℂ) ^ 2 - Complex.I * x 1 * x 0)‖ ^ 2 = x 1 ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [pow_two]; ring
    have n2 : ‖(Complex.I * (x 0 : ℂ) ^ 2 - x 0 * x 1)‖ ^ 2 = x 0 ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [pow_two]; ring
    rw [n1, n2]
    have : (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 3) ^ 2 = (x 0 ^ 2 + x 1 ^ 2) ^ 3 := by
      rw [← pow_mul, mul_comm, pow_mul, hsq']
    rw [this]
    field_simp
    ring
  · unfold glLHS
    rw [L, hv]
    push_cast
    ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_408088.main := by
  exact ⟨part1, part2, part3, part4, part5, fun ε x _ hx => part6 ε x hx⟩
