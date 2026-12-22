import OMAReductions.R_mo_507347_R1_H1_R1

-- 步骤 mo-507347.R1.H1.R1.H2：归一化 Hermite 多项式的高斯矩界
-- 作者：@zlutao663939-hub

namespace HermiteMomentBound

open MeasureTheory ProbabilityTheory Filter Topology BigOperators
open scoped Classical

/-- 将整系数 Hermite 多项式映射到实系数多项式。 -/
noncomputable def hePoly (m : ℕ) : Polynomial ℝ :=
  (Polynomial.hermite m).map (Int.castRingHom ℝ)

lemma hePoly_eval (m : ℕ) (x : ℝ) :
    (hePoly m).eval x = Polynomial.aeval x (Polynomial.hermite m) := by
  simp [hePoly, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

lemma hePoly_zero : hePoly 0 = 1 := by
  simp [hePoly]

lemma hePoly_succ (m : ℕ) :
    hePoly (m + 1) = Polynomial.X * hePoly m - (hePoly m).derivative := by
  simp only [hePoly, Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.derivative_map]

lemma derivative_hePoly : ∀ m : ℕ,
    (hePoly m).derivative = Polynomial.C (m : ℝ) * hePoly (m - 1) := by
  intro m
  induction m with
  | zero =>
    simp [hePoly]
  | succ m ih =>
    rw [hePoly_succ, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
      one_mul, ih, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    cases m with
    | zero =>
      simp [hePoly_zero]
    | succ k =>
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub, Nat.add_sub_cancel]
      have hsucc := hePoly_succ k
      have h1 : Polynomial.X * (Polynomial.C ((k + 1 : ℕ) : ℝ) * hePoly k) -
          Polynomial.C ((k + 1 : ℕ) : ℝ) * (hePoly k).derivative =
          Polynomial.C ((k + 1 : ℕ) : ℝ) * (Polynomial.X * hePoly k - (hePoly k).derivative) := by
        ring
      rw [add_sub_assoc, h1, ← hsucc]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring

lemma derivative_finset_prod {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Polynomial ℝ) :
    (∏ j ∈ s, f j).derivative = ∑ j ∈ s, (f j).derivative * ∏ k ∈ s.erase j, f k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hja : a ≠ j := fun h => ha (h ▸ hj)
    have her : (insert a s).erase j = insert a (s.erase j) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxj, rfl | hxs⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxj, hxs⟩
      · rintro (rfl | ⟨hxj, hxs⟩)
        · exact ⟨hja, Or.inl rfl⟩
        · exact ⟨hxj, Or.inr hxs⟩
    rw [her, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

/-- 多项式乘以高斯密度在实轴上可积。 -/
lemma integrable_pow_mul_exp_neg_half_sq (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m * Real.exp (-(x ^ 2 / 2))) volume := by
  have hint : Integrable (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have hbound : ∃ C : ℝ, ∀ x : ℝ, ‖x ^ m * Real.exp (-(x ^ 2 / 2))‖ ≤
      C * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    refine ⟨(4 : ℝ) ^ m * (m.factorial : ℝ), fun x => ?_⟩
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp : Real.exp (-(x ^ 2 / 2)) =
        Real.exp (-(1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
      rw [← Real.exp_add]
      congr 1; ring
    rw [hexp]
    have hpow : |x| ^ m ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
      have h1 : (|x| ^ 2 / 4) ^ m / (m.factorial : ℝ) ≤ Real.exp (|x| ^ 2 / 4) :=
        Real.pow_div_factorial_le_exp _ (by positivity) m
      have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have h2 : (|x| ^ 2 / 4) ^ m ≤ (m.factorial : ℝ) * Real.exp (|x| ^ 2 / 4) := by
        rwa [div_le_iff₀ hfac, mul_comm] at h1
      have h3 : (|x| ^ 2) ^ m ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
        rw [div_pow] at h2
        have h4m : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
        rw [div_le_iff₀ h4m] at h2
        have hsq : |x| ^ 2 / 4 = (1 / 4 : ℝ) * x ^ 2 := by rw [sq_abs]; ring
        rw [hsq] at h2
        linarith
      have hle : |x| ^ m ≤ (|x| ^ 2) ^ m ∨ |x| ≤ 1 := by
        by_cases hx1 : |x| ≤ 1
        · exact Or.inr hx1
        · push Not at hx1
          left
          apply pow_le_pow_left₀ (abs_nonneg x)
          nlinarith
      rcases hle with hle | hx1
      · exact hle.trans h3
      · have hle1 : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
        have hge1 : (1 : ℝ) ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
          have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          have hf : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
          have he : (1 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * x ^ 2) := Real.one_le_exp (by positivity)
          calc (1 : ℝ) = 1 * 1 * 1 := by ring
            _ ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * x ^ 2) :=
              mul_le_mul (mul_le_mul h4 hf (by positivity) (by positivity)) he (by positivity) (by positivity)
        exact hle1.trans hge1
    calc |x| ^ m * (Real.exp (-(1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2))
        = (|x| ^ m * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by ring
      _ ≤ ((4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * x ^ 2) *
            Real.exp (-(1 / 4 : ℝ) * x ^ 2)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
          have hcancel : Real.exp ((1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) = 1 := by
            rw [← Real.exp_add]; simp
          rw [mul_assoc ((4 : ℝ) ^ m * (m.factorial : ℝ)), hcancel, mul_one]
  obtain ⟨C, hC⟩ := hbound
  refine (hint.const_mul C).mono' ?_ (ae_of_all _ hC)
  exact (Continuous.aestronglyMeasurable (by fun_prop))

/-- 幂函数在标准高斯测度下可积。 -/
lemma integrable_pow_gaussian (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : NNReal) ≠ 0)]
  rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have hpdf : ∀ x : ℝ, x ^ m * (gaussianPDF 0 1 x).toReal =
      (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ m * Real.exp (-(x ^ 2 / 2))) := by
    intro x
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
    ring
  simp_rw [hpdf]
  exact (integrable_pow_mul_exp_neg_half_sq m).const_mul _

/-- 任意实系数多项式在标准高斯测度下可积。 -/
lemma integrable_poly_gaussian (P : Polynomial ℝ) :
    Integrable (fun x : ℝ => P.eval x) (gaussianReal 0 1) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial m a =>
    simp only [Polynomial.eval_monomial]
    exact (integrable_pow_gaussian m).const_mul a

/-- x^m * exp(-x^2 / 2) 在无穷远处趋于 0。 -/
lemma tendsto_pow_mul_exp_neg_half_sq (m : ℕ) :
    Tendsto (fun x : ℝ => x ^ m * Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => x ^ m * Real.exp (-(x ^ 2 / 2))) atBot (𝓝 0) := by
  have hbound : ∀ x : ℝ, ‖x ^ m * Real.exp (-(x ^ 2 / 2))‖ ≤
      (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    intro x
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp : Real.exp (-(x ^ 2 / 2)) =
        Real.exp (-(1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    have hpow : |x| ^ m ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
      have h1 : (|x| ^ 2 / 4) ^ m / (m.factorial : ℝ) ≤ Real.exp (|x| ^ 2 / 4) :=
        Real.pow_div_factorial_le_exp _ (by positivity) m
      have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have h2 : (|x| ^ 2 / 4) ^ m ≤ (m.factorial : ℝ) * Real.exp (|x| ^ 2 / 4) := by
        rwa [div_le_iff₀ hfac, mul_comm] at h1
      have h3 : (|x| ^ 2) ^ m ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
        rw [div_pow] at h2
        have h4m : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
        rw [div_le_iff₀ h4m] at h2
        have hsq : |x| ^ 2 / 4 = (1 / 4 : ℝ) * x ^ 2 := by rw [sq_abs]; ring
        rw [hsq] at h2
        linarith
      by_cases hx1 : |x| ≤ 1
      · have hle1 : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
        have hge1 : (1 : ℝ) ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
          have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          have hf : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
          have he : (1 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * x ^ 2) := Real.one_le_exp (by positivity)
          calc (1 : ℝ) = 1 * 1 * 1 := by ring
            _ ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * x ^ 2) :=
              mul_le_mul (mul_le_mul h4 hf (by positivity) (by positivity)) he (by positivity) (by positivity)
        exact hle1.trans hge1
      · push Not at hx1
        have hle : |x| ^ m ≤ (|x| ^ 2) ^ m := pow_le_pow_left₀ (abs_nonneg x) (by nlinarith) m
        exact hle.trans h3
    calc |x| ^ m * (Real.exp (-(1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2))
        = (|x| ^ m * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by ring
      _ ≤ ((4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * x ^ 2) *
            Real.exp (-(1 / 4 : ℝ) * x ^ 2)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
          have hcancel : Real.exp ((1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) = 1 := by
            rw [← Real.exp_add]; simp
          rw [mul_assoc ((4 : ℝ) ^ m * (m.factorial : ℝ)), hcancel, mul_one]
  have htop : Tendsto (fun x : ℝ => (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (-(1 / 4 : ℝ) * x ^ 2))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => -(1 / 4 : ℝ) * x ^ 2) atTop atBot := by
      have h1 : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      exact Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 4 : ℝ) < 0) h1
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul ((4 : ℝ) ^ m * (m.factorial : ℝ))
  have hbot : Tendsto (fun x : ℝ => (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (-(1 / 4 : ℝ) * x ^ 2))
      atBot (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => -(1 / 4 : ℝ) * x ^ 2) atBot atBot := by
      have h1 : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := by
        have hcomp := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_neg_atBot_atTop (G := ℝ))
        simpa only [Function.comp_def, neg_sq] using hcomp
      exact Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 4 : ℝ) < 0) h1
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul ((4 : ℝ) ^ m * (m.factorial : ℝ))
  exact ⟨squeeze_zero_norm hbound htop, squeeze_zero_norm hbound hbot⟩

/-- 单项式形式的高斯分部积分：∫ x^(m+1) dγ = m * ∫ x^(m-1) dγ。 -/
lemma gaussian_ibp_monomial (m : ℕ) :
    ∫ x : ℝ, x ^ (m + 1) ∂(gaussianReal 0 1) =
      (m : ℝ) * ∫ x : ℝ, x ^ (m - 1) ∂(gaussianReal 0 1) := by
  have hderiv_int :
      ∫ x : ℝ, ((m : ℝ) * x ^ (m - 1) - x ^ (m + 1)) * Real.exp (-(x ^ 2 / 2)) ∂volume = 0 := by
    have hder : ∀ x : ℝ,
        HasDerivAt (fun t : ℝ => t ^ m * Real.exp (-(t ^ 2 / 2)))
          (((m : ℝ) * x ^ (m - 1) - x ^ (m + 1)) * Real.exp (-(x ^ 2 / 2))) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => t ^ m) ((m : ℝ) * x ^ (m - 1)) x := hasDerivAt_pow m x
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / 2)))
          (Real.exp (-(x ^ 2 / 2)) * (-x)) x := by
        have hp : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := by
          have h0 := ((hasDerivAt_pow 2 x).div_const 2).neg
          have heq : -((2 : ℕ) * x ^ (2 - 1) / 2) = -x := by
            change -(2 * x ^ 1 / 2) = -x
            ring
          rwa [heq] at h0
        exact hp.exp
      have hm1 := h1.mul h2
      have heq : (m : ℝ) * x ^ (m - 1) * Real.exp (-(x ^ 2 / 2)) +
          x ^ m * (Real.exp (-(x ^ 2 / 2)) * (-x)) =
          ((m : ℝ) * x ^ (m - 1) - x ^ (m + 1)) * Real.exp (-(x ^ 2 / 2)) := by
        rw [pow_succ]; ring
      rwa [heq] at hm1
    have hint : Integrable (fun x : ℝ =>
        ((m : ℝ) * x ^ (m - 1) - x ^ (m + 1)) * Real.exp (-(x ^ 2 / 2))) volume := by
      have heq : (fun x : ℝ => ((m : ℝ) * x ^ (m - 1) - x ^ (m + 1)) * Real.exp (-(x ^ 2 / 2))) =
          fun x => (m : ℝ) * (x ^ (m - 1) * Real.exp (-(x ^ 2 / 2))) -
            (x ^ (m + 1) * Real.exp (-(x ^ 2 / 2))) := by
        ext x; ring
      rw [heq]
      exact ((integrable_pow_mul_exp_neg_half_sq (m - 1)).const_mul (m : ℝ)).sub
        (integrable_pow_mul_exp_neg_half_sq (m + 1))
    have htend := tendsto_pow_mul_exp_neg_half_sq m
    have hres := integral_of_hasDerivAt_of_tendsto hder hint htend.2 htend.1
    simpa using hres
  have hlin :
      ∫ x : ℝ, x ^ (m + 1) * Real.exp (-(x ^ 2 / 2)) ∂volume =
        (m : ℝ) * ∫ x : ℝ, x ^ (m - 1) * Real.exp (-(x ^ 2 / 2)) ∂volume := by
    have hsplit :
        ∫ x : ℝ, ((m : ℝ) * x ^ (m - 1) - x ^ (m + 1)) * Real.exp (-(x ^ 2 / 2)) ∂volume =
          (m : ℝ) * ∫ x : ℝ, x ^ (m - 1) * Real.exp (-(x ^ 2 / 2)) ∂volume -
          ∫ x : ℝ, x ^ (m + 1) * Real.exp (-(x ^ 2 / 2)) ∂volume := by
      have heq : (fun x : ℝ => ((m : ℝ) * x ^ (m - 1) - x ^ (m + 1)) * Real.exp (-(x ^ 2 / 2))) =
          fun x => (m : ℝ) * (x ^ (m - 1) * Real.exp (-(x ^ 2 / 2))) -
            (x ^ (m + 1) * Real.exp (-(x ^ 2 / 2))) := by
        ext x; ring
      rw [heq, integral_sub ((integrable_pow_mul_exp_neg_half_sq (m - 1)).const_mul (m : ℝ))
        (integrable_pow_mul_exp_neg_half_sq (m + 1)), integral_const_mul]
    linarith
  have hconv : ∀ k : ℕ, ∫ x : ℝ, x ^ k ∂(gaussianReal 0 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ k * Real.exp (-(x ^ 2 / 2)) ∂volume := by
    intro k
    rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : NNReal) ≠ 0)]
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    have hpdf : ∀ x : ℝ, (gaussianPDF 0 1 x).toReal • x ^ k =
        (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ k * Real.exp (-(x ^ 2 / 2))) := by
      intro x
      rw [smul_eq_mul, gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x),
        gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
      ring
    simp_rw [hpdf]
    rw [integral_const_mul]
  rw [hconv (m + 1), hconv (m - 1), hlin]
  ring

/-- 多项式高斯分部积分：∫ x * P(x) dγ = ∫ P'(x) dγ。 -/
lemma gaussian_ibp_poly (P : Polynomial ℝ) :
    ∫ x : ℝ, x * P.eval x ∂(gaussianReal 0 1) =
      ∫ x : ℝ, P.derivative.eval x ∂(gaussianReal 0 1) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hmul_p : Integrable (fun x : ℝ => x * p.eval x) (gaussianReal 0 1) := by
      have : (fun x : ℝ => x * p.eval x) = fun x => (Polynomial.X * p).eval x := by
        ext x; simp
      rw [this]; exact integrable_poly_gaussian _
    have hmul_q : Integrable (fun x : ℝ => x * q.eval x) (gaussianReal 0 1) := by
      have : (fun x : ℝ => x * q.eval x) = fun x => (Polynomial.X * q).eval x := by
        ext x; simp
      rw [this]; exact integrable_poly_gaussian _
    have hlhs : (fun x : ℝ => x * (p + q).eval x) =
        fun x => x * p.eval x + x * q.eval x := by
      ext x; simp [mul_add]
    have hrhs : (fun x : ℝ => (p + q).derivative.eval x) =
        fun x => p.derivative.eval x + q.derivative.eval x := by
      ext x; simp
    rw [hlhs, hrhs, integral_add hmul_p hmul_q,
      integral_add (integrable_poly_gaussian _) (integrable_poly_gaussian _), hp, hq]
  | monomial m a =>
    have hlhs : (fun x : ℝ => x * (Polynomial.monomial m a).eval x) =
        fun x => a * x ^ (m + 1) := by
      ext x; simp [pow_succ]; ring
    have hrhs : (fun x : ℝ => (Polynomial.monomial m a).derivative.eval x) =
        fun x => a * ((m : ℝ) * x ^ (m - 1)) := by
      ext x
      rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
      ring
    rw [hlhs, hrhs, integral_const_mul, integral_const_mul, integral_const_mul,
      gaussian_ibp_monomial m]

/-- 多个 Hermite 多项式的乘积。 -/
noncomputable def hermProd {q : ℕ} (d : Fin q → ℕ) : Polynomial ℝ :=
  ∏ i : Fin q, hePoly (d i)

/-- 多个 Hermite 多项式乘积的高斯积分。 -/
noncomputable def hermInt {q : ℕ} (d : Fin q → ℕ) : ℝ :=
  ∫ x : ℝ, (hermProd d).eval x ∂(gaussianReal 0 1)

/-- Hermite 乘积积分的 Wick 递推公式。 -/
lemma hermInt_recurrence {q : ℕ} (d : Fin q → ℕ) (i₀ : Fin q) (m : ℕ) (hm : d i₀ = m + 1) :
    hermInt d =
      ∑ j ∈ Finset.univ.erase i₀,
        (d j : ℝ) * hermInt (Function.update (Function.update d i₀ m) j (d j - 1)) := by
  let rest : Polynomial ℝ := ∏ j ∈ Finset.univ.erase i₀, hePoly (d j)
  let P : Polynomial ℝ := hePoly m * rest
  have hprod_eq : hermProd d = hePoly (m + 1) * rest := by
    unfold hermProd
    rw [← Finset.mul_prod_erase Finset.univ (fun i => hePoly (d i)) (Finset.mem_univ i₀), hm]
  have hsub_eq : hermProd d = Polynomial.X * P - (hePoly m).derivative * rest := by
    rw [hprod_eq, hePoly_succ, sub_mul, mul_assoc]
  have hPderiv : P.derivative = (hePoly m).derivative * rest + hePoly m * rest.derivative := by
    simp [P, Polynomial.derivative_mul]
  have hrest_deriv : rest.derivative =
      ∑ j ∈ Finset.univ.erase i₀,
        Polynomial.C (d j : ℝ) * (hePoly (d j - 1) * ∏ k ∈ (Finset.univ.erase i₀).erase j, hePoly (d k)) := by
    simp only [rest, derivative_finset_prod]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [derivative_hePoly, mul_assoc]
  have hterm_eq : ∀ j ∈ Finset.univ.erase i₀,
      hePoly m * (hePoly (d j - 1) * ∏ k ∈ (Finset.univ.erase i₀).erase j, hePoly (d k)) =
        hermProd (Function.update (Function.update d i₀ m) j (d j - 1)) := by
    intro j hj
    have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    unfold hermProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    rw [Function.update_of_ne hji.symm, Function.update_self]
    congr 1
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) _ hj]
    rw [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
    rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  have hcancel_poly :
      P.derivative - (hePoly m).derivative * rest =
        ∑ j ∈ Finset.univ.erase i₀,
          Polynomial.C (d j : ℝ) * hermProd (Function.update (Function.update d i₀ m) j (d j - 1)) := by
    rw [hPderiv, add_sub_cancel_left, hrest_deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← hterm_eq j hj]
    simp only [Polynomial.C_eq_natCast]
    ring
  have hint_ibp :
      ∫ x : ℝ, (Polynomial.X * P).eval x ∂(gaussianReal 0 1) =
        ∫ x : ℝ, P.derivative.eval x ∂(gaussianReal 0 1) := by
    simpa [Polynomial.eval_mul, Polynomial.eval_X] using gaussian_ibp_poly P
  have hint_sub :
      hermInt d = ∫ x : ℝ, (P.derivative - (hePoly m).derivative * rest).eval x ∂(gaussianReal 0 1) := by
    unfold hermInt
    rw [hsub_eq]
    have h1 : (fun x : ℝ => (Polynomial.X * P - (hePoly m).derivative * rest).eval x) =
        fun x => (Polynomial.X * P).eval x - ((hePoly m).derivative * rest).eval x := by
      ext x; simp
    have h2 : (fun x : ℝ => (P.derivative - (hePoly m).derivative * rest).eval x) =
        fun x => P.derivative.eval x - ((hePoly m).derivative * rest).eval x := by
      ext x; simp
    rw [h1, h2, integral_sub (integrable_poly_gaussian _) (integrable_poly_gaussian _),
      integral_sub (integrable_poly_gaussian _) (integrable_poly_gaussian _), hint_ibp]
  rw [hint_sub, hcancel_poly]
  have hsum_eval :
      (fun x : ℝ => (∑ j ∈ Finset.univ.erase i₀,
          Polynomial.C (d j : ℝ) * hermProd (Function.update (Function.update d i₀ m) j (d j - 1))).eval x) =
        fun x => ∑ j ∈ Finset.univ.erase i₀,
          (d j : ℝ) * (hermProd (Function.update (Function.update d i₀ m) j (d j - 1))).eval x := by
    ext x
    simp [Polynomial.eval_finset_sum]
  rw [hsum_eval, integral_finset_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]; rfl
  · intro j _
    exact (integrable_poly_gaussian _).const_mul _

/-- 核心归纳不等式：对 q ≥ 2 及任意次数向量 d，
    0 ≤ hermInt d ≤ √((q - 1)^(∑ d)) * ∏ √((d i)!). -/
lemma hermInt_bounds {q : ℕ} (hq : 2 ≤ q) :
    ∀ S : ℕ, ∀ d : Fin q → ℕ, (∑ i : Fin q, d i) = S →
      0 ≤ hermInt d ∧
      hermInt d ≤ Real.sqrt (((q - 1 : ℕ) : ℝ) ^ S) *
        ∏ i : Fin q, Real.sqrt ((d i).factorial : ℝ) := by
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro d hS
    have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
      have : 1 ≤ q - 1 := by omega
      exact_mod_cast this
    by_cases hS0 : S = 0
    · have hall0 : ∀ i : Fin q, d i = 0 := by
        intro i
        have := Finset.single_le_sum (f := d) (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
        omega
      have hprod1 : hermProd d = 1 := by
        unfold hermProd
        refine Finset.prod_eq_one fun i _ => ?_
        rw [hall0 i, hePoly_zero]
      have hint1 : hermInt d = 1 := by
        unfold hermInt
        rw [hprod1]
        simp
      rw [hint1, hS0]
      have hfac1 : ∏ i : Fin q, Real.sqrt ((d i).factorial : ℝ) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        rw [hall0 i]; simp
      rw [hfac1]
      norm_num
    · have hSpos : 0 < S := Nat.pos_of_ne_zero hS0
      have hne : (Finset.univ : Finset (Fin q)).Nonempty := by
        have hqpos : 0 < q := by omega
        exact ⟨⟨0, hqpos⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ d hne
      have hdi0_pos : 0 < d i₀ := by
        by_contra h0
        push Not at h0
        have hall0 : ∀ i : Fin q, d i = 0 := fun i => Nat.eq_zero_of_le_zero ((hmax i (Finset.mem_univ i)).trans h0)
        have hsum0 : ∑ i : Fin q, d i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
        omega
      set m := d i₀ - 1
      have hm : d i₀ = m + 1 := (Nat.sub_add_cancel hdi0_pos).symm
      rw [hermInt_recurrence d i₀ m hm]
      have hterm_nn : ∀ j ∈ Finset.univ.erase i₀,
          0 ≤ (d j : ℝ) * hermInt (Function.update (Function.update d i₀ m) j (d j - 1)) := by
        intro j hj
        by_cases hdj0 : d j = 0
        · simp [hdj0]
        · have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          have hdj_pos : 1 ≤ d j := Nat.pos_of_ne_zero hdj0
          set d' := Function.update (Function.update d i₀ m) j (d j - 1)
          have hsum_d' : ∑ i : Fin q, d' i = S - 2 := by
            have hsum_eq : ∑ i : Fin q, d i = d i₀ + d j + ∑ k ∈ (Finset.univ.erase i₀).erase j, d k := by
              rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ i₀),
                ← Finset.add_sum_erase (Finset.univ.erase i₀) d hj]
              ring
            have hsum_eq' : ∑ i : Fin q, d' i = d' i₀ + d' j + ∑ k ∈ (Finset.univ.erase i₀).erase j, d' k := by
              rw [← Finset.add_sum_erase Finset.univ d' (Finset.mem_univ i₀),
                ← Finset.add_sum_erase (Finset.univ.erase i₀) d' hj]
              ring
            have hrest : ∑ k ∈ (Finset.univ.erase i₀).erase j, d' k =
                ∑ k ∈ (Finset.univ.erase i₀).erase j, d k := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
              have hki : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
              simp [d', hkj, hki]
            have hdi0' : d' i₀ = m := by simp [d', hji.symm]
            have hdj' : d' j = d j - 1 := by simp [d']
            rw [hsum_eq', hdi0', hdj', hrest]
            omega
          have hS2_lt : S - 2 < S := by omega
          have hih := (ih (S - 2) hS2_lt d' hsum_d').1
          exact mul_nonneg (Nat.cast_nonneg _) hih
      refine ⟨Finset.sum_nonneg hterm_nn, ?_⟩
      by_cases hS1 : S = 1
      · have hall_other0 : ∀ j ∈ Finset.univ.erase i₀, d j = 0 := by
          intro j hj
          have hsum_eq : ∑ i : Fin q, d i = d i₀ + ∑ k ∈ Finset.univ.erase i₀, d k :=
            (Finset.add_sum_erase Finset.univ d (Finset.mem_univ i₀)).symm
          have hle := Finset.single_le_sum (f := d) (fun k _ => Nat.zero_le (d k)) hj
          omega
        have hsum0 : ∑ j ∈ Finset.univ.erase i₀,
            (d j : ℝ) * hermInt (Function.update (Function.update d i₀ m) j (d j - 1)) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          simp [hall_other0 j hj]
        rw [hsum0]
        positivity
      · have hS2 : 2 ≤ S := by omega
        have hterm_le : ∀ j ∈ Finset.univ.erase i₀,
            (d j : ℝ) * hermInt (Function.update (Function.update d i₀ m) j (d j - 1)) ≤
              Real.sqrt (((q - 1 : ℕ) : ℝ) ^ (S - 2)) *
                ∏ i : Fin q, Real.sqrt ((d i).factorial : ℝ) := by
          intro j hj
          by_cases hdj0 : d j = 0
          · simp only [hdj0, Nat.cast_zero, zero_mul]
            positivity
          · have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
            have hdj_pos : 1 ≤ d j := Nat.pos_of_ne_zero hdj0
            set d' := Function.update (Function.update d i₀ m) j (d j - 1)
            have hsum_d' : ∑ i : Fin q, d' i = S - 2 := by
              have hsum_eq : ∑ i : Fin q, d i = d i₀ + d j + ∑ k ∈ (Finset.univ.erase i₀).erase j, d k := by
                rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ i₀),
                  ← Finset.add_sum_erase (Finset.univ.erase i₀) d hj]
                ring
              have hsum_eq' : ∑ i : Fin q, d' i = d' i₀ + d' j + ∑ k ∈ (Finset.univ.erase i₀).erase j, d' k := by
                rw [← Finset.add_sum_erase Finset.univ d' (Finset.mem_univ i₀),
                  ← Finset.add_sum_erase (Finset.univ.erase i₀) d' hj]
                ring
              have hrest : ∑ k ∈ (Finset.univ.erase i₀).erase j, d' k =
                  ∑ k ∈ (Finset.univ.erase i₀).erase j, d k := by
                refine Finset.sum_congr rfl fun k hk => ?_
                have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
                have hki : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
                simp [d', hkj, hki]
              have hdi0' : d' i₀ = m := by simp [d', hji.symm]
              have hdj' : d' j = d j - 1 := by simp [d']
              rw [hsum_eq', hdi0', hdj', hrest]
              omega
            have hih := (ih (S - 2) (by omega) d' hsum_d').2
            have hprod_rel :
                (d j : ℝ) * (∏ i : Fin q, Real.sqrt ((d' i).factorial : ℝ)) ≤
                  ∏ i : Fin q, Real.sqrt ((d i).factorial : ℝ) := by
              have hprod_d : ∏ i : Fin q, Real.sqrt ((d i).factorial : ℝ) =
                  Real.sqrt ((d i₀).factorial : ℝ) * Real.sqrt ((d j).factorial : ℝ) *
                    ∏ k ∈ (Finset.univ.erase i₀).erase j, Real.sqrt ((d k).factorial : ℝ) := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
                  ← Finset.mul_prod_erase (Finset.univ.erase i₀) _ hj]
                ring
              have hprod_d' : ∏ i : Fin q, Real.sqrt ((d' i).factorial : ℝ) =
                  Real.sqrt ((m).factorial : ℝ) * Real.sqrt (((d j - 1)).factorial : ℝ) *
                    ∏ k ∈ (Finset.univ.erase i₀).erase j, Real.sqrt ((d k).factorial : ℝ) := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
                  ← Finset.mul_prod_erase (Finset.univ.erase i₀) _ hj]
                have hdi0' : d' i₀ = m := by simp [d', hji.symm]
                have hdj' : d' j = d j - 1 := by simp [d']
                rw [hdi0', hdj']
                have hrest_p : ∏ k ∈ (Finset.univ.erase i₀).erase j, Real.sqrt ((d' k).factorial : ℝ) =
                    ∏ k ∈ (Finset.univ.erase i₀).erase j, Real.sqrt ((d k).factorial : ℝ) := by
                  refine Finset.prod_congr rfl fun k hk => ?_
                  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
                  have hki : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
                  simp [d', hkj, hki]
                rw [hrest_p]; ring
              rw [hprod_d, hprod_d']
              have hfac_i0 : Real.sqrt ((d i₀).factorial : ℝ) =
                  Real.sqrt (d i₀ : ℝ) * Real.sqrt (m.factorial : ℝ) := by
                rw [hm, Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
              have hfac_j : Real.sqrt ((d j).factorial : ℝ) =
                  Real.sqrt (d j : ℝ) * Real.sqrt ((d j - 1).factorial : ℝ) := by
                have hdj_eq : d j = (d j - 1) + 1 := (Nat.sub_add_cancel hdj_pos).symm
                conv_lhs => rw [hdj_eq, Nat.factorial_succ, Nat.cast_mul,
                  Real.sqrt_mul (Nat.cast_nonneg _)]
                rw [← hdj_eq]
              have hdj_sq : (d j : ℝ) = Real.sqrt (d j : ℝ) * Real.sqrt (d j : ℝ) :=
                (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
              have hle_sqrt : Real.sqrt (d j : ℝ) ≤ Real.sqrt (d i₀ : ℝ) :=
                Real.sqrt_le_sqrt (Nat.cast_le.mpr (hmax j (Finset.mem_univ j)))
              have hrest_nn : 0 ≤ ∏ k ∈ (Finset.univ.erase i₀).erase j, Real.sqrt ((d k).factorial : ℝ) :=
                Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
              rw [hfac_i0, hfac_j]
              calc (d j : ℝ) * (Real.sqrt (m.factorial : ℝ) * Real.sqrt ((d j - 1).factorial : ℝ) *
                    ∏ k ∈ (Finset.univ.erase i₀).erase j, Real.sqrt ((d k).factorial : ℝ))
                  = Real.sqrt (d j : ℝ) * (Real.sqrt (m.factorial : ℝ) *
                      (Real.sqrt (d j : ℝ) * Real.sqrt ((d j - 1).factorial : ℝ)) *
                      ∏ k ∈ (Finset.univ.erase i₀).erase j, Real.sqrt ((d k).factorial : ℝ)) := by
                    conv_lhs => rw [hdj_sq]
                    ring
                _ ≤ Real.sqrt (d i₀ : ℝ) * (Real.sqrt (m.factorial : ℝ) *
                      (Real.sqrt (d j : ℝ) * Real.sqrt ((d j - 1).factorial : ℝ)) *
                      ∏ k ∈ (Finset.univ.erase i₀).erase j, Real.sqrt ((d k).factorial : ℝ)) := by
                    apply mul_le_mul_of_nonneg_right hle_sqrt
                    positivity
                _ = Real.sqrt (d i₀ : ℝ) * Real.sqrt (m.factorial : ℝ) *
                      (Real.sqrt (d j : ℝ) * Real.sqrt ((d j - 1).factorial : ℝ)) *
                      ∏ k ∈ (Finset.univ.erase i₀).erase j, Real.sqrt ((d k).factorial : ℝ) := by
                    ring
            calc (d j : ℝ) * hermInt d'
                ≤ (d j : ℝ) * (Real.sqrt (((q - 1 : ℕ) : ℝ) ^ (S - 2)) *
                    ∏ i : Fin q, Real.sqrt ((d' i).factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg _)
              _ = Real.sqrt (((q - 1 : ℕ) : ℝ) ^ (S - 2)) *
                    ((d j : ℝ) * ∏ i : Fin q, Real.sqrt ((d' i).factorial : ℝ)) := by ring
              _ ≤ Real.sqrt (((q - 1 : ℕ) : ℝ) ^ (S - 2)) *
                    ∏ i : Fin q, Real.sqrt ((d i).factorial : ℝ) :=
                  mul_le_mul_of_nonneg_left hprod_rel (Real.sqrt_nonneg _)
        have hsum_le := Finset.sum_le_sum hterm_le
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
        have hpow_merge :
            ((q - 1 : ℕ) : ℝ) * Real.sqrt (((q - 1 : ℕ) : ℝ) ^ (S - 2)) =
              Real.sqrt (((q - 1 : ℕ) : ℝ) ^ S) := by
          have hS_eq : S = (S - 2) + 2 := (Nat.sub_add_cancel hS2).symm
          conv_rhs =>
            rw [hS_eq, pow_add, pow_two,
              Real.sqrt_mul (pow_nonneg (le_of_lt hq1_pos) _),
              Real.sqrt_mul_self (le_of_lt hq1_pos)]
          ring
        calc ∑ j ∈ Finset.univ.erase i₀,
              (d j : ℝ) * hermInt (Function.update (Function.update d i₀ m) j (d j - 1))
            ≤ ((q - 1 : ℕ) : ℝ) * (Real.sqrt (((q - 1 : ℕ) : ℝ) ^ (S - 2)) *
                ∏ i : Fin q, Real.sqrt ((d i).factorial : ℝ)) := hsum_le
          _ = (((q - 1 : ℕ) : ℝ) * Real.sqrt (((q - 1 : ℕ) : ℝ) ^ (S - 2))) *
                ∏ i : Fin q, Real.sqrt ((d i).factorial : ℝ) := by ring
          _ = Real.sqrt (((q - 1 : ℕ) : ℝ) ^ S) *
                ∏ i : Fin q, Real.sqrt ((d i).factorial : ℝ) := by rw [hpow_merge]

end HermiteMomentBound

theorem OMA.solution : OMA.R_mo_507347_R1_H1_R1.H2 := by
  intro k _ n
  let q := n + 2
  let d : Fin q → ℕ := fun _ => 2 * k
  have hS : (∑ i : Fin q, d i) = 2 * k * (n + 2) := by
    simp [d, q, mul_comm]
  have hbounds := HermiteMomentBound.hermInt_bounds (q := q) (by omega) (2 * k * (n + 2)) d hS
  set denom : ℝ := (Real.sqrt ((2 * k).factorial : ℝ)) ^ (n + 2)
  have hdenom_pos : 0 < denom := by
    dsimp [denom]
    have hfac : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * k)
    positivity
  have hprod_denom : ∏ i : Fin q, Real.sqrt ((d i).factorial : ℝ) = denom := by
    simp [d, q, denom]
  have hint_eq :
      ∫ x, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(ProbabilityTheory.gaussianReal 0 1) =
        HermiteMomentBound.hermInt d / denom := by
    have hfun : (fun x : ℝ => (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2)) =
        fun x => (HermiteMomentBound.hermProd d).eval x / denom := by
      ext x
      unfold OMA.S_mo_507347.H HermiteMomentBound.hermProd
      rw [div_pow, Polynomial.eval_prod]
      simp [d, q, denom, HermiteMomentBound.hePoly_eval]
    rw [hfun, MeasureTheory.integral_div]
    rfl
  rw [hint_eq]
  have hnonneg : 0 ≤ HermiteMomentBound.hermInt d / denom :=
    div_nonneg hbounds.1 (le_of_lt hdenom_pos)
  rw [abs_of_nonneg hnonneg, div_le_iff₀ hdenom_pos]
  have hsqrt_eq : Real.sqrt (((q - 1 : ℕ) : ℝ) ^ (2 * k * (n + 2))) =
      ((n : ℝ) + 1) ^ (k * (n + 2)) := by
    have hq1 : ((q - 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
      simp [q]
    have hexp : 2 * k * (n + 2) = (k * (n + 2)) * 2 := by ring
    rw [hq1, hexp, pow_mul, pow_two, Real.sqrt_mul_self (by positivity)]
  rw [hprod_denom, hsqrt_eq] at hbounds
  exact hbounds.2
