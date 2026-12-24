import OMAStatements.S_mo_210817

open MeasureTheory OMA.S_mo_210817

namespace MO210817Proof

/-- Smooth bounded real-valued chirp `α(t) = cos(t² / 2) ∈ L^∞(ℝ)`. -/
private noncomputable def α0 (t : ℝ) : ℝ :=
  Real.cos (t ^ 2 / 2)

private lemma memLp_α0 : MemLp α0 ⊤ volume :=
  memLp_top_of_bound
    (Real.continuous_cos.comp ((continuous_pow 2).div_const 2)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun t => by
      simpa [α0, Real.norm_eq_abs] using Real.abs_cos_le_one (t ^ 2 / 2))

private lemma eqDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : E} {x : ℝ} (h : HasDerivAt f a x) (hab : a = b) :
    HasDerivAt f b x := hab ▸ h

/-- Compactly supported `C¹` bump supported on `[1, 2]`. -/
private noncomputable def ψ0 (y : ℝ) : ℝ :=
  if y ≤ 1 then 0 else if y ≤ 2 then (y - 1) ^ 2 * (2 - y) ^ 2 else 0

private lemma continuous_ψ0 : Continuous ψ0 := by
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const (fun y hy => ?_)
  · refine Continuous.if_le
      (((continuous_id.sub continuous_const).pow 2).mul
        ((continuous_const.sub continuous_id).pow 2))
      continuous_const continuous_id continuous_const (fun y hy => ?_)
    rw [hy]; norm_num
  · rw [hy]; norm_num

private lemma ψ0_eq_on_Icc {y : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) 2) :
    ψ0 y = (y - 1) ^ 2 * (2 - y) ^ 2 := by
  unfold ψ0
  by_cases h1 : y ≤ 1
  · have hy1 : y = 1 := le_antisymm h1 hy.1
    rw [if_pos h1, hy1]; norm_num
  · rw [if_neg h1, if_pos hy.2]

private lemma ψ0_eq_zero_of_not_mem {y : ℝ} (hy : y ∉ Set.Icc (1 : ℝ) 2) : ψ0 y = 0 := by
  unfold ψ0
  simp only [Set.mem_Icc, not_and_or, not_le] at hy
  rcases hy with hlt | hgt
  · rw [if_pos hlt.le]
  · rw [if_neg (by linarith), if_neg (by linarith)]

private lemma ψ0_nonneg (y : ℝ) : 0 ≤ ψ0 y := by
  by_cases hy : y ∈ Set.Icc (1 : ℝ) 2
  · rw [ψ0_eq_on_Icc hy]; positivity
  · rw [ψ0_eq_zero_of_not_mem hy]

private lemma ψ0_le_one (y : ℝ) : ψ0 y ≤ 1 := by
  by_cases hy : y ∈ Set.Icc (1 : ℝ) 2
  · rw [ψ0_eq_on_Icc hy]
    have h1 : (y - 1) ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    have h2 : (2 - y) ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    nlinarith [sq_nonneg (y - 1), sq_nonneg (2 - y)]
  · rw [ψ0_eq_zero_of_not_mem hy]; norm_num

/-- Test function `f0(y) = exp(-i y² / 2) * ψ0(y) ∈ C_c(ℝ)`. -/
private noncomputable def f0 (y : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((y ^ 2 / 2 : ℝ) : ℂ)) * (ψ0 y : ℂ)

private lemma continuous_f0 : Continuous f0 :=
  (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_pow 2).div_const 2)))).mul
    (Complex.continuous_ofReal.comp continuous_ψ0)

private lemma hasCompactSupport_f0 : HasCompactSupport f0 := by
  refine HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (1 : ℝ) 2) isCompact_Icc
    fun y hy => ?_
  by_contra hnot
  apply hy
  simp [f0, ψ0_eq_zero_of_not_mem hnot]

private lemma norm_exp_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  have h : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_f0 (y : ℝ) : ‖f0 y‖ = ψ0 y := by
  rw [f0, norm_mul, norm_exp_neg_I_mul_ofReal, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (ψ0_nonneg y)]

/-- Completing the square for `e^{-i x y} cos((x + y)² / 2) e^{-i y² / 2}`. -/
private lemma complete_square_kernel (x y : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * ((α0 (x + y) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((y ^ 2 / 2 : ℝ) : ℂ)) =
    (1 / 2 : ℂ) * Complex.exp (Complex.I * ((x ^ 2 / 2 : ℝ) : ℂ)) +
    (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((x ^ 2 / 2 : ℝ) : ℂ)) *
      (Complex.exp (-2 * Complex.I * (x : ℂ) * (y : ℂ)) *
        Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ))) := by
  have hcos : ((α0 (x + y) : ℝ) : ℂ) =
      (Complex.exp (((x + y) ^ 2 / 2 : ℝ) * Complex.I) +
        Complex.exp (-(((x + y) ^ 2 / 2 : ℝ) * Complex.I))) / 2 := by
    rw [α0, Complex.ofReal_cos, Complex.cos]
    congr 1; congr 2; ring
  rw [hcos]
  have h1 : Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) *
      Complex.exp ((((x + y) ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-Complex.I * ((y ^ 2 / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((x ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) *
      Complex.exp (-((((x + y) ^ 2 / 2 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-Complex.I * ((y ^ 2 / 2 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((x ^ 2 / 2 : ℝ) : ℂ)) *
        (Complex.exp (-2 * Complex.I * (x : ℂ) * (y : ℂ)) *
          Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2

private lemma integral_poly_Icc :
    ∫ y in (1 : ℝ)..2, (y - 1) ^ 2 * (2 - y) ^ 2 = 1 / 30 := by
  let F : ℝ → ℝ := fun y => (y - 1) ^ 3 / 3 - (y - 1) ^ 4 / 2 + (y - 1) ^ 5 / 5
  have hderiv : ∀ y ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt F ((y - 1) ^ 2 * (2 - y) ^ 2) y := by
    intro y _
    have hsub : HasDerivAt (fun t : ℝ => t - 1) 1 y := (hasDerivAt_id y).sub_const 1
    have h3 : HasDerivAt (fun t : ℝ => (t - 1) ^ 3 / 3) ((y - 1) ^ 2) y :=
      eqDeriv ((hsub.pow 3).div_const 3) (by ring)
    have h4 : HasDerivAt (fun t : ℝ => (t - 1) ^ 4 / 2) (2 * (y - 1) ^ 3) y :=
      eqDeriv ((hsub.pow 4).div_const 2) (by ring)
    have h5 : HasDerivAt (fun t : ℝ => (t - 1) ^ 5 / 5) ((y - 1) ^ 4) y :=
      eqDeriv ((hsub.pow 5).div_const 5) (by ring)
    exact eqDeriv ((h3.sub h4).add h5) (by ring)
  have hint : IntervalIntegrable (fun y : ℝ => (y - 1) ^ 2 * (2 - y) ^ 2) volume 1 2 :=
    (((continuous_id.sub continuous_const).pow 2).mul
      ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable 1 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]; norm_num

private noncomputable def g0 (y : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ)) * (((y - 1) ^ 2 * (2 - y) ^ 2 : ℝ) : ℂ)

private noncomputable def g0' (y : ℝ) : ℂ :=
  (-2 * Complex.I * (y : ℂ)) * Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ)) *
      (((y - 1) ^ 2 * (2 - y) ^ 2 : ℝ) : ℂ) +
    Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ)) *
      (((2 * (y - 1) * (2 - y) ^ 2 - 2 * (y - 1) ^ 2 * (2 - y) : ℝ) : ℂ))

private lemma hasDerivAt_g0 (y : ℝ) : HasDerivAt g0 (g0' y) y := by
  have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
  have hsq : HasDerivAt (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ)) (2 * (y : ℂ)) y := by
    have h : (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ)) = fun t : ℝ => (t : ℂ) ^ 2 := by
      ext t; push_cast; rfl
    rw [h]
    exact eqDeriv (hcast.pow 2) (by ring)
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * ((t ^ 2 : ℝ) : ℂ)))
      ((-2 * Complex.I * (y : ℂ)) * Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ))) y := by
    have hmul : HasDerivAt (fun t : ℝ => -Complex.I * ((t ^ 2 : ℝ) : ℂ))
        (-2 * Complex.I * (y : ℂ)) y :=
      eqDeriv (hsq.const_mul (-Complex.I)) (by ring)
    exact eqDeriv hmul.cexp (by ring)
  have hpoly_real : HasDerivAt (fun t : ℝ => (t - 1) ^ 2 * (2 - t) ^ 2)
      (2 * (y - 1) * (2 - y) ^ 2 - 2 * (y - 1) ^ 2 * (2 - y)) y := by
    have ha : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) (2 * (y - 1)) y :=
      eqDeriv (((hasDerivAt_id y).sub_const 1).pow 2) (by dsimp; ring)
    have hb : HasDerivAt (fun t : ℝ => (2 - t) ^ 2) (-2 * (2 - y)) y :=
      eqDeriv (((hasDerivAt_id y).const_sub 2).pow 2) (by dsimp; ring)
    exact eqDeriv (ha.mul hb) (by ring)
  have hpoly : HasDerivAt (fun t : ℝ => (((t - 1) ^ 2 * (2 - t) ^ 2 : ℝ) : ℂ))
      (((2 * (y - 1) * (2 - y) ^ 2 - 2 * (y - 1) ^ 2 * (2 - y) : ℝ) : ℂ)) y :=
    hpoly_real.ofReal_comp
  exact hexp.mul hpoly

private lemma continuous_g0 : Continuous g0 := by
  unfold g0
  exact (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_pow 2)))).mul
    (Complex.continuous_ofReal.comp
      (((continuous_id.sub continuous_const).pow 2).mul
        ((continuous_const.sub continuous_id).pow 2)))

private lemma continuous_g0' : Continuous g0' := by
  unfold g0'
  have he : Continuous fun y : ℝ => Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_pow 2)))
  have h1 : Continuous fun y : ℝ => (-2 * Complex.I * (y : ℂ)) *
      Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ)) *
      (((y - 1) ^ 2 * (2 - y) ^ 2 : ℝ) : ℂ) :=
    ((continuous_const.mul Complex.continuous_ofReal).mul he).mul
      (Complex.continuous_ofReal.comp
        (((continuous_id.sub continuous_const).pow 2).mul
          ((continuous_const.sub continuous_id).pow 2)))
  have h2 : Continuous fun y : ℝ => Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ)) *
      (((2 * (y - 1) * (2 - y) ^ 2 - 2 * (y - 1) ^ 2 * (2 - y) : ℝ) : ℂ)) :=
    he.mul (Complex.continuous_ofReal.comp
      (((continuous_const.mul (continuous_id.sub continuous_const)).mul
          ((continuous_const.sub continuous_id).pow 2)).sub
        ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).mul
          (continuous_const.sub continuous_id))))
  exact h1.add h2

private lemma norm_g0'_le {y : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) 2) : ‖g0' y‖ ≤ 8 := by
  have hy1 : 0 ≤ y - 1 := sub_nonneg.mpr hy.1
  have hy2 : 0 ≤ 2 - y := sub_nonneg.mpr hy.2
  have hy1_le : y - 1 ≤ 1 := by linarith [hy.2]
  have hy2_le : 2 - y ≤ 1 := by linarith [hy.1]
  have hexp : ‖Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ))‖ = 1 :=
    norm_exp_neg_I_mul_ofReal (y ^ 2)
  have h1 : ‖(-2 * Complex.I * (y : ℂ)) * Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ)) *
      (((y - 1) ^ 2 * (2 - y) ^ 2 : ℝ) : ℂ)‖ ≤ 4 := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hexp, mul_one, norm_neg,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hy.1]),
      Real.norm_of_nonneg (by positivity)]
    have hprod : (y - 1) ^ 2 * (2 - y) ^ 2 ≤ 1 := by
      have ha : (y - 1) ^ 2 ≤ 1 := by nlinarith
      have hb : (2 - y) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (y - 1), sq_nonneg (2 - y)]
    nlinarith [hy.1, hy.2]
  have h2 : ‖Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ)) *
      (((2 * (y - 1) * (2 - y) ^ 2 - 2 * (y - 1) ^ 2 * (2 - y) : ℝ) : ℂ))‖ ≤ 4 := by
    rw [norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have ha : 0 ≤ 2 * (y - 1) * (2 - y) ^ 2 := by positivity
    have hb : 0 ≤ 2 * (y - 1) ^ 2 * (2 - y) := by positivity
    have ha_le : 2 * (y - 1) * (2 - y) ^ 2 ≤ 2 := by
      have : (2 - y) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hb_le : 2 * (y - 1) ^ 2 * (2 - y) ≤ 2 := by
      have : (y - 1) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    rw [abs_le]
    constructor <;> linarith
  calc ‖g0' y‖ ≤ _ := norm_add_le _ _
    _ ≤ 4 + 4 := add_le_add h1 h2
    _ = 8 := by norm_num

/-- Integration-by-parts decay bound: `‖∫_1^2 e^{-2 i x y} g0(y) dy‖ ≤ 4 / x` for `x > 0`. -/
private lemma norm_osc_integral_le {x : ℝ} (hx : 0 < x) :
    ‖∫ y in (1 : ℝ)..2, Complex.exp (-2 * Complex.I * (x : ℂ) * (y : ℂ)) * g0 y‖ ≤ 4 / x := by
  let u : ℝ → ℂ := fun y => Complex.exp (-2 * Complex.I * (x : ℂ) * (y : ℂ))
  have hu_norm : ∀ y : ℝ, ‖u y‖ = 1 := fun y => by
    have h : -2 * Complex.I * (x : ℂ) * (y : ℂ) = ((-2 * x * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [u, h, Complex.norm_exp_ofReal_mul_I]
  have hu_cont : Continuous u :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hu_deriv : ∀ y : ℝ, HasDerivAt u ((-2 * Complex.I * (x : ℂ)) * u y) y := by
    intro y
    have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => -2 * Complex.I * (x : ℂ) * (t : ℂ))
        (-2 * Complex.I * (x : ℂ)) y := by
      simpa using hcast.const_mul (-2 * Complex.I * (x : ℂ))
    simpa [u, mul_comm] using hlin.cexp
  have hprod_deriv : ∀ y ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun t => u t * g0 t)
        ((-2 * Complex.I * (x : ℂ)) * (u y * g0 y) + u y * g0' y) y := by
    intro y _
    exact eqDeriv ((hu_deriv y).mul (hasDerivAt_g0 y)) (by ring)
  have hint1 : IntervalIntegrable (fun y => (-2 * Complex.I * (x : ℂ)) * (u y * g0 y)) volume 1 2 :=
    (continuous_const.mul (hu_cont.mul continuous_g0)).intervalIntegrable 1 2
  have hint2 : IntervalIntegrable (fun y => u y * g0' y) volume 1 2 :=
    (hu_cont.mul continuous_g0').intervalIntegrable 1 2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hint1.add hint2)
  have hg1 : g0 1 = 0 := by simp [g0]
  have hg2 : g0 2 = 0 := by simp [g0]
  rw [hg1, hg2, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul] at hftc
  have heq : (-2 * Complex.I * (x : ℂ)) * (∫ y in (1 : ℝ)..2, u y * g0 y) =
      -(∫ y in (1 : ℝ)..2, u y * g0' y) := eq_neg_of_add_eq_zero_left hftc
  have hnorm_eq : (2 * x) * ‖∫ y in (1 : ℝ)..2, u y * g0 y‖ =
      ‖∫ y in (1 : ℝ)..2, u y * g0' y‖ := by
    have := congrArg norm heq
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_neg, Complex.norm_ofNat, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hx.le] at this
    exact this
  have hrhs : ‖∫ y in (1 : ℝ)..2, u y * g0' y‖ ≤ 8 := by
    have hle : ∀ y ∈ Set.uIoc (1 : ℝ) 2, ‖u y * g0' y‖ ≤ 8 := by
      intro y hy
      rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
      rw [norm_mul, hu_norm y, one_mul]
      exact norm_g0'_le ⟨hy.1.le, hy.2⟩
    calc ‖∫ y in (1 : ℝ)..2, u y * g0' y‖
        ≤ 8 * |2 - 1| := intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = 8 := by norm_num
  have hmul : (2 * x) * ‖∫ y in (1 : ℝ)..2, u y * g0 y‖ ≤ 8 := hnorm_eq ▸ hrhs
  rw [le_div_iff₀ hx]
  linarith

/-- Uniform lower bound `‖opT α0 f0 x‖ ≥ 1 / 120` for all `x ≥ 240`. -/
private lemma norm_opT_ge {x : ℝ} (hx : 240 ≤ x) : 1 / 120 ≤ ‖opT α0 f0 x‖ := by
  have hxpos : 0 < x := by linarith
  have hsupp : ∀ y ∈ (Set.Icc (1 : ℝ) 2)ᶜ,
      Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * ((α0 (x + y) : ℝ) : ℂ) * f0 y = 0 := by
    intro y hy
    simp [f0, ψ0_eq_zero_of_not_mem hy]
  have hop : opT α0 f0 x =
      ∫ y in (1 : ℝ)..2,
        Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * ((α0 (x + y) : ℝ) : ℂ) * f0 y := by
    unfold opT
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have hcongr : Set.EqOn
      (fun y : ℝ => Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * ((α0 (x + y) : ℝ) : ℂ) * f0 y)
      (fun y : ℝ =>
        (1 / 2 : ℂ) * Complex.exp (Complex.I * ((x ^ 2 / 2 : ℝ) : ℂ)) *
          (((y - 1) ^ 2 * (2 - y) ^ 2 : ℝ) : ℂ) +
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((x ^ 2 / 2 : ℝ) : ℂ)) *
          (Complex.exp (-2 * Complex.I * (x : ℂ) * (y : ℂ)) * g0 y))
      (Set.uIcc (1 : ℝ) 2) := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
    simp only [f0, ψ0_eq_on_Icc hy, g0]
    have hsq := complete_square_kernel x y
    calc Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * ((α0 (x + y) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * ((y ^ 2 / 2 : ℝ) : ℂ)) *
              (((y - 1) ^ 2 * (2 - y) ^ 2 : ℝ) : ℂ))
        = (Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * ((α0 (x + y) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((y ^ 2 / 2 : ℝ) : ℂ))) *
            (((y - 1) ^ 2 * (2 - y) ^ 2 : ℝ) : ℂ) := by ring
      _ = _ := by rw [hsq]; ring
  rw [hop, intervalIntegral.integral_congr hcongr]
  have hint_a : IntervalIntegrable
      (fun y : ℝ => (1 / 2 : ℂ) * Complex.exp (Complex.I * ((x ^ 2 / 2 : ℝ) : ℂ)) *
        (((y - 1) ^ 2 * (2 - y) ^ 2 : ℝ) : ℂ)) volume 1 2 :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (((continuous_id.sub continuous_const).pow 2).mul
        ((continuous_const.sub continuous_id).pow 2)))).intervalIntegrable 1 2
  have hint_b : IntervalIntegrable
      (fun y : ℝ => (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((x ^ 2 / 2 : ℝ) : ℂ)) *
        (Complex.exp (-2 * Complex.I * (x : ℂ) * (y : ℂ)) * g0 y)) volume 1 2 :=
    (continuous_const.mul
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        continuous_g0)).intervalIntegrable 1 2
  rw [intervalIntegral.integral_add hint_a hint_b,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, integral_poly_Icc]
  set A : ℂ := (1 / 2 : ℂ) * Complex.exp (Complex.I * ((x ^ 2 / 2 : ℝ) : ℂ)) * ((1 / 30 : ℝ) : ℂ)
  set B : ℂ := (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((x ^ 2 / 2 : ℝ) : ℂ)) *
    (∫ y in (1 : ℝ)..2, Complex.exp (-2 * Complex.I * (x : ℂ) * (y : ℂ)) * g0 y)
  have hA : ‖A‖ = 1 / 60 := by
    simp only [A, norm_mul, norm_exp_I_mul_ofReal, mul_one, Complex.norm_real]
    norm_num
  have hB : ‖B‖ ≤ 1 / 120 := by
    have hosc := norm_osc_integral_le hxpos
    have hdiv : 4 / x ≤ 1 / 60 := by rw [div_le_div_iff₀ hxpos (by norm_num)]; linarith
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    calc ‖B‖ = (1 / 2 : ℝ) * ‖∫ y in (1 : ℝ)..2,
              Complex.exp (-2 * Complex.I * (x : ℂ) * (y : ℂ)) * g0 y‖ := by
            simp only [B, norm_mul, h12, norm_exp_neg_I_mul_ofReal, mul_one]
      _ ≤ (1 / 2 : ℝ) * (1 / 60) := mul_le_mul_of_nonneg_left (hosc.trans hdiv) (by norm_num)
      _ = 1 / 120 := by norm_num
  have htri : ‖A‖ ≤ ‖A + B‖ + ‖B‖ := by
    calc ‖A‖ = ‖(A + B) - B‖ := by congr 1; ring
      _ ≤ ‖A + B‖ + ‖B‖ := norm_sub_le (A + B) B
  linarith

/-- Explicit finite bound for the weighted `L²` norm of `f0` at `(p = 2, b = 1/4)`. -/
private lemma lintegral_f0_le :
    ∫⁻ y : ℝ, ENNReal.ofReal (‖f0 y‖ ^ (2 : ℝ) * |y| ^ ((1 / 4 : ℝ) * 2)) ≤ ENNReal.ofReal 2 := by
  have hle : ∀ y : ℝ,
      ENNReal.ofReal (‖f0 y‖ ^ (2 : ℝ) * |y| ^ ((1 / 4 : ℝ) * 2)) ≤
        (Set.Icc (1 : ℝ) 2).indicator (fun _ => ENNReal.ofReal 2) y := by
    intro y
    by_cases hy : y ∈ Set.Icc (1 : ℝ) 2
    · rw [Set.indicator_of_mem hy]
      apply ENNReal.ofReal_le_ofReal
      rw [norm_f0]
      have hψ1 : ψ0 y ^ (2 : ℝ) ≤ 1 := by
        calc ψ0 y ^ (2 : ℝ) ≤ (1 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow (ψ0_nonneg y) (ψ0_le_one y) (by norm_num)
          _ = 1 := Real.one_rpow 2
      have hy_abs : |y| = y := abs_of_nonneg (by linarith [hy.1])
      have hy_rpow : |y| ^ ((1 / 4 : ℝ) * 2) ≤ 2 := by
        rw [hy_abs]
        have hexp : (1 / 4 : ℝ) * 2 = 1 / 2 := by norm_num
        rw [hexp]
        calc y ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by linarith [hy.1]) hy.2 (by norm_num)
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hnn2 : 0 ≤ |y| ^ ((1 / 4 : ℝ) * 2) := Real.rpow_nonneg (abs_nonneg y) _
      calc ψ0 y ^ (2 : ℝ) * |y| ^ ((1 / 4 : ℝ) * 2)
          ≤ 1 * 2 := mul_le_mul hψ1 hy_rpow hnn2 zero_le_one
        _ = 2 := by norm_num
    · rw [Set.indicator_of_notMem hy, norm_f0, ψ0_eq_zero_of_not_mem hy]
      simp [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  calc ∫⁻ y : ℝ, ENNReal.ofReal (‖f0 y‖ ^ (2 : ℝ) * |y| ^ ((1 / 4 : ℝ) * 2))
      ≤ ∫⁻ y : ℝ, (Set.Icc (1 : ℝ) 2).indicator (fun _ => ENNReal.ofReal 2) y :=
        lintegral_mono hle
    _ = ∫⁻ _ in Set.Icc (1 : ℝ) 2, ENNReal.ofReal 2 :=
        lintegral_indicator measurableSet_Icc _
    _ = ENNReal.ofReal 2 * volume (Set.Icc (1 : ℝ) 2) := setLIntegral_const _ _
    _ = ENNReal.ofReal 2 := by
        rw [Real.volume_Icc]
        norm_num

end MO210817Proof

open MeasureTheory OMA.S_mo_210817 MO210817Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210817.main) := by
  intro hmain
  obtain ⟨C, hC_nn, hC⟩ :=
    hmain 2 2 (1 / 4) (-1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) α0 memLp_α0
  have hbound := hC f0 continuous_f0 hasCompactSupport_f0
  have hrhs_le : ENNReal.ofReal C *
      (∫⁻ y : ℝ, ENNReal.ofReal (‖f0 y‖ ^ (2 : ℝ) * |y| ^ ((1 / 4 : ℝ) * 2))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (2 * C) := by
    have hrpow : (∫⁻ y : ℝ, ENNReal.ofReal (‖f0 y‖ ^ (2 : ℝ) * |y| ^ ((1 / 4 : ℝ) * 2))) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal 2 := by
      calc _ ≤ (ENNReal.ofReal 2) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow lintegral_f0_le (by norm_num)
        _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ)) := ENNReal.ofReal_rpow_of_pos (by norm_num)
        _ ≤ ENNReal.ofReal 2 := by
            apply ENNReal.ofReal_le_ofReal
            calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    calc ENNReal.ofReal C *
            (∫⁻ y : ℝ, ENNReal.ofReal (‖f0 y‖ ^ (2 : ℝ) * |y| ^ ((1 / 4 : ℝ) * 2))) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal C * ENNReal.ofReal 2 := by gcongr
      _ = ENNReal.ofReal (C * 2) := (ENNReal.ofReal_mul hC_nn).symm
      _ = ENNReal.ofReal (2 * C) := by ring_nf
  have hsq : ∫⁻ x : ℝ, ENNReal.ofReal (‖opT α0 f0 x‖ ^ (2 : ℝ) * |x| ^ ((-1 / 4 : ℝ) * 2)) ≤
      ENNReal.ofReal ((2 * C) ^ 2) := by
    have h1 := ENNReal.rpow_le_rpow (hbound.trans hrhs_le) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h1
    calc ∫⁻ x : ℝ, ENNReal.ofReal (‖opT α0 f0 x‖ ^ (2 : ℝ) * |x| ^ ((-1 / 4 : ℝ) * 2))
        ≤ (ENNReal.ofReal (2 * C)) ^ (2 : ℝ) := h1
      _ = ENNReal.ofReal ((2 * C) ^ (2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by linarith) (by norm_num)
      _ = ENNReal.ofReal ((2 * C) ^ 2) := by rw [Real.rpow_two]
  -- Lower bound on `[240, L]` with sufficiently large `L`:
  let R : ℝ := 240
  let M : ℝ := 2 * 14400 * ((2 * C) ^ 2 + 1)
  let L : ℝ := max (2 * R) (M ^ 2 + 1)
  have hM_pos : 0 < M := by positivity
  have hL_ge_2R : 2 * R ≤ L := le_max_left _ _
  have hL_gt_M2 : M ^ 2 < L := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hR_le_L : R ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsqrtL_gt : M < Real.sqrt L := by
    rw [← Real.sqrt_sq hM_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg M) hL_gt_M2
  have hlow_pt : ∀ x ∈ Set.Icc R L,
      ENNReal.ofReal ((1 / 14400 : ℝ) * (Real.sqrt L)⁻¹) ≤
        ENNReal.ofReal (‖opT α0 f0 x‖ ^ (2 : ℝ) * |x| ^ ((-1 / 4 : ℝ) * 2)) := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have hxpos : 0 < x := by linarith [hx.1]
    have hT : 1 / 120 ≤ ‖opT α0 f0 x‖ := norm_opT_ge hx.1
    have hT2 : (1 / 14400 : ℝ) ≤ ‖opT α0 f0 x‖ ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    have hx_rpow : (Real.sqrt L)⁻¹ ≤ |x| ^ ((-1 / 4 : ℝ) * 2) := by
      rw [abs_of_pos hxpos, show (-1 / 4 : ℝ) * 2 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg hxpos.le, ← Real.sqrt_eq_rpow]
      exact inv_anti₀ (Real.sqrt_pos.mpr hxpos) (Real.sqrt_le_sqrt hx.2)
    exact mul_le_mul hT2 hx_rpow (inv_nonneg.mpr hsqrtL_pos.le) (by positivity)
  have hlow_int : ENNReal.ofReal ((1 / 14400 : ℝ) * (Real.sqrt L)⁻¹ * (L - R)) ≤
      ∫⁻ x : ℝ, ENNReal.ofReal (‖opT α0 f0 x‖ ^ (2 : ℝ) * |x| ^ ((-1 / 4 : ℝ) * 2)) := by
    calc ENNReal.ofReal ((1 / 14400 : ℝ) * (Real.sqrt L)⁻¹ * (L - R))
        = ENNReal.ofReal ((1 / 14400 : ℝ) * (Real.sqrt L)⁻¹) * ENNReal.ofReal (L - R) :=
            ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal ((1 / 14400 : ℝ) * (Real.sqrt L)⁻¹) * volume (Set.Icc R L) := by
            rw [Real.volume_Icc]
      _ = ∫⁻ _ in Set.Icc R L, ENNReal.ofReal ((1 / 14400 : ℝ) * (Real.sqrt L)⁻¹) :=
            (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in Set.Icc R L,
            ENNReal.ofReal (‖opT α0 f0 x‖ ^ (2 : ℝ) * |x| ^ ((-1 / 4 : ℝ) * 2)) :=
            setLIntegral_mono' measurableSet_Icc hlow_pt
      _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (‖opT α0 f0 x‖ ^ (2 : ℝ) * |x| ^ ((-1 / 4 : ℝ) * 2)) :=
            setLIntegral_le_lintegral _ _
  have hineq : (1 / 14400 : ℝ) * (Real.sqrt L)⁻¹ * (L - R) ≤ (2 * C) ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp (hlow_int.trans hsq)
  have hbig : (2 * C) ^ 2 + 1 < (1 / 14400 : ℝ) * (Real.sqrt L)⁻¹ * (L - R) := by
    have hLR : L / 2 ≤ L - R := by linarith
    have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    have hstep : (1 / 14400 : ℝ) * (Real.sqrt L)⁻¹ * (L / 2) = Real.sqrt L / (2 * 14400) := by
      calc (1 / 14400 : ℝ) * (Real.sqrt L)⁻¹ * (L / 2)
          = (1 / 14400 : ℝ) * (Real.sqrt L)⁻¹ * (Real.sqrt L * Real.sqrt L / 2) := by rw [hsqL]
        _ = Real.sqrt L / (2 * 14400) := by field_simp [hsqrtL_pos.ne']
    have hmono : (1 / 14400 : ℝ) * (Real.sqrt L)⁻¹ * (L / 2) ≤
        (1 / 14400 : ℝ) * (Real.sqrt L)⁻¹ * (L - R) :=
      mul_le_mul_of_nonneg_left hLR (by positivity)
    have hgt : (2 * C) ^ 2 + 1 < Real.sqrt L / (2 * 14400) := by
      rw [lt_div_iff₀ (by norm_num)]
      linarith [hsqrtL_gt]
    linarith
  linarith
