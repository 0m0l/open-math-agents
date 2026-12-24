import OMAStatements.S_oeis_a076823
import Mathlib

-- Problem: OEIS A076823. The skew Hilbert matrix of Preissmann and Montgomery.
-- Credit: @yxchen-leo with Codex (GPT-6)
-- Based on the reduction, Rayleigh principle and Fourier identities of @dzako,
-- upstream PR 275806 at 954eba6b63e20b3f3aa5f74519ea4249cc57ac97 (Apache 2.0).
-- Adapted here to use within one independent proof of the original statement.
-- See also @nixhound, desk note 1216266, for an earlier order bound.

noncomputable section
namespace HilbertEdge
open OMA.S_oeis_a076823 Filter Asymptotics
open scoped InnerProductSpace Topology ComplexConjugate
/-- Rayleigh's principle applied after multiplication by i. -/
def H1 : Prop := ∀ (R : ℕ) (M : ℝ), 0 ≤ M →
    (normT R ≤ M ↔ ∀ x : EuclideanSpace ℂ (Fin R),
      |(⟪x, Complex.I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R) x)⟫_ℂ).re| ≤ M * ‖x‖^2)

/-- The centered sawtooth quadratic form. -/
def H2 : Prop := ∀ (R : ℕ) (x : EuclideanSpace ℂ (Fin R)),
    (⟪x, Complex.I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R) x)⟫_ℂ).re =
    ((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi))

/-- Uniform estimate on both edges by reflection. -/
def H3 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
    ∀ x : EuclideanSpace ℂ (Fin R),
    |((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi))| ≤
      (Real.pi - (1-ε) * (2 / Real.pi * Real.log (R : ℝ) / R)) * ‖x‖^2

/-- Trial polynomials concentrated at the lower end of the interval. -/
def H4 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
    ∃ x : EuclideanSpace ℂ (Fin R), ‖x‖ = 1 ∧
    Real.pi - (1+ε) * (2 / Real.pi * Real.log (R : ℝ) / R) ≤
    ((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi))

theorem finish : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a076823.main := by
  intro ray four bound trial
  refine ⟨2 / Real.pi,by positivity,isEquivalent_of_tendsto_one ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/2 := by positivity
  filter_upwards [bound _ hp,trial _ hp,eventually_gt_atTop 1] with R b t hr
  obtain ⟨x,hx,est⟩ := t
  let z := (2 / Real.pi * Real.log (R : ℝ) / R)
  have hz : 0 < z := by
    have := Real.log_pos (show 1 < (R:ℝ) by exact_mod_cast hr)
    unfold z
    positivity
  have nn : 0 ≤ normT R := norm_nonneg _
  have aux := b x
  rw [hx,one_pow,mul_one] at aux
  have high : normT R ≤ Real.pi - (1-ε/2) * z := by
    apply (ray R _ ((abs_nonneg _).trans aux)).mpr
    intro v
    rw [four]
    exact b v
  have low : Real.pi - (1+ε/2) * z ≤ normT R := by
    have le := (ray R _ nn).mp le_rfl x
    rw [hx,one_pow,mul_one,four] at le
    exact est.trans ((le_abs_self _).trans le)
  change dist ((Real.pi - normT R) / z) 1 < ε
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hz]
    nlinarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hz]
    nlinarith

section Spectral
open Complex


theorem step1 : H1 := by
  intro R M hM
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R)
  let A := I • L
  have herm : (I • T R).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    by_cases h : i = j
    · simp [T,h]
    · simp [T,h,Ne.symm h]
      rw [← neg_sub (i.val:ℂ) (j.val:ℂ), inv_neg, mul_neg,neg_neg]
  have adj : IsSelfAdjoint A := by
    have e : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (I • T R) = A := map_smul _ _ _
    rw [← e]
    exact (Matrix.isHermitian_iff_isSelfAdjoint.mp herm).map _
  have norm : normT R = ‖A‖ := by simp [A,L,normT,norm_smul]
  rw [norm]
  have equal (x : EuclideanSpace ℂ (Fin R)) : A.rayleighQuotient x =
      (⟪x, Complex.I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R) x)⟫_ℂ).re / ‖x‖^2 := by
    unfold ContinuousLinearMap.rayleighQuotient
    rw [ContinuousLinearMap.reApplyInnerSelf_apply,inner_re_symm]
    rfl
  constructor
  · intro hn x
    by_cases hx : x = 0
    · simp [hx]
    have := (A.rayleighQuotient_le_norm x).trans hn
    rw [equal,abs_div,abs_sq] at this
    exact (div_le_iff₀ (by positivity)).mp this
  · intro h
    rw [A.norm_eq_iSup_rayleighQuotient adj.isSymmetric]
    apply ciSup_le
    intro x
    by_cases hx : x = 0
    · simpa [hx] using hM
    rw [equal,abs_div,abs_sq]
    exact (div_le_iff₀ (by positivity)).mpr (h x)


private theorem moment (R : ℕ) (j k : Fin R) :
    (∫ t : ℝ in 0..2 * Real.pi, ((Real.pi:ℂ) - t) *
      exp (((j.val:ℂ) - k.val) * I * t)) = (2 * Real.pi:ℂ) * (I * T R j k) := by
  by_cases e : j = k
  · subst k
    simp only [sub_self,zero_mul,exp_zero,mul_one,T,ite_true,mul_zero]
    rw [intervalIntegral.integral_sub
      (by exact continuous_const.intervalIntegrable _ _)
      (by exact continuous_ofReal.intervalIntegrable _ _),intervalIntegral.integral_const,
      intervalIntegral.integral_ofReal,integral_id]
    simp [real_smul]
    ring
  let c : ℂ := ((j.val:ℂ) - k.val) * I
  have ne : (j.val:ℂ) - k.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne e)
  have hc : c ≠ 0 := mul_ne_zero ne I_ne_zero
  have period : exp (c * ↑(2*Real.pi:ℝ)) = 1 := by
    push_cast
    rw [show c * (2 * (Real.pi:ℂ)) =
        j.val * (2 * Real.pi * I) - k.val * (2 * Real.pi * I) by unfold c; ring,
      exp_sub, exp_nat_mul,exp_nat_mul,exp_two_pi_mul_I]
    simp
  let F (t : ℝ) := (((Real.pi:ℂ) - t) / c + (c^2)⁻¹) * exp (c*t)
  have deriv (t : ℝ) : HasDerivAt F (((Real.pi:ℂ) - t) * exp (c*t)) t := by
    have d := ((((hasDerivAt_const t (Real.pi:ℂ)).sub
      (ofRealCLM.hasDerivAt)).div_const c).add_const ((c^2)⁻¹)).mul
      ((ofRealCLM.hasDerivAt.const_mul c).cexp)
    convert d using 1 <;> try rfl
    simp
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold F
  rw [period,T,if_neg e]
  simp
  unfold c
  field_simp
  ring_nf
  simp [I_sq]

private theorem integral (R : ℕ) (x : EuclideanSpace ℂ (Fin R)) :
    (↑(∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * exp (-(j.val : ℂ) * I * t)‖^2) : ℂ) =
    (2 * Real.pi:ℂ) * ⟪x, I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R) x)⟫_ℂ := by
  let f (j k : Fin R) (t : ℝ) :=
    (conj (x j) * x k) * (((Real.pi:ℂ) - t) *
      exp (((j.val:ℂ) - k.val) * I * t))
  have eq (t : ℝ) :
      (((Real.pi - t) * ‖∑ j : Fin R, x j * exp (-(j.val : ℂ) * I * t)‖^2 : ℝ) : ℂ) =
        ∑ j, ∑ k, f j k t := by
    rw [ofReal_mul,ofReal_pow,← conj_mul',map_sum,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold f
    rw [map_mul,← exp_conj]
    simp only [map_mul,map_neg,conj_I,conj_ofReal,conj_natCast,ofReal_sub]
    rw [show ((j.val:ℂ) - k.val) * I * t = (-j.val:ℂ) * -I * t + (-k.val:ℂ) * I * t by ring,
      exp_add]
    ring
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum (by
    intro j _; exact Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
  rw [inner_smul_right,EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM]
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_def,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_finsetSum (by
    intro k _; exact Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold f
  rw [intervalIntegral.integral_const_mul,moment]
  ring

theorem step2 : H2 := by
  intro R x
  have eq := congrArg Complex.re (integral R x)
  apply (eq_div_iff (by positivity : 2 * Real.pi ≠ 0)).mpr
  rw [mul_comm]
  symm
  norm_num [mul_re,mul_im] at eq ⊢
  exact eq
end Spectral


open Complex MeasureTheory intervalIntegral
open scoped Real
abbrev Vec (R : ℕ) := EuclideanSpace ℂ (Fin R)
variable {R : ℕ}

/-- The uncentered trigonometric polynomial. -/
abbrev P (x : Vec R) (t : ℝ) : ℂ :=
  ∑ j : Fin R, x j * exp (-(j.val:ℂ) * I * t)

abbrev density (x : Vec R) (t : ℝ) : ℝ := ‖P x t‖ ^ 2
def loss (x : Vec R) : ℝ := ∫ t in 0..2*π, t * density x t
def gain (x : Vec R) : ℝ := (∫ t in 0..2*π, (π-t) * density x t) / (2*π)

theorem cP (x : Vec R) : Continuous (P x) := by unfold P; fun_prop
theorem cdens (x : Vec R) : Continuous (density x) := by unfold density; fun_prop
theorem dens_nn (x : Vec R) (t : ℝ) : 0 ≤ density x t := sq_nonneg _
theorem dens_int (x : Vec R) (a b : ℝ) : IntervalIntegrable (density x) volume a b :=
  (cdens x).intervalIntegrable _ _
theorem loss_int (x : Vec R) (a b : ℝ) :
    IntervalIntegrable (fun t => t * density x t) volume a b :=
  (continuous_id.mul (cdens x)).intervalIntegrable _ _

private theorem orth (j k : Fin R) :
    (∫ t : ℝ in 0..2*π, exp (((j.val:ℂ) - k.val) * I * t)) =
      if k = j then (2 * π:ℂ) else 0 := by
  by_cases e : k = j
  · subst k
    simp [real_smul]
  rw [if_neg e]
  let c : ℂ := ((j.val:ℂ) - k.val) * I
  have ne : (j.val:ℂ) - k.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne (Ne.symm e))
  have hc : c ≠ 0 := mul_ne_zero ne I_ne_zero
  have period : exp (c * ↑(2*π:ℝ)) = 1 := by
    push_cast
    rw [show c * (2 * (π:ℂ)) =
        j.val * (2 * π * I) - k.val * (2 * π * I) by unfold c; ring,
      exp_sub, exp_nat_mul,exp_nat_mul,exp_two_pi_mul_I]
    simp
  have d (t : ℝ) : HasDerivAt (fun t : ℝ => exp (c*t) / c) (exp (c*t)) t := by
    convert ((ofRealCLM.hasDerivAt.const_mul c).cexp.div_const c) using 1 <;> try rfl
    simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [period]
  simp

theorem parseval (x : Vec R) : (∫ t in 0..2*π, density x t) = 2*π * ‖x‖^2 := by
  apply ofReal_injective
  let f (j k : Fin R) (t : ℝ) :=
    (conj (x j) * x k) * exp (((j.val:ℂ) - k.val) * I * t)
  have eq (t : ℝ) : (↑(density x t):ℂ) = ∑ j, ∑ k, f j k t := by
    unfold density P
    rw [ofReal_pow,← conj_mul',map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold f
    rw [map_mul,← exp_conj]
    simp only [map_mul,map_neg,conj_I,conj_ofReal,conj_natCast]
    rw [show ((j.val:ℂ) - k.val) * I * t = (-j.val:ℂ) * -I * t + (-k.val:ℂ) * I * t by ring,
      exp_add]
    ring
  rw [← intervalIntegral.integral_ofReal,EuclideanSpace.norm_sq_eq,ofReal_mul,
    ofReal_sum,Finset.mul_sum]
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum (by
    intro j _; exact Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_finsetSum (by
    intro k _; exact Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
  simp only [f,intervalIntegral.integral_const_mul,orth,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,conj_mul',ofReal_pow]
  push_cast
  ring

theorem gain_eq (x : Vec R) : gain x = π * ‖x‖^2 - loss x / (2 * π) := by
  unfold gain loss
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub ((dens_int x _ _).const_mul _) (loss_int x _ _),
    intervalIntegral.integral_const_mul,parseval]
  field_simp

theorem periodic (x : Vec R) (t : ℝ) : P x (t+2*π) = P x t := by
  unfold P
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  rw [show -(j.val:ℂ) * I * (t+2*π) =
    -(j.val:ℂ) * I * t - j.val * (2*π*I) by ring,
    exp_sub,exp_nat_mul,exp_two_pi_mul_I]
  simp

theorem dens_shift (x : Vec R) (t : ℝ) : density x (t+2*π) = density x t := by
  simp only [density,periodic]

theorem flipped_integral (x : Vec R) :
    (∫ t in π..2*π, density x t) = (∫ t in 0..π, density x (-t)) := by
  have he (t : ℝ) : density x (-t) = density x (2*π-t) := by
    rw [← dens_shift x (-t), show -t+2*π = 2*π-t by ring]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_sub_left,sub_zero,show 2*π-π = π by ring]

theorem flip_vec (x : Vec R) : ∃ y : Vec R, ‖y‖ = ‖x‖ ∧ gain y = -gain x := by
  let y : Vec R := WithLp.toLp 2 (fun j => conj (x j))
  refine ⟨y,?_,?_⟩
  · simp [y,EuclideanSpace.norm_eq]
  have he (t : ℝ) : P y t = conj (P x (2*π-t)) := by
    rw [show 2*π-t = -t+2*π by ring,periodic]
    unfold P
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,← exp_conj]
    simp [y]
  let f (t : ℝ) := (π-t) * density x t
  have eq (t : ℝ) : (π-t)*density y t = -(f (2*π-t)) := by
    unfold f density
    rw [he,norm_conj]
    ring
  unfold gain
  simp_rw [eq]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left,
    sub_zero,sub_self,neg_div]

theorem unit_gain (x : Vec R) (hx : x ≠ 0) :
    ∃ y : Vec R, ‖y‖ = 1 ∧ gain y = gain x / ‖x‖^2 := by
  let c : ℂ := (↑‖x‖)⁻¹
  have eq : ‖c‖ = ‖x‖⁻¹ := by simp [c]
  refine ⟨c • x,?_,?_⟩
  · rw [norm_smul,eq,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have he (t : ℝ) : (π-t) * density (c • x) t = (‖x‖^2)⁻¹ * ((π-t) * density x t) := by
    have hp : P (c • x) t = c * P x t := by
      simp [P,PiLp.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
    unfold density
    rw [hp,norm_mul,eq,mul_pow,inv_pow]
    ring
  unfold gain
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem gain_bound {A : ℝ} (h : ∀ x : Vec R, ‖x‖ = 1 → A * (2 * π) ≤ loss x)
    (x : Vec R) : |gain x| ≤ (π-A)*‖x‖^2 := by
  have hu (u : Vec R) (hu : ‖u‖ = 1) : gain u ≤ π-A := by
    rw [gain_eq,hu,one_pow,mul_one]
    exact sub_le_sub_left ((le_div_iff₀ (by positivity)).mpr (h u hu)) _
  by_cases hx : x = 0
  · simp [hx,gain,density,P]
  obtain ⟨v,hv,eq⟩ := unit_gain x hx
  obtain ⟨w,hw,ew⟩ := flip_vec v
  have h1 := hu v hv
  have h2 := hu w (hw.trans hv)
  rw [ew] at h2
  have hh := abs_le'.mpr ⟨h1,h2⟩
  rw [eq,abs_div,abs_sq] at hh
  exact (div_le_iff₀ (by have := norm_pos_iff.mpr hx; positivity)).mp hh

/-! A one-sided average at a sub-wavelength scale. -/
def mult (h : ℝ) (j : ℕ) : ℂ :=
  (∫ s : ℝ in 0..h, exp (j*I*s)) / h

def whole (x : Vec R) (h : ℝ) (z : ℂ) : ℂ :=
  ∑ j : Fin R, x j * mult h j * exp (((R:ℂ)/2 - j.val)*I*z)

theorem whole_diff (x : Vec R) (h : ℝ) : Differentiable ℂ (whole x h) := by
  unfold whole
  fun_prop

theorem ell1 {x : Vec R} (hx : ‖x‖ = 1) : ∑ j, ‖x j‖ ≤ √(R:ℝ) := by
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin R))
    (fun _ => (1:ℝ)) (fun j => ‖x j‖)
  simpa [← EuclideanSpace.norm_sq_eq,hx] using h

theorem mult_le {h : ℝ} (hh : 0 < h) (j : ℕ) : ‖mult h j‖ ≤ 1 := by
  unfold mult
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,div_le_iff₀ hh,one_mul]
  have e (s : ℝ) (_ : s ∈ Set.uIoc 0 h) : ‖exp (j*I*s)‖ ≤ 1 := by
    simp [Complex.norm_exp,mul_re,mul_im]
  simpa [abs_of_pos hh] using norm_integral_le_of_norm_le_const e

theorem mult_close {h : ℝ} (hh : 0 < h) (hR : R*h ≤ 1) (j : Fin R) :
    ‖1 - mult h j‖ ≤ 2 * R * h := by
  have e (s : ℝ) (hs : s ∈ Set.uIoc 0 h) :
      ‖1 - exp (j.val * I * s)‖ ≤ 2 * R * h := by
    rw [Set.uIoc_of_le hh.le] at hs
    have b : ‖(j.val:ℂ) * I * s‖ ≤ R*h := by
      simp only [norm_mul,norm_natCast,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hs.1]
      exact mul_le_mul (by exact_mod_cast j.isLt.le) hs.2 hs.1.le (by positivity)
    rw [norm_sub_rev]
    exact (norm_exp_sub_one_le (b.trans hR)).trans (by linarith)
  have b := norm_integral_le_of_norm_le_const e
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const,
    sub_zero,real_smul,mul_one,abs_of_pos hh] at b
  unfold mult
  rw [← div_self (ofReal_ne_zero.mpr hh.ne'),← sub_div,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,div_le_iff₀ hh]
  exact b

theorem whole_growth {x : Vec R} (hx : ‖x‖ = 1) {h : ℝ} (hh : 0 < h) (z : ℂ) :
    ‖whole x h z‖ ≤ √(R:ℝ) * Real.exp (R/2 * |z.im|) := by
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (ell1 hx) (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul,norm_mul,norm_exp]
  refine mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (mult_le hh _))
    (Real.exp_le_exp.mpr ?_) (by positivity) (norm_nonneg _)
  have hj : (j.val:ℝ) ≤ R := by exact_mod_cast j.isLt.le
  have hj0 : 0 ≤ (j.val:ℝ) := by positivity
  have b : |(j.val:ℝ) - R/2| ≤ R/2 := abs_le.mpr (by constructor <;> linarith)
  calc
    _ = ((j.val:ℝ)-R/2) * z.im := by norm_num [mul_re,mul_im,div_ofNat_re,div_ofNat_im]; ring
    _ ≤ _ := (le_abs_self _).trans (by rw [abs_mul]; gcongr)

theorem whole_eq (x : Vec R) (h t : ℝ) :
    ‖whole x h t‖ = ‖∑ j : Fin R, x j * exp (-(j.val:ℂ)*I*t) * mult h j‖ := by
  let u := exp ((R:ℂ)/2*I*t)
  have hu : ‖u‖ = 1 := by norm_num [u,Complex.norm_exp,mul_re,mul_im,div_ofNat_re,div_ofNat_im]
  conv_rhs => rw [← one_mul ‖_‖, ← hu, ← norm_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show ((R:ℂ)/2 - j.val)*I*t = (R:ℂ)/2*I*t + -(j.val:ℂ)*I*t by ring,exp_add]
  unfold u
  ring

theorem whole_close {x : Vec R} (hx : ‖x‖ = 1) {h : ℝ} (hh : 0 < h) (hR : R*h ≤ 1)
    (t : ℝ) : ‖P x t‖ ≤ ‖whole x h t‖ + √(R:ℝ) * (2*R*h) := by
  rw [whole_eq,add_comm]
  apply sub_le_iff_le_add.mp
  refine (norm_sub_norm_le _ _).trans ?_
  unfold P
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (ell1 hx) (by positivity : 0 ≤ 2*(R:ℝ)*h))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_one_sub,norm_mul,norm_mul,norm_exp,
    show (-(j.val:ℂ)*I*t).re = 0 by simp [mul_re,mul_im],Real.exp_zero,mul_one]
  exact mul_le_mul_of_nonneg_left (mult_close hh hR j) (norm_nonneg _)

theorem whole_mean (x : Vec R) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ‖whole x h t‖ = ‖∫ s in 0..h, P x (t-s)‖ / h := by
  rw [whole_eq]
  have he : (∑ j : Fin R, x j * exp (-(j.val:ℂ)*I*t) * mult h j) =
      (∫ s in 0..h, P x (t-s)) / (h:ℂ) := by
    unfold mult P
    simp_rw [← mul_div_assoc,← intervalIntegral.integral_const_mul]
    rw [← Finset.sum_div,← intervalIntegral.integral_finsetSum
      (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc,← exp_add,ofReal_sub]
    congr 2
    ring
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]

theorem whole_left {x : Vec R} {h t T : ℝ} (hh : 0 < h) (ha : -π ≤ t-h) (hb : t ≤ 0)
    (hl : loss x ≤ T * (2*π)) :
    ‖whole x h t‖ ≤ 1 + 2*T/h := by
  have htail : (∫ u in π..2*π, density x u) ≤ 2*T := by
    apply le_of_mul_le_mul_left _ Real.pi_pos
    rw [← intervalIntegral.integral_const_mul,show π*(2*T)=T*(2*π) by ring]
    refine (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((dens_int x _ _).const_mul _) (loss_int x _ _)
      (fun u hu => mul_le_mul_of_nonneg_right hu.1 (dens_nn x u))).trans ?_
    apply le_trans _ hl
    rw [loss,← intervalIntegral.integral_add_adjacent_intervals (loss_int x 0 π)
      (loss_int x π (2*π))]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg Real.pi_pos.le
      (fun u hu => mul_nonneg hu.1 (dens_nn x u)))
  have hmass : (∫ s in 0..h, density x (t-s)) ≤ 2*T := by
    rw [intervalIntegral.integral_comp_sub_left,sub_zero]
    have hsh := intervalIntegral.integral_comp_add_right (a:=t-h) (b:=t) (density x) (2*π)
    simp_rw [dens_shift] at hsh
    rw [hsh]
    apply le_trans _ htail
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by linarith) (Filter.Eventually.of_forall (dens_nn x)) (dens_int x _ _)
  have hi : IntervalIntegrable (fun s => density x (t-s)) volume 0 h :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [whole_mean x hh,div_le_iff₀ hh,add_mul,div_mul_cancel₀ _ hh.ne',one_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm hh.le).trans ?_
  apply le_trans (b := (∫ s in 0..h, 1 + density x (t-s)))
  · apply intervalIntegral.integral_mono_on hh.le
      (Continuous.intervalIntegrable (by fun_prop) _ _) ((continuous_const.intervalIntegrable _ _).add hi)
    intro s _
    unfold density
    nlinarith [sq_nonneg (‖P x (t-s)‖ - 1)]
  · rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) hi,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
    linarith

/-! Maximum modulus in a rectangle of the inverse cosine plane. -/
private theorem boxmax {f : ℂ → ℂ} (df : Differentiable ℂ f) {C K : ℝ}
    (h : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ π → |z.im| ≤ K →
      (z.re = 0 ∨ z.re = π ∨ |z.im| = K) → ‖f z‖ ≤ C)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) (hk : 0 ≤ K) : ‖f x‖ ≤ C := by
  let S : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ π ∧ |z.im| ≤ K}
  have cl : IsClosed S := (isClosed_le continuous_const continuous_re).inter
    ((isClosed_le continuous_re continuous_const).inter
      (isClosed_le continuous_im.abs continuous_const))
  have bd : Bornology.IsBounded S := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨π+K,?_⟩
    rintro z ⟨h0,h1,h2⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_le_abs_re_add_abs_im _).trans
      (add_le_add (by rwa [abs_of_nonneg h0]) h2)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le bd df.diffContOnCl _
    (subset_closure (show (x:ℂ) ∈ S from ⟨hx,hx',by simpa⟩))
  intro z hz
  obtain ⟨h0,h1,h2⟩ := cl.frontier_subset hz
  apply h z h0 h1 h2
  by_contra! he
  apply hz.2
  rw [mem_interior_iff_mem_nhds]
  have op : IsOpen {w : ℂ | 0 < w.re ∧ w.re < π ∧ |w.im| < K} :=
    (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re
      continuous_const).inter (isOpen_lt continuous_im.abs continuous_const))
  exact Filter.mem_of_superset (op.mem_nhds (show 0 < z.re ∧ z.re < π ∧ |z.im| < K from
    ⟨h0.lt_of_ne (Ne.symm he.1),h1.lt_of_ne he.2.1,h2.lt_of_ne he.2.2⟩))
    (fun _ hw => ⟨hw.1.le,hw.2.1.le,hw.2.2.le⟩)

theorem sinRe (z : ℂ) : (sin z).re = Real.sin z.re * Real.cosh z.im := by
  conv_lhs => rw [← re_add_im z,sin_add,cos_mul_I,sin_mul_I,← ofReal_sin,← ofReal_cos,
    ← ofReal_sinh,← ofReal_cosh]
  simp only [add_re,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im]
  ring

def slitMap (b : ℝ) (z : ℂ) := (b:ℂ) * (1 + cos z)

theorem slitIm (b : ℝ) (z : ℂ) :
    (slitMap b z).im = -(b * Real.sin z.re * Real.sinh z.im) := by
  unfold slitMap
  conv_lhs => rw [← re_add_im z,cos_add,cos_mul_I,sin_mul_I,← ofReal_sin,← ofReal_cos,
    ← ofReal_sinh,← ofReal_cosh]
  simp only [add_re,add_im,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,one_im]
  ring

theorem slitEnd (b : ℝ) {z : ℂ} (he : z.re = π) :
    slitMap b z = ↑(b * (1-Real.cosh z.im)) := by
  unfold slitMap
  conv_lhs => rw [← re_add_im z,he,cos_add,cos_mul_I,sin_mul_I,← ofReal_sin,← ofReal_cos,
    ← ofReal_sinh,← ofReal_cosh]
  simp [Real.cos_pi,Real.sin_pi,sub_eq_add_neg]

theorem slitBound {z : ℂ} (h0 : 0 ≤ z.re) (h1 : z.re ≤ π) {b : ℝ} (hb : 0 ≤ b) :
    |(slitMap b z).im| ≤ b * (sin z).re := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  have ha : |Real.sinh z.im| ≤ Real.cosh z.im := by
    rw [abs_le']
    exact ⟨(Real.sinh_lt_cosh _).le,by simpa using (Real.sinh_lt_cosh (-z.im)).le⟩
  rw [slitIm,abs_neg,abs_mul,abs_of_nonneg (mul_nonneg hb hs),sinRe,← mul_assoc]
  gcongr

def barrier (r b l d : ℝ) (z : ℂ) : ℂ :=
  -((r:ℂ)/2*b) * sin z + l*z + d*(z^2-(π:ℂ)^2)

theorem barrierRe (r b l d : ℝ) (z : ℂ) :
    (barrier r b l d z).re = -(r/2*b) * (sin z).re + l*z.re +
      d*(z.re^2-z.im^2-π^2) := by
  unfold barrier
  norm_num [mul_re,mul_im,div_ofNat_re,div_ofNat_im,pow_two]

theorem peak {v : Vec R} (hv : ‖v‖ = 1) {h T : ℝ} (hh : 0 < h) (hs : h ≤ π/2)
    (hl : loss v ≤ T * (2*π)) {l d K b : ℝ} (hn : 0 ≤ l) (hd : 0 ≤ d)
    (hk : 0 ≤ K) (hcorner : l*π ≤ d*K^2) (hb : 0 ≤ b) (ht : b*Real.cosh K ≤ π/2)
    (hside : (1+2*T/h) * Real.exp (l*π) ≤ √(R:ℝ))
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) :
    ‖whole v h ↑(b*(1+Real.cos x))‖ *
      Real.exp (-((R:ℝ)/2*b)*Real.sin x + l*x + d*(x^2-π^2)) ≤ √(R:ℝ) := by
  let f (z : ℂ) := whole v h (slitMap b z) * exp (barrier R b l d z)
  have df : Differentiable ℂ f := by
    have hw := whole_diff v h
    unfold f slitMap barrier
    fun_prop
  have hbd (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re ≤ π) (h2 : |z.im| ≤ K)
      (he : z.re = 0 ∨ z.re = π ∨ |z.im| = K) : ‖f z‖ ≤ √(R:ℝ) := by
    unfold f
    rw [norm_mul,norm_exp,barrierRe]
    have hnz : z.re^2 ≤ π^2 := by gcongr
    by_cases ez : z.re = π
    · have hc : Real.cosh z.im ≤ Real.cosh K :=
        Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg hk])
      have ha : -π ≤ b * (1-Real.cosh z.im) - h := by
        nlinarith [mul_le_mul_of_nonneg_left hc hb]
      have ho : b * (1-Real.cosh z.im) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr (Real.one_le_cosh _))
      rw [slitEnd b ez]
      apply le_trans _ hside
      apply mul_le_mul (whole_left hh ha ho hl) _ (Real.exp_pos _).le
        ((norm_nonneg _).trans (whole_left hh ha ho hl))
      rw [Real.exp_le_exp,sinRe,ez,Real.sin_pi]
      nlinarith [mul_nonneg hd (sq_nonneg z.im)]
    have hln : l*z.re + d*(z.re^2-z.im^2-π^2) ≤ 0 := by
      rcases he with e|e|e
      · rw [e,mul_zero,zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos hd (by nlinarith [sq_nonneg z.im,sq_nonneg π])
      · exact (ez e).elim
      · rw [← sq_abs z.im,e]
        nlinarith [mul_le_mul_of_nonneg_left hnz hd,mul_le_mul_of_nonneg_left h1 hn]
    apply le_trans (mul_le_mul_of_nonneg_right (whole_growth hv hh _) (Real.exp_pos _).le)
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.exp_le_one_iff]
    linarith [mul_le_mul_of_nonneg_left (slitBound h0 h1 hb)
      (show 0 ≤ (R:ℝ)/2 by positivity)]
  have res := boxmax df hbd hx hx' hk
  unfold f at res
  rw [norm_mul,norm_exp,barrierRe,sinRe] at res
  simpa [slitMap] using res

theorem peak_params (c : ℝ) (hc : 0 < c) (hc' : c < 2/π) :
    ∃ x u a g K : ℝ, 0 ≤ x ∧ x ≤ π ∧ 0 < 1+Real.cos x ∧ 0 < u ∧
      c = u*(1+Real.cos x) ∧ 0 < a ∧ 0 < g ∧ 0 ≤ K ∧ a*π ≤ g*K^2 ∧
      2*g + a*π ≤ 1/2 ∧ g + u/2*Real.sin x + g*π^2 ≤ a*x := by
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, c*π < 1+Real.cos x :=
    (continuous_const.add Real.continuous_cos).continuousWithinAt.eventually
      (lt_mem_nhds (by simp only [Pi.add_apply,Real.cos_zero]; linarith [(lt_div_iff₀ Real.pi_pos).mp hc']))
  have hq : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hr : ∀ᶠ x : ℝ in 𝓝[>] 0, x < π :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds Real.pi_pos)
  obtain ⟨x,hx,hx',hx''⟩ := (he.and (hq.and hr)).exists
  have hp : 0 < 1+Real.cos x := (mul_pos hc Real.pi_pos).trans hx
  let u := c/(1+Real.cos x)
  have hu : 0 < u := div_pos hc hp
  have huv : u/2 < 1/(2*π) := by
    unfold u
    field_simp
    linarith
  obtain ⟨a,ha,ha'⟩ := exists_between huv
  have ha0 : 0 < a := by linarith
  have hs : 0 < a*x-u/2*Real.sin x := by
    nlinarith [mul_lt_mul_of_pos_right ha hx',mul_le_mul_of_nonneg_left (Real.sin_le hx'.le) hu.le]
  have ht : 0 < 1/2-a*π := by linarith [(lt_div_iff₀ (by positivity)).mp ha']
  let g := min ((1/2-a*π)/2) ((a*x-u/2*Real.sin x)/(1+π^2))
  have hg : 0 < g := by unfold g; positivity
  let K := √(a*π/g)
  refine ⟨x,u,a,g,K,hx'.le,hx''.le,hp,hu,(div_mul_cancel₀ c hp.ne').symm,ha0,hg,
    Real.sqrt_nonneg _,?_,?_,?_⟩
  · unfold K
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hg.ne']
  · have h0 : g ≤ (1/2-a*π)/2 := min_le_left _ _
    linarith
  · have h0 : g ≤ (a*x-u/2*Real.sin x)/(1+π^2) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity)).mp h0]

def L (R : ℕ) := Real.log (R:ℝ)

theorem Ltop : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem Lsmall (g : ℝ) (hg : 0 < g) (n : ℕ) :
    Tendsto (fun R => L R ^ n / Real.exp (g * L R)) atTop (𝓝 0) := by
  have hu := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (Ltop.const_mul_atTop hg)
  convert (hu.div_const (g^n)) using 2 with R
  · simp only [Function.comp_apply,Real.exp_neg,mul_pow]
    field_simp
  · simp

theorem Ldiv : Tendsto (fun R => L R / R) atTop (𝓝 0) := by
  apply (Lsmall 1 one_pos 1).congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  simp [L,Real.exp_log (by exact_mod_cast hR : 0 < (R:ℝ))]

theorem peak_scale {c a g : ℝ} (hg : 0 < g) (hs : 2*g+a*π ≤ 1/2)
    {r l : ℝ} (hr : 0 < r) (hl : 0 ≤ l) (he : Real.exp l = r)
    (hx : 1+2*c*l ≤ Real.exp (g*l)) :
    (1+2*(c*(l/r))/(1/(r*Real.exp (g*l)))) * Real.exp (a*l*π) ≤ √r := by
  have h1 := Real.one_le_exp (mul_nonneg hg.le hl)
  calc
    _ ≤ (Real.exp (g*l)*Real.exp (g*l))*Real.exp (a*l*π) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [show 2*(c*(l/r))/(1/(r*Real.exp (g*l))) = 2*c*l*Real.exp (g*l) by field_simp]
      nlinarith [mul_le_mul_of_nonneg_right hx (Real.exp_pos (g*l)).le]
    _ = Real.exp (g*l+g*l+a*l*π) := by rw [Real.exp_add,Real.exp_add]
    _ ≤ Real.exp (l/2) := Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hs hl])
    _ = √r := by rw [Real.exp_half,he]

theorem peak_uniform {c a g u x K : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ π) (hp : 0 < 1+Real.cos x) (hu : 0 < u)
    (he : c = u*(1+Real.cos x)) (ha : 0 < a) (hg : 0 < g) (hk : 0 ≤ K)
    (hK : a*π ≤ g*K^2) (hs : 2*g+a*π ≤ 1/2)
    (he' : g+u/2*Real.sin x+g*π^2 ≤ a*x)
    (hr : 0 < (R:ℝ)) (hl : 0 < L R) (hn : 1+2*c*L R ≤ Real.exp (g*L R))
    (hm : 1/(R:ℝ) ≤ π/2) (hb : u*(L R/R)*Real.cosh K ≤ π/2)
    {v : Vec R} (hv : ‖v‖ = 1) (hloss : loss v ≤ c*(L R/R)*(2*π))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ c*(L R/R)) :
    density v t ≤ 9 * R / Real.exp (2*g*L R) := by
  let M := Real.exp (g*L R)
  let h := 1/((R:ℝ)*M)
  have m1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have m0 : 0 < M := Real.exp_pos _
  have hh : 0 < h := by unfold h; positivity
  have h1 : (R:ℝ)*h = 1/M := by unfold h; field_simp
  have h2 : (R:ℝ)*h ≤ 1 := by rw [h1]; exact one_div_le_one_div_of_le one_pos m1 |>.trans_eq (by norm_num)
  have h3 : h ≤ π/2 := (show h ≤ 1/(R:ℝ) from (le_div_iff₀ hr).mpr
    (by rwa [mul_comm])).trans hm
  let b := t/(1+Real.cos x)
  have hb0 : 0 ≤ b := div_nonneg ht hp.le
  have hb1 : b ≤ u*(L R/R) := by
    apply (div_le_iff₀ hp).mpr
    rw [he] at ht'
    linarith
  have hh1 := peak hv hh h3 hloss (l:=a*L R) (d:=g*L R) (by positivity) (by positivity)
    hk (by linarith [mul_le_mul_of_nonneg_right hK hl.le]) hb0
    ((mul_le_mul_of_nonneg_right hb1 (by linarith [Real.one_le_cosh K])).trans hb)
    (peak_scale hg hs hr hl.le (Real.exp_log hr) hn) hx hx'
  rw [show b*(1+Real.cos x) = t by exact div_mul_cancel₀ _ hp.ne'] at hh1
  have h4 : R*b ≤ u*L R := by
    apply (mul_le_mul_of_nonneg_left hb1 hr.le).trans
    exact le_of_eq (by field_simp)
  have h5 : M ≤ Real.exp (-((R:ℝ)/2*b)*Real.sin x + a*L R*x + g*L R*(x^2-π^2)) := by
    apply Real.exp_le_exp.mpr
    have se := Real.sin_nonneg_of_nonneg_of_le_pi hx hx'
    linarith [mul_le_mul_of_nonneg_right he' hl.le, mul_le_mul_of_nonneg_right h4 se,
      show 0 ≤ g*L R*x^2 by positivity]
  have h6 : ‖whole v h ↑t‖ ≤ √(R:ℝ)/M := (le_div_iff₀ m0).mpr
    ((mul_le_mul_of_nonneg_left h5 (norm_nonneg _)).trans hh1)
  have h7 := whole_close hv hh h2 t
  rw [mul_assoc 2,h1] at h7
  have h8 : ‖P v t‖ ≤ 3 * √(R:ℝ)/M := by
    simp only [div_eq_mul_inv] at h6 h7 ⊢
    linarith only [h6,h7]
  unfold density
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) h8 2)
  rw [div_pow,mul_pow,Real.sq_sqrt hr.le,show Real.exp (2*g*L R) = M^2 by
    unfold M; rw [show 2*g*L R = g*L R+g*L R by ring,Real.exp_add,sq]]
  norm_num

theorem loss_floor {v : Vec R} (hv : ‖v‖ = 1) {T B : ℝ} (ht : 0 ≤ T) (ht' : T ≤ 2*π)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ T → density v t ≤ B) :
    T*(2*π-T*B) ≤ loss v := by
  have hlow : (∫ t in 0..T, density v t) ≤ T*B := by
    have hb := intervalIntegral.integral_mono_on ht (dens_int v 0 T)
      (continuous_const.intervalIntegrable _ _) (g:=fun _ => B) (fun t ht => h t ht.1 ht.2)
    simpa using hb
  have he := parseval v
  rw [hv,one_pow,mul_one,← intervalIntegral.integral_add_adjacent_intervals
    (dens_int v 0 T) (dens_int v T _)] at he
  have au : 2*π-T*B ≤ ∫ t in T..2*π, density v t := by linarith
  apply (mul_le_mul_of_nonneg_left au ht).trans
  rw [← intervalIntegral.integral_const_mul,loss,← intervalIntegral.integral_add_adjacent_intervals
    (loss_int v 0 T) (loss_int v T _)]
  exact (intervalIntegral.integral_mono_on ht' ((dens_int v _ _).const_mul _) (loss_int v _ _)
    (fun t ht => mul_le_mul_of_nonneg_right ht.1 (dens_nn v _))).trans
    (le_add_of_nonneg_left (intervalIntegral.integral_nonneg ht
      (fun t ht => mul_nonneg ht.1 (dens_nn v _))))

theorem eventually_scaled {g : ℝ} (hg : 0 < g) (c : ℝ) :
    ∀ᶠ R in atTop, 1+2*c*L R ≤ Real.exp (g*L R) := by
  have hf : Tendsto (fun R => (1+2*c*L R)/Real.exp (g*L R)) atTop (𝓝 0) := by
    simpa [pow_one,add_div,mul_div_assoc] using
      (Lsmall g hg 0).add ((Lsmall g hg 1).const_mul (2*c))
  filter_upwards [hf.eventually (gt_mem_nhds zero_lt_one)] with R hr
  exact (div_lt_one (Real.exp_pos _)).mp hr |>.le

theorem step3 : H3 := by
  intro ε hε
  let k := (1-ε)*(2/π)
  have hk : max 0 k < 2/π := max_lt (by positivity)
    (mul_lt_of_lt_one_left (by positivity) (by linarith))
  obtain ⟨c,hc,hc'⟩ := exists_between hk
  obtain ⟨hc0,hc1⟩ := max_lt_iff.mp hc
  obtain ⟨x,u,a,g,K,hx,hx',hp,hu,he,ha,hg,hk,hK,hs,he'⟩ := peak_params c hc0 hc'
  have hi : Tendsto (fun R : ℕ => 1/(R:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun R => u*(L R/R)*Real.cosh K) atTop (𝓝 0) := by
    simpa using (Ldiv.const_mul u).mul_const (Real.cosh K)
  have ht : Tendsto (fun R => c*(L R/R)) atTop (𝓝 0) := by simpa using Ldiv.const_mul c
  have hm : Tendsto (fun R => c*(2*π - 9*c*(L R / Real.exp (2*g*L R))))
      atTop (𝓝 (c*(2*π))) := by
    simpa using (tendsto_const_nhds (x:=2*π) |>.sub
      ((Lsmall (2*g) (by positivity) 1).const_mul (9*c))).const_mul c
  filter_upwards [eventually_gt_atTop 0,Ltop.eventually (eventually_gt_atTop 0),
    eventually_scaled hg c,hi.eventually (gt_mem_nhds (by positivity : 0 < π/2)),
    hb.eventually (gt_mem_nhds (by positivity : 0 < π/2)),
    ht.eventually (gt_mem_nhds (by positivity : 0 < 2*π)),
    hm.eventually (lt_mem_nhds (mul_lt_mul_of_pos_right hc1 (by positivity : 0 < 2*π)))]
    with R hR hL hn h0 h1 h2 h3
  apply gain_bound
  intro v hv
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  change 0 < L R at hL
  change k*(2*π) < c*(2*π - 9*c*(L R / Real.exp (2*g*L R))) at h3
  have hlr : 0 < L R / R := by positivity
  rw [show (1-ε) * (2/π * Real.log R / R) = k*(L R/R) by unfold k L; ring]
  by_cases hz : loss v ≤ c*(L R/R)*(2*π)
  · apply le_trans _ (loss_floor hv (mul_pos hc0 hlr).le h2.le
      (fun t => peak_uniform hx hx' hp hu he ha hg hk hK hs he' hr hL hn h0.le h1.le hv hz))
    rw [show c*(L R/R)*(9*R/Real.exp (2*g*L R)) = 9*c*(L R/Real.exp (2*g*L R)) by field_simp]
    linarith only [mul_le_mul_of_nonneg_right h3.le hlr.le]
  · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1.le hlr.le)
      (by positivity)) (le_of_not_ge hz)

/-! Trial functions. The change of variable below is a complex shift of the
logarithm of the odds. Its validity is proved by integrating a derivative
identity on a compact rectangle. -/
theorem swapBox {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c d : ℝ}
    (ha : a ≤ b) (hc : c ≤ d) (f : ℝ → ℝ → E)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = (∫ y in c..d, ∫ x in a..b, f x y) := by
  simp_rw [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le hc]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

abbrev bump (x : ℝ) := x * (1-x)
def osc (A x : ℝ) := exp (↑(A * (Real.log x - Real.log (1-x))) * I)
def wave (m : ℕ) (A x : ℝ) := (bump x:ℂ)^m * osc A x

theorem bump_nn {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ bump x :=
  mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
theorem bump_le (x : ℝ) : bump x ≤ 1 := by
  unfold bump
  nlinarith [sq_nonneg (x-1/2)]
theorem cbump : Continuous bump := by unfold bump; fun_prop
@[simp] theorem wave_norm (m : ℕ) (A x : ℝ) : ‖wave m A x‖ = |bump x|^m := by
  simp only [wave,bump,abs_mul,osc,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,norm_exp_ofReal_mul_I,mul_one]
@[simp] theorem wave0 {m : ℕ} (hm : 0 < m) (A : ℝ) : wave m A 0 = 0 := by
  simp [wave,bump,zero_pow hm.ne']
@[simp] theorem wave1 {m : ℕ} (hm : 0 < m) (A : ℝ) : wave m A 1 = 0 := by
  simp [wave,bump,zero_pow hm.ne']

theorem cwave {m : ℕ} (hm : 0 < m) (A : ℝ) : Continuous (wave m A) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : bump x = 0
  · have h0 : wave m A x = 0 := by simp [wave,hx,zero_pow hm.ne']
    rw [ContinuousAt,h0,tendsto_zero_iff_norm_tendsto_zero]
    simp only [wave_norm]
    have e : Tendsto (fun u => |bump u|^m) (𝓝 x) (𝓝 (|bump x|^m)) :=
      (show Continuous (fun u => |bump u|^m) by fun_prop).continuousAt
    rwa [hx,abs_zero,zero_pow hm.ne'] at e
  have h := mul_ne_zero_iff.mp hx
  unfold wave osc
  fun_prop (disch := first | exact h.1 | exact h.2)

theorem bumpDer (x : ℝ) : HasDerivAt bump (1-2*x) x := by
  convert (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1) using 1 <;> try rfl
  ring

theorem waveDer (m : ℕ) (A : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (wave (m+1) A)
      (wave m A x * (((m:ℂ)+1)*(1-2*x) + (A:ℂ)*I)) x := by
  have h0 := hx.1.ne'
  have h1 := (sub_pos.mpr hx.2).ne'
  have ho := ((((hasDerivAt_id' x).log h0).sub
    (((hasDerivAt_id' x).const_sub 1).log h1)).const_mul A).ofReal_comp
  have hf := ((bumpDer x).ofReal_comp.pow (m+1)).mul (ho.mul_const I).cexp
  convert hf using 1 <;> try rfl
  unfold wave osc bump
  simp only [Pi.sub_apply,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,ofReal_mul,ofReal_sub,
    ofReal_one,ofReal_ofNat,ofReal_div,ofReal_neg,pow_succ]
  have h0' := ofReal_ne_zero.mpr h0
  have h1' : 1-(x:ℂ) ≠ 0 := by exact_mod_cast h1
  field_simp
  ring

abbrev turn (y : ℝ) := exp ((y:ℂ)*I)
def lineD (x y : ℝ) := 1-(x:ℂ)+x*turn y
def arc (x y : ℝ) := (x:ℂ)*turn y / lineD x y
def jac (x y : ℝ) := turn y / lineD x y ^ 2

theorem cturn : Continuous turn := by unfold turn; fun_prop
@[simp] theorem turn_norm (y : ℝ) : ‖turn y‖ = 1 := norm_exp_ofReal_mul_I _
@[simp] theorem turn0 : turn 0 = 1 := by simp [turn]
theorem turn_im (y : ℝ) : (turn y).im = Real.sin y := by
  rw [turn,exp_mul_I,← ofReal_cos,← ofReal_sin,add_im,mul_I_im,ofReal_im,ofReal_re,zero_add]
theorem Dne {x y : ℝ} (hy : 0 ≤ y) (hy' : y < π) : lineD x y ≠ 0 := by
  rcases hy.eq_or_lt with he|hp
  · subst y; simp [lineD]
  by_cases h : x = 0
  · simp [h,lineD]
  intro e
  have hm := congrArg Complex.im e
  simp [lineD,mul_im,h,(Real.sin_pos_of_pos_of_lt_pi hp hy').ne'] at hm

theorem arc_id {x y : ℝ} (h : lineD x y ≠ 0) :
    arc x y * (1-arc x y) = (bump x:ℂ)*jac x y := by
  unfold arc jac bump
  push_cast
  field_simp
  unfold lineD
  ring

theorem dturn (y : ℝ) : HasDerivAt turn (turn y*I) y := by
  convert ((ofRealCLM.hasDerivAt (x:=y)).mul_const I).cexp using 1 <;> try rfl
  simp [turn]

theorem dax {x y : ℝ} (h : lineD x y ≠ 0) :
    HasDerivAt (fun t => arc t y) (jac x y) x := by
  have hu : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := ofRealCLM.hasDerivAt
  have hd := (hu.const_sub 1).add (hu.mul_const (turn y))
  convert (hu.mul_const (turn y)).div hd h using 1 <;> try rfl
  simp only [jac,lineD,Pi.add_apply]
  ring

theorem day {x y : ℝ} (h : lineD x y ≠ 0) :
    HasDerivAt (arc x) (I*arc x y*(1-arc x y)) y := by
  have hu := (dturn y).const_mul (x:ℂ)
  have hd := hu.const_add (1-(x:ℂ))
  convert hu.div hd h using 1 <;> try rfl
  rw [mul_assoc,arc_id h]
  unfold jac lineD bump
  push_cast
  ring

theorem djx {x y : ℝ} (h : lineD x y ≠ 0) :
    ∃ J, HasDerivAt (fun t => jac t y) J x ∧ (bump x:ℂ)*J =
      (2*x-2*arc x y)*jac x y := by
  have hu : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := ofRealCLM.hasDerivAt
  have hd := (hu.const_sub 1).add (hu.mul_const (turn y))
  refine ⟨_, (hasDerivAt_const x (turn y)).div (hd.pow 2) (pow_ne_zero _ h),?_⟩
  simp only [Pi.add_apply,zero_mul,zero_sub,one_mul,Nat.cast_ofNat, Nat.reduceSub,pow_one]
  unfold jac arc bump
  push_cast
  change (x:ℂ)*(1-x)*(- (turn y*(2*lineD x y*(-1+turn y)))/((lineD x y)^2)^2) = _
  field_simp
  unfold lineD
  ring

theorem djy {x y : ℝ} (h : lineD x y ≠ 0) :
    HasDerivAt (jac x) (I*(1-2*arc x y)*jac x y) y := by
  have hd := ((dturn y).const_mul (x:ℂ)).const_add (1-(x:ℂ))
  convert (dturn y).div (hd.pow 2) (pow_ne_zero _ h) using 1 <;> try rfl
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold jac arc
  unfold lineD at *
  field_simp

def integrand (m : ℕ) (A k x y : ℝ) :=
  wave m A x * exp (-(A:ℂ)*y) * jac x y ^ (m+1) * exp (I*k*arc x y)
def flux (m : ℕ) (A k x y : ℝ) := I * ↑(bump x) * integrand m A k x y
def changeRate (m : ℕ) (A k x y : ℝ) :=
  integrand m A k x y * (-(A:ℂ) + ((m:ℂ)+1)*I*(1-2*arc x y)-k*arc x y*(1-arc x y))

private theorem arithY (M A k z j f v w : ℂ) :
    ((f*(v*(-A))*j + f*v*(M*(I*(1-2*z)*j)))*w + f*v*j*(w*(I*k*(I*z*(1-z))))) =
      f*v*j*w*(-A + M*I*(1-2*z)-k*z*(1-z)) := by
  ring_nf
  simp [I_sq]
  ring

theorem derivY (m : ℕ) (A k : ℝ) {x y : ℝ} (h : lineD x y ≠ 0) :
    HasDerivAt (integrand m A k x) (changeRate m A k x y) y := by
  have hu : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 y := ofRealCLM.hasDerivAt
  have hv := (hu.const_mul (-(A:ℂ))).cexp.const_mul (wave m A x)
  have hw := ((day h).const_mul (I*k)).cexp
  convert (hv.mul ((djy h).pow (m+1))).mul hw using 1 <;> try rfl
  simp only [changeRate,integrand,Pi.mul_apply,Pi.pow_apply,mul_one,Nat.add_sub_cancel,
    Nat.cast_add,Nat.cast_one]
  symm
  rw [show (((m:ℂ)+1)*jac x y^m*(I*(1-2*arc x y)*jac x y)) =
    ((m:ℂ)+1)*(I*(1-2*arc x y)*jac x y^(m+1)) by ring]
  exact arithY _ _ _ _ _ _ _ _

private theorem waveScaled (m : ℕ) (A : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    ∃ f, HasDerivAt (wave (m+1) A) f x ∧
      (bump x:ℂ)*f = wave (m+1) A x * (((m:ℂ)+1)*(1-2*x)+(A:ℂ)*I) := by
  refine ⟨_,waveDer m A hx,?_⟩
  unfold wave
  ring

private theorem arithX (M A k x z j b f J F v w : ℂ)
    (hj : b*J = (2*x-2*z)*v) (hf : b*F = f*(M*(1-2*x)+A*I)) (hz : b*j = z*(1-z)) :
    I*(1-2*x)*(f*v*w) + I*b*((F*v + f*J*(M+1))*w + f*v*(w*(I*k*j))) =
      f*v*w*(-A+(M+1)*I*(1-2*z)-k*z*(1-z)) := by
  rw [show I*b*((F*v + f*J*(M+1))*w + f*v*(w*(I*k*j))) =
    I*((b*F*v + f*(b*J)*(M+1))*w + f*v*(w*(I*k*(b*j)))) by ring,hj,hf,hz]
  ring_nf
  simp [I_sq]
  ring

theorem derivX (m : ℕ) (A k : ℝ) {x y : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (h : lineD x y ≠ 0) :
    HasDerivAt (fun u => flux (m+1) A k u y) (changeRate (m+1) A k x y) x := by
  obtain ⟨J,hJ,hj⟩ := djx h
  obtain ⟨F,hF,hf⟩ := waveScaled m A hx
  let v (t : ℝ) := exp (-(A:ℂ)*y)*jac t y^(m+1+1)
  let V := exp (-(A:ℂ)*y)*jac x y^(m+1)*J
  have hv : HasDerivAt v (V*((m:ℂ)+1+1)) x := by
    convert (hJ.pow (m+1+1)).const_mul (exp (-(A:ℂ)*y)) using 1 <;> try rfl
    simp only [V,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    ring
  have hj' : (bump x:ℂ)*V = (2*x-2*arc x y)*v x := by
    unfold v V
    rw [mul_left_comm, hj]
    ring
  have hw := ((dax h).const_mul (I*k)).cexp
  have dh := ((bumpDer x).ofReal_comp.const_mul I).mul ((hF.mul hv).mul hw)
  have hfun : (fun u => flux (m+1) A k u y) =
      (fun u => I*↑(bump u)) * ((wave (m+1) A * v) * (fun u => exp (I*k*arc u y))) := by
    ext u
    simp only [flux,integrand,Pi.mul_apply,v,mul_assoc]
  rw [hfun]
  convert dh using 1 <;> try rfl
  simp only [changeRate,integrand,Pi.mul_apply,Nat.cast_add,Nat.cast_one,ofReal_sub,
    ofReal_mul,ofReal_one,ofReal_ofNat]
  rw [mul_assoc (wave (m+1) A x) (exp _) (jac x y ^ _)]
  symm
  rw [← mul_assoc (wave (m+1) A x) V]
  simpa only [bump,ofReal_mul,ofReal_sub,ofReal_one] using
    arithX ((m:ℂ)+1) A k x (arc x y) (jac x y) (bump x) (wave (m+1) A x) V F (v x) (exp (I*k*arc x y)) hj' hf (arc_id h).symm

theorem cint {m : ℕ} (hm : 0 < m) (A k : ℝ) {p : ℝ} (hp : p < π) :
    ContinuousOn (Function.uncurry (integrand m A k)) (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) p) := by
  have hn (z : ℝ × ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) p) :
      lineD z.1 z.2 ≠ 0 := Dne hz.2.1 (hz.2.2.trans_lt hp)
  have hf := cwave hm A
  have hd : Continuous (fun z : ℝ × ℝ => lineD z.1 z.2) := by unfold lineD; fun_prop
  have ha := (show Continuous (fun z : ℝ × ℝ => (z.1:ℂ)*turn z.2) by fun_prop).continuousOn.div
    hd.continuousOn hn
  have hj := (show Continuous (fun z : ℝ × ℝ => turn z.2) by fun_prop).continuousOn.div
    (hd.pow 2).continuousOn (fun z hz => pow_ne_zero 2 (hn z hz))
  unfold Function.uncurry integrand
  apply ContinuousOn.mul
  · apply ContinuousOn.mul _ (hj.pow _)
    exact Continuous.continuousOn (by fun_prop)
  · exact (continuousOn_const.mul ha).cexp

theorem crate {m : ℕ} (hm : 0 < m) (A k : ℝ) {p : ℝ} (hp : p < π) :
    ContinuousOn (Function.uncurry (changeRate m A k)) (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) p) := by
  have h := cint hm A k hp
  have hn (z : ℝ × ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) p) :
      lineD z.1 z.2 ≠ 0 := Dne hz.2.1 (hz.2.2.trans_lt hp)
  have hd : Continuous (fun z : ℝ × ℝ => lineD z.1 z.2) := by unfold lineD; fun_prop
  have ha : ContinuousOn (fun z : ℝ × ℝ => arc z.1 z.2) (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) p) :=
    (show Continuous (fun z : ℝ × ℝ => (z.1:ℂ)*turn z.2) by fun_prop).continuousOn.div
      hd.continuousOn hn
  unfold Function.uncurry changeRate
  refine ContinuousOn.mul h ?_
  fun_prop

theorem sliceX {a b c d y : ℝ} {f : ℝ → ℝ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d))
    (hy : y ∈ Set.Icc c d) : ContinuousOn (fun t => f t y) (Set.Icc a b) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hy⟩)
theorem sliceY {a b c d x : ℝ} {f : ℝ → ℝ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d))
    (hx : x ∈ Set.Icc a b) : ContinuousOn (f x) (Set.Icc c d) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx,hy⟩)

theorem intIcc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ} (h : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable f volume a b := ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab])

theorem shift_eq (m : ℕ) (A k : ℝ) {p : ℝ} (h0 : 0 ≤ p) (hp : p < π) :
    (∫ x in (0:ℝ)..1, integrand (m+1) A k x p) =
      ∫ x in (0:ℝ)..1, wave (m+1) A x * exp (I*k*x) := by
  have hc := cint (Nat.succ_pos m) A k hp
  have hr := crate (Nat.succ_pos m) A k hp
  have e (x : ℝ) : integrand (m+1) A k x 0 = wave (m+1) A x * exp (I*k*x) := by
    simp [integrand,jac,arc,lineD]
  simp_rw [← e]
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_sub (intIcc zero_le_one (sliceX hc ⟨h0,le_rfl⟩))
    (intIcc zero_le_one (sliceX hc ⟨le_rfl,h0⟩))]
  have fy (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      (∫ y in (0:ℝ)..p, changeRate (m+1) A k x y) =
        integrand (m+1) A k x p - integrand (m+1) A k x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 (sliceY hc hx)
      (fun _ hy => derivY _ _ _ (Dne hy.1.le (hy.2.trans hp))) (intIcc h0 (sliceY hr hx))
  have fx (y : ℝ) (hy : y ∈ Set.Icc 0 p) :
      (∫ x in (0:ℝ)..1, changeRate (m+1) A k x y) = 0 := by
    have cf : ContinuousOn (fun x => flux (m+1) A k x y) (Set.Icc 0 1) :=
      ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) (sliceX hc hy)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cf
      (fun x hx => derivX m A k hx (Dne hy.1 (hy.2.trans_lt hp))) (intIcc zero_le_one (sliceX hr hy))]
    simp [flux,bump]
  have ay := intervalIntegral.integral_congr (a:=0) (b:=1) (μ:=volume)
    (f:=fun x => ∫ y in (0:ℝ)..p, changeRate (m+1) A k x y)
    (g:=fun x => integrand (m+1) A k x p - integrand (m+1) A k x 0)
    (by rw [Set.uIcc_of_le zero_le_one]; exact fun x hx => fy x hx)
  rw [← ay,swapBox zero_le_one h0 _ hr]
  have ax := intervalIntegral.integral_congr (a:=0) (b:=p) (μ:=volume)
    (f:=fun y => ∫ x in (0:ℝ)..1, changeRate (m+1) A k x y) (g:=fun _ => (0:ℂ))
    (by rw [Set.uIcc_of_le h0]; exact fun y hy => fx y hy)
  rw [ax]
  simp

theorem arc_height {p x : ℝ} (h0 : 0 < p) (hp : p < π) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    bump x*Real.sin p ≤ (arc x p).im := by
  have hd : ‖lineD x p‖ ≤ 1 := by
    unfold lineD
    apply (norm_add_le _ _).trans
    rw [norm_mul,turn_norm,mul_one,← ofReal_one,← ofReal_sub,norm_real,norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx.1,abs_of_nonneg (sub_nonneg.mpr hx.2)]
    linarith
  have he : (arc x p).im = (bump x * Real.sin p)/normSq (lineD x p) := by
    rw [arc,div_im,← sub_div]
    congr 1
    simp [lineD,bump,mul_re,mul_im]
    ring
  rw [he]
  have hl : normSq (lineD x p) ≤ 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hd
  rw [le_div_iff₀ (normSq_pos.mpr (Dne h0.le hp))]
  exact mul_le_of_le_one_right
    (mul_nonneg (bump_nn hx) (Real.sin_pos_of_pos_of_lt_pi h0 hp).le) hl

theorem arc_decay (m : ℕ) {p x k : ℝ} (h0 : 0 < p) (hp : p < π) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hk : 0 ≤ k) :
    bump x^(m+1) * Real.exp (-(k*(arc x p).im)) ≤ (1/Real.sin p)/(1+k) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hp
  have hb := bump_nn hx
  have h : bump x^(m+1) ≤ bump x :=
    pow_le_of_le_one hb (bump_le x) (Nat.succ_ne_zero _)
  have h1 := arc_height h0 hp hx
  rw [Real.exp_neg,← div_eq_mul_inv]
  field_simp
  have q : bump x^(m+1)*Real.sin p ≤ 1 :=
    (mul_le_mul_of_nonneg_right h hs.le).trans
      ((mul_le_of_le_one_right hb (Real.sin_le_one p)).trans (bump_le x))
  have r := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h hs.le).trans h1) hk
  linarith only [q,r,Real.add_one_le_exp (k*(arc x p).im)]

theorem negFourier (m : ℕ) {p : ℝ} (h0 : 0 < p) (hp : p < π) :
    ∃ C : ℝ, 0 < C ∧ ∀ A k : ℝ, 0 ≤ k →
      ‖∫ x in (0:ℝ)..1, wave (m+1) A x * exp (I*k*x)‖ ≤ C*Real.exp (-(A*p))/(1+k) := by
  have hc : Continuous (fun x => jac x p ^ (m+1+1)) := by
    unfold jac lineD
    fun_prop (disch := intro x; exact pow_ne_zero _ (Dne h0.le hp))
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hc.continuousOn
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hp
  have hb : 0 < |B|+1 := by positivity
  refine ⟨(1/Real.sin p)*(|B|+1),by positivity,?_⟩
  intro A k hk
  rw [← shift_eq _ _ _ h0.le hp]
  have h (x : ℝ) (hx : x ∈ Set.uIoc (0:ℝ) 1) :
      ‖integrand (m+1) A k x p‖ ≤ (1/Real.sin p)*(|B|+1)*Real.exp (-(A*p))/(1+k) := by
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hh := Set.Ioc_subset_Icc_self hx
    have hd : ‖jac x p ^ (m+1+1)‖ ≤ |B|+1 := (hB _ hh).trans (by linarith [le_abs_self B])
    unfold integrand
    rw [norm_mul,norm_mul,norm_mul,wave_norm,abs_of_nonneg (bump_nn hh),norm_exp,
      norm_exp,show (-(A:ℂ)*p).re = -(A*p) by simp [mul_re],
      show (I*k*arc x p).re = -(k*(arc x p).im) by simp [mul_re,mul_im]]
    calc
      _ = (bump x^(m+1)*Real.exp (-(k*(arc x p).im))) *
          ‖jac x p ^ (m+1+1)‖ * Real.exp (-(A*p)) := by ring
      _ ≤ ((1/Real.sin p)/(1+k))*(|B|+1)*Real.exp (-(A*p)) := by
        gcongr
        exact arc_decay m h0 hp hh hk
      _ = _ := by ring
  simpa using norm_integral_le_of_norm_le_const h

/-! Energies of the beta weights. -/
def mass (n : ℕ) : ℝ := ∫ x in (0:ℝ)..1, bump x ^ n

theorem mass_step (n : ℕ) :
    (n+1:ℝ)*mass n = (4*((n:ℝ)+1)+2)*mass (n+1) := by
  let f (x : ℝ) := (1-2*x)*bump x^(n+1)
  have hd (x : ℝ) : HasDerivAt f
      (((n:ℝ)+1)*bump x^n - (4*((n:ℝ)+1)+2)*bump x^(n+1)) x := by
    convert (((hasDerivAt_id' x).const_mul 2).const_sub 1).mul
      ((bumpDer x).pow (n+1)) using 1 <;> try rfl
    simp only [Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ,bump]
    ring
  unfold mass
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [f,bump]

theorem mass_pos (n : ℕ) : 0 < mass n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have h : 0 < (4*((n:ℝ)+1)+2)*mass (n+1) := by rw [← mass_step]; positivity
    exact pos_of_mul_pos_right h (by positivity)

theorem mass_slope {b : ℝ} (hb : 4 < b) :
    ∃ m : ℕ, 0 < m ∧ √(mass (2*m)) < b * √(mass (2*(m+1))) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/(b-4))
  have h0 : 0 < (m:ℝ) := (div_pos two_pos (sub_pos.mpr hb)).trans hm
  have aux (n : ℕ) (hn : m ≤ n) : mass n < b*mass (n+1) := by
    have h1 : 4*((n:ℝ)+1)+2 < b*(n+1:ℝ) := by
      have hmn : (m:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [(div_lt_iff₀ (sub_pos.mpr hb)).mp hm]
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ n+1)
    rw [mass_step]
    linarith [mul_lt_mul_of_pos_right h1 (mass_pos (n+1))]
  refine ⟨m,by exact_mod_cast h0,?_⟩
  have h1 := aux (2*m) (by omega)
  have h2 := aux (2*m+1) (by omega)
  have hm1 := mass_pos (2*(m+1))
  have hb' : 0 < b := by linarith
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [Real.sq_sqrt (mass_pos _).le,mul_pow,Real.sq_sqrt hm1.le,
    show 2*(m+1)=2*m+1+1 by omega]
  linarith [mul_lt_mul_of_pos_left h2 hb']

theorem cauchyInt {f : ℝ → ℂ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    ‖∫ t in a..b, f t‖^2 ≤ (b-a) * ∫ t in a..b, ‖f t‖^2 := by
  rcases hab.eq_or_lt with e|h
  · simp [e]
  let s := (∫ t in a..b, ‖f t‖)/(b-a)
  have he : (∫ t in a..b, ‖f t‖) = s*(b-a) := (div_mul_cancel₀ _ (sub_pos.mpr h).ne').symm
  have aux := intervalIntegral.integral_mono_on (μ:=volume) hab
    (f:=fun t => 2*s*‖f t‖ - s^2) (g:=fun t => ‖f t‖^2)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun t _ => by nlinarith [sq_nonneg (‖f t‖-s)])
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,he] at aux
  refine (pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm hab) 2).trans ?_
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr hab)]

theorem cell_energy {m : ℕ} (hm : 0 < m) {A : ℝ} (ha : 0 ≤ A)
    {l r u e : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hu : l ≤ u) (hu' : u ≤ r) (he : r-l ≤ e) :
    ‖wave (m+1) A u - wave (m+1) A l‖^2 ≤
      e * (((m:ℝ)+1+A)^2 * ∫ x in l..r, bump x ^ (2*m)) := by
  let d (x : ℝ) := wave m A x * (((m:ℂ)+1)*(1-2*x) + (A:ℂ)*I)
  have hw := cwave hm A
  have dc : Continuous d := by unfold d; fun_prop
  have hd (x : ℝ) (hx : x ∈ Set.Icc l u) :
      ‖d x‖^2 ≤ ((m:ℝ)+1+A)^2 * bump x^(2*m) := by
    have h0 := hl.trans hx.1
    have h1 := hx.2.trans (hu'.trans hr)
    have hp := bump_nn ⟨h0,h1⟩
    have hn : ‖((m:ℂ)+1)*(1-2*x) + (A:ℂ)*I‖ ≤ (m:ℝ)+1+A := by
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
      have h2 : ‖1-2*(x:ℂ)‖ ≤ 1 := by
        rw [show (1:ℂ)-2*x = ↑(1-2*x:ℝ) by push_cast; rfl,norm_real,Real.norm_eq_abs]
        exact abs_le.mpr (by constructor <;> linarith)
      exact add_le_add (le_trans (mul_le_of_le_one_right (norm_nonneg _) h2)
        (by simpa using norm_add_le (m:ℂ) 1)) le_rfl
    unfold d
    rw [norm_mul,wave_norm,abs_of_nonneg hp,mul_pow,mul_comm 2 m,pow_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn _) (sq_nonneg _)
  have hi : (∫ x in l..u, d x) = wave (m+1) A u - wave (m+1) A l :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu (cwave (Nat.succ_pos m) A).continuousOn
      (fun _ hx => waveDer m A ⟨hl.trans_lt hx.1,hx.2.trans_le (hu'.trans hr)⟩)
      (dc.intervalIntegrable _ _)
  rw [← hi]
  apply le_trans (cauchyInt dc hu)
  have hc : Continuous (fun x => bump x^(2*m)) := by fun_prop
  have h1 : 0 ≤ e := by linarith
  apply mul_le_mul (by linarith) _ (intervalIntegral.integral_nonneg hu
    (fun _ _ => sq_nonneg _)) h1
  apply le_trans _ (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
    (le_refl l) hu hu' (Filter.Eventually.of_forall
      (fun t => Even.pow_nonneg (even_two_mul m) (bump t))) (hc.intervalIntegrable l r))
    (sq_nonneg _))
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hu (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hd

def grid (R : ℕ) (f : ℝ → ℂ) (u : ℝ) : Vec R :=
  WithLp.toLp 2 (fun j : Fin R => f ((j.val+u)/R))
def diff (R : ℕ) (f : ℝ → ℂ) (u : ℝ) := grid R f u - grid R f 0

theorem partition {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hr : 0 < (R:ℝ))
    {f : ℝ → E} (hf : Continuous f) :
    (∑ j : Fin R, ∫ x in (j.val:ℝ)/R..((j.val:ℝ)+1)/R, f x) =
      ∫ x in (0:ℝ)..1, f x := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (n:=R)
    (a:=fun n => (n:ℝ)/R) (fun _ _ => hf.intervalIntegrable _ _)
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa [div_self hr.ne'] using h

theorem diff_bound {m : ℕ} (hm : 0 < m) {A : ℝ} (ha : 0 ≤ A)
    (hr : 0 < (R:ℝ)) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ‖diff R (wave (m+1) A) u‖^2 ≤ ((m:ℝ)+1+A)^2 * mass (2*m) / R := by
  rw [EuclideanSpace.norm_sq_eq,mass,← partition hr (by fun_prop)]
  rw [div_eq_inv_mul,← one_div,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h1 : (j.val:ℝ)+1 ≤ R := by exact_mod_cast j.isLt
  simp only [diff,grid,PiLp.sub_apply,add_zero]
  exact cell_energy hm ha (by positivity) ((div_le_one hr).mpr h1)
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hu.1) hr.le)
    (div_le_div_of_nonneg_right (by linarith [hu.2]) hr.le) (by rw [← sub_div]; gcongr; linarith)

theorem sum_cell {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hr : 0 < (R:ℝ))
    {f : ℝ → E} (hf : Continuous f) :
    (∫ u in (0:ℝ)..1, ∑ j : Fin R, f ((j.val+u)/R)) =
      (R:ℝ) • ∫ x in (0:ℝ)..1, f x := by
  rw [← partition hr hf,intervalIntegral.integral_finsetSum
    (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h := intervalIntegral.integral_comp_add_left (a:=0) (b:=1) (fun u => f (u/R)) (j.val:ℝ)
  rw [h,add_zero,intervalIntegral.integral_comp_div _ hr.ne']

theorem grid_mass (hr : 0 < (R:ℝ)) (m : ℕ) (A : ℝ) :
    (∫ u in (0:ℝ)..1, ‖grid R (wave m A) u‖^2) = R*mass (2*m) := by
  have e (u : ℝ) : ‖grid R (wave m A) u‖^2 =
      ∑ j : Fin R, bump ((j.val+u)/R)^(2*m) := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    simp only [grid,PiLp.toLp_apply,wave_norm,← pow_mul,mul_comm m 2,Even.pow_abs (even_two_mul m)]
  simp_rw [e]
  rw [sum_cell hr (f:=fun t => bump t^(2*m)) (by fun_prop),smul_eq_mul]
  rfl

theorem cgrid {f : ℝ → ℂ} (hf : Continuous f) : Continuous (grid R f) := by
  unfold grid
  apply (PiLp.continuous_toLp _ _).comp
  exact continuous_pi (fun j => by fun_prop)

theorem grid_lower (hr : 0 < (R:ℝ)) {m : ℕ} (hm : 0 < m) {A : ℝ} (ha : 0 ≤ A) :
    √(mass (2*(m+1))) - ((m:ℝ)+1+A)*√(mass (2*m))/R ≤
      ‖grid R (wave (m+1) A) 0‖ / √(R:ℝ) := by
  let v := grid R (wave (m+1) A) 0
  let D := ((m:ℝ)+1+A)*√(mass (2*m))/√(R:ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  have h (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      ‖grid R (wave (m+1) A) u‖^2 ≤ (‖v‖+D)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply sub_le_iff_le_add'.mp
    apply le_trans (norm_sub_norm_le _ _)
    have hu' : ‖diff R (wave (m+1) A) u‖^2 ≤ D^2 := by
      unfold D
      rw [div_pow,mul_pow,Real.sq_sqrt hr.le,Real.sq_sqrt (mass_pos _).le]
      exact diff_bound hm ha hr hu
    exact le_of_sq_le_sq hu' hD
  have hc := cgrid (R:=R) (cwave (Nat.succ_pos m) A)
  have hsq := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun u => ‖grid R (wave (m+1) A) u‖^2)
    (g:=fun _ => (‖v‖+D)^2) zero_le_one (hc.norm.pow 2 |>.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) h
  rw [grid_mass hr,intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul] at hsq
  have hu : √(R:ℝ)*√(mass (2*(m+1))) ≤ ‖v‖+D := by
    rw [← Real.sqrt_mul hr.le]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,hsq⟩
  rw [le_div_iff₀ (by positivity),sub_mul]
  apply sub_le_iff_le_add.mpr
  rw [mul_comm,show ((m:ℝ)+1+A)*√(mass (2*m))/R*√(R:ℝ) = D by
    unfold D; field_simp; rw [Real.sq_sqrt hr.le]]
  exact hu

def chord (t : ℝ) := ‖exp (I*t)-1‖
theorem chord_side {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) :
    t / 2 ≤ chord t ∧ t ≤ chord t + chord t ^ 2 := by
  have h0 : 0 ≤ t/2 := by positivity
  have h1 : t/2 ≤ π/2 := by gcongr
  have hs := Real.mul_le_sin h0 h1
  have he : chord t = 2*Real.sin (t/2) := by
    rw [chord,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg two_pos.le ((by positivity : 0 ≤ 2/π*(t/2)).trans hs))]
  have h2 : (1:ℝ)/2 ≤ 2/π := by
    rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
  have h3 : t/2 ≤ chord t := by
    rw [he]
    linarith [mul_le_mul_of_nonneg_right h2 h0]
  refine ⟨h3,?_⟩
  have h4 : t-(chord t) ≤ t^3/24 := by rw [he]; linarith [Real.sin_ge_sub_cube h0]
  linarith [pow_le_pow_left₀ h0 h3 2,mul_le_mul_of_nonneg_left (ht'.trans Real.pi_lt_four.le)
    (sq_nonneg t),sq_nonneg t]

theorem Psub (v w : Vec R) (t : ℝ) : P (v-w) t = P v t - P w t := by
  simp [P,PiLp.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem Pdiff {f : ℝ → ℂ} (h0 : f 0 = 0) (h1 : f 1 = 0) (hr : 0 < (R:ℝ)) (t : ℝ) :
    P (diff R f 1) t = (exp (I*t)-1)*P (grid R f 0) t := by
  let g (j : ℕ) := f (j/R) * exp (-(j:ℂ)*I*t)
  have ge : (∑ j ∈ Finset.range R, g (j+1)) = ∑ j ∈ Finset.range R, g j := by
    have s := Finset.sum_range_succ g R
    rw [Finset.sum_range_succ'] at s
    have g0 : g 0 = 0 := by simp [g,h0]
    have gR : g R = 0 := by simp [g,div_self hr.ne',h1]
    rwa [g0,gR,add_zero,add_zero] at s
  rw [diff,Psub,sub_mul,one_mul]
  congr 1
  have p0 : P (grid R f 0) t = ∑ j ∈ Finset.range R, g j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [P,grid,g]
  rw [p0,← ge,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [grid,PiLp.toLp_apply,g,Nat.cast_add,Nat.cast_one]
  rw [mul_left_comm,← exp_add]
  congr 2
  ring

theorem loss_est {v w : Vec R} (he : ∀ t : ℝ, P w t = (exp (I*t)-1)*P v t)
    {s : ℝ} (hs : 0 < s) (hd : ‖w‖^2 ≤ s^2 * ‖v‖^2) :
    loss v ≤ 2*π * ((s+s^2)*‖v‖^2 + (∫ t in 0..π, density v (-t))) := by
  let B (t : ℝ) := s/2 * density v t + (1+1/(2*s))*density w t
  have hb : Continuous B := by unfold B; fun_prop
  have hb0 (t : ℝ) : 0 ≤ B t := add_nonneg (mul_nonneg (by positivity) (dens_nn _ _))
    (mul_nonneg (by positivity) (dens_nn _ _))
  have hl (t : ℝ) (ht : t ∈ Set.Icc 0 π) : t*density v t ≤ B t := by
    have q := (chord_side ht.1 ht.2).2
    have h : t ≤ s/2 + (1+1/(2*s))*chord t^2 := by
      apply q.trans
      field_simp
      nlinarith [sq_nonneg (s-chord t)]
    have e : density w t = chord t ^ 2 * density v t := by
      rw [density,he,norm_mul,mul_pow]; rfl
    unfold B
    rw [e,← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right h (dens_nn v _)
  have hf : (∫ t in 0..π, t * density v t) ≤ ∫ t in 0..2*π, B t := by
    apply (intervalIntegral.integral_mono_on Real.pi_pos.le (loss_int v _ _)
      (hb.intervalIntegrable _ _) hl).trans
    exact intervalIntegral.integral_mono_interval le_rfl Real.pi_pos.le (by linarith [Real.pi_pos])
      (Filter.Eventually.of_forall hb0) (hb.intervalIntegrable _ _)
  have ht : (∫ t in π..2*π, t * density v t) ≤ 2*π * (∫ t in π..2*π, density v t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (loss_int v _ _)
      ((dens_int v _ _).const_mul _) (fun t ht => mul_le_mul_of_nonneg_right ht.2 (dens_nn v _))
  rw [loss,← intervalIntegral.integral_add_adjacent_intervals (loss_int v 0 π)
    (loss_int v π _),← flipped_integral,mul_add (2*π)]
  refine add_le_add (hf.trans ?_) ht
  unfold B
  rw [intervalIntegral.integral_add ((dens_int v _ _).const_mul _) ((dens_int w _ _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,parseval,parseval]
  apply le_trans (b:=s/2 * (2*π * ‖v‖^2) + (1+1/(2*s))*(2*π*(s^2 * ‖v‖^2)))
  · gcongr
  · exact le_of_eq (by field_simp; ring)

def factor (t : ℝ) := ∫ u in (0:ℝ)..1, exp (I*t*u)
def residue (R : ℕ) (f : ℝ → ℂ) (t : ℝ) :=
    ∫ u in (0:ℝ)..1, exp (I*t*u) * P (diff R f u) (-t)
def err (R : ℕ) (f : ℝ → ℂ) (t u : ℝ) := density (diff R f u) (-t)
theorem factor_lower {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) : 1/2 ≤ ‖factor t‖ := by
  rcases ht.eq_or_lt with h|h
  · subst t; norm_num [factor]
  have hd (u : ℝ) : HasDerivAt (fun u : ℝ => exp (I*t*u)) (I*t*exp (I*t*u)) u := by
    convert ((ofRealCLM.hasDerivAt (x:=u)).const_mul (I*t)).cexp using 1 <;> try rfl
    simp [mul_comm]
  have he : I*t*factor t = exp (I*t)-1 := by
    unfold factor
    rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hd u) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  have hn := (chord_side ht ht').1
  rw [chord,← he,norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos h] at hn
  exact le_of_mul_le_mul_left (by linarith : t*(1/2) ≤ t*‖factor t‖) h

theorem cerr {f : ℝ → ℂ} (hf : Continuous f) : Continuous (Function.uncurry (err R f)) := by
  unfold Function.uncurry err density P diff
  simp only [grid,PiLp.sub_apply]
  fun_prop

theorem residue_bound {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    ‖residue R f t‖^2 ≤ ∫ u in (0:ℝ)..1, err R f t u := by
  have hc : Continuous (fun u : ℝ => exp (I*t*u) * P (diff R f u) (-t)) := by
    unfold P diff
    simp only [grid,PiLp.sub_apply]
    fun_prop
  have h := cauchyInt hc zero_le_one
  have hn (u : ℝ) : ‖exp (I*t*u)‖ = 1 := by simp [norm_exp,mul_re,mul_im]
  simpa only [residue,err,density,norm_mul,hn,one_mul,sub_zero] using h

theorem sampling {f : ℝ → ℂ} (hf : Continuous f) (hr : 0 < (R:ℝ)) (t : ℝ) :
    factor t * P (grid R f 0) (-t) + residue R f t =
      (R:ℂ) * ∫ x : ℝ in (0:ℝ)..1, f x * exp (I*↑((R:ℝ)*t)*x) := by
  rw [← ofReal_natCast,← real_smul,← sum_cell hr (f:=fun x => f x * exp (I*↑((R:ℝ)*t)*x)) (by fun_prop)]
  unfold factor residue
  rw [← intervalIntegral.integral_mul_const]
  have hc : Continuous (fun u : ℝ => exp (I*t*u) * P (diff R f u) (-t)) := by
    unfold P diff
    simp only [grid,PiLp.sub_apply]
    fun_prop
  rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [diff,Psub,← mul_add,add_sub_cancel]
  unfold P
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [grid,PiLp.toLp_apply]
  rw [mul_left_comm,← exp_add]
  congr 2
  have hr' : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  field_simp
  ring

theorem bound_err {f : ℝ → ℂ} (hf : Continuous f) {D : ℝ}
    (hd : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖diff R f u‖^2 ≤ D) :
    (∫ t in 0..π, ∫ u in (0:ℝ)..1, err R f t u) ≤ 2*π*D := by
  rw [swapBox Real.pi_pos.le zero_le_one _ (cerr hf).continuousOn]
  have hc : Continuous (Function.uncurry (fun u t => err R f t u)) :=
    by
      unfold Function.uncurry err density P diff
      simp only [grid,PiLp.sub_apply]
      fun_prop
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
    hc 0 π
  have h (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      (∫ t in 0..π, err R f t u) ≤ 2*π*D := by
    unfold err
    rw [← flipped_integral]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd u hu) (by positivity : 0 ≤ 2*π))
    rw [← parseval]
    exact intervalIntegral.integral_mono_interval Real.pi_pos.le (by linarith [Real.pi_pos]) le_rfl
      (Filter.Eventually.of_forall (dens_nn _)) (dens_int _ _ _)
  have h' := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one (hi.intervalIntegrable _ _)
    (g:=fun _ => 2*π*D) (continuous_const.intervalIntegrable _ _) h
  simpa using h'

def tailFun (r B t : ℝ) := (r*B/(1+r*t))^2
theorem tail_cts {r : ℝ} (hr : 0 < r) (B : ℝ) :
    IntervalIntegrable (tailFun r B) volume 0 π := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le Real.pi_pos.le]
  have h : ∀ t ∈ Set.Icc (0:ℝ) π, 1+r*t ≠ 0 :=
    fun t ht => (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hr.le ht.1)).ne'
  unfold tailFun
  exact (continuousOn_const.div (by fun_prop) h).pow _

theorem tail_int {r : ℝ} (hr : 0 < r) (B : ℝ) :
    (∫ t in 0..π, tailFun r B t) ≤ r*B^2 := by
  let F (t : ℝ) := -(r*B^2)*(1+r*t)⁻¹
  have hd (t : ℝ) (ht : t ∈ Set.uIcc 0 π) : HasDerivAt F (tailFun r B t) t := by
    rw [Set.uIcc_of_le Real.pi_pos.le] at ht
    have h : 1+r*t ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hr.le ht.1)).ne'
    convert ((((hasDerivAt_id' t).const_mul r).const_add 1).inv h).const_mul (-(r*B^2))
      using 1 <;> try rfl
    unfold tailFun
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (tail_cts hr B)]
  unfold F
  rw [mul_zero,add_zero,inv_one,mul_one,neg_mul,sub_neg_eq_add]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

theorem sampled_neg {f : ℝ → ℂ} (hf : Continuous f) (hr : 0 < (R:ℝ)) {B D : ℝ}
    (hd : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖diff R f u‖^2 ≤ D)
    (hB : ∀ k : ℝ, 0 ≤ k → ‖∫ x in (0:ℝ)..1, f x * exp (I*k*x)‖ ≤ B/(1+k)) :
    (∫ t in 0..π, density (grid R f 0) (-t)) ≤ 8*(R*B^2+2*π*D) := by
  let E (t : ℝ) := ∫ u in (0:ℝ)..1, err R f t u
  have hc : Continuous E :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (cerr hf) _ _
  have hi := (tail_cts hr B).add (hc.intervalIntegrable 0 π)
  have hb (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) π) :
      density (grid R f 0) (-t) ≤ 8 * (tailFun R B t + E t) := by
    have e := sampling hf hr t
    have s := norm_sub_le ((R:ℂ) * ∫ x in (0:ℝ)..1, f x * exp (I*↑((R:ℝ)*t)*x))
      (residue R f t)
    rw [← e,add_sub_cancel_right,norm_mul,e,norm_mul,norm_natCast] at s
    have a := mul_le_mul_of_nonneg_left (hB (R*t) (mul_nonneg hr.le ht.1)) hr.le
    rw [← mul_div_assoc] at a
    have d := mul_le_mul_of_nonneg_right (factor_lower ht.1 ht.2)
      (norm_nonneg (P (grid R f 0) (-t)))
    have hq : ‖P (grid R f 0) (-t)‖ ≤ 2*(R*B/(1+R*t)+‖residue R f t‖) := by
      linarith only [s,a,d]
    have g : ‖residue R f t‖^2 ≤ E t := residue_bound hf _
    unfold density tailFun
    linarith only [g,pow_le_pow_left₀ (norm_nonneg _) hq 2,
      sq_nonneg (R*B/(1+R*t)-‖residue R f t‖)]
  apply le_trans (intervalIntegral.integral_mono_on Real.pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hi.const_mul _) hb)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (tail_cts hr B) (hc.intervalIntegrable _ _)]
  exact mul_le_mul_of_nonneg_left (add_le_add (tail_int hr _) (bound_err hf hd)) (by norm_num)

/-! Putting the trial estimates together. -/
theorem trial_params {d : ℝ} (hd : 2/π < d) :
    ∃ (c a p : ℝ) (m : ℕ), 0 < c ∧ c < d ∧ 0 < a ∧ 0 < p ∧ p < π ∧ 1 < 2*a*p ∧
      0 < m ∧ a*√(mass (2*m)) < c*√(mass (2*(m+1))) := by
  obtain ⟨c,hc,hc'⟩ := exists_between hd
  have hc0 : 0 < c := lt_trans (by positivity) hc
  have h : 1/(2*π) < c/4 := by
    field_simp
    linarith [(div_lt_iff₀ Real.pi_pos).mp hc]
  obtain ⟨a,ha,ha'⟩ := exists_between h
  have ha0 : 0 < a := lt_trans (by positivity) ha
  have h' : 1/(2*a) < π := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (by positivity)).mp ha]
  obtain ⟨p,hp,hp'⟩ := exists_between h'
  obtain ⟨m,hm,hm'⟩ := mass_slope (b:=c/a) (by rw [lt_div_iff₀ ha0]; linarith)
  refine ⟨c,a,p,m,hc0,hc',ha0,lt_trans (by positivity) hp,hp',?_,hm,?_⟩
  · linarith [(div_lt_iff₀ (by positivity)).mp hp]
  · rw [div_mul_eq_mul_div, lt_div_iff₀ ha0] at hm'
    linarith

theorem vanish {a p : ℝ} (hp : 1 < 2*a*p) (C : ℝ) :
    Tendsto (fun R : ℕ => (R:ℝ) * (C * Real.exp (-(a*L R*p)))^2) atTop (𝓝 0) := by
  have h := (Lsmall (2*a*p-1) (by linarith) 0).const_mul (C^2)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  have he : Real.exp (L R) = R := Real.exp_log (by exact_mod_cast hR)
  rw [pow_zero,one_div,← Real.exp_neg,show -((2*a*p-1)*L R) = L R+
      (-(a*L R*p) + -(a*L R*p)) by ring,Real.exp_add,he,Real.exp_add]
  ring

theorem Ldiv2 : Tendsto (fun R => L R^2 / R) atTop (𝓝 0) := by
  apply (Lsmall 1 one_pos 2).congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  simp [L,Real.exp_log (by exact_mod_cast hR : 0 < (R:ℝ))]

theorem trial_limits {a c d p N M : ℝ} (b C : ℝ)
    (hp : 1 < 2*a*p) (hn : 0 < N) (hm : a*M < c*N) (hcd : c < d) :
    ∀ᶠ R : ℕ in atTop, ∃ W : ℝ, 0 < W ∧
      W = N - (b + a*L R)*M/R ∧
      (b+a*L R)*M ≤ c*L R*W ∧
      8*(R*(C*Real.exp (-(a*L R*p)))^2 + 2*π*((b+a*L R)^2 * M^2/R)) ≤
        (d-c-c^2*(L R/R))*W^2 := by
  let W (R : ℕ) := N - (b+a*L R)*M/R
  let q (R : ℕ) := b / L R + a
  have hq : Tendsto q atTop (𝓝 a) := by
    simpa [q] using ((tendsto_const_nhds (x:=b)).div_atTop Ltop).add_const a
  have hw : Tendsto W atTop (𝓝 N) := by
    have h := (((tendsto_const_nhds (x:=b)).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ))).add (Ldiv.const_mul a)).mul_const M
    have h' := (tendsto_const_nhds (x:=N)).sub h
    simp only [zero_mul,mul_zero,add_zero,sub_zero] at h'
    apply h'.congr'
    filter_upwards with R
    unfold W
    ring
  have h1 : Tendsto (fun R => (b+a*L R)^2 * M^2/R) atTop (𝓝 0) := by
    have h := (((hq.pow 2).mul Ldiv2).mul_const (M^2))
    rw [mul_zero,zero_mul] at h
    apply h.congr'
    filter_upwards [Ltop.eventually (eventually_gt_atTop 0)] with R hR
    change 0 < L R at hR
    unfold q
    field_simp
  have h2 := ((vanish hp C).add (h1.const_mul (2*π))).const_mul 8
  have h3 := ((tendsto_const_nhds (x:=d-c)).sub (Ldiv.const_mul (c^2))).mul (hw.pow 2)
  simp only [mul_zero,add_zero,sub_zero] at h2 h3
  filter_upwards [hw.eventually (lt_mem_nhds hn),Ltop.eventually (eventually_gt_atTop 0),
    (hq.mul_const M).eventually_lt (hw.const_mul c) hm,
    h2.eventually_lt h3 (mul_pos (sub_pos.mpr hcd) (pow_pos hn 2))] with R hW hL h4 h5
  refine ⟨W R,hW,rfl,?_,h5.le⟩
  change 0 < L R at hL
  change (b / L R + a)*M < c*W R at h4
  field_simp at h4
  linarith

theorem assemble {v w : Vec R} {r b c d B W H : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hc : 0 < c) (hl : 1 ≤ H)
    (hW : 0 < W) (hv : W ≤ ‖v‖/√r) (hw : ‖w‖^2 ≤ b^2/r)
    (hg : b ≤ c*H*W)
    (he : ∀ t : ℝ, P w t = (exp (I*t)-1)*P v t)
    (hn : (∫ t in 0..π, density v (-t)) ≤ 8*(r*B^2 + 2*π*(b^2/r)))
    (ht : 8*(r*B^2+2*π*(b^2/r)) ≤ (d-c-c^2*(H/r))*W^2) :
    ∃ y : Vec R, ‖y‖ = 1 ∧ π - d*(H/r) ≤ gain y := by
  have hH : 0 < H := by linarith
  have hv0 : 0 < ‖v‖ := by
    simpa using (lt_div_iff₀ (by positivity)).mp (hW.trans_le hv)
  have hvs := pow_le_pow_left₀ hW.le hv 2
  rw [div_pow,Real.sq_sqrt hr.le] at hvs
  have hs : 0 < c*(H/r) := by positivity
  have hd : ‖w‖^2 ≤ (c*(H/r))^2 * ‖v‖^2 := by
    apply hw.trans
    have h1 := pow_le_pow_left₀ hb.le hg 2
    rw [mul_pow (c*H)] at h1
    apply le_trans (div_le_div_of_nonneg_right h1 hr.le)
    apply le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvs (sq_nonneg (c*H))) hr.le)
    exact le_of_eq (by ring)
  have hdn : 0 ≤ d-c-c^2*(H/r) := by
    exact nonneg_of_mul_nonneg_left (le_trans (by positivity) ht) (by positivity)
  have htail := ((hn.trans ht).trans (mul_le_mul_of_nonneg_left hvs hdn)).trans
    (le_mul_of_one_le_left (by positivity) hl)
  have hloss : loss v ≤ d*(H/r)*‖v‖^2*(2*π) := by
    apply le_trans (loss_est he hs hd)
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl htail)
      (by positivity : 0 ≤ 2*π))
    exact le_of_eq (by ring)
  obtain ⟨y,hy,ee⟩ := unit_gain v (norm_pos_iff.mp hv0)
  refine ⟨y,hy,?_⟩
  rw [ee,le_div_iff₀ (by positivity),gain_eq,sub_mul,sub_le_sub_iff_left,
    div_le_iff₀ (by positivity)]
  exact hloss

theorem step4 : H4 := by
  intro ε hε
  let d := (1+ε)*(2/π)
  have hd : 2/π < d := lt_mul_of_one_lt_left (by positivity) (by linarith)
  obtain ⟨c,a,p,m,hc,hcd,ha,hp,hp',hap,hm,hma⟩ := trial_params hd
  obtain ⟨C,hC,hF⟩ := negFourier m hp hp'
  have hN := Real.sqrt_pos.mpr (mass_pos (2*(m+1)))
  have hM := Real.sqrt_pos.mpr (mass_pos (2*m))
  filter_upwards [eventually_gt_atTop 0,Ltop.eventually (eventually_ge_atTop 1),
    trial_limits ((m:ℝ)+1) C hap hN hma hcd] with R hR hl h
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  change 1 ≤ L R at hl
  obtain ⟨W,hW,he,hg,ht⟩ := h
  let A := a*L R
  let f := wave (m+1) A
  have ha0 : 0 ≤ A := mul_nonneg ha.le (by linarith)
  have hh {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) := diff_bound hm ha0 hr hu
  have hb : 0 < ((m:ℝ)+1+A)*√(mass (2*m)) := by positivity
  have hn := sampled_neg (cwave (Nat.succ_pos m) A) hr (fun _ hu => hh hu) (hF A)
  rw [show (1+ε)*(2/π * Real.log R / R) = d*(L R/R) by unfold d L; ring]
  refine assemble (v:=grid R f 0) (w:=diff R f 1) (B:=C*Real.exp (-(A*p)))
    hr hb hc hl hW (he.symm ▸ grid_lower hr hm ha0) ?_ hg
    (Pdiff (wave0 (Nat.succ_pos m) A) (wave1 (Nat.succ_pos m) A) hr) ?_ ?_
  · rw [mul_pow ((m:ℝ)+1+A),Real.sq_sqrt (mass_pos _).le]
    exact hh ⟨zero_le_one,le_rfl⟩
  · rw [mul_pow ((m:ℝ)+1+A), Real.sq_sqrt (mass_pos _).le]
    exact hn
  · rw [mul_pow ((m:ℝ)+1+A)]
    exact ht

end HilbertEdge

theorem OMA.solution : type_of% @OMA.S_oeis_a076823.main := by
  exact HilbertEdge.finish HilbertEdge.step1 HilbertEdge.step2 HilbertEdge.step3 HilbertEdge.step4

end
