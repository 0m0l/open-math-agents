import OMAStatements.S_mo_137102
import Mathlib

namespace OMA_H_S

lemma hc (g : ℝ → ℝ) (g' x : ℝ) (hg : HasDerivAt g g' x) (h0 : 0 < g x) :
    HasDerivAt (fun s => (Real.sqrt (g s))⁻¹) (-(g' / 2) * ((Real.sqrt (g x))⁻¹)^3) x := by
  have h1 : Real.sqrt (g x) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have := (hg.sqrt h0.ne').inv h1
  refine this.congr_deriv ?_
  field_simp

lemma key (c x y : ℝ) (h : c^2 * (1 + (x^2+y^2)) = 1) :
    -Complex.I * ((starRingEnd ℂ) (c:ℂ) * ((-(x) * c^3 : ℝ) : ℂ) +
      (starRingEnd ℂ) ((c:ℂ) * ⟨x,y⟩) * (((-(x) * c^3 : ℝ) : ℂ) * ⟨x,y⟩ + (c:ℂ) * 1)) = ((-y * c^2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
    ring
  · simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
    linear_combination (c^2 * x) * h

lemma key2 (c x y : ℝ) (h : c^2 * (1 + (x^2+y^2)) = 1) :
    -Complex.I * ((starRingEnd ℂ) (c:ℂ) * ((-(y) * c^3 : ℝ) : ℂ) +
      (starRingEnd ℂ) ((c:ℂ) * ⟨x,y⟩) * (((-(y) * c^3 : ℝ) : ℂ) * ⟨x,y⟩ + (c:ℂ) * Complex.I)) = ((x * c^2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
    ring
  · simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
    linear_combination (c^2 * y) * h

lemma mk_eq (x y : ℝ) : (⟨x,y⟩ : ℂ) = (x:ℂ) + (y:ℂ) * Complex.I := by
  apply Complex.ext <;> simp

lemma prim (r : ℝ) : HasDerivAt (fun r : ℝ => -(1 + r^2)⁻¹) (2 / (1 + r^2)^2 * r) r := by
  have h : (1 + r^2) ≠ 0 := by positivity
  have := (((hasDerivAt_pow 2 r).const_add 1).inv h).neg
  refine this.congr_deriv ?_
  push_cast
  field_simp

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_137102.main := by
  intro r2 uN uS AxN AyN AxS AyS F
  have hF : ∀ x y : ℝ, F x y = 2 / (1 + r2 x y) ^ 2 := by
    intro x y
    have h : (1 + (x^2+y^2)) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s => AyN s y) ((1 * (1 + (x^2+y^2)) - x * (2*x)) / (1 + (x^2+y^2))^2) x := by
      have := (hasDerivAt_id x).div (((hasDerivAt_pow 2 x).add_const (y^2)).const_add 1) h
      refine this.congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun t => AxN x t) (((-1) * (1 + (x^2+y^2)) - (-y) * (2*y)) / (1 + (x^2+y^2))^2) y := by
      have := ((hasDerivAt_id y).neg).div (((hasDerivAt_pow 2 y).const_add (x^2)).const_add 1) h
      refine this.congr_deriv ?_
      simp
    show deriv (fun s => AyN s y) x - deriv (fun t => AxN x t) y = 2 / (1 + (x^2+y^2))^2
    rw [h1.deriv, h2.deriv]
    field_simp
    ring
  have hc2 : ∀ x y : ℝ, ((Real.sqrt (1 + (x^2+y^2)))⁻¹)^2 = (1 + (x^2+y^2))⁻¹ := by
    intro x y
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hF2 : ∀ φ r : ℝ, F (r * Real.cos φ) (r * Real.sin φ) * r = 2 / (1 + r^2)^2 * r := by
    intro φ r
    rw [hF]
    have : r2 (r * Real.cos φ) (r * Real.sin φ) = r^2 := by
      show (r * Real.cos φ)^2 + (r * Real.sin φ)^2 = r^2
      linear_combination r^2 * Real.sin_sq_add_cos_sq φ
    rw [this]
  have h1c : ∀ φ : ℝ, r2 (Real.cos φ) (Real.sin φ) = 1 := fun φ => Real.cos_sq_add_sin_sq φ
  refine ⟨⟨?_, ?_, ?_⟩, ⟨hF, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    have h : (1 + (x^2+y^2)) ≠ 0 := by positivity
    simp only [uN, r2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_mk]
    have := hc2 x y
    rw [← sq, this]
    field_simp
  · intro x y hr
    have hr' : x^2+y^2 ≠ 0 := hr
    have h0 : 0 ≤ x^2+y^2 := by positivity
    have h : (1 + (x^2+y^2)) ≠ 0 := by positivity
    simp only [uS, r2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_mk]
    have a := Real.sq_sqrt h0
    have b := Real.sq_sqrt (show 0 ≤ 1 + (x^2+y^2) by positivity)
    have e : ∀ s d : ℝ, (d*s)⁻¹ * (d*s)⁻¹ * (x*x + -y * -y) + s/d * (s/d) = (x^2+y^2)/(d^2 * s^2) + s^2/d^2 := by
      intro s d; ring
    rw [e, a, b]
    field_simp
  · intro x y
    have hp : 0 < 1 + (x^2+y^2) := by positivity
    have hsq : ((Real.sqrt (1 + (x^2+y^2)))⁻¹)^2 * (1 + (x^2+y^2)) = 1 := by
      rw [hc2]; exact inv_mul_cancel₀ hp.ne'
    have hx := hc (fun s => 1 + (s^2+y^2)) (2*x) x (by simpa using ((hasDerivAt_pow 2 x).add_const (y^2)).const_add 1) hp
    have hy := hc (fun t => 1 + (x^2+t^2)) (2*y) y (by simpa using ((hasDerivAt_pow 2 y).const_add (x^2)).const_add 1) hp
    have ex : -(2 * x / 2) = -x := by ring
    have ey : -(2 * y / 2) = -y := by ring
    rw [ex] at hx
    rw [ey] at hy
    have a0 : HasDerivAt (fun s => uN s y 0) _ x := hx.ofReal_comp
    have b0 : HasDerivAt (fun t => uN x t 0) _ y := hy.ofReal_comp
    have mx : HasDerivAt (fun s : ℝ => (⟨s,y⟩ : ℂ)) 1 x := by
      simp only [mk_eq]
      simpa using ((hasDerivAt_id x).ofReal_comp).add_const ((y:ℂ) * Complex.I)
    have my : HasDerivAt (fun t : ℝ => (⟨x,t⟩ : ℂ)) Complex.I y := by
      simp only [mk_eq]
      simpa using (((hasDerivAt_id y).ofReal_comp).mul_const Complex.I).const_add (x:ℂ)
    have a1 : HasDerivAt (fun s => uN s y 1) _ x := hx.ofReal_comp.mul mx
    have b1 : HasDerivAt (fun t => uN x t 1) _ y := hy.ofReal_comp.mul my
    constructor
    · rw [a0.deriv, a1.deriv]
      refine (key _ x y hsq).trans ?_
      congr 1
      rw [hc2]; rfl
    · rw [b0.deriv, b1.deriv]
      refine (key2 _ x y hsq).trans ?_
      congr 1
      rw [hc2]; rfl
  · intro x y hr
    have hr' : x^2+y^2 ≠ 0 := hr
    have h : (1 + (x^2+y^2)) ≠ 0 := by positivity
    have h1 := ((hasDerivAt_id x).neg).div ((((hasDerivAt_pow 2 x).add_const (y^2))).mul (((hasDerivAt_pow 2 x).add_const (y^2)).const_add 1)) (mul_ne_zero hr' h)
    have h2 := (hasDerivAt_id y).div ((((hasDerivAt_pow 2 y).const_add (x^2))).mul (((hasDerivAt_pow 2 y).const_add (x^2)).const_add 1)) (mul_ne_zero hr' h)
    have d1 : HasDerivAt (fun s => AyS s y) _ x := h1
    have d2 : HasDerivAt (fun t => AxS x t) _ y := h2
    rw [d1.deriv, d2.deriv, hF]
    simp only [r2, id, Pi.neg_apply, Pi.mul_apply]
    push_cast
    field_simp
    ring
  · intro x y hr
    have hr' : x^2+y^2 ≠ 0 := hr
    have h : (1 + (x^2+y^2)) ≠ 0 := by positivity
    constructor
    · simp only [AxN, AxS, r2]; field_simp; ring
    · simp only [AyN, AyS, r2]; field_simp; ring
  · have : ∀ φ, AxN (Real.cos φ) (Real.sin φ) * (-Real.sin φ) +
          AyN (Real.cos φ) (Real.sin φ) * Real.cos φ = 1/2 := by
      intro φ
      simp only [AxN, AyN, h1c]
      linear_combination (1/2 : ℝ) * Real.sin_sq_add_cos_sq φ
    simp only [this, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have : ∀ φ, AxS (Real.cos φ) (Real.sin φ) * (-Real.sin φ) +
          AyS (Real.cos φ) (Real.sin φ) * Real.cos φ = -(1/2) := by
      intro φ
      simp only [AxS, AyS, h1c]
      linear_combination (-1/2 : ℝ) * Real.sin_sq_add_cos_sq φ
    simp only [this, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have : ∀ φ, (AxN (Real.cos φ) (Real.sin φ) - AxS (Real.cos φ) (Real.sin φ)) * (-Real.sin φ) +
          (AyN (Real.cos φ) (Real.sin φ) - AyS (Real.cos φ) (Real.sin φ)) * Real.cos φ = 1 := by
      intro φ
      simp only [AxN, AyN, AxS, AyS, h1c]
      linear_combination Real.sin_sq_add_cos_sq φ
    simp only [this, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have : ∫ r in (0:ℝ)..1, 2 / (1 + r^2)^2 * r = 1/2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => prim r)]
      · norm_num
      · apply Continuous.intervalIntegrable
        exact (continuous_const.div (by fun_prop) (fun r => by positivity)).mul continuous_id
    simp only [hF2, this, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have : ∫ r in Set.Ioi (0:ℝ), 2 / (1 + r^2)^2 * r = 1 := by
      have ht : Filter.Tendsto (fun r : ℝ => -(1 + r^2)⁻¹) Filter.atTop (nhds (-0)) := by
        apply Filter.Tendsto.neg
        apply Filter.Tendsto.inv_tendsto_atTop
        exact Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_pow_atTop two_ne_zero)
      rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => prim r) (fun r hr => by
        have : 0 < r := hr
        positivity) ht]
      norm_num
    simp only [hF2, this, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · intro uloop
    have hd : ∀ φ : ℝ, -Complex.I *
         ((starRingEnd ℂ) (uloop φ 0) * deriv (fun s => uloop s 0) φ +
           (starRingEnd ℂ) (uloop φ 1) * deriv (fun s => uloop s 1) φ) = 1 := by
      intro φ
      have d0 : HasDerivAt (fun s => uloop s 0) (Complex.exp (Complex.I * φ) * Complex.I) φ := by
        have := (((hasDerivAt_id φ).ofReal_comp).const_mul Complex.I).cexp
        simpa [uloop] using this
      have d1 : deriv (fun s => uloop s 1) φ = 0 := by simp [uloop]
      rw [d0.deriv, d1]
      have e : (starRingEnd ℂ) (uloop φ 0) * Complex.exp (Complex.I * φ) = 1 := by
        show (starRingEnd ℂ) (Complex.exp (Complex.I * φ)) * _ = 1
        rw [← Complex.exp_conj, ← Complex.exp_add]
        simp
      rw [mul_zero, add_zero, ← mul_assoc ((starRingEnd ℂ) (uloop φ 0)), e, one_mul, neg_mul, Complex.I_mul_I, neg_neg]
    refine ⟨?_, hd, ?_⟩
    · intro φ
      simp [uloop, Complex.normSq_eq_norm_sq, Complex.norm_exp]
    · simp only [hd, Complex.one_re, intervalIntegral.integral_const, smul_eq_mul]
      ring
