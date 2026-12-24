import OMAStatements.S_mo_137102
import Mathlib

namespace OMA_H_S

lemma hc (g : ℝ → ℝ) (a x : ℝ) (h0 : 0 < g x) (hg : HasDerivAt g (2 * a) x) :
    HasDerivAt (fun s => (√(g s))⁻¹) (-a * (√(g x))⁻¹ ^ 3) x :=
  ((hg.sqrt h0.ne').inv (by positivity)).congr_deriv (by field)

lemma key (c x y : ℝ) (h : c ^ 2 = (1 + (x^2+y^2))⁻¹) :
    -Complex.I * ((starRingEnd ℂ) (c:ℂ) * ((-x * c^3 : ℝ) : ℂ) +
      (starRingEnd ℂ) ((c:ℂ) * ⟨x,y⟩) * (((-x * c^3 : ℝ) : ℂ) * ⟨x,y⟩ + (c:ℂ) * 1)) =
        ((-y * (1 + (x^2+y^2))⁻¹ : ℝ) : ℂ) ∧
    -Complex.I * ((starRingEnd ℂ) (c:ℂ) * ((-y * c^3 : ℝ) : ℂ) +
      (starRingEnd ℂ) ((c:ℂ) * ⟨x,y⟩) * (((-y * c^3 : ℝ) : ℂ) * ⟨x,y⟩ + (c:ℂ) * Complex.I)) =
        ((x * (1 + (x^2+y^2))⁻¹ : ℝ) : ℂ) := by
  have h2 : c ^ 2 * (1 + (x^2+y^2)) = 1 := by rw [h]; field_simp
  rw [← h]
  refine ⟨?_, ?_⟩ <;> apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_pow] <;>
    [ring; linear_combination (c^2 * x) * h2; ring; linear_combination (c^2 * y) * h2]

lemma prim (r : ℝ) : HasDerivAt (fun r : ℝ => -(1 + r^2)⁻¹) (2 / (1 + r^2)^2 * r) r :=
  (((hasDerivAt_pow 2 r).const_add 1).inv (by positivity)).neg.congr_deriv (by push_cast; field_simp)

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_137102.main := by
  intro r2 uN uS AxN AyN AxS AyS F
  have hF : ∀ x y : ℝ, F x y = 2 / (1 + r2 x y) ^ 2 := by
    intro x y
    have h : 1 + (x^2+y^2) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s => AyN s y) _ x :=
      (hasDerivAt_id x).div (((hasDerivAt_pow 2 x).add_const _).const_add 1) h
    have h2 : HasDerivAt (fun t => AxN x t) _ y :=
      (hasDerivAt_id y).neg.div (((hasDerivAt_pow 2 y).const_add _).const_add 1) h
    simp [F, r2, h1.deriv, h2.deriv]
    field
  refine ⟨⟨fun x y => ?_, fun x y (hr : x^2+y^2 ≠ 0) => ?_, fun x y => ?_⟩,
    ⟨hF, fun x y (hr : x^2+y^2 ≠ 0) => ?_⟩, ⟨fun x y (hr : x^2+y^2 ≠ 0) => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  iterate 2
    simp (disch := positivity) only [uN, uS, r2, Matrix.cons_val, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_mk, ← sq, inv_pow, mul_pow, div_pow, neg_sq, Real.sq_sqrt]
    field
  · have hp : 0 < 1 + (x^2+y^2) := by positivity
    have hx := hc (fun s => 1 + (s^2+y^2)) x x hp (by simpa using hasDerivAt_pow 2 x)
    have hy := hc (fun t => 1 + (x^2+t^2)) y y hp (by simpa using hasDerivAt_pow 2 y)
    have mx : HasDerivAt (fun s => (⟨s,y⟩ : ℂ)) 1 x := by
      simpa [Complex.mk_eq_add_mul_I] using (hasDerivAt_id x).ofReal_comp
    have my : HasDerivAt (fun t => (⟨x,t⟩ : ℂ)) Complex.I y := by
      simpa [Complex.mk_eq_add_mul_I] using (hasDerivAt_id y).ofReal_comp.mul_const Complex.I
    have a0 : HasDerivAt (fun s => uN s y 0) _ x := hx.ofReal_comp
    have b0 : HasDerivAt (fun t => uN x t 0) _ y := hy.ofReal_comp
    have a1 : HasDerivAt (fun s => uN s y 1) _ x := hx.ofReal_comp.mul mx
    have b1 : HasDerivAt (fun t => uN x t 1) _ y := hy.ofReal_comp.mul my
    rw [a0.deriv, a1.deriv, b0.deriv, b1.deriv]
    exact key _ x y (by rw [inv_pow, Real.sq_sqrt hp.le])
  · have h := mul_ne_zero hr (show 1 + (x^2+y^2) ≠ 0 by positivity)
    have d1 : HasDerivAt (fun s => AyS s y) _ x := (hasDerivAt_id x).neg.div
      (((hasDerivAt_pow 2 x).add_const _).mul (((hasDerivAt_pow 2 x).add_const _).const_add 1)) h
    have d2 : HasDerivAt (fun t => AxS x t) _ y := (hasDerivAt_id y).div
      (((hasDerivAt_pow 2 y).const_add _).mul (((hasDerivAt_pow 2 y).const_add _).const_add 1)) h
    simp [d1.deriv, d2.deriv, hF, r2]
    field
  · constructor <;> simp only [AxN, AxS, AyN, AyS, r2] <;> field
  iterate 3
    simp only [AxN, AyN, AxS, AyS, r2, Real.cos_sq_add_sin_sq]
    ring_nf
    simp only [Real.cos_sq']
    ring_nf
    simp <;> ring
  · have h4a : ∫ r in (0:ℝ)..1, 2 / (1 + r^2)^2 * r = 1/2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => prim r) (Continuous.intervalIntegrable
        ((continuous_const.div (by fun_prop) fun r => by positivity).mul continuous_id) _ _)]
      norm_num
    have h4b : ∫ r in Set.Ioi (0:ℝ), 2 / (1 + r^2)^2 * r = 1 := by
      rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => prim r)
        (fun r hr => by have : 0 < r := hr; positivity) (Filter.Tendsto.neg (Filter.Tendsto.inv_tendsto_atTop
          (Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_pow_atTop two_ne_zero))))]
      norm_num
    constructor <;> simp only [hF, r2, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, h4a, h4b,
      intervalIntegral.integral_const, smul_eq_mul] <;> ring
  · intro uloop
    have d : ∀ φ : ℝ, HasDerivAt (fun s => uloop s 0) (Complex.exp (Complex.I * φ) * Complex.I) φ :=
      fun φ => by simpa [uloop] using ((hasDerivAt_id φ).ofReal_comp.const_mul Complex.I).cexp
    refine ⟨fun φ => by simp [uloop, Complex.normSq_eq_norm_sq, Complex.norm_exp], fun φ => ?_, ?_⟩ <;>
      simp only [fun φ => (d φ).deriv] <;> simp [uloop, ← mul_assoc, ← Complex.exp_conj, ← Complex.exp_add]
