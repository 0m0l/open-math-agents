import OMAStatements.S_mo_125500
import Mathlib

open Real MeasureTheory Set OMA.S_mo_125500

private noncomputable def g (a x : ℝ) := x * exp (-2 * (x-a)^2)

private lemma gi (a : ℝ) : Integrable (g a) := by
  have h := integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<2)
  have k := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<2)
  convert (h.add (k.const_mul a)).comp_sub_right a using 1
  ext x
  simp [g, sub_add_cancel, ← add_mul]

private lemma fe (l x : ℝ) : f l x = (2*√2/(l*√π)) * (g (l/2) x - g (l/2) (-x) * (-1)) := by
  unfold f g
  rw [sinh_eq]
  have h (s : ℝ) : exp (-(1/2)*l^2) * exp s * exp (-2*x^2) = exp (-(1/2)*l^2+s+-2*x^2) := by rw [← exp_add, ← exp_add]
  have p := h (2*l*x)
  have q := h (-(2*l*x))
  ring_nf at p q ⊢
  grind

private lemma ge (a : ℝ) : ∫ x, g a x = a * √(π/2) := by
  have h := integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<2)
  have k := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<2)
  have z : (∫ x : ℝ, x * exp (-2*x^2)) = 0 := by
    have q := integral_neg_eq_self (fun x : ℝ => x * exp (-2*x^2)) volume
    simp [integral_neg] at q
    simp only [neg_mul] 
    linarith
  calc
    _ = ∫ x : ℝ, ((x-a)*exp (-2*(x-a)^2) + a*exp (-2*(x-a)^2)) := by congr 1; ext x; unfold g; ring
    _ = ∫ x : ℝ, (x*exp (-2*x^2) + a*exp (-2*x^2)) := integral_sub_right_eq_self (fun x : ℝ => x*exp (-2*x^2) + a*exp (-2*x^2)) a
    _ = _ := by rw [integral_add h (k.const_mul a), z, zero_add, integral_const_mul, integral_gaussian]

theorem OMA.solution : type_of% @OMA.S_mo_125500.main := by
  intro l hl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · unfold f
    positivity
  · change IntegrableOn (fun x => f l x) _
    simp only [fe, mul_neg_one, sub_neg_eq_add]
    exact (((gi _).add (gi _).comp_neg).const_mul _).integrableOn
  · simp_rw [fe, mul_neg_one, sub_neg_eq_add]
    rw [integral_const_mul, integral_add (gi _).integrableOn (gi _).comp_neg.integrableOn]
    rw [integral_comp_neg_Ioi, neg_zero, ← compl_Ioi, integral_add_compl measurableSet_Ioi (gi _), ge]
    rw [Real.sqrt_div Real.pi_pos.le]
    field_simp
