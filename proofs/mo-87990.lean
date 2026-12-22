import OMAStatements.S_mo_87990
import Mathlib
open Real
open MeasureTheory OMA.S_mo_87990

private noncomputable def A := ∫ x : ℝ, exp (-x^2)
private noncomputable def B := ∫ x : ℝ, exp (-(5/4:ℝ)*x^2)

lemma shifted (a s t : ℝ) :
    (∫ x : ℝ, exp (t + a*(x+s)^2)) = exp t * ∫ x : ℝ, exp (a*x^2) := by
  simp_rw [exp_add]
  rw [integral_const_mul]
  congr 1
  exact integral_add_right_eq_self (fun x : ℝ => exp (a*x^2)) s

lemma innerCalc (z : ℝ) :
    (∫ x : ℝ, exp (-(z-x)^2 / 2) * exp (-x^2 / 2)) = exp (-z^2/4) * A := by
  simp_rw [← exp_add]
  have heq : (fun x : ℝ => exp (-(z-x)^2 / 2 + -x^2 / 2)) =ᵐ[volume]
      (fun x : ℝ => exp (-z^2 / 4 + (-1) * (x + -z/2)^2)) := by
    filter_upwards [] with x
    congr 1
    ring
  rw [integral_congr_ae heq]
  simpa [A] using shifted (-1) (-z/2) (-z^2/4)

lemma outerCalc (y : ℝ) :
    marginal 1 [(0,1),(0,1),(0,1)] y = (A*B)*exp (-(4/5:ℝ)*y^2) := by
  simp only [marginal, sub_zero, kernel, mul_one, innerCalc]
  have h (z : ℝ) : exp (-(y-z)^2 / 2) * (exp (-z^2 / 2) * (exp (-z^2/4) * A)) = exp (-(3/10:ℝ)*y^2 + (-(5/4:ℝ))*(z + (-(2/5:ℝ)*y))^2) * A := by
    rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
    congr 2 <;> ring
  simp_rw [h]
  rw [integral_mul_const, shifted]
  rw [show -(4/5:ℝ)*y^2 = -y^2/2 + (-(3/10:ℝ)*y^2) by ring, exp_add]
  unfold B
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_87990.main) := by
  intro hall
  obtain ⟨c,hc,h⟩ := hall 1 (by norm_num) [(0,1),(0,1),(0,1)] (by decide) (by simp)
  have h0 := h 0
  rw [outerCalc] at h0
  norm_num [proposed,kernel] at h0
  have h1 := h 1
  rw [outerCalc,h0] at h1
  norm_num [proposed,kernel, ← exp_add] at h1
  exact hc.ne' h1
