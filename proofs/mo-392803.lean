import OMAStatements.S_mo_392803
import Mathlib

/-!
Integrate the drift by parts once and the diffusion twice.
Both boundary contributions vanish. Subtract the resulting identity in the weak equation.
-/

open intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_392803.main := by
  intro a b μ D p φ hm hd hp hf ha hb hda hdb
  let u := fun x => μ x * p x
  let v := fun x => D x * p x
  have hu : ContDiff ℝ 2 u := hm.mul hp
  have hv : ContDiff ℝ 2 v := hd.mul hp
  have hv' : ContDiff ℝ 1 (deriv v) := hv.deriv'
  have hf' : ContDiff ℝ 1 (deriv φ) := hf.deriv'
  have ib (f g : ℝ → ℝ) (h : ContDiff ℝ 1 f) (k : ContDiff ℝ 1 g)
      (ga : g a = 0) (gb : g b = 0) :
      (∫ x in a..b, f x * deriv g x) = -(∫ x in a..b, deriv f x * g x) := by
    rw [integral_mul_deriv_eq_deriv_mul
      (fun x _ => (h.differentiable one_ne_zero x).hasDerivAt)
      (fun x _ => (k.differentiable one_ne_zero x).hasDerivAt)
      (h.continuous_deriv_one.intervalIntegrable a b)
      (k.continuous_deriv_one.intervalIntegrable a b)]
    simp [ga, gb]
  have cu := hu.continuous_deriv (by norm_num)
  have cv := hv'.continuous_deriv_one
  have cr := (cv.sub cu).mul hf.continuous
  have eq : (∫ x in a..b, (μ x * deriv φ x + D x * deriv (deriv φ) x) * p x) =
      ∫ x in a..b, (deriv (deriv v) x - deriv u x) * φ x := by
    have e (x : ℝ) : (μ x * deriv φ x + D x * deriv (deriv φ) x) * p x =
        u x * deriv φ x + v x * deriv (deriv φ) x := by unfold u v; ring
    simp_rw [e, sub_mul]
    rw [integral_add (f := fun x => u x * deriv φ x)
      (g := fun x => v x * deriv (deriv φ) x) ((hu.continuous.mul hf'.continuous).intervalIntegrable a b)
      ((hv.continuous.mul hf'.continuous_deriv_one).intervalIntegrable a b),
      integral_sub (f := fun x => deriv (deriv v) x * φ x) (g := fun x => deriv u x * φ x)
        ((cv.mul hf.continuous).intervalIntegrable a b)
        ((cu.mul hf.continuous).intervalIntegrable a b),
      ib u φ (hu.of_le (by norm_num)) (hf.of_le (by norm_num)) ha hb,
      ib v (deriv φ) (hv.of_le (by norm_num)) hf' hda hdb,
      ib (deriv v) φ hv' (hf.of_le (by norm_num)) ha hb]
    ring
  constructor
  · rw [eq]
    apply integral_congr
    intro x _
    dsimp [u, v]
    ring
  · intro t ht he
    rw [eq] at he
    have e (x : ℝ) : φ x * (t x + deriv u x - deriv (deriv v) x) =
        φ x * t x - (deriv (deriv v) x - deriv u x) * φ x := by ring
    change (∫ x in a..b, φ x * (t x + deriv u x - deriv (deriv v) x)) = 0
    simp_rw [e]
    rw [integral_sub (f := fun x => φ x * t x)
      (g := fun x => (deriv (deriv v) x - deriv u x) * φ x) ((hf.continuous.mul ht).intervalIntegrable a b)
      (cr.intervalIntegrable a b), he, sub_self]
