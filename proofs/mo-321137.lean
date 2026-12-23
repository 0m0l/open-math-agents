import OMAStatements.S_mo_321137
import Mathlib
open Complex
open Set MeasureTheory OMA.S_mo_321137

theorem OMA.solution : type_of% @OMA.S_mo_321137.main := by
  intro MX MY D p e hs
  let s := fun u => e.coord u (D.action (p u))
  let a := e.theta
  have ha : Continuous a := e.regular
  change ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt s (-a t * s t) (Icc 0 1) t at hs
  let F := fun t : ℝ => ∫ u in (0 : ℝ)..t, a u
  have hF (t : ℝ) : HasDerivAt F (a t) t := intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _) ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  let g := fun t => exp (F t) * s t
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt g 0 (Icc 0 1) t := by
    have h := (hF t).cexp.hasDerivWithinAt.mul (hs t ht)
    change HasDerivWithinAt g (exp (F t) * a t * s t + exp (F t) * (-a t * s t)) _ t at h
    convert h using 1 <;> ring_nf <;> simp_all [F]
  intro t ht
  have he := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero (f := g) (fun x hx => (hg x hx).differentiableWithinAt) (fun x hx => by simpa using (hg x hx).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) x hx)) (by simp : (0:ℝ) ∈ Icc 0 1) ht
  change exp (F 0) * s 0 = exp (F t) * s t at he
  have h0 : F 0 = 0 := by simp [F]
  rw [h0, exp_zero, one_mul] at he
  change s t = exp (-F t) * s 0
  rw [he, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
