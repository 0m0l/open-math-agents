import OMAStatements.S_mo_354645
import Mathlib

open MeasureTheory

private lemma factorInt (g u v : ℝ → ℝ) (k : ℝ)
    (h : ∀ t, g t = k * (u t * v t)) :
    (∫ t, g t) = k * (∫ t, u t * v t) := by
  simp_rw [h, integral_const_mul]

theorem OMA.solution : type_of% @OMA.S_mo_354645.main := by
  intro a b c d f x _ _
  have hy (z : ℝ) := factorInt (fun y => (c z * d y) * f y) d f (c z) (by intro t; ring)
  have hz (y : ℝ) := factorInt (fun z => (a x * b z) * (c z * d y)) b c (a x * d y) (by intro t; ring)
  simp_rw [hy, hz]
  rw [factorInt (fun z => a x * b z * (c z * (∫ y, d y * f y))) b c (a x * (∫ y, d y * f y)) (by intro t; ring),
      factorInt (fun y => (a x * d y * (∫ z, b z * c z)) * f y) d f (a x * (∫ z, b z * c z)) (by intro t; ring)]
  ring
