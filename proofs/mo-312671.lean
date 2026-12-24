import OMAStatements.S_mo_312671
import Mathlib
open OMA.S_mo_312671 MvPolynomial
theorem OMA.solution : type_of% @OMA.S_mo_312671.main := by
  intro a b c d e f hb
  have P (k x y z t : ℂ) : chart b k x y z * w b k t = chart b k x (y+t) (z+x*t) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [chart, w, ut, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have B (k x : ℂ) : v x = chart b k x 0 0 := by simp [v, chart]
  have hi (k) : Function.Injective (fun p : ℂ × ℂ × ℂ => chart b k p.1 p.2.1 p.2.2) := by
    rintro ⟨x, y, z⟩ ⟨u, t, r⟩ h
    have h1 := congrFun₂ h 0 1
    have h2 := congrFun₂ h 1 3
    have h3 := congrFun₂ h 0 3
    simp [chart, ut, hb] at h1 h2 h3
    subst h2; simp_all
  refine ⟨fun t => ?_, fun t => ?_, hi _, Set.ext fun m => ⟨?_, ?_⟩, fun x y => Set.ext fun m => ⟨?_, ?_⟩, ?_⟩
  any_goals ext i j; fin_cases i <;> fin_cases j <;> simp [ut, v, w, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  · rintro ⟨s, t, rfl⟩
    exact ⟨s, -t, s * -t, by simp [eqn], by rw [B _, P]; simp⟩
  · rintro ⟨x, y, z, h, rfl⟩
    simp [eqn, sub_eq_zero] at h
    exact ⟨x, -y, by rw [B _, P, h]; simp⟩
  · rintro ⟨⟨s, rfl⟩, _, ⟨t, rfl⟩, h⟩
    simp only [P] at h
    rw [B (b*c-e+d)] at h
    rw [show x = s from congrArg Prod.fst (@hi _ (x, y+t, x*y+x*t) (s, 0, 0) h)]; rfl
  · rintro rfl
    exact ⟨⟨x, rfl⟩, _, ⟨-y, rfl⟩, by simp only [P]; simp [v, chart]⟩
  rw [eqn, sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt] <;> simp [totalDegree_neg, totalDegree_mul_of_isDomain, X_ne_zero, totalDegree_X]
