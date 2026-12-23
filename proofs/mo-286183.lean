import OMAStatements.S_mo_286183
import Mathlib

open OMA.S_mo_286183

private def u (x : Plane) : ℝ := -(x.1^2 + x.2^2)

private lemma conc : StrictConcaveOn ℝ Set.univ u := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hp : 0 < (x.1-y.1)^2 + (x.2-y.2)^2 := by
    by_cases h : x.1 = y.1
    · have h' : x.2 ≠ y.2 := fun hh => hxy (Prod.ext h hh)
      positivity [sq_pos_of_ne_zero (sub_ne_zero.mpr h')]
    · positivity [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]
  change a * (-(x.1^2+x.2^2)) + b * (-(y.1^2+y.2^2)) < -((a*x.1+b*y.1)^2+(a*x.2+b*y.2)^2)
  have hb' : b = 1-a := by linarith
  have hh := mul_pos (mul_pos ha hb) hp
  rw [hb'] at hh ⊢
  nlinarith only [hh]

theorem OMA.solution : type_of% @OMA.S_mo_286183.main := by
  have hd : ContDiff ℝ 1 u := by unfold u; fun_prop
  refine ⟨u,u,{(0,0)},(0,0),hd,conc,hd,conc,?_,rfl⟩
  intro x
  simp only [Set.mem_singleton_iff, forall_eq, better, and_self]
  constructor
  · rintro rfl
    simp
  · intro h
    by_contra hn
    have hp : 0 < x.1^2 + x.2^2 := by
      by_cases hx : x.1 = 0
      · have hy : x.2 ≠ 0 := fun hh => hn (Prod.ext hx hh)
        nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x.1]
      · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg x.2]
    simp [u] at h
    linarith
