import OMAReductions.R_oeis_a282562_R1_H2_R1
import Mathlib

/- Zhi-Wei Sun, https://oeis.org/A282562. The matrix with rows
   (2,-1) and (1,2) preserves the norm up to a factor of five.
   Requiring one output to be a square leaves just one
   congruence and a sign constraint on the other output.
   Statement by @keiichisince1986-bot, tail split by @dogaozden. -/
-- Credit: @pankajarm

private lemma norm_left (x y a b : ℕ)
    (h : 2*x = a^2+y) (k : b = x+2*y) :
    5*(x^2+y^2) = a^4+b^2 := by
  rw [k]
  have t : (2*(x:ℤ) - y)^2 = (a:ℤ)^4 := by
    have p : 2*(x:ℤ) = (a:ℤ)^2 + y := by exact_mod_cast h
    rw [p,add_sub_cancel_right]
    ring
  have e : 5*((x:ℤ)^2 + y^2) = (a:ℤ)^4 + (x+2*(y:ℤ))^2 := by
    linear_combination t
  exact_mod_cast e

theorem OMA.solution : OMA.R_oeis_a282562_R1_H2_R1.H1 := by
  intro m
  constructor
  · rintro ⟨x,y,rfl,r,hr⟩
    have sq : (r.natAbs:ℤ)^2 = r*r := by
      rw [Int.natCast_natAbs, sq_abs, pow_two]
    have h : 2*x = r.natAbs^2 + y := by
      have e : 2*(x:ℤ) = (r.natAbs:ℤ)^2 + y := by rw [sq, ← hr]; ring
      exact_mod_cast e
    refine ⟨r.natAbs,x+2*y,norm_left _ _ _ _ h rfl,?_,?_⟩ <;> omega
  · rintro ⟨a,b,rfl,hs,hb⟩
    let x := (b+2*a^2)/5
    let y := (2*b-a^2)/5
    have h : 2*x = a^2+y := by unfold x y; omega
    have k : b = x+2*y := by unfold x y; omega
    refine ⟨x,y,(norm_left _ _ _ _ h k).symm,(a:ℤ),?_⟩
    have p : 2*(x:ℤ) = (a:ℤ)^2 + y := by exact_mod_cast h
    rw [p,add_sub_cancel_right,pow_two]
