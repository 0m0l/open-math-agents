import OMAStatements.S_mo_249573
import Mathlib
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_249573.main := by
  intro B _ e x y q sur he ker flat hx hy eqn
  obtain ⟨u, hu⟩ := sur X
  obtain ⟨f, hf⟩ := (ker (x-u^2)).mp (by simp [hx,hu])
  obtain ⟨g, hg⟩ := (ker (y-u^3)).mp (by simp [hy,hu])
  have ex : x = u^2 + e*f := by linear_combination hf
  have ey : y = u^3 + e*g := by linear_combination hg
  rw [ex,ey] at eqn
  have hh : e*(2*u^3*g-3*u^4*f-u^2)=0 := by
    grind
  have hh' := flat _ hh
  simp only [map_sub,map_mul,map_pow,map_ofNat,hu] at hh'
  have h : (X : Polynomial ℂ)^2 * (2*X*q g - 3*X^2*q f - 1) = 0 := by linear_combination hh'
  have k := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ X_ne_zero)
  have := congrArg (Polynomial.eval (0 : ℂ)) k
  simp at this
