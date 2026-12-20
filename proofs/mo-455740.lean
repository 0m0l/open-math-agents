import OMAStatements.S_mo_455740
import Mathlib

open Real
/-!
Counterexample: A = exp (sin x), B = exp (-sin x), C = 1, p = 1, q = r = 0, t = 0.
Then s A = 1/3, s B = exp (-sin x) ^ 2 / 3 and s C = exp (-sin x) / 3, so the
left side equals 0 + (-2/3) + (-1/3) = -1, not 0.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455740.main) := by
  intro h
  have hA : OMA.S_mo_455740.Weight (fun x => exp (sin x)) :=
    ⟨contDiff_exp.comp contDiff_sin, fun x => by simp only [sin_add_two_pi],
      fun x => exp_pos _⟩
  have hB : OMA.S_mo_455740.Weight (fun x => exp (-sin x)) :=
    ⟨contDiff_exp.comp contDiff_sin.neg, fun x => by simp only [sin_add_two_pi],
      fun x => exp_pos _⟩
  have hC : OMA.S_mo_455740.Weight (fun _ => (1 : ℝ)) :=
    ⟨contDiff_const, fun _ => rfl, fun _ => one_pos⟩
  have hABC : ∀ t, (fun x => exp (sin x)) t * (fun x => exp (-sin x)) t
      * (fun _ => (1 : ℝ)) t = 1 := by
    intro t
    show exp (sin t) * exp (-sin t) * 1 = 1
    rw [mul_one, ← exp_add, add_neg_cancel, exp_zero]
  have h1 : deriv (fun x => (1 / exp (sin x) + 0 / exp (-sin x) + 0 / 1) / 3
        * exp (sin x)) 0 * exp (-sin 0) * 1
      + deriv (fun x => (1 / exp (sin x) + 0 / exp (-sin x) + 0 / 1) / 3
        * exp (-sin x)) 0 * exp (sin 0) * 1
      + deriv (fun x => (1 / exp (sin x) + 0 / exp (-sin x) + 0 / 1) / 3
        * 1) 0 * exp (sin 0) * exp (-sin 0) = 0 :=
    h (fun x => exp (sin x)) (fun x => exp (-sin x)) (fun _ => (1 : ℝ))
      hA hB hC hABC 1 0 0 0
  have e1 : (fun x => (1 / exp (sin x) + 0 / exp (-sin x) + 0 / 1) / 3
        * exp (sin x)) = fun _ => (1 : ℝ) / 3 := by
    funext x
    have hx := exp_ne_zero (sin x)
    linear_combination (1 / 3 : ℝ) * inv_mul_cancel₀ hx
  have e2 : (fun x => (1 / exp (sin x) + 0 / exp (-sin x) + 0 / 1) / 3
        * exp (-sin x)) = fun x => exp (-sin x) * exp (-sin x) / 3 := by
    funext x
    rw [exp_neg]
    ring
  have e3 : (fun x => (1 / exp (sin x) + 0 / exp (-sin x) + 0 / 1) / 3
        * 1) = fun x => exp (-sin x) / 3 := by
    funext x
    rw [exp_neg]
    ring
  have hb : HasDerivAt (fun x => exp (-sin x)) (exp (-sin 0) * -cos 0) 0 :=
    (hasDerivAt_sin 0).neg.exp
  have d2 : HasDerivAt (fun x => exp (-sin x) * exp (-sin x) / 3)
      ((exp (-sin 0) * -cos 0 * exp (-sin 0)
        + exp (-sin 0) * (exp (-sin 0) * -cos 0)) / 3) 0 :=
    (hb.mul hb).div_const 3
  have d3 : HasDerivAt (fun x => exp (-sin x) / 3)
      (exp (-sin 0) * -cos 0 / 3) 0 :=
    hb.div_const 3
  rw [e1, e2, e3, deriv_const, d2.deriv, d3.deriv] at h1
  norm_num at h1
