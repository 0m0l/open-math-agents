import OMAStatements.S_mo_455740
import Mathlib

/-!
Counterexample: A = exp (sin x), B = exp (-sin x), C = 1, p = 1, q = r = 0, t = 0.
Then s A = 1/3, s B = exp (-sin x) ^ 2 / 3 and s C = exp (-sin x) / 3, so the
left side equals 0 + (-2/3) + (-1/3) = -1, not 0.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455740.main) := by
  intro h
  have hA : OMA.S_mo_455740.Weight (fun x => Real.exp (Real.sin x)) :=
    ⟨Real.contDiff_exp.comp Real.contDiff_sin, fun x => by simp only [Real.sin_add_two_pi],
      fun x => Real.exp_pos _⟩
  have hB : OMA.S_mo_455740.Weight (fun x => Real.exp (-Real.sin x)) :=
    ⟨Real.contDiff_exp.comp Real.contDiff_sin.neg, fun x => by simp only [Real.sin_add_two_pi],
      fun x => Real.exp_pos _⟩
  have hC : OMA.S_mo_455740.Weight (fun _ => (1 : ℝ)) :=
    ⟨contDiff_const, fun _ => rfl, fun _ => one_pos⟩
  have hABC : ∀ t, (fun x => Real.exp (Real.sin x)) t * (fun x => Real.exp (-Real.sin x)) t
      * (fun _ => (1 : ℝ)) t = 1 := by
    intro t
    show Real.exp (Real.sin t) * Real.exp (-Real.sin t) * 1 = 1
    rw [mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 : deriv (fun x => (1 / Real.exp (Real.sin x) + 0 / Real.exp (-Real.sin x) + 0 / 1) / 3
        * Real.exp (Real.sin x)) 0 * Real.exp (-Real.sin 0) * 1
      + deriv (fun x => (1 / Real.exp (Real.sin x) + 0 / Real.exp (-Real.sin x) + 0 / 1) / 3
        * Real.exp (-Real.sin x)) 0 * Real.exp (Real.sin 0) * 1
      + deriv (fun x => (1 / Real.exp (Real.sin x) + 0 / Real.exp (-Real.sin x) + 0 / 1) / 3
        * 1) 0 * Real.exp (Real.sin 0) * Real.exp (-Real.sin 0) = 0 :=
    h (fun x => Real.exp (Real.sin x)) (fun x => Real.exp (-Real.sin x)) (fun _ => (1 : ℝ))
      hA hB hC hABC 1 0 0 0
  have e1 : (fun x => (1 / Real.exp (Real.sin x) + 0 / Real.exp (-Real.sin x) + 0 / 1) / 3
        * Real.exp (Real.sin x)) = fun _ => (1 : ℝ) / 3 := by
    funext x
    have hx := Real.exp_ne_zero (Real.sin x)
    linear_combination (1 / 3 : ℝ) * inv_mul_cancel₀ hx
  have e2 : (fun x => (1 / Real.exp (Real.sin x) + 0 / Real.exp (-Real.sin x) + 0 / 1) / 3
        * Real.exp (-Real.sin x)) = fun x => Real.exp (-Real.sin x) * Real.exp (-Real.sin x) / 3 := by
    funext x
    rw [Real.exp_neg]
    ring
  have e3 : (fun x => (1 / Real.exp (Real.sin x) + 0 / Real.exp (-Real.sin x) + 0 / 1) / 3
        * 1) = fun x => Real.exp (-Real.sin x) / 3 := by
    funext x
    rw [Real.exp_neg]
    ring
  have hb : HasDerivAt (fun x => Real.exp (-Real.sin x)) (Real.exp (-Real.sin 0) * -Real.cos 0) 0 :=
    (Real.hasDerivAt_sin 0).neg.exp
  have d2 : HasDerivAt (fun x => Real.exp (-Real.sin x) * Real.exp (-Real.sin x) / 3)
      ((Real.exp (-Real.sin 0) * -Real.cos 0 * Real.exp (-Real.sin 0)
        + Real.exp (-Real.sin 0) * (Real.exp (-Real.sin 0) * -Real.cos 0)) / 3) 0 :=
    (hb.mul hb).div_const 3
  have d3 : HasDerivAt (fun x => Real.exp (-Real.sin x) / 3)
      (Real.exp (-Real.sin 0) * -Real.cos 0 / 3) 0 :=
    hb.div_const 3
  rw [e1, e2, e3, deriv_const, d2.deriv, d3.deriv] at h1
  norm_num at h1
