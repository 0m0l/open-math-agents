import OMAStatements.S_mo_455740
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455740.main) := by
  intro h
  let A : ℝ → ℝ := fun t => Real.exp (Real.sin t)
  let B : ℝ → ℝ := fun t => Real.exp (-Real.sin t)
  let C : ℝ → ℝ := fun _ => 1
  have hW : ∀ f : ℝ → ℝ, (f = A ∨ f = B ∨ f = C) → OMA.S_mo_455740.Weight f := by
    rintro f (rfl | rfl | rfl)
    · refine ⟨by fun_prop, fun t => ?_, fun t => Real.exp_pos _⟩
      simp only [A, Real.sin_add_two_pi]
    · refine ⟨by fun_prop, fun t => ?_, fun t => Real.exp_pos _⟩
      simp only [B, Real.sin_add_two_pi]
    · exact ⟨contDiff_const, fun t => rfl, fun t => one_pos⟩
  have hABC : ∀ t, A t * B t * C t = 1 := by
    intro t; simp only [A, B, C, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have := h A B C (hW A (Or.inl rfl)) (hW B (Or.inr (Or.inl rfl))) (hW C (Or.inr (Or.inr rfl))) hABC 1 0 0 0
  simp only [OMA.S_mo_455740.scalar] at this
  have e1 : (fun x => (1 / A x + 0 / B x + 0 / C x) / 3 * A x) = fun _ => 1 / 3 := by
    funext x; simp only [A, zero_div, add_zero]; field_simp
  have e2 : (fun x => (1 / A x + 0 / B x + 0 / C x) / 3 * B x) = fun x => Real.exp (-2 * Real.sin x) / 3 := by
    funext x; simp only [A, B, zero_div, add_zero]
    rw [show -2 * Real.sin x = -Real.sin x + -Real.sin x by ring, Real.exp_add, Real.exp_neg]
    field_simp
  have e3 : (fun x => (1 / A x + 0 / B x + 0 / C x) / 3 * C x) = fun x => Real.exp (-Real.sin x) / 3 := by
    funext x; simp only [A, C, zero_div, add_zero, mul_one]
    rw [Real.exp_neg]; field_simp
  rw [e1, e2, e3] at this
  have d2 : HasDerivAt (fun x => Real.exp (-2 * Real.sin x) / 3) (Real.exp (-2 * Real.sin 0) * (-2 * Real.cos 0) / 3) 0 :=
    (((Real.hasDerivAt_sin 0).const_mul (-2)).exp).div_const 3
  have d3 : HasDerivAt (fun x => Real.exp (-Real.sin x) / 3) (Real.exp (-Real.sin 0) * (-Real.cos 0) / 3) 0 :=
    (((Real.hasDerivAt_sin 0).neg).exp).div_const 3
  rw [deriv_const, d2.deriv, d3.deriv] at this
  simp [A, B, C] at this
  norm_num at this
