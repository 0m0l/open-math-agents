import OMAStatements.S_mo_386903
import Mathlib

open Polynomial OMA.S_mo_386903 in
theorem OMA.solution : type_of% @OMA.S_mo_386903.main := by
  have hexp : ∀ (p : ℝ[X]) (x : ℝ), deriv (fun t => p.eval (Real.exp t)) x =
      p.derivative.eval (Real.exp x) * Real.exp x := fun p x =>
    ((p.hasDerivAt (Real.exp x)).comp x (Real.hasDerivAt_exp x)).deriv
  have hlog : ∀ (p : ℝ[X]) (x : ℝ), 0 < x → deriv (fun t => p.eval (Real.log t)) x =
      p.derivative.eval (Real.log x) * x⁻¹ := fun p x hx =>
    ((p.hasDerivAt (Real.log x)).comp x (Real.hasDerivAt_log hx.ne')).deriv
  have part1 : ∀ p : ℝ[X],
      ((∃ x : ℝ, MultipleZero (fun t => p.eval (Real.exp t)) x) ↔
        ∃ y : ℝ, 0 < y ∧ p.eval y = 0 ∧ p.derivative.eval y = 0) := by
    intro p
    constructor
    · rintro ⟨x, h1, h2⟩
      rw [hexp] at h2
      exact ⟨Real.exp x, Real.exp_pos x, h1, by
        rcases mul_eq_zero.mp h2 with h | h
        · exact h
        · exact absurd h (Real.exp_pos x).ne'⟩
    · rintro ⟨y, hy, h1, h2⟩
      refine ⟨Real.log y, ?_, ?_⟩
      · simp only [Real.exp_log hy]; exact h1
      · rw [hexp, Real.exp_log hy, h2, zero_mul]
  have part2 : ∀ p : ℝ[X],
      ((∃ x : ℝ, 0 < x ∧ MultipleZero (fun t => p.eval (Real.log t)) x) ↔
        ∃ y : ℝ, p.eval y = 0 ∧ p.derivative.eval y = 0) := by
    intro p
    constructor
    · rintro ⟨x, hx, h1, h2⟩
      rw [hlog p x hx] at h2
      exact ⟨Real.log x, h1, by
        rcases mul_eq_zero.mp h2 with h | h
        · exact h
        · exact absurd h (inv_ne_zero hx.ne')⟩
    · rintro ⟨y, h1, h2⟩
      refine ⟨Real.exp y, Real.exp_pos y, ?_, ?_⟩
      · simp only [Real.log_exp]; exact h1
      · rw [hlog p _ (Real.exp_pos y), Real.log_exp, h2, zero_mul]
  refine ⟨fun p => ⟨part1 p, part2 p⟩, fun a b c ha => ?_⟩
  let q : ℝ[X] := C a * X ^ 2 + C b * X + C c
  have hq : ∀ y, q.eval y = a * y ^ 2 + b * y + c := fun y => by simp [q]
  have hq' : ∀ y, q.derivative.eval y = 2 * a * y + b := fun y => by
    simp [q, derivative_X_pow]; ring
  have e1 : (fun t => a * Real.exp t ^ 2 + b * Real.exp t + c) = fun t => q.eval (Real.exp t) := by
    funext t; rw [hq]
  have e2 : (fun t => a * Real.log t ^ 2 + b * Real.log t + c) = fun t => q.eval (Real.log t) := by
    funext t; rw [hq]
  have quad : ∀ y, (a * y ^ 2 + b * y + c = 0 ∧ 2 * a * y + b = 0) ↔
      (discrim a b c = 0 ∧ y = -b / (2 * a)) := by
    intro y
    have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
    constructor
    · rintro ⟨h1, h2⟩
      have hy : y = -b / (2 * a) := by field_simp; linarith
      refine ⟨?_, hy⟩
      rw [discrim]
      have hb : b = -(2 * a * y) := by linarith
      subst hb
      have : a * (a * y ^ 2 + -(2 * a * y) * y + c) = 0 := by rw [h1, mul_zero]
      nlinarith [this]
    · rintro ⟨hd, hy⟩
      have h2 : 2 * a * y + b = 0 := by rw [hy]; field_simp; ring
      refine ⟨?_, h2⟩
      rw [discrim] at hd
      have hb : b = -(2 * a * y) := by linarith
      subst hb
      have : a * (a * y ^ 2 + -(2 * a * y) * y + c) = 0 := by nlinarith [hd]
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h ha
      · exact h
  refine ⟨?_, ?_⟩
  · rw [e1, part1 q]
    simp only [hq, hq']
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨hd, rfl⟩ := (quad y).mp h
      exact ⟨hd, hy⟩
    · rintro ⟨hd, hpos⟩
      exact ⟨_, hpos, (quad _).mpr ⟨hd, rfl⟩⟩
  · rw [e2, part2 q]
    simp only [hq, hq']
    constructor
    · rintro ⟨y, h⟩
      exact ((quad y).mp h).1
    · intro hd
      exact ⟨_, (quad _).mpr ⟨hd, rfl⟩⟩
