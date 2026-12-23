import OMAStatements.S_mo_362117
import Mathlib

namespace OMA.MO362117

open OMA.S_mo_362117

open OMA.S_mo_362117

open Polynomial
theorem main' : 
    (∀ w t : ℂ, cover t = cover w ↔ t = w ∨ t = -w) ∧
    (∀ z : ℂ, branch z ↔ z = 0) ∧
    (∀ r : ℂ[X], r ≠ 0 →
      (∀ w, r.eval (cover w) ≠ 0 → gen r w / r.eval (cover w) = w) ∧
      (∀ w, gen r w ^ 2 + constantTerm r (cover w) = 0) ∧
      (∀ A B : ℂ[X], (∀ w, A.eval (cover w) * gen r w + B.eval (cover w) = 0) →
        A = 0 ∧ B = 0) ∧
      (∀ z, disc r z = 0 ↔ branch z ∨ r.eval z = 0)) ∧
    ((X - 1 : ℂ[X]) ≠ 0 ∧ disc (X - 1) 1 = 0 ∧ ¬branch 1)
    := by
  have hd : ∀ w : ℂ, deriv OMA.S_mo_362117.cover w = 2 * w := fun w => (hasDerivAt_pow 2 w).deriv.trans (by norm_num)
  have hb : ∀ z : ℂ, OMA.S_mo_362117.branch z ↔ z = 0 := by
    intro z
    constructor
    · rintro ⟨w, hw, hdw⟩
      rw [hd] at hdw
      have w0 : w = 0 := by simpa using hdw
      rw [← hw, w0]
      show (0:ℂ)^2 = 0
      norm_num
    · rintro rfl
      refine ⟨0, ?_, ?_⟩
      · show (0:ℂ)^2 = 0
        norm_num
      · rw [hd]
        norm_num
  have hsq : ∀ z : ℂ, ∃ w : ℂ, w^2 = z := fun z => IsAlgClosed.exists_pow_nat_eq z (by norm_num)
  refine ⟨?_, hb, ?_, ?_, ?_, ?_⟩
  · intro w t
    show t^2 = w^2 ↔ t = w ∨ t = -w
    constructor
    · intro h
      have h1 : (t - w) * (t + w) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact Or.inl (sub_eq_zero.mp h2)
      · exact Or.inr (eq_neg_iff_add_eq_zero.mpr h2)
    · rintro (rfl | rfl)
      · rfl
      · ring
  · intro r hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw
      exact mul_div_cancel_left₀ w hw
    · intro w
      simp only [OMA.S_mo_362117.gen, OMA.S_mo_362117.constantTerm, OMA.S_mo_362117.cover]
      ring
    · intro A B h
      have hB : ∀ w : ℂ, Polynomial.eval (w^2) B = 0 := by
        intro w
        have h1 := h w
        have h2 := h (-w)
        simp only [OMA.S_mo_362117.gen, OMA.S_mo_362117.cover, neg_sq] at h1 h2
        linear_combination (1/2 : ℂ) * h1 + (1/2 : ℂ) * h2
      have hA : ∀ w : ℂ, Polynomial.eval (w^2) A * Polynomial.eval (w^2) r * w^2 = 0 := by
        intro w
        have h1 := h w
        simp only [OMA.S_mo_362117.gen, OMA.S_mo_362117.cover] at h1
        linear_combination w * h1 - w * hB w
      have hB0 : B = 0 := by
        apply Polynomial.funext
        intro z
        obtain ⟨w, rfl⟩ := hsq z
        rw [hB w, Polynomial.eval_zero]
      have hAr : A * r * Polynomial.X = 0 := by
        apply Polynomial.funext
        intro z
        obtain ⟨w, rfl⟩ := hsq z
        rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X, hA w, Polynomial.eval_zero]
      have hA0 : A = 0 := by
        rcases mul_eq_zero.mp hAr with h1 | h1
        · rcases mul_eq_zero.mp h1 with h2 | h2
          · exact h2
          · exact absurd h2 hr
        · exact absurd h1 Polynomial.X_ne_zero
      exact ⟨hA0, hB0⟩
    · intro z
      simp only [OMA.S_mo_362117.disc, OMA.S_mo_362117.constantTerm]
      rw [hb z]
      constructor
      · intro h
        have h1 : z * Polynomial.eval z r ^ 2 = 0 := by linear_combination (1/4 : ℂ) * h
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr ((pow_eq_zero_iff two_ne_zero).mp h2)
      · rintro (h | h)
        · rw [h]
          ring
        · rw [h]
          ring
  · intro h
    have h1 := congrArg (Polynomial.eval 0) h
    simp at h1
  · simp [OMA.S_mo_362117.disc, OMA.S_mo_362117.constantTerm]
  · rw [hb]
    exact one_ne_zero

end OMA.MO362117

theorem OMA.solution : type_of% @OMA.S_mo_362117.main := by
  exact OMA.MO362117.main'
