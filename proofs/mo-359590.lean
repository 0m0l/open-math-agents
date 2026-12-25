import OMAStatements.S_mo_359590
import Mathlib

namespace OMA_H_S
open Real

lemma mono (A : ℝ → ℝ) (R : ℝ) (H : ∀ r ∈ Set.Ioc 0 R, HasDerivAt A (deriv A r) r ∧ 2 * A r ≤ r * deriv A r)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ R) : A a / (π * a ^ 2) ≤ A b / (π * b ^ 2) := by
  have D : ∀ x ∈ Set.Icc a b, HasDerivAt (fun r => A r / (π * r ^ 2))
      ((deriv A x * (π * x^2) - A x * (π * (2 * x))) / (π * x^2)^2) x := by
    intro x hx
    have x0 : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 := (H x ⟨x0, le_trans hx.2 hb⟩).1
    have h2 : HasDerivAt (fun r : ℝ => π * r ^ 2) (π * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul π
    exact h1.div h2 (by have := pi_pos; positivity)
  have M : MonotoneOn (fun r => A r / (π * r ^ 2)) (Set.Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (f' := fun x => (deriv A x * (π * x^2) - A x * (π * (2 * x))) / (π * x^2)^2)
      (fun x hx => (D x hx).continuousAt.continuousWithinAt)
      (fun x hx => (D x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
    have hx' := interior_subset hx
    have x0 : 0 < x := lt_of_lt_of_le ha hx'.1
    have h1 := (H x ⟨x0, le_trans hx'.2 hb⟩).2
    apply div_nonneg _ (sq_nonneg _)
    have : deriv A x * (π * x^2) - A x * (π * (2 * x)) = π * x * (x * deriv A x - 2 * A x) := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg pi_pos.le x0.le) (by linarith)
  exact M ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

lemma integ (r : ℝ) : (∫ s in (0 : ℝ)..r, 2 * π * s) = π * r^2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]; ring
end OMA_H_S

open OMA.S_mo_359590 OMA_H_S Real in
theorem OMA.solution : type_of% @OMA.S_mo_359590.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k1 k2 Ka K0 C0 h hC hK
    intro Asq K
    have h2 : k2 = -k1 := by linarith
    have e1 : Asq = 2 * k1^2 := by
      show k1^2 + k2^2 = _
      rw [h2]; ring
    have e2 : K = Ka - Asq / 2 := by
      show Ka + k1 * k2 = _
      rw [e1, h2]; ring
    have hA : Asq ≤ C0 := hC
    have := abs_le.mp hK
    have := sq_nonneg k1
    exact ⟨e1, e2, by linarith, by linarith⟩
  · intro A R C1 hR hAR H r1 r2 h1 h12 h2
    refine ⟨mono A R H r1 r2 h1 h12 h2, ?_⟩
    refine le_trans (mono A R H r1 R h1 (le_trans h12 h2) le_rfl) ?_
    exact div_le_div_of_nonneg_right hAR (by have := pi_pos; positivity)
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := Real.sin_sq_add_cos_sq t
      simp only [ip3, eqBdry]
      nlinarith
    · simp [ip3, eqBdry]
    · rw [integ]; ring
    · intro r hr
      rw [integ]
      have := pi_pos
      exact div_self (by positivity)
  · intro c z hc
    intro u r rp
    constructor
    · simp only [ip3]
      constructor <;> intro h <;> linarith
    · have hcu : c * u = z := by
        show c * (z / c) = z
        field_simp
      have ch := Real.cosh_pos u
      show c * cosh u = z * sinh u ↔ u * tanh u = 1
      rw [tanh_eq_sinh_div_cosh, mul_div_assoc', div_eq_one_iff_eq ch.ne']
      have e : z * sinh u = c * (u * sinh u) := by rw [← hcu]; ring
      rw [e]
      constructor
      · intro h; exact (mul_left_cancel₀ hc.ne' h).symm
      · intro h; rw [h]
