import OMAStatements.S_mo_506619
import Mathlib.Analysis.Complex.Basic

namespace OMA.P_mo_506619

/-- A positive scale factor, constant on real lines through `0` and unbounded. -/
noncomputable def s (z : ℂ) : ℝ := 1 + |z.re| / |z.im|

lemma p (z : ℂ) : 0 < s z := by
  unfold s; positivity

lemma q (c : ℝ) (h : c ≠ 0) (z : ℂ) : s (c • z) = s z := by
  unfold s
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul]
  rw [mul_div_mul_left _ _ (abs_ne_zero.2 h)]

noncomputable def g (z : ℂ) : ℂ := s z • z
noncomputable def f (w : ℂ) : ℂ := (s w)⁻¹ • w

lemma a (z : ℂ) : f (g z) = z := by
  unfold f g
  rw [q _ (p z).ne', smul_smul, inv_mul_cancel₀ (p z).ne', one_smul]

lemma b (a : ℂ) : g (f a) = a := by
  unfold f g
  rw [q _ (inv_ne_zero (p a).ne'), smul_smul, mul_inv_cancel₀ (p a).ne', one_smul]

lemma c (t : ℝ) (x : ℂ) : f (t • x) = t • f x := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [f]
  · unfold f
    rw [q t ht, smul_comm]

lemma d (C : ℝ) : ¬ ∀ y, ‖g y‖ ≤ C * ‖y‖ := by
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt C
  let y : ℂ := ⟨n, 1⟩
  have hy : 0 < ‖y‖ := norm_pos_iff.2 (by
    intro h0; have := congrArg Complex.im h0; simp [y] at this)
  have t : s y = 1 + n := by
    simp [s, y]
  have := h y
  rw [g, norm_smul, Real.norm_eq_abs, abs_of_pos (p y), t] at this
  have i : 1 + (n : ℝ) ≤ C := le_of_mul_le_mul_right this hy
  linarith

end OMA.P_mo_506619

open OMA.P_mo_506619 in
theorem OMA.solution : type_of% @OMA.S_mo_506619.main := by
  refine ⟨ℂ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, f, c, fun y => ⟨g y, a y⟩, ?_⟩
  rintro ⟨h, C, u, v⟩
  apply d C
  intro y
  have : h y = g y := by rw [← b (h y), u y]
  rw [← this]
  exact v y

