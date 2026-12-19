import OMAStatements.S_mo_186259
import Mathlib

open OMA.S_mo_186259 in
theorem OMA.solution : type_of% @OMA.S_mo_186259.main := by
  refine ⟨fun n M t => by simp [Resonant, jump, funext_iff, ← mul_sub], fun a b => ?_⟩
  simp [Resonant, dirichlet, Fin.exists_fin_succ_pi, Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, jump]
  have k : ∀ a b u v : ℝ, 0 ≤ u → v ≤ 0 → (u = 0 → ¬v = 0) → 2 * u + -v = a * u → -u + 2 * v = b * v → 2 < a ∧ (a - 2) * (b - 2) = 1 := by
    intro a b u v hu hv hn h1 h2
    have hu0 : u ≠ 0 := fun h => hn h (by subst h; linarith)
    have hv0 : v ≠ 0 := fun h => hu0 (by subst h; linarith)
    exact ⟨by nlinarith [lt_of_le_of_ne hu (Ne.symm hu0), lt_of_le_of_ne hv hv0], mul_right_cancel₀ hu0 (by linear_combination h2 + (2 - b) * h1)⟩
  constructor
  · rintro ⟨u, v, hn, h1, h2⟩
    rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv <;> simp [hu, hv] at h1 h2
    · exact .inr (.inl (mul_right_cancel₀ (show u + v ≠ 0 by intro h; exact hn (by linarith) (by linarith)) (by linear_combination -h1 - h2)))
    · exact .inr (.inr (k a b v u hv hu (fun h h' => hn h' h) (by linarith) (by linarith)))
    · exact .inr (.inr (k a b u v hu hv hn h1 h2))
    · exact .inl (mul_right_cancel₀ (show u + v ≠ 0 by intro h; exact hn (by linarith) (by linarith)) (by linear_combination -h1 - h2))
  · rintro (rfl | rfl | ⟨h, h'⟩)
    · exact ⟨1, 1, by norm_num⟩
    · exact ⟨-1, -1, by norm_num⟩
    · exact ⟨1, 2 - a, by norm_num [max_eq_right (by linarith : 2 - a ≤ 0), max_eq_left (by linarith : 0 ≤ a - 2)]; linarith⟩
