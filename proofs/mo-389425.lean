import OMAStatements.S_mo_389425
import Mathlib

-- Credit: @pankajarm
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389425.main) := by
  intro h
  obtain ⟨n, f, g, hfg⟩ := h (fun p => if p.1 = p.2 then 1 else 0)
  let F : Matrix (Fin (n+1)) (Fin n) ℝ := Matrix.of fun a k => f k a
  let G : Matrix (Fin n) (Fin (n+1)) ℝ := Matrix.of fun k b => g k b
  have hFG : F * G = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [F, G, Matrix.of_apply]
    rw [← hfg a b]
    simp [Fin.val_eq_val]
  have h1 := Matrix.rank_mul_le_right F G
  have h2 := Matrix.rank_le_card_height G
  rw [hFG, Matrix.rank_one] at h1
  simp at h1 h2
  omega
