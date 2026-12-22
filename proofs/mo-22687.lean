import OMAStatements.S_mo_22687
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22687.main) := by
  intro h
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := fun x =>
    ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by push_cast; ring)
  have := h (fun x => x ^ 2 / 2) (fun x => x) hd ⟨0, fun x => by positivity⟩
    ⟨1, by norm_num, fun x y => by simp⟩ (1/4) (1/2) 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ (-1)
  simp only at this
  rcases this with h0 | ⟨a1, ⟨ha, hf, -⟩, -⟩
  · norm_num at h0
  · norm_num at hf
    nlinarith
