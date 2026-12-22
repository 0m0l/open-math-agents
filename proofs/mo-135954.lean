import OMAStatements.S_mo_135954
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135954.main := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t^2/2) t t := fun t =>
    ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
  refine ⟨fun t _ => t, ⟨fun t => t^2/2, fun t => hd t, fun h => ?_⟩, ⟨fun n => (n:ℝ)*((n:ℝ)-1)/2, ?_, ?_⟩⟩
  · have := h 0
    norm_num at this
  · intro n
    push_cast
    ring
  · rintro ⟨y, hy, hyu⟩
    have hg : ∀ t, HasDerivAt (fun t => y t - t^2/2) 0 t := fun t =>
      ((hy t).sub (hd t)).congr_deriv (by ring)
    have := is_const_of_deriv_eq_zero (f := fun t => y t - t^2/2)
      (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) 1 0
    have h0 := hyu 0
    have h1 := hyu 1
    simp at h0 h1 this
    rw [h0, h1] at this
    norm_num at this
