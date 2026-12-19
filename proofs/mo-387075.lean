import OMAStatements.S_mo_387075
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_387075.main := by
  intro 𝕜 _ K _ _ P Q hP hPs hQ hQs C
  have hC : ∀ x y, inner 𝕜 (C x) y = inner 𝕜 x (C y) := fun x y => by
    simp only [C]; rw [hQs, hPs, hQs]
  refine ⟨hC, ⟨fun H x hx => ?_, fun H x => ?_⟩⟩
  · have H' : Q (P (Q (P x))) = Q (P x) := by
      have := H x; simp only [C, hx, hQ] at this; exact this
    have e1 : inner 𝕜 (P x) (P x) = inner 𝕜 x (P x) := by rw [hPs, hP]
    have e2 : inner 𝕜 (Q (P x)) (Q (P x)) = inner 𝕜 x (P x) := by
      rw [hQs, hQ, hPs]
      nth_rewrite 1 [← hx]
      rw [hQs, H', ← hQs, hx]
    have e3 : inner 𝕜 (P x) (Q (P x)) = inner 𝕜 (Q (P x)) (Q (P x)) := by rw [hQs (P x), hQ]
    have e4 : inner 𝕜 (Q (P x)) (P x) = inner 𝕜 (Q (P x)) (Q (P x)) := by rw [hQs, e3]
    have hw : inner 𝕜 (P x - Q (P x)) (P x - Q (P x)) = 0 := by
      simp only [inner_sub_left, inner_sub_right]
      linear_combination e1 - e3 - e4 - e2
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp hw)).symm
  · simp only [C]
    rw [hQ, H (Q x) (hQ x), hP]
    exact H (Q x) (hQ x)
