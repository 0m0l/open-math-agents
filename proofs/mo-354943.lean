import OMAStatements.S_mo_354943
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354943.main := by
  refine ⟨fun t s => ⟨?_, ?_⟩, fun u v w h => ?_⟩
  · rintro ⟨x, y, z, h, hx, hy, hz⟩
    have hx0 : x = 0 := by linear_combination hx / 2
    have hy0 : y = 0 := by linear_combination hy / 2
    subst hx0 hy0
    have ht : t = -3 * z ^ 2 := by linear_combination hz
    subst ht
    have hs : s = 2 * z ^ 3 := by linear_combination h
    subst hs
    ring
  · intro h
    by_cases ht : t = 0
    · subst ht
      have hs : s = 0 := by
        have : s ^ 2 = 0 := by linear_combination h / 27
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      exact ⟨0, 0, 0, by simp [hs], by simp, by simp, by simp⟩
    · refine ⟨0, 0, -3 * s / (2 * t), ?_, by simp, by simp, ?_⟩
      · field_simp
        linear_combination (-s) * h
      · field_simp
        linear_combination h
  · have hw : w = -u - v := by linear_combination h
    subst hw
    ring
