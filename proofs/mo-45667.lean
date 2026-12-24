import OMAStatements.S_mo_45667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_45667.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ρ h a b ha
    have h1 := h a b 1 0 ha one_pos
    rw [mul_one, mul_zero, zero_add] at h1
    rw [eq_div_iff (pow_pos ha 2).ne']
    exact h1
  · intro ρ h a b ha
    have h1 := h a b 1 0 ha one_pos
    rw [one_mul, one_mul, add_zero] at h1
    rw [eq_div_iff ha.ne']
    exact h1
  · rintro ⟨ρ, h0, hl, hr⟩
    have h1 := hl 2 0 1 0 two_pos one_pos
    have h2 := hr 2 0 1 0 two_pos one_pos
    norm_num at h1 h2
    apply h0
    linarith
