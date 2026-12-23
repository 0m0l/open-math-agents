import OMAStatements.S_mo_401877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401877.main := by
  intro X R a h0 hR
  refine ⟨fun ha => ⟨fun ⟨K, hK⟩ => ⟨-4 * a * K, fun x => ?_⟩, fun ⟨C, hC⟩ => ?_⟩,
    fun ha => ⟨fun h => ?_, fun ⟨x, hx⟩ K => ?_⟩⟩
  · have hne : a ≠ 0 := ha.ne
    have ht : (0:ℝ) ≤ 1 / (-2 * a) := by
      have : 0 < -2 * a := by linarith
      positivity
    have := hK x _ ht
    rw [hR x _ ht] at this
    have e : 1 - 2 * a * (1 / (-2 * a)) = 2 := by field_simp; ring
    rw [e] at this
    have hpos : 0 < -a := by linarith
    have e2 : 1 / (-2 * a) * (R x 0 / 2) = R x 0 / (-4 * a) := by field_simp; ring
    rw [e2, div_le_iff₀ (by linarith)] at this
    linarith
  · refine ⟨max C 0 / (-2 * a), fun x t ht => ?_⟩
    rw [hR x t ht]
    have hd : 0 < 1 - 2 * a * t := by nlinarith
    have hpos : 0 < -2 * a := by linarith
    rw [le_div_iff₀ hpos, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hd]
    have h1 : R x 0 ≤ max C 0 := le_trans (hC x) (le_max_left _ _)
    have h2 : 0 ≤ max C 0 := le_max_right _ _
    nlinarith [h0 x]
  · obtain ⟨x, t, ht, hK⟩ := h 0
    refine ⟨x, ?_⟩
    rw [hR x t ht, ha] at hK
    simp at hK
    by_contra hc
    push Not at hc
    nlinarith
  · refine ⟨x, (|K| + 1) / R x 0, by positivity, ?_⟩
    rw [hR x ((|K| + 1) / R x 0) (by positivity), ha]
    simp
    rw [div_mul_cancel₀ _ hx.ne']
    linarith [le_abs_self K]
