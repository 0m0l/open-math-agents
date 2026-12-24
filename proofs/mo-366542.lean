import OMAStatements.S_mo_366542
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366542.main := by
  intro 𝕜 _ E _ _ _ x y hy
  have hN : 0 < ‖y‖ ^ 2 := by positivity
  have hyy : inner 𝕜 y y = ((‖y‖ ^ 2 : ℝ) : 𝕜) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  set a : 𝕜 := inner 𝕜 y x with ha
  have key : ‖a • y - (inner 𝕜 y y) • x‖ ^ 2 = ‖y‖ ^ 2 * (‖y‖ ^ 2 * ‖x‖ ^ 2 - ‖a‖ ^ 2) := by
    rw [hyy, @norm_sub_sq 𝕜, norm_smul, norm_smul, inner_smul_left, inner_smul_right, ← ha]
    have h1 : RCLike.re ((starRingEnd 𝕜) a * (((‖y‖ ^ 2 : ℝ) : 𝕜) * a)) = ‖y‖ ^ 2 * ‖a‖ ^ 2 := by
      rw [mul_left_comm, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    rw [h1, RCLike.norm_ofReal, abs_of_pos hN]
    ring
  intro gap
  have hgap : gap = ‖y‖ ^ 2 * ‖x‖ ^ 2 - ‖a‖ ^ 2 := by
    show ‖a • y - (inner 𝕜 y y) • x‖ ^ 2 / ‖y‖ ^ 2 = _
    rw [key]; field_simp
  refine ⟨by rw [hgap]; ring, by positivity, ?_⟩
  have hpos : 0 < gap ↔ a • y - (inner 𝕜 y y) • x ≠ 0 := by
    show 0 < ‖a • y - (inner 𝕜 y y) • x‖ ^ 2 / ‖y‖ ^ 2 ↔ _
    rw [div_pos_iff_of_pos_right hN, ← norm_pos_iff]
    constructor
    · intro h; by_contra h0; push_neg at h0
      have : ‖a • y - (inner 𝕜 y y) • x‖ = 0 := le_antisymm h0 (norm_nonneg _)
      rw [this] at h; norm_num at h
    · intro h; positivity
  rw [hpos, not_iff_not]
  have hyy0 : (inner 𝕜 y y : 𝕜) ≠ 0 := inner_self_ne_zero.mpr hy
  constructor
  · intro h
    refine ⟨a / inner 𝕜 y y, ?_⟩
    have h' : (inner 𝕜 y y : 𝕜) • x = a • y := (sub_eq_zero.mp h).symm
    rw [div_eq_inv_mul, mul_smul, ← h', smul_smul, inv_mul_cancel₀ hyy0, one_smul]
  · rintro ⟨c, rfl⟩
    rw [ha, inner_smul_right, mul_smul, smul_comm, sub_self]
