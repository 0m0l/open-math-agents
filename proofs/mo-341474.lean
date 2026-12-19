import OMAStatements.S_mo_341474
import Mathlib

open EuclideanGeometry InnerProductGeometry

theorem OMA.acute_of_inner {x y : EuclideanSpace ℝ (Fin 2)} (h : 0 < inner ℝ x y) :
    InnerProductGeometry.angle x y < Real.pi / 2 := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  have hy : y ≠ 0 := by rintro rfl; simp at h
  unfold InnerProductGeometry.angle
  rw [Real.arccos_lt_pi_div_two]
  exact div_pos h (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))

theorem OMA.obtuse_of_inner {x y : EuclideanSpace ℝ (Fin 2)} (h : inner ℝ x y < 0) :
    Real.pi / 2 < InnerProductGeometry.angle x y := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  have hy : y ≠ 0 := by rintro rfl; simp at h
  unfold InnerProductGeometry.angle
  rw [← not_le, Real.arccos_le_pi_div_two, not_le]
  exact div_neg_of_neg_of_pos h (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))

theorem OMA.solution : type_of% @OMA.S_mo_341474.main := by
  intro A B C hA hB h
  obtain ⟨u, rfl⟩ : ∃ u, A = u + C := ⟨A - C, by simp⟩
  obtain ⟨v, rfl⟩ : ∃ v, B = v + C := ⟨B - C, by simp⟩
  have hM : midpoint ℝ (u + C) (v + C) = (1/2 : ℝ) • (u + v) + C := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have hu : u ≠ 0 := by rintro rfl; simp at hA
  have hv : v ≠ 0 := by rintro rfl; simp at hB
  have huv : inner ℝ u v = 0 := by
    rw [inner_eq_zero_iff_angle_eq_pi_div_two]
    simpa [EuclideanGeometry.angle] using h
  unfold OMA.S_mo_341474.IsAcute OMA.S_mo_341474.IsObtuse
  simp only [EuclideanGeometry.angle, dist_eq_norm_vsub, vsub_eq_sub, hM]
  have e1 : (1/2:ℝ) • (u + v) + C - (u + C) = (1/2:ℝ) • (v - u) := by module
  have e2 : (1/2:ℝ) • (u + v) + C - C = (1/2:ℝ) • (u + v) := by module
  have e3 : (1/2:ℝ) • (u + v) + C - (v + C) = (1/2:ℝ) • (u - v) := by module
  have e4 : C - (u + C) = -u := by module
  have e5 : C - (v + C) = -v := by module
  have e6 : u + C - ((1/2:ℝ) • (u + v) + C) = (1/2:ℝ) • (u - v) := by module
  have e7 : v + C - ((1/2:ℝ) • (u + v) + C) = (1/2:ℝ) • (v - u) := by module
  have e8 : C - ((1/2:ℝ) • (u + v) + C) = -((1/2:ℝ) • (u + v)) := by module
  have e9 : u + C - C = u := by module
  have e10 : v + C - C = v := by module
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  have ha : 0 < inner ℝ u u := real_inner_self_pos.mpr hu
  have hb : 0 < inner ℝ v v := real_inner_self_pos.mpr hv
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, huv, hvu]
    ring
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, huv, hvu]
    ring
  · intro hne
    rw [norm_neg, norm_neg] at hne
    have hne2 : inner ℝ u u ≠ inner ℝ v v := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      intro hc
      exact hne (by nlinarith [norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ + ‖v‖)])
    rcases lt_or_gt_of_ne hne2 with hlt | hlt
    · left
      refine ⟨⟨?_, ?_, ?_⟩, Or.inr (Or.inl ?_)⟩
      all_goals first
        | apply OMA.acute_of_inner
        | apply OMA.obtuse_of_inner
      all_goals
        simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
          inner_neg_left, inner_neg_right,
          real_inner_smul_left, real_inner_smul_right, huv, hvu]
        linarith
    · right
      refine ⟨Or.inr (Or.inl ?_), ⟨?_, ?_, ?_⟩⟩
      all_goals first
        | apply OMA.acute_of_inner
        | apply OMA.obtuse_of_inner
      all_goals
        simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
          inner_neg_left, inner_neg_right,
          real_inner_smul_left, real_inner_smul_right, huv, hvu]
        linarith
