import OMAStatements.S_mo_362117

namespace OMA.P_mo_362117
open Polynomial OMA.S_mo_362117

theorem deriv_cover (w : ℂ) : deriv cover w = 2 * w := by
  have : cover = fun w : ℂ => w ^ 2 := rfl
  rw [this]
  simp

theorem branch_iff (z : ℂ) : branch z ↔ z = 0 := by
  constructor
  · rintro ⟨w, hw, hd⟩
    rw [deriv_cover] at hd
    have : w = 0 := by simpa using hd
    rw [← hw, this]; simp [cover]
  · rintro rfl
    exact ⟨0, by simp [cover], by rw [deriv_cover]; simp⟩

theorem poly_zero_of_forall (P : ℂ[X]) (h : ∀ z : ℂ, z ≠ 0 → P.eval z = 0) : P = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono (s := {z : ℂ | z ≠ 0})
  · intro z hz; exact h z hz
  · exact (Set.finite_singleton (0 : ℂ)).infinite_compl.mono (fun z hz => hz)

end OMA.P_mo_362117

open Polynomial OMA.S_mo_362117 in
/-- Elementary computations; for the independence claim substitute w ↦ -w to kill B, then A·r vanishes at all nonzero points. -/
theorem OMA.solution : type_of% @OMA.S_mo_362117.main := by
  refine ⟨fun w t => ?_, OMA.P_mo_362117.branch_iff, fun r hr => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [cover]; exact sq_eq_sq_iff_eq_or_eq_neg
  · intro w hw
    simp only [gen]
    field_simp
  · intro w
    simp only [gen, constantTerm, cover]
    ring
  · intro A B h
    have hB : B = 0 := by
      apply OMA.P_mo_362117.poly_zero_of_forall
      intro z _
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
      have h1 := h w
      have h2 := h (-w)
      simp only [gen, cover] at h1 h2
      have : (-w) ^ 2 = w ^ 2 := by ring
      rw [this] at h2
      rw [← hw]
      linear_combination (h1 + h2) / 2
    subst hB
    refine ⟨?_, rfl⟩
    have hAr : A * r = 0 := by
      apply OMA.P_mo_362117.poly_zero_of_forall
      intro z hz
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
      have hw0 : w ≠ 0 := by rintro rfl; simp at hw; exact hz hw.symm
      have h1 := h w
      simp only [gen, cover, eval_zero, add_zero] at h1
      rw [eval_mul, ← hw]
      have : A.eval (w ^ 2) * r.eval (w ^ 2) * w = 0 := by linear_combination h1
      simpa [hw0] using this
    rcases mul_eq_zero.mp hAr with h | h
    · exact h
    · exact absurd h hr
  · intro z
    rw [OMA.P_mo_362117.branch_iff]
    simp only [disc, constantTerm]
    constructor
    · intro h
      have : z * r.eval z ^ 2 = 0 := by linear_combination h / 4
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (pow_eq_zero_iff (by norm_num) |>.mp h)
    · rintro (h | h) <;> simp [h]
  · refine ⟨X_sub_C_ne_zero 1, ?_, ?_⟩
    · simp [disc, constantTerm]
    · rw [OMA.P_mo_362117.branch_iff]; norm_num
