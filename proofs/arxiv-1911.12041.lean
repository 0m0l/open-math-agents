import OMAStatements.S_arxiv_1911_12041
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12041.main := by
  intro H K _ _ _ _ _ _ A T γ hγ hγA ⟨_, hTc⟩ ⟨w0, hw0⟩
  have hγA' : γ * ‖A‖ ^ 2 < 1 := by
    rcases (sq_nonneg ‖A‖).eq_or_lt with h | h
    · simp [← h] at hγA; linarith
    · rwa [lt_div_iff₀ h] at hγA
  have key : ∀ x w : H, T (A w) = A w →
      ⟪A x - T (A x), A x - T (A x)⟫_ℝ ≤ ⟪A x - T (A x), A x - A w⟫_ℝ := by
    intro x w hw
    have h := hTc (A x) (A w) hw
    simp only [inner_sub_left, inner_sub_right] at h ⊢
    linarith [real_inner_comm (A x) (T (A x))]
  refine ⟨⟨w0, by simp [hw0]⟩, fun x w hw => ?_⟩
  simp only at hw ⊢
  have hAr : A.adjoint (A w - T (A w)) = 0 := by
    simpa [hγ.ne'] using congrArg (fun z => w - z) hw
  have hfix : T (A w) = A w := by
    have k := key w w0 hw0
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left, hAr, inner_zero_left] at k
    exact (sub_eq_zero.1 (inner_self_eq_zero.1 (le_antisymm k real_inner_self_nonneg))).symm
  set r := A x - T (A x)
  have k := key x w hfix
  have hb := (A.adjoint).le_opNorm r
  rw [ContinuousLinearMap.adjoint.norm_map] at hb
  rw [sub_sub_cancel_left, sub_right_comm, inner_neg_left, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_right, real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left, map_sub]
  rw [real_inner_self_eq_norm_sq] at k
  simp only [conj_trivial]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (mul_pos hγ hγ).le,
    mul_le_mul_of_nonneg_left hγA'.le (mul_nonneg hγ.le (sq_nonneg ‖r‖))]
