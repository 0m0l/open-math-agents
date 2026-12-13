import OMAStatements.S_arxiv_1911_12041
import Mathlib

namespace OMA.P_arxiv_1911_12041

open scoped InnerProductSpace
open OMA.S_arxiv_1911_12041

theorem solution_main : type_of% @OMA.S_arxiv_1911_12041.main := by
  intro H K _ _ _ _ _ _ A T γ hγ hγA hT hw0
  obtain ⟨w0, hw0⟩ := hw0
  obtain ⟨_, hTc⟩ := hT
  have hA : 0 < ‖A‖ ^ 2 := by
    rcases (sq_nonneg ‖A‖).lt_or_eq with h | h
    · exact h
    · rw [← h] at hγA; simp at hγA; linarith
  have hγA' : γ * ‖A‖ ^ 2 < 1 := by
    rw [lt_div_iff₀ hA] at hγA; linarith
  have hadj : ∀ y : K, ‖A.adjoint y‖ ≤ ‖A‖ * ‖y‖ := by
    intro y
    have := (A.adjoint).le_opNorm y
    rwa [ContinuousLinearMap.adjoint.norm_map] at this
  -- key cutter estimate for T at A x with fixed point A w
  have key : ∀ x w : H, T (A w) = A w →
      ‖A x - T (A x)‖ ^ 2 ≤ ⟪A x - T (A x), A x - A w⟫_ℝ := by
    intro x w hw
    have h := hTc (A x) (A w) hw
    have e1 : T (A x) - A x = -(A x - T (A x)) := by abel
    have e2 : T (A x) - A w = (A x - A w) - (A x - T (A x)) := by abel
    rw [e1, e2, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    linarith
  refine ⟨⟨w0, ?_⟩, ?_⟩
  · simp [hw0]
  · intro x w hw
    simp only at hw ⊢
    -- show T (A w) = A w
    have hAr : A.adjoint (A w - T (A w)) = 0 := by
      have h1 : γ • A.adjoint (A w - T (A w)) = 0 := by
        have := congrArg (fun z => w - z) hw
        simpa using this
      rcases smul_eq_zero.mp h1 with h | h
      · linarith
      · exact h
    have hfix : T (A w) = A w := by
      have k := key w w0 hw0
      have z : ⟪A w - T (A w), A w - A w0⟫_ℝ = 0 := by
        rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left, hAr, inner_zero_left]
      rw [z] at k
      have : ‖A w - T (A w)‖ = 0 := by nlinarith [norm_nonneg (A w - T (A w))]
      rw [norm_eq_zero, sub_eq_zero] at this
      exact this.symm
    set r := A x - T (A x) with hr
    have k := key x w hfix
    have e1 : x - γ • A.adjoint r - x = -(γ • A.adjoint r) := by abel
    have e2 : x - γ • A.adjoint r - w = (x - w) - γ • A.adjoint r := by abel
    rw [e1, e2, inner_neg_left, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq,
      ContinuousLinearMap.adjoint_inner_left, map_sub]
    simp only [conj_trivial]
    have hb := hadj r
    have hb2 : ‖A.adjoint r‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖r‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hrr := sq_nonneg ‖r‖
    nlinarith [mul_le_mul_of_nonneg_left hb2 (le_of_lt (mul_pos hγ hγ)),
      mul_le_mul_of_nonneg_left hγA'.le (mul_nonneg hγ.le hrr)]

end OMA.P_arxiv_1911_12041

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12041.main :=
  OMA.P_arxiv_1911_12041.solution_main
