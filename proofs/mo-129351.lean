import OMAStatements.S_mo_129351
import Mathlib

/-!
Take a i = x ↦ ⟪v 0, x⟫ • v i and b i = x ↦ ⟪v i, x⟫ • v 0. Then b i * a i = x ↦ ⟪v 0, x⟫ • v 0,
so the reversed sum maps v 0 to (n+1) • v 0 and has norm at least n+1. On the other side,
(∑ a i * X * b i) y = ⟪v 0, X v 0⟫ • ∑ ⟪v i, y⟫ • v i, and the projection p = ∑ ⟪v i, y⟫ • v i
satisfies ⟪p, p⟫ = ⟪p, y⟫, hence ‖p‖ ≤ ‖y‖.
-/

theorem OMA.solution : type_of% @OMA.S_mo_129351.main := by
  intro H _ _ _ v hv n
  have hw : Orthonormal ℂ (fun i : Fin (n + 1) => v i) := hv.comp _ Fin.val_injective
  have hn0 : ‖v 0‖ = 1 := hv.1 0
  refine ⟨fun i => (innerSL ℂ (v 0)).smulRight (v i), fun i => (innerSL ℂ (v i)).smulRight (v 0),
    ?_, ?_⟩
  · intro X Y hX hY
    have hc : ‖inner ℂ (v 0) (X (v 0))‖ ≤ 1 := by
      have h1 := norm_inner_le_norm (𝕜 := ℂ) (v 0) (X (v 0))
      have h2 := X.le_opNorm (v 0)
      rw [hn0] at h1 h2
      nlinarith [norm_nonneg (X (v 0))]
    have hp : ∀ y : H, ‖∑ i : Fin (n + 1), inner ℂ (v i) y • v i‖ ≤ ‖y‖ := by
      intro y
      have h0 := hw.inner_sum (fun i => inner ℂ (v i) y) (fun i => inner ℂ (v i) y) Finset.univ
      have h1 : inner ℂ (∑ i : Fin (n + 1), inner ℂ (v i) y • v i)
          (∑ i : Fin (n + 1), inner ℂ (v i) y • v i) =
          inner ℂ (∑ i : Fin (n + 1), inner ℂ (v i) y • v i) y := by
        rw [h0, sum_inner]
        simp only [inner_smul_left]
      have h2 : ‖∑ i : Fin (n + 1), inner ℂ (v i) y • v i‖ ^ 2 ≤
          ‖∑ i : Fin (n + 1), inner ℂ (v i) y • v i‖ * ‖y‖ := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), h1]
        exact re_inner_le_norm _ _
      nlinarith [norm_nonneg (∑ i : Fin (n + 1), inner ℂ (v i) y • v i), norm_nonneg y]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    calc _ = ‖inner ℂ (v 0) (X (v 0)) • ∑ i : Fin (n + 1), inner ℂ (v i) (Y x) • v i‖ := by
          congr 1
          simp only [sum_apply, mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply,
            innerSL_apply_apply, map_smul, Finset.smul_sum, smul_smul, mul_comm]
      _ ≤ 1 * ‖Y x‖ := by
          rw [norm_smul]
          exact mul_le_mul hc (hp _) (norm_nonneg _) zero_le_one
      _ ≤ ‖x‖ := by
          rw [one_mul]
          exact (Y.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hY)
  · calc ((n : ℝ) + 1) = ‖(∑ i : Fin (n + 1), (innerSL ℂ (v i)).smulRight (v 0) *
          (innerSL ℂ (v 0)).smulRight (v i)) (v 0)‖ := by
          simp [sum_apply, mul_apply_eq_comp, hv.1, RCLike.norm_nsmul (K := ℂ)]
      _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
      _ = _ := by rw [hn0, mul_one]
