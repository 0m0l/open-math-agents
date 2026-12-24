import OMAStatements.S_mo_286972
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Proof of the discrete Hilbert-space Kunita-Watanabe identities and inequality:
1. Termwise application of `ContinuousLinearMap.adjoint_inner_right` yields both the scalar
   covariation identity `[Φ · M, N] = [M, Φ^* · N]` and the tensor covariation identity.
2. Combining `abs_real_inner_le_norm` termwise with `Finset.sum_mul_sq_le_sq_mul_sq` gives
   `(∑ |⟪Φ_k ΔM_k, ΔN_k⟫|)² ≤ (∑ ‖Φ_k ΔM_k‖²)(∑ ‖ΔN_k‖²)`; the triangle inequality
   `Finset.abs_sum_le_sum_abs` yields the signed form.
-/

open OMA.S_mo_286972
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_286972.main := by
  intro U H _ _ _ _ _ _ n Φ ΔM ΔN
  have h1 : quadCovar (fun k => Φ k (ΔM k)) ΔN =
      quadCovar ΔM (fun k => (Φ k).adjoint (ΔN k)) := by
    unfold quadCovar
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (ContinuousLinearMap.adjoint_inner_right (Φ k) (ΔM k) (ΔN k)).symm
  have h2 : ∀ h₁ h₂ : H,
      (∑ k : Fin n, ⟪Φ k (ΔM k), h₁⟫_ℝ * ⟪ΔN k, h₂⟫_ℝ) =
        ∑ k : Fin n, ⟪ΔM k, (Φ k).adjoint h₁⟫_ℝ * ⟪ΔN k, h₂⟫_ℝ := by
    intro h₁ h₂
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
  have h3 : (∑ k : Fin n, |⟪Φ k (ΔM k), ΔN k⟫_ℝ|) ^ 2 ≤
      quadVar (fun k => Φ k (ΔM k)) * quadVar ΔN := by
    have hle : ∑ k : Fin n, |⟪Φ k (ΔM k), ΔN k⟫_ℝ| ≤
        ∑ k : Fin n, ‖Φ k (ΔM k)‖ * ‖ΔN k‖ :=
      Finset.sum_le_sum fun k _ => abs_real_inner_le_norm (Φ k (ΔM k)) (ΔN k)
    have hnn : 0 ≤ ∑ k : Fin n, |⟪Φ k (ΔM k), ΔN k⟫_ℝ| :=
      Finset.sum_nonneg fun k _ => abs_nonneg _
    have hsq : (∑ k : Fin n, |⟪Φ k (ΔM k), ΔN k⟫_ℝ|) ^ 2 ≤
        (∑ k : Fin n, ‖Φ k (ΔM k)‖ * ‖ΔN k‖) ^ 2 :=
      pow_le_pow_left₀ hnn hle 2
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k => ‖Φ k (ΔM k)‖) (fun k => ‖ΔN k‖))
  have h4 : |quadCovar (fun k => Φ k (ΔM k)) ΔN| ^ 2 ≤
      quadVar (fun k => Φ k (ΔM k)) * quadVar ΔN := by
    have htri : |quadCovar (fun k => Φ k (ΔM k)) ΔN| ≤
        ∑ k : Fin n, |⟪Φ k (ΔM k), ΔN k⟫_ℝ| :=
      Finset.abs_sum_le_sum_abs _ _
    have hsq : |quadCovar (fun k => Φ k (ΔM k)) ΔN| ^ 2 ≤
        (∑ k : Fin n, |⟪Φ k (ΔM k), ΔN k⟫_ℝ|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) htri 2
    exact hsq.trans h3
  exact ⟨h1, h2, h3, h4⟩
