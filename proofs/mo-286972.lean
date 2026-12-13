import OMAStatements.S_mo_286972
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open OMA.S_mo_286972
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_286972.main := by
  intro U H _ _ _ _ _ _ n Φ ΔM ΔN
  have hsum :
      (∑ k : Fin n, |⟪Φ k (ΔM k), ΔN k⟫_ℝ|) ≤
        ∑ k : Fin n, ‖Φ k (ΔM k)‖ * ‖ΔN k‖ :=
    Finset.sum_le_sum fun k _ => abs_real_inner_le_norm _ _
  have hbound :
      (∑ k : Fin n, |⟪Φ k (ΔM k), ΔN k⟫_ℝ|) ^ 2 ≤
        quadVar (fun k => Φ k (ΔM k)) * quadVar ΔN :=
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k : Fin n => ‖Φ k (ΔM k)‖) (fun k => ‖ΔN k‖))
  refine ⟨?_, ?_, hbound, ?_⟩
  · simp only [quadCovar, ContinuousLinearMap.adjoint_inner_right]
  · intro h₁ h₂
    simp only [ContinuousLinearMap.adjoint_inner_right]
  · unfold quadCovar
    exact (pow_le_pow_left₀ (abs_nonneg _)
      (Finset.abs_sum_le_sum_abs (fun k : Fin n => ⟪Φ k (ΔM k), ΔN k⟫_ℝ)
        Finset.univ) 2).trans hbound
