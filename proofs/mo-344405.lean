import OMAStatements.S_mo_344405
import Mathlib
open OMA.S_mo_344405

theorem OMA.solution : type_of% @OMA.S_mo_344405.main := by
  intro G _ _ χ h0 H
  have grid (K : G → G → ℂ) u : dft χ (gridStencil K u) = ∑ a, ∑ y, χ (y - a) * K (y - a) a * u y := by
    simp only [dft, gridStencil, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight a) fun y => χ (y - a) * K (y - a) a * u y]
    simp [mul_assoc]
  have st c u : dft χ (stencil c u) = symbol c χ * dft χ u := by
    rw [show stencil c u = gridStencil (fun _ => c) u from rfl, grid]
    simp only [sub_eq_add_neg, H, symbol, dft, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  exact ⟨st, fun c d u => by rw [st, st, mul_assoc], grid, fun A f u v => by rw [add_sub_add_right_eq_sub]⟩
