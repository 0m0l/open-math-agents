import OMAStatements.S_mo_5126
import Mathlib

/-!
On pure tensors the two scalar shifts cancel.
The second pole lies outside the closed disc, so Cauchy's formula applies.
-/

open OMA.S_mo_5126 in
theorem OMA.solution : type_of% @OMA.S_mo_5126.main := by
  constructor
  · intro R _ V W _ _ _ _ A P B Q w h k
    apply TensorProduct.ext'
    intro x y
    have a : A (P x) = x + w • P x := sub_eq_iff_eq_add.mp (LinearMap.congr_fun h x)
    have b : B (Q y) = y - w • Q y := eq_sub_of_add_eq (LinearMap.congr_fun k y)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, a, b, TensorProduct.add_tmul, TensorProduct.tmul_sub,
      TensorProduct.smul_tmul]
    abel
  · intro a b c R ha hb
    have hd : DiffContOnCl ℂ (fun z : ℂ => z + b) (Metric.ball c R) :=
      (differentiable_id.add_const b).diffContOnCl
    have hn : ∀ z ∈ closure (Metric.ball c R), z + b ≠ 0 := by
      intro z hz h
      have hle := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hz)
      rw [eq_neg_of_add_eq_zero_left h, dist_eq_norm] at hle
      exact hb.not_ge hle
    exact (hd.inv hn).two_pi_i_inv_smul_circleIntegral_sub_inv_smul
      (show a ∈ Metric.ball c R by rwa [Metric.mem_ball, dist_eq_norm])
