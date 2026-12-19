import OMAStatements.S_mo_83982
import Mathlib

/-! Proof: v has all coordinates odd, so it is characteristic: v·Qx ≡ x·Qx (mod 2) for every x.
An integral isometry g with g u = v (or g v = u, using that det g = ±1 makes g invertible)
would transport this to e₀, where u·Qe₀ = 0 but e₀·Qe₀ = 1. -/
open OMA.S_mo_83982 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_83982.main := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨g, hg, h | h⟩
  all_goals
    have iso x y : (g *ᵥ x) ⬝ᵥ (Q *ᵥ (g *ᵥ y)) = x ⬝ᵥ (Q *ᵥ y) := by
      rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← Matrix.mul_assoc,
        hg, ← dotProduct_mulVec]
    have c x : Even (v ⬝ᵥ (Q *ᵥ x) - x ⬝ᵥ (Q *ᵥ x)) := by
      convert (Finset.even_sum (s := .univ) _ fun i _ => (Int.even_mul_pred_self (x i)).mul_left
        (![-1, -1, -1, -1, -1, -1, -1, -1, 1] i)).sub (even_two_mul (x 8)) using 1 <;>
        first | rfl | (simp [v, Q, mulVec_diagonal, dotProduct, Fin.sum_univ_succ]; ring)
    have e0 : (Pi.single 0 1 : Fin 9 → ℤ) ⬝ᵥ (Q *ᵥ Pi.single 0 1) = 1 := by decide
    have ue : u ⬝ᵥ (Q *ᵥ Pi.single 0 1) = 0 := by decide
  · have c := c (g *ᵥ Pi.single 0 1)
    rw [← h, iso, iso, ue, e0] at c
    norm_num at c
  · have : g.det * g.det = 1 := by
      have := congrArg det hg
      simp [det_mul, Q, det_diagonal, Fin.prod_univ_succ] at this
      linarith
    obtain ⟨k, hk⟩ := ((isUnit_iff_isUnit_det g).2 (IsUnit.of_mul_eq_one _ this)).exists_right_inv
    have hx : g *ᵥ (k *ᵥ Pi.single 0 1) = Pi.single 0 1 := by rw [mulVec_mulVec, hk, one_mulVec]
    have c := c (k *ᵥ Pi.single 0 1)
    rw [← iso, ← iso _ (k *ᵥ _), h, hx, ue, e0] at c
    norm_num at c
