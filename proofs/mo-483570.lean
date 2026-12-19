import OMAStatements.S_mo_483570
import Mathlib

/-!
The first two claims are the definitions of the matrix product and of the trace. For the third one,
expand both curvature entries as double sums, distribute the product over the sums, and use
`(r • x) * (s • y) = (r * s) • (x * y)` in the exterior algebra.
-/

theorem OMA.solution : type_of% @OMA.S_mo_483570.main := by
  intro R V n d _ _ _ _ _ _ u v c
  dsimp only
  have h1 : ∀ i j, (OMA.S_mo_483570.curvature u v c * OMA.S_mo_483570.curvature u v c) i j =
      ∑ k, OMA.S_mo_483570.curvature u v c i k * OMA.S_mo_483570.curvature u v c k j :=
    fun i j => Matrix.mul_apply
  have h2 : Matrix.trace (OMA.S_mo_483570.curvature u v c * OMA.S_mo_483570.curvature u v c) =
      ∑ i, ∑ k, OMA.S_mo_483570.curvature u v c i k * OMA.S_mo_483570.curvature u v c k i := by
    unfold Matrix.trace
    exact Finset.sum_congr rfl fun i _ => h1 i i
  refine ⟨h1, h2, ?_⟩
  rw [h2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  unfold OMA.S_mo_483570.curvature
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
