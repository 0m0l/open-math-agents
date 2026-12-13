import OMAStatements.S_arxiv_1912_08783
import Mathlib

namespace OMA.P_arxiv_1912_08783

open Coalgebra HopfAlgebra WithConv

theorem solution_main : type_of% @OMA.S_arxiv_1912_08783.main := by
  intro k H _ _ _ z
  rw [Semigroup.mem_center_iff]
  constructor
  · intro hyp g
    have key : (toConv (LinearMap.mulRight k z) * toConv (antipode k) :
        WithConv (H →ₗ[k] H)) = toConv (LinearMap.smulRight (counit (R := k)) z) := by
      ext h
      exact hyp h
    have h1 : (toConv (LinearMap.mulRight k z) : WithConv (H →ₗ[k] H)) =
        toConv (LinearMap.smulRight (counit (R := k)) z) * toConv LinearMap.id := by
      rw [← key, mul_assoc, LinearMap.antipode_mul_id, mul_one]
    have h2 := congrArg (fun F : WithConv (H →ₗ[k] H) => F g) h1
    simp only at h2
    rw [(ℛ k g).convMul_apply] at h2
    simp only [LinearMap.mulRight_apply, LinearMap.smulRight_apply,
      LinearMap.id_apply] at h2
    rw [h2]
    calc ∑ i ∈ (ℛ k g).index, counit (R := k) ((ℛ k g).left i) • z * (ℛ k g).right i
        = ∑ i ∈ (ℛ k g).index, z * (counit (R := k) ((ℛ k g).left i) • (ℛ k g).right i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_mul_assoc, mul_smul_comm]
      _ = z * g := by rw [← Finset.mul_sum, sum_counit_smul]
  · intro hz h
    unfold OMA.S_arxiv_1912_08783.adjointAction
    rw [(ℛ k h).convMul_apply]
    simp only [LinearMap.mulRight_apply]
    calc ∑ i ∈ (ℛ k h).index, (ℛ k h).left i * z * antipode k ((ℛ k h).right i)
        = ∑ i ∈ (ℛ k h).index, z * ((ℛ k h).left i * antipode k ((ℛ k h).right i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hz, mul_assoc]
      _ = counit (R := k) h • z := by
          rw [← Finset.mul_sum, sum_mul_antipode_eq_algebraMap_counit, Algebra.smul_def,
            Algebra.commutes]

end OMA.P_arxiv_1912_08783

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08783.main :=
  OMA.P_arxiv_1912_08783.solution_main
