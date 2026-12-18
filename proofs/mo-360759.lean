import OMAStatements.S_mo_360759
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_360759.main := by
  intro V _ _ G _
  have hA : (G.lapMatrix ℝ).IsHermitian := G.isHermitian_lapMatrix ℝ
  refine ⟨hA.eigenvectorBasis, hA.eigenvalues, hA.mulVec_eigenvectorBasis, fun x => ⟨?_, ?_, ?_⟩⟩
  · exact hA.eigenvectorBasis.sum_repr x
  · rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
  · have hx := hA.eigenvectorBasis.sum_repr x
    calc G.lapMatrix ℝ *ᵥ ⇑x = G.lapMatrix ℝ *ᵥ
          ⇑(∑ j, hA.eigenvectorBasis.repr x j • hA.eigenvectorBasis j) := by rw [hx]
      _ = ∑ j, (hA.eigenvalues j * hA.eigenvectorBasis.repr x j) • ⇑(hA.eigenvectorBasis j) := by
        rw [WithLp.ofLp_sum, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul, mul_comm]
