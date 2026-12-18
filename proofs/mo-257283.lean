import OMAStatements.S_mo_257283
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_257283.main := by
  intro m n A b hb
  have hset : {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ b} = Metric.closedBall 0 b := by
    ext x; simp
  have hcA : Continuous (fun x : EuclideanSpace ℂ (Fin n) => A.mulVec (WithLp.ofLp x)) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin A)).comp (PiLp.continuous_ofLp 2 _)
  have hcont : Continuous (OMA.S_mo_257283.outputNorm A) := by
    unfold OMA.S_mo_257283.outputNorm
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hcA).norm
  have hK : IsCompact {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ b} := by
    rw [hset]; exact isCompact_closedBall 0 b
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ b} := by
    simpa using hb
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn ⟨0, h0⟩ hcont.continuousOn
  refine ⟨x₀, hx₀, ?_⟩
  have hnn : ∀ x, 0 ≤ OMA.S_mo_257283.outputNorm A x := fun x =>
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have hz : OMA.S_mo_257283.outputNorm A 0 = 0 := by
    simp [OMA.S_mo_257283.outputNorm]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hnn x, hmax hx⟩
  · have hconn : IsPreconnected (OMA.S_mo_257283.outputNorm A '' {x | ‖x‖ ≤ b}) := by
      rw [hset]
      exact ((convex_closedBall 0 b).isPreconnected).image _ hcont.continuousOn
    exact hconn.Icc_subset ⟨0, h0, hz⟩ ⟨x₀, hx₀, rfl⟩
