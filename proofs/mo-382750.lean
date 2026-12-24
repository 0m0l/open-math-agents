import OMAStatements.S_mo_382750

/-!
Source: https://mathoverflow.net/questions/382750
Credit: @Kay0k1

Chart-unknotted spheres only: for any embedding of an open Euclidean region containing the closed unit ball, its unit sphere image bounds an embedded closed ball with exactly that parametrized boundary. No claim that asphericity supplies the chart.
-/

theorem OMA.solution : type_of% @OMA.S_mo_382750.main := by
  intro M _ U h e he
  let i : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → U := Set.inclusion h
  refine ⟨e ∘ i, he.comp (Topology.IsEmbedding.inclusion h), ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨i x, hx, rfl⟩
  · rintro _ ⟨⟨x,hx⟩, hn, rfl⟩
    change ‖x‖ = 1 at hn
    have hb : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hn]
    exact ⟨⟨x,hb⟩, hn, rfl⟩
