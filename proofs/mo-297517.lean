import OMAStatements.S_mo_297517

/- Use @marcusbuffett's approximation by a representative of each ball.
It is constant on every such ball, so compactness makes it globally Lipschitz. -/
open Metric in
theorem OMA.solution : type_of% @OMA.S_mo_297517.main := by
  classical
  intro X Y _ _ _ _ f hf ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  let B (x : X) : {s : Set X // s.Nonempty} := ⟨ball x δ, x, mem_ball_self hδ⟩
  let value (s : {s : Set X // s.Nonempty}) := f s.2.choose
  have localBound : LocallyLipschitzOn Set.univ (value ∘ B) := by
    intro x _
    refine ⟨0, ball x δ, nhdsWithin_le_nhds (ball_mem_nhds _ hδ), ?_⟩
    intro y hy z hz
    have same {w : X} (hw : w ∈ ball x δ) : B x = B w :=
      Subtype.ext (IsUltrametricDist.ball_eq_of_mem hw)
    simp [← same hy, ← same hz]
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_univ localBound
  exact ⟨_, K, lipschitzOnWith_univ.mp hK, fun x => hu (B x).2.choose_spec⟩
