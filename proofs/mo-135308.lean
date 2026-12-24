import OMAStatements.S_mo_135308
import Mathlib

open scoped ContDiff Manifold

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135308.main) := by
  intro h
  letI tG : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  haveI : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  letI cG : ChartedSpace (Fin 0 → ℝ) (Equiv.Perm (Fin 3)) := ChartedSpace.ofDiscreteTopology
  letI cM : ChartedSpace (Fin 0 → ℝ) (Fin 3) := ChartedSpace.ofDiscreteTopology
  haveI mG : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ (Equiv.Perm (Fin 3)) :=
    IsManifold.of_discreteTopology _
  haveI mM : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ (Fin 3) := IsManifold.of_discreteTopology _
  haveI lG : LieGroup 𝓘(ℝ, Fin 0 → ℝ) ∞ (Equiv.Perm (Fin 3)) :=
    { contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  have hne : MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) ≠ ⊥ := by
    intro hb
    have hmem : Equiv.swap (1 : Fin 3) 2 ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
      rw [MulAction.mem_stabilizer_iff]
      decide
    rw [hb, Subgroup.mem_bot] at hmem
    exact absurd hmem (by decide)
  have := h 0 0 (Equiv.Perm (Fin 3)) (Fin 3) contMDiff_of_discreteTopology
    ⟨fun x => chartAt (Fin 0 → ℝ) x,
      fun x => ⟨mem_chart_source _ x, StructureGroupoid.chart_mem_maximalAtlas _ x⟩,
      fun g x y z _ _ => by
        rw [LinearMap.det_eq_one_of_subsingleton]
        exact one_pos⟩
    (MulAction.stabilizer _ 0) (isClosed_discrete _) hne 0 ⟨1, by simp⟩
  simp at this
