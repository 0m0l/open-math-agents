import OMAStatements.S_mo_357778
import Mathlib

def D357 : Type := ℝ

open scoped Manifold ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357778.main) := by
  intro h
  letI tD : TopologicalSpace D357 := ⊥
  haveI : DiscreteTopology D357 := ⟨rfl⟩
  letI cD : ChartedSpace (Fin 0 → ℝ) D357 := ChartedSpace.ofDiscreteTopology
  haveI mD : IsManifold (𝓘(ℝ, Fin 0 → ℝ)) ∞ D357 := IsManifold.of_discreteTopology _
  let f : D357 → ℝ := fun x => (show ℝ from x)
  have hf : ContMDiff (𝓘(ℝ, Fin 0 → ℝ)) (𝓘(ℝ, ℝ)) ∞ f := contMDiff_of_discreteTopology
  have hS := h D357 f hf
  have hempty : {y : ℝ | ∀ x : D357, f x = y →
      Function.Surjective (mfderiv (𝓘(ℝ, Fin 0 → ℝ)) (𝓘(ℝ, ℝ)) f x)} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hy
    obtain ⟨v, hv⟩ := hy (show D357 from y) rfl (1 : ℝ)
    have hv0 : v = 0 := Subsingleton.elim (α := Fin 0 → ℝ) v 0
    rw [hv0, map_zero] at hv
    exact zero_ne_one (α := ℝ) hv
  rw [hempty] at hS
  exact Set.not_nonempty_empty (dense_of_mem_residual hS).nonempty
