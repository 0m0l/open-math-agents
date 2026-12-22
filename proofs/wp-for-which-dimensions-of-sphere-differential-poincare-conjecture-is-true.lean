import OMAStatements.S_wp_for_which_dimensions_of_sphere_differential_poincare_conjecture_is_true
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #185994 by xor2k.

namespace PoincH
open scoped Manifold ContDiff

theorem discrete_of_charted (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] :
    DiscreteTopology M := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hs : (chartAt (EuclideanSpace ℝ (Fin 0)) x).source = {x} := by
    ext y
    constructor
    · intro hy
      exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy (mem_chart_source _ x) (Subsingleton.elim _ _)
    · rintro rfl; exact mem_chart_source _ _
  rw [← hs]; exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source

theorem homotopic_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology Y]
    {f g : ContinuousMap X Y} (h : f.Homotopic g) : f = g := by
  obtain ⟨H⟩ := h
  ext x
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    (show Continuous (fun t => H (t, x)) by fun_prop) (x := 0) (y := 1)
  simpa using this

theorem dpc0 : OMA.S_wp_for_which_dimensions_of_sphere_differential_poincare_conjecture_is_true.DifferentialPoincareConjecture 0 := by
  intro M _ cs _ e
  have := discrete_of_charted M
  have : DiscreteTopology (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) := discrete_of_charted _
  have h1 := homotopic_eq e.left_inv
  have h2 := homotopic_eq e.right_inv
  refine ⟨⟨⟨e.toFun, e.invFun, fun x => congrArg (fun F : ContinuousMap M M => F x) h1,
    fun x => congrArg (fun F : ContinuousMap _ _ => F x) h2⟩, ?_, ?_⟩⟩
  · rw [contMDiff_iff]
    exact ⟨continuous_of_discreteTopology, fun _ _ => contDiffOn_of_subsingleton⟩
  · rw [contMDiff_iff]
    exact ⟨continuous_of_discreteTopology, fun _ _ => contDiffOn_of_subsingleton⟩

end PoincH

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_for_which_dimensions_of_sphere_differential_poincare_conjecture_is_true.main) := by
  have h0 : (0:ℕ) ∈ {n : ℕ | OMA.S_wp_for_which_dimensions_of_sphere_differential_poincare_conjecture_is_true.DifferentialPoincareConjecture n} := PoincH.dpc0
  rintro (h | h) <;> rw [h] at h0 <;> simp at h0
