import OMAStatements.S_mo_392069
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392069.main := by
  intro E
  let x : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let b : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  have hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp [x]
  have hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp [b]
  have hbo : b ∈ (Submodule.span ℝ {x})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [x, b, EuclideanSpace.inner_single_left]
  refine ⟨Submodule.reflection (Submodule.span ℝ {x})ᗮ, ⟨b, hb⟩, ⟨x, hx⟩, ?_, ?_, ?_, ?_⟩
  · exact Submodule.reflection_mem_subspace_eq_self hbo
  · rw [map_neg, Submodule.reflection_mem_subspace_eq_self hbo]
  · exact Submodule.reflection_orthogonalComplement_singleton_eq_neg x
  · intro h
    have h2 : (2:ℝ) • x = 0 := by
      simp only at h; rw [two_smul]; nth_rewrite 1 [← h]; simp
    have : x = 0 := by simpa using h2
    simp [x] at this
