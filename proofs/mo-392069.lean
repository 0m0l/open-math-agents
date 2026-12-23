import OMAStatements.S_mo_392069
import Mathlib

-- Credit: @menelikbaye-digitalmethod

open Submodule

theorem OMA.solution : type_of% @OMA.S_mo_392069.main := by
  let b : EuclideanSpace ℝ (Fin 4) := PiLp.single 2 0 1
  let x : EuclideanSpace ℝ (Fin 4) := PiLp.single 2 1 1
  let K := ℝ ∙ b
  have hb : b ∈ K := Submodule.mem_span_singleton_self b
  have hx : x ∈ Kᗮ := by
    rw [mem_orthogonal_singleton_iff_inner_right]
    change @inner ℝ _ _ (EuclideanSpace.single 0 1) x = 0
    rw [EuclideanSpace.inner_single_left]
    norm_num [x, PiLp.single_apply]
  have fix := reflection_mem_subspace_eq_self hb
  refine ⟨K.reflection, ⟨b, by simp [b, Metric.mem_sphere, dist_zero_right]⟩,
    ⟨x, by simp [x, Metric.mem_sphere, dist_zero_right]⟩, fix, ?_,
    reflection_mem_subspace_orthogonalComplement_eq_neg hx, ?_⟩
  · simp [fix]
  · intro eq
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) eq
    norm_num [x, PiLp.single_apply] at this
