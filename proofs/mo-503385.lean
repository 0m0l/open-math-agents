import OMAStatements.S_mo_503385
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_503385.main := by
  intro 𝕜 _ E _ _ x l hw hn
  have h1 := hw (innerSL 𝕜 l)
  simp only [innerSL_apply_apply] at h1
  have h2 : Tendsto (fun n => RCLike.re (inner 𝕜 l (x n))) atTop (𝓝 (RCLike.re (inner 𝕜 l l))) :=
    (RCLike.continuous_re.tendsto _).comp h1
  have heq : ∀ n, ‖x n - l‖ ^ 2 = ‖x n‖ ^ 2 - 2 * RCLike.re (inner 𝕜 l (x n)) + ‖l‖ ^ 2 := by
    intro n
    rw [@norm_sub_sq 𝕜, ← inner_conj_symm, RCLike.conj_re]
  have hsq : Tendsto (fun n => ‖x n - l‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [heq]
    have := ((hn.pow 2).sub (h2.const_mul 2)).add_const (‖l‖ ^ 2)
    convert this using 2
    rw [@inner_self_eq_norm_sq 𝕜]
    ring
  have := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
