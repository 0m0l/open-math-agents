import OMAStatements.S_mo_339591
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_339591.main := by
  intro a₀ ha₀
  have hQ : ∀ x : ℝ, OMA.S_mo_339591.Q x x x = 0 := fun x => by
    unfold OMA.S_mo_339591.Q; ring
  refine ⟨fun t => a₀ - 4 * t, fun _ => 2 / a₀, by simp, rfl, fun t ht0 ht => ?_⟩
  have hpos : 0 < a₀ - 4 * t := by linarith
  have h1 : HasDerivAt (fun s => a₀ - 4 * s) (-4) t := by
    simpa using ((hasDerivAt_id t).const_mul 4).const_sub a₀
  refine ⟨hpos, ?_, ?_, ?_, fun htp => ?_⟩
  · show HasDerivAt (fun s => a₀ - 4 * s) (-2 * 2) t
    convert h1 using 1; norm_num
  · rw [hQ]; simpa using hasDerivAt_const t (2 / a₀)
  · rw [hQ]
    show HasDerivAt (fun s => 2 / (a₀ - 4 * s)) (-0 + 2 * (2 / (a₀ - 4 * t)) ^ 2) t
    have h2 := (h1.inv hpos.ne').const_mul 2
    have e : (fun s => 2 / (a₀ - 4 * s)) = (fun s => 2 * (a₀ - 4 * s)⁻¹) := by
      funext s; rw [div_eq_mul_inv]
    rw [e]
    refine h2.congr_deriv ?_
    field_simp
    ring
  · show 2 / a₀ < 2 / (a₀ - 4 * t)
    rw [div_lt_div_iff_of_pos_left (by norm_num) ha₀ hpos]
    linarith
