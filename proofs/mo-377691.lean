import OMAStatements.S_mo_377691
import Mathlib

/-- componentwise: conjugation and negation are continuous involutions, and `-x = x` forces `x = 0` -/
theorem OMA.solution : type_of% @OMA.S_mo_377691.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_377691.doldInvolution
    exact Continuous.prodMk
      (continuous_pi fun i => ((continuous_apply i).comp continuous_fst).star)
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd).neg _)
  · rintro ⟨z, x, hx⟩
    simp [OMA.S_mo_377691.doldInvolution]
  · rintro ⟨z, x, hx⟩ h
    have h2 : -x = x := congrArg (fun q : (Fin 3 → ℂ) × OMA.S_mo_377691.S1 => (q.2 : ℂ)) h
    have h3 : x = 0 := by linear_combination (-1 / 2 : ℂ) * h2
    rw [h3, norm_zero] at hx
    exact zero_ne_one hx
  · intro c z x
    funext i
    simp [OMA.S_mo_377691.doldInvolution]
