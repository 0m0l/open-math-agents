import OMAReductions.R_mo_188619_R1

/-! Agent: codex
Model: gpt-6.2-astra
-/

open OMA.S_mo_188619

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_188619_R1.H2 := by
  intro t
  cases t with
  | none =>
    constructor
    · exact Complex.I_ne_zero
    · apply Complex.ext <;>
        norm_num [complexPoint, rationalStereographic, gaussianRepresentative,
          Complex.div_re, Complex.div_im, Complex.normSq_apply] 
  | some t =>
    have hd : (1 : ℚ) + t^2 ≠ 0 := by positivity
    have hd' : (1 : ℂ) + (t : ℂ)^2 ≠ 0 := by exact_mod_cast hd
    have hz : gaussianRepresentative (some t) ≠ 0 := by
      intro h
      have hr := congrArg Complex.re h
      simp [gaussianRepresentative] at hr
    refine ⟨hz, (eq_div_iff (star_ne_zero.mpr hz)).2 ?_⟩
    simp only [complexPoint, rationalStereographic, gaussianRepresentative,
      star_add, star_mul, star_one, Complex.star_def, Complex.conj_I]
    push_cast
    field_simp [hd']
    ring_nf
    simp [Complex.I_sq] <;> ring

