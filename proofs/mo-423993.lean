import OMAStatements.S_mo_423993
import Mathlib

/-!
The function is `a + k • (log ‖z‖ - log r)`: `log ‖z‖` is harmonic away from `0`
(`AnalyticAt.harmonicAt_log_norm` for the identity), and harmonic functions are stable under
adding constants and scalar multiples. On `‖z‖ = r` the log term vanishes; on `‖z‖ = R` it equals
`b - a` because `log R - log r ≠ 0`.
-/

open InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_423993.main := by
  intro r R a b hr hR
  have hL : Real.log R - Real.log r ≠ 0 := sub_ne_zero.2 (Real.log_lt_log hr hR).ne'
  refine ⟨fun z hz _ => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz
      linarith
    have hl : HarmonicAt (fun w : ℂ => Real.log ‖w‖) z :=
      analyticAt_id.harmonicAt_log_norm hz0
    have h := (harmonicAt_const a).add
      ((hl.sub (harmonicAt_const (Real.log r))).const_smul (c := (b - a) / (Real.log R - Real.log r)))
    exact h
  · unfold OMA.S_mo_423993.solution
    rw [hz, sub_self, mul_zero, add_zero]
  · unfold OMA.S_mo_423993.solution
    rw [hz, div_mul_cancel₀ _ hL]
    ring
