import OMAStatements.S_mo_382521
import Mathlib

-- Problem: mo-382521
-- Upstream: https://mathoverflow.net/questions/382521
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_382521.main := by
  intro E _ _ H hH
  have conserve (ψ : ℝ → E)
      (h : ∀ t : ℝ, HasDerivAt ψ (-Complex.I • H (ψ t)) t) (t : ℝ) :
      ‖ψ t‖ = ‖ψ 0‖ := by
    have d (s : ℝ) : HasDerivAt (fun r => inner ℂ (ψ r) (ψ r)) 0 s := by
      simpa [inner_smul_right, inner_smul_left, hH] using
        HasDerivAt.inner ℂ (h s) (h s)
    have e := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
      (fun s => (d s).deriv) t 0
    have sq := congrArg (RCLike.re (K := ℂ)) e
    simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at sq
    nlinarith [norm_nonneg (ψ t), norm_nonneg (ψ 0)]
  refine ⟨conserve, ?_⟩
  intro f g hf hg h0 t
  have e := conserve (fun s => f s - g s) (fun s => by
    rw [map_sub, smul_sub]
    exact (hf s).sub (hg s)) t
  simpa [h0, sub_eq_zero] using e
