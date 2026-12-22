import OMAStatements.S_mo_306116
import Mathlib
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
open OMA.S_mo_306116
theorem OMA.solution : type_of% @OMA.S_mo_306116.main := by
  have constant : omega0R4 ≤ constSmoothFunR4 := by
    rintro g ⟨β, hb, he⟩
    have hd := (show ContDiff ℝ ⊤ g.1 from g.2).differentiable (by simp)
    have hz := extDeriv_extDeriv hb (by simp)
    rw [he] at hz
    refine is_const_of_fderiv_eq_zero hd fun x => ContinuousLinearMap.ext fun v => ?_
    have ev (w : Fin 2 → R4) : stdSympForm w =
        w 0 0 * w 1 1 - w 0 1 * w 1 0 + (w 0 2 * w 1 3 - w 0 3 * w 1 2) := rfl
    have H (u a b : R4) := DFunLike.congr_fun (congrFun hz x) ![u,a,b]
    have h1 := H v ![1,0,0,0] ![0,1,0,0]
    have h2 := H ![1,0,0,0] ![0,0,1,0] ![0,0,0,1]
    have h3 := H ![0,1,0,0] ![0,0,1,0] ![0,0,0,1]
    simp [extDeriv, fderiv_smul_const (hd x) stdSympForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ, ev, Fin.removeNth, Fin.succAbove] at h1 h2 h3
    simpa [h2, h3] using h1
  refine ⟨?_, constant, ?_⟩
  · intro Ω _ _ d w dd law ω hw k
    have dz (a : Ω k) : d k a ∈ omegaCocycles d w ω (k+1) := by
      refine ⟨⟨w a ω, ?_⟩, dd k a⟩
      rw [law k 2 a ω, hw, map_zero, smul_zero, add_zero]
      rfl
    refine ⟨fun a _ => (dz a).1, Submodule.mapQ _ _ ((d k).codRestrict _ dz) ?_, Submodule.mapQ _ _ (Submodule.inclusion inf_le_right) ?_, ?_, ?_, fun _ => rfl, ?_⟩
    · refine sup_le (fun a h => ⟨0, zero_mem _, ?_⟩) fun a h => ⟨a, h, rfl⟩
      simp_all
    · rintro a ⟨b, _, h⟩
      exact ⟨b, h⟩
    · rintro ⟨a⟩ ⟨b⟩ h
      obtain ⟨t, h, e⟩ := (Submodule.Quotient.eq _).1 h
      change d k t = d k a - d k b at e
      exact (Submodule.Quotient.eq _).2 (Submodule.mem_sup.2 ⟨a - b - t, by simp [e], t, h, sub_add_cancel _ _⟩)
    · ext ⟨x⟩
      constructor
      · rintro ⟨⟨y⟩, h⟩
        rw [← h]
        exact (Submodule.Quotient.mk_eq_zero _).2 ⟨y, rfl⟩
      · intro h
        obtain ⟨b, h⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
        exact ⟨Submodule.Quotient.mk b, congrArg _ (Subtype.ext h)⟩
    · rintro ⟨c⟩
      constructor
      · rintro ⟨⟨b⟩, y⟩ a h
        obtain ⟨t, e⟩ := (Submodule.Quotient.eq _).1 (h.trans y.symm)
        change d k t = a.1 - b.1 at e
        have := add_mem (dz t).1 b.2.1
        rwa [e, sub_add_cancel] at this
      · intro h
        exact ⟨Submodule.Quotient.mk ⟨c.1, h c rfl, c.2⟩, rfl⟩
  · rw [sup_eq_left.2 constant]
    intro hf
    let F := ((LinearMap.mulLeft ℝ fun x : R4 => x 1).comp (Polynomial.aeval (R := ℝ) fun x : R4 => x 0).toLinearMap).codRestrict smoothFunR4 fun p => by
      change ContDiff ℝ ⊤ fun x : R4 => x 1 * Polynomial.aeval (fun x : R4 => x 0) p x
      have := p.contDiff_aeval (𝕜 := ℝ) ⊤
      simp only [Polynomial.aeval_fn_apply]
      fun_prop
    refine Polynomial.not_finite (R := ℝ) (.of_injective (constSmoothFunR4.mkQ.comp F) ((injective_iff_map_eq_zero _).2 fun p h => Polynomial.funext fun r => ?_))
    simpa [F, Polynomial.aeval_fn_apply] using (Submodule.Quotient.mk_eq_zero _).1 h ![r,1,0,0] 0
