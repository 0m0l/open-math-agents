import OMAStatements.S_mo_376238

open OMA.S_mo_376238

-- First part via dotProduct_eq_zero_iff; fiberwise constancy via is_const_of_fderiv_eq_zero, since lineDeriv agrees with fderiv.
theorem OMA.solution : type_of% @OMA.S_mo_376238.main := fun n => ⟨fun v => by simp [omega, ← dotProduct_eq_zero_iff, dotProduct], fun s hs => ⟨fun h =>
  ⟨_, ⟨by fun_prop, fun q p =>
    have d : Differentiable ℝ fun p => s (q, p) := by fun_prop
    is_const_of_fderiv_eq_zero d (fun p => DFunLike.ext _ _ fun b => (d p).lineDeriv_eq_fderiv.symm.trans (h q p b)) p 0⟩, fun ψ hψ => (funext (hψ.2 · 0)).symm⟩, fun ⟨ψ, ⟨_, e⟩, _⟩ q p b => by simp [e]⟩⟩
