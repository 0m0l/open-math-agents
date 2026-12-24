import OMAStatements.S_mo_368609
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_368609.main := by
  intro X Y _ _ _ _ F M L g φ E J K zero bound strict diff cok nonzero est
  constructor
  · intro u eq
    have root : F (u 1) = 0 := by simpa using eq.self_of_nhds
    have val : u 1 = g := by
      by_contra h
      exact (strict _ h).not_ge ((bound _).trans_eq (zero _ root))
    refine ⟨val, fun du => ?_⟩
    rw [← val] at diff
    have h := (diff.comp_hasDerivAt 1 du.hasDerivAt).add
      (((hasDerivAt_id' (1:ℝ)).sub_const 1).smul
        (M.hasFDerivAt.comp_hasDerivAt 1 du.hasDerivAt))
    have he := h.congr_of_eventuallyEq (f₁ := fun _ => (0:Y))
      (show (fun _ => (0:Y)) =ᶠ[𝓝 1] _ from eq.mono (fun _ hx => hx.symm))
    have z := he.unique (hasDerivAt_const (1:ℝ) (0:Y))
    have contradiction := congrArg φ z
    simp [val, cok] at contradiction
    exact nonzero contradiction
  · intro t x hx
    have h := est x
    rw [eq_neg_of_add_eq_zero_left hx, map_neg, map_smul, smul_eq_mul, abs_neg, abs_mul] at h
    exact h
