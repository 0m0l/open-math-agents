import OMAStatements.S_mo_25494

-- Problem: mo-25494
-- Upstream: formal-conjectures statements/mo-25494.lean (declaration OMA.S_mo_25494.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. f = -(du)', so int_a^b f = du(a) - du(b) = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_25494.main := by
  intro a b u du f hu hdu hf ha hb
  refine ⟨?_, fun c x => (hu x).add_const c⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -du x)
    (fun x _ => ((hdu x).neg).congr_deriv (neg_neg _)) hf]
  simp [ha, hb]
