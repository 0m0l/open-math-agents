import OMAStatements.S_mo_268115

-- Problem: mo-268115
-- Upstream: formal-conjectures statements/mo-268115.lean:0 (declaration OMA.S_mo_268115.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped ComplexOrder in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268115.main) := fun h => by
  have k := h 2 ⟨⟨fun v x => v 0 * x + v 1 * (1 - x), fun v w => by ext; simp; ring⟩,
      fun c v => by ext; simp; ring⟩
    (fun v w e => by
      have a := congrFun e 0
      have b := congrFun e 1
      ext i; fin_cases i <;> simp_all)
    (.diagonal ![0, 1]) (.diagonal fun i => by fin_cases i <;> simp) ![1, 1]
    (fun x y _ => by simp) Real.pi 1 (-1) (by simp)
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal] at k
  norm_num [← Complex.exp_eq_exp_ℂ] at k
