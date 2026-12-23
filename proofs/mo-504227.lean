import OMAStatements.S_mo_504227

open OMA.S_mo_504227

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504227.main) := by
  intro H
  obtain ⟨φ, hper, hd⟩ := H ⟨fun y v => Real.exp (y + v),
    Real.contDiff_exp.comp (contDiff_fst.add contDiff_snd), fun y v => Real.exp (y + v),
    fun y v a => ⟨(Real.exp_pos _).ne', by simp [EL, deriv_comp_const_add]; ring⟩⟩
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (by simpa using (hper 0).symm) fun x _ => hd x
  exact one_ne_zero hc
