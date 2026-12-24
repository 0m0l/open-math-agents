import OMAStatements.S_mo_247253
theorem OMA.solution : type_of% @OMA.S_mo_247253.main :=
  ⟨Complex.ofReal_injective, ⟨Complex.I, Complex.I_ne_zero, by norm_num [Complex.I_sq]⟩,
    fun ⟨v, _, hv⟩ => by have hs := sq_nonneg v; nlinarith⟩
