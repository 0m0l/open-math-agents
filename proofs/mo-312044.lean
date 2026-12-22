import OMAStatements.S_mo_312044

open Set Filter OMA.S_mo_312044

theorem OMA.solution : type_of% @OMA.S_mo_312044.main := by
  intro G _ S _ _ _ hgrowth M hM hvanishing
  obtain ⟨C, r, hC, hr, hgrowth⟩ := hgrowth
  have hcard (n : ℕ) : (({g : G | wordLength S g = n}).ncard : ℝ) ≠ 0 :=
    (lt_of_lt_of_le
      (div_pos (pow_pos (zero_lt_one.trans hr) n) (zero_lt_one.trans hC))
      (hgrowth n).1).ne'
  have hmem : (0 : ℝ) ∈ Icc (-M) M := ⟨neg_nonpos.mpr hM, hM⟩
  -- The zero homomorphism maps the entire sphere into the interval.
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 0) :=
    (hvanishing (0 : Additive G →+ ℝ)).congr fun n => by
      simp only [AddMonoidHom.zero_apply, hmem, and_true]
      exact div_self (hcard n)
  -- adapted from `refute_main` in proofs/mo-413695.lean
  exact one_ne_zero (tendsto_const_nhds_iff.mp hconst)
