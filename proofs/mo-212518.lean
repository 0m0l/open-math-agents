import OMAStatements.S_mo_212518

-- Credit: @menelikbaye-digitalmethod

open Filter Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_212518.main := by
  rintro P _ _ _ ⟨f, limit⟩
  let k (n : ℕ) := max n ((P n).natDegree + 1)
  have hk : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left n _) tendsto_id
  have path : Tendsto (fun n : ℕ => (n, k n)) atTop (atTop ×ˢ atTop) :=
    tendsto_id.prodMk hk
  have zero (n : ℕ) : (P n).coeff (k n) = 0 :=
    coeff_eq_zero_of_natDegree_lt ((Nat.lt_succ_self _).trans_le (le_max_right _ _))
  have along : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 1) := by
    simpa only [Function.comp_def, zero, zero_div] using limit.comp path
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds along)
