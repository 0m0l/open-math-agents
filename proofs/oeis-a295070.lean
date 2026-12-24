import OMAStatements.S_oeis_a295070

theorem OMA.solution : type_of% @OMA.S_oeis_a295070.main := by
  intro a b ha hb hc h0 h1 h2 hr
  have B j : j + 3 ≤ b j := h2 ▸ hb.add_le_nat j 0
  have H n : (n + 1) ^ 2 ≤ 2 * a n := by
    induction n using Nat.twoStepInduction <;> grind
  have L n : b n ≤ 2 * n + 3 := by
    by_contra
    have := Finset.card_le_card_of_surjOn (s := .disjSum (.range (n + 2)) (.range n))
      (t := .Icc 1 (2 * n + 3)) (Sum.elim a b) fun m hm => ?_
    · simp at this; omega
    simp at hm ⊢
    obtain ⟨j, rfl⟩ | h := em (m ∈ Set.range b)
    · exact .inr ⟨j, hb.lt_iff_lt.1 (by omega), rfl⟩
    obtain ⟨j, rfl⟩ := (hc m hm.1).2 h
    exact .inl ⟨j, by nlinarith [H j], rfl⟩
  have P n : (0 : ℝ) < a n := Nat.cast_pos.2 (h0.symm.trans_le <| ha.monotone n.zero_le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (12 : ℝ)).const_add 1)
    (fun n => (one_le_div (P n)).2 (mod_cast (ha n.lt_add_one).le)) fun n => ?_
  have := P n
  have : a (n + 1) ≤ a n + 2 * b n := by
    obtain _ | m := n
    · grind
    grind [hr (m + 2), ha m.lt_add_one, hb m.lt_add_one]
  field_simp
  norm_cast
  nlinarith [H n, L n]
