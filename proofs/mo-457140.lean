import OMAStatements.S_mo_457140

open OMA.S_mo_457140

theorem OMA.solution : type_of% @OMA.S_mo_457140.main := by
  intro P hp hz
  refine ⟨differentiable_fst.add (((hp.comp differentiable_fst).pow 2).mul differentiable_snd),
    ?_, ?_⟩
  · intro x y
    by_cases h : P x = 0
    · left
      have d := (hasDerivAt_id' x).add (((hp x).hasDerivAt.pow 2).mul_const y)
      exact d.deriv.trans_ne (by simp [h])
    · right
      have d := ((hasDerivAt_id' y).const_mul (P x ^ 2)).const_add x
      exact d.deriv.trans_ne (by simp [h])
  intro c hc
  have dg : DifferentiableOn ℂ (fun x => (c-x) / P x ^ 2) {x | P x ≠ 0} :=
    ((differentiable_const c).sub differentiable_id).differentiableOn.div
      (hp.pow 2).differentiableOn (fun x hx => pow_ne_zero 2 hx)
  have eq : {z | level P z = c} =
      (fun x => (x, (c-x) / P x ^ 2)) '' {x | P x ≠ 0} := by
    ext ⟨x,y⟩
    change x + P x ^ 2 * y = c ↔ _
    constructor
    · intro e
      have hx : P x ≠ 0 := by
        intro h
        simp [h] at e
        exact hc (e ▸ h)
      refine ⟨x, hx, Prod.ext rfl ?_⟩
      change (c-x) / P x ^ 2 = y
      rw [div_eq_iff (pow_ne_zero 2 hx), ← e, add_sub_cancel_left, mul_comm]
    · rintro ⟨t, ht, he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      change P t ≠ 0 at ht
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 ht), add_sub_cancel]
  refine ⟨dg, eq, ?_⟩
  rw [eq]
  have path : IsPathConnected {x | P x ≠ 0} :=
    hz.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
  exact path.image' (continuousOn_id.prodMk dg.continuousOn)
