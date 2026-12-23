import OMAStatements.S_arxiv_2002_05861

open OMA.S_arxiv_2002_05861

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_05861.main := by
  intro l x t _ ht hD
  let subsets := (Finset.univ : Finset (Fin (l + 1))).powerset
  let c (s : Finset (Fin (l + 1))) : ℝ := ∏ i ∈ s, -x i
  have expand : denominator x = fun u => ∑ s ∈ subsets, c s * u ^ s.card := by
    funext u
    calc
      denominator x u = ∏ i, (1 + (-x i) * u) := by
        simp only [denominator, neg_mul, sub_eq_add_neg]
      _ = ∑ s ∈ subsets, ∏ i ∈ s, (-x i) * u := Finset.prod_one_add _
      _ = ∑ s ∈ subsets, c s * u ^ s.card := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, c]
  let dD := ∑ s ∈ subsets, c s * ((s.card : ℝ) * t ^ (s.card - 1))
  have hderiv : HasDerivAt (denominator x) dD t := by
    rw [expand]
    exact HasDerivAt.fun_sum fun s _ => (hasDerivAt_pow s.card t).const_mul (c s)
  have hparameter : HasDerivAt (parameter x)
      ((-1 * denominator x t - (-t) * dD) / denominator x t ^ 2) t :=
    (hasDerivAt_neg' t).fun_div hderiv hD
  have hquotient : parameter x t / t = -(denominator x t)⁻¹ := by
    unfold parameter
    field_simp [ht, hD]
  calc
    _ = denominator x t - t * dD := by
      rw [hquotient, hparameter.deriv]
      simp only [neg_sq, inv_pow, inv_inv]
      field_simp [hD]
      ring
    _ = _ := by
      rw [congrFun expand t]
      change (∑ s ∈ subsets, c s * t ^ s.card) -
        t * (∑ s ∈ subsets, c s * ((s.card : ℝ) * t ^ (s.card - 1))) =
          ∑ s ∈ subsets, (1 - (s.card : ℝ)) * (c s * t ^ s.card)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s _
      cases s.card with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_sub_one, pow_succ]
        ring
