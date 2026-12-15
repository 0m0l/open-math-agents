import OMAStatements.S_mo_412914

theorem OMA.solution : type_of% @OMA.S_mo_412914.main := by
  intro n hn x c
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have havg : (∑ j : Fin n, (c - x j)) / (n : ℝ) = c - (∑ j : Fin n, x j) / (n : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have heq : (∑ k : Fin n, (x k - (∑ j, x j) / n) *
      ((c - x k) - (∑ j, (c - x j)) / n)) / n =
      -((∑ k : Fin n, (x k - (∑ j, x j) / n) ^ 2) / n) := by
    rw [havg]
    have hterm : ∀ k : Fin n,
        (x k - (∑ j, x j) / n) * ((c - x k) - (c - (∑ j, x j) / n)) =
        -((x k - (∑ j, x j) / n) ^ 2) := fun k => by ring
    simp_rw [hterm, Finset.sum_neg_distrib, neg_div]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnonneg : 0 ≤ (∑ k : Fin n, (x k - (∑ j, x j) / n) ^ 2) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n)
  linarith
