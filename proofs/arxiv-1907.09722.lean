import OMAStatements.S_arxiv_1907_09722

open OMA.S_arxiv_1907_09722 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09722.main := by
  intro m
  unfold starNearChromatic
  rw [Finset.sum_powerset_apply_card
    (f := fun k => C (((-1 : ℚ) ^ k + 1) / 2) * X (k + 1) * X 1 ^ (m - k)),
    Finset.card_univ, Fintype.card_fin, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  split_ifs with he
  · rw [he.neg_one_pow]
    simp [nsmul_eq_mul, mul_assoc, map_natCast]
  · rw [(Nat.not_even_iff_odd.1 he).neg_one_pow]
    simp
