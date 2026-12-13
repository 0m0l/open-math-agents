import OMAStatements.S_arxiv_2011_04915

open OMA.S_arxiv_2011_04915

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_04915.main := by
  intro V W E F _ _ _ _ K _ G H _ _ hG0 hH0 k
  classical
  have hpart : (G.disjointUnion H).partition = G.partition * H.partition := by
    unfold Decoration.partition Decoration.disjointUnion
    dsimp only
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    refine Finset.sum_equiv (Equiv.sumArrowEquivProdArrow V W (Fin K))
      (fun _ => by simp) (fun φ _ => ?_)
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd,
      Sum.elim_inl, Sum.elim_inr]
    ring
  have hGne : G.partition ≠ 0 := fun h => hG0 (by rw [h, Polynomial.coeff_zero])
  have hHne : H.partition ≠ 0 := fun h => hH0 (by rw [h, Polynomial.coeff_zero])
  unfold inverseRootSum
  rw [hpart, Polynomial.roots_mul (mul_ne_zero hGne hHne), Multiset.map_add, Multiset.sum_add]
