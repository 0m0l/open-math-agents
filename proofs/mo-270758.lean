import OMAStatements.S_mo_270758

-- The word is constant (induction closed by grind), so prefix sums are (j+1) times w 0, which has additive order n;
-- these n-1 distinct values all lie in B, contradicting the card bound.
theorem OMA.solution : type_of% @OMA.S_mo_270758.main := by
  intro n hn
  have : Fact (2 < n) := ⟨by omega⟩
  refine ⟨Finset.card_pair ZMod.neg_one_ne_one.symm, by simp, top_unique fun x _ => by simpa using AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_insert (1 : ZMod n) _)) x.cast, ?_⟩
  rintro B hB ⟨w, hw, hr, hp⟩
  have hs : ∀ j < n - 1, w j = w 0 ∧ ∑ i ∈ Finset.range (j+1), w i = (j+1) • w 0 := fun j => by
    induction j <;> grind [Finset.sum_range_succ, succ_nsmul, Finset.sum_range_one]
  have ho : addOrderOf (w 0) = n := by
    rcases Finset.mem_insert.1 (hw 0 (by omega)) with h | h <;> simp_all
  have := Finset.le_card_of_inj_on_range _ hp fun a ha b hb e => by
    rw [(hs a ha).2, (hs b hb).2] at e
    exact Nat.succ_injective (nsmul_injOn_Iio_addOrderOf (show a + 1 < addOrderOf (w 0) by omega) (show b + 1 < _ by omega) e)
  omega
