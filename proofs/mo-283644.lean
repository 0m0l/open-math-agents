import OMAStatements.S_mo_283644

theorem OMA.solution : type_of% @OMA.S_mo_283644.main := by
  intro K μ L hm hc hs
  have key : ∀ a, OMA.S_mo_283644.CoversAll L a →
      2 ^ Cardinal.mk K ≤ max (Cardinal.mk K) a.card := by
    intro a ha
    have e : L a = Set.univ := Set.eq_univ_of_forall ha
    have h := hc a
    rwa [e, Cardinal.mk_univ, Cardinal.mk_set] at h
  have up : OMA.S_mo_283644.CoversAll L (Order.succ (max (Cardinal.mk K) μ)).ord := by
    intro X
    obtain ⟨a, hX, ha⟩ := hs X
    exact hm (Cardinal.lt_ord.mpr (Order.lt_succ_of_le ha)).le hX
  have low : ∀ a, OMA.S_mo_283644.CoversAll L a → (Order.succ (Cardinal.mk K)).ord ≤ a := by
    intro a ha
    rw [Cardinal.ord_le]
    apply Order.succ_le_of_lt
    exact (lt_max_iff.mp ((Cardinal.cantor _).trans_le (key a ha))).resolve_left (lt_irrefl _)
  refine ⟨up, low, fun h => ?_⟩
  rw [max_eq_left h] at up
  refine ⟨⟨up, low⟩, le_antisymm ?_ (Order.succ_le_of_lt (Cardinal.cantor _))⟩
  have h2 := key _ up
  rwa [Cardinal.card_ord, max_eq_right (Order.le_succ _)] at h2
