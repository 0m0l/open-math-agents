import OMAStatements.S_wp_property_b

-- Proof. The n-subsets of Fin (2n) have no Property B: Y or its complement has at least n
-- points, and an n-subset of it misses Z (as Z is disjoint from Y) or misses Y. So the set of
-- obstruction sizes is nonempty, its infimum m n is attained, and smaller sizes are not in it.

open OMA.S_wp_property_b Finset

theorem OMA.solution : type_of% @OMA.S_wp_property_b.main := by
  intro n
  classical
  have h : (noPropertyBSizes n).Nonempty := by
    refine ⟨_, 2 * n, ((univ : Finset (Fin (2 * n))).powersetCard n).image (↑), rfl, by simp, ?_⟩
    rintro ⟨Y, Z, hd, -, hC⟩
    let Y' := univ.filter (· ∈ Y)
    rcases le_total n Y'.card with h | h
    · obtain ⟨A, hA, hc⟩ := exists_subset_card_eq h
      obtain ⟨x, hx, hz⟩ := (hC A (by simp [hc])).2
      exact Set.disjoint_left.mp hd (by simpa [Y'] using hA hx) hz
    · obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (show n ≤ Y'ᶜ.card by rw [card_compl, Fintype.card_fin]; omega)
      obtain ⟨x, hx, hy⟩ := (hC A (by simp [hc])).1
      exact (show x ∉ Y by simpa [Y'] using hA hx) hy
  exact ⟨Nat.sInf_mem h, fun k hk N C hS hc => by_contra fun hB => Nat.notMem_of_lt_sInf hk ⟨N, C, hc, hS, hB⟩⟩
