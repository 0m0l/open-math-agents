import OMAStatements.S_mo_466094_general

open OMA.S_mo_466094_general

theorem OMA.solution : type_of% @OMA.S_mo_466094_general.main := by
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  have hmono : Monotone (ball n) := by
    apply monotone_nat_of_le_succ
    intro k
    first
      | (show ball n k ⊆ ball n k ∪ _
         exact Finset.subset_union_left)
      | (simp only [ball]
         exact Finset.subset_union_left)
      | (rw [ball]
         exact Finset.subset_union_left)
      | exact Finset.subset_union_left
  haveI : WellFoundedGT (Finset (ZMod n × ZMod n × ZMod n)) := Finite.to_wellFoundedGT
  obtain ⟨d, hd⟩ := WellFoundedGT.monotone_chain_condition
    (⟨ball n, hmono⟩ : ℕ →o Finset (ZMod n × ZMod n × ZMod n))
  refine ⟨d, fun k hk => ?_⟩
  have h1 : ball n k = ball n d := (hd k (le_of_lt hk)).symm
  have h2 : ball n (k - 1) = ball n d := (hd (k - 1) (by omega)).symm
  have hk0 : k ≠ 0 := by omega
  unfold sphere
  rw [if_neg hk0, h1, h2, Finset.sdiff_self, Finset.card_empty]
