import OMAStatements.S_mo_320497

theorem OMA.solution : type_of% @OMA.S_mo_320497.main := by
  intro n k x
  classical
  have h2 : ∀ a b : ZMod 2, a ≠ b → b = a + 1 := by decide
  have h3 : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  let e : (Fin n → ZMod 2) ≃ Finset (Fin n) :=
    { toFun := fun y => Finset.univ.filter (fun i => x i ≠ y i)
      invFun := fun s i => if i ∈ s then x i + 1 else x i
      left_inv := by
        intro y; funext i
        by_cases h : x i ≠ y i
        · simp [h, (h2 _ _ h).symm]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, if_false]
          exact not_not.mp h
      right_inv := by
        intro s; ext i
        by_cases h : i ∈ s <;> simp [h, h3] }
  calc (Finset.univ.filter fun y : Fin n → ZMod 2 => hammingDist x y ≤ k).card
      = (Finset.univ.filter fun s : Finset (Fin n) => s.card ≤ k).card := by
        apply Finset.card_equiv e
        intro y
        simp [e, hammingDist]
    _ = ∑ i ∈ Finset.range (k + 1),
          ((Finset.univ.filter fun s : Finset (Fin n) => s.card ≤ k).filter fun s => s.card = i).card := by
        apply Finset.card_eq_sum_card_fiberwise
        intro s hs
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hs
        simp only [Finset.coe_range, Set.mem_Iio]; omega
    _ = ∑ i ∈ Finset.range (k + 1), n.choose i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ k := by have := Finset.mem_range.1 hi; omega
        rw [Finset.filter_filter]
        have : (Finset.univ.filter fun s : Finset (Fin n) => s.card ≤ k ∧ s.card = i) =
            Finset.powersetCard i Finset.univ := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ]; constructor
          · exact fun h => h.2
          · intro h; exact ⟨h ▸ hi', h⟩
        rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
