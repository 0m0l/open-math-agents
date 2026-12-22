import OMAStatements.S_mse_5129856

open OMA.S_mse_5129856

/-! The two disjoint families of configurations are as in the original proof by @Genbox. -/
theorem OMA.solution : type_of% @OMA.S_mse_5129856.main := by
  intro h
  unfold count
  have key : (Finset.univ.filter (@collides h)) =
      (Finset.univ ×ˢ ({(false, false), (true, true)} : Finset (Bool × Bool))) ∪
      (({fun _ => false} : Finset (Fin h → Bool)) ×ˢ ({(false, true), (true, false)} : Finset (Bool × Bool))) := by
    ext ⟨f, x, y⟩
    cases x <;> cases y <;> simp [collides, bit, funext_iff]
  rw [key, Finset.card_union_of_disjoint]
  · simp [Finset.card_product, Fintype.card_fun]
  · exact Finset.disjoint_product.mpr (Or.inr (by decide))
