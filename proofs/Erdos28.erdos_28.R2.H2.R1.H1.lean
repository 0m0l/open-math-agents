import OMAReductions.R_Erdos28_erdos_28_R2_H2_R1

open AdditiveCombinatorics Finset

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R2_H2_R1.H1 := by
  intro S x y _hxy
  let A := (Iic x).filter (· ∈ S)
  let B := (Iic y).filter (· ∈ S)
  let U := (A ×ˢ B) ∪ (B ×ˢ A)
  have bounds (p : ℕ × ℕ) (hp : p ∈ U) :
      p.1 + p.2 ≤ x + y ∧ p.1 ∈ S ∧ p.2 ∈ S := by
    simp only [U, mem_union, mem_product, A, B, mem_filter, mem_Iic] at hp
    rcases hp with h | h <;> exact ⟨by omega, h.1.2, h.2.2⟩
  have mass : U.card ≤ ∑ n ∈ range (x + y + 1), sumRep (S : Set ℕ) n := by
    have maps : (U : Set (ℕ × ℕ)).MapsTo (fun p => p.1 + p.2) (range (x + y + 1)) :=
      fun p hp => mem_range.mpr (Nat.lt_succ_of_le (bounds p hp).1)
    rw [card_eq_sum_card_fiberwise maps]
    apply sum_le_sum
    intro n _
    rw [sumRep_def]
    apply card_le_card
    intro p hp
    obtain ⟨hu, he⟩ := mem_filter.mp hp
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, Finset.mem_coe]
    exact ⟨he, (bounds p hu).2⟩
  have overlap : (A ×ˢ B) ∩ (B ×ˢ A) ⊆ A ×ˢ A := by
    intro p hp
    obtain ⟨h, k⟩ := mem_inter.mp hp
    exact mem_product.mpr ⟨(mem_product.mp h).1, (mem_product.mp k).2⟩
  calc
    2 * A.card * B.card = (A ×ˢ B).card + (B ×ˢ A).card := by
      rw [card_product, card_product]
      ring
    _ = ((A ×ˢ B) ∩ (B ×ˢ A)).card + U.card := by
      rw [add_comm _ U.card]
      exact (card_union_add_card_inter _ _).symm
    _ ≤ (A ×ˢ A).card + _ := Nat.add_le_add (card_le_card overlap) mass
    _ = _ := by rw [card_product, pow_two]
