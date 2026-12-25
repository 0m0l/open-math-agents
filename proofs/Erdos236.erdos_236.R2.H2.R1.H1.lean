import OMAReductions.R_Erdos236_erdos_236_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos236_erdos_236_R2_H2_R1.H1 := by
  intro L K A hA
  let B := fun i : ℕ => A.filter fun k => k + (i + 1) ∈ A
  let D := (range K).biUnion B
  let S := A \ D
  have gap (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (hlt : x < y) :
      x + K ≤ y := by
    by_contra! h
    apply (mem_sdiff.mp hx).2
    refine mem_biUnion.mpr ⟨y - x - 1, mem_range.mpr (by omega), ?_⟩
    apply mem_filter.mpr
    rw [show x + (y - x - 1 + 1) = y by omega]
    exact ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1⟩
  have pack : K * S.card ≤ L + K := by
    conv_lhs => rw [← card_range K, ← card_product]
    rw [← card_range (L + K)]
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 + p.1)
    · rintro ⟨i,x⟩ hp
      obtain ⟨hi,hx⟩ := mem_product.mp hp
      have hxL := mem_range.mp (hA (mem_sdiff.mp hx).1)
      have hiK := mem_range.mp hi
      apply mem_range.mpr
      change x + i < L + K
      omega
    · rintro ⟨i,x⟩ hp ⟨j,y⟩ hq he
      obtain ⟨hi,hx⟩ := mem_product.mp hp
      obtain ⟨hj,hy⟩ := mem_product.mp hq
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      change x + i = y + j at he
      rcases lt_trichotomy x y with h | h | h
      · have := gap x y hx hy h
        omega
      · subst y
        rw [Nat.add_left_cancel he]
      · have := gap y x hy hx h
        omega
  have hd : D.card ≤ ∑ i ∈ range K, (B i).card := card_biUnion_le
  have hs : A.card ≤ S.card + D.card := by
    calc
      _ ≤ (S ∪ D).card := card_le_card (by
        intro x hx
        by_cases h : x ∈ D
        · exact mem_union.mpr (.inr h)
        · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hx, h⟩)))
      _ ≤ _ := card_union_le _ _
  rw [← mul_sum]
  exact (Nat.mul_le_mul_left K hs).trans (by
    rw [mul_add]
    exact Nat.add_le_add pack (Nat.mul_le_mul_left K hd))
