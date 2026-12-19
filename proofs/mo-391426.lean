import OMAStatements.S_mo_391426
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_391426.main := by
  intro n k E
  refine ⟨?_, Finset.card_powersetCard k E, ?_⟩
  · intro S
    unfold OMA.S_mo_391426.enumerate
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨h1, h2, ?_, ?_⟩
      · exact Finset.card_image_iff.mp (h3.trans h2.symm)
      · exact Finset.card_image_iff.mp (h4.trans h2.symm)
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨h1, h2⟩, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn h3, h2]
      · rw [Finset.card_image_of_injOn h4, h2]
  · rw [Finset.card_powersetCard]
    have hE : E.card ≤ n * n := by
      have := Finset.card_le_univ E
      simpa [Fintype.card_prod, Fintype.card_fin] using this
    calc E.card.choose k ≤ E.card ^ k := Nat.choose_le_pow _ _
      _ ≤ (n * n) ^ k := Nat.pow_le_pow_left hE k
      _ = n ^ (2 * k) := by rw [pow_mul, sq]
