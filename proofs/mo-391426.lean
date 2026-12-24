import OMAStatements.S_mo_391426
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_391426.main := by
  intro n k E
  refine ⟨?_, Finset.card_powersetCard k E, ?_⟩
  · intro S
    unfold OMA.S_mo_391426.enumerate
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨h1, h2, ?_, ?_⟩
      · exact Finset.card_image_iff.1 (h3.trans h2.symm)
      · exact Finset.card_image_iff.1 (h4.trans h2.symm)
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2⟩, (Finset.card_image_iff.2 h3).trans h2, (Finset.card_image_iff.2 h4).trans h2⟩
  · rw [Finset.card_powersetCard]
    have hE : E.card ≤ n ^ 2 := by
      have := Finset.card_le_univ E
      simpa [sq] using this
    calc E.card.choose k ≤ E.card ^ k := Nat.choose_le_pow _ _
      _ ≤ (n ^ 2) ^ k := Nat.pow_le_pow_left hE k
      _ = n ^ (2 * k) := by rw [pow_mul]
