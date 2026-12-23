import FormalConjectures.WrittenOnTheWallII.Test

open SimpleGraph Walk

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.petersen_girth := by
  let W n a := {w : petersenGraph.Walk a a // w.length < n}
  obtain ⟨⟨a, p, h⟩, u⟩ : (∃ a, ∃ p : W 6 a, p.1.IsCycle) ∧
      ∀ a, ∀ p : W 5 a, ¬p.1.IsCycle := by
    simp_rw [W, isCycle_def, isTrail_def]
    constructor <;> decide +kernel
  obtain ⟨b, q, hq, e⟩ := exists_girth_eq_length.2 (· _ h)
  exact (Nat.lt_succ_iff.1 (h.girth_le_length.trans_lt p.2)).antisymm <|
    le_of_not_gt fun l => u b ⟨q, e ▸ l⟩ hq
