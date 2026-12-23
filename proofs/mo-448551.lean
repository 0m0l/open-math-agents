import OMAStatements.S_mo_448551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448551.main := by
  refine ⟨?_, ?_⟩
  · have : Countable ((ℚ ⊕ₗ Unit) ⊕ₗ ℚ) := by
      change Countable ((ℚ ⊕ Unit) ⊕ ℚ); infer_instance
    have : Nonempty ((ℚ ⊕ₗ Unit) ⊕ₗ ℚ) := ⟨toLex (Sum.inr 0)⟩
    exact Order.iso_of_countable_dense _ _
  · have : Nonempty (Set.Iio (0:ℚ)) := ⟨⟨-1, by norm_num⟩⟩
    obtain ⟨g⟩ : Nonempty (ℚ ≃o Set.Iio (0:ℚ)) := Order.iso_of_countable_dense _ _
    let F : WithTop (WithBot ℚ) → WithBot ℚ := fun x =>
      match x with
      | none => ((0:ℚ) : WithBot ℚ)
      | some none => ⊥
      | some (some q) => (((g q : Set.Iio (0:ℚ)) : ℚ) : WithBot ℚ)
    have hmono : StrictMono F := by
      intro x y hxy
      match x, y with
      | none, y => exact absurd hxy (not_lt_of_ge le_top)
      | some none, none => exact WithBot.bot_lt_coe 0
      | some none, some none => exact absurd hxy (lt_irrefl _)
      | some none, some (some q) => exact WithBot.bot_lt_coe _
      | some (some q), none =>
          exact WithBot.coe_lt_coe.mpr (g q).2
      | some (some q), some none =>
          exact absurd (WithTop.coe_lt_coe.mp hxy) (not_lt_of_ge bot_le)
      | some (some q), some (some r) =>
          have : q < r := WithBot.coe_lt_coe.mp (WithTop.coe_lt_coe.mp hxy)
          exact WithBot.coe_lt_coe.mpr (g.strictMono this)
    refine ⟨OrderEmbedding.ofStrictMono F hmono, ?_⟩
    intro a b hba hb
    obtain ⟨x, rfl⟩ := hb
    induction b using WithBot.recBotCoe with
    | bot => exact ⟨some none, rfl⟩
    | coe r =>
      have hr : r ≤ 0 := by
        match x with
        | none => exact WithBot.coe_le_coe.mp hba
        | some none => exact absurd hba (by simp [OrderEmbedding.ofStrictMono, F])
        | some (some q) =>
            exact (WithBot.coe_le_coe.mp hba).trans (le_of_lt (g q).2)
      rcases hr.lt_or_eq with h | h
      · exact ⟨some (some (g.symm ⟨r, h⟩)), by simp [OrderEmbedding.ofStrictMono, F]⟩
      · exact ⟨none, by simp [OrderEmbedding.ofStrictMono, F, h]⟩
