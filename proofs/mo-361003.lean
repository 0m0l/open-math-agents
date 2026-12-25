import OMAStatements.S_mo_361003

open OMA.S_mo_361003

theorem OMA.solution : type_of% @OMA.S_mo_361003.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro N μ₀ μ₁ μ₂ u₁ u₂ c a b m₁ m₂
    refine ⟨⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩,
      by abel, ?_, ?_⟩
    · have hz : (((2 * N : ℕ) : ZMod (2 * N))) = 0 := ZMod.natCast_self _
      push_cast
      push_cast at hz
      simp [hz]
    · intro h₁ h₂
      rw [h₁, h₂]
      abel
  · exact ⟨0, -1, 1, by decide⟩
  · intro A hA
    have hdet : (A - 1).det = 2 - A.trace := by
      simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.one_apply]
      rw [Matrix.det_fin_two] at hA
      linarith only [hA, show
        (A 0 0 - 1) * (A 1 1 - 1) - A 0 1 * A 1 0 =
          (A 0 0 * A 1 1 - A 0 1 * A 1 0) + 1 - (A 0 0 + A 1 1) by ring]
    refine ⟨?_, hdet, ?_, ?_⟩
    · intro u v
      simp only [symp2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      calc
        _ = A.det * symp2 u v := by rw [Matrix.det_fin_two, symp2]; ring
        _ = symp2 u v := by rw [hA, one_mul]
    · rw [hdet, sub_ne_zero]
      exact ne_comm
    · intro hn
      have ht : A.trace ≠ 2 := by
        intro ht
        exact hn (by rw [hdet, ht, sub_self])
      rcases lt_trichotomy (A.trace) (-2) with hl | he | hg
      · exact Or.inr (Or.inl hl)
      · exact Or.inr (Or.inr (Or.inl he))
      · rcases lt_or_gt_of_ne ht with hl | hg'
        · exact Or.inr (Or.inr (Or.inr (abs_lt.mpr ⟨hg, hl⟩)))
        · exact Or.inl hg'
