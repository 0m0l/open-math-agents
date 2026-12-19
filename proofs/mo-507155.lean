import OMAStatements.S_mo_507155

/- Crux:
   ∀ r : ℝ, -1 ≤ r → (¬ ∃ k : ℤ, r = (k : ℝ)) →
     ∃ (k : ℤ) (b : ℝ), -1 ≤ k ∧
       r ∈ Set.Ioc (k : ℝ) (k + 1) ∧
       b ∈ Set.Ioc (k : ℝ) (k + 1) ∧ r < b.
-/

open OMA.S_mo_507155

private theorem exists_later_in_same_interval (r : ℝ) (hr : -1 ≤ r)
    (hnonint : ¬ ∃ k : ℤ, r = (k : ℝ)) :
    ∃ (k : ℤ) (b : ℝ), -1 ≤ k ∧
      r ∈ Set.Ioc (k : ℝ) (k + 1) ∧
      b ∈ Set.Ioc (k : ℝ) (k + 1) ∧ r < b := by
  have hfloor : (⌊r⌋ : ℝ) < r :=
    lt_of_le_of_ne (Int.floor_le r) (fun h => hnonint ⟨⌊r⌋, h.symm⟩)
  have hupper : r < (⌊r⌋ : ℝ) + 1 := Int.lt_floor_add_one r
  refine ⟨⌊r⌋, (⌊r⌋ : ℝ) + 1, Int.le_floor.mpr ?_,
    ⟨hfloor, hupper.le⟩, ⟨lt_trans hfloor hupper, le_rfl⟩, hupper⟩
  simpa only [Int.cast_neg, Int.cast_one] using hr

theorem OMA.solution : type_of% @OMA.S_mo_507155.main := by
  intro K _ _ _ _ L _ _ F _ _ _ _ _ hHA r hr hJump
  by_contra hnonint
  obtain ⟨k, b, hk, hri, hbi, hrb⟩ := exists_later_in_same_interval r hr hnonint
  obtain ⟨σ, hσ, hσmax⟩ := hJump
  apply hσmax b hrb
  intro n
  rw [← hHA (F n) k r b hk hri hbi]
  exact hσ n
