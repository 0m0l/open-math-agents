import OMAStatements.S_mo_507155

open OMA.S_mo_507155

theorem OMA.solution : type_of% @OMA.S_mo_507155.main := by
  intro K _ _ _ _ L _ _ F _ _ _ _ _ hHA u hu ⟨σ, hσu, hnot⟩
  by_contra hnotint
  push_neg at hnotint
  set k : ℤ := ⌊u⌋
  have hk_ge : (-1 : ℤ) ≤ k := Int.le_floor.mpr (by exact_mod_cast hu)
  have hku : (k : ℝ) < u := lt_of_le_of_ne (Int.floor_le u) (fun h => hnotint k h.symm)
  have huk1 : u < (k : ℝ) + 1 := Int.lt_floor_add_one u
  have hu_mem : u ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := ⟨hku, huk1.le⟩
  have hk1_mem : (k : ℝ) + 1 ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := ⟨by linarith, le_rfl⟩
  have hσk1 : σ ∈ towerUpperGroup F ((k : ℝ) + 1) := by
    intro n
    have heq := hHA (F n) k u ((k : ℝ) + 1) hk_ge hu_mem hk1_mem
    rw [← heq]
    exact hσu n
  exact hnot ((k : ℝ) + 1) huk1 hσk1
