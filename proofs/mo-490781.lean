import OMAStatements.S_mo_490781

open OMA.S_mo_490781

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490781.main) := by
  intro h
  let v : Fin 5 → ℤ := ![3,3,-2,-2,-2]
  let x : Fin 5 → ℝ := fun i => v i
  have sign (s : Finset (Fin 5)) : 0 ≤ ∑ i ∈ s, x i ↔ 0 ≤ ∑ i ∈ s, v i := by
    simp [x, ← Int.cast_sum]
  have pos : 0 ≤ ∑ i, x i := (sign _).mpr (by unfold v; decide +kernel)
  have le : A 5 3 ≤ cnt 5 3 x := Nat.sInf_le ⟨x, pos, rfl⟩
  rw [h.2 5 3 (by decide) (by decide) (by decide) (by decide)] at le
  simp only [cnt, sign] at le
  unfold v at le
  revert le
  decide +kernel
