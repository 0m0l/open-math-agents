import OMAStatements.S_mo_222135

open OMA.S_mo_222135

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222135.main) := by
  intro h
  apply (by decide : ¬ 10 ≤ 9)
  change 4 + (6 - 4) * 3 ≤ 9
  rw [← h 6 4 3 (by decide) (by decide) (by decide) (by decide)]
  let E : Finset (Fin 6 × Fin 4) := Finset.univ.filter fun (l, r) =>
    r.val = l.val % 3 ∨ (3 ≤ l.val ∧ r.val = 3)
  exact Nat.sInf_le ⟨E, by unfold KNbhd; decide +kernel, by decide⟩

