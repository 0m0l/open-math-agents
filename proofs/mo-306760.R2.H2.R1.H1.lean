import OMAReductions.R_mo_306760_R2_H2_R1

open OMA.S_mo_306760

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem table : ∀ i : Fin 300,
    nonunitaryDivisorSum (i.val+1) = i.val+1 →
      i.val + 1 = 24 ∨ i.val + 1 = 112 := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_306760_R2_H2_R1.H1 := by
  intro n hl hu _ he
  have h := table ⟨n-1, by omega⟩
  change nonunitaryDivisorSum (n-1+1) = n-1+1 → n-1+1 = 24 ∨ n-1+1 = 112 at h
  rw [Nat.sub_add_cancel hl] at h
  rcases h he with rfl | rfl
  · exact ⟨6, by decide, by unfold Nat.Perfect; decide +kernel, ⟨3, rfl⟩⟩
  · exact ⟨28, by decide, by unfold Nat.Perfect; decide +kernel, ⟨14, rfl⟩⟩
