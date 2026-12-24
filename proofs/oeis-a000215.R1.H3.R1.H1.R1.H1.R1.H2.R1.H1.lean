import OMAReductions.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R1_H2_R1

-- Check all odd parameters directly. The assumptions on the factors are unnecessary.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem bounds : ∀ i : Fin 149,
    let t := 3 + 2*i.val
    ¬ 16 * t ^ 2 + 1 ∣ 2 ^ (4 * t) - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro t ho hl hu _ _
  obtain ⟨i,hi⟩ := ho
  have h := bounds ⟨i-1, by omega⟩
  change ¬ 16 * (3 + 2*(i-1)) ^ 2 + 1 ∣ 2 ^ (4 * (3 + 2*(i-1))) - 1 at h
  rwa [show 3 + 2*(i-1) = t by omega] at h
