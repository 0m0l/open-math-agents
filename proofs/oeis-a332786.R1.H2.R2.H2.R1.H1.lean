import OMAReductions.R_oeis_a332786_R1_H2_R2_H2_R1

open OMA.S_oeis_a332786

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem finite_check : ∀ i : Fin 299, let m := i.val+2
    ¬ m.Prime → ¬ 2 ∣ m → ¬ 3 ∣ m → ¬ ((m : ℤ)^2 ∣ a m) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a332786_R1_H2_R2_H2_R1.H1 := by
  intro m hl hu hc h2 h3 _ _
  have h := finite_check ⟨m-2,by omega⟩
  change ¬ (m-2+2).Prime → ¬ 2 ∣ m-2+2 → ¬ 3 ∣ m-2+2 →
    ¬ (((m-2+2 : ℕ) : ℤ)^2 ∣ a (m-2+2)) at h
  rw [Nat.sub_add_cancel (by omega : 2 ≤ m)] at h
  exact h hc h2 h3
