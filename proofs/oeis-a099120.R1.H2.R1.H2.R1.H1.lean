import OMAReductions.R_oeis_a099120_R1_H2_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a099120

private theorem threshold (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    kempner k ≤ m ↔ k ∣ m.factorial := by
  let S := {v : ℕ | 1 ≤ v ∧ k ∣ v.factorial}
  have hs : S.Nonempty := ⟨k,hk,Nat.dvd_factorial hk le_rfl⟩
  change sInf S ≤ m ↔ _
  exact ⟨fun h => dvd_trans (Nat.sInf_mem hs).2 (Nat.factorial_dvd_factorial h),
    fun hd => Nat.sInf_le (show m ∈ S from ⟨hm,hd⟩)⟩

private def witnesses : List ℕ :=
  [ 1, 2, 3, 4, 3, 3, 4, 4, 5, 5, 4, 4, 7, 5, 5, 6, 6, 6,
    5, 5, 7, 11, 4, 4, 10, 9, 7, 7, 5, 5, 8, 8, 11, 7, 6, 6,
    19, 13, 5, 5, 7, 7, 11, 6, 6, 23, 6, 6, 10, 10, 13, 13, 9, 9,
    7, 7, 19, 29, 5, 5, 31, 7, 7, 8, 11, 11, 17, 17, 7, 7, 6, 6,
    37, 10, 10, 11, 11, 13, 6, 6, 9, 41, 7, 7, 17, 29, 11, 11, 6, 6,
    13, 23, 31, 19, 8, 8, 14, 11, 10, 10, 17, 17, 13, 7, 7, 53, 9, 9,
    11, 11, 7, 7, 19, 19, 23, 13, 13, 17, 5, 5, 22, 41, 31, 15, 7, 7,
    8, 8, 13, 13, 11, 11, 19, 9, 9, 17, 23, 23, 7, 7, 47, 13, 6, 6,
    29, 14, 14, 37, 10, 10, 19, 17, 11, 11, 13, 13, 79, 53, 8, 8, 9, 9,
    41, 11, 11, 83, 7, 7, 17, 17, 19, 43, 29, 10, 10, 11, 59, 89, 6, 6,
    13, 13, 23, 23, 31, 17, 17, 9, 9, 19, 8, 8, 97, 13, 13, 14, 11, 11,
    10, 10, 67, 29, 17, 17, 41, 23, 13, 13, 7, 7, 53, 53, 71, 43, 9, 9,
    31, 73, 11, 11, 17, 37, 8, 8, 10, 113, 19, 19, 23, 11, 11, 29, 13, 13,
    47, 59, 17, 17, 6, 6, 22, 12, 12, 14, 14, 19, 19, 31, 15, 15, 7, 7,
    23, 17, 10, 10, 43, 37, 13, 13, 29, 131, 11, 11, 19, 19, 67, 67, 9, 9,
    17, 13, 13, 11, 11, 23, 139, 31, 7, 7, 47, 47, 71, 19, 13, 13, 8, 8,
    29, 29, 73, 73, 14, 14, 37, 11, 11, 23, 10, 10 ]

private def valid (i : ℕ) : Bool :=
  let m := witnesses.getD i 0
  decide (1 ≤ m ∧ ¬ ((i+1) ∣ m.factorial ↔ (i+2) ∣ m.factorial))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 300).all valid = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a099120_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi _ _ _ _ he
  obtain ⟨i,hi',rfl⟩ : ∃ i : ℕ, i < 300 ∧ k = i+1 :=
    ⟨k-1,by omega,by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi')
  simp only [valid,decide_eq_true_eq] at h
  apply h.2
  rw [← threshold (i+1) _ lo h.1, ← threshold (i+2) _ (by omega) h.1, he]
