import OMAReductions.R_Erdos249_erdos_249_R1_H2_R1_H2_R1

namespace OMA.E249Growth

private lemma mul_succ_lt_two_pow : ∀ k : ℕ, 5 ≤ k → k * (k + 1) < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) * (k + 2) ≤ 2 * (k * (k + 1)) := by
      calc
        (k + 1) * (k + 2) = (k + 2) * (k + 1) := Nat.mul_comm _ _
        _ ≤ (2 * k) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (k * (k + 1)) := by ring
    calc
      (k + 1) * (k + 1 + 1) = (k + 1) * (k + 2) := rfl
      _ ≤ 2 * (k * (k + 1)) := hstep
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (k + 1) := by rw [pow_succ']

end OMA.E249Growth

theorem OMA.solution : OMA.R_Erdos249_erdos_249_R1_H2_R1_H2_R1.H1 := by
  intro q
  refine ⟨max 5 (4 * q), ?_⟩
  intro k hk
  have hk5 : 5 ≤ k := le_trans (le_max_left _ _) hk
  have hqk : 4 * q ≤ k := le_trans (le_max_right _ _) hk
  calc
    2 * (q * (k + k + 2)) = (4 * q) * (k + 1) := by ring
    _ ≤ k * (k + 1) := Nat.mul_le_mul_right _ hqk
    _ < 2 ^ k := OMA.E249Growth.mul_succ_lt_two_pow k hk5
