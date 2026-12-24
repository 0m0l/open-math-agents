import OMAReductions.R_oeis_a165722_R1_H1_R1

-- Credit: @damred
-- Summing the last d digits only needs d successive divisions by 10.
-- Keeping the running total avoids building a list during the finite check.
private def accumulate : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | d + 1, n, s => accumulate d (n / 10) (s + n % 10)

private theorem accumulate_spec (d n s : ℕ) (h : n < 10 ^ d) :
    accumulate d n s = s + (Nat.digits 10 n).sum := by
  induction d generalizing n s with
  | zero =>
    have : n = 0 := by omega
    simp [this, accumulate]
  | succ d ih =>
    have hdiv : n / 10 < 10 ^ d := Nat.div_lt_of_lt_mul (by
      rw [Nat.pow_succ, Nat.mul_comm] at h
      exact h)
    rw [accumulate, ih _ _ hdiv, Nat.add_assoc, OMA.R_oeis_a165722_R1.step n]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ i : Fin 598,
    let k := i.val + 603
    let d := 3 * k / 5
    accumulate d (16 ^ k % 10 ^ d) 0 ≤ 3 * k := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a165722_R1_H1_R1.H1 := by
  intro k lo hi
  obtain ⟨i, rfl⟩ : ∃ i : Fin 598, k = i.val + 603 :=
    ⟨⟨k - 603, by omega⟩, by simp only; omega⟩
  have bound := checked i
  dsimp only at bound
  rw [accumulate_spec _ _ _ (Nat.mod_lt _ (by positivity)), Nat.zero_add] at bound
  exact bound
