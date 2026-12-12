import OMAReductions.R_Erdos261_erdos_261_parts_iii_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos261_erdos_261_parts_iii_R1_H1_R1.H2 := by
  intro n w small
  let x := fun m : ℕ => ∑ i ∈ Finset.range m,
    (if w i then (1 : ℤ) else -1) * (↑i + 1) * 2^(m-1-i)
  have step (m : ℕ) : x (m+1) = 2 * x m +
      (if w m then (↑m + 1 : ℤ) else -(↑m + 1)) := by
    unfold x
    rw [Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [show m+1-1-i = (m-1-i)+1 by omega, pow_succ]
      ring
    · cases hw : w m <;> simp
  refine ⟨x, by simp [x], fun i _ => step i, ?_⟩
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact small
  | of_succ i _ ih =>
    rw [step] at ih
    have h := abs_lt.mp ih
    apply abs_lt.mpr
    split at h <;> omega
