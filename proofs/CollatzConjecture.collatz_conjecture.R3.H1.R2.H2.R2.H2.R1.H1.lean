import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2_H2_R1

/-!
The reduction and first proof are due to Oceanswave in PR #176240.
Induct on the dyadic endpoint. Each doubling adds one shell, so the
error from the initial interval stays fixed throughout the induction.
-/

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2_H2_R1.H1 := by
  classical
  intro P shells d hd
  obtain ⟨K, shell⟩ := shells (4 * d) (by omega)
  have bound (j : ℕ) (hj : K ≤ j) : ∀ S : Finset ℕ,
      (∀ n ∈ S, n < 2 ^ j ∧ P n) → 4 * d * S.card ≤ 4 * d * 2 ^ K + 2 ^ j := by
    induction j, hj using Nat.le_induction with
    | base =>
      intro S hS
      have sub : S ⊆ Finset.range (2 ^ K) := fun n hn => Finset.mem_range.mpr (hS n hn).1
      have size : S.card ≤ 2 ^ K := by simpa using Finset.card_le_card sub
      exact (Nat.mul_le_mul_left (4 * d) size).trans (Nat.le_add_right _ _)
    | succ j hj ih =>
      intro S hS
      let low (n : ℕ) := n < 2 ^ j
      have lo := ih (S.filter low) fun n hn =>
        ⟨(Finset.mem_filter.mp hn).2, (hS n (Finset.mem_filter.mp hn).1).2⟩
      have hi := shell j hj (S.filter fun n => ¬ low n) fun n hn =>
        ⟨Nat.le_of_not_gt (Finset.mem_filter.mp hn).2, hS n (Finset.mem_filter.mp hn).1⟩
      rw [← S.card_filter_add_card_filter_not low, Nat.mul_add, pow_succ]
      omega
  refine ⟨(4 * d + 1) * 2 ^ K + 1, fun X hX S hS => ?_⟩
  rw [Nat.add_mul, one_mul] at hX
  have startPos : 0 < (2 : ℕ) ^ K := pow_pos (by decide) _
  have ksmall := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2 ^ K ≤ X by omega)
  have top := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have count := bound (Nat.log 2 X + 1) (by omega) S fun n hn =>
    ⟨(hS n hn).1.trans top, (hS n hn).2⟩
  have floorBound := Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
  rw [pow_succ, Nat.mul_assoc 4 d S.card] at count
  omega
