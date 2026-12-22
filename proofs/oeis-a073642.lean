import OMAStatements.S_oeis_a073642

-- Velin Yanev's identity, OEIS A073642. Statement by @Sai-yr (#7388),
-- first proof by @sntntHb (#7894), previous shortening by @b-ionut-r (#31330).
-- Shorter proof by @science-prince. This proof uses the carry chain of a single increment.
theorem OMA.solution : type_of% @OMA.S_oeis_a073642.main := by
  have step (n : ℕ) :
      let v := padicValNat 2 (n + 1)
      (n + 1).bitIndices.length + v = n.bitIndices.length + 1 ∧
      2 * (n + 1).bitIndices.sum + v ^ 2 = 2 * n.bitIndices.sum + 3 * v := by
    induction n using Nat.strong_induction_on with | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 2 * m + 1 by omega)]
    · have := ih m (by omega)
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, padicValNat.mul two_ne_zero (by omega)]
      simp [List.sum_map_add, add_sq]
      omega
  intro n hn
  clear hn
  suffices 2 * n.bitIndices.sum + (∑ j ∈ Finset.range n, padicValNat 2 (j + 1) ^ 2) +
      3 * n.bitIndices.length = 3 * n by omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := step n
    omega
