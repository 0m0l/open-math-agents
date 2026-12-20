import OMAReductions.R_oeis_a357614_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a357614

private theorem next_pos (l : List ℕ) (j : ℕ) (hj : 1 < j) : 0 < next l j := by
  have hmem : {k : ℕ | 0 < k ∧ k ∉ l ∧ k ≠ j ∧ 1 < Nat.gcd k j}.Nonempty := by
    refine ⟨j * (l.sum + 2), by positivity, ?_, ?_, ?_⟩
    · intro hk
      have hl : j * (l.sum + 2) ≤ l.sum := List.single_le_sum (fun x _ => Nat.zero_le x) _ hk
      have hb : l.sum + 2 ≤ j * (l.sum + 2) := by
        simpa using (Nat.mul_le_mul_right (l.sum + 2) (show 1 ≤ j by omega))
      omega
    · have hb : j * 2 ≤ j * (l.sum + 2) := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [Nat.gcd_eq_right_iff_dvd.mpr (dvd_mul_right j (l.sum + 2))]
      exact hj
  exact (Nat.sInf_mem hmem).1

theorem OMA.solution : OMA.R_oeis_a357614_R1.H1 := by
  intro n hn
  change 1 ≤ n at hn
  change 0 < a n
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      simp only [a, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, terms,
        List.headD_cons]
      apply next_pos
      have hp := (Nat.prime_nth_prime n).two_le
      omega

