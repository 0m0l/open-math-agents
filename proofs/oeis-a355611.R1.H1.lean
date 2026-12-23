import OMAReductions.R_oeis_a355611_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a355611

private theorem next_pos (l : List ℕ) : 0 < next l := by
  let e := (concatBin l).length + l.sum + 1
  let x := l.getD 0 0
  let k := 2 ^ e + x
  have hp : e < 2 ^ e := Nat.lt_two_pow_self
  have hk : l.sum < k := by dsimp [k, e] at *; omega
  have hd : Int.natAbs ((k : ℤ) - (l.getD 0 0 : ℤ)) = 2 ^ e := by
    change ((↑((2:ℕ)^e + x) : ℤ) - (x : ℤ)).natAbs = _
    rw [Nat.cast_add, add_sub_cancel_right]
    rfl
  have hlen : (bin (2 ^ e)).length > (concatBin l).length := by
    have hn : 2 ^ e ≠ 0 := by positivity
    have h := Nat.length_digits 2 (2 ^ e) (by decide) hn
    simp only [bin, hn, ↓reduceIte, List.length_reverse]
    rw [h, Nat.log_pow (by decide : 1 < 2)]
    dsimp [e]
    omega
  have hmem : {m : ℕ | 0 < m ∧ m ∉ l ∧
      ¬ (bin (Int.natAbs ((m : ℤ) - (l.getD 0 0 : ℤ)))).IsInfix (concatBin l)}.Nonempty := by
    refine ⟨k, by omega, ?_, ?_⟩
    · intro h
      have := List.single_le_sum (fun z _ => Nat.zero_le z) _ h
      omega
    · rw [hd]
      intro h
      have := h.length_le
      omega
  exact (Nat.sInf_mem hmem).1

theorem OMA.solution : OMA.R_oeis_a355611_R1.H1 := by
  intro n hn
  change 1 ≤ n at hn
  change 1 ≤ a n
  cases n with
  | zero => omega
  | succ n =>
    change 1 ≤ next (terms n)
    exact next_pos _

