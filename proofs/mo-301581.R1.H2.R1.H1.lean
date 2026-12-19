import OMAReductions.R_mo_301581_R1_H2_R1

-- Bit n records the existence of a sum equal to n. Each shift adds one summand.
private def addTerms (f : ℕ → ℕ) (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (bits <<< f k) ||| addTerms f bits k

private theorem extractTerm {f : ℕ → ℕ} {bits k n : ℕ}
    (h : (addTerms f bits k).testBit n = true) :
    ∃ i m : ℕ, bits.testBit m = true ∧ n = m + f i := by
  induction k with
  | zero => simp [addTerms] at h
  | succ k ih =>
    simp only [addTerms, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hle, hm⟩ | h
    · exact ⟨k, n - f k, hm, by omega⟩
    · exact ih h

private def squares (bits : ℕ) := addTerms (fun a ↦ a ^ 2) bits 90
private def central (bits : ℕ) := addTerms Nat.centralBinom bits 7
private def sums := central (central (squares (squares 1)))

-- The low 9999 bits after discarding positions 0 and 1 are all set.
private theorem coverage : (sums >>> 2) % 2 ^ 9999 = 2 ^ 9999 - 1 := by decide +kernel

theorem OMA.solution : OMA.R_mo_301581_R1_H2_R1.H1 := by
  intro n hn hlow _
  have hi : n - 2 < 9999 := by omega
  have hind : 2 + (n - 2) = n := by omega
  have h := congrArg (fun x : ℕ ↦ x.testBit (n - 2)) coverage
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    hi, decide_true, Bool.true_and, hind] at h
  obtain ⟨d, m, hm, hd⟩ := extractTerm h
  obtain ⟨c, k, hk, hc⟩ := extractTerm hm
  obtain ⟨b, j, hj, hb⟩ := extractTerm hk
  obtain ⟨a, z, hz, ha⟩ := extractTerm hj
  have hz' := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
  exact ⟨a, b, c, d, by omega⟩
