import OMAStatements.S_oeis_a136809

-- DuYeon. Counterexample by Michael S. Branicky.
open OMA.S_oeis_a136809 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a136809.main) := by
  intro h
  let k : ℕ := 110010000010100001010000010011
  have bound (x i : ℕ) (hx : x < 10 ^ 60) (hd : ∀ j : Fin 60, digit x j ≤ 3) : digit x i ≤ 3 := by
    by_cases hi : i < 60
    · exact hd ⟨i, hi⟩
    · simp [digit, Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 60 ≤ i)))]
  refine (h k ?_).2.2 ⟨0, 2, 28, by decide +kernel⟩
  constructor <;> intro i <;> apply bound <;> decide +kernel
