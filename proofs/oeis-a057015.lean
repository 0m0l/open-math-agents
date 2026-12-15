import OMAStatements.S_oeis_a057015

-- Shortens the residue proof already on upstream main.
-- The prime k² + 1 forces even k. The two prime tests modulo five exclude
-- the nonzero square residues 1 and 4.
theorem OMA.solution : type_of% @OMA.S_oeis_a057015.main := by
  rintro k ⟨h₁, -, -, h₉⟩ hk
  have dvd := @Nat.Prime.eq_one_or_self_of_dvd
  have := dvd h₁ 2
  have := dvd h₁ 5
  have := dvd h₉ 5
  have := Nat.pow_mod k 2 10
  have : 9 ≤ k ^ 2 := by nlinarith
  have := Nat.mod_lt k (by decide : 0 < 10)
  interval_cases h : k % 10 <;> omega
