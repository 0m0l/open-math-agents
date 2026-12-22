import OMAStatements.S_mo_474394

-- Wanless square up to symbol renaming: symbol 2^(i+j)*(i/2+j/2)^2 mod 3 (2x2 blocks, zero
-- blocks where i/2+j/2 is divisible by 3); all three properties are checked by decide.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474394.main) := fun h =>
  (by decide +kernel : ¬_) (h 3 2 three_pos two_pos (fun i j => .ofNat _ (2 ^ (i + j : ℕ) * (i / 2 + j / 2) ^ 2)) (by decide) (by decide))
