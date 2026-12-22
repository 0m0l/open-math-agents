import OMAStatements.S_oeis_a395896

-- Initial Lean proof: @romechenko (PR #17071).
open OMA.S_oeis_a395896 UniqueFactorizationMonoid Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a395896.main := by
  rintro _ ⟨j, rfl⟩
  have oddTerm : Odd (squarefreeTerm (j + j)) := prod_induction _ Odd (fun _ _ => .mul) odd_one (by
    simp [← two_mul]
    exact fun i _ => (Nat.prime_nth_prime _).odd_of_ne_two (by grind [Nat.add_two_le_nth_prime]))
  apply card_filter_eq_zero_iff.2
  rintro k hk ⟨leftDiv, rightDiv⟩
  grind [mem_Ico, dvd_radical_iff_of_irreducible Nat.prime_two, dvd_trans, Odd.not_two_dvd_nat]
