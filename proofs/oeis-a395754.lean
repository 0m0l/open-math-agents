import OMAStatements.S_oeis_a395754

-- Initial Lean formalization: @Genbox (PR #15819).
open OMA.S_oeis_a395754 UniqueFactorizationMonoid in
theorem OMA.solution : type_of% @OMA.S_oeis_a395754.main := by
  intro n _ oddTerm
  apply Finset.card_filter_eq_zero_iff.2
  rintro k _ ⟨hk, leftDiv, rightDiv⟩
  have evenDiv (x : ℕ) (hx : x ≠ 0) (h : 2 ∣ x) : 2 ∣ radical x :=
    (dvd_radical_iff_of_irreducible Nat.prime_two hx).2 h
  -- One of the consecutive integers is even, forcing the squarefree term to be even.
  grind [dvd_trans, Odd.not_two_dvd_nat]
