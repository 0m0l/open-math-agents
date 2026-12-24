import OMAStatements.S_oeis_a075036

open OMA.S_oeis_a075036

private def c (n : ℕ) : ℕ :=
  if n = 0 then 0 else n.primeFactors.prod (n.factorization · + 1)

private theorem hc (n : ℕ) : c n = d n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  · simpa [c, hn, d] using (Nat.card_divisors hn).symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a075036.main) := by
  intro h
  have w : d 735 = 12 ∧ d (735 + 1) = 12 := by
    rw [← hc, ← hc]; decide +kernel
  have e : a 6 = 735 := by
    refine le_antisymm (Nat.sInf_le w) (not_lt.1 fun hlt => ?_)
    have m : d (a 6) = 12 ∧ d (a 6 + 1) = 12 := Nat.sInf_mem (⟨_, w⟩ : {k | d k = 12 ∧ d (k + 1) = 12}.Nonempty)
    have := List.all_eq_true.1 (by decide +kernel : (List.range 735).all fun k => !(c k == 12 && c (k + 1) == 12)) _ (List.mem_range.2 hlt)
    simp [hc, m] at this
  have o := (h 6 (by decide)).2
  rw [e] at o
  have h7 : 2 ≤ padicValNat 7 735 := (padicValNat_dvd_iff_le_of_ne_one (by decide) (by decide)).1 (by decide)
  exact absurd ((padicValNat_dvd_iff_le_of_ne_one (p := 3) (by decide) (by decide)).2 (h7.trans ((o (by decide)).1 7 (by decide)))) (by decide)
