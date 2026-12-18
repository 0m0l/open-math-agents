import OMAStatements.S_oeis_a106505

/-!
A106505. With `s = r + d + 1`, `s^2 - r^2` expands to a polynomial whose parity (and residue mod 8,
once `r` is odd, which coprimality forces when `d + 1` is even) `omega` reads off. So the terms are
the odd numbers `≥ 5` and the multiples of 8 that are `≥ 16`: `2j + 1 = (j+1)^2 - j^2` and
`8i + 16 = (2i+5)^2 - (2i+3)^2`. Counting gives `count m = (m/2 - 2) + ((m+7)/8 - 2)`, and a term
`t ≥ 9` has `t + 8` as the term five places on.
-/

open OMA.S_oeis_a106505 in
theorem OMA.solution : type_of% @OMA.S_oeis_a106505.main := by
  classical
  have hchar : ∀ m : ℕ, IsTerm m ↔ ((m % 2 = 1 ∧ 5 ≤ m) ∨ (m % 8 = 0 ∧ 16 ≤ m)) := by
    refine fun m => ⟨?_, ?_⟩
    · rintro ⟨r, s, hrs, hs2, hcop, rfl⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hrs
      rcases Nat.even_or_odd' d with ⟨e, rfl | rfl⟩
      · ring_nf; omega
      rcases Nat.even_or_odd' r with ⟨g, rfl | rfl⟩
      · exact absurd hcop (Nat.not_coprime_of_dvd_of_dvd one_lt_two ⟨g, rfl⟩ ⟨g + e + 1, by ring⟩)
      rcases Nat.even_or_odd' e with ⟨f, rfl | rfl⟩ <;> ring_nf <;> omega
    · rintro (⟨_, _⟩ | ⟨_, _⟩)
      · exact ⟨m / 2, m / 2 + 1, by omega, by omega, Nat.coprime_self_add_right.2 (Nat.coprime_one_right _),
          by ring_nf; omega⟩
      · exact ⟨2 * (m / 8) - 1, 2 * (m / 8) - 1 + 2, by omega, by omega,
          Nat.coprime_self_add_right.2 (Nat.coprime_two_right.2 ⟨m / 8 - 1, by omega⟩), by ring_nf; omega⟩
  have hcount : ∀ m : ℕ, Nat.count IsTerm m = (m / 2 - 2) + ((m + 7) / 8 - 2) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.count_succ, ih]; split_ifs with h <;> rw [hchar] at h <;> omega
  have hinf : (Set.ofPred IsTerm).Infinite := Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => by
    have := hb ((hchar (2 * b + 5)).2 (by omega))
    omega
  intro n hn
  have hpt := (hchar _).1 (Nat.nth_mem_of_infinite hinf (n - 1))
  have hct := Nat.count_nth_of_infinite hinf (n - 1)
  show Nat.nth IsTerm (n + 5 - 1) = Nat.nth IsTerm (n - 1) + 8
  generalize Nat.nth IsTerm (n - 1) = t at hpt hct
  rw [hcount] at hct
  have hc8 : Nat.count IsTerm (t + 8) = n + 5 - 1 := by rw [hcount]; omega
  rw [← hc8, Nat.nth_count ((hchar _).2 (by omega))]
