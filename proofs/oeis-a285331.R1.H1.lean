import OMAReductions.R_oeis_a285331_R1

-- Credit: @Aranduil
section
open OMA.S_oeis_a285331 OMA.R_oeis_a285331_R1

private theorem left_factors (n : ℕ) :
    (n.bitIndices.map (Nat.nth Nat.Prime)).Perm (A019565 n).primeFactorsList :=
  Nat.primeFactorsList_unique rfl (by simp [Nat.prime_nth_prime])

private theorem left_squarefree (n : ℕ) : Squarefree (A019565 n) :=
  (Nat.squarefree_iff_nodup_primeFactorsList (List.prod_pos (by simp [(Nat.prime_nth_prime _).pos])).ne').mpr
    ((left_factors n).nodup_iff.mp (Nat.bitIndices_nodup.map (Nat.nth_injective Nat.infinite_setOfPred_prime)))

private theorem left_injective : Function.Injective A019565 := fun a b hab => Nat.eq_of_testBit_eq fun i => by
  have hperm := (left_factors a).trans ((hab ▸ left_factors b).symm)
  simpa [List.mem_map, (Nat.nth_injective Nat.infinite_setOfPred_prime).eq_iff]
    using hperm.mem_iff (a := Nat.nth Nat.Prime i)

private theorem left_large {n : ℕ} (hn : 1 < n) : 2 < A019565 n := by
  have : A019565 0 = 1 := by simp [A019565]
  have : A019565 1 = 2 := by simp [A019565, Nat.nth_prime_zero_eq_two]
  have := left_injective.ne (show n ≠ 0 by omega)
  have := left_injective.ne (show n ≠ 1 by omega)
  have := (left_squarefree n).ne_zero
  omega

private theorem left_ne_right {x n : ℕ} (hn : 1 < n) : A019565 x ≠ A065642 n := fun he => by
  obtain ⟨hlt, hpf, _⟩ := successor_spec hn
  have := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  rw [← hpf, Nat.prod_primeFactors_of_squarefree (he ▸ left_squarefree x)] at this
  omega

private theorem right_injective {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (he : A065642 a = A065642 b) : a = b := by
  obtain ⟨hia, hfa, hma⟩ := successor_spec ha
  obtain ⟨hib, hfb, hmb⟩ := successor_spec hb
  rw [he] at hfa hia
  have h := hfb.symm.trans hfa
  exact le_antisymm (not_lt.1 fun h' => (hmb a h' h.symm).not_gt hia) (not_lt.1 fun h' => (hma b h' h).not_gt (he ▸ hib))

private theorem tree_bounds (n : ℕ) : n < 2 ∧ A285332 n = n + 1 ∨ 2 ≤ n ∧ 2 < A285332 n := by
  refine Nat.strong_induction_on n fun n ih => ?_
  by_cases hn : n < 2
  · interval_cases n <;> simp [A285332]
  have := ih (n/2) (by omega)
  refine .inr ⟨by omega, ?_⟩
  rw [tree_rec (by omega)]
  split
  · exact left_large (by omega)
  · have := (successor_spec (show 1 < A285332 (n/2) by omega)).1
    omega

private theorem tree_inj : Function.Injective A285332 := by
  intro n
  refine Nat.strong_induction_on n fun n ih m he => ?_
  have := tree_bounds n
  have := tree_bounds m
  have := tree_bounds (n/2)
  have := tree_bounds (m/2)
  by_cases h : n < 2 ∨ m < 2
  · omega
  rw [tree_rec (n := n) (by omega), tree_rec (n := m) (by omega)] at he
  split_ifs at he
  · have := ih (n / 2) (by omega) (left_injective he)
    omega
  · exact (left_ne_right (by omega) he).elim
  · exact (left_ne_right (by omega) he.symm).elim
  · have := ih (n / 2) (by omega) (right_injective (by omega) (by omega) he)
    omega

theorem OMA.solution : OMA.R_oeis_a285331_R1.H1 :=
  ⟨fun k => by have := tree_bounds k; omega, tree_inj⟩

end
