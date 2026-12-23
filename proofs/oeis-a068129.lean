import OMAStatements.S_oeis_a068129

/- Amarnath Murthy's conjecture, OEIS A068129. The first disproof (#34416)
uses digit sum one. The intermediate shortening is commit 7e6f4611d6.
It suffices to place the single prime power 5^j in one of two consecutive factors. -/

private lemma sparseDecimal (l : List ℕ) (h : l.sum ≤ 1) :
    ∃ j : ℕ, Nat.ofDigits 10 l = l.sum * 10 ^ j := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons d l ih =>
    simp only [List.sum_cons] at h ⊢
    obtain ⟨j, hj⟩ := ih (by omega)
    rw [Nat.ofDigits_cons, hj]
    by_cases hd : d = 0
    · exact ⟨j + 1, by simp [hd, pow_succ]; ring⟩
    · exact ⟨0, by simp [show l.sum = 0 by omega]⟩

private lemma triangularPower (m j : ℕ) (h : m * (m+1) = 2 * 10 ^ j) : j ≤ 1 := by
  by_contra! hj
  have gap : 2 * 2 ^ j + 1 < 5 ^ j := by
    clear h
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ, pow_succ 5]; omega
  rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow, ← mul_assoc] at h
  have hp : IsPrimePow (5 ^ j) :=
    (isPrimePow_nat_iff _).2 ⟨5, j, by decide, by omega, rfl⟩
  have hdiv : 5 ^ j ∣ m * (m+1) := h ▸ dvd_mul_left _ _
  have hm : 0 < m := by by_contra! hz; simp [show m = 0 by omega] at h
  have bound : 5 ^ j ≤ m+1 := by
    rcases ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)).isPrimePow_dvd_mul hp).1 hdiv with ha | hb
    · exact (Nat.le_of_dvd hm ha).trans (by omega)
    · exact Nat.le_of_dvd (by omega) hb
  have := Nat.mul_le_mul_left m bound
  have := Nat.le_of_mul_le_mul_right (h ▸ this) (by positivity : 0 < 5 ^ j)
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a068129.main) := by
  intro all
  apply all 1 le_rfl ⟨1, by decide⟩
  apply (Set.finite_le_nat 10).subset
  rintro k ⟨⟨m, hm⟩, hd⟩
  change (Nat.digits 10 k).sum = 1 at hd
  obtain ⟨j, hk⟩ := sparseDecimal (Nat.digits 10 k) hd.le
  rw [Nat.ofDigits_digits, hd, one_mul] at hk
  have he := Nat.even_iff.1 (Nat.even_mul_succ_self m)
  have hj := triangularPower m j (by omega)
  change k ≤ 10
  interval_cases j <;> norm_num at hk <;> omega
