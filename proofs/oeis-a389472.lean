import OMAStatements.S_oeis_a389472

-- Argument of the merged proof by @jeanibarz (Lucas' theorem and strong induction), with the
-- p = 2 and p = 3 cases merged into one induction.
open OMA.S_oeis_a389472 in
theorem OMA.solution : type_of% @OMA.S_oeis_a389472.main := by
  have P (p N : ℕ) (hp : p = 2 ∨ p = 3) : 2 * p - 1 ≤ N → N % p = p - 1 → p ∣ a N := by
    have : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> norm_num⟩
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN hmod
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
      rw [a]
      refine Finset.dvd_sum fun k _ => ?_
      have := k.isLt
      split_ifs
      · by_cases h : (k : ℕ) % p = p - 1
        · by_cases h1 : 2 * p - 1 ≤ (k : ℕ)
          · exact (ih k (by omega) h1 h).mul_right _
          · simp [Nat.choose_eq_zero_of_lt (by rcases hp with rfl | rfl <;> omega : (k : ℕ) < n + 5 - 2 * (k : ℕ))]
        · exact ((Nat.modEq_zero_iff_dvd).mp (by
            simpa [Nat.choose_eq_zero_of_lt (by rcases hp with rfl | rfl <;> omega :
              (k : ℕ) % p < (n + 5 - 2 * (k : ℕ)) % p)] using
              Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := k)
                (k := n + 5 - 2 * (k : ℕ)))).mul_left _
      · exact dvd_zero p
  exact ⟨fun n hn => P 2 _ (.inl rfl) (by omega) (by omega),
    fun n hn => P 3 _ (.inr rfl) (by omega) (by omega)⟩
