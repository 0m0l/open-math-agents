import OMAReductions.R_oeis_a327859_R1

/-! The derivative in the finite interval is below 2310, so its
mixed-radix expansion uses only the first five primes. -/
namespace A327859Finite
open OMA.S_oeis_a327859

private def mixed (n : ℕ) : ℕ :=
  2 ^ (n % 2) * (3 ^ (n/2 % 3) * (5 ^ (n/6 % 5) *
    (7 ^ (n/30 % 7) * (11 ^ (n/210 % 11)))))

private theorem atZero (f k : ℕ) : expAux f k 0 = 1 := by
  cases f <;> simp [expAux]

private theorem stepForm (f k n : ℕ) :
    expAux (f+1) k n = (Nat.nth Nat.Prime k) ^ (n % Nat.nth Nat.Prime k) *
    expAux f (k+1) (n / Nat.nth Nat.Prime k) := by
  by_cases hn : n = 0
  · subst n
    simp [atZero]
  · simp [expAux, hn]

private theorem same (n : ℕ) (hn : n < 2310) : primExp n = mixed n := by
  by_cases h : n < 5
  · interval_cases n <;> norm_num [primExp, mixed, expAux, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
      Nat.nth_prime_four_eq_eleven]
  · obtain ⟨f, hf⟩ : ∃ f : ℕ, n = f+5 := ⟨n-5, by omega⟩
    unfold primExp
    conv_lhs => arg 1; rw [hf]
    simp only [stepForm, Nat.reduceAdd, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
      Nat.nth_prime_four_eq_eleven, Nat.div_div_eq_div_mul, Nat.reduceMul]
    rw [show n / 2310 = 0 by omega, atZero, Nat.mul_one]
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem table : ∀ i : Fin 448, 0 < i.val →
    arithDeriv i.val < 2310 ∧ (Squarefree i.val ∨ ¬ mixed (arithDeriv i.val) ∣ i.val) := by
  decide +kernel

theorem solved : OMA.R_oeis_a327859_R1.H1 := by
  intro n hn hb hns
  obtain ⟨h,hs⟩ := table ⟨n, by omega⟩ hn
  unfold a
  rw [same _ h]
  exact hs.resolve_left hns

end A327859Finite

theorem OMA.solution : OMA.R_oeis_a327859_R1.H1 := A327859Finite.solved
