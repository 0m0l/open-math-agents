import OMAStatements.S_oeis_a235987

namespace OMA.R_oeis_a235987_R1

def H1 : Prop :=
  ∀ n : ℕ, 38 ≤ n →
    ∃ j : ℕ, j + 1 < n ∧
      OMA.S_oeis_a235987.PrimRootTwo (Nat.nth Nat.Prime j + Nat.totient (n - (j + 1))) ∧
      (2 * (Nat.nth Nat.Prime j + Nat.totient (n - (j + 1))) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 12 ≤ n →
    ∃ k : ℕ, 1 ≤ k ∧ k + 3 ≤ n ∧
      OMA.S_oeis_a235987.PrimRootTwo (Nat.totient k + Nat.totient (n - k) / 2 - 1)

section Helpers

private theorem prime_succ_eq (j : ℕ) :
    OMA.S_oeis_a235987.prime (j + 1) = Nat.nth Nat.Prime j := by
  simp [OMA.S_oeis_a235987.prime]

private theorem totient_even_of_ge_three {m : ℕ} (hm : 3 ≤ m) :
    Even (Nat.totient m) :=
  Nat.totient_even (by omega : 2 < m)

private theorem primRootTwo_three : OMA.S_oeis_a235987.PrimRootTwo 3 := by
  refine ⟨by decide, ?_⟩
  rw [orderOf_eq_iff (by norm_num : 0 < 3 - 1)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  have hm1 : m = 1 := by omega
  subst hm1
  decide

private theorem primRootTwo_five : OMA.S_oeis_a235987.PrimRootTwo 5 := by
  refine ⟨by decide, ?_⟩
  rw [orderOf_eq_iff (by norm_num : 0 < 5 - 1)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

private theorem case_ii_8 :
    ∃ k : ℕ, 0 < k ∧ k < 8 ∧ Even (Nat.totient (8 - k)) ∧
      OMA.S_oeis_a235987.PrimRootTwo (Nat.totient k + Nat.totient (8 - k) / 2 - 1) := by
  refine ⟨3, by omega, by omega, totient_even_of_ge_three (by omega), ?_⟩
  have heq : Nat.totient 3 + Nat.totient (8 - 3) / 2 - 1 = 3 := by decide
  rw [heq]
  exact primRootTwo_three

private theorem case_ii_9 :
    ∃ k : ℕ, 0 < k ∧ k < 9 ∧ Even (Nat.totient (9 - k)) ∧
      OMA.S_oeis_a235987.PrimRootTwo (Nat.totient k + Nat.totient (9 - k) / 2 - 1) := by
  refine ⟨4, by omega, by omega, totient_even_of_ge_three (by omega), ?_⟩
  have heq : Nat.totient 4 + Nat.totient (9 - 4) / 2 - 1 = 3 := by decide
  rw [heq]
  exact primRootTwo_three

private theorem case_ii_10 :
    ∃ k : ℕ, 0 < k ∧ k < 10 ∧ Even (Nat.totient (10 - k)) ∧
      OMA.S_oeis_a235987.PrimRootTwo (Nat.totient k + Nat.totient (10 - k) / 2 - 1) := by
  refine ⟨5, by omega, by omega, totient_even_of_ge_three (by omega), ?_⟩
  have heq : Nat.totient 5 + Nat.totient (10 - 5) / 2 - 1 = 5 := by decide
  rw [heq]
  exact primRootTwo_five

private theorem case_ii_11 :
    ∃ k : ℕ, 0 < k ∧ k < 11 ∧ Even (Nat.totient (11 - k)) ∧
      OMA.S_oeis_a235987.PrimRootTwo (Nat.totient k + Nat.totient (11 - k) / 2 - 1) := by
  refine ⟨6, by omega, by omega, totient_even_of_ge_three (by omega), ?_⟩
  have heq : Nat.totient 6 + Nat.totient (11 - 6) / 2 - 1 = 3 := by decide
  rw [heq]
  exact primRootTwo_three

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235987.main := by
  intro h1 h2
  constructor
  · intro n hn
    rcases h1 n (by omega) with ⟨j, hj, hpr, hsg⟩
    exact ⟨j + 1, by omega, hj, by rwa [prime_succ_eq], by rwa [prime_succ_eq]⟩
  · intro n hn
    by_cases h8 : n = 8
    · subst h8; exact case_ii_8
    by_cases h9 : n = 9
    · subst h9; exact case_ii_9
    by_cases h10 : n = 10
    · subst h10; exact case_ii_10
    by_cases h11 : n = 11
    · subst h11; exact case_ii_11
    rcases h2 n (by omega) with ⟨k, hk1, hkn, hpr⟩
    exact ⟨k, by omega, by omega, totient_even_of_ge_three (by omega), hpr⟩

end OMA.R_oeis_a235987_R1
