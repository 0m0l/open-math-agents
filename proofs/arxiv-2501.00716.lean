import OMAStatements.S_arxiv_2501_00716

namespace OMA.S_arxiv_2501_00716
open Polynomial

lemma hxi_succ' (n : ℕ) : hxi (n+1) = X^3 * derivative (hxi n) - X^2 * derivative (hxi n) := by
  show X ^ 2 * (X - 1) * derivative (hxi n) = _
  ring

lemma coeff_succ (n j : ℕ) : (hxi (n+1)).coeff (j+2) =
    (j:ℤ) * (hxi n).coeff j - ((j:ℤ)+1) * (hxi n).coeff (j+1) := by
  rw [hxi_succ', coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']
  rcases j with _ | j
  · simp [coeff_derivative]
  · rw [if_pos (by omega), if_pos (by omega)]
    rw [show j + 1 + 2 - 3 = j by omega, show j + 1 + 2 - 2 = j + 1 by omega,
      coeff_derivative, coeff_derivative]
    push_cast; ring

lemma coeff_succ0 (n : ℕ) : (hxi (n+1)).coeff 0 = 0 := by
  rw [hxi_succ', coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']; simp

lemma coeff_succ1 (n : ℕ) : (hxi (n+1)).coeff 1 = 0 := by
  rw [hxi_succ', coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']; simp

lemma hi (n : ℕ) : ∀ j, 2*n+1 < j → (hxi n).coeff j = 0 := by
  induction n with
  | zero =>
    intro j hj
    simp [hxi, coeff_X, coeff_one]; omega
  | succ n ih =>
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j-2, by omega⟩
    rw [coeff_succ, ih i (by omega), ih (i+1) (by omega)]; ring

lemma lead (n : ℕ) : (hxi n).coeff (2*n+1) = ((2 * n - 1).doubleFactorial : ℤ) := by
  induction n with
  | zero => simp [hxi, coeff_X, coeff_one]
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by ring, coeff_succ, ih, hi n (2*n+1+1) (by omega),
      show 2*(n+1)-1 = 2*n+1 by omega, Nat.doubleFactorial_add_one]
    rcases n with _ | n
    · simp
    · rw [show 2*(n+1)-1 = 2*n+1 by omega]; push_cast; ring

lemma hxi1 : hxi 1 = X^3 - X^2 := by
  show X ^ 2 * (X - 1) * derivative (X - 1 : ℤ[X]) = _
  simp; ring

lemma sub (n : ℕ) (hn : 1 ≤ n) : 3 * (hxi n).coeff (2*n) = -((2 * n + 1).doubleFactorial : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base => rw [hxi1]; simp [coeff_X_pow, Nat.doubleFactorial]
  | succ n hn ih =>
    rw [show 2*(n+1) = 2*n+2 by ring, coeff_succ, lead, show 2*n+2+1 = (2*n+1)+2 by ring,
      Nat.doubleFactorial_add_two]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
    rw [show 2*(m+1)-1 = 2*m+1 by omega] 
    rw [show 2*(m+1)+1 = (2*m+1)+2 by ring, Nat.doubleFactorial_add_two] at ih ⊢
    push_cast at *
    linear_combination (2*((m:ℤ)+1)) * ih

lemma low (n : ℕ) (hn : 1 ≤ n) : (hxi n).coeff (n + 1) = (-1) ^ n * (n.factorial : ℤ) ∧
    (∀ k ≤ n, (hxi n).coeff k = 0) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [hxi1]; refine ⟨by simp [coeff_X_pow], ?_⟩
    intro k hk; interval_cases k <;> simp [coeff_X_pow]
  | succ n hn ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [coeff_succ, h1, h2 n le_rfl, Nat.factorial_succ]; push_cast; ring
    · intro k hk
      rcases k with _ | _ | i
      · exact coeff_succ0 n
      · exact coeff_succ1 n
      · rw [coeff_succ, h2 i (by omega), h2 (i+1) (by omega)]; ring

end OMA.S_arxiv_2501_00716

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00716.main := by
  intro n hn
  open OMA.S_arxiv_2501_00716 Polynomial in
  refine ⟨?_, lead n, sub n hn, (low n hn).1, (low n hn).2, ?_⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      exact hi n j (by exact_mod_cast hj)
    · rw [lead]; exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  · intro h2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
    rw [show m + 1 + 2 = (m+1) + 2 by rfl, coeff_succ, (low m (by omega)).1,
      show m + 1 - 1 = m by omega, Nat.factorial_succ]
    push_cast; ring
