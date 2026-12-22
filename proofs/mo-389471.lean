import OMAStatements.S_mo_389471

open Nat Finset

private lemma bernoulli_step (n : ℕ) (hn : 1 ≤ n) :
    2 * (n + 1) ^ (n + 1) < (n + 2) ^ (n + 1) := by
  have h1 : (n + 2) ^ (n + 1) = ∑ k ∈ range (n + 2),
      choose (n + 1) k * (n + 1) ^ k * 1 ^ (n + 1 - k) := by
    rw [show n + 2 = (n + 1) + 1 by omega, add_pow]
    congr 1; ext k; simp only [cast_id]; ring
  have h2 : ∑ k ∈ range (n + 2),
      choose (n + 1) k * (n + 1) ^ k * 1 ^ (n + 1 - k) =
      ∑ k ∈ range (n + 2), choose (n + 1) k * (n + 1) ^ k := by
    simp
  rw [h1, h2]
  have hsub : ({0, n, n + 1} : Finset ℕ) ⊆ range (n + 2) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp <;> omega
  have hle := sum_le_sum_of_subset (f := fun k => choose (n + 1) k * (n + 1) ^ k) hsub
  have h0n : (0 : ℕ) ≠ n := by omega
  have h0n1 : (0 : ℕ) ≠ n + 1 := by omega
  have hnn1 : n ≠ n + 1 := by omega
  have hsum : ∑ k ∈ ({0, n, n + 1} : Finset ℕ), choose (n + 1) k * (n + 1) ^ k =
      1 + (n + 1) * (n + 1) ^ n + (n + 1) ^ (n + 1) := by
    rw [sum_insert, sum_insert, sum_singleton]
    · simp only [choose_zero_right, pow_zero, mul_one, choose_self, one_mul]
      have hcn : choose (n + 1) n = n + 1 := choose_succ_self_right n
      rw [hcn]
      ring
    · simp
    · simp [h0n]
  rw [hsum] at hle
  have hpow : (n + 1) * (n + 1) ^ n = (n + 1) ^ (n + 1) := by
    rw [pow_succ']
  omega

private lemma fact_mul_two_pow_le (n : ℕ) (hn : 1 ≤ n) :
    factorial n * 2 ^ n ≤ (n + 1) ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have hm1 : 1 ≤ m := by omega
      have ihm := ih hm1
      have hstep := bernoulli_step m hm1
      calc factorial (m + 1) * 2 ^ (m + 1)
          = 2 * (m + 1) * (factorial m * 2 ^ m) := by
            rw [factorial_succ, pow_succ]; ring
        _ ≤ 2 * (m + 1) * (m + 1) ^ m := mul_le_mul_left _ ihm
        _ = 2 * (m + 1) ^ (m + 1) := by rw [pow_succ']; ring
        _ ≤ (m + 2) ^ (m + 1) := le_of_lt hstep

private lemma fact_mul_two_pow_lt (n : ℕ) (hn : 2 ≤ n) :
    factorial n * 2 ^ n < (n + 1) ^ n := by
  cases n with
  | zero => omega
  | succ m =>
    have hm1 : 1 ≤ m := by omega
    have ihm := fact_mul_two_pow_le m hm1
    have hstep := bernoulli_step m hm1
    calc factorial (m + 1) * 2 ^ (m + 1)
        = 2 * (m + 1) * (factorial m * 2 ^ m) := by
          rw [factorial_succ, pow_succ]; ring
      _ ≤ 2 * (m + 1) * (m + 1) ^ m := mul_le_mul_left _ ihm
      _ = 2 * (m + 1) ^ (m + 1) := by rw [pow_succ']; ring
      _ < (m + 2) ^ (m + 1) := hstep

theorem OMA.solution : type_of% @OMA.S_mo_389471.main := by
  intro n hn g hg
  have hprod_pos : (0 : ℤ) < ∏ i : Fin n, ((g i : ℤ) - 1) := by
    apply prod_pos
    intro i _
    have := hg i
    omega
  have hLHS : (factorial n : ℤ) * ∏ i : Fin n, (2 * (g i : ℤ) - 2) =
      ((factorial n * 2 ^ n : ℕ) : ℤ) * ∏ i : Fin n, ((g i : ℤ) - 1) := by
    have h1 : ∏ i : Fin n, (2 * (g i : ℤ) - 2) =
        (2 : ℤ) ^ n * ∏ i : Fin n, ((g i : ℤ) - 1) := by
      have : ∀ i : Fin n, 2 * (g i : ℤ) - 2 = 2 * ((g i : ℤ) - 1) := fun i => by ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1]
    push_cast
    ring
  have hRHS : (-(n : ℤ) - 1) ^ n * ∏ i : Fin n, (1 - (g i : ℤ)) =
      (((n + 1) ^ n : ℕ) : ℤ) * ∏ i : Fin n, ((g i : ℤ) - 1) := by
    have h1 : ∏ i : Fin n, (1 - (g i : ℤ)) =
        (-1 : ℤ) ^ n * ∏ i : Fin n, ((g i : ℤ) - 1) := by
      have : ∀ i : Fin n, 1 - (g i : ℤ) = (-1 : ℤ) * ((g i : ℤ) - 1) := fun i => by ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, ← mul_assoc, ← mul_pow]
    have h2 : (-(n : ℤ) - 1) * (-1 : ℤ) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h2]
    push_cast
    rfl
  rw [hLHS, hRHS]
  constructor
  · have hle : ((factorial n * 2 ^ n : ℕ) : ℤ) ≤ (((n + 1) ^ n : ℕ) : ℤ) := by
      exact_mod_cast fact_mul_two_pow_le n hn
    exact mul_le_mul_of_nonneg_right hle (le_of_lt hprod_pos)
  · intro hn2
    have hlt : ((factorial n * 2 ^ n : ℕ) : ℤ) < (((n + 1) ^ n : ℕ) : ℤ) := by
      exact_mod_cast fact_mul_two_pow_lt n hn2
    exact mul_lt_mul_of_pos_right hlt hprod_pos
