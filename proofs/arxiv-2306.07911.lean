import OMAStatements.S_arxiv_2306_07911

open Nat in
theorem OMA.key1 (n : ℕ) : n ! * Nat.centralBinom n = (2 * n - 1)‼ * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := Nat.succ_mul_centralBinom_succ n
    have h2 : (2 * (n + 1) - 1)‼ = (2 * n + 1) * (2 * n - 1)‼ := by
      have := Nat.doubleFactorial_add_one (2 * n)
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
      exact this
    rw [h2, Nat.factorial_succ, pow_succ]
    calc (n + 1) * n ! * (n + 1).centralBinom
        = n ! * ((n + 1) * (n + 1).centralBinom) := by ring
      _ = n ! * (2 * (2 * n + 1) * n.centralBinom) := by rw [h1]
      _ = 2 * (2 * n + 1) * (n ! * n.centralBinom) := by ring
      _ = _ := by rw [ih]; ring

open Nat in
theorem OMA.key2 (n : ℕ) : (n + 1) ! * catalan n = (2 * n - 1)‼ * 2 ^ n := by
  rw [← OMA.key1, Nat.factorial_succ]
  have := succ_mul_catalan_eq_centralBinom n
  calc (n + 1) * n ! * catalan n = n ! * ((n + 1) * catalan n) := by ring
    _ = _ := by rw [this]

open Nat in
theorem OMA.key3 (j m : ℕ) :
    (4 * j + 1)‼ * ∏ i ∈ Finset.range m, (4 * j + 3 + 2 * i) = (4 * j + 1 + 2 * m)‼ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih,
      show 4 * j + 1 + 2 * (m + 1) = (4 * j + 1 + 2 * m) + 2 by ring, Nat.doubleFactorial_add_two]
    ring

open Nat OMA.S_arxiv_2306_07911 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main := by
  intro k m hkm
  unfold attachmentCount
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp only [if_true]
    have := OMA.key2 n
    simp only [Nat.add_sub_cancel, mul_zero, zero_add, Nat.sub_zero, Nat.factorial_zero, catalan_zero, mul_one, Nat.zero_sub]
    rw [this, show 2 * (n + 1) - 3 = 2 * n - 1 by omega]
    simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [if_neg (by omega)]
    have hP := OMA.key2 (2 * j + 1)
    rw [show 2 * (2 * j + 1) - 1 = 4 * j + 1 by omega] at hP
    have e1 : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    have e2 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    have e3 : 4 * (j + 1) + 2 * m - 3 = 4 * j + 1 + 2 * m := by omega
    have e4 : 2 * (j + 1) + m - 1 = (2 * j + 1) + m := by omega
    have e5 : ∀ i, 4 * (j + 1) - 1 + 2 * i = 4 * j + 3 + 2 * i := fun i => by omega
    rw [e2, e3, e4, e1, hP]
    simp only [e5]
    have h3 := OMA.key3 j m
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    symm
    apply Nat.div_eq_of_eq_mul_left
    · have : 0 < (4 * j + 1)‼ := Nat.doubleFactorial_pos _
      positivity
    · rw [← h3, pow_add]
      ring
