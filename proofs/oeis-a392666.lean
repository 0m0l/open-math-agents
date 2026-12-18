import OMAStatements.S_oeis_a392666

open OMA.S_oeis_a392666 in
theorem OMA.solution : type_of% @OMA.S_oeis_a392666.main := by
  have hrec : ∀ n k : ℕ, 1 < k → k < n + 1 →
      T (n + 1) k = (-5 * ((n : ℤ) + 1) + 5 * k + 1) * T n (k - 1) + (-5 * k + 5 + 1) * T n k := by
    intro n k _ _
    rw [T]
    split_ifs <;> first | rfl | omega
  have hp : ∀ m : ℕ, 10 * m ≤ 4 ^ m + 14 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have := Nat.lt_pow_self (by norm_num : 1 < 4) (n := m)
      rw [pow_succ]
      omega
  have hu : ∀ n : ℕ, 2 ≤ n → 10 * T n 2 = (-4 : ℤ) ^ n + 14 - 10 * n ∧
      10 * T n (n - 1) = (-4 : ℤ) ^ n + 14 - 10 * n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [T]
    | succ n hn ih =>
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hrec n 2 (by omega) (by omega), show (2 : ℕ) - 1 = 1 from rfl, show n + 1 - 1 = n by omega,
        hrec n n (by omega) (by omega), show T n 1 = 1 by simp [hm, T], show T n n = 1 by simp [hm, T]]
      push_cast
      exact ⟨by linear_combination (-4 : ℤ) * ih.1, by linear_combination (-4 : ℤ) * ih.2⟩
  have hc : ∀ n k : ℕ, 1 < k → k < n + 1 →
      -5 * ((n : ℤ) + 1) + 5 * k + 1 ≤ 0 ∧ -5 * (k : ℤ) + 5 + 1 ≤ 0 := by
    intros
    omega
  have key : ∀ n : ℕ, (Even n → ∀ k, 1 ≤ k → k ≤ n → 0 ≤ T n k) ∧
      (¬ Even n → ∀ k, 2 ≤ k → k + 1 ≤ n → T n k ≤ 0) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ k _ _ => by omega, fun h => (h ⟨0, rfl⟩).elim⟩
    | succ n ih =>
      refine ⟨fun he k h1 h2 => ?_, fun ho k h1 h2 => ?_⟩
      · have hq : (10 : ℤ) * (n + 1) ≤ 4 ^ (n + 1) + 14 := by exact_mod_cast hp (n + 1)
        rcases (show k = 1 ∨ k = n + 1 ∨ k = 2 ∨ k = n ∨ 3 ≤ k ∧ k + 1 ≤ n by omega) with
          rfl | rfl | hk | hk | hk
        · simp [T]
        · simp [T]
        all_goals try (rw [hk]; obtain ⟨h3, h4⟩ := hu (n + 1) (by omega); rw [he.neg_pow] at h3 h4; push_cast [Nat.add_sub_cancel] at h3 h4; linarith)
        rw [hrec n k (by omega) (by omega)]
        obtain ⟨c1, c2⟩ := hc n k (by omega) (by omega)
        nlinarith [ih.2 (Nat.even_add_one.mp he) (k - 1) (by omega) (by omega),
          ih.2 (Nat.even_add_one.mp he) k (by omega) (by omega)]
      · rw [hrec n k (by omega) (by omega)]
        obtain ⟨c1, c2⟩ := hc n k (by omega) (by omega)
        have hev : Even n := by simpa [Nat.even_add_one] using ho
        nlinarith [ih.1 hev (k - 1) (by omega) (by omega), ih.1 hev k (by omega) (by omega)]
  exact fun n k he => (key n).1 he k
