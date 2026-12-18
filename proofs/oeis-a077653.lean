import OMAStatements.S_oeis_a077653

open OMA.S_oeis_a077653 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a077653.main) := by
  let u := seq 2 2 4
  have nt (n : ℕ) (hn : 0 < n) : u (n + 3) = |u (n + 2) - u (n + 1) - u n| := by cases n with | zero => omega | succ n => rfl
  let frame (i j : ℕ) := ∃ n : ℕ, 0 < n ∧ u n = 2 * (i : ℤ) ∧ u (n + 1) = 2 * (j : ℤ) ∧ u (n + 2) = 2 * ((i : ℤ) + 1)
  have tr (i j : ℕ) (h : frame i (j + 1)) : frame (i + 1) j := by
    obtain ⟨n, hn, h0, h1, h2⟩ := h; push_cast at h1
    have h3 := nt n hn; rw [h0, h1, h2, show 2 * ((i : ℤ) + 1) - 2 * ((j : ℤ) + 1) - 2 * i = -(2 * j) by omega,
      abs_neg, abs_of_nonneg (by positivity)] at h3
    have h4 := nt (n + 1) (by omega); change u (n + 4) = |u (n + 3) - u (n + 2) - u (n + 1)| at h4
    rw [h1, h2, h3, show 2 * (j : ℤ) - 2 * ((i : ℤ) + 1) - 2 * (j + 1) = -(2 * (i + 2)) by omega,
      abs_neg, abs_of_nonneg (by positivity)] at h4
    exact ⟨n + 2, by omega, by push_cast; exact h2, h3, by change u (n + 4) = _; push_cast; omega⟩
  have dr (i j : ℕ) (h : frame i j) : frame (i + j) 0 := by
    induction j generalizing i with
    | zero => simpa using h
    | succ j ih => simpa only [Nat.add_assoc, Nat.add_comm 1 j] using ih (i + 1) (tr i j h)
  have rst (i : ℕ) (h : frame i 0) : frame 0 (i + 1) := by
    obtain ⟨n, hn, h0, h1, h2⟩ := h; have h3 := nt n hn; rw [h0, h1, h2] at h3
    simp only [Nat.cast_zero] at h3; rw [show 2 * ((i : ℤ) + 1) - 2 * (0 : ℤ) - 2 * i = 2 by omega] at h3
    exact ⟨n + 1, by omega, by simpa using h1, by push_cast; exact h2, h3⟩
  have blk (k : ℕ) : frame 0 (3 + k) := by
    induction k with
    | zero => exact ⟨4, by decide, by decide, by decide, by decide⟩
    | succ k ih => simpa [Nat.add_assoc] using rst _ (dr _ _ ih)
  have unb (B : ℤ) : ∃ n : ℕ, 1 ≤ n ∧ B < u n := by
    obtain ⟨n, hn, _, h, _⟩ := blk B.natAbs
    refine ⟨n + 1, by omega, ?_⟩; rw [h]; push_cast; have := le_abs_self B; have := abs_nonneg B; omega
  have evT (n : ℕ) : 2 ∣ u n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 | 1 | 2 | 3 => decide
      | k + 4 =>
        change 2 ∣ |u (k + 3) - u (k + 2) - u (k + 1)|
        exact (dvd_abs _ _).2 (dvd_sub (dvd_sub (ih (k + 3) (by omega)) (ih (k + 2) (by omega))) (ih (k + 1) (by omega)))
  have evM (n : ℕ) : (2 : ℤ) ∣ maxUpTo 2 2 4 n := by
    induction n with
    | zero => exact dvd_zero _
    | succ n ih =>
      change 2 ∣ max (maxUpTo 2 2 4 n) (u (n + 1))
      rcases le_total (maxUpTo 2 2 4 n) (u (n + 1)) with h | h
      · simpa [max_eq_right h] using evT (n + 1)
      · simpa [max_eq_left h] using ih
  intro hall
  obtain ⟨N, C, h⟩ := hall 2 2 4 unb
  let t : ℕ := 2 * (N + C.natAbs + 1) + 1
  have := le_abs_self C; have := abs_nonneg C
  have ht : (N : ℤ) + C < (t : ℤ) := by dsimp [t]; push_cast; omega
  have hs : (t : ℤ) ≤ (t : ℤ) ^ 2 := Int.le_self_sq _
  let n := ((t : ℤ) ^ 2 - C).toNat
  have hn : (n : ℤ) = (t : ℤ) ^ 2 - C := Int.toNat_of_nonneg (by omega)
  have he := h n (by omega)
  have hr : (n : ℝ) + (C : ℝ) = (t : ℝ) ^ 2 := by exact_mod_cast (show (n : ℤ) + C = (t : ℤ) ^ 2 by omega)
  rw [hr, Real.sqrt_sq (by positivity), Int.floor_natCast] at he; norm_num at he
  have hd := evM n; rw [he] at hd; dsimp [t] at hd; push_cast at hd; omega
