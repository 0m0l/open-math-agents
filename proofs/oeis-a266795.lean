import OMAStatements.S_oeis_a266795

open OMA.S_oeis_a266795 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266795.main := by
  -- Row pattern and counting argument of the merged proof by @ComblocMarket (PR #61408); the two row
  -- steps now share one window case split.
  have st : ∀ m : ℕ, ((∀ i, row 61 (2 * m + 1) i = decide (i ≤ -m - 2 ∨ i = -m ∨ -m + 4 ≤ i)) →
      ∀ i, row 61 (2 * m + 2) i = decide (i = -m - 1 ∨ i = -m ∨ i = -m + 1 ∨ i = -m + 2 ∨ i = -m + 4)) ∧
      ((∀ i, row 61 (2 * m + 2) i = decide (i = -m - 1 ∨ i = -m ∨ i = -m + 1 ∨ i = -m + 2 ∨ i = -m + 4)) →
      ∀ i, row 61 (2 * m + 3) i = decide (i ≤ -↑(m + 1) - 2 ∨ i = -↑(m + 1) ∨ -↑(m + 1) + 4 ≤ i)) := by
    refine fun m => ⟨fun h i => ?_, fun h i => ?_⟩ <;> show rule 61 _ _ _ = _ <;> simp only [h] <;> try push_cast
    all_goals rcases (by omega : i < -m - 4 ∨ (-m - 4 ≤ i ∧ i ≤ -m + 6) ∨ -m + 6 < i) with h|⟨h, h'⟩|h
    all_goals first
      | simp (disch := omega) only [decide_eq_true, decide_eq_false]; decide
      | obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j ≤ 10 ∧ i = j - m - 4 := ⟨(i + m + 4).toNat, by omega, by omega⟩
        interval_cases j <;> simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide
  have pat : ∀ m : ℕ, 2 ≤ m → (∀ i, row 61 (2 * m + 1) i = decide (i ≤ -m - 2 ∨ i = -m ∨ -m + 4 ≤ i)) ∧
      ∀ i, row 61 (2 * m + 2) i = decide (i = -m - 1 ∨ i = -m ∨ i = -m + 1 ∨ i = -m + 2 ∨ i = -m + 4) := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base =>
      refine ⟨fun i => ?_, (st 2).1 fun i => ?_⟩ <;>
      rcases (by omega : i < -7 ∨ (-7 ≤ i ∧ i ≤ 7) ∨ 7 < i) with h|⟨_, _⟩|h
      all_goals first
        | simp (disch := omega) only [row, decide_eq_false, decide_eq_true]; decide
        | interval_cases i <;> decide
    | succ m _ ih => exact ⟨(st m).2 ih.2, (st _).1 ((st m).2 ih.2)⟩
  have ov : ∀ m, 2 ≤ m → off (2 * m + 1) = 4 ∧ (off (2 * m + 2) : ℤ) = 4 * m := fun m hm => by
    constructor
    · rw [off, show (Finset.range _).filter _ = {m, m + 2, m + 3, m + 4} by ext k; simp [(pat m hm).1]; omega]
      simp
    · have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * (2 * m + 2) + 1)) (fun k : ℕ => row 61 (2 * m + 2) ((k : ℤ) - (2 * m + 2 : ℕ)) = false)
      rw [show (Finset.range _).filter (fun k : ℕ => ¬ row 61 (2 * m + 2) ((k : ℤ) - (2 * m + 2 : ℕ)) = false) = {m + 1, m + 2, m + 3, m + 4, m + 6} by
        ext k; simp [(pat m hm).2]; omega] at h
      rw [show ({m + 1, m + 2, m + 3, m + 4, m + 6} : Finset ℕ).card = 5 by simp, Finset.card_range] at h
      rw [off]; omega
  have cf : ∀ n, 3 < n → 4 * (a n : ℤ) = 2 * n * (n + (-1) ^ n + 1) - 7 * (-1) ^ n + 3 := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base => rw [show a 4 = 11 by decide +kernel]; norm_num
    | succ n hn ih =>
      rw [show a (n + 1) = a n + off (n + 1) from Finset.sum_range_succ _ _]
      obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      · have := (ov m (by omega)).1; push_cast at ih ⊢; simp [pow_succ, pow_mul, this] at ih ⊢; linarith
      · have := (ov m (by omega)).2; rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring]
        push_cast at ih this ⊢; simp [pow_succ, pow_mul] at ih ⊢; linarith
  have rc : ∀ n, 8 < n → (a n : ℤ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    simp only [Nat.reduceSubDiff]
    have := cf (m + 9) (by omega); have := cf (m + 8) (by omega); have := cf (m + 7) (by omega)
    have := cf (m + 6) (by omega); have := cf (m + 5) (by omega); have := cf (m + 4) (by omega)
    push_cast at *; ring_nf at *; linarith
  refine ⟨cf, rc, ?_⟩
  have hv : ∀ n, 3 < n → (a n : ℤ) = (2 * n * (n + (-1) ^ n + 1) - 7 * (-1) ^ n + 3) / 4 := fun n h => by rw [← cf n h]; omega
  generalize hg : (fun n => (a n : ℤ)) = g
  have hr : ∀ k, g (k + 9) = g (k + 8) + 2 * g (k + 7) - 2 * g (k + 6) - g (k + 5) + g (k + 4) := fun k => by
    subst hg; exact rc (k + 9) (by omega)
  obtain ⟨h0, h1, h2, h3⟩ : g 0 = 0 ∧ g 1 = 1 ∧ g 2 = 4 ∧ g 3 = 6 := by subst hg; decide +kernel
  obtain ⟨h4, h5, h6, h7, h8⟩ : g 4 = 11 ∧ g 5 = 15 ∧ g 6 = 23 ∧ g 7 = 27 ∧ g 8 = 39 := by subst hg; simp [hv]
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℤ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℤ⟦X⟧, g * ((1 - X) ^ 3 * (1 + X) ^ 2) = g - g * X - 2 * (g * X ^ 2) + 2 * (g * X ^ 3) + g * X ^ 4 - g * X ^ 5 by intro; ring,
    show (X * (1 + 3 * X - X ^ 3 + X ^ 4 + X ^ 5 - 2 * X ^ 6 + X ^ 7) : ℤ⟦X⟧) = X + 3 * X ^ 2 - X ^ 4 + X ^ 5 + X ^ 6 - 2 * X ^ 7 + X ^ 8 by ring]
  rcases k with _|_|_|_|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_zero_mul_X, h0, h1, h2, h3, h4, h5, h6, h7, h8, hr, -coeff_zero_eq_constantCoeff]
  ring
