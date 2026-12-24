import OMAStatements.S_oeis_a267794

-- terms k n is the list of s k i for i < n, which gives a criterion for s k n to be positive.

open OMA.S_oeis_a267794

theorem T (k : ℕ) : ∀ n, terms k n = (List.range n).map (s k)
  | 0 => rfl
  | n + 1 => by simp [terms, List.range_succ, T k n, s]

theorem K (k n : ℕ) : 0 < s k n ↔ ∃ i < n - k, ∀ t < k, s k (i + t) = s k (n - k + t) := by
  rw [s, terms, T]
  simp [next]
  simp only [show ∀ i, (i < n - k ∧ ∀ t < k, (Option.map (s k) (List.range n)[i + t]?).getD 0 = (Option.map (s k) (List.range n)[n - k + t]?).getD 0) ↔ (i < n - k ∧ ∀ t < k, s k (i + t) = s k (n - k + t)) by simp +contextual (disch := omega) [List.getElem?_range]]
  split_ifs with h1 h2 <;> simp_all
  · omega
  obtain ⟨i, hi, -⟩ := h2
  exact (Nat.findGreatest_le _).lt_of_ne fun h => (Nat.findGreatest_of_ne_zero h (by omega)).1.false

theorem OMA.solution : type_of% @OMA.S_oeis_a267794.main := by
  intro k _
  have A : ∀ n ≤ k, s k n = 0 := fun n hn => Nat.eq_zero_of_not_pos fun h => by
    obtain ⟨i, _, -⟩ := (K k n).1 h
    omega
  have Z : ∀ j, (∀ t, 1 ≤ t → t ≤ k → s k (j + t) = 0) → 0 < s k (j + k + 1) := fun j hz =>
    (K k _).2 ⟨0, by omega, fun u hu => by rw [A _ (by omega), show j + k + 1 - k + u = j + (u + 1) by omega, hz _ (by omega) (by omega)]⟩
  have B := Z 0 fun t _ _ => A _ (by omega)
  have C : ∀ t, 1 ≤ t → t ≤ k → s k (0 + k + 1 + t) = 0 := fun t _ _ => Nat.eq_zero_of_not_pos fun h => by
    obtain ⟨i, _, h⟩ := (K k _).1 h
    have := h (k - t) (by omega)
    rw [show 0 + k + 1 + t - k + (k - t) = 0 + k + 1 by omega, A _ (by omega)] at this
    omega
  exact ⟨⟨_, B, C, Z _ C⟩, fun j _ => by by_contra! h; exact (Z j fun t a b => h t a (by omega)).ne' (h _ (by omega) le_rfl)⟩
