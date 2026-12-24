import OMAStatements.S_oeis_a295292

-- Closed forms of a(4m+r) via the merged proof's two partial-sum inductions.
theorem A295292_sum_even (n : ℕ) (hn : n % 2 = 0) : ∀ t : ℕ, 2 * t ≤ n →
    3 * (∑ i ∈ Finset.Icc 1 (2 * t), i * (n - i) * ((n - i) % 2)) + 4 * t ^ 3 + 3 * t ^ 2
      = 3 * (n + 1) * t ^ 2 + t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro h
    have ih' := ih (by omega)
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have h1 : (n - (2 * t + 1)) % 2 = 1 := by omega
    have h2 : (n - (2 * t + 1 + 1)) % 2 = 0 := by omega
    rw [h1, h2]
    obtain ⟨d, rfl⟩ : ∃ d, n = d + (2 * t + 1) := ⟨n - (2 * t + 1), by omega⟩
    simp only [Nat.add_sub_cancel, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at ih' ⊢
    nlinarith [ih']

theorem A295292_sum_odd (n : ℕ) (hn : n % 2 = 1) : ∀ t : ℕ, 2 * t ≤ n →
    3 * (∑ i ∈ Finset.Icc 1 (2 * t), i * (n - i) * ((n - i) % 2)) + 2 * t * (t + 1) * (2 * t + 1)
      = 3 * n * t * (t + 1) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro h
    have ih' := ih (by omega)
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    rw [show (n - (2 * t + 1)) % 2 = 0 by omega, show (n - (2 * t + 1 + 1)) % 2 = 1 by omega]
    obtain ⟨d, rfl⟩ : ∃ d, n = d + (2 * t + 1 + 1) := ⟨n - (2 * t + 1 + 1), by omega⟩
    simp only [Nat.add_sub_cancel, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at ih' ⊢
    nlinarith [ih']

theorem A295292_cf (m : ℕ) : 3 * (OMA.S_oeis_a295292.a (4 * m) : ℤ) = 8 * m ^ 3 + m ∧
    3 * (OMA.S_oeis_a295292.a (4 * m + 1) : ℤ) = m * (m + 1) * (8 * m + 1) ∧
    3 * (OMA.S_oeis_a295292.a (4 * m + 2) : ℤ) = 8 * m ^ 3 + 18 * m ^ 2 + 13 * m + 3 ∧
    3 * (OMA.S_oeis_a295292.a (4 * m + 3) : ℤ) = m * (m + 1) * (8 * m + 7) := by
  have h0 := A295292_sum_even (4 * m) (by omega) m (by omega)
  have h1 := A295292_sum_odd (4 * m + 1) (by omega) m (by omega)
  have h2 := A295292_sum_even (4 * m + 2) (by omega) m (by omega)
  have h3 := A295292_sum_odd (4 * m + 3) (by omega) m (by omega)
  unfold OMA.S_oeis_a295292.a
  rw [show 4 * m / 2 = 2 * m by omega, show (4 * m + 1) / 2 = 2 * m by omega,
    show (4 * m + 2) / 2 = 2 * m + 1 by omega, show (4 * m + 3) / 2 = 2 * m + 1 by omega,
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    show 4 * m + 2 - (2 * m + 1) = 2 * m + 1 by omega, show 4 * m + 3 - (2 * m + 1) = 2 * m + 2 by omega,
    Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left]
  zify at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a295292.main := by
  intro n hn
  obtain ⟨q, h | h | h | h⟩ : ∃ q, n = 4 * q + 14 ∨ n = 4 * q + 15 ∨ n = 4 * q + 16 ∨ n = 4 * q + 17 :=
    ⟨(n - 14) / 4, by omega⟩ <;> subst h <;>
  obtain ⟨_, _, _, _⟩ := A295292_cf q <;> obtain ⟨_, _, _, _⟩ := A295292_cf (q + 1) <;>
  obtain ⟨_, _, _, _⟩ := A295292_cf (q + 2) <;> obtain ⟨_, _, _, _⟩ := A295292_cf (q + 3) <;>
  obtain ⟨_, _, _, _⟩ := A295292_cf (q + 4) <;>
  simp only [Nat.reduceSubDiff, Nat.mul_add, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd] at * <;>
  push_cast at * <;> linarith
