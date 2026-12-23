import OMAStatements.S_oeis_a265942

-- Original Lean proof by @agchua.

open OMA.S_oeis_a265942

private lemma tail (z : ZMod 4) (k t : ℕ) (hk : 0 < k) :
    (-1 : ZMod 4) ^ t * z ^ k * 2 = 2 * z := by
  have twice_pow (j : ℕ) : z ^ (j + 1) * 2 = z * 2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_right_comm, ih, mul_right_comm]
      exact (by decide : ∀ z : ZMod 4, z * z * 2 = z * 2) z
  rw [show k = k - 1 + 1 by omega, mul_assoc, twice_pow]
  exact (by decide : ∀ s z : ZMod 4, s = 1 ∨ s = -1 → s * (z * 2) = 2 * z) _ _
    (neg_one_pow_eq_or (ZMod 4) t)

private lemma triangular (r : ℕ) :
    (∑ j ∈ Finset.range r, (2 : ZMod 4) * ((r + 1 - j : ℕ) : ZMod 4)) =
      (r : ZMod 4) ^ 2 + 3 * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ']
    have e : ∀ j ∈ Finset.range r,
        (2 : ZMod 4) * ((r + 1 + 1 - (j + 1) : ℕ) : ZMod 4) =
          2 * ((r + 1 - j : ℕ) : ZMod 4) := by
      intro j _
      rw [show r + 1 + 1 - (j + 1) = r + 1 - j by omega]
    rw [Finset.sum_congr rfl e, ih, show r + 1 + 1 - 0 = r + 2 by omega]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a265942.main := by
  have recur (n : ℕ) : a (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n + 1 - k + 1) * ((n + 1 - k + 1 : ℕ) : ℤ) ^ k * a k := by
    rw [a, ← Fin.sum_univ_eq_sum_range]
  have small : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1 := by norm_num [a, Fin.sum_univ_succ]
  obtain ⟨h0, h1, h2⟩ := small
  have result (n : ℕ) : 2 < n → (a n : ZMod 4) = 2 := by
    induction n using Nat.strongRecOn
    rename_i n ih
    intro hn
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 + 1 := ⟨n - 3, by omega⟩
    let F (k : ℕ) : ZMod 4 :=
      (-1) ^ (r + 2 + 1 - k + 1) *
        ((r + 2 + 1 - k + 1 : ℕ) : ZMod 4) ^ k * a k
    have split : (a (r + 2 + 1) : ZMod 4) =
        F 0 + F 1 + F 2 + ∑ j ∈ Finset.range r, F (3 + j) := by
      rw [recur, Int.cast_sum]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
      change (∑ k ∈ Finset.range (r + 2 + 1), F k) = _
      rw [show r + 2 + 1 = 3 + r by omega, Finset.sum_range_add]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have base : F 0 + F 1 + F 2 = (-1) ^ r * ((r : ZMod 4) + 1) * (r + 2) := by
      simp only [F, h0, h1, h2, show r + 2 + 1 - 0 + 1 = r + 4 by omega,
        show r + 2 + 1 - 1 + 1 = r + 3 by omega, show r + 2 + 1 - 2 + 1 = r + 2 by omega]
      push_cast
      ring
    have rest : (∑ j ∈ Finset.range r, F (3 + j)) =
        ∑ j ∈ Finset.range r, (2 : ZMod 4) * ((r + 1 - j : ℕ) : ZMod 4) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      dsimp only [F]
      rw [ih (3 + j) (by omega) (by omega),
        show r + 2 + 1 - (3 + j) + 1 = r + 1 - j by omega]
      exact tail _ _ _ (by omega)
    rw [split, base, rest, triangular]
    exact (by decide : ∀ s z : ZMod 4, s = 1 ∨ s = -1 →
      s * (z + 1) * (z + 2) + (z ^ 2 + 3 * z) = 2) _ _ (neg_one_pow_eq_or (ZMod 4) r)
  intro n hn
  exact (ZMod.intCast_eq_intCast_iff' (a n) 2 4).mp (result n hn)
