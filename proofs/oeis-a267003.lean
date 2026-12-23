import OMAStatements.S_oeis_a267003

open OMA.S_oeis_a267003 PowerSeries

private def P (t : ℕ) (x : ℤ) : Bool :=
  if t % 2 = 0 then (if 2 * x = -t then true else false) else (if 2 * x = 1 - t then false else true)

private lemma S (t : ℕ) (x : ℤ) : state t x = P t x := by
  induction t generalizing x with
  | zero => simp [state, P]
  | succ t ih => simp only [state, eca, ih, P]; push_cast; split_ifs <;> first | rfl | (exfalso; omega)

private lemma V (n : ℕ) : (a n : ℚ) = ∑ k ∈ Finset.range (2 * n + 1), if P n ((k : ℤ) - n) then (2 : ℚ) ^ (2 * n - k) else 0 := by
  simp only [a, S]; push_cast; rfl

private lemma E (q : ℕ) : (a (2 * q) : ℚ) = 2 ^ (3 * q) := by
  rw [V, Finset.sum_eq_single q]
  · simp only [P, Nat.mul_mod_right, ↓reduceIte]
    split_ifs <;> first | (exfalso; omega) | contradiction | rw [show 2 * (2 * q) - q = 3 * q by omega]
  · intro k _ hk; simp only [P, Nat.mul_mod_right]; split_ifs <;> first | (exfalso; omega) | rfl
  · intro h; simp at h; omega

private lemma O (q : ℕ) : (a (2 * q + 1) : ℚ) = 2 ^ (4 * q + 3) - 1 - 2 ^ (3 * q + 1) := by
  have T : ∀ N, ∑ k ∈ Finset.range (N + 1), (2 : ℚ) ^ (N - k) = 2 ^ (N + 1) - 1 := fun N => by
    have := Finset.sum_range_reflect (fun k => (2 : ℚ) ^ k) (N + 1)
    simp only [Nat.add_sub_cancel] at this; rw [this, geom_sum_eq (by norm_num)]; norm_num
  rw [V, Finset.sum_congr rfl (g := fun k => (2 : ℚ) ^ (2 * (2 * q + 1) - k) - if k = q + 1 then 2 ^ (2 * (2 * q + 1) - k) else 0),
    Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (by simp; omega), T,
    show 2 * (2 * q + 1) - (q + 1) = 3 * q + 1 by omega, show 2 * (2 * q + 1) + 1 = 4 * q + 3 by omega]
  intro k _; simp only [P, show (2 * q + 1) % 2 = 1 by omega, ↓reduceIte]
  split_ifs <;> first | (exfalso; omega) | contradiction | simp

private lemma R (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 25 * a (n - 2) - 152 * a (n - 4) + 128 * a (n - 6) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 6 ≤ n)
  have h : (a (p + 6) : ℚ) = 25 * a (p + 4) - 152 * a (p + 2) + 128 * a p := by
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' p
    · rw [show 2 * q + 6 = 2 * (q + 3) by omega, show 2 * q + 4 = 2 * (q + 2) by omega,
        show 2 * q + 2 = 2 * (q + 1) by omega, E, E, E, E]; ring
    · rw [show 2 * q + 1 + 6 = 2 * (q + 3) + 1 by omega, show 2 * q + 1 + 4 = 2 * (q + 2) + 1 by omega,
        show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by omega, O, O, O, O]; ring
  rw [show p + 6 - 2 = p + 4 by omega, show p + 6 - 4 = p + 2 by omega, show p + 6 - 6 = p by omega]
  exact_mod_cast h

theorem OMA.solution : type_of% @OMA.S_oeis_a267003.main := by
  refine ⟨R, ?_⟩
  set F : ℤ⟦X⟧ := mk fun n => (a n : ℤ)
  rw [show F * ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) * (1 - 8 * X ^ 2)) =
      C 1 * F + C (-25) * (F * X ^ 2) + C 152 * (F * X ^ 4) + C (-128) * (F * X ^ 6) by
        simp only [map_neg, map_ofNat, map_one]; ring,
    show ((1 + 2 * X) * (1 + 3 * X - 23 * X ^ 2 + 32 * X ^ 3 - 48 * X ^ 4) : ℤ⟦X⟧) =
      C 1 + C 5 * X ^ 1 + C (-17) * X ^ 2 + C (-14) * X ^ 3 + C 16 * X ^ 4 + C (-96) * X ^ 5 by
        simp only [map_neg, map_ofNat, map_one]; ring]
  ext n
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', F, coeff_mk, coeff_C]
  rcases lt_or_ge n 6 with hn | hn
  · interval_cases n <;> decide
  · simp (disch := omega) only [↓reduceIte, if_pos, if_neg]
    linear_combination R n hn
