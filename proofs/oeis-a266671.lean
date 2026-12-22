import OMAStatements.S_oeis_a266671

open OMA.S_oeis_a266671 PowerSeries

def P (t : ℕ) (x : ℤ) : Bool :=
  if t % 2 = 0 then (if 2 * x = -t then true else false) else (if 2 * x = -(t + 1) then false else true)

theorem S (t : ℕ) : ∀ x, state t x = P t x := by
  induction t with
  | zero => intro x; simp [state, P]
  | succ t ih =>
    intro x
    simp only [state, rule, ih, P]
    push_cast
    split_ifs <;> first | rfl | (exfalso; omega)

theorem T (N : ℕ) : ∑ k ∈ Finset.range (N + 1), (2 : ℚ) ^ (N - k) = 2 ^ (N + 1) - 1 := by
  have := Finset.sum_range_reflect (fun k => (2 : ℚ) ^ k) (N + 1)
  simp only [Nat.add_sub_cancel] at this
  rw [this, geom_sum_eq (by norm_num)]
  norm_num

theorem V (n : ℕ) : (a n : ℚ) = ∑ k ∈ Finset.range (2 * n + 1), if P n ((k : ℤ) - n) then (2 : ℚ) ^ (2 * n - k) else 0 := by
  simp only [a, S]
  push_cast
  rfl

theorem E (n : ℕ) (h : n % 2 = 0) : (a n : ℚ) = 2 ^ (n + n / 2) := by
  rw [V, Finset.sum_eq_single (n - n / 2)]
  · simp only [P, h, ↓reduceIte]
    split_ifs <;> first | (exfalso; omega) | contradiction | rw [show 2 * n - (n - n / 2) = n + n / 2 by omega]
  · intro k _ hk
    simp only [P, h, ↓reduceIte]
    split_ifs <;> first | (exfalso; omega) | rfl
  · intro hn; simp at hn; omega

theorem O (n : ℕ) (h : n % 2 = 1) : (a n : ℚ) = 2 ^ (2 * n + 1) - 1 - 2 ^ (n + (n + 1) / 2) := by
  rw [V, Finset.sum_congr rfl (g := fun k => (2 : ℚ) ^ (2 * n - k) - if k = n - (n + 1) / 2 then 2 ^ (2 * n - k) else 0),
    Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (by simp; omega), T, show 2 * n - (n - (n + 1) / 2) = n + (n + 1) / 2 by omega]
  intro k _
  simp only [P, h, ↓reduceIte]
  split_ifs <;> first | (exfalso; omega) | contradiction | simp

theorem R (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 25 * a (n - 2) - 152 * a (n - 4) + 128 * a (n - 6) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 6 := ⟨n - 6, by omega⟩
  have h : (a (p + 6) : ℚ) = 25 * a (p + 4) - 152 * a (p + 2) + 128 * a p := by
    rcases Nat.even_or_odd p with ⟨q, hq⟩ | ⟨q, hq⟩ <;> subst hq
    · rw [E _ (by omega), E _ (by omega), E _ (by omega), E _ (by omega), show (q + q + 6) / 2 = q + 3 by omega,
        show (q + q + 4) / 2 = q + 2 by omega, show (q + q + 2) / 2 = q + 1 by omega, show (q + q) / 2 = q by omega]
      ring
    · rw [O _ (by omega), O _ (by omega), O _ (by omega), O _ (by omega), show (2 * q + 1 + 6 + 1) / 2 = q + 4 by omega,
        show (2 * q + 1 + 4 + 1) / 2 = q + 3 by omega, show (2 * q + 1 + 2 + 1) / 2 = q + 2 by omega,
        show (2 * q + 1 + 1) / 2 = q + 1 by omega]
      ring
  rw [show p + 6 - 2 = p + 4 by omega, show p + 6 - 4 = p + 2 by omega, show p + 6 - 6 = p by omega]
  exact_mod_cast h
theorem OMA.solution : type_of% @OMA.S_oeis_a266671.main := by
  refine ⟨R, ?_⟩
  rw [eq_mul_inv_iff_mul_eq (by simp), show (1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) * (1 - 8 * X ^ 2) = (1 - 25 * X ^ 2 + 152 * X ^ 4 - 128 * X ^ 6 : ℚ⟦X⟧) by ring]
  ext n
  simp [mul_sub, mul_add, ← map_ofNat (C (R := ℚ)), coeff_C_mul, mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X, coeff_C]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n <;> norm_num [E, O]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have h := R (m + 6) (by omega)
    simp at h ⊢
    qify at h
    linear_combination h
