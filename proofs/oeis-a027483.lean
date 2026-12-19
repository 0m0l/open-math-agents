import OMAStatements.S_oeis_a027483

open PowerSeries

-- Problem: A027483: Second subdiagonal of triangle A027478, constructed from the Stirling numbers of the first kind.
-- Upstream: formal-conjectures statements/oeis-a027483.lean:0 (declaration OMA.S_oeis_a027483.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: A(i, j) = 0 for j > i, so in T(n, n-2) = n!^3 Sum_{k,l} A(n,k) A(k,l) A(l,n-2) only the
-- six terms with n-2 <= l <= k <= n remain. With |s(i,i)| = 1, |s(i+1,i)| = C(i+1,2) and
-- |s(i+2,i)| = (i+2)(i+1)i(3i+5)/24 (induction on the Stirling recurrence) this gives
-- a(m+3) = P(m) for an explicit polynomial P of degree 8. Then (1 - x)^9 annihilates P (a ring
-- identity), which gives the recurrence, and the g.f. follows by comparing coefficients.

namespace A027

open OMA.S_oeis_a027483

noncomputable abbrev c : ℚ →+* PowerSeries ℚ := C

theorem az (i k : ℕ) (h : i < k) : A i k = 0 := by
  show (Nat.stirlingFirst i k : ℚ) / (i.factorial : ℚ) = 0
  rw [Nat.stirlingFirst_eq_zero_of_lt h, Nat.cast_zero, zero_div]

theorem s3 (m : ℕ) (g : ℕ → ℚ) (hg : ∀ l, l ≤ m → g l = 0) :
    ∑ l ∈ Finset.Icc 1 (m + 3), g l = g (m + 1) + g (m + 2) + g (m + 3) := by
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega),
    Finset.sum_eq_zero (fun l hl => hg l (Finset.mem_Icc.mp hl).2)]
  ring

theorem ds (m : ℕ) (f : ℕ → ℕ → ℚ) (hz : ∀ k l, l ≤ m ∨ k < l → f k l = 0) :
    ∑ k ∈ Finset.Icc 1 (m + 3), ∑ l ∈ Finset.Icc 1 (m + 3), f k l =
      f (m + 1) (m + 1) + f (m + 2) (m + 1) + f (m + 2) (m + 2) + f (m + 3) (m + 1) +
        f (m + 3) (m + 2) + f (m + 3) (m + 3) := by
  have hrow : ∀ k, ∑ l ∈ Finset.Icc 1 (m + 3), f k l = f k (m + 1) + f k (m + 2) + f k (m + 3) :=
    fun k => s3 m (f k) (fun l hl => hz k l (.inl hl))
  have hcol : ∀ k, k ≤ m → ∑ l ∈ Finset.Icc 1 (m + 3), f k l = 0 := by
    intro k hk
    rw [hrow k, hz k (m + 1) (.inr (by omega)), hz k (m + 2) (.inr (by omega)),
      hz k (m + 3) (.inr (by omega)), add_zero, add_zero]
  rw [s3 m (fun k => ∑ l ∈ Finset.Icc 1 (m + 3), f k l) hcol, hrow (m + 1), hrow (m + 2),
    hrow (m + 3), hz (m + 1) (m + 2) (.inr (by omega)), hz (m + 1) (m + 3) (.inr (by omega)),
    hz (m + 2) (m + 3) (.inr (by omega))]
  ring

theorem s1 (n : ℕ) : (Nat.stirlingFirst (n + 1) n : ℚ) = ((n : ℚ) + 1) * (n : ℚ) / 2 := by
  rw [Nat.stirlingFirst_succ_self_left, Nat.cast_choose_two, Nat.cast_add_one]
  ring

theorem s2 (n : ℕ) : (Nat.stirlingFirst (n + 2) n : ℚ) =
    ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ) * (3 * (n : ℚ) + 5) / 24 := by
  induction n with
  | zero =>
    rw [show Nat.stirlingFirst (0 + 2) 0 = 0 from rfl]
    simp
  | succ k ih =>
    rw [Nat.stirlingFirst_succ_succ (k + 2) k]
    push_cast
    rw [s1 (k + 1), ih]
    push_cast
    ring

/-- a(m+3) as an explicit polynomial in m. -/
def P (m : ℕ) : ℚ :=
  ((m : ℚ) + 3) * ((m : ℚ) + 2) * ((m : ℚ) + 1) * (3 * (m : ℚ) + 8) / 24 *
      (1 + ((m : ℚ) + 3) * ((m : ℚ) + 2) + (((m : ℚ) + 3) * ((m : ℚ) + 2)) ^ 2) +
    ((m : ℚ) + 3) * ((m : ℚ) + 2) / 2 * (((m : ℚ) + 2) * ((m : ℚ) + 1) / 2) *
      (((m : ℚ) + 3) + ((m : ℚ) + 3) ^ 2 + ((m : ℚ) + 3) ^ 2 * ((m : ℚ) + 2))

theorem ac (m : ℕ) : a (m + 3) = P m := by
  have hz : ∀ k l, l ≤ m ∨ k < l → A (m + 3) k * A k l * A l (m + 1) = 0 := by
    intro k l h
    rcases h with h | h
    · simp [az l (m + 1) (by omega)]
    · simp [az k l h]
  show ((m + 3).factorial : ℚ) ^ 3 * ∑ k ∈ Finset.Icc 1 (m + 3), ∑ l ∈ Finset.Icc 1 (m + 3),
    A (m + 3) k * A k l * A l (m + 3 - 2) = P m
  rw [show m + 3 - 2 = m + 1 by omega, ds m (fun k l => A (m + 3) k * A k l * A l (m + 1)) hz]
  unfold A P
  rw [s1 (m + 1), s1 (m + 2), s2 (m + 1)]
  simp only [Nat.stirlingFirst_self, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem pr (k : ℕ) : P (k + 9) - 9 * P (k + 8) + 36 * P (k + 7) - 84 * P (k + 6) +
    126 * P (k + 5) - 126 * P (k + 4) + 84 * P (k + 3) - 36 * P (k + 2) + 9 * P (k + 1) -
    P k = 0 := by
  unfold P
  push_cast
  ring

theorem gf2 : mk P * (1 - X) ^ 9 =
    (176 : PowerSeries ℚ) + 1367 * X + 2312 * X ^ 2 +
      1072 * X ^ 3 + 112 * X ^ 4 + X ^ 5 := by
  have e : mk P * (1 - X) ^ 9 =
      mk P
        - c 9 * (mk P * X ^ 1)
        + c 36 * (mk P * X ^ 2)
        - c 84 * (mk P * X ^ 3)
        + c 126 * (mk P * X ^ 4)
        - c 126 * (mk P * X ^ 5)
        + c 84 * (mk P * X ^ 6)
        - c 36 * (mk P * X ^ 7)
        + c 9 * (mk P * X ^ 8)
        - mk P * X ^ 9 := by
    simp only [map_ofNat]
    ring
  have e2 : (176 : PowerSeries ℚ) + 1367 * X + 2312 * X ^ 2 +
      1072 * X ^ 3 + 112 * X ^ 4 + X ^ 5 =
      c 176
        + c 1367 * X ^ 1
        + c 2312 * X ^ 2
        + c 1072 * X ^ 3
        + c 112 * X ^ 4
        + X ^ 5 := by
    simp only [map_ofNat]
    ring
  rw [e, e2]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow',
    coeff_mk, coeff_C, coeff_X_pow]
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> norm_num [P]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 9 ≤ n)
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub]
    linear_combination pr k

end A027

open OMA.S_oeis_a027483 A027 in
theorem OMA.solution : type_of% @OMA.S_oeis_a027483.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 12 ≤ n)
    simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub]
    rw [ac m, ac (m + 1), ac (m + 2), ac (m + 3), ac (m + 4),
      ac (m + 5), ac (m + 6), ac (m + 7), ac (m + 8), ac (m + 9)]
    linear_combination pr m
  · rw [show (fun n => a (n + 3)) = P from funext ac, mul_assoc, gf2]
    ring
