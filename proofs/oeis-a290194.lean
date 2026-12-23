import OMAStatements.S_oeis_a290194

/- Robert Price's Rule 705 sequence, with formulas of David A. Corneth and
Chai Wah Wu. Statement #21558 and first Lean proof #27982. We retain the
original coefficient argument. The light-cone calculation from A290198
also detects a cycle of length two for this rule. -/

namespace OMA.S_oeis_a290194

private theorem outside (t : ℕ) (x y : ℤ) (h : t < x.natAbs + y.natAbs) :
    state t x y = decide (0 < t) := by
  induction t generalizing x y with
  | zero =>
    change decide (x = 0 ∧ y = 0) = false
    exact decide_eq_false (by omega)
  | succ t ih =>
    rw [state, step, ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega),
      ih _ _ (by omega), ih _ _ (by omega)]
    cases t <;> simp only [Nat.zero_lt_succ, decide_true] <;> rfl

private theorem period (n : ℕ) : state (n + 5) = state (n + 3) := by
  induction n with
  | succ n ih => exact congrArg step ih
  | zero =>
    funext x y
    change state 5 x y = state 3 x y
    by_cases h : 5 < x.natAbs + y.natAbs
    · rw [outside 5 x y h, outside 3 x y (by omega)]
      rfl
    have xl : -5 ≤ x := by omega
    have xu : x ≤ 5 := by omega
    have yl : -5 ≤ y := by omega
    have yu : y ≤ 5 := by omega
    interval_cases x <;> interval_cases y <;> rfl

private theorem phase (m : ℕ) : state (m + 3) = state (m % 2 + 3) := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m ih _ => exact (period m).trans (by simpa using ih)

private theorem diagonal_cell (n k : ℕ) (hn : 3 ≤ n) :
    ((state n (-(k : ℤ)) (-(k : ℤ))).toNat : ℤ) * 2 ^ k =
      2 ^ k - (if k = 1 then 2 else 0) - (if k = 0 ∧ n % 2 = 0 then 1 else 0) := by
  have hs := phase (n - 3)
  rw [Nat.sub_add_cancel hn] at hs
  rw [hs]
  rcases (by omega : (n - 3) % 2 = 0 ∧ n % 2 = 1 ∨ (n - 3) % 2 = 1 ∧ n % 2 = 0) with ⟨hr,hp⟩ | ⟨hr,hp⟩
  all_goals
    rw [hr, hp]
    by_cases hk : k ≤ 2
    · interval_cases k <;> decide
    · rw [outside _ _ _ (by omega)]
      simp [show k ≠ 1 by omega, show k ≠ 0 by omega]

private theorem reversed (n : ℕ) :
    (a n : ℤ) = ∑ k ∈ Finset.range (n + 1),
      ((state n (-(k : ℤ)) (-(k : ℤ))).toNat : ℤ) * 2 ^ k := by
  unfold a
  push_cast
  rw [← Finset.sum_range_reflect (fun k =>
    ((state n (-(k : ℤ)) (-(k : ℤ))).toNat : ℤ) * 2 ^ k)]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range, Nat.add_sub_cancel] at *
  rw [show (i : ℤ) - n = -((n - i : ℕ) : ℤ) by omega]

private theorem closedInt (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℤ) = 2 ^ (n + 1) - 4 + (n % 2 : ℕ) := by
  rw [reversed]
  simp_rw [diagonal_cell n _ hn]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hg : (∑ i ∈ Finset.range (n + 1), (2 : ℤ) ^ i) = 2 ^ (n + 1) - 1 := by
    simpa using geom_sum_mul (2 : ℤ) (n + 1)
  rw [hg]
  simp only [Finset.sum_ite_eq', Finset.mem_range, if_pos (show 1 < n + 1 by omega)]
  by_cases h : n % 2 = 0
  · simp [h]
    ring
  · simp [show n % 2 = 1 by omega]
    ring

private theorem closedNat (n : ℕ) (hn : 3 ≤ n) :
    a n = 2 ^ (n + 1) - 4 + n % 2 := by
  have hb : 4 ≤ (2 : ℕ) ^ (n + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 2 ≤ n + 1)
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub hb]
  exact closedInt n hn

private theorem stepEven (n : ℕ) (hn : 3 < n) (h : n % 2 = 0) :
    a n = 2 * a (n - 1) + 2 := by
  have h0 := closedInt n (by omega)
  have h1 := closedInt (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, show (n - 1) % 2 = 1 by omega] at h1
  simp only [h, Nat.cast_zero, add_zero, pow_succ] at h0
  omega

private theorem stepOdd (n : ℕ) (hn : 3 < n) (h : n % 2 = 1) :
    a n = 2 * a (n - 1) + 5 := by
  have h0 := closedInt n (by omega)
  have h1 := closedInt (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, show (n - 1) % 2 = 0 by omega] at h1
  simp only [h, Nat.cast_one, pow_succ] at h0
  omega

private theorem recurrence (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 2 * a (n - 1) + a (n - 2) - 2 * a (n - 3) := by
  have h0 := closedInt n (by omega)
  have h1 := closedInt (n - 1) (by omega)
  have h2 := closedInt (n - 2) (by omega)
  have h3 := closedInt (n - 3) (by omega)
  rw [show n + 1 = (n - 3 + 1) + 3 by omega, pow_add] at h0
  rw [show n - 1 + 1 = (n - 3 + 1) + 2 by omega, pow_add] at h1
  rw [show n - 2 + 1 = (n - 3 + 1) + 1 by omega, pow_add] at h2
  norm_num at h0 h1 h2 h3
  omega

private theorem values : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 5 ∧ a 3 = 13 ∧ a 4 = 28 ∧ a 5 = 61 := by
  decide +kernel

open PowerSeries in
private theorem generating :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (X + 1) * (2 * X - 1)) =
      2 * X ^ 5 + X ^ 4 + 3 * X ^ 3 + 1 := by
  let F : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  change F * _ = _
  have hm : F * ((X - 1) * (X + 1) * (2 * X - 1)) =
    F - C 2 * (X ^ 1 * F) - X ^ 2 * F + C 2 * (X ^ 3 * F) := by
    simp only [map_ofNat]
    ring
  have hnum : (2 * X ^ 5 + X ^ 4 + 3 * X ^ 3 + 1 : PowerSeries ℤ) =
      C 2 * X ^ 5 + X ^ 4 + C 3 * X ^ 3 + 1 := by simp only [map_ofNat]
  rw [hm, hnum]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_one, F,
    coeff_mk]
  by_cases hn : 5 < n
  · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega),
      if_neg (show n ≠ 0 by omega), mul_zero, add_zero]
    linarith [recurrence n hn]
  · obtain ⟨h0,h1,h2,h3,h4,h5⟩ := values
    interval_cases n <;> norm_num [h0,h1,h2,h3,h4,h5]

end OMA.S_oeis_a290194

theorem OMA.solution : type_of% @OMA.S_oeis_a290194.main := by
  refine ⟨?_, OMA.S_oeis_a290194.stepEven, OMA.S_oeis_a290194.stepOdd,
    OMA.S_oeis_a290194.closedNat, OMA.S_oeis_a290194.recurrence,
    OMA.S_oeis_a290194.generating⟩
  intro n hn
  interval_cases n <;> decide +kernel

