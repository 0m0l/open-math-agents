import OMAStatements.S_oeis_a288234

/-!
Kimberling's A288234, statement #18140 and first proof #24807.
Among slopes with floor one, the consecutive ratios are all at least 5/3
exactly on [3/2, 5/3). Equality holds from index 1 to index 2.
Multiply the floor series by P = 3 + 4X + X⁴. Its coefficients
from degree four on have absolute value at most four, because the linear
parts of the three floors cancel. Dividing by 1 - 5X/3 leaves constant 3
and nonpositive later coefficients. This gives a positive recurrence for
the coefficients of (1 - 5X/3) times the reciprocal.
-/

namespace A288234
open OMA.S_oeis_a288234 PowerSeries Finset

private abbrev c : ℚ := 5 / 3
private noncomputable def P : ℚ⟦X⟧ := C 3 + C 4 * X ^ 1 + X ^ 4
private noncomputable def L : ℚ⟦X⟧ := 1 - C c * X

private noncomputable def floorWeight (r : ℝ) (n : ℕ) : ℤ := ⌊((n : ℝ) + 1) * r⌋

private lemma floor_at {r l u : ℝ} (lo : l ≤ r) (hi : r < u) (n : ℕ) (z : ℤ)
    (hz : (z : ℝ) ≤ (n + 1 : ℝ) * l) (hz' : (n + 1 : ℝ) * u ≤ z + 1) : floorWeight r n = z := by
  apply Int.floor_eq_iff.mpr
  exact ⟨hz.trans (mul_le_mul_of_nonneg_left lo (by positivity)),
    (mul_lt_mul_of_pos_left hi (by positivity)).trans_le hz'⟩

private def productCoeff (w : ℕ → ℤ) (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ n * w n * 3 +
    (if 1 ≤ n then (-1 : ℚ) ^ (n - 1) * w (n - 1) * 4 else 0) +
    (if 4 ≤ n then (-1 : ℚ) ^ (n - 4) * w (n - 4) else 0)

private lemma coeff_product (r : ℝ) (n : ℕ) :
    coeff n (denominator r * P) = productCoeff (floorWeight r) n := by
  simp only [productCoeff, P, mul_add, ← mul_assoc, map_add, coeff_mul_X_pow', coeff_mul_C,
    denominator, coeff_mk, weight, floorWeight]

private lemma product_bound (r : ℝ) (n : ℕ) : productCoeff (floorWeight r) (n + 4) ≤ 4 := by
  have bounds (i : ℕ) : (floorWeight r i : ℝ) ≤ (i + 1 : ℝ) * r ∧
      (i + 1 : ℝ) * r < (floorWeight r i : ℝ) + 1 :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have h0 := bounds n
  have h3 := bounds (n + 3)
  have h4 := bounds (n + 4)
  push_cast at h3 h4
  have h : |3 * (floorWeight r (n + 4) : ℝ) - 4 * floorWeight r (n + 3) + floorWeight r n| ≤ 4 := by
    rw [abs_le]; constructor <;> linarith
  have hq : |3 * (floorWeight r (n + 4) : ℚ) - 4 * floorWeight r (n + 3) + floorWeight r n| ≤ 4 := by
    exact_mod_cast h
  have e : productCoeff (floorWeight r) (n + 4) = (-1 : ℚ) ^ n *
      (3 * floorWeight r (n + 4) - 4 * floorWeight r (n + 3) + floorWeight r n) := by
    rw [productCoeff, if_pos (by omega), if_pos (by omega),
      show n + 4 - 1 = n + 3 by omega, show n + 4 - 4 = n by omega, pow_add, pow_add]
    ring
  refine (le_abs_self _).trans ?_
  simpa [e, abs_mul] using hq

private def quotientCoeff (w : ℕ → ℤ) : ℕ → ℚ
  | 0 => productCoeff w 0
  | n + 1 => c * quotientCoeff w n + productCoeff w (n + 1)

private lemma agree_through {w v : ℕ → ℤ} {N : ℕ} (hv : ∀ n ≤ N, w n = v n)
    (n : ℕ) (hn : n ≤ N) : quotientCoeff w n = quotientCoeff v n := by
  induction n with
  | zero => simp [quotientCoeff, productCoeff, hv _ (by omega : 0 ≤ N)]
  | succ n ih =>
    simp only [quotientCoeff, ih (by omega)]
    simp [productCoeff, hv _ hn, hv n (by omega), hv (n - 3) (by omega)]

private def sample (p q n : ℕ) : ℤ := ((n + 1) * p / q : ℕ)

private def initialSigns (p q N : ℕ) : Prop :=
  quotientCoeff (sample p q) 0 = 3 ∧ quotientCoeff (sample p q) N ≤ -6 ∧
    ∀ i : Fin N, quotientCoeff (sample p q) (i.val + 1) ≤ 0

/-- The three slope intervals first cross the invariant threshold -6 at these indices. -/
private lemma finite_checks : initialSigns 3 2 5 ∧ initialSigns 8 5 11 ∧ initialSigns 13 8 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> refine ⟨?_, ?_, ?_⟩
  all_goals try (intro i; have hi := i.isLt; interval_cases e : i.val)
  all_goals norm_num [quotientCoeff, productCoeff, c, sample]

private lemma signs {r : ℝ} (lo : 3 / 2 ≤ r) (hi : r < 5 / 3) :
    quotientCoeff (floorWeight r) 0 = 3 ∧ ∀ n, 0 < n → quotientCoeff (floorWeight r) n ≤ 0 := by
  -- Once a coefficient is at most -6, the recursion gives at most (5/3)(-6) + 4 = -6.
  have certify (N : ℕ) (hN : 4 ≤ N) (v : ℕ → ℤ) (hv : ∀ n ≤ N, floorWeight r n = v n)
      (check : quotientCoeff v 0 = 3 ∧ quotientCoeff v N ≤ -6 ∧ ∀ i : Fin N, quotientCoeff v (i.val + 1) ≤ 0) :
      quotientCoeff (floorWeight r) 0 = 3 ∧ ∀ n, 0 < n → quotientCoeff (floorWeight r) n ≤ 0 := by
    have far (m : ℕ) : quotientCoeff (floorWeight r) (N + m) ≤ -6 := by
      induction m with
      | zero => simpa [agree_through hv N le_rfl] using check.2.1
      | succ m ih =>
        have hb := product_bound r (N + m + 1 - 4)
        rw [show N + m + 1 - 4 + 4 = N + m + 1 by omega] at hb
        change c * quotientCoeff (floorWeight r) (N + m) + productCoeff (floorWeight r) (N + m + 1) ≤ -6
        dsimp [c]; linarith
    refine ⟨(agree_through hv 0 (by omega)).trans check.1, fun n hn => ?_⟩
    by_cases h : n ≤ N
    · rw [agree_through hv n h]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact check.2.2 ⟨j, by omega⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
      linarith [far m]
  by_cases h : r < 8 / 5
  · apply certify 5 (by decide) (sample 3 2) ?_ finite_checks.1
    intro n hn
    apply floor_at lo h <;> interval_cases n <;> norm_num [sample]
  by_cases h' : r < 13 / 8
  · apply certify 11 (by decide) (sample 8 5) ?_ finite_checks.2.1
    intro n hn
    apply floor_at (le_of_not_gt h) h' <;> interval_cases n <;> norm_num [sample]
  · apply certify 8 (by decide) (sample 13 8) ?_ finite_checks.2.2
    intro n hn
    apply floor_at (le_of_not_gt h') hi <;> interval_cases n <;> norm_num [sample]

private lemma certificate (r : ℝ) :
    mk (quotientCoeff (floorWeight r)) * L = denominator r * P := by
  ext n
  cases n with
  | zero =>
    rw [coeff_product, coeff_zero_eq_constantCoeff, map_mul]
    simp only [L, map_sub, map_one, map_mul, constantCoeff_X, mul_zero, sub_zero, mul_one]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; rfl
  | succ n =>
    simp only [L, mul_sub, mul_one, ← mul_assoc, map_sub, coeff_succ_mul_X,
      coeff_mul_C, coeff_mk, quotientCoeff]
    rw [coeff_product]
    change c * quotientCoeff (floorWeight r) n + productCoeff (floorWeight r) (n + 1) - quotientCoeff (floorWeight r) n * c = productCoeff (floorWeight r) (n + 1)
    ring

private lemma nonneg_of_product {Y : ℚ⟦X⟧} {f : ℕ → ℚ} (h0 : f 0 = 3)
    (hf : ∀ i, 0 < i → f i ≤ 0) (he : Y * mk f = P) (n : ℕ) : 0 ≤ coeff n Y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := congrArg (coeff n) he
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ] at h
    simp only [coeff_mk, Nat.sub_self, h0] at h
    have hs : (∑ j ∈ range n, coeff j Y * f (n - j)) ≤ 0 :=
      sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos (ih j (mem_range.mp hj))
        (hf _ (by have := mem_range.mp hj; omega))
    have hp : 0 ≤ coeff n P := by
      simp only [P, map_add, coeff_C, coeff_C_mul_X_pow, coeff_X_pow]
      split_ifs <;> norm_num
    linarith

theorem growth {r : ℝ} (lo : 3 / 2 ≤ r) (hi : r < 5 / 3) (n : ℕ) :
    (5 / 3 : ℚ) * a r n ≤ a r (n + 1) := by
  have w : weight r 0 = 1 := by
    change (floorWeight r 0 : ℚ) = 1
    rw [floor_at lo hi 0 1 (by norm_num) (by norm_num)]; norm_num
  have hc : constantCoeff (denominator r) ≠ 0 := by norm_num [denominator, w]
  have iden : ((denominator r)⁻¹ * L) * mk (quotientCoeff (floorWeight r)) = P := by
    rw [mul_assoc, mul_comm L, certificate, ← mul_assoc,
      PowerSeries.inv_mul_cancel _ hc, one_mul]
  obtain ⟨h0, hf⟩ := signs lo hi
  have h := nonneg_of_product h0 hf iden (n + 1)
  simp only [L, mul_sub, mul_one, ← mul_assoc, map_sub, coeff_succ_mul_X, coeff_mul_C] at h
  unfold a
  linarith

private lemma first_three {r : ℝ} (lo : 1 ≤ r) (hi : r < 2) :
    a r 0 = 1 ∧ a r 1 = weight r 1 ∧ a r 2 = (weight r 1) ^ 2 - weight r 2 := by
  have w : weight r 0 = 1 := by
    change (floorWeight r 0 : ℚ) = 1
    rw [floor_at lo hi 0 1 (by norm_num) (by norm_num)]; norm_num
  have hc : constantCoeff (denominator r) ≠ 0 := by norm_num [denominator, w]
  have he (n : ℕ) := congrArg (coeff n) (PowerSeries.inv_mul_cancel (denominator r) hc)
  simp only [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
  have h1 := he 1
  have h2 := he 2
  norm_num [sum_range_succ, denominator, w] at h1 h2
  have ha : a r 1 = weight r 1 := by unfold a denominator; linarith
  change weight r 2 + -(a r 1 * weight r 1) + a r 2 = 0 at h2
  rw [ha] at h2
  exact ⟨by norm_num [a, denominator, w], ha, by nlinarith only [h2]⟩

theorem sharp {r : ℝ} (lo : 3 / 2 ≤ r) (hi : r < 5 / 3) :
    a r 0 = 1 ∧ a r 1 = 3 ∧ a r 2 = 5 := by
  obtain ⟨h0, h1, h2⟩ := first_three (by linarith : 1 ≤ r) (by linarith : r < 2)
  have w1 := floor_at lo hi 1 3 (by norm_num) (by norm_num)
  have w2 := floor_at lo hi 2 4 (by norm_num) (by norm_num)
  change a r 1 = (floorWeight r 1 : ℚ) at h1
  change a r 2 = (floorWeight r 1 : ℚ) ^ 2 - floorWeight r 2 at h2
  norm_num [w1, w2] at h1 h2
  exact ⟨h0, h1, h2⟩

/-- Among slopes with denominator constant term one, this interval is exact. -/
theorem growth_iff {r : ℝ} (lo : 1 ≤ r) (hi : r < 2) :
    (∀ n, (5 / 3 : ℚ) * a r n ≤ a r (n + 1)) ↔ 3 / 2 ≤ r ∧ r < 5 / 3 := by
  refine ⟨fun hg => ?_, fun h => growth h.1 h.2⟩
  have hg1 := hg 1
  obtain ⟨_, h1, h2⟩ := first_three lo hi
  change a r 1 = (floorWeight r 1 : ℚ) at h1
  change a r 2 = (floorWeight r 1 : ℚ) ^ 2 - floorWeight r 2 at h2
  change (5 / 3 : ℚ) * a r 1 ≤ a r 2 at hg1
  rw [h1, h2] at hg1
  have hb (z : ℤ) (hz : (z : ℝ) ≤ 3 * r) : (z : ℚ) ≤ (floorWeight r 2 : ℚ) := by
    have h : z ≤ floorWeight r 2 := Int.le_floor.mpr (by norm_num; exact hz)
    exact_mod_cast h
  constructor
  · by_contra! h
    rw [floor_at lo h 1 2 (by norm_num) (by norm_num)] at hg1
    norm_num at hg1
    have hz := hb 3 (by norm_num; linarith)
    norm_num at hz
    linarith only [hg1, hz]
  · by_contra! h
    rw [floor_at h hi 1 3 (by norm_num) (by norm_num)] at hg1
    norm_num at hg1
    have hz := hb 5 (by norm_num; linarith)
    norm_num at hz
    linarith only [hg1, hz]

end A288234

open OMA.S_oeis_a288234 in
theorem OMA.solution : type_of% @OMA.S_oeis_a288234.main := by
  let r : ℝ := -1 + Real.sqrt 7
  have bounds : 3 / 2 ≤ r ∧ r < 5 / 3 := by
    dsimp [r]
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7), Real.sqrt_nonneg 7]
  have pos (n : ℕ) : 0 < a r n := by
    induction n with
    | zero => rw [(A288234.sharp bounds.1 bounds.2).1]; norm_num
    | succ n ih => linarith [A288234.growth bounds.1 bounds.2 n]
  exact strictMono_nat_of_lt_succ fun n => by
    have := A288234.growth bounds.1 bounds.2 n
    change a r n < a r (n + 1)
    linarith [pos n]
