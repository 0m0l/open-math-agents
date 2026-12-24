import OMAStatements.S_oeis_a270010
import Mathlib

open OMA.S_oeis_a270010 PowerSeries

-- Same argument as the merged proof (#72964): the plane blinks from step 1 on, so a(n) = [n odd](2n+1)^2.

/-- If all five cells of a neighbourhood are in the blinking state, so is the centre one step later. -/
theorem OMA.a270010_step (t : ℕ) (i j : ℤ)
    (h0 : cell 7 t i j = decide (t % 2 = 1)) (h1 : cell 7 t (i + 1) j = decide (t % 2 = 1))
    (h2 : cell 7 t (i - 1) j = decide (t % 2 = 1)) (h3 : cell 7 t i (j + 1) = decide (t % 2 = 1))
    (h4 : cell 7 t i (j - 1) = decide (t % 2 = 1)) :
    cell 7 (t + 1) i j = decide ((t + 1) % 2 = 1) := by
  show Nat.testBit 7 ((cell 7 t i j).toNat + 2 * ((cell 7 t (i + 1) j).toNat +
      (cell 7 t (i - 1) j).toNat + (cell 7 t i (j + 1)).toNat + (cell 7 t i (j - 1)).toNat)) = _
  rw [h0, h1, h2, h3, h4]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [show (t + 1) % 2 = 1 by omega, h]; decide
  · rw [show (t + 1) % 2 = 0 by omega, h]; decide

/-- Outside the light cone the cells are in the background state, which blinks. -/
theorem OMA.a270010_bg : ∀ t : ℕ, ∀ i j : ℤ,
    ((t : ℤ) < i + j ∨ (t : ℤ) < i - j ∨ (t : ℤ) < -i + j ∨ (t : ℤ) < -i - j) →
    cell 7 t i j = decide (t % 2 = 1) := by
  intro t
  induction t with
  | zero => intro i j h; simp [cell]; omega
  | succ t ih =>
    intro i j h
    push_cast at h
    exact OMA.a270010_step t i j (ih i j (by omega)) (ih (i + 1) j (by omega)) (ih (i - 1) j (by omega))
      (ih i (j + 1) (by omega)) (ih i (j - 1) (by omega))

set_option maxRecDepth 100000 in
/-- From step 1 on, the whole plane blinks. -/
theorem OMA.a270010_unif : ∀ t : ℕ, 1 ≤ t → ∀ i j : ℤ, cell 7 t i j = decide (t % 2 = 1) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro i j
    by_cases hout : ((1 : ℕ) : ℤ) < i + j ∨ ((1 : ℕ) : ℤ) < i - j ∨ ((1 : ℕ) : ℤ) < -i + j ∨ ((1 : ℕ) : ℤ) < -i - j
    · exact OMA.a270010_bg 1 i j hout
    · have hi1 : -1 ≤ i := by omega
      have hi2 : i ≤ 1 := by omega
      have hj1 : -1 ≤ j := by omega
      have hj2 : j ≤ 1 := by omega
      interval_cases i <;> interval_cases j <;> decide
  | succ t ht ih =>
    intro i j
    exact OMA.a270010_step t i j (ih i j) (ih (i + 1) j) (ih (i - 1) j) (ih i (j + 1)) (ih i (j - 1))

set_option maxRecDepth 100000 in
theorem OMA.a270010_c0 : onCount 7 0 = 1 := by decide

theorem OMA.a270010_val (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = if n % 2 = 1 then (2 * (n : ℚ) + 1) ^ 2 else 0 := by
  simp only [a, onCount, OMA.a270010_unif n hn]
  by_cases h : n % 2 = 1 <;> simp [h, pow_two]

theorem OMA.solution : type_of% @OMA.S_oeis_a270010.main := by
  have v := OMA.a270010_val
  have p1 (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = -1 * ((-1 + (-1 : ℚ) ^ n) * (1 + 2 * (n : ℚ)) ^ 2) / 2 := by
    rcases Nat.even_or_odd n with h | h
    · rw [v n hn, if_neg (by have := Nat.even_iff.mp h; omega), h.neg_one_pow]; ring
    · rw [v n hn, if_pos (Nat.odd_iff.mp h), h.neg_one_pow]; ring
  have hrec (m : ℕ) : (a (m + 7) : ℚ) = 3 * a (m + 5) - 3 * a (m + 3) + a (m + 1) := by
    rw [p1 _ (by omega), p1 (m + 5) (by omega), p1 (m + 3) (by omega), p1 (m + 1) (by omega)]
    push_cast; ring
  refine ⟨p1, fun n hn he => ?_, fun n ho => ?_, fun n hn => ?_, ?_⟩
  · rw [p1 n hn, he.neg_one_pow]; ring
  · rw [p1 n (by have := Nat.odd_iff.mp ho; omega), ho.neg_one_pow]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    exact hrec m
  · rw [show ((1 - X) ^ 3 * (1 + X) ^ 3 : ℚ⟦X⟧) = X ^ 0 + X ^ 4 + X ^ 4 + X ^ 4 - (X ^ 2 + X ^ 2 + X ^ 2 + X ^ 6) by ring,
      show (1 + 9 * X - 3 * X ^ 2 + 22 * X ^ 3 + 3 * X ^ 4 + X ^ 5 - X ^ 6 : ℚ⟦X⟧) = C 1 * X ^ 0 + C 9 * X ^ 1 -
        C 3 * X ^ 2 + C 22 * X ^ 3 + C 3 * X ^ 4 + C 1 * X ^ 5 - C 1 * X ^ 6 by simp [map_ofNat C]]
    ext n
    simp only [mul_add, mul_sub, map_add, map_sub, coeff_mul_X_pow', coeff_mk]
    rcases Nat.lt_or_ge n 7 with h | h
    · have : (a 0 : ℚ) = 1 := by simp [a, OMA.a270010_c0]
      interval_cases n <;> simp [v, this] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      simp
      linarith [hrec m]
