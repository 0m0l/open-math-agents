import OMAStatements.S_oeis_a285649
import Mathlib

open OMA.S_oeis_a285649 PowerSeries

namespace P285649

def N0 (x y : ℤ) : Prop := x = 0 ∧ y = 0

def N1 (x y : ℤ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1)

def N3 (x y : ℤ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x = 2 ∧ y = 0) ∨ (x = -2 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = -2) ∨
  (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = -1) ∨ (x = -1 ∧ y = 1) ∨ (x = -1 ∧ y = -1)

instance (x y : ℤ) : Decidable (N0 x y) := by unfold N0; infer_instance
instance (x y : ℤ) : Decidable (N1 x y) := by unfold N1; infer_instance
instance (x y : ℤ) : Decidable (N3 x y) := by unfold N3; infer_instance

theorem step (t : ℕ) (x y : ℤ) : state 73 (t + 1) x y = Nat.testBit 73
    ((state 73 t x y).toNat + 2 * ((state 73 t (x - 1) y).toNat + (state 73 t (x + 1) y).toNat +
      (state 73 t x (y - 1)).toNat + (state 73 t x (y + 1)).toNat)) := rfl

theorem s0 (x y : ℤ) : state 73 0 x y = if N0 x y then true else false := by
  show decide (x = 0 ∧ y = 0) = _
  unfold N0
  split_ifs with h <;> simp [h]

theorem s1 (x y : ℤ) : state 73 1 x y = if N1 x y then false else true := by
  rw [step, s0, s0, s0, s0, s0]
  by_cases hf : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y
  · have g0 : ¬ N0 x y := by unfold N0; omega
    obtain ⟨g1, g2, g3, g4, g5⟩ : ¬ N0 (x - 1) y ∧ ¬ N0 (x + 1) y ∧ ¬ N0 x (y - 1) ∧ ¬ N0 x (y + 1) ∧ ¬ N1 x y := by unfold N0 N1; omega
    simp only [g0, g1, g2, g3, g4, g5, if_false]
    decide
  · obtain ⟨hx1, hx2, hy1, hy2⟩ : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> decide

theorem s2 (x y : ℤ) : state 73 2 x y = if N1 x y then true else false := by
  rw [step, s1, s1, s1, s1, s1]
  by_cases hf : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y
  · have g0 : ¬ N1 x y := by unfold N1; omega
    obtain ⟨g1, g2, g3, g4⟩ : ¬ N1 (x - 1) y ∧ ¬ N1 (x + 1) y ∧ ¬ N1 x (y - 1) ∧ ¬ N1 x (y + 1) := by unfold N1; omega
    simp only [g0, g1, g2, g3, g4, if_false]
    decide
  · obtain ⟨hx1, hx2, hy1, hy2⟩ : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> decide

theorem s3 (x y : ℤ) : state 73 3 x y = if N3 x y then false else true := by
  rw [step, s2, s2, s2, s2, s2]
  by_cases hf : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y
  · have g0 : ¬ N1 x y := by unfold N1; omega
    obtain ⟨g1, g2, g3, g4, g5⟩ : ¬ N1 (x - 1) y ∧ ¬ N1 (x + 1) y ∧ ¬ N1 x (y - 1) ∧ ¬ N1 x (y + 1) ∧ ¬ N3 x y := by unfold N1 N3; omega
    simp only [g0, g1, g2, g3, g4, g5, if_false]
    decide
  · obtain ⟨hx1, hx2, hy1, hy2⟩ : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> decide

theorem s4 (x y : ℤ) : state 73 4 x y = false := by
  rw [step, s3, s3, s3, s3, s3]
  by_cases hf : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y
  · have g0 : ¬ N3 x y := by unfold N3; omega
    obtain ⟨g1, g2, g3, g4⟩ : ¬ N3 (x - 1) y ∧ ¬ N3 (x + 1) y ∧ ¬ N3 x (y - 1) ∧ ¬ N3 x (y + 1) := by unfold N3; omega
    simp only [g0, g1, g2, g3, g4, if_false]
    decide
  · obtain ⟨hx1, hx2, hy1, hy2⟩ : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> decide

theorem st (n : ℕ) (hn : 4 ≤ n) (x y : ℤ) : state 73 n x y = decide (n % 2 = 1) := by
  induction n, hn using Nat.le_induction generalizing x y with
  | base => rw [s4]; rfl
  | succ n hn ih =>
    rw [step]
    simp only [ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [show (n + 1) % 2 = 1 by omega, h]; decide
    · rw [show (n + 1) % 2 = 0 by omega, h]; decide

theorem geo (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℤ) ^ i = 2 ^ n - 1 := by
  have := geom_sum_mul (2 : ℤ) n
  norm_num at this
  linarith

theorem geo' (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (2 : ℤ) ^ (n - i) = 2 ^ (n + 1) - 1 := by
  rw [← geo (n + 1)]
  have := Finset.sum_range_reflect (fun i => (2 : ℤ) ^ i) (n + 1)
  simpa using this

theorem ha (n : ℕ) (hn : 4 ≤ n) : a n = if n % 2 = 0 then 0 else 2 ^ (n + 1) - 1 := by
  unfold a digits
  simp only [st n hn]
  split_ifs with h
  · simp [show ¬ (n % 2 = 1) by omega]
  · simp only [show n % 2 = 1 by omega, decide_true, Bool.toNat_true, Nat.cast_one, one_mul]
    exact geo' n

theorem rec8 (n : ℕ) (hn : 7 < n) : a n = 5 * a (n - 2) - 4 * a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  simp only [Nat.reduceSubDiff]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
    simp (disch := omega) only [ha, if_pos, if_neg] <;> ring

end P285649

open P285649 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285649.main := by
  have hr : ∀ m, a (m + 8) = 5 * a (m + 6) - 4 * a (m + 4) := fun m => by
    simpa using rec8 (m + 8) (by omega)
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 1 ∧ a 3 = 12 ∧ a 4 = 0 ∧
      a 5 = 63 ∧ a 6 = 0 ∧ a 7 = 255 := by
    simp (disch := norm_num) only [ha]
    decide +kernel
  refine ⟨?_, fun n h1 h2 => by rw [ha n (by omega)]; simp [h2],
    fun n h1 h2 => by rw [ha n (by omega)]; simp [h2]; (try ring), rec8⟩
  have e : ∀ (c : ℕ) [c.AtLeastTwo] k (p : ℤ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℤ⟦X⟧, g * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
    g - 5 * (g * X ^ 2) + 4 * (g * X ^ 4) by intro; ring]
  rcases Nat.lt_or_ge k 8 with h | h
  · interval_cases k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, v0, v1, v2, v3, v4, v5, v6, v7,
      -coeff_zero_eq_constantCoeff] <;> norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
    simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, hr, -coeff_zero_eq_constantCoeff] <;> ring
