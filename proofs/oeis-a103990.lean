import OMAStatements.S_oeis_a103990
import Mathlib
-- Credit: @pankajarm

namespace OMAW1_a103990
open OMA.S_oeis_a103990

lemma reg00 : regular 0 0 = 1 := by simp [regular, boundary]

lemma reg0 (j : ℕ) : regular 0 (j + 1) = (j : ℚ) + 1 := by
  induction j with
  | zero => simp [regular]
  | succ j ih =>
    rw [regular, if_neg (by omega), ih]
    simp only [boundary]
    push_cast
    field_simp
    ring

lemma reg1 (j : ℕ) : regular 1 j = -2 / ((j : ℚ) + 1) := by
  induction j with
  | zero => simp [regular, boundary]; norm_num
  | succ j ih =>
    rw [regular, if_neg (by omega), ih]
    simp only [boundary]
    push_cast
    field_simp
    ring

lemma reg2 (i j : ℕ) (hi : 2 ≤ i) : regular i j = 0 := by
  induction j with
  | zero =>
    rw [regular]
    have : boundary i 0 = 0 := by
      match i, hi with
      | k + 2, _ => simp [boundary]
    rw [this]; simp
  | succ j ih =>
    rw [regular, if_neg (by omega), ih]
    have : boundary i (j + 1) = 0 := by
      match i, hi with
      | k + 2, _ => simp [boundary]
    rw [this]; simp

lemma low0 (j : ℕ) : lower 0 (j + 1) = -(((j : ℚ) + 1) ^ 2 - ((j : ℚ) + 1) + 2) := by
  unfold lower
  simp only [Nat.add_sub_cancel, reg1, reg0, zero_add]
  push_cast
  field_simp
  ring

lemma low1 (j : ℕ) : lower 1 j = -2 * (-2 / ((j : ℚ) + 2) + ((j : ℚ) + 3) - 2 * ((j : ℚ) + 2))
    + (j : ℚ) * (-2 / ((j : ℚ) + 2) + 4 / ((j : ℚ) + 1)) := by
  unfold lower
  simp only [Nat.sub_self, reg1, reg2 (1 + 1) _ (by norm_num)]
  have e3 : regular 0 (j + 3) = (j : ℚ) + 3 := by rw [show j + 3 = (j + 2) + 1 by rfl, reg0]; push_cast; ring
  have e2 : regular 0 (j + 2) = (j : ℚ) + 2 := by rw [show j + 2 = (j + 1) + 1 by rfl, reg0]; push_cast; ring
  rw [e3, e2]
  push_cast
  field_simp
  ring

lemma low2 (j : ℕ) : lower 2 j = -4 * (-2 / ((j : ℚ) + 4) + 4 / ((j : ℚ) + 3)) := by
  unfold lower
  simp only [show (2 : ℕ) - 1 = 1 by rfl, reg1, reg2 2 _ le_rfl, reg2 (2 + 1) _ (by norm_num)]
  push_cast
  field_simp
  ring

lemma low3 (i j : ℕ) (hi : 3 ≤ i) : lower i j = 0 := by
  unfold lower
  rw [reg2 i _ (by omega), reg2 (i - 1) _ (by omega), reg2 (i - 1) _ (by omega),
    reg2 (i + 1) _ (by omega)]
  simp [reg2 i _ (by omega)]

lemma pole0 (j : ℕ) : pole 0 j = -(j : ℚ) * ((j : ℚ) ^ 2 + 5) / (3 * ((j : ℚ) + 1)) := by
  induction j with
  | zero => simp [pole, lower, reg1]
  | succ j ih =>
    rw [pole, ih, low0]
    push_cast
    field_simp
    ring

lemma pole1 (j : ℕ) : pole 1 j =
    (3 * (j : ℚ) ^ 3 + 23 * (j : ℚ) ^ 2 + 70 * j + 48) / (6 * ((j : ℚ) + 2) * ((j : ℚ) + 3)) := by
  induction j with
  | zero => rw [pole, low1]; norm_num
  | succ j ih =>
    rw [pole, ih, low1]
    push_cast
    field_simp
    ring

lemma pole2 (j : ℕ) : pole 2 j = -2 * (3 * (j : ℚ) + 20) / (3 * ((j : ℚ) + 4) * ((j : ℚ) + 5)) := by
  induction j with
  | zero => rw [pole, low2]; norm_num
  | succ j ih =>
    rw [pole, ih, low2]
    push_cast
    field_simp
    ring

lemma pole3 (i j : ℕ) (hi : 3 ≤ i) : pole i j = 0 := by
  induction j with
  | zero => rw [pole, low3 i 0 hi]; simp
  | succ j ih => rw [pole, ih, low3 i _ hi]; simp

theorem endpoint_eq (n : ℕ) (hn : 1 ≤ n) :
    endpoint n = 2*((n : ℚ)^3-n^2+2*n+1)/(3*(2*(n : ℚ)+1)) := by
  unfold endpoint
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases m with _ | m
  · simp [Finset.sum_range_succ, pole0, pole1]
    norm_num
  · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : ∑ i ∈ Finset.range m, ((m + 1 + 1).choose (i + 1 + 1 + 1) : ℚ) *
        pole (i + 1 + 1 + 1) (2 * (m + 1 + 1 - (i + 1 + 1 + 1))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [pole3 _ _ (by omega)]; simp
    rw [hz, pole0, pole1, pole2]
    have c2 : ((m + 1 + 1).choose (0 + 1 + 1) : ℚ) = ((m : ℚ) + 2) * ((m : ℚ) + 1) / 2 := by
      rw [show 0 + 1 + 1 = 2 by rfl, Nat.cast_choose_two]; push_cast; ring
    rw [c2]
    have a1 : (2 * (m + 1 + 1 - 0) : ℕ) = 2 * m + 4 := by omega
    have a2 : (2 * (m + 1 + 1 - (0 + 1)) : ℕ) = 2 * m + 2 := by omega
    have a3 : (2 * (m + 1 + 1 - (0 + 1 + 1)) : ℕ) = 2 * m := by omega
    rw [a1, a2, a3]
    simp only [Nat.choose_zero_right, zero_add, Nat.choose_one_right]
    push_cast
    field_simp
    ring

end OMAW1_a103990

theorem OMA.solution : type_of% @OMA.S_oeis_a103990.main := OMAW1_a103990.endpoint_eq
