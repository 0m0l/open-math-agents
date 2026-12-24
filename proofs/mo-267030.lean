import OMAStatements.S_mo_267030
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_267030.main := by
  intro C
  refine ⟨⌈C⌉₊ + 2, by omega, fun T => ?_⟩
  set m : ℕ := ⌈C⌉₊ + 2 with hm
  set k : ℕ := ⌈T⌉₊ with hk
  have hmR : (m : ℝ) = (⌈C⌉₊ : ℝ) + 2 := by rw [hm]; push_cast; ring
  have hC : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have hT : T ≤ (k : ℝ) := Nat.le_ceil T
  have hc0 : (0 : ℝ) ≤ (⌈C⌉₊ : ℝ) := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hmpos : (0 : ℝ) < m := by rw [hmR]; linarith
  refine ⟨((k : ℝ) + 1) * m - 1, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hfl : ⌊(((k : ℝ) + 1) * m - 1) / m⌋₊ = k := by
      rw [Nat.floor_eq_iff (by
        rw [le_div_iff₀ hmpos]; nlinarith)]
      constructor
      · rw [le_div_iff₀ hmpos]; nlinarith
      · rw [div_lt_iff₀ hmpos]; nlinarith
    simp only [OMA.S_mo_267030.count, Finset.sum_const, Finset.card_range, smul_eq_mul, hfl]
    push_cast
    have : (m : ℝ) * k - (((k : ℝ) + 1) * m - 1) = -((m : ℝ) - 1) := by ring
    rw [this, abs_neg, abs_of_pos (by rw [hmR]; linarith)]
    rw [hmR]; linarith
