import OMAStatements.S_mo_195535
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_195535

theorem OMA.solution : type_of% @OMA.S_mo_195535.main := by
  have hsum : ∀ k : ℕ,
      ∑ j ∈ Finset.range (k + 1), (blockEdge j - 1 / 2) =
        ((k : ℝ) + 1) * blockEdge (k + 1) := by
    intro k
    induction k with
    | zero =>
      simp [blockEdge]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.cast_add, Nat.cast_one, blockEdge]
      have hpos : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [hpos]
      ring
  have h1 : ∀ k : ℕ,
      (∑ j ∈ Finset.range (k + 1), (blockEdge j - 1 / 2)) / ((k : ℝ) + 1) =
        blockEdge (k + 1) := by
    intro k
    rw [hsum k]
    have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
  have h2 : ∀ n : ℕ,
      -blockEdge n = (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp [blockEdge]
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih]
      simp only [blockEdge]
      have hpos : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]
      ring
  have h3 : ∀ M : ℝ, ∃ n : ℕ, M < -blockEdge n := by
    intro M
    have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
    rw [Filter.tendsto_atTop_atTop] at ht
    obtain ⟨n, hn⟩ := ht (2 * M + 1)
    refine ⟨n, ?_⟩
    have hge : 2 * M + 1 ≤ ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) := by
      simpa using hn n le_rfl
    rw [h2 n]
    linarith
  exact ⟨h1, h2, h3⟩
