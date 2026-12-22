import OMAStatements.S_mo_515132

namespace OMA.R_mo_515132_R2

open OMA.S_mo_515132 (axisPrimeSum diagonalPrimeProduct)

-- Credit: @bigdegenenergy

/-- The complete classification in the bounded range of positive radii up to 30. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 30 →
    (axisPrimeSum n ∣ diagonalPrimeProduct n ↔ n = 18 ∨ n = 19)

/-- The remaining exclusion, above the verified range. -/
def H2 : Prop :=
  ∀ n : ℕ, 31 ≤ n → ¬ (axisPrimeSum n ∣ diagonalPrimeProduct n)

section

open OMA.S_mo_515132 (axisEntries diagonalEntries)

private theorem axis_zero : axisPrimeSum 0 = 0 := by
  simp [axisPrimeSum, Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1)]

private theorem diagonal_zero : diagonalPrimeProduct 0 = 1 := by
  simp [diagonalPrimeProduct, Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1)]

private theorem axis_step (n : ℕ) (hn : 1 ≤ n) :
    axisPrimeSum n = ((axisEntries n).filter Nat.Prime).sum id + axisPrimeSum (n - 1) := by
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  conv_lhs =>
    unfold axisPrimeSum
    rw [← Finset.insert_Icc_sub_one_right_eq_Icc hn, Finset.sum_insert hnot]
  rfl

private theorem diagonal_step (n : ℕ) (hn : 1 ≤ n) :
    diagonalPrimeProduct n =
      ((diagonalEntries n).filter Nat.Prime).prod id * diagonalPrimeProduct (n - 1) := by
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  conv_lhs =>
    unfold diagonalPrimeProduct
    rw [← Finset.insert_Icc_sub_one_right_eq_Icc hn, Finset.prod_insert hnot]
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2048 in
theorem bounded_classification : H1 := by
  intro n hn hle
  interval_cases n <;>
    simp (disch := decide) only [axis_zero, diagonal_zero, axis_step, diagonal_step,
      Nat.reduceSub] <;>
    norm_num [axisEntries, diagonalEntries, Finset.filter_insert, Finset.filter_singleton,
      Finset.sum_insert, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton]

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_515132.main := by
  intro hsmall hlarge n hn
  by_cases hle : n ≤ 30
  · exact hsmall n hn hle
  · have hge : 31 ≤ n := by omega
    constructor
    · intro hd
      exact (hlarge n hge hd).elim
    · rintro (rfl | rfl) <;> omega

end OMA.R_mo_515132_R2
