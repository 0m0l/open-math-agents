import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R2
import Mathlib

-- Step: hypothesis H1 of the reduction (simultaneous Dirichlet approximation).
-- Pigeonhole: the X*Y+1 points (fract (i*α), fract (i*β)) for 0 ≤ i ≤ X*Y lie in the
-- X*Y boxes of size 1/X by 1/Y, so two indices i < j share a box, and n = j - i works.

namespace LWDirichletStep

/-- The box of index `i`: the integer parts of `X * fract (i*α)` and `Y * fract (i*β)`. -/
noncomputable def box (α β : ℝ) (X Y : ℕ) (i : ℕ) : ℕ × ℕ :=
  (⌊(X : ℝ) * Int.fract ((i : ℝ) * α)⌋₊, ⌊(Y : ℝ) * Int.fract ((i : ℝ) * β)⌋₊)

/-- Two nonnegative reals with the same integer part are within distance one. -/
theorem floor_close (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ⌊a⌋₊ = ⌊b⌋₊) :
    |b - a| ≤ 1 := by
  have h1 := Nat.floor_le ha
  have h2 := Nat.lt_floor_add_one a
  have h3 := Nat.floor_le hb
  have h4 := Nat.lt_floor_add_one b
  rw [h] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- One coordinate: a common box for `i < j` gives an approximation for `j - i`. -/
theorem coord (α : ℝ) (X : ℕ) (i j : ℕ) (hij : i < j)
    (h : ⌊(X : ℝ) * Int.fract ((i : ℝ) * α)⌋₊ = ⌊(X : ℝ) * Int.fract ((j : ℝ) * α)⌋₊) :
    ∃ u : ℤ, (X : ℝ) * |((j - i : ℕ) : ℝ) * α - u| ≤ 1 := by
  refine ⟨⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋, ?_⟩
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hc := floor_close _ _ (mul_nonneg hX (Int.fract_nonneg _))
    (mul_nonneg hX (Int.fract_nonneg _)) h
  have hi := Int.floor_add_fract ((i : ℝ) * α)
  have hj := Int.floor_add_fract ((j : ℝ) * α)
  have e : ((j - i : ℕ) : ℝ) * α - ((⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋ : ℤ) : ℝ)
      = Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α) := by
    rw [Nat.cast_sub hij.le, Int.cast_sub]
    linear_combination hi - hj
  rw [e]
  calc (X : ℝ) * |Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α)|
      = |(X : ℝ) * Int.fract ((j : ℝ) * α) - (X : ℝ) * Int.fract ((i : ℝ) * α)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hX]
    _ ≤ 1 := hc

/-- Both coordinates at once. -/
theorem key (α β : ℝ) (X Y : ℕ) (i j : ℕ) (hij : i < j) (hj : j ≤ X * Y)
    (ha : ⌊(X : ℝ) * Int.fract ((i : ℝ) * α)⌋₊ = ⌊(X : ℝ) * Int.fract ((j : ℝ) * α)⌋₊)
    (hb : ⌊(Y : ℝ) * Int.fract ((i : ℝ) * β)⌋₊ = ⌊(Y : ℝ) * Int.fract ((j : ℝ) * β)⌋₊) :
    ∃ n : ℕ, 0 < n ∧ n ≤ X * Y ∧ ∃ u v : ℤ,
      (X : ℝ) * |n * α - u| ≤ 1 ∧ (Y : ℝ) * |n * β - v| ≤ 1 := by
  obtain ⟨u, hu⟩ := coord α X i j hij ha
  obtain ⟨v, hv⟩ := coord β Y i j hij hb
  exact ⟨j - i, by omega, by omega, u, v, hu, hv⟩

end LWDirichletStep

theorem OMA.solution : OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R2.H1 := by
  intro α β X Y hX hY
  have hXr : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hYr : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
  have hmaps : ∀ i ∈ Finset.range (X * Y + 1),
      LWDirichletStep.box α β X Y i ∈ Finset.range X ×ˢ Finset.range Y := by
    intro i _
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    show ⌊(X : ℝ) * Int.fract ((i : ℝ) * α)⌋₊ < X ∧ ⌊(Y : ℝ) * Int.fract ((i : ℝ) * β)⌋₊ < Y
    constructor
    · exact (Nat.floor_lt (mul_nonneg hXr.le (Int.fract_nonneg _))).2
        (mul_lt_of_lt_one_right hXr (Int.fract_lt_one _))
    · exact (Nat.floor_lt (mul_nonneg hYr.le (Int.fract_nonneg _))).2
        (mul_lt_of_lt_one_right hYr (Int.fract_lt_one _))
  have hcard : (Finset.range X ×ˢ Finset.range Y).card < (Finset.range (X * Y + 1)).card := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
    exact Nat.lt_succ_self _
  obtain ⟨i, hi, j, hj, hne, hfeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hi' := Finset.mem_range.1 hi
  have hj' := Finset.mem_range.1 hj
  have h1 := congrArg Prod.fst hfeq
  have h2 := congrArg Prod.snd hfeq
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact LWDirichletStep.key α β X Y i j h (by omega) h1 h2
  · exact LWDirichletStep.key α β X Y j i h (by omega) h1.symm h2.symm
