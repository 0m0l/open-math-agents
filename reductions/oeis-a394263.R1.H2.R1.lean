import OMAReductions.R_oeis_a394263_R1
import Mathlib

/-
  The squared distance dist2 k vanishes only if each decimal digit occurs
  equally often among the first k digits of π, hence only if 10 divides k.
  The case where 10 does not divide k is settled; the leftover is the
  case 10 divides k.
-/

namespace OMA.R_oeis_a394263_R1_H2_R1

open OMA.S_oeis_a394263

private theorem uniform_of_dist2_zero {k : ℕ} (hk : 0 < k) (h : dist2 k = 0) :
    ∀ i ∈ Finset.range 10, 10 * freq k i = k := by
  intro i hi
  have hsum : ∑ j ∈ Finset.range 10, ((freq k j : ℝ) / k - 1 / 10) ^ 2 = 0 := h
  have hnn : ∀ j ∈ Finset.range 10, 0 ≤ ((freq k j : ℝ) / k - 1 / 10) ^ 2 := by
    intro _ _
    exact sq_nonneg _
  have hterm : ((freq k i : ℝ) / k - 1 / 10) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum i hi
  have heq : (freq k i : ℝ) / k = (1 : ℝ) / 10 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp hterm)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h10 : (10 : ℝ) ≠ 0 := by norm_num
  have hmul : (freq k i : ℝ) * 10 = (k : ℝ) := by
    rw [div_eq_div_iff hk0 h10] at heq
    simpa using heq
  have hcast : ((10 * freq k i : ℕ) : ℝ) = (k : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_injective hcast

private theorem dist2_ne_zero_of_not_dvd {k : ℕ} (hk : 1 ≤ k) (h : ¬ 10 ∣ k) :
    dist2 k ≠ 0 := by
  intro hz
  have hu := uniform_of_dist2_zero (by omega) hz
  have : 10 * freq k 0 = k := hu 0 (by decide)
  exact h ⟨freq k 0, this.symm⟩

/-- If 10 does not divide k, the first k digits of π cannot be uniform. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → ¬ 10 ∣ k → dist2 k ≠ 0

/-- If 10 divides k, the first k digits of π are still not uniform. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → 10 ∣ k → dist2 k ≠ 0

theorem H1_holds : H1 := by
  intro k hk h
  exact dist2_ne_zero_of_not_dvd hk h

theorem main : H1 → H2 → OMA.R_oeis_a394263_R1.H2 := by
  intro h1 h2 k hk
  by_cases h10 : 10 ∣ k
  · exact h2 k hk h10
  · exact h1 k hk h10

end OMA.R_oeis_a394263_R1_H2_R1
