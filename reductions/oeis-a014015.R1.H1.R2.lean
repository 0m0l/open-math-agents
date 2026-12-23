import OMAReductions.R_oeis_a014015_R1

-- Credit: @pRizz

/-!
# A weighted logarithmic tail bound for A014015

The reciprocal-remainder recurrence gives an upper bound by a sum of the
weighted logarithms of its fractional parts. The checkpoint and a budget on
that sum suffice for the conjectured uniform upper bound.
-/

open OMA.S_oeis_a014015
open scoped BigOperators


namespace A014015.WeightedTail

private theorem denominator_pos (n : ℕ) (hn : 18 ≤ n) : 0 < a n := by
  have h := A014015.eventual_lower n hn
  change (0.97486 : ℝ) < Real.log (a n : ℝ) / 2 ^ n at h
  by_contra! hzero
  norm_num [show a n = 0 by omega] at h

private theorem remainder_pos (n : ℕ) (hn : 18 ≤ n) : 0 < r n := by
  have ha := denominator_pos n hn
  have h := (Nat.one_le_floor_iff _).mp (show 1 ≤ a n by omega)
  by_contra! hr
  have hneg : 1 / r n ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hr
  linarith

theorem ordinary_le_reciprocal (n : ℕ) (hn : 18 ≤ n) :
    Real.log (a n : ℝ) / 2 ^ n ≤ (Real.log (1 / r n) / (2 : ℝ) ^ n) := by
  have ha : (0 : ℝ) < a n := by exact_mod_cast denominator_pos n hn
  have hr := remainder_pos n hn
  have hfloor : (a n : ℝ) ≤ 1 / r n := Nat.floor_le (by positivity)
  exact div_le_div_of_nonneg_right (Real.log_le_log ha hfloor) (by positivity)

/-- Positivity of the next remainder makes the logarithm of the fractional part valid. -/
theorem step (n : ℕ) (hn : 18 ≤ n) :
    (Real.log (1 / r (n + 1)) / (2 : ℝ) ^ (n + 1)) ≤ (Real.log (1 / r n) / (2 : ℝ) ^ n) + (-Real.log (1 / r n - (a n : ℝ)) / (2 : ℝ) ^ (n + 1)) := by
  have ha : (0 : ℝ) < a n := by exact_mod_cast denominator_pos n hn
  have hr := remainder_pos n hn
  have hnext := remainder_pos (n + 1) (by omega)
  have hx : 0 < 1 / r n := by positivity
  have htheta : 1 / r n - (a n : ℝ) = (a n : ℝ) * (1 / r n) * r (n + 1) := by
    conv_rhs => rw [r]
    change 1 / r n - (a n : ℝ) = (a n : ℝ) * (1 / r n) * (1 / (a n : ℝ) - r n)
    field_simp [ha.ne', hr.ne']
  have hrec : Real.log (1 / r (n + 1)) =
      Real.log (a n : ℝ) + Real.log (1 / r n) -
        Real.log (1 / r n - (a n : ℝ)) := by
    rw [htheta, Real.log_mul (mul_ne_zero ha.ne' hx.ne') hnext.ne',
      Real.log_mul ha.ne' hx.ne', Real.log_div one_ne_zero hnext.ne', Real.log_one]
    ring
  have hfloor : (a n : ℝ) ≤ 1 / r n := Nat.floor_le (by positivity)
  have hlog := Real.log_le_log ha hfloor
  have hnum : Real.log (1 / r (n + 1)) ≤
      2 * Real.log (1 / r n) - Real.log (1 / r n - (a n : ℝ)) := by
    rw [hrec]
    linarith
  calc
    _ ≤ (2 * Real.log (1 / r n) - Real.log (1 / r n - (a n : ℝ))) / 2 ^ (n + 1) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- Summing the one-step inequality yields the finite weighted tail bound. -/
theorem accumulate (base m : ℕ) (hbase : 18 ≤ base) :
    (Real.log (1 / r (base + m)) / (2 : ℝ) ^ (base + m)) ≤ (Real.log (1 / r base) / (2 : ℝ) ^ base) +
      ∑ i ∈ Finset.range m, (-Real.log (1 / r (base + i) - (a (base + i) : ℝ)) / (2 : ℝ) ^ (base + i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := step (base + m) (by omega)
    rw [Nat.add_succ, Finset.sum_range_succ, ← add_assoc]
    exact hstep.trans (add_le_add ih le_rfl)

end A014015.WeightedTail

namespace OMA.R_oeis_a014015_R1_H1_R2

open OMA.S_oeis_a014015 A014015.WeightedTail
open scoped BigOperators

/-- A finite bound on the reciprocal remainder at the chosen checkpoint. -/
def H1 : Prop := (Real.log (1 / r 20) / (2 : ℝ) ^ 20) ≤ (0.97487 : ℝ)

/-- The total weighted cost can allow occasional small fractional parts. -/
def H2 : Prop :=
  ∀ m : ℕ, ∑ i ∈ Finset.range m, (-Real.log (1 / r (20 + i) - (a (20 + i) : ℝ)) / (2 : ℝ) ^ (20 + i + 1)) ≤ (0.00003 : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a014015_R1.H1 := by
  intro checkpoint budget n
  change (Real.log (1 / r 20) / (2 : ℝ) ^ 20) ≤ (0.97487 : ℝ) at checkpoint
  have hlarge : ∀ n : ℕ, 20 ≤ n → Real.log (a n : ℝ) / 2 ^ n ≤ (0.9749 : ℝ) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = 20 + m := ⟨n - 20, by omega⟩
    have h := (ordinary_le_reciprocal (20 + m) (by omega)).trans (accumulate 20 m (by decide))
    linarith [budget m]
  by_cases hn : 20 ≤ n
  · exact hlarge n hn
  · exact (A014015.normalLog_mono (show n ≤ 20 by omega)).trans (hlarge 20 le_rfl)

end OMA.R_oeis_a014015_R1_H1_R2
