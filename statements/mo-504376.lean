import Mathlib

/-!
# Pillai's conjecture: gaps between consecutive perfect powers

Source: https://mathoverflow.net/questions/504376
Credit: @King-ty

The source explicitly describes Pillai's conjecture as the assertion that the
gaps between perfect powers tend to infinity. We enumerate positive perfect
powers in increasing order using `Nat.nth` (with zero-based indices).
-/

namespace OMA.S_mo_504376

open Filter
open scoped Topology

/-- A perfect power has base and exponent greater than one, matching the
existing `FormalConjecturesForMathlib.Data.Nat.PerfectPower` convention. -/
def IsPerfectPower (n : ℕ) : Prop :=
  ∃ a k : ℕ, 1 < a ∧ 1 < k ∧ n = a ^ k

/-- The zero-based increasing enumeration of positive perfect powers. -/
noncomputable def perfectPowerSeq (n : ℕ) : ℕ :=
  Nat.nth IsPerfectPower n

/-- Pillai's conjecture: the gaps between consecutive perfect powers tend to infinity. -/
theorem main : Tendsto (fun n ↦ perfectPowerSeq (n + 1) - perfectPowerSeq n) atTop atTop := by
  sorry

end OMA.S_mo_504376
