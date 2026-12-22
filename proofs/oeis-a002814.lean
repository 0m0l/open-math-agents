import OMAStatements.S_oeis_a002814
import Mathlib

/-! Following the existing proof by @Genbox, divisibility modulo `d`
is a return-time condition. Compare all natural divisors of the two sides. -/

open OMA.S_oeis_a002814 Function

theorem OMA.solution : type_of% @OMA.S_oeis_a002814.main := by
  intro n m _ _
  change (Int.gcd (a (n+1)-2) (a (m+1)-2) : ℤ) = a (n.gcd m+1)-2
  have returns (d k : ℕ) : d ∣ (a (k+1)-2).natAbs ↔
      minimalPeriod (fun x : ZMod d => x^3 + 3*x^2 - 3) 2 ∣ k := by
    let f (x : ZMod d) := x^3 + 3*x^2 - 3
    have orbit (i : ℕ) : f^[i] 2 = (a (i+1) : ZMod d) := by
      induction i with
      | zero => simp [a]
      | succ i ih => rw [iterate_succ_apply', ih, a]; push_cast; rfl
    rw [← Int.ofNat_dvd_left, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← isPeriodicPt_iff_minimalPeriod_dvd]
    change ((a (k+1)-2 : ℤ) : ZMod d) = 0 ↔ f^[k] 2 = 2
    simp [orbit, sub_eq_zero]
  have lower (k : ℕ) : 2 ≤ a (k+1) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [a]
      nlinarith only [pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 2) ih 2,
        pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 2) ih 3]
  rw [← Int.natAbs_of_nonneg (sub_nonneg.mpr (lower (n.gcd m))), Int.gcd_eq_natAbs_gcd_natAbs]
  exact congrArg (fun w : ℕ => (w : ℤ)) (Nat.dvd_left_iff_eq.mp fun d => by
    simp [Nat.dvd_gcd_iff, returns])
