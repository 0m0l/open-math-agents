import OMAStatements.S_oeis_a289916
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor

open PowerSeries
open scoped PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a289916.main := by
  let r (n : ℕ) : ℤ := (((18 * (n + 1) + 7) / 14 : ℕ) : ℤ)
  let s (n : ℕ) : ℤ := (-1 : ℤ) ^ n * r n
  let D : ℤ⟦X⟧ := mk s
  let A : ℤ⟦X⟧ := invOfUnit D 1
  let a (n : ℕ) : ℤ := coeff n A
  let N : ℤ⟦X⟧ := 1 + X ^ 1 + X ^ 7 + X ^ 8
  let Q : ℤ⟦X⟧ := 1 - X ^ 1 - X ^ 1 + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 - X ^ 5 + X ^ 6
  have ss (n : ℕ) : s (n + 7) = -s n - 9 * (-1 : ℤ) ^ n := by
    have hr : r (n + 7) = r n + 9 := by dsimp [r]; omega
    simp only [s, pow_add, hr]; ring
  have hDN : D * N = Q := by
    ext n
    simp only [D, N, Q, mul_add, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_one]
    by_cases h : n < 8
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have h0 := ss m
      have h1 := ss (m + 1)
      change s (m + 8) = -s (m + 1) - 9 * (-1 : ℤ) ^ (m + 1) at h1
      simp only [pow_succ] at h1
      simp [show ¬m + 8 = 1 by omega, show ¬m + 8 = 2 by omega, show ¬m + 8 = 3 by omega,
        show ¬m + 8 = 4 by omega, show ¬m + 8 = 5 by omega, show ¬m + 8 = 6 by omega, h0, h1]
  have hAQ : A * Q = N := by
    rw [← hDN, ← mul_assoc, invOfUnit_mul D 1 (by rw [constantCoeff_mk]; decide), one_mul]
  let lag (n k : ℕ) : ℤ := if k ≤ n then a (n - k) else 0
  let pulse (n : ℕ) : ℤ := (if n = 0 then 1 else 0) + (if n = 1 then 1 else 0) +
    (if n = 7 then 1 else 0) + (if n = 8 then 1 else 0)
  have rec_eq (n : ℕ) : a n - lag n 1 - lag n 1 + lag n 2 - lag n 3 + lag n 4 -
      lag n 5 - lag n 5 + lag n 6 = pulse n := by
    simpa only [Q, N, a, lag, pulse, mul_add, mul_sub, mul_one, map_add, map_sub,
      coeff_mul_X_pow', coeff_X_pow, coeff_one] using congrArg (coeff n) hAQ
  have h0 := rec_eq 0; have h1 := rec_eq 1; have h2 := rec_eq 2
  have h3 := rec_eq 3; have h4 := rec_eq 4; have h5 := rec_eq 5
  norm_num [lag, pulse] at h0 h1 h2 h3 h4 h5
  have hp : ∀ n, 0 < a n ∧ a n < a (n + 1) := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hs : n < 5
      · interval_cases n <;> norm_num <;> omega
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
        have hr := rec_eq (m + 6)
        have nonneg : 0 ≤ pulse (m + 6) := by dsimp [pulse]; split_ifs <;> omega
        have g0 := ih m (by omega); have g2 := ih (m + 2) (by omega); have g4 := ih (m + 4) (by omega)
        change 0 < a (m + 2) ∧ a (m + 2) < a (m + 3) at g2
        change 0 < a (m + 4) ∧ a (m + 4) < a (m + 5) at g4
        change 0 < a (m + 5) ∧ a (m + 5) < a (m + 6)
        simp [lag] at hr
        omega
  have hs : s = fun k : ℕ => (-1 : ℤ) ^ k * round (9 * ((k : ℚ) + 1) / 7) := by
    funext k
    simp only [s, r, round_eq, show 9 * ((k : ℚ) + 1) / 7 + 1 / 2 =
      ((18 * (k + 1) + 7 : ℕ) : ℚ) / ((14 : ℕ) : ℚ) by push_cast; ring,
      Rat.floor_natCast_div_natCast, Int.natCast_ediv]
  exact fun _ _ hij => by simpa only [a, A, D, hs, OMA.S_oeis_a289916.sequence] using (strictMono_nat_of_lt_succ fun n => (hp n).2) hij
