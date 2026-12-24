import OMAStatements.S_oeis_a289916
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor

-- Shortened from the upstream argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6d46f5946622524ccab8d232e677b61fd8747718/proofs/oeis-a289916.lean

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
  have hDN : D * N = Q := by
    ext n
    simp only [D, N, Q, mul_add, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_one]
    by_cases h : n < 8
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h)
      simp [s,pow_succ,show r (m+7) = r m + 9 by unfold r; omega,
        show r (m+8) = r (m+1) + 9 by unfold r; omega]
      ring
  have hAQ : A * Q = N := by
    rw [← hDN, ← mul_assoc, invOfUnit_mul D 1 (by rw [constantCoeff_mk]; decide), one_mul]
  let lag (n k : ℕ) : ℤ := if k ≤ n then a (n - k) else 0
  let pulse (n : ℕ) : ℤ := (if n = 0 then 1 else 0) + (if n = 1 then 1 else 0) +
    (if n = 7 then 1 else 0) + (if n = 8 then 1 else 0)
  have rec_eq (n : ℕ) : a n - lag n 1 - lag n 1 + lag n 2 - lag n 3 + lag n 4 -
      lag n 5 - lag n 5 + lag n 6 = pulse n := by
    simpa only [Q, N, a, lag, pulse, mul_add, mul_sub, mul_one, map_add, map_sub,
      coeff_mul_X_pow', coeff_X_pow, coeff_one] using congrArg (coeff n) hAQ
  have hp (n) : 0 < a n ∧ a n < a (n+1) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    by_cases hs : n < 5
    · have h0 := rec_eq 0; have h1 := rec_eq 1; have h2 := rec_eq 2
      have h3 := rec_eq 3; have h4 := rec_eq 4; have h5 := rec_eq 5
      norm_num [lag,pulse] at h0 h1 h2 h3 h4 h5
      interval_cases n <;> norm_num <;> omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
    have h := rec_eq (m+6)
    have g := ih m (by omega)
    have i := ih (m+2) (by omega)
    have j := ih (m+4) (by omega)
    norm_num [Nat.add_assoc] at i j ⊢
    simp [lag,pulse] at h
    split_ifs at h <;> omega
  have hs : s = fun k : ℕ => (-1 : ℤ) ^ k * round (9 * ((k : ℚ) + 1) / 7) := by
    funext k
    simp only [s, r, round_eq, show 9 * ((k : ℚ) + 1) / 7 + 1 / 2 =
      ((18 * (k + 1) + 7 : ℕ) : ℚ) / ((14 : ℕ) : ℚ) by push_cast; ring,
      Rat.floor_natCast_div_natCast, Int.natCast_ediv]
  exact fun _ _ hij => by simpa only [a, A, D, hs, OMA.S_oeis_a289916.sequence] using (strictMono_nat_of_lt_succ fun n => (hp n).2) hij
