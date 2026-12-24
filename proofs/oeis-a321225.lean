import OMAStatements.S_oeis_a321225
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.S_oeis_a321225

open PowerSeries

private lemma dp (i q : ℕ) : digit (i + 5 * q) = digit i := by
  simp only [digit, show (i + 5 * q) % 5 = i % 5 by omega]

private lemma p5 (i : ℕ) : prefixSum (i + 5) = prefixSum i + 9 := by
  have h (j : ℕ) : digit (i + j) = digit (i % 5 + j) := by simp only [digit, show (i + j) % 5 = (i % 5 + j) % 5 by omega]
  have hc : digit i + digit (i + 1) + digit (i + 2) + digit (i + 3) + digit (i + 4) = 9 := by
    rw [show digit i = digit (i % 5) by simpa using h 0, h 1, h 2, h 3, h 4]
    have : i % 5 < 5 := Nat.mod_lt _ (by decide)
    interval_cases i % 5 <;> decide
  simp only [prefixSum]; omega

private lemma pp (i q : ℕ) : prefixSum (i + 5 * q) = prefixSum i + 9 * q := by
  induction q with | zero => simp | succ q ih => rw [show i + 5 * (q + 1) = i + 5 * q + 5 by omega, p5, ih]; omega

private lemma ps : StrictMono prefixSum := strictMono_nat_of_lt_succ fun i => by
  have : 0 < digit i := by unfold digit; split_ifs <;> decide
  simp only [prefixSum]; omega

private lemma tt (n : ℕ) : 2 * triangle n = n * (n + 1) := by
  unfold triangle
  have : (n * (n + 1)) % 2 = 0 := by
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h <;> [simp [Nat.mul_mod, h]; simp [Nat.mul_mod, show (n + 1) % 2 = 0 by omega]]
  omega

private lemma tp (n : ℕ) : triangle (n + 9) = triangle n + 9 * (n + 5) := by
  have : 2 * triangle (n + 9) = 2 * (triangle n + 9 * (n + 5)) := by rw [Nat.mul_add, tt, tt]; ring
  omega

private def off (n : ℕ) : ℕ :=
  match n % 9 with | 1 | 4 | 7 => 1 | 2 | 6 => 2 | 3 | 5 => 3 | _ => 0

private lemma os (n : ℕ) : prefixSum (off n) = triangle n % 9 := by
  have tm (m : ℕ) : triangle m % 9 = triangle (m % 9) % 9 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < 9
      · rw [Nat.mod_eq_of_lt hm]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ m by omega)
        rw [add_comm 9 k, tp, show (k + 9) % 9 = k % 9 by omega, show (triangle k + 9 * (k + 5)) % 9 = triangle k % 9 by omega, ih k (by omega)]
  rw [tm, off]
  have : n % 9 < 9 := Nat.mod_lt _ (by decide)
  interval_cases n % 9 <;> decide

private lemma ce (n : ℕ) : cut n = off n + 5 * (triangle n / 9) := by
  let k := off n + 5 * (triangle n / 9)
  have hk : prefixSum k = triangle n := by dsimp [k]; rw [pp, os]; omega
  rw [cut, show {m | prefixSum m = triangle n} = {k} by ext m; exact ⟨fun hm => ps.injective (hm.trans hk.symm), fun hm => hm ▸ hk⟩, csInf_singleton]

private lemma cs (n : ℕ) : prefixSum (cut n) = triangle n := by rw [ce, pp, os]; omega

private lemma cp (n : ℕ) : cut (n + 9) = cut n + 5 * (n + 5) := ps.injective (by rw [cs, pp, cs, tp])

private lemma decp (i q k : ℕ) : decimal (i + 5 * q) k = decimal i k := by
  induction k with | zero => rfl | succ k ih => simp only [decimal, ih, show i + 5 * q + k = i + k + 5 * q by omega, dp]

private lemma da (i u v : ℕ) : decimal i (u + v) = 10 ^ v * decimal i u + decimal (i + u) v := by
  induction v with
  | zero => simp [decimal]
  | succ v ih => rw [Nat.add_succ, decimal, ih, decimal, pow_succ, show i + (u + v) = i + u + v by omega]; ring

private lemma ec (n : ℕ) : a (n + 1 + 9) = 100000 * a (n + 1) + decimal (cut (n + 1)) 5 := by
  have hc : cut n ≤ cut (n + 1) := ps.le_iff_le.1 <| by
    rw [cs, cs]
    have : 2 * triangle (n + 1) = 2 * (triangle n + (n + 1)) := by rw [Nat.mul_add, tt, tt]; ring
    omega
  rw [show n + 1 + 9 = (n + 9) + 1 by omega, a, show n + 9 + 1 = n + 1 + 9 by omega,
    cp (n + 1), cp n, show cut (n + 1) + 5 * (n + 1 + 5) - (cut n + 5 * (n + 5)) = cut (n + 1) - cut n + 5 by omega,
    decp, da, show cut n + (cut (n + 1) - cut n) = cut (n + 1) by omega]
  norm_num [a]

private lemma rec_ (n : ℕ) (hn : 18 < n) : a n = 100001 * a (n - 9) - 100000 * a (n - 18) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 19 ≤ n by omega)
  have h1 := ec k; have h2 := ec (k + 9)
  rw [show k + 9 + 1 = k + 1 + 9 by omega, cp, decp] at h2
  rw [show 19 + k - 9 = k + 1 + 9 by omega, show 19 + k - 18 = k + 1 by omega, show 19 + k = k + 1 + 9 + 9 by omega]
  linear_combination h2 - h1

private lemma gf :
    let x := (X : PowerSeries ℤ)
    (100000 * x ^ 18 - 100001 * x ^ 9 + 1) * mk a =
      x * (10000 * x ^ 16 + 20000 * x ^ 15 + 30000 * x ^ 14 + 21100 * x ^ 13 + 23000 * x ^ 12
        + 21120 * x ^ 11 + 32110 * x ^ 10 + 23210 * x ^ 9 + 12321 * x ^ 8 + 2321 * x ^ 7
        + 3211 * x ^ 6 + 2112 * x ^ 5 + 23 * x ^ 4 + 211 * x ^ 3 + 3 * x ^ 2 + 2 * x + 1) := by
  dsimp
  rw [show (100000 * X ^ 18 - 100001 * X ^ 9 + 1 : PowerSeries ℤ) = C 100000 * X ^ 18 - C 100001 * X ^ 9 + 1 by simp,
    show (X * (10000 * X ^ 16 + 20000 * X ^ 15 + 30000 * X ^ 14 + 21100 * X ^ 13 + 23000 * X ^ 12
      + 21120 * X ^ 11 + 32110 * X ^ 10 + 23210 * X ^ 9 + 12321 * X ^ 8 + 2321 * X ^ 7
      + 3211 * X ^ 6 + 2112 * X ^ 5 + 23 * X ^ 4 + 211 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1) : PowerSeries ℤ) =
      C 10000 * X ^ 17 + C 20000 * X ^ 16 + C 30000 * X ^ 15 + C 21100 * X ^ 14 + C 23000 * X ^ 13 +
      C 21120 * X ^ 12 + C 32110 * X ^ 11 + C 23210 * X ^ 10 + C 12321 * X ^ 9 + C 2321 * X ^ 8 +
      C 3211 * X ^ 7 + C 2112 * X ^ 6 + C 23 * X ^ 5 + C 211 * X ^ 4 + C 3 * X ^ 3 + C 2 * X ^ 2 + X ^ 1 by
      simp only [map_ofNat, pow_one]; ring]
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow_mul', coeff_mk]
  by_cases hn : 18 < n
  · simp (disch := omega) only [if_pos, if_neg]
    linear_combination rec_ n hn
  · interval_cases n <;> norm_num [a, ce, off, triangle, decimal, digit]

end OMA.S_oeis_a321225

theorem OMA.solution : type_of% @OMA.S_oeis_a321225.main := ⟨OMA.S_oeis_a321225.rec_, OMA.S_oeis_a321225.gf⟩
