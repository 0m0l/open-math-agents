import OMAStatements.S_oeis_a328002
import Mathlib.Tactic

open OMA.S_oeis_a328002

private def P (n : ℕ) : ℚ := ∏ i ∈ Finset.range n, factor (i + 1)
private def T (n : ℕ) : ℚ := ∑ i ∈ Finset.range (n + 1), P i
private def s (n : ℕ) : ℕ := if n % 2 = 0 then n + 6 else (n / 2 + 1) * (n + 8)

private lemma ss (n : ℕ) : (s (n + 1) : ℚ) * factor (n + 2) = s n + 3 := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
  all_goals simp [s, factor, Nat.add_mod, Nat.mul_add_div]; field_simp; ring

private lemma inv (n : ℕ) : 3 * T n = s n * P (n + 1) := by
  induction n with
  | zero => norm_num [T, P, s, factor]
  | succ n ih =>
    rw [show T (n + 1) = T n + P (n + 1) from Finset.sum_range_succ _ _, mul_add, ih,
      show P (n + 2) = P (n + 1) * factor (n + 2) from Finset.prod_range_succ _ _, mul_left_comm (s (n + 1) : ℚ), ss]
    ring

private lemma rat (n : ℕ) : q n - 2 = 6 / s n := by
  have hp : 0 < P (n + 1) := Finset.prod_pos fun i _ => by unfold factor; split <;> positivity
  have hs : (0 : ℚ) < s n := by unfold s; split <;> positivity
  have hi := inv n; have ht : 0 < T n := by nlinarith [mul_pos hs hp]
  change 2 ^ (n + 1) * T (n + 1) / (2 ^ n * T n) - 2 = _
  rw [pow_succ, show T (n + 1) = T n + P (n + 1) from Finset.sum_range_succ _ _]
  field_simp; linear_combination -2 * hi

theorem OMA.solution : type_of% @OMA.S_oeis_a328002.main := fun n => by
  have ht : ∀ i : Fin 12, (6 : ℤ) / ((s i % 6).gcd 6 : ℕ) = ([1,2,3,3,3,2,1,1,3,6,3,1] : List ℤ)[i.val]! := by decide
  have hv : s n ≠ 0 := by unfold s; split <;> positivity
  have hn : d n = (6 : ℤ) / ((s n % 6).gcd 6 : ℕ) := by
    have hd : ((q n - 2).num : ℚ) = d n := by
      simp only [d, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, ← Rat.mul_den_eq_num, Rat.sub_ofNat_den, sub_mul]
    have hq : q n - 2 = mkRat (6 : ℤ) (s n) := by simpa [Rat.mkRat_eq_div] using rat n
    rw [← show (q n - 2).num = d n by exact_mod_cast hd, hq, Rat.num_mkRat, if_neg hv,
      show Int.natAbs 6 = 6 from rfl, Nat.gcd_comm (s n) 6, Nat.gcd_rec 6 (s n)]
  have hp : s n % 6 = s (n % 12) % 6 := by
    unfold s; rw [show n % 12 % 2 = n % 2 by omega]; split
    · omega
    · rw [Nat.mul_mod, Nat.mul_mod (n % 12 / 2 + 1)]; congr 2 <;> omega
  rw [hn, hp]; exact ht ⟨_, Nat.mod_lt n (by decide)⟩
