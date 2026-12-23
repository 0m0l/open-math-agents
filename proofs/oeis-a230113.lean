import OMAStatements.S_oeis_a230113
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

open OMA.S_oeis_a230113

private def rs (u v n : ℕ) : ℕ × ℕ := ((consecutive u v n).1 % 9, (consecutive u v n).2 % 9)

private lemma rp (u v : ℕ) (h : rs u v 120 = rs u v 0) (n : ℕ) : rs u v (n + 120) = rs u v n := by
  have st (k : ℕ) : rs u v (k + 1) = ((rs u v k).2, ((rs u v k).1 + (rs u v k).2) % 9) := by
    change ((consecutive u v k).2 % 9, ((consecutive u v k).1 + (consecutive u v k).2) % 9) =
      ((consecutive u v k).2 % 9, ((consecutive u v k).1 % 9 + (consecutive u v k).2 % 9) % 9)
    rw [Nat.add_mod (consecutive u v k).1 (consecutive u v k).2 9]
  induction n with | zero => exact h | succ k ih => rw [show k + 1 + 120 = k + 120 + 1 by omega, st (k + 120), st k, ih]

private lemma sp (u v : ℕ) (hv : 0 < v) (n : ℕ) : 0 < (consecutive u v n).2 := by
  induction n with | zero => exact hv | succ n ih => change 0 < (consecutive u v n).1 + (consecutive u v n).2; omega

private lemma tm (n : ℕ) : term n = term (n % 32) := by
  have ip (k : ℕ) : 0 < input k := by
    unfold input; have := (by decide : ∀ i : Fin 8, 0 < residue i) ⟨k % 8, Nat.mod_lt _ (by decide)⟩; omega
  have tp (k : ℕ) : term (k + 32) = term k := by
    have hk := ip k
    have iper : input (k + 32) = input k + 120 := by
      unfold input; rw [show (k + 32) / 8 = k / 8 + 4 by omega,
        show (⟨(k + 32) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨k % 8, Nat.mod_lt _ (by decide)⟩ from Fin.ext (by dsimp; omega)]
      omega
    have hf := congrArg Prod.fst (rp 0 1 (by decide) (input k))
    have hl := congrArg Prod.fst (rp 2 1 (by decide) (input k - 1))
    change fib (input k + 120) % 9 = fib (input k) % 9 at hf
    change lucas (input k - 1 + 120) % 9 = lucas (input k - 1) % 9 at hl
    have re (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (h : x % 9 = y % 9) : root x = root y := by simp [root, hx.ne', hy.ne', h]
    have fp (m : ℕ) (hm : 0 < m) : 0 < fib m := by cases m with | zero => omega | succ m => exact sp 0 1 (by decide) m
    have lp (m : ℕ) : 0 < lucas m := by cases m with | zero => decide | succ m => exact sp 2 1 (by decide) m
    unfold term; rw [iper, show input k + 120 - 1 = input k - 1 + 120 by omega,
      re _ _ (fp _ (by omega)) (fp _ hk) hf, re _ _ (lp _) (lp _) hl]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 32
    · rw [Nat.mod_eq_of_lt hn]
    · conv_lhs => rw [show n = (n - 32) + 32 by omega, tp]
      rw [ih (n - 32) (by omega), show (n - 32) % 32 = n % 32 by omega]

private lemma rc (n : ℕ) (hn : 17 < n) : a n = a (n - 1) - a (n - 16) + a (n - 17) := by
  have tc (m : ℕ) : term (m + 16) + term m = 9 := by
    rw [tm (m + 16), tm m, show (m + 16) % 32 = (m % 32 + 16) % 32 by omega]
    have h : m % 32 < 32 := Nat.mod_lt _ (by decide); generalize m % 32 = k at h ⊢; interval_cases k <;> decide
  let k := n - 18
  have h1 := tc (k + 1); rw [show k + 1 + 16 = k + 17 by omega] at h1; have h0 := tc k
  rw [show n = k + 17 + 1 by omega, show k + 17 + 1 - 1 = k + 16 + 1 by omega,
    show k + 17 + 1 - 16 = k + 1 + 1 by omega, show k + 17 + 1 - 17 = k + 1 by omega]
  simp only [a]; omega

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a230113.main := ⟨rc, by
  rw [show ((1 - X : ℤ⟦X⟧) * (1 + X ^ 16)) = 1 - X ^ 1 + X ^ 16 - X ^ 17 by simp; ring]; ext n
  simp only [sub_mul, add_mul, one_mul, map_sub, map_add, coeff_mk, coeff_X_pow_mul', coeff_C_mul, coeff_X_pow]
  by_cases hn : n ≤ 17
  · interval_cases n <;> decide
  · have := rc n (by omega); simp (disch := omega) only [if_pos, if_neg]; omega⟩
