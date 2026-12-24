import OMAReductions.R_oeis_a240568_R1
import Mathlib

/-!
Dusart's lower bound for the indexed primes from an upper bound for `π`.

For `n ≥ 32768`, put `y = log n`, `z = log y - 1` and `x = n * (y + z)`.
The inequality `log(1 + z/y) ≥ z/(y+z)` shows that the denominator in
Dusart's explicit upper bound at `x` is strictly greater than `y + z`.
Thus `π(x) < n`, so `x` is below the `n`-th prime. The second hypothesis
asks for the remaining finite range.
-/

namespace OMA.R_oeis_a240568_R1_H2_R1

open OMA.S_oeis_a240568

private lemma log_lower_large (x : ℝ) (hx : 32768 ≤ x) : 10 ≤ Real.log x := by
  have hlo := Real.log_le_log (by norm_num : (0 : ℝ) < 32768) hx
  have he : (32768 : ℝ) = 2^15 := by norm_num
  rw [he, Real.log_pow] at hlo
  norm_num at hlo
  linarith [Real.log_two_gt_d9]

private lemma log_ten_lower : (226 / 100 : ℝ) ≤ Real.log 10 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4/5 by norm_num)
  have hinv : Real.log (4/5) = -Real.log (5/4) := by
    rw [← Real.log_inv]
    norm_num
  rw [hinv] at h
  have he : (10 : ℝ) = 2^3 * (5/4) := by norm_num
  rw [he, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  linarith [Real.log_two_gt_d9]

/-- A count estimate for a given argument, evaluated below the next prime. -/
private lemma pi_upper_implies_nth_lower
    (hpi : ∀ x : ℝ, 6 ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      x / (Real.log x - 1 - (12311 / 10000 : ℝ) / Real.log x))
    (n : ℕ) (hn : 32768 ≤ n) :
    (n : ℝ) * (Real.log n + Real.log (Real.log n) - 1) ≤ (Nat.nth Nat.Prime (n-1) : ℝ) := by
  let k := (n : ℝ)
  have hk : 32768 ≤ k := by
    change (32768 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hk0 : 0 < k := by linarith
  let y := Real.log k
  let z := Real.log y - 1
  have hy : 10 ≤ y := log_lower_large k hk
  have hy0 : 0 < y := by linarith
  have hz : (126/100 : ℝ) ≤ z := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 10) hy
    dsimp only [z]
    linarith [log_ten_lower]
  have hz0 : 0 ≤ z := by linarith
  have hyz : 0 < y+z := by linarith
  let x := k * (y+z)
  have hx : 6 ≤ x := by
    dsimp only [x]
    nlinarith [mul_nonneg (show 0 ≤ k-32768 by linarith) (show 0 ≤ y+z-10 by linarith)]
  have hxlog : Real.log x = y + Real.log (y+z) := by
    rw [show x = k*(y+z) by rfl, Real.log_mul (ne_of_gt hk0) (ne_of_gt hyz)]
  have hden : y+z ≤ Real.log x := by
    rw [hxlog]
    have := Real.log_le_log hy0 (show y ≤ y+z by linarith)
    unfold z at *
    linarith
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le hyz hden
  have hloggap : z / (y+z) ≤ Real.log (y+z) - Real.log y := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy0 hyz)
    rw [Real.log_div (ne_of_gt hy0) (ne_of_gt hyz)] at h
    have hcalc : y/(y+z) - 1 = -(z/(y+z)) := by
      field_simp
      ring
    linarith
  have hsmall : (12311/10000 : ℝ) / Real.log x < z / (y+z) := by
    calc
      _ < (126/100 : ℝ) / Real.log x := by
        exact div_lt_div_of_pos_right (by norm_num) hlogpos
      _ ≤ z / Real.log x := div_le_div_of_nonneg_right hz hlogpos.le
      _ ≤ z / (y+z) := div_le_div_of_nonneg_left hz0 hyz hden
  have hstrict : y+z < Real.log x - 1 - (12311/10000 : ℝ)/Real.log x := by
    have hgap := hsmall.trans_le hloggap
    rw [hxlog] at hgap ⊢
    dsimp only [z] at hgap ⊢
    linarith
  have hpibound : ((Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) < k := by
    refine (hpi x hx).trans_lt ?_
    apply (div_lt_iff₀ (lt_trans hyz hstrict)).mpr
    exact mul_lt_mul_of_pos_left hstrict hk0
  have hn1 : 1 ≤ n := by omega
  have hindex : Nat.primeCounting (Nat.nth Nat.Prime (n-1)) = n := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    have hcount : Nat.count Nat.Prime (Nat.nth Nat.Prime (n-1)) = n-1 :=
      Nat.primeCounting'_nth_eq _
    unfold Nat.primeCounting'
    rw [Nat.count_succ, if_pos (Nat.prime_nth_prime _), hcount, Nat.sub_add_cancel hn1]
  have heq : x = (n : ℝ) * (Real.log n + Real.log (Real.log n) - 1) := by
    dsimp [x,k,y,z]
    ring
  rw [← heq]
  by_contra! hlt
  have hfloor : Nat.nth Nat.Prime (n-1) ≤ ⌊x⌋₊ := Nat.le_floor hlt.le
  have : n ≤ Nat.primeCounting ⌊x⌋₊ := hindex ▸ Nat.monotone_primeCounting hfloor
  apply (not_le_of_gt hpibound)
  change (n : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)
  exact_mod_cast this

/-- Dusart, *Explicit estimates of some functions over primes*, Corollary 5.3(d).
DOI 10.1007/s11139-016-9839-4. -/
def H1 : Prop := ∀ x : ℝ, 6 ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
  x / (Real.log x - 1 - (12311 / 10000 : ℝ) / Real.log x)

/-- The indexed-prime inequality on the range below the analytic cutoff. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n < 32768 →
  (n : ℝ) * (Real.log n + Real.log (Real.log n) - 1) ≤ prime n

theorem main : H1 → H2 → OMA.R_oeis_a240568_R1.H2 := by
  intro hpi hsmall n hn
  rcases lt_or_ge n 32768 with h | h
  · exact hsmall n hn h
  · exact pi_upper_implies_nth_lower hpi n h

end OMA.R_oeis_a240568_R1_H2_R1
