import OMAReductions.R_oeis_a093504_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib

/-!
For A093503's least-prime recursion, the only primes strictly between
b k and b (k+1) are in (b k,b k+k]. Hence π(b k) ≤ (k+1)^2 by induction.
The explicit Chebyshev lower bound forces (log (b k))^2 ≤ k for k>500:
otherwise, with x=log (b k), x≥22 and exp x≥x^12/12!≥4x^5; the prime
count lower bound grows beyond the quadratic upper bound. This proves
exactly the growth-control leaf, not the Cramér-conjecture sibling.
-/

namespace A093504Growth

open OMA.S_oeis_a093504

private theorem next_mem (j : ℕ) :
    (b (j + 1)).Prime ∧ b j + (j + 1) ≤ b (j + 1) := by
  let S : Set ℕ := {p : ℕ | p.Prime ∧ b j + (j + 1) ≤ p}
  have hS : S.Nonempty := by
    obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (b j + (j + 1))
    exact ⟨p,hprime,hp⟩
  have hh := Nat.sInf_mem hS
  change (sInf S).Prime ∧ b j + (j + 1) ≤ sInf S
  exact hh

private theorem b_prime : ∀ j, (b j).Prime
  | 0 => Nat.prime_two
  | j + 1 => (next_mem j).1

private theorem count_bound (k : ℕ) : (b k).primesLE.card ≤ (k + 1)^2 := by
  induction k with
  | zero =>
    change (2 : ℕ).primesLE.card ≤ 1
    decide +kernel
  | succ k ih =>
    let short := Finset.Ioc (b k) (b k + k)
    have hsub : (b (k + 1)).primesLE ⊆ insert (b (k + 1)) ((b k).primesLE ∪ short) := by
      intro q hq
      obtain ⟨hqle,hqp⟩ := Nat.mem_primesLE.mp hq
      by_cases he : q = b (k + 1)
      · exact Finset.mem_insert.mpr (Or.inl he)
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr ?_))
        by_cases hqk : q ≤ b k
        · exact Or.inl (Nat.mem_primesLE.mpr ⟨hqk,hqp⟩)
        · right
          apply Finset.mem_Ioc.mpr
          refine ⟨by omega, ?_⟩
          by_contra! hbig
          have hmin : b (k + 1) ≤ q := by
            change sInf {p : ℕ | p.Prime ∧ b k + (k + 1) ≤ p} ≤ q
            exact Nat.sInf_le (show q ∈ ({p : ℕ | p.Prime ∧ b k + (k + 1) ≤ p} : Set ℕ)
              from ⟨hqp, by omega⟩)
          exact he (le_antisymm hqle hmin)
    have hcard := Finset.card_le_card hsub
    have hu := Finset.card_union_le (b k).primesLE short
    have hin := Finset.card_insert_le (b (k + 1)) ((b k).primesLE ∪ short)
    have hshort : short.card = k := by simp [short]
    calc
      (b (k + 1)).primesLE.card ≤ ((b k).primesLE ∪ short).card + 1 := hcard.trans hin
      _ ≤ (b k).primesLE.card + k + 1 := by omega
      _ ≤ (k + 1)^2 + k + 1 := by omega
      _ ≤ (k + 1 + 1)^2 := by nlinarith

private theorem growth (k : ℕ) (hk : 500 < k) : (Real.log (b k : ℝ))^2 ≤ (k : ℝ) := by
  let y : ℝ := b k
  let x : ℝ := Real.log y
  have hy2 : (2 : ℝ) ≤ y := by
    change (2 : ℝ) ≤ (b k : ℝ)
    exact_mod_cast (b_prime k).two_le
  have hy : 0 < y := by linarith
  have hx0 : 0 ≤ x := Real.log_nonneg (by linarith)
  change x^2 ≤ (k : ℝ)
  by_contra! hkx
  have hk500 : (500 : ℝ) < k := by exact_mod_cast hk
  have hx22 : 22 ≤ x := by
    by_contra! hh
    have hmul := mul_lt_mul_of_pos_right hh (show 0 < 22 + x by linarith)
    nlinarith
  have hx5 : 0 ≤ x^5 := pow_nonneg hx0 _
  have hx7 : (22 : ℝ)^7 ≤ x^7 := pow_le_pow_left₀ (by norm_num) hx22 _
  have hex := Real.pow_div_factorial_le_exp x hx0 12
  rw [show Real.exp x = y from Real.exp_log hy] at hex
  norm_num [Nat.factorial] at hex
  have hex' : x^12 ≤ 479001600 * y := by linarith
  have hy5 : 4*x^5 ≤ y := by
    have hpow : 1916006400 * x^5 ≤ x^7 * x^5 :=
      mul_le_mul_of_nonneg_right (show (1916006400 : ℝ) ≤ x^7 by
        exact (by norm_num : (1916006400 : ℝ) ≤ 22^7).trans hx7) hx5
    have e : x^7 * x^5 = x^12 := by ring
    rw [e] at hpow
    linarith
  have hlow2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at hh
    norm_num at hh
    linarith
  have hhigh2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog : Real.log (y + 1) ≤ x + 1 := by
    calc
      Real.log (y + 1) ≤ Real.log (y * 2) :=
        Real.log_le_log (by linarith) (by linarith)
      _ = x + Real.log 2 := Real.log_mul hy.ne' (by norm_num)
      _ ≤ x + 1 := by linarith
  have xpositive : 0 < x := by linarith
  have hlo := Chebyshev.pi_ge (b k)
  change (y * Real.log 2 - Real.log (y + 1)) / x ≤ ((b k).primeCounting : ℝ) at hlo
  have hproduct := (div_le_iff₀ xpositive).mp hlo
  have hlmul := mul_le_mul_of_nonneg_left hlow2 hy.le
  have hpN := count_bound k
  rw [Nat.primesLE_card_eq_primeCounting] at hpN
  have hpR : ((b k).primeCounting : ℝ) ≤ ((k : ℝ) + 1)^2 := by exact_mod_cast hpN
  have hxmul := mul_le_mul_of_nonneg_right hpR hx0
  have hsquare : ((k : ℝ) + 1)^2 ≤ (x^2 + 1)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hupper := mul_le_mul_of_nonneg_right hsquare hx0
  have hupper' : ((b k).primeCounting : ℝ) * x ≤ x^5 + 2*x^3 + x := by
    calc
      ((b k).primeCounting : ℝ) * x ≤ ((k : ℝ) + 1)^2 * x := hxmul
      _ ≤ (x^2 + 1)^2 * x := hupper
      _ = x^5 + 2*x^3 + x := by ring
  have hx2 : (9 : ℝ) ≤ x^2 := by
    have hh := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ x by linarith)
      (show 0 ≤ x + 3 by linarith)
    nlinarith
  have hx3 : x ≤ x^3 := by
    have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ x^2 by linarith) hx0
    nlinarith
  have hx35 : 9*x^3 ≤ x^5 := by
    have hh := mul_le_mul_of_nonneg_right hx2 (pow_nonneg hx0 3)
    nlinarith
  linarith

end A093504Growth

theorem OMA.solution : OMA.R_oeis_a093504_R1_H2_R1.H2 := by
  exact A093504Growth.growth
