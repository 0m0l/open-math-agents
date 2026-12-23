import OMAReductions.R_oeis_a093504_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib

/-!
This independent alternative avoids the false all-x version of the
Cramér bound in R1. For b satisfying the least-prime recursion, the
number of primes up to b k is at most (k+1)^2, and b k ≥ k(k+1)/2+2.
Chebyshev then bounds 2(log (b k))^2 by k for k>1000. Thus a constant-2
Cramér-style bound only for p≥500000 is sufficient for that infinite
tail. The other hypothesis is a closed finite interval, 501..1000.
-/

namespace OMA.R_oeis_a093504_R1_H2_R2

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

private theorem lower_bound (k : ℕ) : k * (k + 1) + 4 ≤ 2 * b k := by
  induction k with
  | zero => change 4 ≤ 2 * 2; decide
  | succ k ih =>
    have hn := (next_mem k).2
    change (k + 1) * (k + 1 + 1) + 4 ≤ 2 * b (k + 1)
    nlinarith only [ih, hn]

private theorem growth (k : ℕ) (hk : 1000 < k) : 2 * (Real.log (b k : ℝ))^2 ≤ (k : ℝ) := by
  let y : ℝ := b k
  let x : ℝ := Real.log y
  have hy2 : (2 : ℝ) ≤ y := by
    change (2 : ℝ) ≤ (b k : ℝ)
    exact_mod_cast (b_prime k).two_le
  have hy : 0 < y := by linarith
  have hx0 : 0 ≤ x := Real.log_nonneg (by linarith)
  change 2 * x^2 ≤ (k : ℝ)
  by_contra! hkx
  have hk1000 : (1000 : ℝ) < k := by exact_mod_cast hk
  have hx22 : 22 ≤ x := by
    by_contra! hh
    have hmul := mul_lt_mul_of_pos_right hh (show 0 < 22 + x by linarith)
    nlinarith
  have hx5 : 0 ≤ x^5 := pow_nonneg hx0 _
  have hx9 : (22 : ℝ)^9 ≤ x^9 := pow_le_pow_left₀ (by norm_num) hx22 _
  have hex := Real.pow_div_factorial_le_exp x hx0 14
  rw [show Real.exp x = y from Real.exp_log hy] at hex
  norm_num [Nat.factorial] at hex
  have hex' : x^14 ≤ 87178291200 * y := by linarith
  have hy5 : 12*x^5 ≤ y := by
    have hpow : 1046139494400 * x^5 ≤ x^9 * x^5 :=
      mul_le_mul_of_nonneg_right (show (1046139494400 : ℝ) ≤ x^9 by
        exact (by norm_num : (1046139494400 : ℝ) ≤ 22^9).trans hx9) hx5
    have e : x^9 * x^5 = x^14 := by ring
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
  have hsquare : ((k : ℝ) + 1)^2 ≤ (2*x^2 + 1)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hupper := mul_le_mul_of_nonneg_right hsquare hx0
  have hupper' : ((b k).primeCounting : ℝ) * x ≤ 4*x^5 + 4*x^3 + x := by
    calc
      ((b k).primeCounting : ℝ) * x ≤ ((k : ℝ) + 1)^2 * x := hxmul
      _ ≤ (2*x^2 + 1)^2 * x := hupper
      _ = 4*x^5 + 4*x^3 + x := by ring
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

/-- A constant-2 Cramér-style prime gap bound only above the explicit cutoff. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 500000 ≤ p →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) ≤ (p : ℝ) + 2*(Real.log (p : ℝ))^2

/-- The intervening finite range can be checked by trial division. -/
def H2 : Prop :=
  ∀ k : ℕ, 500 < k → k ≤ 1000 →
    ∃ q : ℕ, q.Prime ∧ b k < q ∧ q ≤ b k + k

theorem main : H1 → H2 → OMA.R_oeis_a093504_R1.H2 := by
  intro hlarge hfinite k hk hsuccess
  have hn := (next_mem k).2
  have hq : ∃ q : ℕ, q.Prime ∧ b k < q ∧ q ≤ b k + k := by
    rcases le_or_gt k 1000 with hsmall | hbig
    · exact hfinite k hk hsmall
    · have hprod : 1001 * 1002 ≤ k * (k + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hb : 500000 ≤ b k := by have := lower_bound k; omega
      obtain ⟨q,hqp,hql,hqr⟩ := hlarge (b k) (b_prime k) hb
      have hqu : (q : ℝ) ≤ (b k : ℝ) + (k : ℝ) := by
        linarith [growth k hbig]
      exact ⟨q,hqp,hql,by exact_mod_cast hqu⟩
  obtain ⟨q,hqp,hql,hqu⟩ := hq
  exact hsuccess.2.2.2 q hql (by omega) hqp

end OMA.R_oeis_a093504_R1_H2_R2
