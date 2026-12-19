import OMAReductions.R_oeis_a329107_R1

-- Step oeis-a329107.R1.H2: hypothesis H2 of reduction oeis-a329107.R1 (positivity of the numerator)
-- Credit: @MK-Henry
--
-- The proof follows the plan posted on the desk by @follperson and uses the computable coefficient
-- recurrence posted there by @i-qedaudit (triCoeff, triCoeff_eq).
-- Write S_n for the numerator. Then S_(n+1) = 2430 S_n + (840 n + 197) (-1)^n T_n(8,1) T_n(5,-5)^2.
-- Every coefficient of (X^2 + b X + c)^k is at most (1 + |b| + |c|)^k in absolute value, so
-- |T_n(8,1)| <= 10^n and |T_n(5,-5)| <= 11^n, and the new term is at most (840 n + 197) 1210^n.
-- Hence S_n >= (n+1) 1210^n propagates for n >= 8, because
-- 2430 (n+1) - (840 n + 197) >= 1210 (n+2). The values S_1, ..., S_8 are checked by the kernel.

namespace OMA.A329107H2

open Polynomial OMA.S_oeis_a329107

def triCoeff (b c : ℤ) : ℕ → ℕ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j =>
    (if 2 ≤ j then triCoeff b c k (j - 2) else 0) +
    (if 1 ≤ j then triCoeff b c k (j - 1) else 0) * b +
    triCoeff b c k j * c

theorem triCoeff_eq (b c : ℤ) (k j : ℕ) :
    ((X ^ 2 + C b * X + C c) ^ k).coeff j = triCoeff b c k j := by
  induction k generalizing j with
  | zero => simp [triCoeff, Polynomial.coeff_one]
  | succ k ih =>
    let p := (X ^ 2 + C b * X + C c) ^ k
    have h : p * (X ^ 2 + C b * X + C c) =
        p * X ^ 2 + (p * X ^ 1) * C b + p * C c := by ring
    rw [pow_succ, h]
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow',
      p, ih, triCoeff]

theorem T_eq (k : ℕ) (b c : ℤ) : T k b c = triCoeff b c k k := triCoeff_eq b c k k

theorem triCoeff_abs (b c : ℤ) (k j : ℕ) : |triCoeff b c k j| ≤ (1 + |b| + |c|) ^ k := by
  induction k generalizing j with
  | zero =>
    simp only [triCoeff, pow_zero]
    split <;> simp
  | succ k ih =>
    have hM : (0 : ℤ) ≤ (1 + |b| + |c|) ^ k := by positivity
    have h1 : |if 2 ≤ j then triCoeff b c k (j - 2) else 0| ≤ (1 + |b| + |c|) ^ k := by
      split
      · exact ih _
      · simpa using hM
    have h2 : |if 1 ≤ j then triCoeff b c k (j - 1) else 0| ≤ (1 + |b| + |c|) ^ k := by
      split
      · exact ih _
      · simpa using hM
    have h3 := ih j
    simp only [triCoeff]
    calc |(if 2 ≤ j then triCoeff b c k (j - 2) else 0) +
            (if 1 ≤ j then triCoeff b c k (j - 1) else 0) * b + triCoeff b c k j * c|
        ≤ |if 2 ≤ j then triCoeff b c k (j - 2) else 0| +
            |(if 1 ≤ j then triCoeff b c k (j - 1) else 0) * b| + |triCoeff b c k j * c| :=
          abs_add_three _ _ _
      _ ≤ (1 + |b| + |c|) ^ k + (1 + |b| + |c|) ^ k * |b| + (1 + |b| + |c|) ^ k * |c| := by
          rw [abs_mul, abs_mul]
          gcongr
      _ = (1 + |b| + |c|) ^ (k + 1) := by ring

/-- The new term of the numerator, without the factor `840 n + 197`. -/
def u (n : ℕ) : ℤ := (-1 : ℤ) ^ n * triCoeff 8 1 n n * triCoeff 5 (-5) n n ^ 2

theorem u_abs (n : ℕ) : |u n| ≤ 1210 ^ n := by
  have h1 : |triCoeff 8 1 n n| ≤ 10 ^ n := by simpa using triCoeff_abs 8 1 n n
  have h2 : |triCoeff 5 (-5) n n| ≤ 11 ^ n := by simpa using triCoeff_abs 5 (-5) n n
  unfold u
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc |triCoeff 8 1 n n| * |triCoeff 5 (-5) n n| ^ 2 ≤ 10 ^ n * (11 ^ n) ^ 2 := by gcongr
    _ = 1210 ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]; norm_num

/-- The numerator, by its recurrence. -/
def S : ℕ → ℤ
  | 0 => 0
  | n + 1 => 2430 * S n + (840 * (n : ℤ) + 197) * u n

theorem sum_eq (n : ℕ) :
    ∑ k ∈ Finset.range n,
      ((840 * k + 197) * (-1 : ℤ) ^ k * 2430 ^ (n - 1 - k) * T k 8 1 * T k 5 (-5) ^ 2 : ℤ) = S n := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [Finset.sum_range_succ, S, ← ih, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < n := Finset.mem_range.mp hk
      have e : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
      rw [e, pow_succ]
      ring
    · have e : n + 1 - 1 - n = 0 := by omega
      rw [e, pow_zero, T_eq, T_eq, u]
      ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem initial :
    (∀ n : Fin 9, 0 < n.val → 0 < S n.val) ∧ 9 * (1210 : ℤ) ^ 8 ≤ S 8 := by decide +kernel

theorem lower (n : ℕ) (hn : 8 ≤ n) : ((n : ℤ) + 1) * 1210 ^ n ≤ S n := by
  induction n, hn using Nat.le_induction with
  | base => simpa using initial.2
  | succ n hn ih =>
    have hu := (abs_le.mp (u_abs n)).1
    have hc : (0 : ℤ) ≤ 840 * (n : ℤ) + 197 := by positivity
    have hp : (0 : ℤ) < 1210 ^ n := by positivity
    have hn' : (8 : ℤ) ≤ n := by exact_mod_cast hn
    have h1 : (840 * (n : ℤ) + 197) * (-(1210 ^ n)) ≤ (840 * (n : ℤ) + 197) * u n :=
      mul_le_mul_of_nonneg_left hu hc
    have h2 : (0 : ℤ) < (380 * n - 187) * 1210 ^ n :=
      mul_pos (by linarith) hp
    rw [S, pow_succ]
    push_cast
    generalize (1210 : ℤ) ^ n = P at *
    linarith

theorem pos (n : ℕ) (hn : 1 ≤ n) : 0 < S n := by
  by_cases h : n < 9
  · exact initial.1 ⟨n, h⟩ hn
  · have := lower n (by omega)
    have hp : (0 : ℤ) < ((n : ℤ) + 1) * 1210 ^ n := by positivity
    linarith

end OMA.A329107H2

theorem OMA.solution : OMA.R_oeis_a329107_R1.H2 := by
  intro n hn
  rw [OMA.A329107H2.sum_eq]
  exact OMA.A329107H2.pos n hn
